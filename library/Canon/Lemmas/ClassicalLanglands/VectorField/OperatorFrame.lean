import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.FrameOfBasis
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.ClassicalLanglands.VectorField.Frame
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Differential operators in a global frame of commuting vector fields

Let `X` be smooth over a field of characteristic zero with commuting global vector fields
`P₁, …, Pₙ` which are a basis of the derivations of every affine open, as on a commutative group
scheme. On every affine open `U` the operators are the `∑ aₘ Pᵐ`, uniquely and compatibly with
restriction. So `D_X` is free over `O_X` on the monomials in the `Pᵢ`.

## Main results

* `ClassicalLanglands.restrictOperators_frameOperatorHom`: compatibility with restriction.
* `ClassicalLanglands.frameOperatorHom_bijective`: the normal form.
* `ClassicalLanglands.globalDifferentialFrame`: the frame of `D_X(U)`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry MvPolynomial

namespace ClassicalLanglands

/-- A map of rings takes normal forms to normal forms. -/
theorem map_normalForm {A A' D D' : Type*} [CommRing A] [CommRing A'] [Ring D] [Ring D'] {n : ℕ}
    (f : D →+* D') (g : A →+* A') {c : A →+* D} {c' : A' →+* D'} {op : Fin n → D}
    {op' : Fin n → D'} (h : ∀ i j, Commute (op i) (op j)) (h' : ∀ i j, Commute (op' i) (op' j))
    (hc : ∀ a, f (c a) = c' (g a)) (ho : ∀ i, f (op i) = op' i) (p : MvPolynomial (Fin n) A) :
    f (DifferentialFrame.normalFormHom c op h p) =
      DifferentialFrame.normalFormHom c' op' h' (MvPolynomial.map g p) := by
  obtain rfl : (fun i => f (op i)) = op' := funext ho
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [map_monomial]
    refine (congrArg f (AddMonoidAlgebra.liftNC_single _ _ α a)).trans
      (Eq.trans ?_ (AddMonoidAlgebra.liftNC_single _ _ α (g a)).symm)
    rw [map_mul, DifferentialFrame.map_monomialHom]
    exact congrArg (· * _) (hc a)
  | add p q hp hq => simp only [map_add, hp, hq]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {n : ℕ}
  (P : Fin n → vectorFields X ⊤) (hcomm : ∀ i j, vectorFieldBracket (P i) (P j) = 0)

attribute [local instance] sectionsAlgebra

/-- The restriction of a global vector field as an operator. -/
def frameOperator (U : X.left.Opens) (i : Fin n) : differentialOperatorsOn X U :=
  restrictOperators X le_top (P i).1

include hcomm in
/-- The restricted vector fields commute as operators. -/
theorem frameOperator_commute (U : X.left.Opens) (i j : Fin n) :
    Commute (frameOperator P U i) (frameOperator P U j) := by
  have h : (P i).1 * (P j).1 - (P j).1 * (P i).1 = 0 := congrArg Subtype.val (hcomm i j)
  exact (show Commute (P i).1 (P j).1 from sub_eq_zero.1 h).map
    (restrictOperators X (le_top : U ≤ ⊤))

omit hcomm in
/-- The restricted vector fields restrict to each other. -/
theorem restrictOperators_frameOperator {U W : X.left.Opens} (h : W ≤ U) (i : Fin n) :
    restrictOperators X h (frameOperator P U i) = frameOperator P W i :=
  Subtype.ext (funext fun _ => rfl)

/-- Monomials of the vector fields restrict to monomials. -/
theorem restrictOperators_frameMonomial {U W : X.left.Opens} (h : W ≤ U) (α : Fin n →₀ ℕ) :
    restrictOperators X h (DifferentialFrame.monomialHom (frameOperator P U)
        (frameOperator_commute P hcomm U) (Multiplicative.ofAdd α)) =
      DifferentialFrame.monomialHom (frameOperator P W) (frameOperator_commute P hcomm W)
        (Multiplicative.ofAdd α) := by
  induction α using Finsupp.induction with
  | zero => simp only [ofAdd_zero, map_one]
  | single_add i e β _ _ ih =>
    simp only [ofAdd_add, map_mul, ih, DifferentialFrame.monomialHom_single, map_pow,
      restrictOperators_frameOperator]

/-- The operator of a polynomial in the vector fields, coefficients on the left. -/
def frameOperatorHom (U : X.left.Opens) :
    MvPolynomial (Fin n) Γ(X.left, U) →+ differentialOperatorsOn X U :=
  DifferentialFrame.normalFormHom (mulOn X U) (frameOperator P U) (frameOperator_commute P hcomm U)

/-- The operator of a monomial. -/
theorem frameOperatorHom_monomial (U : X.left.Opens) (α : Fin n →₀ ℕ) (a : Γ(X.left, U)) :
    frameOperatorHom P hcomm U (monomial α a) =
      mulOn X U a * DifferentialFrame.monomialHom (frameOperator P U)
        (frameOperator_commute P hcomm U) (Multiplicative.ofAdd α) := by
  unfold frameOperatorHom DifferentialFrame.normalFormHom
  exact AddMonoidAlgebra.liftNC_single _ _ α a

/-- Operators of polynomials restrict coefficient by coefficient. -/
theorem restrictOperators_frameOperatorHom {U W : X.left.Opens} (h : W ≤ U)
    (p : MvPolynomial (Fin n) Γ(X.left, U)) :
    restrictOperators X h (frameOperatorHom P hcomm U p) =
      frameOperatorHom P hcomm W (MvPolynomial.map (restrictSections X h).toRingHom p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [MvPolynomial.map_monomial, frameOperatorHom_monomial, frameOperatorHom_monomial]
    refine (map_mul (restrictOperators X h) _ _).trans ?_
    exact congrArg₂ (· * ·) (restrictOperators_mulOn h a)
      (restrictOperators_frameMonomial P hcomm h α)
  | add p q hp hq => simp only [map_add, hp, hq]

variable [CharZero k]
  (haff : ∀ W : X.left.Opens, IsAffineOpen W → Function.Bijective fun a : Fin n → Γ(X.left, W) =>
    vectorFieldDerivation (∑ i, a i • restrictVectorField (le_top : W ≤ ⊤) (P i)))

omit [CharZero k] in
include haff in
/-- Coordinates on a non-empty affine open are as many as the vector fields. -/
theorem card_coordinates_eq {W : X.left.Opens} (hW : IsAffineOpen W) [Nontrivial Γ(X.left, W)]
    {m : ℕ} (c : CoordinateSystem k Γ(X.left, W) (Fin m)) : m = n := by
  let d := fun i => vectorFieldDerivation (restrictVectorField (le_top : W ≤ ⊤) (P i))
  have hd : ∀ a : Fin n → Γ(X.left, W), Fintype.linearCombination Γ(X.left, W) d a =
      vectorFieldDerivation (∑ i, a i • restrictVectorField (le_top : W ≤ ⊤) (P i)) := fun a =>
    Derivation.ext fun s => by
      refine Eq.trans ?_ (sum_restrictVectorField_apply P a ⟨W, le_rfl⟩ s).symm
      rw [Fintype.linearCombination_apply, derivation_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [restrictSections_self]
      rfl
  let e₁ : (Fin n → Γ(X.left, W)) ≃ₗ[Γ(X.left, W)] Derivation k Γ(X.left, W) Γ(X.left, W) :=
    LinearEquiv.ofBijective (Fintype.linearCombination Γ(X.left, W) d)
      (by convert haff W hW using 1; exact funext hd)
  let e₂ : (Fin m → Γ(X.left, W)) ≃ₗ[Γ(X.left, W)] Derivation k Γ(X.left, W) Γ(X.left, W) :=
    LinearEquiv.ofBijective (Fintype.linearCombination Γ(X.left, W) c.deriv)
      ⟨fun a a' h => funext fun l => by
        have h' := DFunLike.congr_fun h (c.coord l)
        simpa [Fintype.linearCombination_apply, derivation_sum_apply] using h',
      fun D => ⟨fun l => D (c.coord l),
        (Fintype.linearCombination_apply _ _ _).trans (c.derivation_eq_sum D).symm⟩⟩
  simpa using (e₂.trans e₁.symm).finrank_eq

include haff in
/-- On an affine open with coordinates the operators have a unique normal form. -/
theorem frameOperatorHom_bijective_of_coordinates {W : X.left.Opens} (hW : IsAffineOpen W)
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) :
    Function.Bijective (frameOperatorHom P hcomm W) := by
  let d := fun i => vectorFieldDerivation (restrictVectorField (le_top : W ≤ ⊤) (P i))
  choose a ha using fun j => (haff W hW).2 (c.deriv j)
  have hunit : IsUnit (c.transition d) := (Matrix.isUnit_iff_isUnit_det _).2 <|
    Matrix.isUnit_det_of_left_inverse
    (show Matrix.of a * c.transition d = 1 from Matrix.ext fun j l => by
      have h := DFunLike.congr_fun (ha j) (c.coord l)
      refine Eq.trans ?_ (h.trans ?_)
      · refine Eq.trans ?_ (sum_restrictVectorField_apply P (a j) ⟨W, le_rfl⟩ (c.coord l)).symm
        simp only [Matrix.mul_apply, restrictSections_self]
        rfl
      · rw [c.deriv_coord, Matrix.one_apply])
  have hd : ∀ i j f, d i (d j f) = d j (d i f) := fun i j f =>
    sub_eq_zero.1 (congr($(congrArg Subtype.val (hcomm i j)).1 ⟨W, le_top⟩ f))
  have hc : ∀ i j, Commute (c.differentialFrame.changeOp (c.transition d) i)
      (c.differentialFrame.changeOp (c.transition d) j) := fun i j => Subtype.ext <| by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, c.coe_changeOp_transition,
      c.coe_changeOp_transition]
    exact LinearMap.ext fun f => hd i j f
  have hmul : ∀ b, evalOperators X hW.isCompact (mulOn X W b) = c.differentialFrame.coeff b :=
    fun b => Subtype.ext (LinearMap.ext fun s => congrArg (· * s) (restrictSections_self X W b))
  have hop : ∀ i, evalOperators X hW.isCompact (frameOperator P W i) =
      c.differentialFrame.changeOp (c.transition d) i := fun i =>
    Subtype.ext (LinearMap.ext fun s =>
      (LinearMap.congr_fun (c.coe_changeOp_transition d i) s).symm)
  have hev : ∀ p, evalOperators X hW.isCompact (frameOperatorHom P hcomm W p) =
      DifferentialFrame.normalFormHom c.differentialFrame.coeff
        (c.differentialFrame.changeOp (c.transition d)) hc p := fun p =>
    (map_normalForm (D := differentialOperatorsOn X W)
      (D' := differentialOperators k Γ(X.left, W)) (evalOperators X hW.isCompact) (.id _)
      (frameOperator_commute P hcomm W) hc hmul hop p).trans (congrArg _ (MvPolynomial.map_id p))
  have hb := c.differentialFrame.normalFormHom_change_bijective _ hc hunit
  rw [← funext hev] at hb
  exact (evalOperators_bijective X hW c).of_comp_iff' _ |>.1 hb

include haff in
/-- A smooth scheme has arbitrarily small affine opens on which the normal form holds. -/
theorem exists_small_bijective [Smooth X.hom] {V : X.left.Opens} {x : X.left} (hx : x ∈ V) :
    ∃ W ≤ V, x ∈ W ∧ IsAffineOpen W ∧ Function.Bijective (frameOperatorHom P hcomm W) := by
  obtain ⟨W₀, hxW₀, hW₀, m, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  have : Nontrivial Γ(X.left, W₀) := (X.left.presheaf.germ W₀ x hxW₀).hom.domain_nontrivial
  obtain rfl := card_coordinates_eq P haff hW₀ c
  obtain ⟨g, hg, hxg⟩ :=
    hW₀.exists_basicOpen_le (V := V ⊓ W₀) ⟨x, hx, hxW₀⟩ hxW₀
  exact ⟨X.left.basicOpen g, hg.trans inf_le_left, hxg, hW₀.basicOpen g,
    frameOperatorHom_bijective_of_coordinates P hcomm haff (hW₀.basicOpen g)
      (basicOpenCoordinates X hW₀ g c)⟩

omit [CharZero k] in
/-- Polynomials with coefficients in functions glue on a compact open. -/
theorem exists_polynomial_glue {U : X.left.Opens} (hU : IsCompact (U : Set X.left)) {I : Type u}
    (W : I → X.left.Opens) (hW : ∀ i, W i ≤ U) (hcover : ∀ x ∈ U, ∃ i, x ∈ W i)
    (p : ∀ i, MvPolynomial (Fin n) Γ(X.left, W i))
    (hp : ∀ i j, ∀ x ∈ W i ⊓ W j, ∃ (T : X.left.Opens) (hi : T ≤ W i) (hj : T ≤ W j), x ∈ T ∧
      MvPolynomial.map (restrictSections X hi).toRingHom (p i) =
        MvPolynomial.map (restrictSections X hj).toRingHom (p j)) :
    ∃ q : MvPolynomial (Fin n) Γ(X.left, U),
      ∀ i, MvPolynomial.map (restrictSections X (hW i)).toRingHom q = p i := by
  have hglue : ∀ α, ∃ t : Γ(X.left, U), ∀ i,
      restrictSections X (hW i) t = (p i).coeff α := fun α => by
    refine (X.left.sheaf.existsUnique_gluing' W U (fun i => homOfLE (hW i))
      (fun x hx => Opens.mem_iSup.2 (hcover x hx)) (fun i => (p i).coeff α) fun i j => ?_).exists
    change restrictSections X (inf_le_left : W i ⊓ W j ≤ W i) _ =
      restrictSections X (inf_le_right : W i ⊓ W j ≤ W j) _
    refine sections_ext_nhds X fun x hx => ?_
    obtain ⟨T, hi, hj, hxT, e⟩ := hp i j x hx
    refine ⟨T, le_inf hi hj, hxT, ?_⟩
    have e' := congrArg (MvPolynomial.coeff α) e
    rw [coeff_map, coeff_map] at e'
    exact (restrictSections_restrictSections X _ _ _).trans
      (e'.trans (restrictSections_restrictSections X _ _ _).symm)
  choose t ht using hglue
  obtain ⟨s, hs⟩ := hU.elim_finite_subcover (fun i => (W i : Set X.left))
    (fun i => (W i).isOpen) fun x hx => Set.mem_iUnion.2 (hcover x hx)
  classical
  let S := s.biUnion fun i => (p i).support
  have hzero : ∀ α ∉ S, t α = 0 := fun α hα => sections_ext_nhds X fun x hx => by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hs hx)
    refine ⟨W i, hW i, hxi, ?_⟩
    rw [ht, map_zero]
    exact not_not.1 fun h => hα (Finset.mem_biUnion.2 ⟨i, hi, mem_support_iff.2 h⟩)
  refine ⟨∑ α ∈ S, monomial α (t α), fun i => MvPolynomial.ext _ _ fun α => ?_⟩
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact ht α i
  · rw [← ht α i, hzero α h]
    rfl

include haff in
/-- The normal form of differential operators is unique. -/
theorem frameOperatorHom_injective [Smooth X.hom] {V : X.left.Opens} :
    Function.Injective (frameOperatorHom P hcomm V) :=
  (injective_iff_map_eq_zero _).2 fun p hp => MvPolynomial.ext _ _ fun α => by
    rw [coeff_zero]
    refine sections_ext_nhds X fun x hx => ?_
    obtain ⟨W, hWV, hxW, -, hW⟩ := exists_small_bijective P hcomm haff hx
    refine ⟨W, hWV, hxW, ?_⟩
    have h := restrictOperators_frameOperatorHom P hcomm hWV p
    rw [hp, map_zero] at h
    have h' := hW.1 (h.symm.trans (map_zero _).symm)
    rw [map_zero, ← coeff_zero α, ← h', coeff_map]
    rfl

omit [CharZero k] in
/-- Operators agree when their restrictions to neighbourhoods of all points of all opens do. -/
theorem operators_ext_nhds {U : X.left.Opens} {Q R : differentialOperatorsOn X U}
    (h : ∀ V : X.left.Opens, V ≤ U → ∀ x ∈ V, ∃ (W : X.left.Opens) (hW : W ≤ U),
      W ≤ V ∧ x ∈ W ∧ restrictOperators X hW Q = restrictOperators X hW R) : Q = R :=
  Subtype.ext (funext fun V => LinearMap.ext fun f => sections_ext_nhds X fun x hx => by
    obtain ⟨W, hW, hWV, hxW, e⟩ := h V.1 V.2 x hx
    refine ⟨W, hWV, hxW, ?_⟩
    rw [Q.2.1 V ⟨W, hW⟩ hWV, R.2.1 V ⟨W, hW⟩ hWV]
    have e' := congrArg (fun S : differentialOperatorsOn X W =>
      S.1 ⟨W, le_rfl⟩ (restrictSections X hWV f)) e
    simpa only [restrictOperators_apply] using e')

include haff in
/-- Normal forms of one operator on two opens agree near every common point. -/
theorem exists_map_eq_of_restrict [Smooth X.hom] {U W W' : X.left.Opens}
    (Q : differentialOperatorsOn X U) (hW : W ≤ U) (hW' : W' ≤ U)
    (p : MvPolynomial (Fin n) Γ(X.left, W)) (p' : MvPolynomial (Fin n) Γ(X.left, W'))
    (hp : frameOperatorHom P hcomm W p = restrictOperators X hW Q)
    (hp' : frameOperatorHom P hcomm W' p' = restrictOperators X hW' Q) {x : X.left}
    (hx : x ∈ W ⊓ W') :
    ∃ (T : X.left.Opens) (hi : T ≤ W) (hj : T ≤ W'), x ∈ T ∧
      MvPolynomial.map (restrictSections X hi).toRingHom p =
        MvPolynomial.map (restrictSections X hj).toRingHom p' := by
  obtain ⟨T, hT, hxT, -, hT'⟩ := exists_small_bijective P hcomm haff hx
  refine ⟨T, hT.trans inf_le_left, hT.trans inf_le_right, hxT, hT'.1 ?_⟩
  rw [← restrictOperators_frameOperatorHom, ← restrictOperators_frameOperatorHom, hp, hp',
    restrictOperators_restrictOperators, restrictOperators_restrictOperators]

-- The linter would take minutes on this proof term.
set_option linter.unusedSectionVars false in
include haff in
/-- Every differential operator on an affine open has a normal form. -/
theorem frameOperatorHom_surjective [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (frameOperatorHom P hcomm U) := fun Q => by
  let I := {W : X.left.Opens // W ≤ U ∧ Function.Bijective (frameOperatorHom P hcomm W)}
  choose p hp using fun (W : X.left.Opens) (h : W ≤ U)
    (hb : Function.Bijective (frameOperatorHom P hcomm W)) => hb.2 (restrictOperators X h Q)
  obtain ⟨q, hq⟩ := exists_polynomial_glue (I := I) (W := fun W => W.1) hU.isCompact
    (fun W => W.2.1)
    (fun x hx => by
      obtain ⟨W, hWU, hxW, -, hW⟩ := exists_small_bijective P hcomm haff hx
      exact ⟨⟨W, hWU, hW⟩, hxW⟩) (fun W => p W.1 W.2.1 W.2.2)
    fun W W' x hx => exists_map_eq_of_restrict P hcomm haff Q W.2.1 W'.2.1 _ _
      (hp W.1 W.2.1 W.2.2) (hp W'.1 W'.2.1 W'.2.2) hx
  refine ⟨q, operators_ext_nhds fun V hV x hx => ?_⟩
  obtain ⟨W, hWV, hxW, -, hW⟩ := exists_small_bijective P hcomm haff hx
  have hWU : W ≤ U := hWV.trans hV
  have e₁ := restrictOperators_frameOperatorHom P hcomm hWU q
  have e₂ : MvPolynomial.map (restrictSections X hWU).toRingHom q = p W hWU hW :=
    hq ⟨W, hWU, hW⟩
  rw [e₂, hp W hWU hW] at e₁
  exact ⟨W, hWU, hWV, hxW, e₁⟩

include haff in
/-- The normal form of differential operators on an affine open. -/
theorem frameOperatorHom_bijective [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (frameOperatorHom P hcomm U) :=
  ⟨frameOperatorHom_injective P hcomm haff, frameOperatorHom_surjective P hcomm haff hU⟩

/-- The frame of the differential operators on an affine open. -/
def globalDifferentialFrame [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n where
  coeff := mulOn X U
  der i := (vectorFieldDerivation
    (restrictVectorField (le_top : U ≤ ⊤) (P i))).restrictScalars ℤ
  op := frameOperator P U
  op_commute := frameOperator_commute P hcomm U
  op_coeff i f := (vectorField_mul_mulOn (restrictVectorField (le_top : U ≤ ⊤) (P i)) f).trans
    (add_comm _ _)
  normalForm_bijective := frameOperatorHom_bijective P hcomm haff hU

end ClassicalLanglands

end
