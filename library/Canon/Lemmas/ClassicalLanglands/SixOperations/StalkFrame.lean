import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Topology.Sheaves.Stalks

/-!
# The frame of the stalk of `D_X` at a point

Let `x` be a point of an affine open `U` with coordinates.  The stalk of `D_X` at `x` is free as
a left module over the stalk of `O_X` on the monomials in the coordinate derivations: it carries a
differential frame, and the germs make it a localisation of the frame of `D_X(U)` at the prime of
`x`.

## Main results

* `DerivedGeometry.stalkCoeff`: functions near a point as operators near it.
* `DerivedGeometry.stalkFrame`: the frame of the stalk.
* `DerivedGeometry.isFrameLocalization_operatorGerm`: germs localise the frame of an affine open.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial Limits

namespace DifferentialFrame

variable {R R' D E : Type*} [CommRing R] [CommRing R'] [Ring D] [Ring E] {n : ℕ}

/-- A ring map that carries functions to functions and lifts to lifts carries normal forms to
normal forms. -/
theorem map_normalFormHom (φ : D →+* E) (ρ : R →+* R') {coeff : R →+* D} {coeff' : R' →+* E}
    {op : Fin n → D} {op' : Fin n → E} (h : ∀ i j, Commute (op i) (op j))
    (h' : ∀ i j, Commute (op' i) (op' j)) (hc : ∀ r, φ (coeff r) = coeff' (ρ r))
    (ho : ∀ i, φ (op i) = op' i) (p : MvPolynomial (Fin n) R) :
    φ (normalFormHom coeff op h p) = normalFormHom coeff' op' h' (MvPolynomial.map ρ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    obtain rfl : (fun i => φ (op i)) = op' := funext ho
    rw [map_monomial]
    refine (congrArg φ (AddMonoidAlgebra.liftNC_single _ _ _ _)).trans ?_
    refine Eq.trans ?_ (AddMonoidAlgebra.liftNC_single _ _ _ _).symm
    rw [map_mul, map_monomialHom]
    exact congrArg (· * _) (hc a)
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Coefficients stand on the left in a normal form. -/
theorem normalFormHom_C_mul (coeff : R →+* D) (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j))
    (c : R) (p : MvPolynomial (Fin n) R) :
    normalFormHom coeff op h (C c * p) = coeff c * normalFormHom coeff op h p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [C_mul_monomial]
    refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (coeff c * ·) (AddMonoidAlgebra.liftNC_single _ _ _ _).symm)
    simp [mul_assoc]
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

end DifferentialFrame

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (x : X.left)

/-- The stalk of `D_X` at a point. -/
abbrev OperatorStalk : Type u :=
  ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) (differentialOperatorSheaf X).obj x)

variable {V : X.left.Opens} (hxV : x ∈ V)

/-- The germ at a point of a differential operator. -/
def operatorGerm : differentialOperatorsOn X V →+* OperatorStalk X x :=
  (TopCat.Presheaf.germ (C := RingCat.{u}) (differentialOperatorSheaf X).obj V x hxV).hom

theorem operatorGerm_restrict {W : X.left.Opens} (h : W ≤ V) (hxW : x ∈ W)
    (P : differentialOperatorsOn X V) :
    operatorGerm X x hxW (restrictOperators X h P) = operatorGerm X x hxV P :=
  TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) (differentialOperatorSheaf X).obj (homOfLE h)
    x hxW P

theorem exists_operatorGerm_eq (P : OperatorStalk X x) :
    ∃ (W : X.left.Opens) (hxW : x ∈ W) (Q : differentialOperatorsOn X W),
      operatorGerm X x hxW Q = P :=
  TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) (differentialOperatorSheaf X).obj P

/-- An operator with zero germ vanishes near the point. -/
theorem exists_restrict_eq_zero {P : differentialOperatorsOn X V}
    (hP : operatorGerm X x hxV P = 0) :
    ∃ (W : X.left.Opens) (h : W ≤ V), x ∈ W ∧ restrictOperators X h P = 0 := by
  obtain ⟨W, hxW, i, j, hij⟩ := TopCat.Presheaf.germ_eq (C := RingCat.{u})
    (differentialOperatorSheaf X).obj x hxV hxV P 0 (hP.trans (map_zero _).symm)
  exact ⟨W, i.le, hxW, hij.trans (map_zero _)⟩

/-- Functions near a point as operators of order zero near it. -/
def stalkCoeff : X.left.presheaf.stalk x →+* OperatorStalk X x :=
  RingCat.Hom.hom <| (isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.left.presheaf))).desc
    { pt := TopCat.Presheaf.stalk (C := RingCat.{u}) (differentialOperatorSheaf X).obj x
      ι :=
        { app := fun W => (structureToDifferentialOperatorSheaf X).hom.app (op W.unop.1) ≫
            TopCat.Presheaf.germ (C := RingCat.{u}) (differentialOperatorSheaf X).obj W.unop.1 x
              W.unop.2
          naturality := fun W W' i => by
            refine RingCat.hom_ext (RingHom.ext fun a => ?_)
            refine (congrArg (TopCat.Presheaf.germ (C := RingCat.{u})
              (differentialOperatorSheaf X).obj W'.unop.1 x W'.unop.2)
              (ConcreteCategory.congr_hom
                ((structureToDifferentialOperatorSheaf X).hom.naturality
                  ((OpenNhds.inclusion x).map i.unop).op) a)).trans ?_
            exact TopCat.Presheaf.germ_res_apply (C := RingCat.{u})
              (differentialOperatorSheaf X).obj ((OpenNhds.inclusion x).map i.unop) x W'.unop.2 _ } }

/-- The operator of the germ of a function is the germ of its operator. -/
theorem stalkCoeff_germ (a : Γ(X.left, V)) :
    stalkCoeff X x (X.left.presheaf.germ V x hxV a) = operatorGerm X x hxV (mulOn X V a) :=
  ConcreteCategory.congr_hom ((isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.left.presheaf))).fac _
      (op ⟨V, hxV⟩)) a

end DerivedGeometry

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {x : X.left} (hx : x ∈ U)

/-- The stalk at a point of an open as an algebra over the functions on it. -/
abbrev stalkAlgebra : Algebra Γ(X.left, U) (X.left.presheaf.stalk x) :=
  TopCat.Presheaf.algebra_section_stalk X.left.presheaf ⟨x, hx⟩

/-- The derivations of the functions near a point that extend the coordinate derivations. -/
def stalkDer (i : Fin n) : Derivation ℤ (X.left.presheaf.stalk x) (X.left.presheaf.stalk x) :=
  letI := stalkAlgebra X hx
  letI : Algebra k (X.left.presheaf.stalk x) :=
    ((X.left.presheaf.germ U x hx).hom.comp (algebraMap k Γ(X.left, U))).toAlgebra
  haveI : IsScalarTower k Γ(X.left, U) (X.left.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  ((c.localization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.left.presheaf.stalk x)).deriv i).restrictScalars ℤ

omit [CharZero k] in
theorem stalkDer_germ (i : Fin n) (a : Γ(X.left, U)) :
    stalkDer X hU c hx i (X.left.presheaf.germ U x hx a) =
      X.left.presheaf.germ U x hx (c.deriv i a) :=
  letI := stalkAlgebra X hx
  letI : Algebra k (X.left.presheaf.stalk x) :=
    ((X.left.presheaf.germ U x hx).hom.comp (algebraMap k Γ(X.left, U))).toAlgebra
  haveI : IsScalarTower k Γ(X.left, U) (X.left.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  c.deriv_localization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.left.presheaf.stalk x) i a

/-- The germs of the coordinate derivations. -/
abbrev stalkOp (i : Fin n) : OperatorStalk X x :=
  operatorGerm X x hx ((differentialFrameOn X hU c).op i)

theorem stalkOp_commute (i j : Fin n) : Commute (stalkOp X hU c hx i) (stalkOp X hU c hx j) :=
  ((differentialFrameOn X hU c).op_commute i j).map _

theorem operatorGerm_coeff (a : Γ(X.left, U)) :
    operatorGerm X x hx ((differentialFrameOn X hU c).coeff a) =
      stalkCoeff X x (X.left.presheaf.germ U x hx a) := by
  rw [coe_differentialFrameOn_coeff, stalkCoeff_germ]

/-- The commutation rule near the point. -/
theorem stalkOp_coeff (i : Fin n) (f : X.left.presheaf.stalk x) :
    stalkOp X hU c hx i * stalkCoeff X x f =
      stalkCoeff X x f * stalkOp X hU c hx i + stalkCoeff X x (stalkDer X hU c hx i f) := by
  let := stalkAlgebra X hx
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have key : ∀ a, stalkOp X hU c hx i * stalkCoeff X x (X.left.presheaf.germ U x hx a) =
      stalkCoeff X x (X.left.presheaf.germ U x hx a) * stalkOp X hU c hx i +
        stalkCoeff X x (stalkDer X hU c hx i (X.left.presheaf.germ U x hx a)) := fun a => by
    rw [stalkDer_germ, ← operatorGerm_coeff X hU c hx, ← operatorGerm_coeff X hU c hx, ← map_mul,
      ← map_mul, ← map_add, (differentialFrameOn X hU c).op_coeff]
    rfl
  obtain ⟨⟨a, s⟩, hs⟩ :=
    IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl f
  have hu := (IsLocalization.map_units (X.left.presheaf.stalk x) s).map (stalkCoeff X x)
  refine hu.mul_right_cancel ?_
  have hs' : f * X.left.presheaf.germ U x hx s = X.left.presheaf.germ U x hx a := hs
  show stalkOp X hU c hx i * stalkCoeff X x f * stalkCoeff X x (X.left.presheaf.germ U x hx s) =
    (stalkCoeff X x f * stalkOp X hU c hx i + stalkCoeff X x (stalkDer X hU c hx i f)) *
      stalkCoeff X x (X.left.presheaf.germ U x hx s)
  rw [mul_assoc, ← map_mul, hs', key, ← hs', Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
    map_mul, map_mul, map_mul, add_mul, mul_assoc (stalkCoeff X x f) (stalkOp X hU c hx i), key,
    mul_add, ← mul_assoc, ← map_mul _ _ (stalkDer X hU c hx i f),
    mul_comm (X.left.presheaf.germ U x hx s) (stalkDer X hU c hx i f), map_mul]
  abel

theorem operatorGerm_nf (p : MvPolynomial (Fin n) Γ(X.left, U)) :
    operatorGerm X x hx ((differentialFrameOn X hU c).nf p) =
      DifferentialFrame.normalFormHom (stalkCoeff X x) (stalkOp X hU c hx)
        (stalkOp_commute X hU c hx) (p.map (X.left.presheaf.germ U x hx).hom) :=
  DifferentialFrame.map_normalFormHom _ _ _ _ (operatorGerm_coeff X hU c hx) (fun _ => rfl) p

/-- The stalk of `D_X` is free on the monomials in the coordinate derivations. -/
theorem bijective_stalkNormalForm :
    Function.Bijective (DifferentialFrame.normalFormHom (stalkCoeff X x) (stalkOp X hU c hx)
      (stalkOp_commute X hU c hx)) := by
  let := stalkAlgebra X hx
  have := hU.isLocalization_stalk ⟨x, hx⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun P => ?_⟩
  · obtain ⟨t, ht, p, -, hp⟩ := DifferentialFrame.exists_map_eq_C_mul
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (q := q) (d := q.totalDegree + 1)
      (DifferentialFrame.mem_polyLT.2 fun α hα =>
        Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 hα)))
    have hp0 : operatorGerm X x hx ((differentialFrameOn X hU c).nf p) = 0 := by
      refine (operatorGerm_nf X hU c hx p).trans ((congrArg _ hp).trans ?_)
      rw [DifferentialFrame.normalFormHom_C_mul, hq, mul_zero]
    obtain ⟨W, hWU, hxW, hW⟩ := exists_restrict_eq_zero X x hx hp0
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    have h0 : restrictOperators X (X.left.basicOpen_le g) ((differentialFrameOn X hU c).nf p) = 0 :=
      (congrArg (restrictOperators X hgW) hW).trans (map_zero _)
    rw [restrictOperators_nf, EmbeddingLike.map_eq_zero_iff] at h0
    have hpx : p.map (X.left.presheaf.germ U x hx).hom = 0 := by
      rw [show (X.left.presheaf.germ U x hx).hom =
        (X.left.presheaf.germ (X.left.basicOpen g) x hxg).hom.comp
          (restrictSections X (X.left.basicOpen_le g)).toRingHom from RingHom.ext fun a =>
          (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (X.left.basicOpen_le g)) x hxg
            a).symm, ← MvPolynomial.map_map, h0, map_zero]
    have hu : IsUnit (C (σ := Fin n) (algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) t)) :=
      (IsLocalization.map_units (X.left.presheaf.stalk x)
        (⟨t, ht⟩ : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)).map C
    exact hu.mul_right_eq_zero.1 (hp.symm.trans hpx)
  · obtain ⟨W, hxW, Q, rfl⟩ := exists_operatorGerm_eq X x P
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    obtain ⟨q, hq⟩ := (differentialFrameBasicOpen X hU g c).nf.surjective (restrictOperators X hgW Q)
    refine ⟨q.map (X.left.presheaf.germ (X.left.basicOpen g) x hxg).hom, ?_⟩
    rw [← operatorGerm_restrict X x hxW hgW hxg, ← hq]
    refine (DifferentialFrame.map_normalFormHom (R := Γ(X.left, X.left.basicOpen g))
      (R' := X.left.presheaf.stalk x) (D := differentialOperatorsOn X (X.left.basicOpen g))
      (E := OperatorStalk X x) (operatorGerm X x hxg) _ _ _
      (fun a => ?_) (fun i => ?_) q).symm
    · rw [coe_differentialFrameOn_coeff, stalkCoeff_germ]
    · rw [← restrictOperators_op X hU g c i, operatorGerm_restrict X x hx]

/-- The frame of the stalk of `D_X` at a point given by coordinates near it. -/
def stalkFrame : DifferentialFrame (X.left.presheaf.stalk x) (OperatorStalk X x) n where
  coeff := stalkCoeff X x
  der := stalkDer X hU c hx
  op := stalkOp X hU c hx
  op_commute := stalkOp_commute X hU c hx
  op_coeff := stalkOp_coeff X hU c hx
  normalForm_bijective := bijective_stalkNormalForm X hU c hx

/-- Germs localise the frame of the sections at the prime of the point. -/
theorem isFrameLocalization_operatorGerm :
    letI := stalkAlgebra X hx
    DifferentialFrame.IsFrameLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (differentialFrameOn X hU c) (stalkFrame X hU c hx) (operatorGerm X x hx) :=
  letI := stalkAlgebra X hx
  { isLocalization := hU.isLocalization_stalk ⟨x, hx⟩
    map_coeff := operatorGerm_coeff X hU c hx
    map_op := fun _ => rfl }

end DerivedGeometry
