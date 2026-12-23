import Canon.ClassicalLanglands.DModule.Bidifferential
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Symbols
import Mathlib.Data.Finsupp.Weight

/-!
# Bidifferential operators on an affine open with coordinates

On an affine open with coordinates every bidifferential operator is `(a, b) ↦ ∑ c ∂ᵅ a ∂ᵝ b` for
unique functions `c`. So it is multiplication after a pair of operators, and the pairs giving zero
are the combinations of `f ⊗ 1 - 1 ⊗ f` from the left, `f` running over the functions.

## Main results

* `ClassicalLanglands.bidifferential_ext`: operators agreeing on the functions of `U` agree.
* `ClassicalLanglands.mulPrecomp_surjective`: multiplication generates.
* `ClassicalLanglands.mulPrecomp_eq_zero_iff`: its annihilator.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct
  MvPolynomial

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ}

variable {k : Type*} [CommRing k] [Algebra k D] (Φ : DifferentialFrame R D n)

variable (k) in
/-- The pair of operators of a family of coefficients. -/
def pairNormalForm : MvPolynomial (Fin n) (MvPolynomial (Fin n) R) →+ D ⊗[k] D :=
  (Finsupp.liftAddHom fun β =>
    ((TensorProduct.mk k D D).flip (Φ.opMonomial β)).toAddMonoidHom.comp Φ.nf.toAddMonoidHom).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The pair of a monomial. -/
theorem pairNormalForm_monomial (β : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) :
    Φ.pairNormalForm k (monomial β p) = Φ.nf p ⊗ₜ[k] Φ.opMonomial β :=
  Finsupp.liftAddHom_apply_single _ _ _

variable (k) in
/-- The combinations from the left of the `f ⊗ 1 - 1 ⊗ f`. -/
abbrev diagonal : AddSubgroup (D ⊗[k] D) :=
  ⨆ f : R, (AddMonoidHom.mulLeft (Φ.coeff f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] Φ.coeff f : D ⊗[k] D)).range

/-- Modulo the diagonal every pair has coefficients. -/
theorem mem_diagonal_sup_range (E : D ⊗[k] D) :
    E ∈ Φ.diagonal k ⊔ (Φ.pairNormalForm k).range := by
  induction E using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add E E' h h' => exact add_mem h h'
  | tmul P Q =>
    obtain ⟨p, rfl⟩ := Φ.nf.surjective P
    obtain ⟨p', rfl⟩ := Φ.nf.surjective Q
    induction p' using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, tmul_add]; exact add_mem h₁ h₂
    | monomial β b =>
      induction p using MvPolynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, add_tmul]; exact add_mem h₁ h₂
      | monomial α a =>
        refine AddSubgroup.mem_sup.2 ⟨_, AddSubgroup.mem_iSup_of_mem b
          ⟨-((Φ.coeff a * Φ.opMonomial α) ⊗ₜ[k] Φ.opMonomial β), rfl⟩,
          _, ⟨monomial β (monomial α (a * b)), rfl⟩, ?_⟩
        have hc : Φ.coeff a * Φ.coeff b = Φ.coeff b * Φ.coeff a := by
          rw [← map_mul, ← map_mul, mul_comm]
        simp only [AddMonoidHom.coe_mulLeft, pairNormalForm_monomial, nf_monomial, map_mul,
          mul_neg, sub_mul, neg_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc,
          hc, sub_add_cancel]

end DifferentialFrame

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] {n : ℕ}
  (c : CoordinateSystem k A (Fin n))

omit [CharZero k] in
/-- The operator of a sum of monomials with varying coefficients. -/
theorem operator_sum_monomial (S : Finset (Fin n →₀ ℕ)) (L : (Fin n →₀ ℕ) → A) (b : A) :
    c.operator (∑ β ∈ S, monomial β (L β)) b = ∑ β ∈ S, L β * c.derivMonomial β b := by
  simp [map_sum, LinearMap.sum_apply]

/-- Coefficients varying linearly are differential operators if the sums are. -/
theorem isDifferentialOperatorLE_coefficients {m : ℕ} (S : Finset (Fin n →₀ ℕ))
    (L : (Fin n →₀ ℕ) → Module.End k A)
    (h : ∀ b : A, IsDifferentialOperatorLE A m
      (∑ β ∈ S, LinearMap.mulRight k (c.derivMonomial β b) ∘ₗ L β))
    {β : Fin n →₀ ℕ} (hβ : β ∈ S) : IsDifferentialOperatorLE A m (L β) := by
  induction m generalizing L with
  | zero =>
    intro f a
    have e : ∑ γ ∈ S, monomial γ (L γ (f • a) - f * L γ a) = 0 := c.operator_injective <| by
      ext b
      rw [c.operator_sum_monomial S (fun γ => L γ (f • a) - f * L γ a) b, map_zero,
        LinearMap.zero_apply]
      have := h b f a
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        smul_eq_mul, Finset.mul_sum] at this
      simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero, smul_eq_mul]
      exact this.trans (Finset.sum_congr rfl fun γ _ => (mul_assoc _ _ _).symm)
    classical
    have := congrArg (coeff β) e
    rw [coeff_sum, Finset.sum_eq_single β (fun γ _ hγ => by rw [coeff_monomial, if_neg hγ])
      (fun h => absurd hβ h), coeff_monomial, if_pos rfl, coeff_zero, sub_eq_zero] at this
    simpa using this
  | succ m ih =>
    intro f
    refine ih (fun γ => scalarCommutator (L γ) f) fun b => ?_
    convert h b f using 1
    ext a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      scalarCommutator_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_assoc]

end DerivedGeometry.CoordinateSystem

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- A bidifferential operator with its first argument fixed. -/
def Bidifferential.left (Φ : Bidifferential X U) (a : Γ(X.left, U)) : differentialOperatorsOn X U :=
  ⟨fun V => Φ.1 V (restrictSections X V.2 a),
    fun V W h b => by rw [Φ.2.1 V W h, restrictSections_restrictSections],
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x hx
      exact ⟨W, hW, n, fun V hV => (hn V hV _).1⟩⟩

/-- A bidifferential operator with its second argument fixed. -/
def Bidifferential.right (Φ : Bidifferential X U) (b : Γ(X.left, U)) :
    differentialOperatorsOn X U :=
  ⟨fun V => (Φ.1 V).flip (restrictSections X V.2 b),
    fun V W h a => by
      change restrictSections X h (Φ.1 V a (restrictSections X V.2 b)) = _
      rw [Φ.2.1 V W h, restrictSections_restrictSections]
      rfl,
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x hx
      exact ⟨W, hW, n, fun V hV => (hn V hV _).2⟩⟩

/-- On an affine open operators on a smaller basic open agreeing on the functions agree. -/
theorem operator_ext_basicOpen (hU : IsAffineOpen U) (g : Γ(X.left, U))
    {P Q : differentialOperatorsOn X (X.left.basicOpen g)}
    (h : ∀ a : Γ(X.left, U), P.1 ⟨_, le_rfl⟩ (restrictSections X (X.left.basicOpen_le g) a) =
      Q.1 ⟨_, le_rfl⟩ (restrictSections X (X.left.basicOpen_le g) a)) : P = Q := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  refine evalOperators_injective X (hU.basicOpen g) (Subtype.ext (sub_eq_zero.1 ?_))
  obtain ⟨m, hm⟩ := exists_isDifferentialOperatorLE X (hU.basicOpen g).isCompact (P - Q)
  refine ((hm ⟨_, le_rfl⟩).restrictScalars (A := Γ(X.left, U))).eq_zero_of_localization
    (Submonoid.powers g) (fun a ha b hb => ?_) fun a => sub_eq_zero.2 (h a)
  rw [Algebra.smul_def] at hb
  exact (IsLocalization.map_units _ (⟨a, ha⟩ : Submonoid.powers g)).mul_right_eq_zero.1 hb

/-- **On an affine open two bidifferential operators agree once they agree on its functions.** -/
theorem bidifferential_ext (hU : IsAffineOpen U) {Φ Ψ : Bidifferential X U}
    (h : ∀ a b : Γ(X.left, U), Φ.1 ⟨U, le_rfl⟩ a b = Ψ.1 ⟨U, le_rfl⟩ a b) : Φ = Ψ := by
  have hl (a : Γ(X.left, U)) : Φ.left a = Ψ.left a :=
    evalOperators_injective X hU <| Subtype.ext <| LinearMap.ext fun b => by
      change Φ.1 ⟨U, le_rfl⟩ (restrictSections X le_rfl a) b =
        Ψ.1 ⟨U, le_rfl⟩ (restrictSections X le_rfl a) b
      rw [restrictSections_self, h]
  refine Bidifferential.ext fun V a b => sections_ext_nhds X fun x hx => ?_
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (V.2 hx)
  refine ⟨_, hgV, hxg, ?_⟩
  rw [Φ.2.1 V ⟨_, X.left.basicOpen_le g⟩ hgV, Ψ.2.1 V ⟨_, X.left.basicOpen_le g⟩ hgV]
  have e := operator_ext_basicOpen hU g
    (P := (restrictBidifferential (X.left.basicOpen_le g) Φ).right (restrictSections X hgV b))
    (Q := (restrictBidifferential (X.left.basicOpen_le g) Ψ).right (restrictSections X hgV b))
    fun a' => LinearMap.congr_fun
      (congrArg (fun P : differentialOperatorsOn X U => P.1 ⟨_, X.left.basicOpen_le g⟩) (hl a'))
      (restrictSections X (le_refl _) (restrictSections X hgV b))
  have e' := LinearMap.congr_fun (congrArg (fun P : differentialOperatorsOn X
    (X.left.basicOpen g) => P.1 ⟨_, le_rfl⟩) e) (restrictSections X hgV a)
  change Φ.1 ⟨_, X.left.basicOpen_le g⟩ _ (restrictSections X (le_refl _) _) =
    Ψ.1 ⟨_, X.left.basicOpen_le g⟩ _ (restrictSections X (le_refl _) _) at e'
  rwa [restrictSections_self] at e'

variable (U) in
/-- Pairs of operators before multiplication. -/
abbrev mulPrecomp : BiOperators X U →ₗ[k] Bidifferential X U :=
  (LinearMap.applyₗ (bidifferentialMul X U)).comp (bidifferentialPrecomp U)

/-- The values of multiplication after a pair. -/
theorem mulPrecomp_tmul_apply (P Q : differentialOperatorsOn X U)
    (V : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, V.1)) :
    (mulPrecomp U (P ⊗ₜ[k] Q)).1 V a b = P.1 V a * Q.1 V b :=
  bidifferentialPrecomp_tmul_apply P Q _ V a b

/-- Multiplication after pairs commutes with restriction. -/
theorem restrictBidifferential_mulPrecomp {U' : X.left.Opens} (h : U' ≤ U) (E : BiOperators X U) :
    restrictBidifferential h (mulPrecomp U E) = mulPrecomp U' (restrictBiOperators X h E) :=
  DFunLike.congr_fun (restrictBidifferential_precomp h E) (bidifferentialMul X U)

/-- `f ⊗ 1 - 1 ⊗ f` before multiplication is zero. -/
theorem mulPrecomp_mulOn_sub (f : Γ(X.left, U)) :
    mulPrecomp U (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) = 0 := by
  rw [map_sub, sub_eq_zero]
  refine Bidifferential.ext fun V a b => ?_
  rw [mulPrecomp_tmul_apply, mulPrecomp_tmul_apply]
  exact (mul_assoc (restrictSections X V.2 f) a b).trans
    (mul_left_comm (restrictSections X V.2 f) a b)

variable (X U) in
/-- The combinations from the left of the `f ⊗ 1 - 1 ⊗ f`, `f` running over the functions. -/
abbrev diagonalIdeal : AddSubgroup (BiOperators X U) :=
  ⨆ f : Γ(X.left, U),
    (AddMonoidHom.mulLeft (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f : BiOperators X U)).range

/-- Combinations of the `f ⊗ 1 - 1 ⊗ f` give zero. -/
theorem mulPrecomp_eq_zero_of_mem {E : BiOperators X U} (hE : E ∈ diagonalIdeal X U) :
    mulPrecomp U E = 0 := by
  have h : diagonalIdeal X U ≤ (mulPrecomp U).toAddMonoidHom.ker := iSup_le fun f => by
    rintro _ ⟨E, rfl⟩
    change bidifferentialPrecomp U (_ * E) (bidifferentialMul X U) = 0
    rw [bidifferentialPrecomp_mul]
    exact (congrArg (bidifferentialPrecomp U E) (mulPrecomp_mulOn_sub f)).trans (map_zero _)
  exact h hE

end Ring

section Field

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The pair of operators of a family of coefficients. -/
abbrev pairOfCoefficients :
    MvPolynomial (Fin n) (MvPolynomial (Fin n) Γ(X.left, U)) →+ BiOperators X U :=
  (differentialFrameOn X hU c).pairNormalForm k

/-- The values on `U` of multiplication after the pair of coefficients. -/
theorem mulPrecomp_pairOfCoefficients_apply
    (q : MvPolynomial (Fin n) (MvPolynomial (Fin n) Γ(X.left, U))) (a b : Γ(X.left, U)) :
    (mulPrecomp U (pairOfCoefficients hU c q)).1 ⟨U, le_rfl⟩ a b =
      c.operator (AddMonoidAlgebra.map (S := Γ(X.left, U))
        ((LinearMap.applyₗ a).toAddMonoidHom.comp c.operator.toAddMonoidHom) q) b := by
  induction q using MvPolynomial.induction_on' with
  | monomial β p =>
    rw [DifferentialFrame.pairNormalForm_monomial, mulPrecomp_tmul_apply,
      show ((differentialFrameOn X hU c).nf p).1 ⟨U, le_rfl⟩ = c.operator p from
        evalOperators_nf hU c p,
      ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.map_single,
      MvPolynomial.single_eq_monomial, CoordinateSystem.operator_monomial]
    refine congrArg (c.operator p a * ·) ?_
    rw [← one_smul Γ(X.left, U) (c.derivMonomial β), ← CoordinateSystem.operator_monomial,
      ← evalOperators_nf hU c, DifferentialFrame.nf_monomial, map_one, one_mul]
    rfl
  | add q q' hq hq' =>
    rw [AddMonoidAlgebra.map_add]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hq hq').trans
      (LinearMap.congr_fun (map_add c.operator _ _) b).symm)
    exact congrArg (fun Ψ : Bidifferential X U => Ψ.1 ⟨U, le_rfl⟩ a b)
      ((congrArg (mulPrecomp U) ((pairOfCoefficients hU c).map_add q q')).trans
        ((mulPrecomp U).map_add _ _))

/-- The coefficients are unique. -/
theorem mulPrecomp_pairOfCoefficients_injective :
    Function.Injective fun q => mulPrecomp U (pairOfCoefficients hU c q) := by
  let Ψ := (mulPrecomp U).toAddMonoidHom.comp (pairOfCoefficients hU c)
  refine (injective_iff_map_eq_zero Ψ).2 fun q hq => MvPolynomial.ext _ _ fun β => ?_
  refine c.operator_injective (LinearMap.ext fun a => ?_)
  rw [coeff_zero, map_zero, LinearMap.zero_apply]
  have e : AddMonoidAlgebra.map (S := Γ(X.left, U))
      ((LinearMap.applyₗ a).toAddMonoidHom.comp c.operator.toAddMonoidHom) q = 0 :=
    c.operator_injective <| LinearMap.ext fun b => by
      rw [← mulPrecomp_pairOfCoefficients_apply hU c, map_zero, LinearMap.zero_apply]
      exact congr(($hq).1 ⟨U, le_rfl⟩ a b)
  exact congrArg (coeff β) e

include hU c in
/-- **Every bidifferential operator is multiplication after a pair of operators.** -/
theorem mulPrecomp_surjective (Φ : Bidifferential X U) : ∃ E, mulPrecomp U E = Φ := by
  classical
  -- a bound on the orders in both arguments
  choose W hW N hN using Φ.2.2
  obtain ⟨t, ht⟩ := hU.isCompact.elim_finite_subcover (fun x : U => (W x x.2 : Set X.left))
    (fun x => (W x x.2).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hW x hx⟩
  let m := t.sup fun x => N x x.2
  have hp : ∀ V ≤ U, ∀ y ∈ V, ∃ T ≤ V, y ∈ T ∧ ∃ x ∈ t, T ≤ W x.1 x.2 := fun V hV y hy => by
    obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.1 (ht (hV hy))
    exact ⟨V ⊓ W x x.2, inf_le_left, ⟨hy, hx⟩, x, hxt, inf_le_right⟩
  let Φ₀ := Φ.1 ⟨U, le_rfl⟩
  have hl (a : Γ(X.left, U)) : IsDifferentialOperatorLE Γ(X.left, U) m (Φ₀ a) := by
    have := isDifferentialOperatorLE_of_basis X (Φ.left a).2.1 _ hp
      (fun V ⟨x, hxt, hx⟩ => ((hN x x.2 V hx _).1).mono
        (Finset.le_sup (f := fun x : U => N x x.2) hxt)) ⟨U, le_rfl⟩
    change IsDifferentialOperatorLE _ m (Φ₀ (restrictSections X le_rfl a)) at this
    rwa [restrictSections_self] at this
  have hr (b : Γ(X.left, U)) : IsDifferentialOperatorLE Γ(X.left, U) m (Φ₀.flip b) := by
    have := isDifferentialOperatorLE_of_basis X (Φ.right b).2.1 _ hp
      (fun V ⟨x, hxt, hx⟩ => ((hN x x.2 V hx _).2).mono
        (Finset.le_sup (f := fun x : U => N x x.2) hxt)) ⟨U, le_rfl⟩
    change IsDifferentialOperatorLE _ m (Φ₀.flip (restrictSections X le_rfl b)) at this
    rwa [restrictSections_self] at this
  -- the coefficients of `Φ (a, -)`
  choose p hpdeg hpe using fun a => c.isDifferentialOperatorLE_iff.1 (hl a)
  let S := (Finsupp.finite_of_degree_le (σ := Fin n) m).toFinset
  let L (β : Fin n →₀ ℕ) : Module.End k Γ(X.left, U) :=
    { toFun := fun a => coeff β (p a)
      map_add' := fun a a' => by
        rw [← coeff_add]
        exact congrArg (coeff β) (c.operator_injective (by rw [map_add, hpe, hpe, hpe, map_add]))
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← algebraMap_smul Γ(X.left, U) r (coeff β (p a)), ← coeff_smul]
        exact congrArg (coeff β) (c.operator_injective (by
          rw [map_smul c.operator, hpe, hpe, map_smul Φ₀, algebraMap_smul])) }
  have hval (a b : Γ(X.left, U)) : ∑ β ∈ S, L β a * c.derivMonomial β b = Φ₀ a b := by
    rw [← c.operator_sum_monomial S (fun β => L β a) b, ← hpe a]
    refine congrArg (fun q => c.operator q b) ?_
    conv_rhs => rw [(p a).as_sum]
    refine (Finset.sum_subset (fun β hβ => ?_) fun β _ hβ => ?_).symm
    · exact (Set.Finite.mem_toFinset _).2 ((le_totalDegree hβ).trans (hpdeg a))
    · rw [show L β a = 0 from notMem_support_iff.1 hβ, monomial_zero]
  have hL (β : Fin n →₀ ℕ) (hβ : β ∈ S) : ∃ q, c.operator q = L β :=
    c.mem_differentialOperators_iff.1 ⟨m, c.isDifferentialOperatorLE_coefficients S L (fun b => by
      convert hr b using 1
      ext a
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.flip_apply, hval]) hβ⟩
  choose q hq using hL
  refine ⟨pairOfCoefficients hU c (∑ β ∈ S.attach, monomial β.1 (q β.1 β.2)),
    bidifferential_ext hU fun a b => ?_⟩
  rw [mulPrecomp_pairOfCoefficients_apply]
  refine Eq.trans ?_ (hval a b)
  rw [← c.operator_sum_monomial S (fun β => L β a) b]
  refine congrArg (fun r => c.operator r b) ?_
  let ev := (LinearMap.applyₗ a).toAddMonoidHom.comp c.operator.toAddMonoidHom
  change AddMonoidAlgebra.map (S := Γ(X.left, U)) ev _ = _
  rw [AddMonoidAlgebra.map_sum, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← MvPolynomial.single_eq_monomial]
  refine (AddMonoidAlgebra.map_single ev _ _).trans ?_
  exact congrArg (monomial β.1) (congr(($(hq β.1 β.2)) a))

include hU c in
/-- Modulo the diagonal ideal every pair has coefficients. -/
theorem mem_diagonalIdeal_sup_range (E : BiOperators X U) :
    E ∈ diagonalIdeal X U ⊔ (pairOfCoefficients hU c).range := by
  have h := DifferentialFrame.mem_diagonal_sup_range (k := k) (differentialFrameOn X hU c) E
  simp only [DifferentialFrame.diagonal, coe_differentialFrameOn_coeff] at h
  exact h

include hU c in
/-- **The annihilator of multiplication.** -/
theorem mulPrecomp_eq_zero_iff {E : BiOperators X U} :
    mulPrecomp U E = 0 ↔ E ∈ diagonalIdeal X U := by
  refine ⟨fun h => ?_, mulPrecomp_eq_zero_of_mem⟩
  obtain ⟨j, hj, _, ⟨q, rfl⟩, rfl⟩ :=
    AddSubgroup.mem_sup.1 (mem_diagonalIdeal_sup_range hU c E)
  rw [map_add, mulPrecomp_eq_zero_of_mem hj, zero_add] at h
  have : q = 0 := mulPrecomp_pairOfCoefficients_injective hU c (h.trans (by simp))
  rwa [this, map_zero, add_zero]

end Field

end ClassicalLanglands

end
