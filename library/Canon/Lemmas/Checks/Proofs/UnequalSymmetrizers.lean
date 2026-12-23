import Canon.Lemmas.FurtherTheory.ClassicalLimit.SpecialisationIso
import Canon.Lemmas.FurtherTheorems.SymmetricPair.Enveloping
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Symmetrised

/-!
# Symmetric pairs whose diagram involution changes the symmetrizers

At `q = 1` the subalgebra `B` of a quantum symmetric pair gives the enveloping algebra `U(𝔨)` of the
fixed points of the involution when `τ` preserves the symmetrizers. For `A₁ × A₁` with the
symmetrizers one and two and the exchange of the nodes it does not: `K_0 K_1⁻¹` lies in `B`, and the
class of `(K_0 K_1⁻¹ - 1) / (q - 1)` is `h_0 - 2 h_1`, which is no element of `U(𝔨)`.

## Main results

* `Checks.UnequalSymmetrizers.image_ne_adjoin`: the image is not `U(𝔨)`, for all parameters.
* `Checks.UnequalSymmetrizers.exists_image_ne_adjoin`: the pair, its parameters, the specialisation
  and the involution exist.
-/

open QuantumGroup QuantumGroup.CartanDatum FurtherTheory.ClassicalLimit
open Finsupp (single)

noncomputable section

namespace Checks.UnequalSymmetrizers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `A₁ × A₁` with the symmetrizers one and two. -/
def datum : CartanDatum (Fin 2) where
  cartan := !![2, 0; 0, 2]
  d := ![1, 2]
  cartan_diag := by decide
  cartan_nonpos := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  d_pos := by decide
  symm := by decide

/-- The exchange of the two nodes. -/
abbrev swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The datum is of finite type. -/
theorem isFiniteType : datum.IsFiniteType := fun β hβ => by
  have h : datum.rootNorm β = 2 * β 0 ^ 2 + 4 * β 1 ^ 2 := by
    simp [rootNorm, CartanDatum.form, toWeight, simpleRoot, datum, Fin.sum_univ_two]
    ring
  rw [h]
  by_cases h0 : β 0 = 0
  · have h1 : β 1 ≠ 0 := fun h1 => hβ (by ext i; fin_cases i; exacts [h0, h1])
    positivity
  · positivity

/-- The longest words without letters are empty. -/
theorem eq_nil {w : List (Fin 2)} (hw : datum.IsLongestWordIn ∅ w) : w = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun i hi => hw.1 i hi

/-- The empty set with the exchange is an admissible pair. -/
theorem isAdmissiblePair : datum.IsAdmissiblePair ∅ swap where
  isDiagramAutomorphism := ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  involutive := Equiv.swap_apply_self 0 1
  apply_mem_iff _ := Iff.rfl
  exists_isLongestWordIn := ⟨[], by simp, isReducedWord_nil datum, fun w hw _ => by
    rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => hw i hi]⟩
  wordProd_single _ _ j hj := absurd hj (Set.notMem_empty j)
  even_corootSum w hw i _ _ := by
    obtain rfl := eq_nil hw
    simp [corootSum]

/-- The word used for the empty set. -/
theorem longestWordOf_eq : datum.longestWordOf ∅ = [] :=
  eq_nil (datum.isLongestWordIn_longestWordOf isAdmissiblePair.exists_isLongestWordIn)

/-- The character one is twisting. -/
theorem isTwistingCharacter (k : Type*) [Field k] :
    datum.IsTwistingCharacter ∅ swap (1 : Fin 2 → k) := by
  refine ⟨isAdmissiblePair, fun _ => one_ne_zero, fun _ _ => rfl, fun i _ _ => ?_⟩
  rw [longestWordOf_eq]
  simp [corootSum]

/-- The difference of the simple roots is fixed by `Θ`. -/
theorem satakeTheta_eq :
    datum.satakeTheta ∅ swap (single 0 1 + single 1 (-1)) = single 0 1 + single 1 (-1) := by
  rw [satakeTheta, longestWordOf_eq]
  simp only [thetaWord, wordProd_nil, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp

/-- The involution carries each `h_i` to the opposite of the other. -/
theorem apply_H {σ : Fin 2 → ℂ}
    {θ : Matrix.ToLieAlgebra ℂ datum.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ datum.cartan}
    (hθ : datum.IsSymmetricPairInvolution ∅ swap σ θ) (i : Fin 2) :
    θ (datum.serreGenerator (.H i)) = -datum.serreGenerator (.H (swap i)) := by
  obtain ⟨-, -, ω, π, a, T, hω, hπ, ha, -, h⟩ := hθ
  have := h [] (by
    have := datum.isLongestWordIn_longestWordOf isAdmissiblePair.exists_isLongestWordIn
    rwa [longestWordOf_eq] at this) (datum.serreGenerator (.H i))
  rw [this, List.foldr_nil, (hω i).2.2, map_neg, (hπ i).2.2, map_neg, (ha _).2.2]

/-- `h_0 - 2 h_1` does not lie in the enveloping algebra of the fixed points. -/
theorem notMem_adjoin {σ : Fin 2 → ℂ}
    {θ : Matrix.ToLieAlgebra ℂ datum.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ datum.cartan}
    (hθ : datum.IsSymmetricPairInvolution ∅ swap σ θ) :
    Enveloping.h datum 0 - (2 : ℂ) • Enveloping.h datum 1 ∉
      Algebra.adjoin ℂ {z : datum.Enveloping | ∃ x, θ x = x ∧
        z = (UniversalEnvelopingAlgebra.ι ℂ x : datum.Enveloping)} := by
  intro h
  have hι (a b : ℂ) : Enveloping.ι datum (a • datum.serreGenerator (.H 0) +
      b • datum.serreGenerator (.H 1)) = a • Enveloping.h datum 0 + b • Enveloping.h datum 1 := by
    rw [map_add, map_smul, map_smul]
    rfl
  have hx : θ ((1 : ℂ) • datum.serreGenerator (.H 0) + (-2 : ℂ) • datum.serreGenerator (.H 1)) =
      (2 : ℂ) • datum.serreGenerator (.H 0) + (-1 : ℂ) • datum.serreGenerator (.H 1) := by
    rw [map_add, map_smul, map_smul, apply_H hθ, apply_H hθ, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    module
  have e : Enveloping.ι datum (θ _) = Enveloping.ι datum _ :=
    FurtherTheorems.SymmetricPair.ι_apply_eq_of_mem_adjoin θ
      (show Enveloping.ι datum ((1 : ℂ) • datum.serreGenerator (.H 0) +
        (-2 : ℂ) • datum.serreGenerator (.H 1)) ∈ _ by
          rwa [hι, one_smul, neg_smul, ← sub_eq_add_neg])
  rw [hx, hι, hι] at e
  refine one_ne_zero (Fintype.linearIndependent_iff.1
    (FurtherTheorems.SymmetricPair.linearIndependent_h isFiniteType) (fun _ => 1) ?_ 0)
  rw [Fin.sum_univ_two]
  linear_combination (norm := module) e

/-- **The image of `B` at `q = 1` is not the enveloping algebra of the fixed points**, whatever the
twisting characters and the parameters are. -/
theorem image_ne_adjoin (σ' : {σ : Fin 2 → RatFunc ℂ // datum.IsTwistingCharacter ∅ swap σ})
    (c s : {i // i ∉ (∅ : Set (Fin 2))} → RatFunc ℂ)
    {φ : Uq.ClassicalSpecialisation datum ≃ₐ[ℂ] datum.Enveloping}
    (hφ : ∀ x, φ (Uq.specialise datum (Uq.classicalGenerator datum x)) =
      (UniversalEnvelopingAlgebra.ι ℂ (datum.serreGenerator x) : datum.Enveloping))
    {σ : Fin 2 → ℂ}
    {θ : Matrix.ToLieAlgebra ℂ datum.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ datum.cartan}
    (hθ : datum.IsSymmetricPairInvolution ∅ swap σ θ) :
    (fun x => φ (Uq.specialise datum x)) '' {x |
        (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice datum)) ∈
        Uq.symmetricPairSubalgebra (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) datum ∅ swap σ' c s} ≠
      (Algebra.adjoin ℂ {z : datum.Enveloping | ∃ x, θ x = x ∧
        z = (UniversalEnvelopingAlgebra.ι ℂ x : datum.Enveloping)} : Set datum.Enveloping) := by
  intro h
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation isFiniteType
  obtain ⟨ψ, hψ⟩ := hsp.exists_algEquiv
  obtain rfl : φ = ψ := Uq.specialise_algEquiv_ext fun x =>
    (hφ x).trans ((hψ _).trans (hsp.apply_classicalGenerator x)).symm
  let β : Fin 2 →₀ ℤ := single 0 1 + single 1 (-1)
  have hβ : φ (Uq.specialise datum ⟨_, Uq.smul_K_sub_one_mem_classicalForm β⟩) =
      Enveloping.h datum 0 - (2 : ℂ) • Enveloping.h datum 1 := by
    rw [hψ, hsp.apply_smul_K_sub_one, Fin.sum_univ_two, show datum.d 0 = 1 from rfl,
      show datum.d 1 = 2 from rfl]
    simp [β, sub_eq_add_neg]
  refine notMem_adjoin hθ (hβ ▸ h.le ⟨_, Subalgebra.smul_mem (Uq.symmetricPairSubalgebra _ _ datum ∅
    swap σ' c s) (sub_mem (Algebra.subset_adjoin ?_) (one_mem _)) _, rfl⟩)
  exact Or.inl (Or.inr ⟨β, satakeTheta_eq, rfl⟩)

/-- The parameters one and zero are admissible. -/
theorem isAdmissibleParameters (k : Type*) [Field k] :
    datum.IsAdmissibleParameters ∅ swap (1 : {i // i ∉ (∅ : Set (Fin 2))} → k) 0 :=
  ⟨fun _ => one_ne_zero, fun _ _ _ _ _ => rfl, fun _ h => absurd rfl h⟩

/-- **The condition on the symmetrizers is needed.** All other hypotheses hold for the datum, with
the parameters one and zero, and the image of `B` is not `U(𝔨)`. -/
theorem exists_image_ne_adjoin :
    datum.IsFiniteType ∧ datum.IsAdmissiblePair ∅ swap ∧
      datum.IsAdmissibleParameters ∅ swap (1 : {i // i ∉ (∅ : Set (Fin 2))} → RatFunc ℂ) 0 ∧
      ∃ (φ : Uq.ClassicalSpecialisation datum ≃ₐ[ℂ] datum.Enveloping)
        (θ : Matrix.ToLieAlgebra ℂ datum.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ datum.cartan),
        (∀ x, φ (Uq.specialise datum (Uq.classicalGenerator datum x)) =
          (UniversalEnvelopingAlgebra.ι ℂ (datum.serreGenerator x) : datum.Enveloping)) ∧
        datum.IsSymmetricPairInvolution ∅ swap 1 θ ∧
        (fun x => φ (Uq.specialise datum x)) '' {x |
            (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice datum)) ∈
            Uq.symmetricPairSubalgebra (RatFunc ℂ)
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) datum ∅ swap
              ⟨1, isTwistingCharacter _⟩ 1 0} ≠
          (Algebra.adjoin ℂ {z : datum.Enveloping | ∃ x, θ x = x ∧
            z = (UniversalEnvelopingAlgebra.ι ℂ x : datum.Enveloping)} : Set datum.Enveloping) := by
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation isFiniteType
  obtain ⟨φ, hφ⟩ := hsp.exists_algEquiv
  obtain ⟨θ, hθ, -⟩ := (isAdmissiblePair.existsUnique_involution_and_fixed_iff datum isFiniteType
    (isTwistingCharacter ℂ)).1
  have h (x) := (hφ _).trans (hsp.apply_classicalGenerator x)
  exact ⟨isFiniteType, isAdmissiblePair, isAdmissibleParameters _, φ, θ, h, hθ,
    image_ne_adjoin _ _ _ h hθ⟩

end Checks.UnequalSymmetrizers
