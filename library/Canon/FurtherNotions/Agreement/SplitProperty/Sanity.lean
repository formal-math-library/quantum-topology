import Canon.FurtherNotions.Agreement.SplitProperty
import Canon.Lemmas.Checks.Quantum.PureStateIrreducible
import Canon.Lemmas.FurtherNotions.Agreement.SplitProperty
import Canon.Lemmas.Quantum.Lattice.BellChain
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra

/-!
# Tests for the split property of the source

* One GNS triple stands for all, and the left half-chain gives the same notion.
* A pure state has the property exactly when it is quasi-equivalent to the product of its two
  restrictions, the form in which the library defines the notion.
* The restriction to the right half-chain of such a state has an irreducible representation
  quasi-equivalent to its GNS representation.
* The state of all sites in the first basis vector has the property, and so has every state of the
  form `a ↦ ω (b* a b)` for a state `ω` with the property and `b` in the algebra of the chain: a
  maximally entangled pair across the cut is an example.
* The pure state in which every site is maximally entangled with its mirror image does not have it.
-/

namespace FurtherNotions.SplitPropertyTest

universe u

open Quantum.Lattice
open scoped InnerProductSpace ComplexOrder

section general

variable {d : ℤ → ℕ} {A : Type u} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp d X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra d ι} {ω : A →ₗ[ℂ] ℂ}

/-- A pure state has the property exactly when it is quasi-equivalent to the product of its
restrictions to the two half-chains. -/
theorem hasSplitProperty_iff_isSplit :
    HasSplitProperty hι ω ↔ CStarAlgebra.IsPureState ω ∧ hι.IsSplit (Set.Ici 0) ω :=
  hasSplitProperty_iff

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- One GNS triple of the restriction to the right half-chain stands for all. -/
theorem hasSplitProperty_iff_of_isGNSTriple (hω : CStarAlgebra.IsPureState ω)
    {σ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Θ) :
    HasSplitProperty hι ω ↔ σ.generatedVonNeumannAlgebra.IsTypeI :=
  hasSplitProperty_iff_isSplit.trans
    ((and_iff_right hω).trans (IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ))

/-- The left half-chain gives the same notion. -/
theorem hasSplitProperty_iff_left (hω : CStarAlgebra.IsPureState ω)
    {σ : hι.regionAlgebra (Set.Iio 0) →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion (Set.Iio 0) ω) Θ) :
    HasSplitProperty hι ω ↔ σ.generatedVonNeumannAlgebra.IsTypeI :=
  hasSplitProperty_iff_isSplit.trans ((and_iff_right hω).trans
    ((isSplit_Ici_iff_isSplit_Iio hι).trans (IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ)))

/-- The restriction to the right half-chain has an irreducible representation quasi-equivalent to
its GNS representation. -/
theorem exists_isIrreducibleRep (h : HasSplitProperty hι ω)
    {σ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)} {Θ : K}
    (hσ : σ.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Θ) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (ρ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (L →L[ℂ] L)),
      ρ.IsIrreducibleRep ∧ ρ.IsQuasiEquivalent σ :=
  (hasSplitProperty_iff_isSplit.mp h).2.exists_isIrreducibleRep h.1 hσ

/-- An element `b` of the algebra of the chain changes a state with the property into another one:
it creates no more than finite entanglement. -/
theorem hasSplitProperty_conj (h : HasSplitProperty hι ω) {b : A} (hb : ω (star b * b) = 1)
    {ω' : A →ₗ[ℂ] ℂ} (hω' : ∀ a, ω' a = ω (star b * a * b)) : HasSplitProperty hι ω' := by
  obtain ⟨H, _, _, _, π, Ω, hπ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState h.1.1
  have hirr := h.1.isIrreducibleRep hπ
  have hv : ∀ a, ⟪π b Ω, π a (π b Ω)⟫_ℂ = ω' a := fun a => by
    rw [hω', mul_assoc, ← hπ.inner_apply_apply, map_mul]
    rfl
  have h0 : π b Ω ≠ 0 := fun h0 => by
    have h1 := hv 1
    rw [h0, inner_zero_left, hω', mul_one, hb] at h1
    exact zero_ne_one h1
  have hπ' : π.IsGNSTriple ω' (π b Ω) := ⟨hv, hirr.denseRange_apply h0⟩
  have hs : CStarAlgebra.IsState ω' := ⟨fun a => by
    rw [hω', show star b * (star a * a) * b = star (a * b) * (a * b) by
      rw [star_mul]; simp only [mul_assoc]]
    exact h.1.1.apply_star_mul_self_nonneg _, by rw [hω', mul_one, hb]⟩
  obtain ⟨L, _, _, _, σ, Θ, hσ⟩ := exists_isGNSTriple_restrictRegion hι (Set.Ici 0) hs
  refine ⟨(Checks.PureStates.isPureState_iff hπ' hs).mpr hirr, L, _, _, _, σ, Θ, hσ, ?_⟩
  obtain ⟨e, -⟩ := StarAlgHom.isQuasiEquivalent_of_vectorFunctional
    (π'' := π.comp (hι.regionAlgebra (Set.Ici 0)).subtype)
    (IsQuasiLocalAlgebra.isFactorB_restrict hirr) hσ (hσ.ne_zero (by exact hs.apply_one)) (π b Ω)
    fun c => (hv (c : A)).symm
  exact ((hasSplitProperty_iff_isSplit.mp h).2.isTypeI_restrict h.1 hπ).of_starAlgEquiv e

/-- The state of all sites in the first basis vector has the property. -/
theorem exists_hasSplitProperty_product {n : ℕ} [NeZero n]
    {κ : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    (hκ : IsQuasiLocalAlgebra (fun _ => n) κ) :
    ∃ φ : A →ₗ[ℂ] ℂ, (∀ X a, φ (κ X a) = opMatrix a (fun _ => 0) fun _ => 0) ∧
      HasSplitProperty hκ φ := by
  obtain ⟨φ, hφ⟩ := exists_isVacuum hκ
  exact ⟨φ, hφ.apply_local, hasSplitProperty_iff_isSplit.mpr ⟨hφ.isPureState hκ, hφ.isSplit hκ _⟩⟩

end general

section pairs

open Quantum.Lattice.BellChain

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)

/-- A maximally entangled pair across the cut leaves the property. -/
theorem exists_hasSplitProperty_pair : ∃ ω : A →ₗ[ℂ] ℂ, HasSplitProperty hι ω ∧
    ω (pairOp ι flipSign 0) = 1 ∧ ω (pairOp ι flipBit 0) = 1 := by
  obtain ⟨hZ, hX, hZs, hXs, hZX⟩ := flip_relations
  obtain ⟨φ, hφ⟩ := exists_isVacuum hι
  have hval : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, φ (pairOp ι M 0) = M 0 0 * M 0 0 := fun M => by
    have h1 : ∀ x : ℤ, opMatrix (productOp fun _ => M : VolumeOp (fun _ : ℤ => 2) {x})
        (fun _ => 0) (fun _ => 0) = M 0 0 := fun x => by
      rw [opMatrix_productOp]
      simp
    refine (hφ.apply_mul _ _ (hι.commute_apply (by simp) _ _)).trans ?_
    rw [h1]
    exact congrArg _ ((hφ.apply_local _ _).trans (h1 _))
  set S := pairOp ι flipBit 0
  set T := pairOp ι flipSign 0
  obtain ⟨hSs, hSS⟩ : star S = S ∧ S * S = 1 := pairOp_relations hι hX hXs 0
  have hTS : Commute T S := commute_pairOp hι 0 0 _ _ (.inr (.inr hZX))
  set b : A := ((√2 : ℝ)⁻¹ : ℂ) • (1 + S)
  have hbs : star b = b := by simp [b, star_smul, hSs]
  have hbb : b * b = 1 + S := by
    have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, hSS,
      show 1 + S + (S + 1) = (2 : ℂ) • (1 + S) by rw [two_smul]; abel, smul_smul, h2, one_smul]
  have hbc : ∀ x : A, Commute x S → star b * x * b = x * (1 + S) := fun x hx => by
    rw [hbs, ← hbb, ← mul_assoc,
      (((Commute.one_right x).add_right hx).smul_right ((√2 : ℝ)⁻¹ : ℂ)).eq]
  have hφS : φ S = 0 := by rw [hval]; simp [flipBit]
  refine ⟨φ.comp ((LinearMap.mulRight ℂ b).comp (LinearMap.mulLeft ℂ (star b))),
    hasSplitProperty_conj (hasSplitProperty_iff_isSplit.mpr ⟨hφ.isPureState hι, hφ.isSplit hι _⟩)
      (b := b) ?_ fun a => rfl, ?_, ?_⟩
  · rw [hbs, hbb, map_add, hφS, add_zero, hφ.isState.apply_one]
  · have h3 : T * S = pairOp ι (flipSign * flipBit) 0 := by
      rw [pairOp, siteOp_mul, siteOp_mul]
      exact (commute_siteOp hι (by simp) _ _).mul_mul_mul_comm _ _
    change φ (star b * T * b) = 1
    rw [hbc T hTS, mul_add, mul_one, map_add, h3, hval, hval]
    simp [flipSign, flipBit]
  · change φ (star b * S * b) = 1
    rw [hbc S (Commute.refl S), mul_add, mul_one, hSS, map_add, hφS, zero_add,
      hφ.isState.apply_one]

/-- Infinitely many maximally entangled pairs across the cut destroy it. -/
theorem not_hasSplitProperty_pairs {ω : A →ₗ[ℂ] ℂ}
    (h : ∀ m, ω (pairOp ι flipSign m) = 1 ∧ ω (pairOp ι flipBit m) = 1) :
    ¬ HasSplitProperty hι ω := fun hs =>
  not_isSplit_of_stabilised hι hs.1 h (hasSplitProperty_iff_isSplit.mp hs).2

/-- Some pure state of the qubit chain does not have the property. -/
theorem exists_isPureState_not_hasSplitProperty :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω ∧ ¬ HasSplitProperty hι ω := by
  obtain ⟨ω, hω, h⟩ := exists_isPureState_stabilised hι
  exact ⟨ω, hω, not_hasSplitProperty_pairs hι h⟩

/-- A proper mixture of two states does not have the property. -/
theorem not_hasSplitProperty_mixture {ω φ : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    (hφ : CStarAlgebra.IsState φ) (h : ω ≠ φ) :
    ¬ HasSplitProperty hι ((2⁻¹ : ℝ) • ω + (2⁻¹ : ℝ) • φ) := fun hs => by
  have h2 := hs.1.2 hω hφ ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  refine h (LinearMap.ext fun a => ?_)
  have h3 := LinearMap.congr_fun h2 a
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul] at h3
  push_cast at h3
  linear_combination 2 * h3

/-- There is a qubit chain, and it has pure states of both kinds. -/
theorem exists_chain : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (hι : IsQuasiLocalAlgebra _ ι),
    (∃ ω, HasSplitProperty hι ω) ∧
      ∃ ω, CStarAlgebra.IsPureState ω ∧ ¬ HasSplitProperty hι ω := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (fun _ : ℤ => 2) fun _ => one_le_two
  obtain ⟨ω, -, hω⟩ := exists_hasSplitProperty_product hι
  exact ⟨A, _, ι, hι, ⟨ω, hω⟩, exists_isPureState_not_hasSplitProperty hι⟩

end pairs

end FurtherNotions.SplitPropertyTest
