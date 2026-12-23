import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Moves
import Mathlib.Data.Finsupp.SMul

/-!
# Direct sums and base change of operators

Operators on free modules act on the direct sum of these modules. A homomorphism of rings carries
the matrix entries of operators on a free module to those of operators over the other ring.
-/

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

section DirectSum

variable {R κ : Type*} [CommRing R] {B : κ → Type*}

/-- The operator on a direct sum with given operators on the summands. -/
noncomputable def sigmaMap (φ : ∀ k, Module.End R (B k →₀ R)) :
    Module.End R ((Σ k, B k) →₀ R) :=
  linearCombination R fun p ↦ mapDomain (Sigma.mk p.1) (φ p.1 (single p.2 1))

/-- The action on the vectors of one summand. -/
lemma sigmaMap_mapDomain (φ : ∀ k, Module.End R (B k →₀ R)) (k : κ) (v : B k →₀ R) :
    sigmaMap φ (mapDomain (Sigma.mk k) v) = mapDomain (Sigma.mk k) (φ k v) := by
  have h : sigmaMap φ ∘ₗ lmapDomain R R (Sigma.mk k) = lmapDomain R R (Sigma.mk k) ∘ₗ φ k :=
    lhom_ext' fun b ↦ LinearMap.ext_ring (by simp [sigmaMap])
  exact LinearMap.congr_fun h v

/-- The action on the basis vectors. -/
lemma sigmaMap_single (φ : ∀ k, Module.End R (B k →₀ R)) (p : Σ k, B k) :
    sigmaMap φ (single p 1) = mapDomain (Sigma.mk p.1) (φ p.1 (single p.2 1)) := by
  rw [sigmaMap, linearCombination_single, one_smul]

/-- The operators on the summands act on the direct sum. -/
noncomputable def sigmaEnd :
    (∀ k, Module.End R (B k →₀ R)) →+* Module.End R ((Σ k, B k) →₀ R) where
  toFun := sigmaMap
  map_one' := lhom_ext' fun p ↦ LinearMap.ext_ring (by simp [sigmaMap_single])
  map_mul' φ ψ := lhom_ext' fun p ↦ LinearMap.ext_ring
    (by simp [sigmaMap_single, sigmaMap_mapDomain])
  map_zero' := lhom_ext' fun p ↦ LinearMap.ext_ring (by simp [sigmaMap_single])
  map_add' φ ψ := lhom_ext' fun p ↦ LinearMap.ext_ring (by simp [sigmaMap_single, mapDomain_add])

/-- The matrix entries in one summand. -/
lemma sigmaEnd_apply (φ : ∀ k, Module.End R (B k →₀ R)) (k : κ) (b b' : B k) :
    sigmaEnd φ (single ⟨k, b⟩ 1) ⟨k, b'⟩ = φ k (single b 1) b' :=
  (DFunLike.congr_fun (sigmaMap_single φ ⟨k, b⟩) _).trans
    (mapDomain_apply sigma_mk_injective _ b')

/-- The matrix entries between different summands. -/
lemma sigmaEnd_eq_zero (φ : ∀ k, Module.End R (B k →₀ R)) {p p' : Σ k, B k}
    (h : p' ∉ Set.range (Sigma.mk p.1)) : sigmaEnd φ (single p 1) p' = 0 :=
  (DFunLike.congr_fun (sigmaMap_single φ p) _).trans (mapDomain_of_notMem_range _ _ h)

/-- The nonzero matrix entries lead from each summand to itself. -/
lemma exists_of_sigmaEnd_ne_zero {φ : ∀ k, Module.End R (B k →₀ R)} {p p' : Σ k, B k}
    (h : sigmaEnd φ (single p 1) p' ≠ 0) :
    ∃ b', p' = ⟨p.1, b'⟩ ∧ φ p.1 (single p.2 1) b' ≠ 0 := by
  obtain ⟨b', rfl⟩ := not_not.1 fun hp ↦ h (sigmaEnd_eq_zero φ hp)
  exact ⟨b', rfl, fun h' ↦ h ((sigmaEnd_apply φ p.1 p.2 b').trans h')⟩

/-- Diagonal operators on the summands. -/
lemma sigmaEnd_diag (c : ∀ k, B k → R) :
    sigmaEnd (fun k ↦ diag (c k)) = diag fun p ↦ c p.1 p.2 :=
  lhom_ext' fun p ↦ LinearMap.ext_ring ((sigmaMap_single (fun k ↦ diag (c k)) p).trans (by
    rw [diag_single, mapDomain_single, LinearMap.comp_apply, lsingle_apply, diag_single]))

/-- Operators on a direct sum are determined by the operators on the summands. -/
lemma sigmaEnd_injective : Function.Injective (sigmaEnd (R := R) (B := B)) := fun φ ψ h ↦
  funext fun k ↦ lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ by
    have h1 := DFunLike.congr_fun (LinearMap.congr_fun h (single ⟨k, b⟩ 1)) ⟨k, b'⟩
    rwa [sigmaEnd_apply, sigmaEnd_apply] at h1)

/-- Operators on a direct sum move the weights as their parts do. -/
lemma moves_sigmaEnd {Y : Type*} {wt : (Σ k, B k) → Y} {r : Y → Y → Prop}
    {φ : ∀ k, Module.End R (B k →₀ R)} (h : ∀ k, Moves (fun b ↦ wt ⟨k, b⟩) r (φ k)) :
    Moves wt r (sigmaEnd φ) := by
  rintro ⟨k, b⟩ p' hb
  obtain ⟨b', rfl, hb'⟩ := exists_of_sigmaEnd_ne_zero hb
  exact h k b b' hb'

/-- If a sequence of operators is locally finite on each summand, then it is so on the sum. -/
lemma exists_sigmaEnd_eq_zero {φ : ℕ → ∀ k, Module.End R (B k →₀ R)}
    (h : ∀ k b, ∃ N, ∀ n, N ≤ n → φ n k (single b 1) = 0) (v : (Σ k, B k) →₀ R) :
    ∃ N, ∀ n, N ≤ n → sigmaEnd (φ n) v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, fun n _ ↦ map_zero _⟩
  | add v w hv hw =>
    obtain ⟨N, hN⟩ := hv
    obtain ⟨N', hN'⟩ := hw
    exact ⟨max N N', fun n hn ↦ by
      rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩
  | single p c =>
    obtain ⟨N, hN⟩ := h p.1 p.2
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [← smul_single_one, map_smul]
    exact (congrArg (c • ·) ((sigmaMap_single (φ n) p).trans
      (by rw [hN n hn, mapDomain_zero]))).trans (smul_zero c)

end DirectSum

section BaseChange

variable {R R' B : Type*} [CommRing R] [CommRing R'] (f : R →+* R')

/-- The operator whose matrix entries are the images of those of the given operator. -/
noncomputable def mapEntries (φ : Module.End R (B →₀ R)) : Module.End R' (B →₀ R') :=
  linearCombination R' fun b ↦ mapRange f (map_zero f) (φ (single b 1))

/-- The matrix entries of the base change. -/
lemma mapEntries_apply (φ : Module.End R (B →₀ R)) (b b' : B) :
    mapEntries f φ (single b 1) b' = f (φ (single b 1) b') := by
  rw [mapEntries, linearCombination_single, one_smul, mapRange_apply]

/-- The base change of the image of a vector. -/
lemma mapEntries_mapRange (φ : Module.End R (B →₀ R)) (v : B →₀ R) :
    mapEntries f φ (mapRange f (map_zero f) v) = mapRange f (map_zero f) (φ v) := by
  refine Finsupp.ext fun b' ↦ ?_
  rw [apply_eq_sum, mapRange_apply, apply_eq_sum φ, sum_mapRange_index fun _ ↦ zero_mul _]
  simp only [mapEntries_apply, Finsupp.sum, map_sum, map_mul]

/-- Base change of operators, as a homomorphism of rings. -/
noncomputable def mapEnd : Module.End R (B →₀ R) →+* Module.End R' (B →₀ R') where
  toFun := mapEntries f
  map_one' := lhom_ext' fun b ↦ LinearMap.ext_ring (by simp [mapEntries])
  map_mul' φ ψ := lhom_ext' fun b ↦ LinearMap.ext_ring (by
    have h := mapEntries_mapRange f φ (ψ (single b 1))
    have h' (χ : Module.End R (B →₀ R)) :
        mapEntries f χ (single b 1) = mapRange f (map_zero f) (χ (single b 1)) :=
      Finsupp.ext fun b' ↦ mapEntries_apply f χ b b'
    simp only [LinearMap.comp_apply, lsingle_apply, Module.End.mul_apply, h', h])
  map_zero' := lhom_ext' fun b ↦ LinearMap.ext_ring (by simp [mapEntries])
  map_add' φ ψ := lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ by
    simp [mapEntries_apply])

/-- The matrix entries of the base change. -/
lemma mapEnd_apply (φ : Module.End R (B →₀ R)) (b b' : B) :
    mapEnd f φ (single b 1) b' = f (φ (single b 1) b') := mapEntries_apply f φ b b'

/-- Base change of diagonal operators. -/
lemma mapEnd_diag (c : B → R) : mapEnd f (diag c) = diag fun b ↦ f (c b) :=
  lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ by
    classical
    refine (mapEnd_apply f _ b b').trans ?_
    rw [diag_single, LinearMap.comp_apply, lsingle_apply, diag_single, one_mul, one_mul,
      single_apply, single_apply, apply_ite f, map_zero])

/-- Base change of operators on a direct sum. -/
lemma mapEnd_sigmaEnd {κ : Type*} {B : κ → Type*} (φ : ∀ k, Module.End R (B k →₀ R)) :
    mapEnd f (sigmaEnd φ) = sigmaEnd fun k ↦ mapEnd f (φ k) := by
  refine lhom_ext' fun p ↦ LinearMap.ext_ring (Finsupp.ext fun p' ↦ ?_)
  refine (mapEnd_apply f _ p p').trans ?_
  by_cases hp : p' ∈ Set.range (Sigma.mk p.1)
  · obtain ⟨b', rfl⟩ := hp
    exact (congrArg f (sigmaEnd_apply φ p.1 p.2 b')).trans ((mapEnd_apply f _ _ _).symm.trans
      (sigmaEnd_apply (fun k ↦ mapEnd f (φ k)) p.1 p.2 b').symm)
  · exact ((congrArg f (sigmaEnd_eq_zero φ hp)).trans (map_zero f)).trans
      (sigmaEnd_eq_zero (fun k ↦ mapEnd f (φ k)) hp).symm

end BaseChange

end ComplementaryLemmas.KacMoodyGroup
