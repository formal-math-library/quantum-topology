/-
Keeping some of the entries of a linear map, and the part of a filtered map at one level.
-/
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence

/-!
# Projection of linear maps to some of their entries

For a relation `r` between generators, `projEntries r F` keeps the entries of `F` at the pairs
that satisfy `r`.  For the relation of equal levels it is the map that `F` induces on the
associated graded complex; for that of degrees one apart it is the homogeneous part of a homotopy.

## Main results

* `FloerAnalysis.HS.projEntries_comp_left`, `FloerAnalysis.HS.projEntries_comp_right`: projection
  commutes with composition by a map whose entries shift the relation.
* `FloerAnalysis.HS.sameLevel_comp`: the associated graded of a composite of filtered maps.
* `FloerAnalysis.HS.nonempty_sameLevelHomologyEquiv`: equivalent filtered complexes have
  isomorphic associated graded homology.
-/

noncomputable section

namespace FloerAnalysis.HS

open HeegaardFloer

variable {G G' G'' Γ : Type*}

open Classical in
/-- The entries of `F` at the pairs that satisfy `r`, all others replaced by zero. -/
def projEntries (r : G → G' → Prop) (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => (F (Finsupp.single x 1)).filter (r x)

open Classical in
/-- The entries of a projection. -/
theorem projEntries_apply (r : G → G' → Prop) (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2))
    (x : G) (y : G') :
    projEntries r F (Finsupp.single x 1) y = if r x y then F (Finsupp.single x 1) y else 0 := by
  simp [projEntries, Finsupp.filter_apply]

/-- An entry of a projection that is not zero is an entry of the map at a related pair. -/
theorem of_projEntries_ne_zero {r : G → G' → Prop}
    {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {x : G} {y : G'}
    (h : projEntries r F (Finsupp.single x 1) y ≠ 0) :
    r x y ∧ F (Finsupp.single x 1) y ≠ 0 := by
  classical
  rw [projEntries_apply] at h
  split_ifs at h with hr
  · exact ⟨hr, h⟩
  · exact absurd rfl h

/-- A map all of whose entries are at related pairs is its own projection. -/
theorem projEntries_eq_self {r : G → G' → Prop} {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (h : ∀ x y, F (Finsupp.single x 1) y ≠ 0 → r x y) : projEntries r F = F := by
  classical
  refine Counts.ext_entries fun x y => ?_
  rw [projEntries_apply]
  by_cases hF : F (Finsupp.single x 1) y = 0
  · simp [hF]
  · rw [if_pos (h x y hF)]

/-- Relations that agree at the entries of a map that are not zero give one projection. -/
theorem projEntries_congr {r s : G → G' → Prop} {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (h : ∀ x y, F (Finsupp.single x 1) y ≠ 0 → (r x y ↔ s x y)) :
    projEntries r F = projEntries s F := by
  classical
  refine Counts.ext_entries fun x y => ?_
  rw [projEntries_apply, projEntries_apply]
  by_cases hF : F (Finsupp.single x 1) y = 0
  · simp [hF]
  · simp [h x y hF]

/-- Projection is additive. -/
theorem projEntries_add (r : G → G' → Prop) (F K : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    projEntries r (F + K) = projEntries r F + projEntries r K := by
  classical
  refine Counts.ext_entries fun x y => ?_
  simp only [LinearMap.add_apply, Finsupp.add_apply, projEntries_apply]
  split_ifs <;> simp

/-- Projection respects differences. -/
theorem projEntries_sub (r : G → G' → Prop) (F K : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    projEntries r (F - K) = projEntries r F - projEntries r K := by
  classical
  refine Counts.ext_entries fun x y => ?_
  simp only [LinearMap.sub_apply, Finsupp.sub_apply, projEntries_apply]
  split_ifs <;> simp

/-- Projection of a composite, when the first factor shifts the relation. -/
theorem projEntries_comp_left {r : G → G'' → Prop} {s : G' → G'' → Prop}
    {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (h : ∀ x y, F (Finsupp.single x 1) y ≠ 0 → ∀ z, r x z ↔ s y z)
    (K : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)) :
    projEntries r (K ∘ₗ F) = projEntries s K ∘ₗ F := by
  classical
  refine Counts.ext_entries fun x z => ?_
  rw [projEntries_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support K, Counts.apply_eq_sum_support (projEntries s K),
    Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [projEntries_apply, mul_ite, mul_zero]
  simp only [h x y (Finsupp.mem_support_iff.1 hy) z]

/-- Projection of a composite, when the second factor shifts the relation. -/
theorem projEntries_comp_right {r : G → G'' → Prop} {s : G → G' → Prop}
    {K : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
    (h : ∀ y z, K (Finsupp.single y 1) z ≠ 0 → ∀ x, r x z ↔ s x y)
    (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    projEntries r (K ∘ₗ F) = K ∘ₗ projEntries s F := by
  classical
  refine Counts.ext_entries fun x z => ?_
  have hsub : (projEntries s F (Finsupp.single x 1)).support ⊆
      (F (Finsupp.single x 1)).support := fun y hy =>
    Finsupp.mem_support_iff.2 (of_projEntries_ne_zero (Finsupp.mem_support_iff.1 hy)).2
  rw [projEntries_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support K, Counts.apply_eq_sum_support K, Finset.ite_sum_zero,
    Finset.sum_subset hsub fun y _ hy => by simp [Finsupp.notMem_support_iff.1 hy]]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [projEntries_apply]
  by_cases hK : K (Finsupp.single y 1) z = 0
  · simp [hK]
  · simp only [h y z hK x, ite_mul, zero_mul]

section Levels

variable [PartialOrder Γ] {A : G → Γ} {A' : G' → Γ} {A'' : G'' → Γ}

/-- The associated graded of a filtered map: its entries at pairs of one level. -/
abbrev sameLevel (A : G → Γ) (A' : G' → Γ) (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2) :=
  projEntries (fun x y => A' y = A x) F

/-- The associated graded of a composite of filtered maps is the composite. -/
theorem sameLevel_comp {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {K : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
    (hF : ∀ x, ∀ y ∈ (F (Finsupp.single x 1)).support, A' y ≤ A x)
    (hK : ∀ y, ∀ z ∈ (K (Finsupp.single y 1)).support, A'' z ≤ A' y) :
    sameLevel A A'' (K ∘ₗ F) = sameLevel A' A'' K ∘ₗ sameLevel A A' F := by
  classical
  refine Counts.ext_entries fun x z => ?_
  have hsub : (sameLevel A A' F (Finsupp.single x 1)).support ⊆
      (F (Finsupp.single x 1)).support := fun y hy =>
    Finsupp.mem_support_iff.2 (of_projEntries_ne_zero (Finsupp.mem_support_iff.1 hy)).2
  rw [projEntries_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support K, Counts.apply_eq_sum_support (sameLevel A' A'' K),
    Finset.ite_sum_zero, Finset.sum_subset hsub fun y _ hy => by
      simp [Finsupp.notMem_support_iff.1 hy]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [projEntries_apply, projEntries_apply]
  by_cases hK0 : K (Finsupp.single y 1) z = 0
  · simp [hK0]
  · have h1 := hF x y hy
    have h2 := hK y z (Finsupp.mem_support_iff.2 hK0)
    by_cases hxy : A' y = A x
    · simp [hxy]
    · have : A'' z ≠ A x := fun e => hxy (le_antisymm h1 (e ▸ h2))
      simp [hxy, this]

omit [PartialOrder Γ] in
/-- The associated graded of the identity is the identity. -/
theorem sameLevel_id (A : G → Γ) : sameLevel A A LinearMap.id = LinearMap.id := by
  classical
  refine projEntries_eq_self fun x y h => ?_
  rw [LinearMap.id_apply] at h
  by_contra hne
  exact h (Finsupp.single_eq_of_ne fun e => hne (congrArg A e))

/-- Equivalent filtered complexes have isomorphic associated graded homology. -/
theorem nonempty_sameLevelHomologyEquiv {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {deg : G → G → ℤ → Prop} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {deg' : G' → G' → ℤ → Prop} (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') :
    Nonempty (differentialHomology (sameLevel A A d) ≃ₗ[ZMod 2]
      differentialHomology (sameLevel A' A' d')) := by
  obtain ⟨hd, hd', f, g, h, h', R, hf, hg, -, hh, hh', cf, cg, hgf, hfg⟩ := e
  have kf := fun x y hy => (hf x y hy).2
  have kg := fun x y hy => (hg x y hy).2
  have kh := fun x y hy => (hh x y hy).2
  have kh' := fun x y hy => (hh' x y hy).2
  refine ⟨homologyEquivOfHomotopic (sameLevel A A' f) (sameLevel A' A g) ?_ ?_
    (sameLevel A A h) (sameLevel A' A' h') ?_ ?_⟩
  · rw [← sameLevel_comp hd.level_le_of_mem_support kf, cf,
      sameLevel_comp kf hd'.level_le_of_mem_support]
  · rw [← sameLevel_comp hd'.level_le_of_mem_support kg, cg,
      sameLevel_comp kg hd.level_le_of_mem_support]
  · rw [← sameLevel_comp kh hd.level_le_of_mem_support,
      ← sameLevel_comp hd.level_le_of_mem_support kh, ← sameLevel_comp kf kg, sameLevel,
      sameLevel, sameLevel, ← projEntries_add, hgf, projEntries_sub]
    exact congrArg (_ - ·) (sameLevel_id A)
  · rw [← sameLevel_comp kh' hd'.level_le_of_mem_support,
      ← sameLevel_comp hd'.level_le_of_mem_support kh', ← sameLevel_comp kg kf, sameLevel,
      sameLevel, sameLevel, ← projEntries_add, hfg, projEntries_sub]
    exact congrArg (_ - ·) (sameLevel_id A')

end Levels

end FloerAnalysis.HS
