/-
Maps of genus zero with fewer darts.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.GenusZeroRefinement

/-!
# Erasing cells of a map of genus zero

The map `(σ', α')` arises from the map `(σ, α)` of genus zero when vertices on edges, edges between
faces or pairs of faces are erased, and `ι` carries its darts to the old ones.  Then it has genus
zero, through the face potentials of the one-cycles.

## Main results

* `CombinatorialMapB.IsGenusZero.erase_vertices`
* `CombinatorialMapB.IsGenusZero.erase_edges`
* `CombinatorialMapB.IsGenusZero.erase_faces`
-/

namespace CombinatorialMapB

open Equiv Function

variable {X X' : Type*} [Finite X] [Finite X'] {σ α : Perm X} {σ' α' : Perm X'} {ι : X' → X}
  (hι : Injective ι) (hα : ∀ x, α (α x) = x) (hα₀ : ∀ x, α x ≠ x) (h : IsGenusZero σ α)
  (hα' : ∀ x, α' (α' x) = x) (hα'₀ : ∀ x, α' x ≠ x)

omit [Finite X] [Finite X'] in
/-- There is no flow out of the old vertices. -/
theorem sum_mul_sub_extend_eq_zero [Fintype X] [Fintype X'] (hι : Injective ι) {z : X → ℚ}
    (hu : ∀ u : X' → ℚ, (∀ x, u (σ' x) = u x) → ∑ x, u x * z (ι x) = 0) {u : X → ℚ}
    (hu' : ∀ x, u (ι (σ' x)) = u (ι x)) :
    ∑ x, u x * (z x - extend ι (0 : X' → ℚ) z x) = 0 := by
  rw [← hu (u ∘ ι) hu']
  refine (Fintype.sum_of_injective ι hι _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [extend_apply' _ _ _ hx, sub_self, mul_zero]
  · rw [hι.extend_apply, Pi.zero_apply, sub_zero, comp_apply]

include hι hα hα₀ h hα' hα'₀

/-- **Erasing edges** between faces keeps genus zero. -/
theorem IsGenusZero.erase_edges (hαι : ∀ x, ι (α' x) = α (ι x))
    (h₁ : ∀ x, σ (ι x) ∈ Set.range ι → ι (σ' x) = σ (ι x))
    (h₂ : ∀ x, σ (ι x) ∉ Set.range ι → ι (σ' x) = σ (σ (ι x))) : IsGenusZero σ' α' := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα' hα'₀]
  rw [isGenusZero_iff_hasFacePotentials hα hα₀] at h
  rintro z ⟨hz, hu⟩
  have hZ := hι.extend_apply z 0
  have hZ₁ : IsOneCycle σ α (extend ι z 0) := by
    refine ⟨fun x => ?_, fun u hu' => ?_⟩
    · by_cases hx : x ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hx
        rw [← hαι, hZ, hZ, hz]
      · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ (by
          rwa [← Set.mem_range, apply_mem_range_iff hαι]), Pi.zero_apply, Pi.zero_apply, neg_zero]
    · have h₃ := sum_mul_sub_extend_eq_zero hι (σ' := σ') (z := extend ι z 0)
        (fun v hv => by simpa only [hZ] using hu v hv) (u := u) fun x => by
          by_cases hx : σ (ι x) ∈ Set.range ι
          · rw [h₁ x hx, hu']
          · rw [h₂ x hx, hu', hu']
      refine (Finset.sum_congr rfl fun x _ => ?_).trans h₃
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hx
        rw [hι.extend_apply (0 : X' → ℚ), Pi.zero_apply, sub_zero]
      · rw [extend_apply' (0 : X' → ℚ) _ _ hx, sub_self, extend_apply' _ _ _ hx, Pi.zero_apply]
  obtain ⟨G, hG₁, hG₂⟩ := h _ hZ₁
  have hGα : ∀ x ∉ Set.range ι, G (α x) = G x := fun x hx => by
    have h₃ := hG₂ x
    rw [extend_apply' _ _ _ hx, Pi.zero_apply] at h₃
    linarith
  refine ⟨G ∘ ι, fun x => ?_, fun x => ?_⟩
  · by_cases hx : σ (ι (α' x)) ∈ Set.range ι
    · rw [comp_apply, h₁ _ hx, hαι, hG₁, comp_apply]
    · have h₃ := hG₁ (α (σ (ι (α' x))))
      rw [hα, hGα _ hx] at h₃
      rw [comp_apply, h₂ _ hx, h₃, hαι, hG₁, comp_apply]
  · rw [← hZ, hG₂, comp_apply, comp_apply, hαι]

/-- **Erasing vertices** on edges keeps genus zero. -/
theorem IsGenusZero.erase_vertices (hσι : ∀ x, ι (σ' x) = σ (ι x))
    (hσσ : ∀ x ∉ Set.range ι, σ (σ x) = x) (hK : ∀ x ∉ Set.range ι, α x ∈ Set.range ι)
    (h₁ : ∀ x, α (ι x) ∈ Set.range ι → ι (α' x) = α (ι x))
    (h₂ : ∀ x, α (ι x) ∉ Set.range ι → ι (α' x) = α (σ (α (ι x)))) : IsGenusZero σ' α' := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα' hα'₀]
  rw [isGenusZero_iff_hasFacePotentials hα hα₀] at h
  have hσK : ∀ x, σ x ∈ Set.range ι ↔ x ∈ Set.range ι := apply_mem_range_iff hσι
  rintro z ⟨hz, hu⟩
  set Z : X → ℚ := extend ι z fun x => -extend ι z 0 (α x) with hZ
  have hZι : ∀ x, Z (ι x) = z x := hι.extend_apply _ _
  have hZK : ∀ x ∉ Set.range ι, Z (α x) = -Z x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    rw [← hy, hZι, hZ, extend_apply' _ _ _ hx, ← hy, hι.extend_apply, neg_neg]
  have hZσ : ∀ x ∉ Set.range ι, Z (σ x) = -Z x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    have hy' : α (ι y) = x := by rw [hy, hα]
    have h₃ := h₂ y (hy' ▸ hx)
    rw [hy'] at h₃
    rw [← neg_inj, ← hZK _ ((hσK x).not.2 hx), ← h₃, hZι, hz, ← hZι y, hy, hZK x hx]
  have hZ₁ : IsOneCycle σ α Z := by
    refine ⟨fun x => ?_, fun u hu' => ?_⟩
    · by_cases hx : x ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hx
        by_cases hx : α (ι x) ∈ Set.range ι
        · rw [← h₁ x hx, hZι, hZι, hz]
        · rw [← neg_inj, ← hZK _ hx, hα, neg_neg]
      · exact hZK x hx
    · have h₄ := sum_mul_sub_extend_eq_zero hι (σ' := σ') (z := Z)
        (fun v hv => by simpa only [hZι] using hu v hv) (u := u) fun x => by rw [hσι, hu']
      simp only [mul_sub, Finset.sum_sub_distrib] at h₄
      have h₃ : ∑ x, u x * extend ι (0 : X' → ℚ) Z x = -∑ x, u x * extend ι (0 : X' → ℚ) Z x := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ Set.range ι
        · obtain ⟨x, rfl⟩ := hx
          rw [← hσι, hι.extend_apply, hι.extend_apply, Pi.zero_apply, mul_zero, Pi.zero_apply,
            mul_zero, neg_zero]
        · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ ((hσK x).not.2 hx), hu', hZσ x hx,
            mul_neg]
      linarith
  obtain ⟨G, hG₁, hG₂⟩ := h _ hZ₁
  refine ⟨G ∘ ι, fun x => ?_, fun x => ?_⟩
  · by_cases hx : α (ι x) ∈ Set.range ι
    · rw [comp_apply, hσι, h₁ x hx, hG₁, comp_apply]
    · rw [comp_apply, hσι, h₂ x hx, hG₁, hG₁, comp_apply]
  · by_cases hx : α (ι x) ∈ Set.range ι
    · rw [← hZι, hG₂, comp_apply, comp_apply, h₁ x hx]
    · have h₃ := hG₁ (α (σ (α (ι x))))
      rw [hα, hσσ _ hx] at h₃
      rw [← hZι, hG₂, comp_apply, comp_apply, h₂ x hx, h₃]

/-- **Erasing two faces** of two different pieces, which `γ` glues, keeps genus zero: the two pieces
become one.  Here the cycles of `σ` are the faces, and `c` tells the pieces apart. -/
theorem IsGenusZero.erase_faces (hσι : ∀ x, ι (σ' x) = σ (ι x))
    (hK : ∀ x ∉ Set.range ι, α x ∈ Set.range ι)
    {γ : X → X} (hγ : ∀ x ∉ Set.range ι, γ x ∉ Set.range ι ∧ γ (γ x) = x)
    (hγσ : ∀ x ∉ Set.range ι, σ (γ (σ x)) = γ x)
    (h₁ : ∀ x, α (ι x) ∈ Set.range ι → ι (α' x) = α (ι x))
    (h₂ : ∀ x, α (ι x) ∉ Set.range ι → ι (α' x) = α (γ (α (ι x))))
    {d : X} (hd : d ∉ Set.range ι)
    (hd' : ∀ x ∉ Set.range ι, σ.SameCycle d x ∨ σ.SameCycle (γ d) x)
    {C : Type*} {c : X → C} (hcσ : ∀ x, c (σ x) = c x) (hcα : ∀ x, c (α x) = c x)
    (hcγ : ∀ x ∉ Set.range ι, c (γ x) ≠ c x) : IsGenusZero σ' α' := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα' hα'₀]
  rw [isGenusZero_iff_hasFacePotentials hα hα₀] at h
  have hσK : ∀ x, σ x ∈ Set.range ι ↔ x ∈ Set.range ι := apply_mem_range_iff hσι
  rintro z ⟨hz, hu⟩
  set Z : X → ℚ := extend ι z fun x => -extend ι z 0 (α x) with hZ
  have hZι : ∀ x, Z (ι x) = z x := hι.extend_apply _ _
  have hZK : ∀ x ∉ Set.range ι, Z (α x) = -Z x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    rw [← hy, hZι, hZ, extend_apply' _ _ _ hx, ← hy, hι.extend_apply, neg_neg]
  have hZα : ∀ x, Z (α x) = -Z x := fun x => by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      by_cases hx : α (ι x) ∈ Set.range ι
      · rw [← h₁ x hx, hZι, hZι, hz]
      · rw [← neg_inj, ← hZK _ hx, hα, neg_neg]
    · exact hZK x hx
  have hZγ : ∀ x ∉ Set.range ι, Z (γ x) = -Z x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    have hy' : α (ι y) = x := by rw [hy, hα]
    have h₃ := h₂ y (hy' ▸ hx)
    rw [hy'] at h₃
    rw [← neg_inj, ← hZα, ← h₃, hZι, hz, ← hZι y, hy, hZα x]
  -- the pieces
  let w : X → ℚ := fun x => if c x = c d then 1 else 0
  have hwσ : ∀ x, w (σ x) = w x := fun x => by simp only [w, hcσ]
  have hwα : ∀ x, w (α x) = w x := fun x => by simp only [w, hcα]
  have hw : ∀ x ∉ Set.range ι, σ.SameCycle d x ∧ w x = 1 ∨ σ.SameCycle (γ d) x ∧ w x = 0 :=
    fun x hx => (hd' x hx).imp (fun hx => ⟨hx, if_pos (apply_eq_of_sameCycle hcσ hx).symm⟩)
      fun hx => ⟨hx, if_neg fun e => hcγ d hd ((apply_eq_of_sameCycle hcσ hx).trans e)⟩
  have hv : ∀ v : X → ℚ, (∀ x, v (σ x) = v x) → (∀ x, v (α x) = v x) →
      ∑ x, v x * extend ι (0 : X' → ℚ) Z x = 0 := fun v hvσ hvα => by
    have h₃ := sum_mul_sub_extend_eq_zero hι (σ' := σ') (z := Z)
      (fun v hv => by simpa only [hZι] using hu v hv) (u := v) fun x => by rw [hσι, hvσ]
    have h₄ : ∑ x, v x * Z x = -∑ x, v x * Z x := by
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp α]
      exact Finset.sum_congr rfl fun x _ => by rw [hvα, hZα, mul_neg]
    simp only [mul_sub, Finset.sum_sub_distrib] at h₃
    linarith
  have hZ₁ : IsOneCycle σ α Z := by
    refine ⟨hZα, fun u hu' => ?_⟩
    have h₃ := sum_mul_sub_extend_eq_zero hι (σ' := σ') (z := Z)
      (fun v hv => by simpa only [hZι] using hu v hv) (u := u) fun x => by rw [hσι, hu']
    have h₄ : ∑ x, u x * extend ι (0 : X' → ℚ) Z x =
        ∑ x, (u d * w x + u (γ d) * (1 - w x)) * extend ι (0 : X' → ℚ) Z x :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : x ∈ Set.range ι
        · obtain ⟨x, rfl⟩ := hx
          rw [hι.extend_apply, Pi.zero_apply, mul_zero, mul_zero]
        · rcases hw x hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
          · rw [← apply_eq_of_sameCycle hu' hx, hx']
            ring
          · rw [← apply_eq_of_sameCycle hu' hx, hx']
            ring
    rw [hv (fun x => u d * w x + u (γ d) * (1 - w x)) (fun x => by simp only [hwσ])
      fun x => by simp only [hwα]] at h₄
    simp only [mul_sub, Finset.sum_sub_distrib] at h₃
    linarith
  obtain ⟨G, hG₁, hG₂⟩ := h _ hZ₁
  -- the potential is made to agree on the two faces
  let δ : X → ℚ := fun x => if x ∈ Set.range ι then 0 else G x - G (α (γ x))
  have hδ : ∀ x ∉ Set.range ι, δ x = G x - G (α (γ x)) := fun x hx => if_neg hx
  have hδ' : ∀ x ∉ Set.range ι, δ x = G (α x) - G (γ x) := fun x hx => by
    have h₃ := hG₂ (γ x)
    have h₄ := hG₂ x
    have h₅ := hZγ x hx
    rw [hδ x hx]
    linarith
  have hδσ : ∀ x, δ (σ x) = δ x := fun x => by
    by_cases hx : x ∈ Set.range ι
    · simp only [δ, hσK, hx, if_true]
    · have h₃ := hG₁ (α x)
      have h₄ := hG₁ (α (γ (σ x)))
      rw [hα] at h₃ h₄
      rw [hδ' x hx, hδ _ ((hσK x).not.2 hx), h₃, ← h₄, hγσ x hx]
  have hG₃ : ∀ x ∉ Set.range ι, G (α (γ x)) - δ d * w (γ x) = G x - δ d * w x := fun x hx => by
    have h₃ := hδ x hx
    have h₄ := hcγ x hx
    rcases hw x hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
      rcases hw _ (hγ x hx).1 with ⟨hx₃, hx₄⟩ | ⟨hx₃, hx₄⟩
    · exact absurd ((apply_eq_of_sameCycle hcσ hx₃).symm.trans (apply_eq_of_sameCycle hcσ hx₁)) h₄
    · rw [hx₂, hx₄, apply_eq_of_sameCycle hδσ hx₁, h₃]
      ring
    · have h₅ := hδ _ (hγ x hx).1
      rw [(hγ x hx).2] at h₅
      have h₆ := hδ' x hx
      rw [hx₂, hx₄, apply_eq_of_sameCycle hδσ hx₃]
      linarith
    · exact absurd ((apply_eq_of_sameCycle hcσ hx₃).symm.trans (apply_eq_of_sameCycle hcσ hx₁)) h₄
  refine ⟨fun x => G (ι x) - δ d * w (ι x), fun x => ?_, fun x => ?_⟩
  · simp only [hσι, hwσ]
    by_cases hx : α (ι x) ∈ Set.range ι
    · rw [h₁ x hx, hG₁, hwα]
    · have h₃ := hG₃ _ (hγ _ hx).1
      rw [(hγ _ hx).2, hα, hwα] at h₃
      rw [h₂ x hx, hG₁, hwα, h₃]
  · rw [← hZι, hG₂]
    by_cases hx : α (ι x) ∈ Set.range ι
    · simp only [h₁ x hx, hwα]
      ring
    · simp only [h₂ x hx, hwα, hG₃ _ hx]
      ring

end CombinatorialMapB
