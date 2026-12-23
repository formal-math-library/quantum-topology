/-
Associativity of the gluing of collared bordisms, from the recognition principle.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Associativity of gluing

Let `W₁ : BordismB M N`, `W₂ : BordismB N P` and `W₃ : BordismB P Q` be three composable collared
bordisms.  This file proves, from the recognition principle `BordismB.IsGluing` alone, that a
gluing of (a gluing of `W₁` and `W₂`) with `W₃` is also a gluing of `W₁` with any gluing of `W₂`
and `W₃`.  No construction of a gluing is used.

## Main definitions

* `BordismB.IsGluing.desc`: the map out of a gluing which is given on the two pieces.

## Main results

* `BordismB.IsGluing.seam`, `BordismB.IsGluing.outCollar_zero`, `BordismB.IsGluing.inCollar_zero`
  and the lemmas on the position of the boundaries in a gluing.
* `BordismB.IsGluing.desc_left`, `BordismB.IsGluing.desc_right`, `BordismB.IsGluing.continuous_desc`:
  the map out of a gluing restricts to the given maps and is continuous when they are.
* `BordismB.IsGluing.assoc`: associativity.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Manifold

/-- The coordinate of the point `halfLineMk t` of the half line, as a value of the underlying
vector. -/
theorem halfLineMk_val_zero (t : ℝ) : (halfLineMk t).1 0 = max t 0 := halfLineCoord_mk t

/-- A point of the half line has coordinate `0` exactly when it is the end point. -/
theorem val_zero_eq_zero_iff (p : EuclideanHalfSpace 1) : p.1 0 = 0 ↔ p = halfLineMk 0 := by
  constructor
  · intro h
    refine halfLine_ext ?_
    rw [halfLineCoord_mk]
    simpa [halfLineCoord] using h
  · rintro rfl
    simp [halfLineMk]

end Manifold

namespace BordismB

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m}

/-- A point lies on the part `t = 0` of the image of a collar exactly when it is the image of
some `(halfLineMk 0, a)`. -/
theorem mem_image_collar_zero_iff {A : ClosedOrientedManifold m} {Y : Type*}
    (c : EuclideanHalfSpace 1 × A.carrier → Y) (w : Y) :
    w ∈ c '' {p | p.1.1 0 = 0} ↔ ∃ a : A.carrier, w = c (halfLineMk 0, a) := by
  constructor
  · rintro ⟨⟨t, a⟩, ht, rfl⟩
    exact ⟨a, by rw [(val_zero_eq_zero_iff t).1 ht]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(halfLineMk 0, a), (val_zero_eq_zero_iff _).2 rfl, rfl⟩

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The two pieces agree along the seam. -/
theorem seam (h : IsGluing W₁ W₂ X j₁ j₂) (y : N.carrier) :
    j₁ (W₁.outCollar (halfLineMk 0, y)) = j₂ (W₂.inCollar (halfLineMk 0, y)) :=
  (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩

/-- The outgoing boundary of the glued bordism is that of the second piece. -/
theorem outCollar_zero (h : IsGluing W₁ W₂ X j₁ j₂) (z : P.carrier) :
    j₂ (W₂.outCollar (halfLineMk 0, z)) = X.outCollar (halfLineMk 0, z) := by
  obtain ⟨ε, hε, hε'⟩ := h.exists_outCollar
  exact hε' _ (by simpa [halfLineMk_val_zero] using hε)

/-- The incoming boundary of the glued bordism is that of the first piece. -/
theorem inCollar_zero (h : IsGluing W₁ W₂ X j₁ j₂) (x : M.carrier) :
    j₁ (W₁.inCollar (halfLineMk 0, x)) = X.inCollar (halfLineMk 0, x) := by
  obtain ⟨ε, hε, hε'⟩ := h.exists_inCollar
  exact hε' _ (by simpa [halfLineMk_val_zero] using hε)

/-- The first piece does not meet the outgoing boundary of the glued bordism. -/
theorem left_not_mem_outSeam (h : IsGluing W₁ W₂ X j₁ j₂) (w : W₁.carrier) :
    j₁ w ∉ X.outCollar '' {p | p.1.1 0 = 0} := by
  rw [mem_image_collar_zero_iff]
  rintro ⟨z, hz⟩
  rw [← h.outCollar_zero z] at hz
  obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hz
  exact Set.disjoint_left.1 W₂.disjoint_range ⟨_, hy.symm⟩ ⟨_, rfl⟩

/-- A point of the second piece lands on the outgoing boundary of the glued bordism only if it
lies on the outgoing boundary of the second piece. -/
theorem right_mem_outSeam_iff (h : IsGluing W₁ W₂ X j₁ j₂) (w : W₂.carrier) :
    j₂ w ∈ X.outCollar '' {p | p.1.1 0 = 0} ↔ w ∈ W₂.outCollar '' {p | p.1.1 0 = 0} := by
  rw [mem_image_collar_zero_iff, mem_image_collar_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [← h.outCollar_zero z] at hz
    exact ⟨z, h.injective_right hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, h.outCollar_zero z⟩

/-- A point of the first piece lands on the incoming boundary of the glued bordism only if it
lies on the incoming boundary of the first piece. -/
theorem left_mem_inSeam_iff (h : IsGluing W₁ W₂ X j₁ j₂) (w : W₁.carrier) :
    j₁ w ∈ X.inCollar '' {p | p.1.1 0 = 0} ↔ w ∈ W₁.inCollar '' {p | p.1.1 0 = 0} := by
  rw [mem_image_collar_zero_iff, mem_image_collar_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [← h.inCollar_zero z] at hz
    exact ⟨z, h.injective_left hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, h.inCollar_zero z⟩

/-- The second piece does not meet the incoming boundary of the glued bordism. -/
theorem right_not_mem_inSeam (h : IsGluing W₁ W₂ X j₁ j₂) (w : W₂.carrier) :
    j₂ w ∉ X.inCollar '' {p | p.1.1 0 = 0} := by
  rw [mem_image_collar_zero_iff]
  rintro ⟨z, hz⟩
  rw [← h.inCollar_zero z] at hz
  obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hz.symm
  exact Set.disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩

/-- The map out of a gluing `X` of `W₁` and `W₂` determined by maps `f₁` and `f₂` out of the two
pieces: it sends `j₁ w` to `f₁ w`, and a point outside the image of `j₁`, which is some `j₂ w`,
to `f₂ w`.  When `f₁` and `f₂` agree along the seam it is the only map restricting to `f₁` and
`f₂` (`BordismB.IsGluing.desc_left`, `BordismB.IsGluing.desc_right`). -/
def desc (h : IsGluing W₁ W₂ X j₁ j₂) {Y : Type*} (f₁ : W₁.carrier → Y) (f₂ : W₂.carrier → Y) :
    X.carrier → Y := fun x =>
  @dite Y (x ∈ range j₁) (Classical.propDecidable _) (fun hx => f₁ hx.choose) fun hx =>
    f₂ ((h.range_union.symm ▸ mem_univ x : x ∈ range j₁ ∪ range j₂).resolve_left hx).choose

/-- The map out of a gluing restricts on the first piece to the first given map. -/
theorem desc_left (h : IsGluing W₁ W₂ X j₁ j₂) {Y : Type*} (f₁ : W₁.carrier → Y)
    (f₂ : W₂.carrier → Y) (w : W₁.carrier) : h.desc f₁ f₂ (j₁ w) = f₁ w := by
  have hx : j₁ w ∈ range j₁ := mem_range_self w
  simp only [desc, dif_pos hx]
  exact congrArg f₁ (h.injective_left hx.choose_spec)

/-- The map out of a gluing restricts on the second piece to the second given map, provided the
two given maps agree along the seam. -/
theorem desc_right (h : IsGluing W₁ W₂ X j₁ j₂) {Y : Type*} {f₁ : W₁.carrier → Y}
    {f₂ : W₂.carrier → Y}
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    (w : W₂.carrier) : h.desc f₁ f₂ (j₂ w) = f₂ w := by
  by_cases hx : j₂ w ∈ range j₁
  · obtain ⟨w₁, hw₁⟩ := hx
    obtain ⟨y, rfl, rfl⟩ := (h.eq_iff _ _).1 hw₁
    rw [← hw₁, desc_left, hf]
  · have hx' : j₂ w ∈ range j₂ := mem_range_self w
    simp only [desc, dif_neg hx]
    exact congrArg f₂ (h.injective_right
      ((h.range_union.symm ▸ mem_univ (j₂ w) : j₂ w ∈ range j₁ ∪ range j₂).resolve_left
        hx).choose_spec)

/-- The map out of a gluing given by two continuous maps which agree along the seam is
continuous. -/
theorem continuous_desc (h : IsGluing W₁ W₂ X j₁ j₂) {Y : Type*} [TopologicalSpace Y]
    {f₁ : W₁.carrier → Y} {f₂ : W₂.carrier → Y}
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) : Continuous (h.desc f₁ f₂) := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have key : h.desc f₁ f₂ ⁻¹' C = j₁ '' (f₁ ⁻¹' C) ∪ j₂ '' (f₂ ⁻¹' C) := by
    ext x
    have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    constructor
    · intro hxC
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · left
        exact ⟨w, by simpa [desc_left] using hxC, rfl⟩
      · right
        exact ⟨w, by simpa [h.desc_right hf] using hxC, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · simpa [desc_left] using hw
      · simpa [h.desc_right hf] using hw
  rw [key]
  exact (h.continuous_left.isClosedMap _ (hC.preimage h₁)).union
    (h.continuous_right.isClosedMap _ (hC.preimage h₂))

section Assoc

variable {W₃ : BordismB P Q} {X₁₂ : BordismB M P} {X₂₃ : BordismB N Q} {Z : BordismB M Q}
  {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
  {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
  {k₁₂ : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}

/-- The two maps defining the comparison map of associativity agree on the seam. -/
theorem assoc_compat (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h : IsGluing X₁₂ W₃ Z k₁₂ k₃)
    (z : P.carrier) :
    (k₁₂ ∘ i₂) (W₂.outCollar (halfLineMk 0, z)) = k₃ (W₃.inCollar (halfLineMk 0, z)) := by
  simp only [comp_apply]
  rw [h₁₂.outCollar_zero z]
  exact h.seam z

/-- On the middle piece the comparison map of associativity is `k₁₂ ∘ i₂`. -/
theorem assocMap_left (_h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (_h : IsGluing X₁₂ W₃ Z k₁₂ k₃) (w : W₂.carrier) :
    h₂₃.desc (k₁₂ ∘ i₂) k₃ (l₂ w) = k₁₂ (i₂ w) :=
  h₂₃.desc_left _ _ w

/-- On the last piece the comparison map of associativity is `k₃`. -/
theorem assocMap_right (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) (w : W₃.carrier) :
    h₂₃.desc (k₁₂ ∘ i₂) k₃ (l₃ w) = k₃ w :=
  h₂₃.desc_right (assoc_compat h₁₂ h) w

/-- The comparison map of associativity is injective. -/
theorem assocMap_injective (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) : Injective (h₂₃.desc (k₁₂ ∘ i₂) k₃) := by
  have key : ∀ (w : W₂.carrier) (w' : W₃.carrier), k₁₂ (i₂ w) = k₃ w' → l₂ w = l₃ w' := by
    intro w w' hww
    obtain ⟨z, hz, rfl⟩ := (h.eq_iff _ _).1 hww
    rw [← h₁₂.outCollar_zero z] at hz
    have hw := h₁₂.injective_right hz
    subst hw
    exact h₂₃.seam z
  intro x x' hxx
  have hx : x ∈ range l₂ ∪ range l₃ := h₂₃.range_union.symm ▸ mem_univ x
  have hx' : x' ∈ range l₂ ∪ range l₃ := h₂₃.range_union.symm ▸ mem_univ x'
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hx' with ⟨w', rfl⟩ | ⟨w', rfl⟩
  · rw [assocMap_left h₁₂ h₂₃ h, assocMap_left h₁₂ h₂₃ h] at hxx
    exact congrArg l₂ (h₁₂.injective_right (h.injective_left hxx))
  · rw [assocMap_left h₁₂ h₂₃ h, assocMap_right h₁₂ h₂₃ h] at hxx
    exact key w w' hxx
  · rw [assocMap_right h₁₂ h₂₃ h, assocMap_left h₁₂ h₂₃ h] at hxx
    exact (key w' w hxx.symm).symm
  · rw [assocMap_right h₁₂ h₂₃ h, assocMap_right h₁₂ h₂₃ h] at hxx
    exact congrArg l₃ (h.injective_right hxx)

/-- The comparison map is a local diffeomorphism at the image of a point of the middle piece
off both of its boundaries, and preserves orientation there. -/
theorem assocMap_middle (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) (w : W₂.carrier)
    (hin : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) (hout : w ∉ W₂.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (h₂₃.desc (k₁₂ ∘ i₂) k₃) (l₂ w) ∧
      X₂₃.orientation.PreservesAt Z.orientation (h₂₃.desc (k₁₂ ∘ i₂) k₃) (l₂ w) := by
  have hl : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ l₂ w :=
    h₂₃.isLocalDiffeomorphAt_left w hout
  have hi : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ i₂ w :=
    h₁₂.isLocalDiffeomorphAt_right w hin
  have hk : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k₁₂ (i₂ w) :=
    h.isLocalDiffeomorphAt_left (i₂ w) (mt (h₁₂.right_mem_outSeam_iff w).1 hout)
  have hki : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (k₁₂ ∘ i₂) w :=
    hi.comp _ _ hk
  have heq : h₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₂ = k₁₂ ∘ i₂ :=
    funext fun w => assocMap_left h₁₂ h₂₃ h w
  have hμ : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (h₂₃.desc (k₁₂ ∘ i₂) k₃) (l₂ w) :=
    isLocalDiffeomorphAt_of_comp_right hl (by rw [heq]; exact hki)
  refine ⟨hμ, ?_⟩
  have hpl : W₂.orientation.PreservesAt X₂₃.orientation l₂ w := h₂₃.preservesAt_left w hout
  have hpki : W₂.orientation.PreservesAt Z.orientation (k₁₂ ∘ i₂) w :=
    (h.preservesAt_left (i₂ w) (mt (h₁₂.right_mem_outSeam_iff w).1 hout)).comp
      (h₁₂.preservesAt_right w hin)
      (hk.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  exact hpl.of_comp_right (by rw [heq]; exact hpki) (hμ.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))

/-- The comparison map is a local diffeomorphism at the image of a point of the last piece off
its incoming boundary, and preserves orientation there. -/
theorem assocMap_last (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) (w : W₃.carrier)
    (hin : w ∉ W₃.inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (h₂₃.desc (k₁₂ ∘ i₂) k₃) (l₃ w) ∧
      X₂₃.orientation.PreservesAt Z.orientation (h₂₃.desc (k₁₂ ∘ i₂) k₃) (l₃ w) := by
  have hl : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ l₃ w :=
    h₂₃.isLocalDiffeomorphAt_right w hin
  have hk : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k₃ w :=
    h.isLocalDiffeomorphAt_right w hin
  have heq : h₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₃ = k₃ :=
    funext fun w => assocMap_right h₁₂ h₂₃ h w
  have hμ : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (h₂₃.desc (k₁₂ ∘ i₂) k₃) (l₃ w) :=
    isLocalDiffeomorphAt_of_comp_right hl (by rw [heq]; exact hk)
  refine ⟨hμ, ?_⟩
  exact (h₂₃.preservesAt_right w hin).of_comp_right
    (by rw [heq]; exact h.preservesAt_right w hin) (hμ.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))

/-- The comparison map is a local diffeomorphism at the points of the seam between the middle
and the last piece. -/
theorem assocMap_seam (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) (z : P.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (h₂₃.desc (k₁₂ ∘ i₂) k₃)
      (l₂ (W₂.outCollar (halfLineMk 0, z))) := by
  have hβ := h₂₃.isLocalDiffeomorphAt_bicollar z
  have hβ' := h.isLocalDiffeomorphAt_bicollar z
  obtain ⟨ε, hε, hε'⟩ := h₁₂.exists_outCollar
  have ev : ∀ᶠ u in 𝓝 ((0 : ℝ), z), h₂₃.desc (k₁₂ ∘ i₂) k₃ (bicollar W₂ W₃ l₂ l₃ u) =
      bicollar X₁₂ W₃ k₁₂ k₃ u := by
    have hU : {u : ℝ × P.carrier | -ε < u.1} ∈ 𝓝 ((0 : ℝ), z) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by simpa using hε)
    filter_upwards [hU] with u hu
    simp only [bicollar]
    split_ifs with hs
    · rw [assocMap_left h₁₂ h₂₃ h, hε']
      rw [halfLineMk_val_zero]
      have hu' : -ε < u.1 := hu
      rw [max_eq_left (by linarith)]
      linarith
    · rw [assocMap_right h₁₂ h₂₃ h]
  have key := isLocalDiffeomorphAt_of_eventually_comp_eq hβ hβ' ev
  simpa [bicollar] using key

/-- The comparison map preserves orientation at the points of the seam between the middle and
the last piece. -/
theorem assocMap_seam_preservesAt (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂)
    (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃) (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) (z : P.carrier) :
    X₂₃.orientation.PreservesAt Z.orientation (h₂₃.desc (k₁₂ ∘ i₂) k₃)
      (l₂ (W₂.outCollar (halfLineMk 0, z))) := by
  refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (assocMap_seam h₁₂ h₂₃ h z) ?_
  have hγ : Continuous fun t : ℝ => l₂ (W₂.outCollar (halfLineMk t, z)) :=
    h₂₃.continuous_left.comp (W₂.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))
  have ht : Filter.Tendsto (fun t : ℝ => l₂ (W₂.outCollar (halfLineMk t, z))) (𝓝[>] 0)
      (𝓝 (l₂ (W₂.outCollar (halfLineMk 0, z)))) :=
    hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have ht0' : (0 : ℝ) < t := ht0
  refine (assocMap_middle h₁₂ h₂₃ h _ ?_ ?_).2
  · rintro ⟨p, -, hp⟩
    exact Set.disjoint_left.1 W₂.disjoint_range ⟨p, hp⟩ ⟨_, rfl⟩
  · rintro ⟨p, hp0, hp⟩
    have hp' := W₂.injective_outCollar hp
    subst hp'
    have hp1 : (halfLineMk t).1 0 = 0 := hp0
    rw [halfLineMk_val_zero, max_eq_left ht0'.le] at hp1
    exact ht0'.ne' hp1

/-- **Associativity of gluing.**  If `X₁₂` is a gluing of `W₁` and `W₂`, `X₂₃` a gluing of `W₂`
and `W₃`, and `Z` a gluing of `X₁₂` and `W₃`, then `Z` is also a gluing of `W₁` and `X₂₃`, the
second piece being included by the map which is `k₁₂ ∘ i₂` on `W₂` and `k₃` on `W₃`. -/
theorem assoc (h₁₂ : IsGluing W₁ W₂ X₁₂ i₁ i₂) (h₂₃ : IsGluing W₂ W₃ X₂₃ l₂ l₃)
    (h : IsGluing X₁₂ W₃ Z k₁₂ k₃) :
    IsGluing W₁ X₂₃ Z (k₁₂ ∘ i₁) (h₂₃.desc (k₁₂ ∘ i₂) k₃) := by
  refine IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.continuous_left.comp h₁₂.continuous_left
  · exact h₂₃.continuous_desc (assoc_compat h₁₂ h)
      (h.continuous_left.comp h₁₂.continuous_right) h.continuous_right
  · exact h.injective_left.comp h₁₂.injective_left
  · exact assocMap_injective h₁₂ h₂₃ h
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range k₁₂ ∪ range k₃ := h.range_union.symm ▸ mem_univ x
    rcases hx with ⟨x₁₂, rfl⟩ | ⟨w₃, rfl⟩
    · have hx' : x₁₂ ∈ range i₁ ∪ range i₂ := h₁₂.range_union.symm ▸ mem_univ x₁₂
      rcases hx' with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · exact Or.inl ⟨w₁, rfl⟩
      · exact Or.inr ⟨l₂ w₂, assocMap_left h₁₂ h₂₃ h w₂⟩
    · exact Or.inr ⟨l₃ w₃, assocMap_right h₁₂ h₂₃ h w₃⟩
  · intro w₁ x
    constructor
    · intro hx
      have hx' : x ∈ range l₂ ∪ range l₃ := h₂₃.range_union.symm ▸ mem_univ x
      rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
      · rw [assocMap_left h₁₂ h₂₃ h] at hx
        obtain ⟨y, rfl, rfl⟩ := (h₁₂.eq_iff _ _).1 (h.injective_left hx)
        exact ⟨y, rfl, h₂₃.inCollar_zero y⟩
      · rw [assocMap_right h₁₂ h₂₃ h] at hx
        obtain ⟨z, hz, -⟩ := (h.eq_iff _ _).1 hx
        exact absurd ((mem_image_collar_zero_iff _ _).2 ⟨z, hz⟩) (h₁₂.left_not_mem_outSeam w₁)
    · rintro ⟨y, rfl, rfl⟩
      rw [← h₂₃.inCollar_zero y, assocMap_left h₁₂ h₂₃ h]
      simp only [comp_apply]
      rw [h₁₂.seam y]
  · intro w hw
    exact (h₁₂.isLocalDiffeomorphAt_left w hw).comp _ _
      (h.isLocalDiffeomorphAt_left (i₁ w) (h₁₂.left_not_mem_outSeam w))
  · intro w hw
    exact (h.preservesAt_left (i₁ w) (h₁₂.left_not_mem_outSeam w)).comp
      (h₁₂.preservesAt_left w hw)
      ((h.isLocalDiffeomorphAt_left (i₁ w) (h₁₂.left_not_mem_outSeam w)).mdifferentiableAt
        (by simp))
      ((h₁₂.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
  · intro x hx
    have hx' : x ∈ range l₂ ∪ range l₃ := h₂₃.range_union.symm ▸ mem_univ x
    rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
    · by_cases hout : w₂ ∈ W₂.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨z, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hout
        exact assocMap_seam h₁₂ h₂₃ h z
      · exact (assocMap_middle h₁₂ h₂₃ h w₂ (mt (h₂₃.left_mem_inSeam_iff w₂).2 hx) hout).1
    · by_cases hin : w₃ ∈ W₃.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨z, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hin
        rw [← h₂₃.seam z]
        exact assocMap_seam h₁₂ h₂₃ h z
      · exact (assocMap_last h₁₂ h₂₃ h w₃ hin).1
  · intro x hx
    have hx' : x ∈ range l₂ ∪ range l₃ := h₂₃.range_union.symm ▸ mem_univ x
    rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
    · by_cases hout : w₂ ∈ W₂.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨z, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hout
        exact assocMap_seam_preservesAt h₁₂ h₂₃ h z
      · exact (assocMap_middle h₁₂ h₂₃ h w₂ (mt (h₂₃.left_mem_inSeam_iff w₂).2 hx) hout).2
    · by_cases hin : w₃ ∈ W₃.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨z, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hin
        rw [← h₂₃.seam z]
        exact assocMap_seam_preservesAt h₁₂ h₂₃ h z
      · exact (assocMap_last h₁₂ h₂₃ h w₃ hin).2
  · intro y
    have hβ := h₁₂.isLocalDiffeomorphAt_bicollar y
    have hk : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k₁₂
        (bicollar W₁ W₂ i₁ i₂ ((0 : ℝ), y)) := by
      simp only [bicollar, le_refl, if_true]
      exact h.isLocalDiffeomorphAt_left _ (h₁₂.left_not_mem_outSeam _)
    have hcomp := hβ.comp _ _ hk
    obtain ⟨ε, hε, hε'⟩ := h₂₃.exists_inCollar
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hcomp ?_
    have hU : {u : ℝ × N.carrier | u.1 < ε} ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by simpa using hε)
    filter_upwards [hU] with u hu
    simp only [bicollar, comp_apply]
    split_ifs with hs
    · rfl
    · rw [← hε', assocMap_left h₁₂ h₂₃ h]
      rw [halfLineMk_val_zero]
      have hu' : u.1 < ε := hu
      rw [max_eq_left (by linarith)]
      exact hu
  · obtain ⟨ε₁, hε₁, h1⟩ := h₁₂.exists_inCollar
    obtain ⟨ε₂, hε₂, h2⟩ := h.exists_inCollar
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
    simp only [comp_apply]
    rw [h1 p (lt_of_lt_of_le hp (min_le_left _ _)), h2 p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε₁, hε₁, h1⟩ := h₂₃.exists_outCollar
    obtain ⟨ε₂, hε₂, h2⟩ := h.exists_outCollar
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩
    rw [← h1 p (lt_of_lt_of_le hp (min_le_left _ _)), assocMap_right h₁₂ h₂₃ h,
      h2 p (lt_of_lt_of_le hp (min_le_right _ _))]

end Assoc

end IsGluing

end BordismB
