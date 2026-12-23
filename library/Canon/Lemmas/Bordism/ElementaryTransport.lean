import Canon.Bordism.Elementary

/-!
# Transport of the form of a part of a surface

The part `f⁻¹ [a, b]` of a two-dimensional bordism between two levels of a function `f` is
described by the notions `BordismB.HasFormBetween`, `BordismB.IsElementaryBetween` and
`BordismB.IsTrivialBetween`.  These only depend on the part as a topological space together with
its points of the two levels, so they are carried along every embedding that maps part onto part
and levels onto levels.

## Main results

* `BordismB.image_connectedComponentIn_of_isEmbedding`: an embedding carries the connected
  component of a point in a set onto the connected component of the image point in the image set.
* `BordismB.HasFormBetween.of_isEmbedding`, `BordismB.IsElementaryBetween.of_isEmbedding`,
  `BordismB.IsTrivialBetween.of_isEmbedding`: transport of the three notions along an embedding of
  one bordism into another that carries the part `f₁⁻¹ [a₁, b₁]` onto the part `f₂⁻¹ [a₂, b₂]` and
  matches the two levels.
* `BordismB.HasFormBetween.congr`, `BordismB.IsElementaryBetween.congr`,
  `BordismB.IsTrivialBetween.congr`: two functions with the same part between the levels `a` and
  `b`, and the same points of these levels in it, give the same forms.
-/

open Set

namespace BordismB

variable {M₁ N₁ M₂ N₂ M' N' : ClosedOrientedManifold 1}

/-- An embedding carries the connected component of a point in a set onto the connected component
of the image point in the image set. -/
theorem image_connectedComponentIn_of_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {Φ : X → Y} (hΦ : Topology.IsEmbedding Φ) {S₁ : Set X} {S₂ : Set Y}
    (hS : Φ '' S₁ = S₂) (x : X) :
    Φ '' connectedComponentIn S₁ x = connectedComponentIn S₂ (Φ x) := by
  subst hS
  by_cases hx : x ∈ S₁
  · refine (hΦ.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
    intro z hz
    have hsub : connectedComponentIn (Φ '' S₁) (Φ x) ⊆ Φ '' S₁ := connectedComponentIn_subset _ _
    have himg : Φ '' (Φ ⁻¹' connectedComponentIn (Φ '' S₁) (Φ x)) =
        connectedComponentIn (Φ '' S₁) (Φ x) :=
      image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
    have hpre : IsPreconnected (Φ ⁻¹' connectedComponentIn (Φ '' S₁) (Φ x)) := by
      rw [← hΦ.isInducing.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    have hxmem : x ∈ Φ ⁻¹' connectedComponentIn (Φ '' S₁) (Φ x) :=
      mem_connectedComponentIn (mem_image_of_mem Φ hx)
    have hsub' : Φ ⁻¹' connectedComponentIn (Φ '' S₁) (Φ x) ⊆ S₁ := by
      intro y hy
      obtain ⟨y', hy', hyy'⟩ := hsub hy
      exact hΦ.injective hyy' ▸ hy'
    rw [← himg] at hz
    exact image_mono (hpre.subset_connectedComponentIn hxmem hsub') hz
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty, image_empty]
    rintro ⟨y, hy, hyx⟩
    exact hx (hΦ.injective hyx ▸ hy)

/-- **Transport of a form along an embedding.**  Let `Φ` be an embedding of the bordism `W₁` into
the bordism `W₂` that carries the part `f₁⁻¹ [a₁, b₁]` onto the part `f₂⁻¹ [a₂, b₂]`, its points
of the level `a₁` to the points of the level `a₂`, and its points of the level `b₁` to the points
of the level `b₂`.  Then the component of `Φ x` in the second part has the form of `E` exactly
when the component of `x` in the first part has. -/
theorem HasFormBetween.of_isEmbedding {W₁ : BordismB M₁ N₁} {W₂ : BordismB M₂ N₂}
    {f₁ : W₁.carrier → ℝ} {f₂ : W₂.carrier → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    {Φ : W₁.carrier → W₂.carrier} (hΦ : Topology.IsEmbedding Φ)
    (hS : Φ '' (f₁ ⁻¹' Icc a₁ b₁) = f₂ ⁻¹' Icc a₂ b₂)
    (ha : ∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = a₂ ↔ f₁ y = a₁))
    (hb : ∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = b₂ ↔ f₁ y = b₁))
    (x : W₁.carrier) (E : BordismB M' N') :
    HasFormBetween W₂ f₂ a₂ b₂ (Φ x) E ↔ HasFormBetween W₁ f₁ a₁ b₁ x E := by
  have hC := image_connectedComponentIn_of_isEmbedding hΦ hS x
  have hsub : connectedComponentIn (f₁ ⁻¹' Icc a₁ b₁) x ⊆ f₁ ⁻¹' Icc a₁ b₁ :=
    connectedComponentIn_subset _ _
  let Ψ : connectedComponentIn (f₁ ⁻¹' Icc a₁ b₁) x ≃ₜ
      connectedComponentIn (f₂ ⁻¹' Icc a₂ b₂) (Φ x) :=
    (hΦ.homeomorphImage _).trans (Homeomorph.setCongr hC)
  have hΨ : ∀ y, ((Ψ y : connectedComponentIn (f₂ ⁻¹' Icc a₂ b₂) (Φ x)) : W₂.carrier) =
      Φ y := fun y => rfl
  have hlev : ∀ c₁ c₂ : ℝ, (∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = c₂ ↔ f₁ y = c₁)) →
      Ψ '' {y : connectedComponentIn (f₁ ⁻¹' Icc a₁ b₁) x | f₁ y = c₁} =
        {z : connectedComponentIn (f₂ ⁻¹' Icc a₂ b₂) (Φ x) | f₂ z = c₂} := by
    intro c₁ c₂ hc
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hc y (hsub y.2)).2 hy
    · intro hz
      refine ⟨Ψ.symm z, ?_, Ψ.apply_symm_apply z⟩
      have h1 := hc (Ψ.symm z) (hsub (Ψ.symm z).2)
      rw [← hΨ, Ψ.apply_symm_apply] at h1
      exact h1.1 hz
  constructor
  · rintro ⟨e, hea, heb⟩
    refine ⟨Ψ.trans e, ?_, ?_⟩
    · rw [← hea, ← hlev a₁ a₂ ha, image_image]
      rfl
    · rw [← heb, ← hlev b₁ b₂ hb, image_image]
      rfl
  · rintro ⟨e, hea, heb⟩
    refine ⟨Ψ.symm.trans e, ?_, ?_⟩
    · rw [← hea, ← hlev a₁ a₂ ha, image_image]
      exact image_congr fun y _ => congrArg e (Ψ.symm_apply_apply y)
    · rw [← heb, ← hlev b₁ b₂ hb, image_image]
      exact image_congr fun y _ => congrArg e (Ψ.symm_apply_apply y)

/-- **Transport of an elementary cobordism along an embedding**, under the hypotheses of
`BordismB.HasFormBetween.of_isEmbedding`: the part `f₂⁻¹ [a₂, b₂]` is elementary with exceptional
component through `Φ x` of the form `E` exactly when the part `f₁⁻¹ [a₁, b₁]` is elementary with
exceptional component through `x` of the form `E`. -/
theorem IsElementaryBetween.of_isEmbedding {W₁ : BordismB M₁ N₁} {W₂ : BordismB M₂ N₂}
    {f₁ : W₁.carrier → ℝ} {f₂ : W₂.carrier → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    {Φ : W₁.carrier → W₂.carrier} (hΦ : Topology.IsEmbedding Φ)
    (hS : Φ '' (f₁ ⁻¹' Icc a₁ b₁) = f₂ ⁻¹' Icc a₂ b₂)
    (ha : ∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = a₂ ↔ f₁ y = a₁))
    (hb : ∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = b₂ ↔ f₁ y = b₁))
    (x : W₁.carrier) (E : BordismB M' N') :
    IsElementaryBetween W₂ f₂ a₂ b₂ (Φ x) E ↔ IsElementaryBetween W₁ f₁ a₁ b₁ x E := by
  have hC := image_connectedComponentIn_of_isEmbedding hΦ hS x
  have hmem : ∀ y, f₂ (Φ y) ∈ Icc a₂ b₂ ↔ f₁ y ∈ Icc a₁ b₁ := by
    intro y
    have h1 : Φ y ∈ Φ '' (f₁ ⁻¹' Icc a₁ b₁) ↔ y ∈ f₁ ⁻¹' Icc a₁ b₁ :=
      hΦ.injective.mem_set_image
    rw [hS] at h1
    exact h1
  have hcomp : ∀ y, Φ y ∈ connectedComponentIn (f₂ ⁻¹' Icc a₂ b₂) (Φ x) ↔
      y ∈ connectedComponentIn (f₁ ⁻¹' Icc a₁ b₁) x := by
    intro y
    rw [← hC]
    exact hΦ.injective.mem_set_image
  unfold IsElementaryBetween
  rw [hmem x, HasFormBetween.of_isEmbedding hΦ hS ha hb x E]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h y hy hyC => ?_, fun h z hz hzC => ?_⟩
  · exact (HasFormBetween.of_isEmbedding hΦ hS ha hb y _).1
      (h (Φ y) ((hmem y).2 hy) fun hy' => hyC ((hcomp y).1 hy'))
  · have hz' : z ∈ Φ '' (f₁ ⁻¹' Icc a₁ b₁) := hS ▸ hz
    obtain ⟨y, hy, rfl⟩ := hz'
    exact (HasFormBetween.of_isEmbedding hΦ hS ha hb y _).2
      (h y hy fun hy' => hzC ((hcomp y).2 hy'))

/-- **Transport of a trivial cobordism along an embedding**, under the hypotheses of
`BordismB.HasFormBetween.of_isEmbedding`: the part `f₂⁻¹ [a₂, b₂]` is a union of cylinders exactly
when the part `f₁⁻¹ [a₁, b₁]` is. -/
theorem IsTrivialBetween.of_isEmbedding {W₁ : BordismB M₁ N₁} {W₂ : BordismB M₂ N₂}
    {f₁ : W₁.carrier → ℝ} {f₂ : W₂.carrier → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    {Φ : W₁.carrier → W₂.carrier} (hΦ : Topology.IsEmbedding Φ)
    (hS : Φ '' (f₁ ⁻¹' Icc a₁ b₁) = f₂ ⁻¹' Icc a₂ b₂)
    (ha : ∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = a₂ ↔ f₁ y = a₁))
    (hb : ∀ y, f₁ y ∈ Icc a₁ b₁ → (f₂ (Φ y) = b₂ ↔ f₁ y = b₁)) :
    IsTrivialBetween W₂ f₂ a₂ b₂ ↔ IsTrivialBetween W₁ f₁ a₁ b₁ := by
  refine ⟨fun h y hy => ?_, fun h z hz => ?_⟩
  · refine (HasFormBetween.of_isEmbedding hΦ hS ha hb y _).1 (h (Φ y) ?_)
    have h1 : Φ y ∈ Φ '' (f₁ ⁻¹' Icc a₁ b₁) := mem_image_of_mem Φ hy
    rwa [hS] at h1
  · have hz' : z ∈ Φ '' (f₁ ⁻¹' Icc a₁ b₁) := hS ▸ hz
    obtain ⟨y, hy, rfl⟩ := hz'
    exact (HasFormBetween.of_isEmbedding hΦ hS ha hb y _).2 (h y hy)

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- The form of a component of the part `f⁻¹ [a, b]` only depends on the part and on its points of
the two levels: a function `g` with the same part and the same points of the levels `a` and `b`
in it gives the same forms. -/
theorem HasFormBetween.congr {f g : W.carrier → ℝ} {a b : ℝ} {x : W.carrier} {E : BordismB M' N'}
    (hab : g ⁻¹' Icc a b = f ⁻¹' Icc a b) (ha : ∀ y, f y ∈ Icc a b → (g y = a ↔ f y = a))
    (hb : ∀ y, f y ∈ Icc a b → (g y = b ↔ f y = b)) :
    HasFormBetween W g a b x E ↔ HasFormBetween W f a b x E :=
  HasFormBetween.of_isEmbedding (Φ := id) Topology.IsEmbedding.id
    ((image_id _).trans hab.symm) ha hb x E

/-- Being an elementary cobordism between two levels only depends on the part `f⁻¹ [a, b]` and on
its points of the two levels. -/
theorem IsElementaryBetween.congr {f g : W.carrier → ℝ} {a b : ℝ} {x : W.carrier}
    {E : BordismB M' N'} (hab : g ⁻¹' Icc a b = f ⁻¹' Icc a b)
    (ha : ∀ y, f y ∈ Icc a b → (g y = a ↔ f y = a))
    (hb : ∀ y, f y ∈ Icc a b → (g y = b ↔ f y = b)) :
    IsElementaryBetween W g a b x E ↔ IsElementaryBetween W f a b x E :=
  IsElementaryBetween.of_isEmbedding (Φ := id) Topology.IsEmbedding.id
    ((image_id _).trans hab.symm) ha hb x E

/-- Being a trivial cobordism between two levels only depends on the part `f⁻¹ [a, b]` and on its
points of the two levels. -/
theorem IsTrivialBetween.congr {f g : W.carrier → ℝ} {a b : ℝ}
    (hab : g ⁻¹' Icc a b = f ⁻¹' Icc a b) (ha : ∀ y, f y ∈ Icc a b → (g y = a ↔ f y = a))
    (hb : ∀ y, f y ∈ Icc a b → (g y = b ↔ f y = b)) :
    IsTrivialBetween W g a b ↔ IsTrivialBetween W f a b :=
  IsTrivialBetween.of_isEmbedding (Φ := id) Topology.IsEmbedding.id
    ((image_id _).trans hab.symm) ha hb

end BordismB
