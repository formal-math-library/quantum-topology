/-
Pull-backs of relative classes along maps out of a disjoint union.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.CGP.UnionUnique

/-!
# Pull-backs of classes and disjoint unions

Let a space be the disjoint union of the images of two open embeddings.  A class of the complement
of a set in it is the pull-back of another class along a map as soon as this holds on the two
pieces.

* `AlgebraicTopology.relativeCohomology.IsPullbackOn.of_union`
-/

universe u v w

open Set Topology

namespace AlgebraicTopology.relativeCohomology

variable {R : Type w} [CommRing R] {X₁ X₂ X Y : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace X] [TopologicalSpace Y] {A : Type v} [AddCommGroup A] [Module R A]
  {P₁ : Set X₁} {P₂ : Set X₂} {P : Set X} {Q : Set Y} {S₁ : Set ↥P₁ᶜ} {S₂ : Set ↥P₂ᶜ} {S : Set ↥Pᶜ}
  {T : Set ↥Qᶜ} {c₁ : relativeCohomology R ↥P₁ᶜ A S₁ 1} {c₂ : relativeCohomology R ↥P₂ᶜ A S₂ 1}
  {c : relativeCohomology R ↥Pᶜ A S 1} {c' : relativeCohomology R ↥Qᶜ A T 1}

/-- On the disjoint union `X` of two open pieces, a class `c` is the pull-back of the class `c'`
along `f` when its restrictions to the two pieces are the pull-backs of `c'`. -/
theorem IsPullbackOn.of_union {a₁ : X₁ → X} {a₂ : X₂ → X} (ha₁ : IsOpenEmbedding a₁)
    (ha₂ : IsOpenEmbedding a₂) (hne : ∀ x y, a₁ x ≠ a₂ y) (hcov : range a₁ ∪ range a₂ = univ)
    (h₁ : IsPullbackOn R A 1 a₁ c₁ c) (h₂ : IsPullbackOn R A 1 a₂ c₂ c)
    (hP₁ : ∀ x, a₁ x ∉ P → x ∉ P₁) (hP₂ : ∀ x, a₂ x ∉ P → x ∉ P₂)
    (hS₁ : ∀ (x : ↥P₁ᶜ) (h : a₁ x ∉ P), (⟨a₁ x, h⟩ : ↥Pᶜ) ∈ S → x ∈ S₁)
    (hS₂ : ∀ (x : ↥P₂ᶜ) (h : a₂ x ∉ P), (⟨a₂ x, h⟩ : ↥Pᶜ) ∈ S → x ∈ S₂) {f : X → Y}
    (h₁' : IsPullbackOn R A 1 (f ∘ a₁) c₁ c') (h₂' : IsPullbackOn R A 1 (f ∘ a₂) c₂ c') :
    IsPullbackOn R A 1 f c c' := by
  obtain ⟨ι₁, hι₁, hv₁, hc₁⟩ := h₁
  obtain ⟨ι₂, hι₂, hv₂, hc₂⟩ := h₂
  obtain ⟨κ₁, hκ₁, hw₁, hd₁⟩ := h₁'
  obtain ⟨κ₂, hκ₂, hw₂, hd₂⟩ := h₂'
  have hr₁ : range ι₁ = Subtype.val ⁻¹' range a₁ := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨x, (hv₁ x).symm⟩) ?_
    rintro x ⟨y, hy⟩
    exact ⟨⟨y, hP₁ y (hy ▸ x.2)⟩, Subtype.ext ((hv₁ _).trans hy)⟩
  have hr₂ : range ι₂ = Subtype.val ⁻¹' range a₂ := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨x, (hv₂ x).symm⟩) ?_
    rintro x ⟨y, hy⟩
    exact ⟨⟨y, hP₂ y (hy ▸ x.2)⟩, Subtype.ext ((hv₂ _).trans hy)⟩
  have ho₁ : IsOpenEmbedding ι₁ := by
    refine ⟨IsEmbedding.of_comp ι₁.continuous continuous_subtype_val ?_, ?_⟩
    · rw [show Subtype.val ∘ ι₁ = a₁ ∘ Subtype.val from funext hv₁]
      exact ha₁.isEmbedding.comp IsEmbedding.subtypeVal
    · rw [hr₁]
      exact ha₁.isOpen_range.preimage continuous_subtype_val
  have ho₂ : IsOpenEmbedding ι₂ := by
    refine ⟨IsEmbedding.of_comp ι₂.continuous continuous_subtype_val ?_, ?_⟩
    · rw [show Subtype.val ∘ ι₂ = a₂ ∘ Subtype.val from funext hv₂]
      exact ha₂.isEmbedding.comp IsEmbedding.subtypeVal
    · rw [hr₂]
      exact ha₂.isOpen_range.preimage continuous_subtype_val
  have hcase : ∀ x, (∃ y, ι₁ y = x) ∨ ∃ y, ι₂ y = x := by
    intro x
    rcases (hcov ▸ mem_univ x.1 : x.1 ∈ range a₁ ∪ range a₂) with h | h
    · exact Or.inl (hr₁.superset h)
    · exact Or.inr (hr₂.superset h)
  have hf₁ : ∀ y, f (ι₁ y) = κ₁ y := fun y => (congrArg f (hv₁ y)).trans (hw₁ y).symm
  have hf₂ : ∀ y, f (ι₂ y) = κ₂ y := fun y => (congrArg f (hv₂ y)).trans (hw₂ y).symm
  have hfQ : ∀ x : ↥Pᶜ, f x ∈ Qᶜ := by
    intro x
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcase x
    · exact hf₁ y ▸ (κ₁ y).2
    · exact hf₂ y ▸ (κ₂ y).2
  have e₁ : (fun x : ↥Pᶜ => (⟨f x, hfQ x⟩ : ↥Qᶜ)) ∘ ι₁ = κ₁ := funext fun y => Subtype.ext (hf₁ y)
  have e₂ : (fun x : ↥Pᶜ => (⟨f x, hfQ x⟩ : ↥Qᶜ)) ∘ ι₂ = κ₂ := funext fun y => Subtype.ext (hf₂ y)
  let κ : C(↥Pᶜ, ↥Qᶜ) := ⟨fun x => ⟨f x, hfQ x⟩, continuous_iff_continuousAt.2 fun x => by
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcase x
    · exact ho₁.continuousAt_iff.1 (e₁ ▸ κ₁.continuous.continuousAt)
    · exact ho₂.continuousAt_iff.1 (e₂ ▸ κ₂.continuous.continuousAt)⟩
  have hκι₁ : κ.comp ι₁ = κ₁ := ContinuousMap.ext (congrFun e₁)
  have hκι₂ : κ.comp ι₂ = κ₂ := ContinuousMap.ext (congrFun e₂)
  have hS : S ⊆ ι₁ '' S₁ ∪ ι₂ '' S₂ := by
    intro x hx
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcase x
    · have h : ι₁ y = ⟨a₁ y, hv₁ y ▸ (ι₁ y).2⟩ := Subtype.ext (hv₁ y)
      exact Or.inl ⟨y, hS₁ y _ (h ▸ hx), rfl⟩
    · have h : ι₂ y = ⟨a₂ y, hv₂ y ▸ (ι₂ y).2⟩ := Subtype.ext (hv₂ y)
      exact Or.inr ⟨y, hS₂ y _ (h ▸ hx), rfl⟩
  have hκ : MapsTo κ S T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hS hx
    · exact mem_of_eq_of_mem (congrFun e₁ y) (hκ₁ hy)
    · exact mem_of_eq_of_mem (congrFun e₂ y) (hκ₂ hy)
  refine ⟨κ, hκ, fun _ => rfl, sub_eq_zero.1 (eq_zero_of_map_eq_zero_of_disjoint ho₁ ho₂ hι₁ hι₂ ?_
    (fun y z h => hne y z ?_) hS _ ?_ ?_)⟩
  · exact eq_univ_of_forall fun x => hcase x
  · rw [← hv₁, ← hv₂, h]
  · rw [map_sub, sub_eq_zero, hc₁, map_map R A 1 κ ι₁ hκ hι₁ c' (hκ.comp hι₁),
      map_congr R A 1 _ hκ₁ hκι₁, hd₁]
  · rw [map_sub, sub_eq_zero, hc₂, map_map R A 1 κ ι₂ hκ hι₂ c' (hκ.comp hι₂),
      map_congr R A 1 _ hκ₂ hκι₂, hd₂]

end AlgebraicTopology.relativeCohomology
