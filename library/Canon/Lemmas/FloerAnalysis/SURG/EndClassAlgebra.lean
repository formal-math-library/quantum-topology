/-
Chain maps that move the classes of labelled complexes and are triangular up to homotopy.
-/
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.FloerAnalysis.HS.Triangular

/-!
# The classes at the ends of a large surgery

Two winding diagrams one turn apart are joined by chain maps `f`, `g` whose composite is homotopic
to a map `φ` onto a small translate.  Relative to the bijection `e` of the generators with their
translates, `φ` is one on the diagonal and has no cycle off it.  So `f` is injective on the
homology of every class.

## Main results

* `FloerAnalysis.Surgery.levelComponent_comp_left`,
  `FloerAnalysis.Surgery.levelComponent_comp_right`: the components on one label of a composite.
* `FloerAnalysis.Surgery.finrank_classHomology_le_of_triangle`: the inequality for all classes.
-/

namespace FloerAnalysis.Surgery

open HeegaardFloer Finsupp Module Function

variable {X₀ X₁ X₂ L : Type*} {lab₀ : X₀ → L} {lab₁ : X₁ → L} {lab₂ : X₂ → L}

/-- On one label the composite has the composite of the components when the second map keeps
labels. -/
theorem levelComponent_comp_left {f : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}
    {g : (X₁ →₀ ZMod 2) →ₗ[ZMod 2] (X₂ →₀ ZMod 2)}
    (hg : ∀ y z, g (single y 1) z ≠ 0 → lab₂ z = lab₁ y) (l : L) :
    levelComponent lab₀ lab₂ {l} (g ∘ₗ f) =
      levelComponent lab₁ lab₂ {l} g ∘ₗ levelComponent lab₀ lab₁ {l} f := by
  refine Counts.ext_entries fun x z => ?_
  rw [levelComponent_single, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support g, Counts.apply_eq_sum_support (levelComponent lab₁ lab₂ {l} g)]
  refine (Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (fun y hy => ?_) (fun y hy hne => ?_) fun y _ => ?_).symm
  · rw [Finset.mem_coe, mem_support_iff, levelComponent_single] at hy
    exact mem_support_iff.2 hy
  · by_contra h0
    have hyl : lab₁ y ∈ ({l} : Set L) := (hg y z (right_ne_zero_of_mul h0)).symm.trans z.2
    exact hne ⟨⟨y, hyl⟩, mem_support_iff.2
      (by rw [levelComponent_single]; exact left_ne_zero_of_mul h0), rfl⟩
  · rw [levelComponent_single, levelComponent_single]

/-- On one label the composite has the composite of the components when the first map keeps
labels. -/
theorem levelComponent_comp_right {f : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}
    {g : (X₁ →₀ ZMod 2) →ₗ[ZMod 2] (X₂ →₀ ZMod 2)}
    (hf : ∀ x y, f (single x 1) y ≠ 0 → lab₁ y = lab₀ x) (l : L) :
    levelComponent lab₀ lab₂ {l} (g ∘ₗ f) =
      levelComponent lab₁ lab₂ {l} g ∘ₗ levelComponent lab₀ lab₁ {l} f := by
  refine Counts.ext_entries fun x z => ?_
  rw [levelComponent_single, LinearMap.comp_apply, LinearMap.comp_apply,
    Counts.apply_eq_sum_support g, Counts.apply_eq_sum_support (levelComponent lab₁ lab₂ {l} g)]
  refine (Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (fun y hy => ?_) (fun y hy hne => ?_) fun y _ => ?_).symm
  · rw [Finset.mem_coe, mem_support_iff, levelComponent_single] at hy
    exact mem_support_iff.2 hy
  · have hyl : lab₁ y ∈ ({l} : Set L) := (hf x y (mem_support_iff.1 hy)).trans x.2
    exact absurd ⟨⟨y, hyl⟩,
      mem_support_iff.2 (by rw [levelComponent_single]; exact mem_support_iff.1 hy), rfl⟩ hne
  · rw [levelComponent_single, levelComponent_single]

variable {δ₀ : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₀ →₀ ZMod 2)}
  {δ₁ : (X₁ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}
  {δ₂ : (X₂ →₀ ZMod 2) →ₗ[ZMod 2] (X₂ →₀ ZMod 2)}

/-- The component of a chain map on one label is a chain map when both differentials keep
labels. -/
theorem levelComponent_comm (h₀ : ∀ x y, δ₀ (single x 1) y ≠ 0 → lab₀ y = lab₀ x)
    (h₁ : ∀ x y, δ₁ (single x 1) y ≠ 0 → lab₁ y = lab₁ x)
    {f : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)} (hf : f ∘ₗ δ₀ = δ₁ ∘ₗ f) (l : L) :
    levelComponent lab₀ lab₁ {l} f ∘ₗ levelComponent lab₀ lab₀ {l} δ₀ =
      levelComponent lab₁ lab₁ {l} δ₁ ∘ₗ levelComponent lab₀ lab₁ {l} f := by
  rw [← levelComponent_comp_right h₀, hf, levelComponent_comp_left h₁]

/-- A bijective chain map is bijective on homology. -/
theorem bijective_homologyMap_of_bijective {f : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}
    (hf : f ∘ₗ δ₀ = δ₁ ∘ₗ f) (hb : Bijective f) : Bijective (homologyMap f hf) := by
  have h : homologyMap f hf =
      (homologyEquivOfEquiv (LinearEquiv.ofBijective f hb) hf).toLinearMap :=
    LinearMap.ext fun a => by
      obtain ⟨c, rfl⟩ := homologyMk_surjective δ₀ a
      rfl
  rw [h]
  exact LinearEquiv.bijective _

/-- **One step between two winding diagrams.**  The composite of `f` and `g` is homotopic to `φ`,
which is one at the translates and has no cycle off them.  Then no label of the first complex has
more homology than the same label of the second. -/
theorem finrank_classHomology_le_of_triangle [Finite X₀] [Finite X₁]
    (h₀ : ∀ x y, δ₀ (single x 1) y ≠ 0 → lab₀ y = lab₀ x)
    (h₁ : ∀ x y, δ₁ (single x 1) y ≠ 0 → lab₁ y = lab₁ x)
    (h₂ : ∀ x y, δ₂ (single x 1) y ≠ 0 → lab₂ y = lab₂ x)
    {f : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₁ →₀ ZMod 2)}
    {g : (X₁ →₀ ZMod 2) →ₗ[ZMod 2] (X₂ →₀ ZMod 2)}
    {k φ : (X₀ →₀ ZMod 2) →ₗ[ZMod 2] (X₂ →₀ ZMod 2)}
    (hf : f ∘ₗ δ₀ = δ₁ ∘ₗ f) (hg : g ∘ₗ δ₁ = δ₂ ∘ₗ g) (hφ : φ ∘ₗ δ₀ = δ₂ ∘ₗ φ)
    (flab : ∀ x y, f (single x 1) y ≠ 0 → lab₁ y = lab₀ x)
    (homotopy : δ₂ ∘ₗ k + k ∘ₗ δ₀ = g ∘ₗ f - φ)
    (e : X₀ ≃ X₂) (he : ∀ x, lab₂ (e x) = lab₀ x) {R : X₀ → X₀ → Prop}
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) (one : ∀ x, φ (single x 1) (e x) = 1)
    (off : ∀ x y, x ≠ y → φ (single x 1) (e y) ≠ 0 → R x y) (l : L) :
    finrank (ZMod 2) (differentialHomology (levelComponent lab₀ lab₀ {l} δ₀)) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent lab₁ lab₁ {l} δ₁)) := by
  classical
  let el : {x : X₀ // lab₀ x ∈ ({l} : Set L)} ≃ {y : X₂ // lab₂ y ∈ ({l} : Set L)} :=
    e.subtypeEquiv fun x => by rw [he]
  have hcomp : homologyMap _ (levelComponent_comm h₁ h₂ hg l) ∘ₗ
      homologyMap _ (levelComponent_comm h₀ h₁ hf l) =
        homologyMap _ (levelComponent_comm h₀ h₂ hφ l) := by
    rw [← homologyMap_comp]
    refine homologyMap_eq_of_homotopic _ _ (levelComponent lab₀ lab₂ {l} k) ?_
    rw [← levelComponent_comp_left h₂, ← levelComponent_comp_right h₀, ← levelComponent_add,
      homotopy, levelComponent_sub, levelComponent_comp_right flab]
  have hb : Bijective (levelComponent lab₀ lab₂ {l} φ) :=
    HS.bijective_of_acyclic el _ (fun x => by rw [levelComponent_single]; exact one x) fun x h => by
      refine acyclic x (Relation.TransGen.lift Subtype.val (fun a b hab => ?_) _ _ h)
      obtain ⟨hne, hab⟩ := hab
      rw [levelComponent_single] at hab
      exact off a b (Subtype.coe_injective.ne hne) hab
  have hinj := (bijective_homologyMap_of_bijective (levelComponent_comm h₀ h₂ hφ l) hb).injective
  rw [← hcomp, LinearMap.coe_comp] at hinj
  have := finite_differentialHomology (levelComponent lab₁ lab₁ {l} δ₁)
  exact LinearMap.finrank_le_finrank_of_injective hinj.of_comp

end FloerAnalysis.Surgery
