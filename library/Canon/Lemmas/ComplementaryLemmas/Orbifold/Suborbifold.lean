/-
Suborbifolds have no interior, and charts in other coordinates.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.FreeChart

/-!
# Suborbifolds

A suborbifold of smaller dimension has no interior point. To see that a set is a suborbifold one may
have to change the coordinates of a chart, so that the set is given by the vanishing of the last
coordinates.

## Main results

* `Suborbifold.interior_eq_empty`.
* `Suborbifold.changeChart`, `Suborbifold.isChart_changeChart`: a chart in other coordinates.
-/

open Set Topology TopologicalSpace

universe u w

namespace ComplementaryLemmas.Suborbifold

variable {X : Type u} [TopologicalSpace X]

/-- **A suborbifold of smaller dimension has no interior point.** -/
theorem interior_eq_empty {n d : ℕ} {A : Orbifold n X} {S : Set X} (h : A.IsSuborbifold d S)
    (hd : d < n) : interior S = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨c, -, ⟨y, rfl⟩, hc⟩ := h.2 x (interior_subset hx)
  have hV : IsOpen (Subtype.val '' (c.proj ⁻¹' interior S)) :=
    c.source.isOpen.isOpenMap_subtype_val _ (isOpen_interior.preimage c.continuous_proj)
  have hzero : ∀ z ∈ Subtype.val '' (c.proj ⁻¹' interior S), z ⟨d, hd⟩ = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ c.proj ⁻¹' S := interior_subset (s := S) hz
    rw [hc] at h1
    exact h1 ⟨d, hd⟩ le_rfl
  have hpre : (fun t : ℝ => y.1 + t • EuclideanSpace.single ⟨d, hd⟩ (1 : ℝ)) ⁻¹'
      (Subtype.val '' (c.proj ⁻¹' interior S)) = {0} := by
    ext t
    constructor
    · intro ht
      have h1 := hzero _ ht
      have h2 := hzero _ ⟨y, hx, rfl⟩
      simpa [h2] using h1
    · rintro rfl
      exact ⟨y, hx, by simp⟩
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ hV.preimage (by fun_prop))

variable {H : Type w} [TopologicalSpace H]

/-- The group of a chart in other coordinates. -/
def changeHom {U V : Opens H} (φ : V ≃ₜ U) : (U ≃ₜ U) →* (V ≃ₜ V) where
  toFun g := (φ.trans g).trans φ.symm
  map_one' := Homeomorph.ext fun x => φ.symm_apply_apply x
  map_mul' g h := Homeomorph.ext fun x =>
    congrArg (φ.symm ∘ g) (φ.apply_symm_apply (h (φ x))).symm

/-- A chart in other coordinates. -/
def changeChart (c : OrbifoldChart (continuousGroupoid H) X) {V : Opens H} (φ : V ≃ₜ c.source) :
    OrbifoldChart (continuousGroupoid H) X where
  source := V
  group := c.group.map (changeHom φ)
  finite_group := by
    have := c.finite_group
    exact Set.Finite.image _ (Set.toFinite (c.group : Set (c.source ≃ₜ c.source)))
  group_mem g _ := FreeChart.exists_eq_of_isOpenEmbedding
    (V.isOpen.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding)
  interior_fixedPoints := by
    rintro _ ⟨g, hg, rfl⟩ hne
    have h1 := c.interior_fixedPoints g hg fun h => hne (by rw [h, map_one])
    have h2 : {x | changeHom φ g x = x} = φ ⁻¹' {x | g x = x} := by
      ext x
      exact φ.symm_apply_eq
    rw [h2, ← φ.preimage_interior, h1, preimage_empty]
  proj := c.proj ∘ φ
  continuous_proj := c.continuous_proj.comp φ.continuous
  isOpenMap_proj := c.isOpenMap_proj.comp φ.isOpenMap
  proj_eq_proj_iff x y := by
    rw [Function.comp_apply, Function.comp_apply, c.proj_eq_proj_iff]
    constructor
    · rintro ⟨g, hg, h⟩
      exact ⟨_, ⟨g, hg, rfl⟩, φ.symm_apply_eq.2 h⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
      exact ⟨g, hg, φ.symm_apply_eq.1 h⟩

/-- A chart of an orbifold is a chart in all coordinates. -/
theorem isChart_changeChart {A : OrbifoldAtlas (continuousGroupoid H) X}
    {c : OrbifoldChart (continuousGroupoid H) X} (hc : A.IsChart c) {V : Opens H}
    (φ : V ≃ₜ c.source) : A.IsChart (changeChart c φ) := by
  rintro d hd x ⟨⟨y, rfl⟩, hy⟩
  obtain ⟨e, he, hx, ⟨f⟩, hf⟩ := hc d hd _ ⟨⟨φ y, rfl⟩, hy⟩
  refine ⟨e, he, hx, ⟨{
    toFun := φ.symm ∘ f.toFun
    mem := FreeChart.exists_eq_of_isOpenEmbedding (V.isOpen.isOpenEmbedding_subtypeVal.comp
      (φ.symm.isOpenEmbedding.comp (FreeChart.isOpenEmbedding_hom f)))
    hom := ((changeHom φ).subgroupMap c.group).comp f.hom
    map_apply := fun g x => ?_
    proj_apply := fun x => ?_ }⟩, hf⟩
  · refine (congrArg φ.symm (f.map_apply g x)).trans (congrArg (φ.symm ∘ _) ?_)
    exact (φ.apply_symm_apply _).symm
  · exact (congrArg c.proj (φ.apply_symm_apply _)).trans (f.proj_apply x)

end ComplementaryLemmas.Suborbifold
