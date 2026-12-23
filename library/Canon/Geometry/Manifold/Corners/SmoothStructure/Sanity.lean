import Canon.Geometry.Manifold.Corners.SmoothStructure
import Canon.Geometry.Manifold.Corners.CriticalPoint.Sanity
import Canon.Geometry.Manifold.Corners.Sanity
import Canon.Geometry.Manifold.Corners.CriticalPoint.Widening.CheckDiffeoForm

/-!
# Tests for manifolds with corners by atlases

The quadrant `ℝ^k_+` with its identity chart is a manifold with corners; the atlas of all open
restrictions of the identity chart is another atlas in the same class; the chart `x ↦ x²` of
`[0, ∞)` lies in no atlas with the identity chart and gives a second smooth structure with
corners on `[0, ∞)`, while the chart `x ↦ 2x` of the quadrant lies in an atlas with the identity
chart, with transition maps `x ↦ 2x` and `x ↦ x/2` that are not identity maps. The transition
condition is compared with compatibility of charts in the form of smooth extensions
(`OpenPartialHomeomorph.CornerCompatible`), atlases with `CornerAtlas`, and the manifolds with
`ManifoldWithCorners`.
-/

noncomputable section

namespace SmoothStructureSanity

open Set
open scoped ContDiff Manifold

universe u

variable {M : Type*} [TopologicalSpace M] {k : ℕ}

/-! ### Examples -/

/-- The atlas of the quadrant `ℝ^k_+` whose only chart is the identity. -/
def quadrantAtlas (k : ℕ) : SmoothAtlasWithCorners (EuclideanQuadrant k) k where
  charts := {OpenPartialHomeomorph.refl _}
  covers x := ⟨_, rfl, mem_univ x⟩
  transition φ hφ ψ hψ _ := by
    rw [mem_singleton_iff] at hφ hψ
    subst hφ hψ
    exact ⟨OpenPartialHomeomorph.refl _, contDiffOn_id, contDiffOn_id, by simp, fun x _ => rfl⟩

/-- The atlas of the quadrant `ℝ^k_+` whose charts are the identity maps of its open subsets. -/
def openAtlas (k : ℕ) : SmoothAtlasWithCorners (EuclideanQuadrant k) k where
  charts := {φ | ∃ (U : Set (EuclideanQuadrant k)) (hU : IsOpen U),
    φ = OpenPartialHomeomorph.ofSet U hU}
  covers x := ⟨_, ⟨univ, isOpen_univ, rfl⟩, mem_univ x⟩
  transition := by
    rintro φ ⟨U, hU, rfl⟩ ψ ⟨V, hV, rfl⟩ _
    obtain ⟨O, hO, hOUV⟩ := isOpen_induced_iff.1 (hU.inter hV)
    refine ⟨OpenPartialHomeomorph.ofSet O hO, contDiffOn_id, contDiffOn_id, ?_, fun x _ => rfl⟩
    simp [hOUV]

/-- The quadrant `ℝ^k_+` with the class of its identity chart, a `k`-dimensional manifold with
corners. -/
def quadrant (k : ℕ) : SmoothManifoldWithCorners.{0} k where
  carrier := EuclideanQuadrant k
  t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
  smoothStructure := (quadrantAtlas k).smoothStructure

/-! ### The transition condition and compatibility by smooth extensions -/

/-- The domain `φ (U ∩ V)` of the transition map `ψ ∘ φ⁻¹` is the source of the composite
partial homeomorphism `φ.symm.trans ψ`. -/
theorem image_inter_source_eq (φ ψ : OpenPartialHomeomorph M (EuclideanQuadrant k)) :
    φ '' (φ.source ∩ ψ.source) = (φ.symm.trans ψ).source := by
  rw [OpenPartialHomeomorph.image_source_inter_eq', OpenPartialHomeomorph.trans_source]
  rfl

/-- The transition condition of a smooth atlas with corners, for two charts `φ` and `ψ`, holds
exactly when `φ` and `ψ` are compatible in the sense of smooth extensions: the transition map and
its inverse each agree with a map that is `C^∞` on an open subset of `ℝ^k`. -/
theorem transition_iff_cornerCompatible (φ ψ : OpenPartialHomeomorph M (EuclideanQuadrant k)) :
    (∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        Subtype.val ⁻¹' G.source = φ '' (φ.source ∩ ψ.source) ∧
        ∀ x ∈ φ.source ∩ ψ.source, G (φ x).1 = (ψ x).1) ↔ φ.CornerCompatible ψ := by
  rw [OpenPartialHomeomorph.cornerCompatible_iff_exists_diffeo, image_inter_source_eq]
  refine exists_congr fun G => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · rw [← image_inter_source_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h x hx, OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hx.1]
  · have hy : φ x ∈ (φ.symm.trans ψ).source := by
      rw [← image_inter_source_eq]
      exact mem_image_of_mem _ hx
    rw [h _ hy, OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hx.1]

/-- For charts with disjoint domains the transition condition holds, by the empty
diffeomorphism: an atlas asks nothing of such a pair, and nothing would change if it did. -/
theorem exists_diffeo_of_disjoint (φ ψ : OpenPartialHomeomorph M (EuclideanQuadrant k))
    (h : φ.source ∩ ψ.source = ∅) :
    ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        Subtype.val ⁻¹' G.source = φ '' (φ.source ∩ ψ.source) ∧
        ∀ x ∈ φ.source ∩ ψ.source, G (φ x).1 = (ψ x).1 := by
  refine ⟨OpenPartialHomeomorph.ofSet ∅ isOpen_empty, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [h]
  · simp [h]

/-- It is the same to ask only that the domain of the diffeomorphism contain `φ (U ∩ V)`: the
diffeomorphism may then be restricted to an open subset of `ℝ^k` whose part in `ℝ^k_+` is
`φ (U ∩ V)`. -/
theorem exists_diffeo_iff_exists_subset (φ ψ : OpenPartialHomeomorph M (EuclideanQuadrant k)) :
    (∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        Subtype.val ⁻¹' G.source = φ '' (φ.source ∩ ψ.source) ∧
        ∀ x ∈ φ.source ∩ ψ.source, G (φ x).1 = (ψ x).1) ↔
    ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        ∀ x ∈ φ.source ∩ ψ.source, (φ x).1 ∈ G.source ∧ G (φ x).1 = (ψ x).1 := by
  constructor
  · rintro ⟨G, hG, hG', hsrc, hval⟩
    refine ⟨G, hG, hG', fun x hx => ⟨?_, hval x hx⟩⟩
    have hmem : φ x ∈ Subtype.val ⁻¹' G.source := hsrc ▸ mem_image_of_mem _ hx
    exact hmem
  · rintro ⟨G, hG, hG', h⟩
    have hopen : IsOpen (φ '' (φ.source ∩ ψ.source)) := by
      rw [image_inter_source_eq]
      exact (φ.symm.trans ψ).open_source
    obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.1 hopen
    refine ⟨G.restrOpen O hO, ?_, ?_, ?_, fun x hx => (h x hx).2⟩
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact hG.mono inter_subset_left
    · refine hG'.mono fun y hy => ?_
      have hy' : y ∈ G.target ∧ G.symm y ∈ O := by simpa using hy
      exact hy'.1
    · rw [OpenPartialHomeomorph.restrOpen_source, preimage_inter, hOD]
      refine inter_eq_right.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (h x hx).1

/-- Any two charts of a smooth atlas with corners are compatible in the sense of smooth
extensions. -/
theorem cornerCompatible_of_mem (A : SmoothAtlasWithCorners M k)
    {φ ψ : OpenPartialHomeomorph M (EuclideanQuadrant k)} (hφ : φ ∈ A.charts)
    (hψ : ψ ∈ A.charts) : φ.CornerCompatible ψ := by
  refine (transition_iff_cornerCompatible φ ψ).1 ?_
  rcases (φ.source ∩ ψ.source).eq_empty_or_nonempty with h | h
  · exact exists_diffeo_of_disjoint φ ψ h
  · exact A.transition φ hφ ψ hψ h

/-- The number of vanishing coordinates of `φ x` is the same for all charts `φ` of an atlas whose
domains contain `x`: the number `c(x)` of corner coordinates at `x` does not depend on the
chart. -/
theorem card_coord_eq_zero_eq (A : SmoothAtlasWithCorners M k)
    {φ ψ : OpenPartialHomeomorph M (EuclideanQuadrant k)} (hφ : φ ∈ A.charts) (hψ : ψ ∈ A.charts)
    {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    (Finset.univ.filter fun i : Fin k => (φ x).1 i = 0).card =
      (Finset.univ.filter fun i : Fin k => (ψ x).1 i = 0).card :=
  CornerSanity.cornerIndex_eq_of_cornerCompatible (cornerCompatible_of_mem A hφ hψ) hx hx'

/-- A set of charts is the set of charts of a smooth atlas with corners exactly when it is the
set of charts of a `CornerAtlas`, whose charts are pairwise compatible by smooth extensions. -/
theorem exists_charts_eq_iff (S : Set (OpenPartialHomeomorph M (EuclideanQuadrant k))) :
    (∃ A : SmoothAtlasWithCorners M k, A.charts = S) ↔ ∃ B : CornerAtlas M k, B.charts = S := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨⟨A.charts, fun φ hφ ψ hψ => cornerCompatible_of_mem A hφ hψ, A.covers⟩, rfl⟩
  · rintro ⟨B, rfl⟩
    exact ⟨⟨B.charts, B.exists_mem_source, fun φ hφ ψ hψ _ =>
      (transition_iff_cornerCompatible φ ψ).2 (B.compatible φ hφ ψ hψ)⟩, rfl⟩

/-- Two smooth atlases with corners are equivalent exactly when every chart of the first is
compatible, by smooth extensions, with every chart of the second. -/
theorem equivalent_iff_forall_cornerCompatible (A B : SmoothAtlasWithCorners M k) :
    A.Equivalent B ↔ ∀ φ ∈ A.charts, ∀ ψ ∈ B.charts, φ.CornerCompatible ψ := by
  constructor
  · rintro ⟨C, hC⟩ φ hφ ψ hψ
    exact cornerCompatible_of_mem C (hC ▸ Or.inl hφ) (hC ▸ Or.inr hψ)
  · intro h
    refine (exists_charts_eq_iff _).2 ⟨⟨A.charts ∪ B.charts, ?_, fun x => ?_⟩, rfl⟩
    · rintro φ (hφ | hφ) ψ (hψ | hψ)
      · exact cornerCompatible_of_mem A hφ hψ
      · exact h φ hφ ψ hψ
      · exact And.symm (h ψ hψ φ hφ)
      · exact cornerCompatible_of_mem B hφ hψ
    · obtain ⟨φ, hφ, hx⟩ := A.covers x
      exact ⟨φ, Or.inl hφ, hx⟩

/-! ### Equivalence of atlases and classes -/

/-- The `CornerAtlas` with the charts of a smooth atlas with corners. -/
def toCornerAtlas (A : SmoothAtlasWithCorners M k) : CornerAtlas M k :=
  ⟨A.charts, fun _ hφ _ hψ => cornerCompatible_of_mem A hφ hψ, A.covers⟩

/-- The smooth atlas with corners with the charts of a `CornerAtlas`. -/
def ofCornerAtlas (B : CornerAtlas M k) : SmoothAtlasWithCorners M k :=
  ⟨B.charts, B.exists_mem_source, fun φ hφ ψ hψ _ =>
    (transition_iff_cornerCompatible φ ψ).2 (B.compatible φ hφ ψ hψ)⟩

/-- Equivalence of smooth atlases with corners is `CornerAtlas.IsEquivalent` of the corner
atlases with the same charts. -/
theorem equivalent_iff_isEquivalent (A B : SmoothAtlasWithCorners M k) :
    A.Equivalent B ↔ (toCornerAtlas A).IsEquivalent (toCornerAtlas B) :=
  equivalent_iff_forall_cornerCompatible A B

/-- Equivalence of smooth atlases with corners is an equivalence relation. -/
theorem equivalence_equivalent :
    Equivalence (SmoothAtlasWithCorners.Equivalent (M := M) (k := k)) := by
  have h := CriticalPointSanity.isEquivalent_equivalence M k
  refine ⟨fun A => ?_, fun {A B} hAB => ?_, fun {A B C} hAB hBC => ?_⟩
  · exact (equivalent_iff_isEquivalent A A).2 (h.refl _)
  · exact (equivalent_iff_isEquivalent B A).2 (h.symm ((equivalent_iff_isEquivalent A B).1 hAB))
  · exact (equivalent_iff_isEquivalent A C).2
      (h.trans ((equivalent_iff_isEquivalent A B).1 hAB) ((equivalent_iff_isEquivalent B C).1 hBC))

/-- Two atlases define the same smooth structure with corners exactly when they are
equivalent. -/
theorem smoothStructure_eq_iff (A B : SmoothAtlasWithCorners M k) :
    A.smoothStructure = B.smoothStructure ↔ A.Equivalent B :=
  Quot.eq.trans equivalence_equivalent.eqvGen_iff

/-- Every smooth structure with corners is the class of an atlas. -/
theorem exists_smoothStructure_eq (s : SmoothStructureWithCorners M k) :
    ∃ A : SmoothAtlasWithCorners M k, A.smoothStructure = s :=
  Quot.exists_rep s

/-- The smooth structures with corners correspond to the classes of corner atlases under
`CornerAtlas.IsEquivalent`, the class of an atlas going to the class of the corner atlas with
the same charts. -/
def smoothStructureEquiv : SmoothStructureWithCorners M k ≃ SmoothCornerStructure M k where
  toFun := Quot.map toCornerAtlas fun A B h => (equivalent_iff_isEquivalent A B).1 h
  invFun := Quot.map ofCornerAtlas fun A B h =>
    (equivalent_iff_isEquivalent (ofCornerAtlas A) (ofCornerAtlas B)).2 h
  left_inv s := by
    obtain ⟨A, rfl⟩ := exists_smoothStructure_eq s
    rfl
  right_inv := by
    rintro ⟨B⟩
    rfl

/-- The manifolds with corners correspond to the `ManifoldWithCorners` on the same spaces. -/
def manifoldEquiv : SmoothManifoldWithCorners.{u} k ≃ ManifoldWithCorners.{u} k where
  toFun X := ⟨X.carrier, smoothStructureEquiv X.smoothStructure⟩
  invFun Y := ⟨Y.carrier, smoothStructureEquiv.symm Y.smoothStructure⟩
  left_inv X := by
    cases X
    simp
  right_inv Y := by
    cases Y
    simp

/-! ### Manifolds modelled on the quadrant in the sense of Mathlib -/

/-- An atlas makes `M` a charted space modelled on the quadrant `ℝ^k_+`, with the charts of the
atlas; a chart at each point is chosen among them. -/
@[reducible]
def chartedSpace (A : SmoothAtlasWithCorners M k) : ChartedSpace (EuclideanQuadrant k) M where
  atlas := A.charts
  chartAt x := (A.covers x).choose
  mem_chart_source x := (A.covers x).choose_spec.2
  chart_mem_atlas x := (A.covers x).choose_spec.1

/-- With the charts of a smooth atlas with corners, `M` is a `C^∞` manifold modelled on the
quadrant `ℝ^k_+` in the sense of Mathlib. -/
theorem isManifold (A : SmoothAtlasWithCorners M k) :
    @IsManifold ℝ _ _ _ _ _ _ (modelWithCornersEuclideanQuadrant k) ∞ M _ (chartedSpace A) := by
  let _ := chartedSpace A
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases (e.source ∩ e'.source).eq_empty_or_nonempty with h | h
  · have hs : (e.symm ≫ₕ e').source = ∅ := by
      rw [← image_inter_source_eq, h, image_empty]
    rw [hs, preimage_empty, empty_inter]
    exact contDiffOn_empty
  · obtain ⟨G, hG, -, hsrc, hval⟩ := A.transition e he e' he' h
    have hmem : ∀ y ∈ (modelWithCornersEuclideanQuadrant k).symm ⁻¹' (e.symm ≫ₕ e').source ∩
        range (modelWithCornersEuclideanQuadrant k),
        ∃ x ∈ e.source ∩ e'.source, y = (e x).1 ∧
          (modelWithCornersEuclideanQuadrant k).symm y = e x := by
      rintro _ ⟨hy, z, rfl⟩
      rw [mem_preimage, (modelWithCornersEuclideanQuadrant k).left_inv, ← image_inter_source_eq]
        at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, rfl, (modelWithCornersEuclideanQuadrant k).left_inv _⟩
    refine (hG.mono fun y hy => ?_).congr fun y hy => ?_
    · obtain ⟨x, hx, rfl, -⟩ := hmem y hy
      have hx' : e x ∈ Subtype.val ⁻¹' G.source := hsrc ▸ mem_image_of_mem _ hx
      exact hx'
    · obtain ⟨x, hx, rfl, hsymm⟩ := hmem y hy
      rw [Function.comp_apply, Function.comp_apply, hsymm, hval x hx,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.left_inv hx.1]
      rfl

/-! ### The quadrant: one class, two atlases -/

/-- The identity chart of the quadrant and the identity maps of its open subsets together form
an atlas: the two atlases are equivalent. -/
theorem equivalent_quadrantAtlas_openAtlas (k : ℕ) :
    (quadrantAtlas k).Equivalent (openAtlas k) := by
  refine (equivalent_iff_forall_cornerCompatible _ _).2 fun φ hφ ψ hψ => ?_
  change φ = OpenPartialHomeomorph.refl _ at hφ
  obtain ⟨V, hV, rfl⟩ := hψ
  subst hφ
  exact ⟨CriticalPointSanity.smoothOnSubset_of_eq_self fun y _ => rfl,
    CriticalPointSanity.smoothOnSubset_of_eq_self fun y _ => rfl⟩

/-- The two atlases of the quadrant define the same smooth structure with corners. -/
theorem smoothStructure_quadrantAtlas_eq_openAtlas (k : ℕ) :
    (quadrantAtlas k).smoothStructure = (openAtlas k).smoothStructure :=
  (smoothStructure_eq_iff _ _).2 (equivalent_quadrantAtlas_openAtlas k)

/-- The two atlases of the quadrant are different atlases: the second has a chart with empty
domain. -/
theorem charts_quadrantAtlas_ne_openAtlas (k : ℕ) :
    (quadrantAtlas k).charts ≠ (openAtlas k).charts := fun h => by
  have hmem : OpenPartialHomeomorph.ofSet (∅ : Set (EuclideanQuadrant k)) isOpen_empty ∈
      (quadrantAtlas k).charts := h ▸ ⟨∅, isOpen_empty, rfl⟩
  have hsrc : (∅ : Set (EuclideanQuadrant k)) = univ := by
    simpa using congrArg (fun e => e.source) (mem_singleton_iff.1 hmem)
  exact (hsrc ▸ mem_univ (0 : EuclideanQuadrant k) : (0 : EuclideanQuadrant k) ∈ (∅ : Set _))

/-- The example of the source, `k = 2`: the structure of the quadrant `ℝ^2_+`, the class of its
identity chart, is also the class of the atlas of identity maps of its open subsets. -/
theorem smoothStructure_quadrant_two :
    (quadrant 2).smoothStructure = (openAtlas 2).smoothStructure :=
  smoothStructure_quadrantAtlas_eq_openAtlas 2

/-! ### The chart `x ↦ x²` of `[0, ∞)` -/

/-- The point `t` of `[0, ∞) = ℝ^1_+`. -/
def quadrantPt (t : ℝ) (ht : 0 ≤ t) : EuclideanQuadrant 1 :=
  ⟨t • EuclideanSpace.single 0 1, fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa using ht⟩

theorem quadrantPt_apply (t : ℝ) (ht : 0 ≤ t) : (quadrantPt t ht).1 0 = t := by
  simp [quadrantPt]

theorem eq_quadrantPt (x : EuclideanQuadrant 1) : x = quadrantPt (x.1 0) (x.2 0) := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [quadrantPt_apply]

theorem continuous_quadrantPt {f : EuclideanQuadrant 1 → ℝ} (hf : Continuous f)
    (h : ∀ x, 0 ≤ f x) : Continuous fun x => quadrantPt (f x) (h x) :=
  Continuous.subtype_mk (hf.smul continuous_const) _

theorem continuous_coord : Continuous fun x : EuclideanQuadrant 1 => x.1 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- The homeomorphism `x ↦ x²` of `[0, ∞) = ℝ^1_+`, with inverse `√`. -/
def sqHomeomorph : EuclideanQuadrant 1 ≃ₜ EuclideanQuadrant 1 where
  toFun x := quadrantPt ((x.1 0) ^ 2) (sq_nonneg _)
  invFun x := quadrantPt √(x.1 0) (Real.sqrt_nonneg _)
  left_inv x := by
    rw [eq_quadrantPt x]
    simp only [quadrantPt_apply, Real.sqrt_sq (x.2 0)]
  right_inv x := by
    rw [eq_quadrantPt x]
    simp only [quadrantPt_apply, Real.sq_sqrt (x.2 0)]
  continuous_toFun := continuous_quadrantPt (continuous_coord.pow 2) _
  continuous_invFun := continuous_quadrantPt (Real.continuous_sqrt.comp continuous_coord) _

/-- The atlas of `[0, ∞) = ℝ^1_+` whose only chart is `x ↦ x²`. -/
def sqAtlas : SmoothAtlasWithCorners (EuclideanQuadrant 1) 1 where
  charts := {sqHomeomorph.toOpenPartialHomeomorph}
  covers x := ⟨_, rfl, mem_univ x⟩
  transition φ hφ ψ hψ _ := by
    rw [mem_singleton_iff] at hφ hψ
    subst hφ hψ
    exact ⟨OpenPartialHomeomorph.refl _, contDiffOn_id, contDiffOn_id, by simp, fun x _ => rfl⟩

/-- No smooth atlas with corners of `[0, ∞)` has both the identity and `x ↦ x²` among its
charts: the transition map `√` is the restriction of no map that is `C^∞` around `0`. -/
theorem not_mem_refl_and_sq (A : SmoothAtlasWithCorners (EuclideanQuadrant 1) 1) :
    ¬(OpenPartialHomeomorph.refl (EuclideanQuadrant 1) ∈ A.charts ∧
      sqHomeomorph.toOpenPartialHomeomorph ∈ A.charts) := fun h =>
  CriticalPointSanity.not_isEquivalent_sqAtlas_reflAtlas fun φ hφ ψ hψ => by
    rw [show φ = _ from hφ, show ψ = _ from hψ]
    exact cornerCompatible_of_mem A h.2 h.1

/-- The atlas `{x ↦ x²}` of `[0, ∞)` is not equivalent to the identity atlas. -/
theorem not_equivalent_sqAtlas_quadrantAtlas : ¬sqAtlas.Equivalent (quadrantAtlas 1) := by
  rintro ⟨C, hC⟩
  exact not_mem_refl_and_sq C ⟨hC ▸ Or.inr rfl, hC ▸ Or.inl rfl⟩

/-- The space `[0, ∞)` has two different smooth structures with corners. -/
theorem smoothStructure_sqAtlas_ne :
    sqAtlas.smoothStructure ≠ (quadrantAtlas 1).smoothStructure := fun h =>
  not_equivalent_sqAtlas_quadrantAtlas ((smoothStructure_eq_iff _ _).1 h)

/-! ### The chart `x ↦ 2x`: a transition map that is not an identity -/

/-- The homeomorphism `x ↦ 2x` of the quadrant `ℝ^k_+`, with inverse `x ↦ x/2`. -/
def dblHomeomorph (k : ℕ) : EuclideanQuadrant k ≃ₜ EuclideanQuadrant k where
  toFun x := ⟨(2 : ℝ) • x.1, fun i => mul_nonneg zero_le_two (x.2 i)⟩
  invFun x := ⟨(2⁻¹ : ℝ) • x.1, fun i => mul_nonneg (inv_nonneg.2 zero_le_two) (x.2 i)⟩
  left_inv x := Subtype.ext (inv_smul_smul₀ two_ne_zero x.1)
  right_inv x := Subtype.ext (smul_inv_smul₀ two_ne_zero x.1)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The diffeomorphism `v ↦ c v` of `ℝ^k`, for `c ≠ 0`. -/
def scaleDiffeo (k : ℕ) (c : ℝ) (hc : c ≠ 0) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) :=
  (Homeomorph.smulOfNeZero c hc).toOpenPartialHomeomorph

theorem contDiffOn_scaleDiffeo (k : ℕ) (c : ℝ) (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (scaleDiffeo k c hc) (scaleDiffeo k c hc).source :=
  (contDiff_const_smul c).contDiffOn

theorem contDiffOn_scaleDiffeo_symm (k : ℕ) (c : ℝ) (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (scaleDiffeo k c hc).symm (scaleDiffeo k c hc).target :=
  (contDiff_const_smul c⁻¹).contDiffOn

/-- The atlas of the quadrant `ℝ^k_+` with two charts, the identity and `x ↦ 2x`, both defined
on the whole quadrant. The transition maps between them are `x ↦ 2x` and `x ↦ x/2`, the
restrictions of the linear diffeomorphisms `v ↦ 2v` and `v ↦ v/2` of `ℝ^k`. -/
def dblAtlas (k : ℕ) : SmoothAtlasWithCorners (EuclideanQuadrant k) k where
  charts := {OpenPartialHomeomorph.refl _, (dblHomeomorph k).toOpenPartialHomeomorph}
  covers x := ⟨_, Or.inl rfl, mem_univ x⟩
  transition := by
    rintro φ (rfl | rfl) ψ (rfl | rfl) -
    · exact ⟨OpenPartialHomeomorph.refl _, contDiffOn_id, contDiffOn_id, by simp, fun x _ => rfl⟩
    · exact ⟨scaleDiffeo k 2 two_ne_zero, contDiffOn_scaleDiffeo k 2 _,
        contDiffOn_scaleDiffeo_symm k 2 _, by simp [scaleDiffeo], fun x _ => rfl⟩
    · refine ⟨scaleDiffeo k 2⁻¹ (inv_ne_zero two_ne_zero), contDiffOn_scaleDiffeo k _ _,
        contDiffOn_scaleDiffeo_symm k _ _, ?_, fun x _ => inv_smul_smul₀ (two_ne_zero (α := ℝ)) x.1⟩
      simp [scaleDiffeo, (dblHomeomorph k).surjective.range_eq]
    · refine ⟨OpenPartialHomeomorph.refl _, contDiffOn_id, contDiffOn_id, ?_, fun x _ => rfl⟩
      simp [(dblHomeomorph k).surjective.range_eq]

/-- The identity chart and the chart `x ↦ 2x` of the quadrant `ℝ^k_+` are the charts of one
smooth atlas with corners. -/
theorem exists_charts_eq_refl_dbl (k : ℕ) :
    ∃ A : SmoothAtlasWithCorners (EuclideanQuadrant k) k, A.charts =
      {OpenPartialHomeomorph.refl _, (dblHomeomorph k).toOpenPartialHomeomorph} :=
  ⟨dblAtlas k, rfl⟩

/-- In an atlas with the identity chart and the chart `x ↦ 2x` of the quadrant, the transition
map between them is the restriction of a diffeomorphism `G` between open subsets of `ℝ^k` that
is defined on the whole quadrant and doubles each of its points: it is not an identity map. -/
theorem exists_diffeo_eq_two_smul (A : SmoothAtlasWithCorners (EuclideanQuadrant k) k)
    (h₁ : OpenPartialHomeomorph.refl _ ∈ A.charts)
    (h₂ : (dblHomeomorph k).toOpenPartialHomeomorph ∈ A.charts) :
    ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        ∀ x : EuclideanQuadrant k, x.1 ∈ G.source ∧ G x.1 = (2 : ℝ) • x.1 := by
  obtain ⟨G, hG, hG', hsrc, hval⟩ := A.transition _ h₁ _ h₂ ⟨0, mem_univ _, mem_univ _⟩
  refine ⟨G, hG, hG', fun x => ⟨?_, hval x ⟨mem_univ _, mem_univ _⟩⟩⟩
  have hx : x ∈ Subtype.val ⁻¹' G.source := hsrc ▸ ⟨x, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  exact hx

/-- The chart `x ↦ 2x` of `[0, ∞)` is not the identity chart: it takes `1` to `2`. -/
theorem dblHomeomorph_quadrantPt_one :
    dblHomeomorph 1 (quadrantPt 1 zero_le_one) = quadrantPt 2 zero_le_two := by
  rw [eq_quadrantPt (dblHomeomorph 1 (quadrantPt 1 zero_le_one))]
  congr 1
  show (2 : ℝ) * (quadrantPt 1 zero_le_one).1 0 = 2
  rw [quadrantPt_apply, mul_one]

/-- The atlas with the identity chart and the chart `x ↦ 2x` is equivalent to the atlas with the
identity chart alone. -/
theorem equivalent_dblAtlas_quadrantAtlas (k : ℕ) : (dblAtlas k).Equivalent (quadrantAtlas k) :=
  ⟨dblAtlas k, (union_eq_left.2 fun _ hφ => Or.inl hφ).symm⟩

/-- The atlas with the identity chart and the chart `x ↦ 2x` defines the smooth structure with
corners of the quadrant: rescaling a chart by `2` does not change the structure, while the chart
`x ↦ x²` does (`smoothStructure_sqAtlas_ne`). -/
theorem smoothStructure_dblAtlas (k : ℕ) :
    (dblAtlas k).smoothStructure = (quadrant k).smoothStructure :=
  (smoothStructure_eq_iff _ _).2 (equivalent_dblAtlas_quadrantAtlas k)

/-! ### The underlying space -/

/-- The quadrant `ℝ^k_+` is locally compact, a closed subset of `ℝ^k`. -/
theorem locallyCompactSpace_quadrant (k : ℕ) : LocallyCompactSpace (EuclideanQuadrant k) := by
  have hc : IsClosed {x : EuclideanSpace ℝ (Fin k) | ∀ i, 0 ≤ x i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  exact hc.locallyCompactSpace

/-- A manifold with corners is locally compact: it is locally homeomorphic to open subsets of
the quadrant, a closed subset of `ℝ^k`. -/
theorem locallyCompactSpace_carrier (X : SmoothManifoldWithCorners k) :
    LocallyCompactSpace X.carrier := by
  obtain ⟨A, -⟩ := exists_smoothStructure_eq X.smoothStructure
  let _ := chartedSpace A
  have := locallyCompactSpace_quadrant k
  exact ChartedSpace.locallyCompactSpace (EuclideanQuadrant k) X.carrier

/-! ### Dimension zero and the empty space -/

/-- A space with a smooth atlas with corners of dimension `0` is discrete: the domain of a chart
into the one-point space `ℝ^0_+` is an open set with at most one point. -/
theorem discreteTopology_of_dim_zero (A : SmoothAtlasWithCorners M 0) : DiscreteTopology M := by
  have : Subsingleton (EuclideanQuadrant 0) :=
    inferInstanceAs (Subsingleton {x : EuclideanSpace ℝ (Fin 0) // ∀ i, 0 ≤ x i})
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨φ, -, hx⟩ := A.covers x
  have h : φ.source = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => φ.injOn hy hx (Subsingleton.elim _ _)⟩
  exact h ▸ φ.open_source

/-- A manifold with corners of dimension `0` is a countable discrete space. -/
theorem countable_of_dim_zero (X : SmoothManifoldWithCorners.{u} 0) : Countable X.carrier := by
  obtain ⟨A, -⟩ := exists_smoothStructure_eq X.smoothStructure
  have := discreteTopology_of_dim_zero A
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- An empty space has at most one smooth structure with corners in each dimension. -/
theorem smoothStructure_eq_of_isEmpty [IsEmpty M] (s t : SmoothStructureWithCorners M k) :
    s = t := by
  obtain ⟨A, rfl⟩ := exists_smoothStructure_eq s
  obtain ⟨B, rfl⟩ := exists_smoothStructure_eq t
  exact (smoothStructure_eq_iff A B).2
    ⟨⟨A.charts ∪ B.charts, isEmptyElim, fun φ _ ψ _ h => isEmptyElim h.some⟩, rfl⟩

/-- The empty space is a manifold with corners of every dimension. -/
theorem exists_carrier_eq_empty (k : ℕ) :
    ∃ X : SmoothManifoldWithCorners.{0} k, X.carrier = Empty :=
  ⟨⟨Empty, SmoothAtlasWithCorners.smoothStructure ⟨∅, isEmptyElim, fun _ hφ => hφ.elim⟩⟩, rfl⟩

end SmoothStructureSanity

end
