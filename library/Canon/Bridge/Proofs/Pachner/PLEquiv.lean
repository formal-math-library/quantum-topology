/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.BistellarPL
import Canon.Other.Proofs.Manifold.Triangulation.SingularPL
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.LocallyFinite

/-!
# Piecewise linear homeomorphisms of standard realisations in coordinates

A finite complex on any vertex type is a complex on the finite type of its vertices. A piecewise
linear homeomorphism of two standard realisations becomes, in the coordinates of these vertices, a
piecewise linear homeomorphism of the coordinate realisations.

## Main definitions

* `PreAbstractSimplicialComplex.vertexComplex`: the complex on the type of its vertices.

## Main results

* `PreAbstractSimplicialComplex.nonempty_plHomeomorph`: the change of coordinates.
-/

open Set Finsupp Geometry.SimplicialComplex

noncomputable section

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A complex as a complex on the type of its vertices. -/
def vertexComplex (K : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex {i // ({i} : Finset ι) ∈ K.faces} where
  faces := {s | s.image Subtype.val ∈ K.faces}
  isRelLowerSet_faces := fun {s} hs => ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces hs).1,
    fun t hts ht => (K.isRelLowerSet_faces hs).2 (Finset.image_subset_image hts) (ht.image _)⟩
  singleton_mem v := by
    show Finset.image _ _ ∈ K.faces
    rw [Finset.image_singleton]
    exact v.2

/-- The complex is the image of the complex on its vertices. -/
theorem map_val_vertexComplex (K : PreAbstractSimplicialComplex ι) :
    K.vertexComplex.toPreAbstractSimplicialComplex.map Subtype.val = K := by
  classical
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, fun hs => ?_⟩)
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · have h : (s.subtype fun i => ({i} : Finset ι) ∈ K.faces).image Subtype.val = s := by
      ext i
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right]
      exact ⟨fun h => h.1, fun h => ⟨h, (K.isRelLowerSet_faces hs).2
        (Finset.singleton_subset_iff.2 h) (Finset.singleton_nonempty i)⟩⟩
    exact ⟨_, show Finset.image _ _ ∈ K.faces from h.symm ▸ hs, h⟩

variable {K : PreAbstractSimplicialComplex ι} [Fintype {i // ({i} : Finset ι) ∈ K.faces}]

/-- The weights on the vertices as weights on the vertex type. -/
def extendCoords (K : PreAbstractSimplicialComplex ι) [Fintype {i // ({i} : Finset ι) ∈ K.faces}] :
    ({i // ({i} : Finset ι) ∈ K.faces} → ℝ) →ₗ[ℝ] (ι →₀ ℝ) :=
  (Fintype.linearCombination ℝ fun v => Finsupp.single v.1 (1 : ℝ))

/-- The weights at the vertices. -/
def restrictCoords (K : PreAbstractSimplicialComplex ι) :
    (ι →₀ ℝ) →ₗ[ℝ] ({i // ({i} : Finset ι) ∈ K.faces} → ℝ) :=
  LinearMap.pi fun v => Finsupp.lapply v.1

omit [DecidableEq ι] in
/-- The extension of weights by zero, at a vertex. -/
theorem extendCoords_apply (x : {i // ({i} : Finset ι) ∈ K.faces} → ℝ) (v : {i // ({i} : Finset ι) ∈ K.faces}) :
    extendCoords K x v.1 = x v := by
  rw [extendCoords, Fintype.linearCombination_apply, finsetSum_apply,
    Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Subtype.val_inj, hw]
  · simp

omit [DecidableEq ι] in
/-- The extension of weights by zero, away from the vertices. -/
theorem extendCoords_apply_of_notMem (x : {i // ({i} : Finset ι) ∈ K.faces} → ℝ) {i : ι}
    (hi : {i} ∉ K.faces) : extendCoords K x i = 0 := by
  rw [extendCoords, Fintype.linearCombination_apply, finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  simp [show w.1 ≠ i from fun h => hi (h ▸ w.2)]

/-- The coordinate realisation corresponds to the standard one. -/
theorem extendCoords_mem_space {x : {i // ({i} : Finset ι) ∈ K.faces} → ℝ}
    (hx : x ∈ Canon.geometricRealization K.vertexComplex) :
    extendCoords K x ∈ (onFinsupp (𝕜 := ℝ) K).space := by
  obtain ⟨s, hs, ⟨hx0, hx1⟩, hxs⟩ := mem_iUnion₂.1 hx
  refine (mem_space_onFinsupp K _).2 ⟨s.image Subtype.val, hs, fun i => ?_, ?_, fun i hi => ?_⟩
  · by_cases hi : {i} ∈ K.faces
    · exact (extendCoords_apply x ⟨i, hi⟩).symm ▸ hx0 _
    · rw [extendCoords_apply_of_notMem x hi]
  · rw [Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
    simp only [extendCoords_apply]
    rw [← hx1]
    exact Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hxs v hv
  · by_cases hiK : {i} ∈ K.faces
    · rw [extendCoords_apply x ⟨i, hiK⟩]
      exact hxs _ fun h => hi (Finset.mem_image_of_mem _ h)
    · exact extendCoords_apply_of_notMem x hiK

omit [Fintype {i // ({i} : Finset ι) ∈ K.faces}] in
/-- The weights of a point vanish away from the vertices. -/
theorem apply_eq_zero_of_mem_space {y : ι →₀ ℝ} (hy : y ∈ (onFinsupp (𝕜 := ℝ) K).space) {i : ι}
    (hi : {i} ∉ K.faces) : y i = 0 := by
  obtain ⟨s, hs, -, -, hys⟩ := (mem_space_onFinsupp K y).1 hy
  exact hys i fun h => hi ((K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 h)
    (Finset.singleton_nonempty i))

/-- Weights on the standard realisation are determined by those at the vertices. -/
theorem extendCoords_restrictCoords {y : ι →₀ ℝ} (hy : y ∈ (onFinsupp (𝕜 := ℝ) K).space) :
    extendCoords K (restrictCoords K y) = y := by
  ext i
  by_cases hi : {i} ∈ K.faces
  · exact extendCoords_apply (restrictCoords K y) ⟨i, hi⟩
  · rw [extendCoords_apply_of_notMem _ hi, apply_eq_zero_of_mem_space hy hi]

/-- The weights at the vertices of a point of the standard realisation. -/
theorem restrictCoords_mem {y : ι →₀ ℝ} (hy : y ∈ (onFinsupp (𝕜 := ℝ) K).space) :
    restrictCoords K y ∈ Canon.geometricRealization K.vertexComplex := by
  obtain ⟨s, hs, hy0, hy1, hys⟩ := (mem_space_onFinsupp K y).1 hy
  obtain ⟨t, ht, rfl⟩ := (map_val_vertexComplex K).symm ▸ (id hs : s ∈ K.faces)
  refine mem_iUnion₂.2 ⟨t, ht, ⟨fun v => hy0 _, ?_⟩, fun v hv => hys _ ?_⟩
  · rw [← hy1, Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
    exact (Finset.sum_subset (Finset.subset_univ t) fun v _ hv =>
      hys _ fun h => hv ((Subtype.val_injective.mem_finset_image).1 h)).symm
  · exact fun h => hv ((Subtype.val_injective.mem_finset_image).1 h)

/-- A map agreeing with affine maps on finitely many closed sets is piecewise affine on their
union. -/
theorem isPiecewiseAffineOn_of_finite_cover {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {α : Type*} [Finite α]
    (C : α → Set E) (hC : ∀ a, IsClosed (C a)) {f : E → F} (g : α → E →ᵃ[ℝ] F)
    (hf : ∀ a, ∀ x ∈ C a, f x = g a x) : Canon.IsPiecewiseAffineOn f (⋃ a, C a) := by
  refine ⟨(locallyFinite_of_finite C).continuousOn_iUnion hC fun a =>
    (g a).continuous_of_finiteDimensional.continuousOn.congr (hf a), fun x _ => ?_⟩
  refine ⟨⋃ a, C a, self_mem_nhdsWithin,
    Set.range fun a => (⟨g a, (g a).continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] F),
    Set.finite_range _, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 hy
  exact ⟨_, ⟨a, rfl⟩, hf a y ha⟩

variable {L : PreAbstractSimplicialComplex κ} [Fintype {i // ({i} : Finset κ) ∈ L.faces}]

open Classical in
/-- A map between standard realisations, in the coordinates of the vertices. -/
def coordsMap (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ)
    [Fintype {i // ({i} : Finset ι) ∈ K.faces}]
    (f : (onFinsupp (𝕜 := ℝ) K).space → (onFinsupp (𝕜 := ℝ) L).space)
    (x : {i // ({i} : Finset ι) ∈ K.faces} → ℝ) : {i // ({i} : Finset κ) ∈ L.faces} → ℝ :=
  if h : extendCoords K x ∈ (onFinsupp (𝕜 := ℝ) K).space then
    restrictCoords L (f ⟨_, h⟩) else 0

omit [Fintype {i // ({i} : Finset κ) ∈ L.faces}] in
/-- A piecewise linear map is piecewise affine in coordinates. -/
theorem isPiecewiseAffineOn_coordsMap [Fintype {i // ({i} : Finset κ) ∈ L.faces}]
    (f : (onFinsupp (𝕜 := ℝ) K).space → (onFinsupp (𝕜 := ℝ) L).space)
    (hf : (onFinsupp (𝕜 := ℝ) K).IsPLMap fun x => (f x : κ →₀ ℝ)) :
    Canon.IsPiecewiseAffineOn (coordsMap K L f) (Canon.geometricRealization K.vertexComplex) := by
  classical
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  choose g hg using hg
  have := hT.to_subtype
  let C : T.faces → Set ({i // ({i} : Finset ι) ∈ K.faces} → ℝ) := fun t =>
    restrictCoords K '' convexHull ℝ ((t : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
  have hmem : ∀ (t : T.faces), ∀ y ∈ convexHull ℝ ((t : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)),
      y ∈ (onFinsupp (𝕜 := ℝ) K).space := fun t y hy => hTK ▸ T.convexHull_subset_space t.2 hy
  have hU : Canon.geometricRealization K.vertexComplex = ⋃ t, C t := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun t => ?_)
    · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (hTK.symm ▸ extendCoords_mem_space hx)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, extendCoords K x, hxt,
        funext fun v => extendCoords_apply x v⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact restrictCoords_mem (hmem t y hy)
  rw [hU]
  refine isPiecewiseAffineOn_of_finite_cover C (fun t => ?_)
    (fun t => (restrictCoords L).toAffineMap.comp
      ((g t t.2).comp (extendCoords K).toAffineMap)) ?_
  · show IsClosed (_ '' _)
    rw [LinearMap.image_convexHull]
    exact ((t.1.finite_toSet.image _).isCompact_convexHull ℝ).isClosed
  · rintro t _ ⟨y, hy, rfl⟩
    rw [coordsMap]
    simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap,
      extendCoords_restrictCoords (hmem t y hy), dif_pos (hmem t y hy)]
    exact congrArg _ (hg t t.2 ⟨y, hmem t y hy⟩ hy)

/-- **A piecewise linear homeomorphism of standard realisations in coordinates.** -/
theorem nonempty_plHomeomorph
    (e : PLEquiv (onFinsupp (𝕜 := ℝ) K) (onFinsupp (𝕜 := ℝ) L)) :
    Nonempty (Canon.PLHomeomorph K.vertexComplex L.vertexComplex) := by
  have hto : ∀ x (hx : x ∈ Canon.geometricRealization K.vertexComplex),
      coordsMap K L e.toEquiv x = restrictCoords L (e.toEquiv ⟨_, extendCoords_mem_space hx⟩) :=
    fun x hx => dif_pos (extendCoords_mem_space hx)
  have hinv : ∀ x (hx : x ∈ Canon.geometricRealization L.vertexComplex),
      coordsMap L K e.toEquiv.symm x =
        restrictCoords K (e.toEquiv.symm ⟨_, extendCoords_mem_space hx⟩) :=
    fun x hx => dif_pos (extendCoords_mem_space hx)
  refine ⟨⟨coordsMap K L e.toEquiv, coordsMap L K e.toEquiv.symm, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, isPiecewiseAffineOn_coordsMap _ e.isPLMap_toFun,
    isPiecewiseAffineOn_coordsMap _ e.isPLMap_invFun⟩⟩
  · rw [hto x hx]
    exact restrictCoords_mem (Subtype.coe_prop _)
  · rw [hinv x hx]
    exact restrictCoords_mem (Subtype.coe_prop _)
  · rw [hto x hx, hinv _ (restrictCoords_mem (Subtype.coe_prop _))]
    simp only [extendCoords_restrictCoords (Subtype.coe_prop _), Subtype.coe_eta,
      Equiv.symm_apply_apply]
    exact funext fun v => extendCoords_apply x v
  · rw [hinv x hx, hto _ (restrictCoords_mem (Subtype.coe_prop _))]
    simp only [extendCoords_restrictCoords (Subtype.coe_prop _), Subtype.coe_eta,
      Equiv.apply_symm_apply]
    exact funext fun v => extendCoords_apply x v

end PreAbstractSimplicialComplex
