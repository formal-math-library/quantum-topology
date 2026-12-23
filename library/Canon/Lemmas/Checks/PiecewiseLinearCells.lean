/-
Piecewise linear homotopies of the 3-sphere are linear on the simplices of a triangulation.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.PiecewiseLinear.CubeSphere
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine

/-!
# Piecewise linear homotopies of the 3-sphere

`Knot.PLAmbientIsotopic` uses homotopies `S³ × [0, 1] → S³` that are continuous and, read on the
boundary of the cube, take their values among finitely many affine maps.  These are the piecewise
linear homotopies in the usual sense: the polyhedron `∂[-1, 1]⁴ × [0, 1]` has a finite
triangulation on each of whose simplices the homotopy is affine.

* `Checks.PiecewiseLinearCells.exists_triangulation`: the polyhedron has a finite triangulation.
* `Checks.PiecewiseLinearCells.isPiecewiseLinearHomotopy_iff`: the two forms agree.
-/

open Geometry Knot Metric Set

noncomputable section

namespace Checks.PiecewiseLinearCells

/-- The coordinates of `ℝ⁵`, the last one apart. -/
def split : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) × ℝ :=
  (LinearMap.funLeft ℝ ℝ Fin.castSucc).prod (LinearMap.proj (Fin.last 4))

/-- The coordinates determine the point. -/
theorem injective_split : Function.Injective split := fun p q h => by
  funext i
  induction i using Fin.lastCases with
  | last => exact congrArg Prod.snd h
  | cast i => exact congrFun (congrArg Prod.fst h) i

/-- The product of a facet of the cube with the unit interval, in `ℝ⁵`. -/
def facet (i : Fin 4) (b : Bool) : Set (Fin 5 → ℝ) :=
  Icc (Fin.snoc (Function.update (-1) i (if b then 1 else -1)) 0)
    (Fin.snoc (Function.update 1 i (if b then 1 else -1)) 1)

/-- The points of the product of a facet with the unit interval. -/
theorem mem_facet_iff {i : Fin 4} {b : Bool} {p : Fin 5 → ℝ} :
    p ∈ facet i b ↔ (∀ j : Fin 4, |p j.castSucc| ≤ 1) ∧ p i.castSucc = (if b then 1 else -1) ∧
      p (Fin.last 4) ∈ Icc (0 : ℝ) 1 := by
  have key : p ∈ facet i b ↔ (∀ j : Fin 4,
      Function.update (-1 : Fin 4 → ℝ) i (if b then 1 else -1) j ≤ p j.castSucc ∧
        p j.castSucc ≤ Function.update (1 : Fin 4 → ℝ) i (if b then 1 else -1) j) ∧
      p (Fin.last 4) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨fun h => ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨fun j => ?_, fun j => ?_⟩⟩
    · exact (Fin.snoc_castSucc (α := fun _ => ℝ) ..).ge.trans (h.1 j.castSucc)
    · exact (h.2 j.castSucc).trans_eq (Fin.snoc_castSucc (α := fun _ => ℝ) ..)
    · exact (Fin.snoc_last (α := fun _ => ℝ) ..).ge.trans (h.1 (Fin.last 4))
    · exact (h.2 (Fin.last 4)).trans_eq (Fin.snoc_last (α := fun _ => ℝ) ..)
    · induction j using Fin.lastCases with
      | last => exact (Fin.snoc_last (α := fun _ => ℝ) ..).trans_le h2.1
      | cast j => exact (Fin.snoc_castSucc (α := fun _ => ℝ) ..).trans_le (h1 j).1
    · induction j using Fin.lastCases with
      | last => exact h2.2.trans_eq (Fin.snoc_last (α := fun _ => ℝ) ..).symm
      | cast j => exact (h1 j).2.trans_eq (Fin.snoc_castSucc (α := fun _ => ℝ) ..).symm
  rw [key, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun ⟨h1, h2⟩ j => ?_⟩
  · have hi : p i.castSucc = (if b then 1 else -1) := by
      have h1 := h i
      rw [Function.update_self, Function.update_self] at h1
      exact le_antisymm h1.2 h1.1
    refine ⟨fun j => ?_, hi⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [hi]
      cases b <;> simp
    · have h1 := h j
      rw [Function.update_of_ne hj, Function.update_of_ne hj] at h1
      exact abs_le.2 h1
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self, h2]
      exact ⟨le_rfl, le_rfl⟩
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact abs_le.1 (h1 j)

/-- The facets make up the polyhedron `∂[-1, 1]⁴ × [0, 1]`. -/
theorem image_iUnion_facet :
    split '' ⋃ i : Fin 4 × Bool, facet i.1 i.2 = sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨y, t⟩
  simp only [mem_image, mem_iUnion, mem_prod, mem_sphere_zero_iff_norm, norm_eq_one_iff]
  constructor
  · rintro ⟨p, ⟨i, hp⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨h1, h2, h3⟩ := mem_facet_iff.1 hp
    refine ⟨⟨h1, i.1, ?_⟩, h3⟩
    show |p i.1.castSucc| = 1
    rw [h2]
    cases i.2 <;> simp
  · rintro ⟨⟨h1, i, hi⟩, ht⟩
    refine ⟨Fin.snoc y t, ⟨(i, decide (0 < y i)), mem_facet_iff.2 ⟨fun j => ?_, ?_, ?_⟩⟩, ?_⟩
    · rw [Fin.snoc_castSucc]
      exact h1 j
    · rw [Fin.snoc_castSucc]
      rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> simp [h]
    · rwa [Fin.snoc_last]
    · exact Prod.ext (funext fun j => Fin.snoc_castSucc (α := fun _ => ℝ) t y j)
        (Fin.snoc_last (α := fun _ => ℝ) t y)

/-- The polyhedron `∂[-1, 1]⁴ × [0, 1]` has a finite triangulation. -/
theorem exists_triangulation : ∃ K : SimplicialComplex ℝ ((Fin 4 → ℝ) × ℝ), K.faces.Finite ∧
    K.space = sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  classical
  choose T hT hTs _ using fun i : Fin 4 × Bool => SimplicialComplex.exists_space_eq_Icc
    (Fin.snoc (Function.update (-1) i.1 (if i.2 then 1 else -1)) 0 : Fin 5 → ℝ)
    (Fin.snoc (Function.update 1 i.1 (if i.2 then 1 else -1)) 1 : Fin 5 → ℝ) (L := ∅) finite_empty
  obtain ⟨M, -, hM, hMs, -⟩ := HandleCalculus.exists_common_triangulation T hT
  refine ⟨M.imageOfInjOn split injective_split.injOn, M.finite_faces_imageOfInjOn _ _ hM, ?_⟩
  rw [SimplicialComplex.space_imageOfInjOn, hMs, ← image_iUnion_facet]
  exact congrArg _ (iUnion_congr hTs)

/-- A point of the product of the sphere with the unit interval, read on the cube. -/
def cubePoint (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval) : (Fin 4 → ℝ) × ℝ :=
  (cubeProjection p.1, p.2)

/-- The reading on the cube is a closed embedding. -/
theorem isClosedEmbedding_cubePoint : Topology.IsClosedEmbedding cubePoint :=
  Continuous.isClosedEmbedding
    ((continuous_cubeNormalize_coe.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    fun _ _ h => Prod.ext (injective_cubeNormalize_coe (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h))

/-- The reading on the cube takes all values in the polyhedron `∂[-1, 1]⁴ × [0, 1]`. -/
theorem range_cubePoint :
    range cubePoint = sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have h : cubePoint = Prod.map cubeProjection ((↑) : unitInterval → ℝ) := rfl
  rw [h, range_prodMap, Subtype.range_coe]
  exact congrArg (· ×ˢ _) range_cubeNormalize_coe

/-- **Piecewise linear homotopies.** A homotopy of the 3-sphere is piecewise linear exactly when
the polyhedron `∂[-1, 1]⁴ × [0, 1]` has a finite triangulation on each of whose simplices the
homotopy, read on the cube, is affine. -/
theorem isPiecewiseLinearHomotopy_iff
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsPiecewiseLinearHomotopy h ↔ ∃ T : SimplicialComplex ℝ ((Fin 4 → ℝ) × ℝ), T.faces.Finite ∧
      T.space = sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ s ∈ T.faces, ∃ a : ((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), ∀ p,
        (cubeProjection p.1, (p.2 : ℝ)) ∈ convexHull ℝ (s : Set ((Fin 4 → ℝ) × ℝ)) →
          cubeProjection (h p) = a (cubeProjection p.1, (p.2 : ℝ)) := by
  classical
  constructor
  · rintro ⟨hh, A, hA⟩
    obtain ⟨K, hK, hKs⟩ := exists_triangulation
    have hrange : K.space = range cubePoint := hKs.trans range_cubePoint.symm
    let f : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ := Function.extend cubePoint (cubeProjection ∘ h) 0
    have hf (p) : f (cubePoint p) = cubeProjection (h p) :=
      isClosedEmbedding_cubePoint.injective.extend_apply ..
    have hfc : ContinuousOn f K.space := by
      rw [hrange, continuousOn_iff_continuous_domRestrict]
      let e := isClosedEmbedding_cubePoint.isEmbedding.toHomeomorph
      refine e.comp_continuous_iff'.1 ?_
      exact (continuous_cubeNormalize_coe.comp hh).congr fun p => (hf p).symm
    obtain ⟨-, T, hT, hTs, hT'⟩ := SimplicialComplex.isPLMap_of_forall_exists_mem hK hfc (A := A)
      fun x hx => by
        obtain ⟨p, rfl⟩ := hrange.le hx
        obtain ⟨a, ha, hpa⟩ := hA p
        exact ⟨a, ha, (hf p).trans hpa⟩
    refine ⟨T, hT, hTs.trans hKs, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := hT' s hs
    exact ⟨a, fun p hp => (hf p).symm.trans (ha ⟨cubePoint p, hrange.ge ⟨p, rfl⟩⟩ hp)⟩
  · rintro ⟨T, hT, hTs, h'⟩
    have hrange : T.space = range cubePoint := hTs.trans range_cubePoint.symm
    let e := isClosedEmbedding_cubePoint.isEmbedding.toHomeomorph
    have hc : Continuous fun x : range cubePoint => cubeProjection (h (e.symm x)) := by
      refine SimplicialComplex.continuous_of_forall_faces_exists_affineMap T hT hrange _
        fun s hs => ?_
      obtain ⟨a, ha⟩ := h' s hs
      refine ⟨a, fun x hx => ?_⟩
      have hx' : cubePoint (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
      have hx'' : cubePoint (e.symm x) ∈ convexHull ℝ (s : Set ((Fin 4 → ℝ) × ℝ)) := hx'.symm ▸ hx
      exact (ha (e.symm x) hx'').trans (congrArg a hx')
    choose! a ha using h'
    refine ⟨?_, hT.toFinset.image a, fun p => ?_⟩
    · have hemb : Topology.IsClosedEmbedding cubeProjection :=
        continuous_cubeNormalize_coe.isClosedEmbedding injective_cubeNormalize_coe
      refine hemb.isInducing.continuous_iff.2 ((hc.comp e.continuous).congr fun p => ?_)
      exact congrArg (fun q => cubeProjection (h q)) (e.symm_apply_apply p)
    · obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 (hrange.ge ⟨p, rfl⟩)
      exact ⟨a s, Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hs), ha s hs p hps⟩

end Checks.PiecewiseLinearCells
