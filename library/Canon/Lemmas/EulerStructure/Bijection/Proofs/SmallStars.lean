/-
Small open stars of the simplices of a triangulation, and the one-cycles in their union.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Carried
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Parallel
import Canon.Lemmas.EulerStructure.Correspondence.Balls
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# Small stars of simplices

The points of a triangulated space which are near the interior of a simplex, at some distance from
its faces, form an open set that contracts to the barycentre.  If near and distant are measured by
one number, these sets are disjoint, so every one-cycle in their union bounds.

## Main definitions

* `TriangulationB.smallStar`: the points near the interior of a simplex.

## Main results

* `TriangulationB.mem_range_of_mem_carriedChains_smallStar`: one-cycles bound.
* `TriangulationB.isPathConnected_smallStar_inter_simplex`: the part inside the simplex.
-/

universe u

open Set Filter AbstractSimplicialComplex AlgebraicTopology SpineCalculus SpineCalculus.Singular
open scoped Topology

noncomputable section

namespace SpineCalculus.IsLinearSubdivision

variable {X : Type u} [TopologicalSpace X] {T A : TriangulationB X}

/-- For a linear subdivision the coordinates are linear in those of the subdivision. -/
theorem coords_apply (h : IsLinearSubdivision T A) (x : X) (i : Fin T.numVertices) :
    coords T x i = ∑ k, coords A x k * coords T (A.vertex k) i := by
  have h1 := congrFun (h (A.toHomeomorph.symm x)) i
  rw [A.toHomeomorph.apply_symm_apply, Finset.sum_apply] at h1
  exact h1

/-- For a linear subdivision the open simplex of a point is determined by that of the
subdivision. -/
theorem supportFace_eq (h : IsLinearSubdivision T A) (x : X) :
    supportFace T x = carrierFace T A (supportFace A x) := by
  ext i
  simp only [supportFace, carrierFace, Finset.mem_filter_univ]
  rw [Ne, h.coords_apply, Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg ((coords_mem_stdSimplex A x).1 k) ((coords_mem_stdSimplex T _).1 i)]
  simp

end SpineCalculus.IsLinearSubdivision

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {a : ℝ}
  {s t : Finset (Fin T.numVertices)} {x : X}

variable (T) in
/-- The points near the interior of the simplex `s`: their coordinates at the vertices of `s` are
greater than `a`, and the other ones have a sum less than `a`. -/
def smallStar (a : ℝ) (s : Finset (Fin T.numVertices)) : Set X :=
  {x | (∀ i ∈ s, a < coords T x i) ∧ ∑ i ∈ sᶜ, coords T x i < a}

theorem isOpen_smallStar : IsOpen (T.smallStar a s) := by
  have h (i) : Continuous fun x => coords T x i := (continuous_apply i).comp (coords T).continuous
  have h1 : T.smallStar a s = (⋂ i ∈ s, {x | a < coords T x i}) ∩
      {x | ∑ i ∈ sᶜ, coords T x i < a} := by
    ext x
    simp [smallStar]
  rw [h1]
  exact (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (h i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => h i) continuous_const)

/-- Small stars of different simplices are disjoint. -/
theorem eq_of_mem_smallStar (hs : x ∈ T.smallStar a s) (ht : x ∈ T.smallStar a t) : s = t := by
  have key {s t : Finset (Fin T.numVertices)} (hs : x ∈ T.smallStar a s)
      (ht : x ∈ T.smallStar a t) : s ⊆ t := fun i hi => by
    by_contra hit
    have := Finset.single_le_sum (f := fun i => coords T x i)
      (fun i _ => (coords_mem_stdSimplex T x).1 i) (Finset.mem_compl.2 hit)
    linarith [hs.1 i hi, ht.2]
  exact (key hs ht).antisymm (key ht hs)

/-- A simplex whose closed face has the coordinates of a point of the small star of `s` has the
vertices of `s`. -/
theorem subset_of_mem_smallStar (ha : 0 < a) (hx : x ∈ T.smallStar a s)
    (ht : coords T x ∈ closedFace t) : s ⊆ t := fun i hi =>
  mem_of_mem_closedFace_of_ne_zero ht (ha.trans (hx.1 i hi)).ne'

/-- The segment from a point of the small star to the barycentre stays in the realisation. -/
theorem segment_mem_of_mem_smallStar (ha : 0 < a) (hs : s ∈ T.faces) (hx : x ∈ T.smallStar a s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : (1 - τ) • coords T x + τ • (T.barycentreCoord s hs).1 ∈
      T.complex.stdRealization := by
  obtain ⟨t, ht, hxt⟩ := exists_coords_mem_closedFace T x
  refine closedFace_subset_realization T.complex ht (convex_closedFace t hxt
    (closedFace_mono (subset_of_mem_smallStar ha hx hxt)
      (barycentre_mem_closedFace (T.nonempty_of_mem s hs))) (sub_nonneg.2 hτ.2) hτ.1 ?_)
  ring

/-- **One-cycles near the interiors of the simplices bound.** -/
theorem mem_range_of_mem_carriedChains_smallStar (ha : 0 < a) {c : (intChains X).X 1}
    (h : c ∈ carriedChains (⋃ s ∈ T.faces, T.smallStar a s) 1)
    (hc : ((intChains X).d 1 0).hom c = 0) : c ∈ LinearMap.range ((intChains X).d 2 1).hom := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : T2Space X := T.toHomeomorph.t2Space
  set V := ⋃ s ∈ T.faces, T.smallStar a s
  -- the simplex of a point, and its barycentre
  choose σ hσ hxσ using fun x : V => mem_iUnion₂.1 x.2
  have hloc (x₀ : V) : ∀ᶠ x in 𝓝 x₀, σ x = σ x₀ := by
    filter_upwards [continuous_subtype_val.continuousAt (isOpen_smallStar.mem_nhds (hxσ x₀))]
      with x hx
    exact eq_of_mem_smallStar (hxσ x) hx
  let D : Set X := range fun s : T.faces => T.barycentre s.1 s.2
  have : Finite D := (finite_range _).to_subtype
  let g : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let b (x : V) : D := ⟨T.barycentre (σ x) (hσ x), ⟨σ x, hσ x⟩, rfl⟩
  let p : C(V, D) := ⟨b, continuous_iff_continuousAt.2 fun x₀ =>
    (continuousAt_const (y := b x₀)).congr <| by
      filter_upwards [hloc x₀] with x hx
      simp only [b, hx]⟩
  let S : unitInterval × V → X := fun z => T.toHomeomorph
    ⟨_, segment_mem_of_mem_smallStar ha (hσ z.2) (hxσ z.2) z.1.2⟩
  have hS : Continuous S := T.toHomeomorph.continuous.comp <| Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun z₀ => by
      have h1 : Continuous fun z : unitInterval × V => (1 - z.1 : ℝ) • coords T z.2 +
          (z.1 : ℝ) • (T.barycentreCoord (σ z₀.2) (hσ z₀.2)).1 := by fun_prop
      refine h1.continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hloc z₀.2)] with z hz
      simp only [hz]) _
  let H : ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) (g.comp p) :=
    { toFun := S
      continuous_toFun := hS
      map_zero_left := fun x => by
        refine (congrArg T.toHomeomorph (Subtype.ext ?_)).trans (T.toHomeomorph.apply_symm_apply x)
        simp
        rfl
      map_one_left := fun x => congrArg T.toHomeomorph (Subtype.ext (by simp)) }
  obtain ⟨ζ, rfl⟩ := h
  refine map_mem_range_of_homotopic ⟨H⟩ (carriedChains_map_injective V 0 ?_)
  rw [map_zero]
  exact (congrArg (fun f => f.hom ζ) ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)))).comm 1 0)).symm.trans hc

/-- The part of the small star of a simplex inside the simplex is path-connected. -/
theorem isPathConnected_smallStar_inter_simplex (hs : s ∈ T.faces) (ha : 0 < a)
    (has : a < (s.card : ℝ)⁻¹) : IsPathConnected (T.smallStar a s ∩ T.simplex s) := by
  let K : Set (Fin T.numVertices → ℝ) := {y | y ∈ closedFace s ∧ ∀ i ∈ s, a < y i}
  have hK : Convex ℝ K := fun y hy z hz b c hb hc hbc =>
    ⟨convex_closedFace s hy.1 hz.1 hb hc hbc, fun i hi =>
      convex_Ioi a (hy.2 i hi) (hz.2 i hi) hb hc hbc⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (hK.isPathConnected
    ⟨_, barycentre_mem_closedFace (T.nonempty_of_mem s hs), fun i hi => by rwa [if_pos hi]⟩)
  let f (y : K) : X := T.toHomeomorph ⟨y, closedFace_subset_realization T.complex hs y.2.1⟩
  have hf : Continuous f := by fun_prop
  have h1 : T.smallStar a s ∩ T.simplex s = range f := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨⟨y, hy, fun i hi => ?_⟩, rfl⟩
      have := hx.1 i hi
      rwa [coords_toHomeomorph] at this
    · rintro ⟨y, rfl⟩
      refine ⟨⟨fun i hi => ?_, ?_⟩, _, y.2.1, rfl⟩ <;> rw [coords_toHomeomorph]
      · exact y.2.2 i hi
      · rwa [Finset.sum_eq_zero fun i hi => y.2.1.2 i (Finset.mem_compl.1 hi)]
  rw [h1]
  exact isPathConnected_range hf

end TriangulationB
