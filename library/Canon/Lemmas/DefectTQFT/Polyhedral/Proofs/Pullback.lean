/-
Triangulations pulled back along maps that are coverings over the open simplices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.ComplementaryLemmas.SConstructible.OpenSimplex
import Canon.Lemmas.DefectTQFT.Polyhedral.Sheet
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Complex
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedra
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Polyhedron
import Canon.Lemmas.Triangulation.GeometricComplex

/-!
# Pulling back a triangulation

Let `p` be a finite-to-one map of a compact space `B` onto a part of the realisation of a finite
complex, that is a local homeomorphism over each open simplex.  Then `B` has a triangulation on
whose simplices `p` is affine and injective.

Route: the sheets over the closed simplices are the cells of `B`; with one further coordinate for
each of them, positive on its open star, `p` becomes an embedding with a polyhedron as image.

## Main results

* `Canon.IsPiecewiseCovering.exists_triangulation`
-/

open Set Filter Topology AbstractSimplicialComplex Geometry.SimplicialComplex PiecewiseLinear

namespace Canon

variable {ι : Type} [Fintype ι]

/-- A point of an open simplex lies in the closed one. -/
theorem openSimplex_subset_closedFace (s : Finset ι) : openSimplex s ⊆ closedFace s := by
  classical
  rintro y ⟨h0, hpos, h1⟩
  refine ⟨⟨fun i => ?_, ?_⟩, h0⟩
  · by_cases hi : i ∈ s
    exacts [(hpos i hi).le, (h0 i hi).ge]
  · rw [← h1]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h0 i hi).symm

/-- A point of a closed simplex with positive coordinates lies in the open one. -/
theorem mem_openSimplex_of_mem_closedFace {s : Finset ι} {y : ι → ℝ} (hy : y ∈ closedFace s)
    (hpos : ∀ i ∈ s, 0 < y i) : y ∈ openSimplex s := by
  refine ⟨hy.2, hpos, ?_⟩
  rw [← hy.1.2]
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi

/-- The closed simplex is the closure of the open one. -/
theorem closure_openSimplex {s : Finset ι} (hs : s.Nonempty) :
    closure (openSimplex s) = closedFace s := by
  refine Subset.antisymm (closure_minimal (openSimplex_subset_closedFace s)
    (isClosed_closedFace s)) fun y hy => ?_
  obtain ⟨β, hβ⟩ := ComplementaryLemmas.SConstructible.nonempty_openSimplex hs
  have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hcont : Continuous fun t : ℝ => (1 - t) • y + t • β := by fun_prop
  have := map_mem_closure hcont h0 (t := openSimplex s) fun t ht => by
    refine mem_openSimplex_of_mem_closedFace (convex_closedFace s hy
      (openSimplex_subset_closedFace s hβ) (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel _ _))
      fun i hi => ?_
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hy.1.1 i))
      (mul_pos ht.1 (hβ.2.1 i hi))
  simpa using this

/-- Closed simplices are compact polyhedra. -/
theorem isCompactPolyhedron_closedFace (s : Finset ι) : IsCompactPolyhedron (closedFace s) := by
  classical
  have h := TriangulationB.linearCombination_image_closedFace
    (fun i : ι => (Pi.single i 1 : ι → ℝ)) s
  have hid : ⇑(Fintype.linearCombination ℝ fun i : ι => (Pi.single i 1 : ι → ℝ)) = id :=
    funext fun y => by
      rw [Fintype.linearCombination_apply]
      exact (pi_eq_sum_univ' y).symm
  rw [hid, image_id] at h
  exact h ▸ GluingSpines.isCompactPolyhedron_convexHull (s.finite_toSet.image _)

/-- Each point of the realisation of a complex lies in an open simplex. -/
theorem exists_mem_openSimplex {K : AbstractSimplicialComplex ι} {y : ι → ℝ}
    (hy : y ∈ K.stdRealization) : ∃ s ∈ K.faces, y ∈ openSimplex s := by
  classical
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  have hs : ∀ i, i ∈ Finset.univ.filter (fun i => 0 < y i) ↔ 0 < y i := by simp
  refine ⟨Finset.univ.filter fun i => 0 < y i, (K.isRelLowerSet_faces ht).2 (fun i hi => ?_) ?_,
    mem_openSimplex_of_mem_closedFace ⟨hyt.1, fun i hi => ?_⟩ fun i hi => (hs i).1 hi⟩
  · exact mem_of_mem_closedFace_of_ne_zero hyt ((hs i).1 hi).ne'
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hyt.1.2.trans_ne one_ne_zero)
    exact ⟨i, (hs i).2 ((hyt.1.1 i).lt_of_ne' hi)⟩
  · exact ((hyt.1.1 i).eq_or_lt.resolve_right fun h => hi ((hs i).2 h)).symm

variable {B : Type*} [TopologicalSpace B]

/-- A finite-to-one map into the realisation of a complex that is a local homeomorphism over each
open simplex. -/
structure IsPiecewiseCovering (K : AbstractSimplicialComplex ι) (p : B → ι → ℝ) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous p
  /-- The values lie in the realisation. -/
  mem (b : B) : p b ∈ K.stdRealization
  /-- The fibres are finite. -/
  finite_fibre (y : ι → ℝ) : (p ⁻¹' {y}).Finite
  /-- Over an open simplex the map is a local homeomorphism. -/
  isLocalHomeomorph : ∀ s ∈ K.faces, IsLocalHomeomorph ((openSimplex s).restrictPreimage p)

/-- The sheets over the simplices. -/
def sheets (K : AbstractSimplicialComplex ι) (p : B → ι → ℝ) : Set (Finset ι × Set B) :=
  {q | q.1 ∈ K.faces ∧ IsSheet p (closedFace q.1) q.2}

namespace IsPiecewiseCovering

variable {K : AbstractSimplicialComplex ι} {p : B → ι → ℝ} (h : IsPiecewiseCovering K p)
include h

variable [CompactSpace B] [T2Space B]

/-- Each point lies on a sheet over its simplex. -/
theorem exists_sheet {b : B} {s : Finset ι} (hs : s ∈ K.faces) (hb : p b ∈ openSimplex s) :
    ∃ D, (s, D) ∈ sheets K p ∧ b ∈ D := by
  obtain ⟨D, hD, hbD⟩ := exists_isSheet h.continuous
    (ComplementaryLemmas.SConstructible.convex_openSimplex s) (fun y _ => h.finite_fibre y)
    (h.isLocalHomeomorph s hs) hb
  rw [closure_openSimplex (K.isRelLowerSet_faces hs).1] at hD
  exact ⟨D, ⟨hs, hD⟩, hbD⟩

/-- Two sheets that meet over an open simplex agree over the closed one. -/
theorem mem_of_mem {q q' : Finset ι × Set B} (hq : q ∈ sheets K p) (hq' : q' ∈ sheets K p) {b : B}
    (hb : b ∈ q.2) (hb' : b ∈ q'.2) {s : Finset ι} (hs : s ∈ K.faces) (hbs : p b ∈ openSimplex s)
    {x : B} (hx : x ∈ q.2) (hxs : p x ∈ closedFace s) : x ∈ q'.2 := by
  have hne := (K.isRelLowerSet_faces hs).1
  have hres {q : Finset ι × Set B} (hq : q ∈ sheets K p) (hb : b ∈ q.2) :
      IsSheet p (closure (openSimplex s)) (q.2 ∩ p ⁻¹' closedFace s) := by
    rw [closure_openSimplex hne]
    refine ⟨hq.2.isClosed.inter ((isClosed_closedFace s).preimage h.continuous),
      fun x hx => hx.2, hq.2.bijOn.injOn.mono inter_subset_left, fun y hy => ?_⟩
    have hsq : s ⊆ q.1 := fun i hi => mem_of_mem_closedFace_of_ne_zero (hq.2.bijOn.mapsTo hb)
      (hbs.2.1 i hi).ne'
    obtain ⟨x, hx, rfl⟩ := hq.2.bijOn.surjOn (closedFace_mono hsq hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hbF := openSimplex_subset_closedFace s hbs
  exact (((hres hq hb).eq_of_mem (hres hq' hb') h.continuous
    (ComplementaryLemmas.SConstructible.convex_openSimplex s) (fun y _ => h.finite_fibre y)
    (h.isLocalHomeomorph s hs) hbs ⟨hb, hbF⟩ ⟨hb', hbF⟩).subset ⟨hx, hxs⟩).1

/-- There are finitely many sheets. -/
theorem finite_sheets : (sheets K p).Finite := by
  have hsub : sheets K p ⊆ ⋃ s ∈ K.faces, (s, ·) '' {D | IsSheet p (closedFace s) D} :=
    fun q hq => mem_iUnion₂.2 ⟨q.1, hq.1, q.2, hq.2, rfl⟩
  refine ((toFinite K.faces).biUnion fun s hs => Finite.image _ ?_).subset hsub
  obtain ⟨β, hβ⟩ := ComplementaryLemmas.SConstructible.nonempty_openSimplex (K.isRelLowerSet_faces hs).1
  refine ((h.finite_fibre β).biUnion (t := fun b => {D | IsSheet p (closedFace s) D ∧ b ∈ D})
    fun b hb => Set.Subsingleton.finite fun D hD D' hD' => ?_).subset fun D hD => ?_
  · have hsub {D D' : Set B} (hD : IsSheet p (closedFace s) D ∧ b ∈ D)
        (hD' : IsSheet p (closedFace s) D' ∧ b ∈ D') : D ⊆ D' := fun x hx =>
      h.mem_of_mem (q := (s, D)) (q' := (s, D')) ⟨hs, hD.1⟩ ⟨hs, hD'.1⟩ hD.2 hD'.2 hs
        (mem_of_eq_of_mem hb hβ) hx (hD.1.bijOn.mapsTo hx)
    exact (hsub hD hD').antisymm (hsub hD' hD)
  · obtain ⟨b, hb, hbβ⟩ := IsSheet.bijOn hD |>.surjOn (openSimplex_subset_closedFace s hβ)
    exact mem_iUnion₂.2 ⟨b, hbβ, hD, hb⟩

/-- **The polyhedral structure of the source.** Finitely many further coordinates make `p` an
embedding whose image is a polyhedron. -/
theorem exists_polyhedral_embedding : ∃ (m : ℕ) (g : B → Fin m → ℝ), Continuous g ∧
    Function.Injective (fun b => (g b, p b)) ∧ IsCompactPolyhedron (range fun b => (g b, p b)) := by
  classical
  have := h.finite_sheets.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (sheets K p)
  have hne (q : sheets K p) : q.1.1.Nonempty := (K.isRelLowerSet_faces q.2.1).1
  -- the least coordinate in a simplex, on the sheets that contain a given one
  let J (D : Set B) (y : ι → ℝ) (k : Fin m) : ℝ :=
    if (e.symm k).1.2 ⊆ D then (e.symm k).1.1.inf' (hne _) y else 0
  have hJ {q q' q'' : sheets K p} {b : B} (hb' : b ∈ q'.1.2) (hb'' : b ∈ q''.1.2)
      (hq : q.1.2 ⊆ q'.1.2) (hpos : 0 < q.1.1.inf' (hne q) (p b)) : q.1.2 ⊆ q''.1.2 := by
    obtain ⟨s, hs, hbs⟩ := exists_mem_openSimplex (h.mem b)
    have hqs : q.1.1 ⊆ s := fun i hi => by_contra fun his =>
      ((Finset.lt_inf'_iff _).1 hpos i hi).ne' (hbs.1 i his)
    exact fun x hx => h.mem_of_mem q'.2 q''.2 hb' hb'' hs hbs (hq hx)
      (closedFace_mono hqs (q.2.2.bijOn.mapsTo hx))
  have hcont (D : Set B) : Continuous (J D) := continuous_pi fun k => by
    by_cases hq : (e.symm k).1.2 ⊆ D
    · simpa only [J, if_pos hq] using
        Continuous.finset_inf'_apply (hne _) fun i _ => continuous_apply i
    · simpa only [J, if_neg hq] using continuous_const
  have hsel (D : Set B) (S : Set (ι → ℝ)) : IsAffineSelectionOn (J D) S :=
    FurtherTheory.SmoothTriangulation.isAffineSelectionOn_pi fun k => by
      by_cases hq : (e.symm k).1.2 ⊆ D
      · refine ⟨(e.symm k).1.1.image fun i => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap,
          fun y _ => ?_⟩
        obtain ⟨i, hi, hy⟩ := Finset.exists_mem_eq_inf' (hne (e.symm k)) y
        exact ⟨_, Finset.mem_image_of_mem _ hi, (if_pos hq).trans hy⟩
      · simpa only [J, if_neg hq] using isAffineSelectionOn_const 0 S
  choose s hs hbs using fun b => exists_mem_openSimplex (h.mem b)
  choose D hD hbD using fun b => h.exists_sheet (hs b) (hbs b)
  have hkey {b : B} {q : sheets K p} (hb : b ∈ q.1.2) : J (D b) (p b) = J q.1.2 (p b) := by
    funext k
    have h0 : 0 ≤ (e.symm k).1.1.inf' (hne _) (p b) := (Finset.le_inf'_iff _ _).2 fun i _ =>
      (K.realization_subset_stdSimplex (h.mem b)).1 i
    rcases h0.eq_or_lt with h0 | h0
    · simp only [J, ← h0, ite_self]
    · exact if_congr ⟨fun hr => hJ (q' := ⟨_, hD b⟩) (hbD b) hb hr h0,
        fun hr => hJ (q'' := ⟨_, hD b⟩) hb (hbD b) hr h0⟩ rfl rfl
  refine ⟨m, fun b => J (D b) (p b), ?_, fun b b' hbb => ?_, ?_⟩
  · refine (locallyFinite_of_finite fun q : sheets K p => q.1.2).continuous
      (iUnion_eq_univ_iff.2 fun b => ⟨⟨_, hD b⟩, hbD b⟩) (fun q => q.2.2.isClosed) fun q => ?_
    exact ((hcont q.1.2).comp h.continuous).continuousOn.congr fun b hb => hkey hb
  · obtain ⟨hg, hp⟩ := Prod.ext_iff.1 hbb
    let q : sheets K p := ⟨_, hD b⟩
    have hsub : D b ⊆ D b' := by
      by_contra hn
      have := congrFun hg (e q)
      simp only [J, e.symm_apply_apply, q, subset_rfl, if_true, if_neg hn] at this
      exact ((Finset.lt_inf'_iff (hne q)).2 (hbs b).2.1).ne' this
    exact (hD b').2.bijOn.injOn (hsub (hbD b)) (hbD b') hp
  · have hrange : range (fun b => (J (D b) (p b), p b)) =
        ⋃ q : sheets K p, (fun y => (J q.1.2 y, y)) '' closedFace q.1.1 := by
      refine Subset.antisymm ?_ (iUnion_subset fun q => ?_)
      · rintro _ ⟨b, rfl⟩
        exact mem_iUnion.2 ⟨⟨_, hD b⟩, p b, (hD b).2.bijOn.mapsTo (hbD b), rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨b, hb, rfl⟩ := q.2.2.bijOn.surjOn hy
        exact ⟨b, Prod.ext (hkey hb) rfl⟩
    rw [hrange]
    exact GluingSpines.isCompactPolyhedron_iUnion fun q =>
      FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image
        (isCompactPolyhedron_closedFace q.1.1) ((hcont q.1.2).prodMk continuous_id).continuousOn
        ((hsel q.1.2 _).prodMk (isAffineSelectionOn_affine (AffineMap.id ℝ (ι → ℝ)) _))
        fun y _ y' _ hy => congrArg Prod.snd hy

/-- **Pulling back a triangulation.** The source has a triangulation on whose simplices the map is
affine and injective. -/
theorem exists_triangulation : ∃ (T : TriangulationB B) (v : Fin T.numVertices → ι → ℝ),
    (∀ z : T.complex.stdRealization,
      p (T.toHomeomorph z) = Fintype.linearCombination ℝ v (z : Fin T.numVertices → ℝ)) ∧
    ∀ s ∈ T.faces, InjOn (Fintype.linearCombination ℝ v) (closedFace s) := by
  obtain ⟨m, g, hg, hinj, C, hC, hCr⟩ := h.exists_polyhedral_embedding
  have hemb : IsEmbedding fun b => (g b, p b) :=
    ((hg.prodMk h.continuous).isClosedEmbedding hinj).isEmbedding
  obtain ⟨T, w, -, hT⟩ := FurtherTheory.SmoothTriangulation.exists_triangulation_of_space C hC
    ((Homeomorph.setCongr hCr).trans hemb.toHomeomorph.symm)
  have hval (z : T.complex.stdRealization) : p (T.toHomeomorph z) =
      Fintype.linearCombination ℝ (fun i => (w i).2) (z : Fin T.numVertices → ℝ) := by
    obtain ⟨hz, hTz⟩ := hT z
    have h1 : (g (T.toHomeomorph z), p (T.toHomeomorph z)) =
        Fintype.linearCombination ℝ w (z : Fin T.numVertices → ℝ) := by
      rw [hTz]
      exact congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨_, hCr ▸ hz⟩)
    rw [show p (T.toHomeomorph z) = _ from congrArg Prod.snd h1, Fintype.linearCombination_apply,
      Fintype.linearCombination_apply, Prod.snd_sum]
    rfl
  refine ⟨T, fun i => (w i).2, hval, fun s hs z hz z' hz' hzz => ?_⟩
  by_contra hne
  -- the map is constant on the segment between two points with the same image
  have hmem (t : Icc (0 : ℝ) 1) : (1 - (t : ℝ)) • z + (t : ℝ) • z' ∈ T.complex.stdRealization :=
    closedFace_subset_realization T.complex hs
      (convex_closedFace s hz hz' (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
  have hfib := h.finite_fibre (Fintype.linearCombination ℝ (fun i => (w i).2) z)
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  have hinf : (range fun t : Icc (0 : ℝ) 1 => T.toHomeomorph ⟨_, hmem t⟩).Infinite := by
    refine infinite_range_of_injective fun t t' htt => Subtype.ext ?_
    have h1 : (1 - (t : ℝ)) • z + (t : ℝ) • z' = (1 - (t' : ℝ)) • z + (t' : ℝ) • z' :=
      congrArg Subtype.val (T.toHomeomorph.injective htt)
    have h2 : ((t : ℝ) - t') • (z' - z) = 0 := by
      rw [← sub_eq_zero.2 h1]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right fun h => hne (sub_eq_zero.1 h).symm)
  refine hinf (hfib.subset ?_)
  rintro _ ⟨t, rfl⟩
  rw [mem_preimage, hval, mem_singleton_iff, map_add, map_smul, map_smul, ← hzz, ← add_smul,
    sub_add_cancel, one_smul]

end IsPiecewiseCovering

end Canon
