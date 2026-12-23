/-
The colour of a diagram, read off a shift of it in normal position.
-/
import Canon.Bridge.Proofs.Export.Skein.ShiftedCurve
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead

/-!
# The colour of a diagram from a shift in normal position

A system of disjoint simple curves that shift the curves of a diagram and together lie in each
face along disjoint face arcs is in normal position curve by curve.  So each counts the colour
of its curve, and all of them count the colour of the diagram.

## Main definitions

* `Export.IsShiftedCurve`: a simple curve homotopic to a shift of a curve.

## Main results

* `Export.even_sum_ncard`, `Export.edgeSum_eq_ncard`
-/

noncomputable section

open Set Filter Topology Function

namespace Export

open Canon Canon.IdealTriangulation Canon.Skein Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {T : Canon.IdealTriangulation S}

variable (T) in
/-- A simple curve off the marked points that is a shift of `γ` up to homotopy: for an arc it is
the middle of an arc homotopic to `γ` with tails along boundary sides to their head vertices, for
a loop it is freely homotopic to `γ` off the marked points. -/
structure IsShiftedCurve (isArc : Bool) (γ x : ℝ → S.carrier) : Prop where
  arc : isArc = true → ContinuousOn x (Icc 0 1) ∧ InjOn x (Icc 0 1) ∧
    ∃ y, IsArcHomotopic γ y ∧ HasHeadTails T y ∧
      EqOn x (fun v => y ((v + 1) / 3)) (Icc 0 1)
  loop : isArc = false → Continuous x ∧ Periodic x 1 ∧ (∀ s t, x s = x t → ∃ k : ℤ, t = s + k) ∧
    ∃ H : ℝ × ℝ → S.carrier, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), H q ∉ S.marked) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ u, H (r, u + 1) = H (r, u)) ∧
      (∀ u, H (0, u) = γ u) ∧ ∀ u, H (1, u) = x u
  notMem_marked : ∀ t ∈ bif isArc then Icc (0 : ℝ) 1 else univ, x t ∉ S.marked

/-- The points of a curve. -/
def curveImage (isArc : Bool) (x : ℝ → S.carrier) : Set S.carrier :=
  x '' bif isArc then Icc (0 : ℝ) 1 else univ

/-- The points of a shifted curve are closed. -/
lemma IsShiftedCurve.isClosed {a : Bool} {γ x : ℝ → S.carrier} (h : IsShiftedCurve T a γ x) :
    IsClosed (curveImage a x) := by
  cases a
  · obtain ⟨hc, hper, -⟩ := h.loop rfl
    rw [curveImage, cond_false, image_univ]
    exact (hper.compact_of_continuous one_ne_zero hc).isClosed
  · exact (isCompact_Icc.image_of_continuousOn (h.arc rfl).1).isClosed

variable (T) in
/-- In each face the set consists of disjoint face arcs. -/
def HasFaceArcs (X : Set S.carrier) : Prop :=
  ∀ f, ∃ (N : ℕ) (u : Fin N → ℝ → EuclideanPlane), (∀ i, IsFaceArc (u i)) ∧
    Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
    stdTriangle ∩ T.face f ⁻¹' X = ⋃ i, u i '' Icc 0 1

/-- A closed part with closed rest has face arcs. -/
lemma HasFaceArcs.of_isClosed {A R : Set S.carrier} (h : HasFaceArcs T (A ∪ R)) (hA : IsClosed A)
    (hR : IsClosed R) (hd : Disjoint A R) : HasFaceArcs T A := by
  classical
  intro f
  obtain ⟨N, u, hu, hdu, hcov⟩ := h f
  let K : Finset (Fin N) := Finset.univ.filter fun i => T.face f (u i 0) ∈ A
  let e := K.equivFin.symm
  refine ⟨K.card, fun j => u (e j), fun j => hu _,
    fun j j' hne => hdu fun he => hne (e.injective (Subtype.ext he)), Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hzA⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 (hcov.subset ⟨hz, .inl hzA⟩)
    refine mem_iUnion.2 ⟨e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, s, hs,
      by simp⟩
    by_contra h0
    have hc := isPreconnected_Icc.image _
      ((T.face_continuousOn f).comp (hu i).continuousOn (hu i).mapsTo_stdTriangle)
    have hsub : (fun r => T.face f (u i r)) '' Icc 0 1 ⊆ A ∪ R := by
      rintro _ ⟨r, hr, rfl⟩
      exact (hcov.superset (mem_iUnion.2 ⟨i, r, hr, rfl⟩)).2
    obtain ⟨y, -, hyA, hyR⟩ := isPreconnected_closed_iff.1 hc A R hA hR hsub
      ⟨_, mem_image_of_mem _ hs, hzA⟩
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
        (hsub (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))).resolve_left h0⟩
    exact hd.notMem_of_mem_left hyA hyR
  · refine iUnion_subset fun j => ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hu _).mapsTo_stdTriangle hs, ?_⟩
    by_contra h0
    have hc := isPreconnected_Icc.image _
      ((T.face_continuousOn f).comp (hu (e j)).continuousOn (hu (e j)).mapsTo_stdTriangle)
    have hsub : (fun r => T.face f (u (e j) r)) '' Icc 0 1 ⊆ A ∪ R := by
      rintro _ ⟨r, hr, rfl⟩
      exact (hcov.superset (mem_iUnion.2 ⟨e j, r, hr, rfl⟩)).2
    obtain ⟨y, -, hyA, hyR⟩ := isPreconnected_closed_iff.1 hc A R hA hR hsub
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
        (Finset.mem_filter.1 (e j).2).2⟩
      ⟨_, mem_image_of_mem _ hs, (hsub (mem_image_of_mem _ hs)).resolve_left h0⟩
    exact hd.notMem_of_mem_left hyA hyR

/-- A set with face arcs has finitely many points on each edge, in each face an even number. -/
theorem even_sum_ncard {X : Set S.carrier} (h : HasFaceArcs T X) :
    (∀ e, (X ∩ (T.edge e).inner).Finite) ∧
      ∀ f, Even (∑ m, (X ∩ (T.edge (T.side f m)).inner).ncard) := by
  classical
  choose N u hu hd hcov using h
  let P : ∀ f, Fin (N f) × Bool → EuclideanPlane := fun f p => u f p.1 (endTime p.2)
  have hside : ∀ f p, ∃ m, P f p ∈ stdTriangleSide m := fun f p => by
    obtain ⟨k, l, -, h0, h1⟩ := (hu f p.1).exists_sides
    obtain ⟨i, b⟩ := p
    cases b
    exacts [⟨k, h0⟩, ⟨l, h1⟩]
  choose g hg using hside
  have hP : ∀ f, Injective (P f) := by
    rintro f ⟨i, b⟩ ⟨i', b'⟩ he
    obtain rfl : i = i' := by_contra fun hne => (hd f hne).notMem_of_mem_left
      (mem_image_of_mem _ (endTime_mem b))
      (show u f i (endTime b) ∈ _ from
        (show u f i (endTime b) = u f i' (endTime b') from he) ▸
          mem_image_of_mem _ (endTime_mem b'))
    have := (hu f i).injOn (endTime_mem b) (endTime_mem b') he
    cases b <;> cases b' <;> simp [endTime] at this ⊢
  have himg : ∀ f m, X ∩ (T.edge (T.side f m)).inner =
      (fun p => T.face f (P f p)) '' {p | g f p = m} := by
    intro f m
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hyX, hye⟩
      obtain ⟨z, hz, rfl⟩ := (T.face_side f m).surjOn hye
      obtain ⟨i, s, hs, rfl⟩ :=
        mem_iUnion.1 ((hcov f).subset ⟨stdTriangleSide_subset m hz, hyX⟩)
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · exact ⟨(i, false), eq_of_mem_stdTriangleSide (hg f (i, false)) hz, rfl⟩
      · exact ⟨(i, true), eq_of_mem_stdTriangleSide (hg f (i, true)) hz, rfl⟩
      · exact absurd ((hu f i).mapsTo hs') (stdTriangleSide_subset_boundary m hz).2
    · rintro _ ⟨p, rfl, rfl⟩
      exact ⟨((hcov f).superset (mem_iUnion.2 ⟨p.1, _, endTime_mem p.2, rfl⟩)).2,
        (T.face_side f _).mapsTo (hg f p)⟩
  refine ⟨fun e => ?_, fun f => ?_⟩
  · obtain ⟨⟨f, m⟩, rfl⟩ := T.exists_side_eq e
    rw [himg f m]
    exact toFinite _
  · have hcard : ∀ m, (X ∩ (T.edge (T.side f m)).inner).ncard =
        (Finset.univ.filter fun p => g f p = m).card := fun m => by
      rw [himg f m, InjOn.ncard_image, ncard_eq_toFinset_card']
      · simp
      · rintro p rfl q hq he
        exact hP f ((T.face_side f (g f p)).injOn (hg f p)
          (by have := hg f q; rwa [hq] at this) he)
    simp only [hcard]
    rw [← Finset.card_eq_sum_card_fiberwise (f := g f) fun p _ => Finset.mem_univ (g f p),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    exact even_two.mul_left _

/-- A shifted arc with face arcs is in normal position. -/
lemma IsShiftedCurve.isNormalArc {γ x : ℝ → S.carrier} (h : IsShiftedCurve T true γ x)
    (hf : HasFaceArcs T (curveImage true x)) : IsNormalArc T x := by
  obtain ⟨hc, hinj, y, -, ht, he⟩ := h.arc rfl
  refine ⟨hc, hinj, h.notMem_marked, ?_, hf⟩
  obtain ⟨s, -, hs, -⟩ := ht false
  obtain ⟨t, -, ht, -⟩ := ht true
  refine ⟨.inr (mem_iUnion.2 ⟨T.side s.1 s.2, ?_⟩), .inr (mem_iUnion.2 ⟨T.side t.1 t.2, ?_⟩)⟩
  · have h1 := hs (1 / 3) (right_mem_Ioc.2 (by norm_num))
    rw [he (left_mem_Icc.2 zero_le_one)]
    norm_num [tailTime] at h1 ⊢
    exact h1
  · have h1 := ht (1 / 3) (right_mem_Ioc.2 (by norm_num))
    rw [he (right_mem_Icc.2 zero_le_one)]
    norm_num [tailTime] at h1 ⊢
    exact h1

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))]
  {B : ShiftBoxes S} {D : CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- The colour of a single curve counts its shift. -/
lemma corner_eq_of_isShiftedCurve (h : B.HasNormalColour T D c) {i : Fin D.numCurves}
    (hone : ∀ i', i' = i) {x : ℝ → S.carrier}
    (hx : IsShiftedCurve T (D.isArc i) (D.curve i) x)
    (hf : HasFaceArcs T (curveImage (D.isArc i) x)) (l : Fin T.numFaces × Fin 3) :
    T.gluing.corner (fun e => ((curveImage (D.isArc i) x ∩ (T.edge e).inner).ncard : ℤ)) l =
      (c l : ℤ) := by
  cases hi : D.isArc i
  · obtain ⟨hxc, hper, hinj, H, hH, hm, hHp, h0, h1⟩ := hx.loop hi
    rw [hi] at hf
    have hnl : T.IsNormalLoop x :=
      { continuous := hxc
        periodic := hper
        injective := hinj
        notMem_marked := fun t => hx.notMem_marked t (by rw [hi]; exact mem_univ t)
        exists_faceArcs := fun f => by
          have := hf f
          simpa only [curveImage, cond_false, image_univ] using this }
    simpa only [curveImage, cond_false, image_univ] using
      corner_eq_of_isNormalLoop h hone hi hnl hH hm hHp h0 h1 l
  · obtain ⟨-, -, y, hy, ht, he⟩ := hx.arc hi
    rw [hi] at hf hx
    exact corner_eq_of_isNormalArc h hone hi hy ht (hx.isNormalArc hf) he l

/-- **The colour of a diagram counts every shift of it in normal position.** -/
theorem edgeSum_eq_ncard (hS : S.BoundaryMarked) (hD : D.IsIrreducible)
    (h : B.HasNormalColour T D c) {x : Fin D.numCurves → ℝ → S.carrier}
    (hx : ∀ i, IsShiftedCurve T (D.isArc i) (D.curve i) (x i))
    (hd : Pairwise (Disjoint on fun i => curveImage (D.isArc i) (x i)))
    (hf : HasFaceArcs T (⋃ i, curveImage (D.isArc i) (x i))) (e : Fin T.numEdges) :
    T.gluing.edgeSum (fun l => (c l : ℤ)) e =
      (((⋃ i, curveImage (D.isArc i) (x i)) ∩ (T.edge e).inner).ncard : ℤ) := by
  classical
  set A := fun i => curveImage (D.isArc i) (x i) with hA
  have hfi : ∀ i, HasFaceArcs T (A i) := fun i => by
    refine HasFaceArcs.of_isClosed (R := ⋃ j : {j // j ≠ i}, A j) ?_ (hx i).isClosed
      (isClosed_iUnion_of_finite fun j => (hx j).isClosed) ?_
    · convert hf using 1
      ext y
      simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop]
      exact ⟨fun hy => hy.elim (fun hy => ⟨i, hy⟩) fun ⟨j, _, hy⟩ => ⟨j, hy⟩,
        fun ⟨j, hy⟩ => if hj : j = i then .inl (hj ▸ hy) else .inr ⟨j, hj, hy⟩⟩
    · simp only [disjoint_iUnion_right]
      exact fun j => hd j.2.symm
  have hsingle : ∀ i, ∃ c, B.HasNormalColour T (D.single i) c := fun i =>
    ShiftBoxes.exists_hasNormalColour ⟨hD.1.single i, fun _ => hD.2 i⟩
  choose cs hcs using hsingle
  obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq e
  rw [TriangleGluing.edgeSum_side h.isCornerData l]
  have hone : ∀ i, (cs i l : ℤ) + cs i (TriangleGluing.prevSide l) =
      ((A i ∩ (T.edge (T.gluing.side l.1 l.2)).inner).ncard : ℤ) := fun i => by
    set n : Fin T.numEdges → ℤ := fun e => ((A i ∩ (T.edge e).inner).ncard : ℤ)
    have hbal : T.gluing.IsBalanced n := fun f => by
      have := (even_sum_ncard (hfi i)).2 f
      rw [Fin.sum_univ_three] at this
      simp only [n, ← Nat.cast_add]
      exact (Int.even_coe_nat _).2 this
    have hi := corner_eq_of_isShiftedCurve (hcs i) (i := (⟨0, one_pos⟩ : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (hx i) (hfi i)
    rw [← hi l, ← hi (TriangleGluing.prevSide l)]
    exact TriangleGluing.corner_add_corner_prevSide hbal l
  rw [ShiftBoxes.HasNormalColour.eq_sum hS h hcs]
  simp only [Finset.sum_apply, Nat.cast_sum, ← Finset.sum_add_distrib, hone]
  rw [iUnion_inter, ncard_iUnion_of_finite (fun i => (even_sum_ncard (hfi i)).1 _)
    fun i j hij => (hd hij).mono inter_subset_left inter_subset_left, finsum_eq_sum_of_fintype,
    Nat.cast_sum]

end Export

end
