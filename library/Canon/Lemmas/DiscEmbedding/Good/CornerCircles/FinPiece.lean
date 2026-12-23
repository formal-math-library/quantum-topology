/-
Pieces hung on filled corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinSqueeze
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Pieces

/-!
# Pieces hung on filled corners

A set which squeezes onto graphs from the circle of a corner, met by the filled corner only on
that circle, makes with the filled corner a set which does so from the double point loop, and
whose loops die where its loops die.  The rows of one disc are intervals of the real line in one
diffeomorphic coordinate, so the disc squeezes onto all its double point loops and arcs through
given points of its rim.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.isGraphCollapsible_fin_union`: the hung piece.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.loopNullPiece_fin_union`: its loops die.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_squeezesOnto_disc_rowLoops`: the disc under it.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The circle lies on the filled corner and the double point loop. -/
theorem range_loop_subset (h : pq ∈ C.pairs) :
    (range fun x : ℝ => P.loop pq ((x : ℂ), 0)) ⊆ P.fin pq ∪ P.rowLoop pq := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨ht, htr, htl⟩ := P.scale_pos
  simp only
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    obtain ⟨h1, h2⟩ := P.stripPos_mem hx
    exact Or.inr ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  rw [P.loop_line_box h (n := n) ⟨hx.1, by linarith [hx.2]⟩]
  set u := 4 * (x - n) - 2
  have hu1 : -1 < u := by linarith [hx.1]
  have hu2 : u < 2 := by linarith [hx.2]
  rcases lt_or_ge u 0 with h0 | h0
  · have hf := mul_le_mul_of_nonneg_left (show 1 - u ≤ 2 by linarith) ht.le
    have hg := mul_nonneg ht.le (show 0 ≤ 1 - u by linarith)
    refine Or.inr ⟨P.len + -(P.scale * (1 - u)), ⟨by linarith, by linarith⟩, ?_⟩
    simp only
    rw [cornerFoot_of_nonpos h0.le, cornerFoot_of_le (show 1 / 4 ≤ 1 - u by linarith),
      P.row_eq_snd h (abs_lt.2 ⟨by linarith, by linarith⟩)]
    simp
  rcases le_or_gt u 1 with h1 | h1
  · exact Or.inl (P.corner_subset_fin pq ⟨_, ⟨u, ⟨h0, h1⟩, rfl⟩, rfl⟩)
  have hf := mul_le_mul_of_nonneg_left hu2.le ht.le
  have hg := mul_nonneg ht.le (show 0 ≤ u by linarith)
  refine Or.inr ⟨P.scale * u, ⟨hg, by linarith⟩, ?_⟩
  simp only
  rw [cornerFoot_of_le (show 1 / 4 ≤ u by linarith),
    cornerFoot_of_nonpos (show 1 - u ≤ 0 by linarith),
    P.row_eq_fst h (abs_lt.2 ⟨by linarith, by linarith⟩)]
  simp

/-- The filled corner of one pair misses the circle of another. -/
theorem disjoint_fin_range_loop {pq' : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs)
    (hne : pq ≠ pq') : Disjoint (P.fin pq) (range fun x : ℝ => P.loop pq' ((x : ℂ), 0)) := by
  refine disjoint_left.2 ?_
  rintro _ hy ⟨x, rfl⟩
  obtain ⟨⟨s, τ⟩, ⟨hs, hτ⟩, he⟩ := id hy
  obtain ⟨ha, hb⟩ := max_lt_iff.1
    ((P.smul_cornerPlace_bounds hs hτ).1.trans_lt (show P.scale < 8 * P.scale by
      linarith [P.scale_pos.1]))
  simp only at he hy
  rcases row_or_box x with ⟨n, hx⟩ | ⟨n, hx⟩
  · rw [P.loop_line_row h' (n := n) ⟨by linarith [hx.1], by linarith [hx.2]⟩] at he
    exact hne (P.box_ne_row h' h (P.stripPos_mem hx) ha hb he).1.symm
  · rw [P.loop_line_box h' (n := n) ⟨hx.1, by linarith [hx.2]⟩] at hy
    obtain ⟨h1, h2⟩ :=
      P.norm_box_lt (τ := 4 * (x - n) - 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hne (P.exists_eq_smul_of_mem_fin h' h (max_lt h1 h2) hy).1.symm

section Collapse

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **The hung piece.** A set collapsible from the circle of a corner is with the filled corner
collapsible from the double point loop, when it meets the filled corner only on the circle. -/
theorem isGraphCollapsible_fin_union (h : pq ∈ C.pairs) {part : Set M}
    (hpart : IsGraphCollapsible J part (range fun x : ℝ => P.loop pq ((x : ℂ), 0)))
    (hpc : IsClosed part) (hcirc : (range fun x : ℝ => P.loop pq ((x : ℂ), 0)) ⊆ part)
    (hmeet : P.fin pq ∩ part ⊆ range fun x : ℝ => P.loop pq ((x : ℂ), 0)) :
    IsGraphCollapsible J (P.fin pq ∪ part) (P.rowLoop pq) := by
  set circle := range fun x : ℝ => P.loop pq ((x : ℂ), 0) with hcdef
  have hKeq : P.fin pq ∪ circle = P.fin pq ∪ P.rowLoop pq := Subset.antisymm
    (union_subset subset_union_left (P.range_loop_subset h))
    (union_subset subset_union_left (P.rowLoop_subset h))
  have hKc : IsClosed (P.fin pq ∪ circle) := hKeq ▸
    ((P.isCompact_fin h).union (P.isCompact_rowLoop h)).isClosed
  have hKp : (P.fin pq ∪ circle) ∩ part ⊆ circle := by
    rintro y ⟨hy | hy, hy'⟩
    exacts [hmeet ⟨hy, hy'⟩, hy]
  have hcc : IsClosed circle := by
    rw [← Subset.antisymm hKp (subset_inter subset_union_right hcirc)]
    exact hKc.inter hpc
  rw [show P.fin pq ∪ part = (P.fin pq ∪ circle) ∪ part by
    rw [union_assoc, union_eq_right.2 hcirc]]
  refine hpart.union hKc hpc subset_union_right hcirc hKp fun F hF hFR => ?_
  obtain ⟨A, hA, hAf, hFA, hAc, -, hsq⟩ :=
    P.exists_squeezesOnto_fin h (hF.inter_of_left (P.fin pq)) inter_subset_right
  have hF' : F \ P.fin pq ⊆ circle := fun y hy => (P.rowLoop_subset h (hFR hy.1)).resolve_left hy.2
  have hAcirc : (A ∩ circle).Finite := hAc.subset fun y hy =>
    ⟨hy.1, (P.fin_inter_range_loop h).subset ⟨hAf hy.1, hy.2⟩⟩
  have hFfin : (F \ P.fin pq).Finite := hF.sdiff
  refine ⟨A ∪ F \ P.fin pq, hA.union (IsArcUnion.of_finite hFfin) (hFfin.inter_of_right A),
    union_subset_union hAf hF', fun y hy => ?_, ?_, ?_⟩
  · by_cases hyf : y ∈ P.fin pq
    exacts [Or.inl (hFA ⟨hy, hyf⟩), Or.inr ⟨hy, hyf⟩]
  · rw [union_inter_distrib_right]
    exact hAcirc.union (hFfin.inter_of_left _)
  · have := hsq.union (SqueezesOnto.refl circle)
      (union_subset (P.corner_subset_fin pq) hAf) subset_rfl (P.isCompact_fin h).isClosed hcc
      (disjoint_left.2 fun y hy hy' =>
        hy.2 (Or.inl ((P.fin_inter_range_loop h).subset ⟨hy.1, hy'⟩))) (by simp)
    have he : P.corner pq ∪ A ∪ circle = circle ∪ (A ∪ F \ P.fin pq) := by
      refine Subset.antisymm ?_ ?_
      · rintro y ((hy | hy) | hy)
        exacts [Or.inl (P.corner_subset_range_loop h hy), Or.inr (Or.inl hy), Or.inl hy]
      · rintro y (hy | hy | hy)
        exacts [Or.inr hy, Or.inl (Or.inr hy), Or.inr (hF' hy)]
    rwa [he] at this

/-- **A disc under hung pieces** squeezes onto all its double point loops and arcs through given
points of its rim. -/
theorem exists_squeezesOnto_disc_rowLoops (i : ι) {F : Set M} (hF : F.Finite)
    (hFR : F ⊆ C.rim i) :
    ∃ A : Set M, IsArcUnion J A ∧ A ⊆ C.disc i ∧ F ⊆ A ∧
      (∀ pq ∈ C.pairs, pq.1.1 = i → (A ∩ P.rowLoop pq).Finite) ∧
      SqueezesOnto J (C.disc i) ((⋃ pq ∈ C.pairs, ⋃ (_ : pq.1.1 = i), P.rowLoop pq) ∪ A) := by
  have hbij : Bijective (P.move i) := ⟨P.injective i, P.surjective i⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P.move i) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => (P.contDiff i).contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact P.bijective_fderiv i x)
  set φ := hloc.diffeomorphOfBijective hbij
  have happ : ∀ x, φ x = P.move i x := fun _ => rfl
  have hsymm : ∀ x, φ.symm (P.move i x) = x := fun x => by rw [← happ, φ.symm_apply_apply]
  let μ := {pq // pq ∈ C.pairs ∧ pq.1.1 = i}
  have : Finite μ := (C.pairs.finite_toSet.subset fun pq h => h.1).to_subtype
  have hlen : 0 ≤ P.len := by linarith [P.scale_pos.1, P.scale_pos.2.2]
  have hab : ∀ (pq) (_ : pq ∈ C.pairs), ∀ r ∈ Icc (0 : ℝ) P.len,
      |(P.start pq).re + r| ≤ 1 := fun pq h r hr => by
    by_contra hlt
    have hn : 1 ≤ ‖P.start pq + (r : ℂ)‖ :=
      (not_le.1 hlt).le.trans (by simpa using abs_re_le_norm (P.start pq + (r : ℂ)))
    have := P.norm_lt pq h r hr
    rw [P.fixed _ _ hn] at this
    exact hn.not_gt this
  have hreal : ∀ pq ∈ C.pairs, (pq.1.1 = i → (φ.symm pq.1.2).im = 0) ∧
      (pq.2.1 = i → (φ.symm pq.2.2).im = 0) := by
    refine fun pq h => ⟨fun hi => ?_, fun hi => ?_⟩
    · subst hi
      rw [show pq.1.2 = P.move pq.1.1 (P.start pq) by
        simpa using (P.move_fst pq h 0 (by simpa using P.scale_pos.1)).symm, hsymm]
      exact P.real pq h
    · rw [← P.self pq h] at hi
      subst hi
      rw [show pq.2.2 = P.move pq.1.1 (P.start pq + P.len) by
        simpa using (P.move_snd pq h 0 (by simpa using P.scale_pos.1)).symm, hsymm]
      simp [P.real pq h]
  obtain ⟨A, hA, hAd, hFA, hAI, hsq⟩ := C.exists_squeezesOnto_discImage_arcs i φ
    (fun x hx => (happ x).trans (P.fixed i x hx)) hreal
    (fun c : μ => (P.start c.1).re) (fun c : μ => (P.start c.1).re + P.len)
    (fun c => ⟨by simpa using (abs_le.1 (hab c.1 c.2.1 0 ⟨le_rfl, hlen⟩)).1,
      (abs_le.1 (hab c.1 c.2.1 P.len ⟨hlen, le_rfl⟩)).2⟩) hF hFR
  have himg : ∀ c : μ, (fun x => C.toFun i (x, 0)) '' (φ '' (Complex.ofReal ''
      Icc (P.start c.1).re ((P.start c.1).re + P.len))) = P.rowLoop c.1 := fun c => by
    have h1 : Icc (P.start c.1).re ((P.start c.1).re + P.len) =
        ((P.start c.1).re + ·) '' Icc 0 P.len := by
      rw [image_const_add_Icc, add_zero]
    rw [h1, image_image, image_image, image_image, rowLoop, c.2.2]
    refine image_congr fun r _ => ?_
    rw [happ, show ((((P.start c.1).re + r : ℝ)) : ℂ) = P.start c.1 + r from
      Complex.ext (by simp) (by simp [P.real c.1 c.2.1])]
  refine ⟨A, hA, hAd, hFA, fun pq h hi => himg ⟨pq, h, hi⟩ ▸ hAI ⟨pq, h, hi⟩, ?_⟩
  simp only [himg] at hsq
  rwa [iUnion_subtype, show (⋃ (x) (_ : x ∈ C.pairs ∧ x.1.1 = i), P.rowLoop x) =
    ⋃ pq ∈ C.pairs, ⋃ (_ : pq.1.1 = i), P.rowLoop pq by simp only [iUnion_and]] at hsq

end Collapse

/-- **The loops of a hung piece die** where those of its part die. -/
theorem loopNullPiece_fin_union [T2Space M] (h : pq ∈ C.pairs) {W part : Set M}
    (hW : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (hfW : P.fin pq ⊆ W) (hpart : LoopNullPiece (Subtype.val ⁻¹' part : Set ↥W))
    (hcirc : (range fun x : ℝ => P.loop pq ((x : ℂ), 0)) ⊆ part)
    (hmeet : P.fin pq ∩ part ⊆ range fun x : ℝ => P.loop pq ((x : ℂ), 0)) :
    LoopNullPiece (Subtype.val ⁻¹' (P.fin pq ∪ part) : Set ↥W) := by
  obtain ⟨S, hS, hstar, hne, hlpc, hball, hinj, himg⟩ := P.exists_starConvex_param h
  have := hlpc
  have := isCompact_iff_compactSpace.1 hS
  have := hstar.contractibleSpace hne
  have : PathConnectedSpace ↥S := inferInstance
  let φ : C(↥S, ↥W) := ⟨fun z : ↥S => ⟨C.toFun pq.1.1 ((pq.1.2, 0) + (z : ℂ × ℂ)),
    hfW (himg ▸ mem_image_of_mem _ z.2)⟩,
    ((C.contMDiffOn pq.1.1).continuousOn.comp_continuous (by fun_prop) fun z =>
      P.box_subset_domain h (mem_ball_zero_iff.1 (hball z.2))).subtype_mk _⟩
  have hrange : range φ = (Subtype.val ⁻¹' P.fin pq : Set ↥W) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact himg ▸ mem_image_of_mem _ z.2
    · intro hy
      obtain ⟨z, hz, hzy⟩ := himg.symm ▸ (hy : (y : M) ∈ P.fin pq)
      exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  have hfin : LoopNullPiece (Subtype.val ⁻¹' P.fin pq : Set ↥W) := hrange ▸
    LoopNullPiece.range hW φ
      (fun a l => (SimplyConnectedSpace.paths_homotopic l (Path.refl a)).map φ)
      fun a b he => by
        obtain rfl : a = b := Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val he))
        exact ⟨Path.refl a, Path.Homotopic.refl _⟩
  refine hfin.union hW hpart ?_
  change IsPathConnected (Subtype.val ⁻¹' (P.fin pq ∩ part) : Set ↥W)
  rw [show P.fin pq ∩ part = P.corner pq from Subset.antisymm
    (fun y hy => (P.fin_inter_range_loop h).subset ⟨hy.1, hmeet hy⟩)
    (subset_inter (P.corner_subset_fin pq) ((P.corner_subset_range_loop h).trans hcirc))]
  obtain ⟨y₀, hy₀, hj⟩ := P.isPathConnected_corner h
  refine ⟨⟨y₀, hfW (P.corner_subset_fin pq hy₀)⟩, hy₀, fun {y} hy => ?_⟩
  have hmem := (hj hy).somePath_mem
  exact ⟨{ toFun := fun t => ⟨(hj hy).somePath t, hfW (P.corner_subset_fin pq (hmem t))⟩
           continuous_toFun := by fun_prop
           source' := Subtype.ext (hj hy).somePath.source
           target' := Subtype.ext (hj hy).somePath.target }, hmem⟩

end DiscEmbedding.PlumbedDiscs.CornerPlan
