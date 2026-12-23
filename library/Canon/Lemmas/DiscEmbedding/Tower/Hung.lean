/-
Pieces hung on caps.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinPiece
import Canon.Lemmas.DiscEmbedding.Grope.StoreyTrim
import Canon.Lemmas.DiscEmbedding.Grope.StoreyUpper
import Canon.Lemmas.DiscEmbedding.Tower.NullCapsChild
import Canon.Lemmas.DiscEmbedding.Tower.Round
import Canon.Lemmas.DiscEmbedding.Tower.SqueezeNode
import Canon.Lemmas.DiscEmbedding.Tower.Witness

/-!
# Pieces hung on caps

What stands on a cap of a storey, the filled corners of its double points and the parts of a
storey on their circles, hangs on it: in any open set holding it and the open disc the double
point loops of the disc die, and with the disc it is one piece which squeezes from the rim onto
graphs and whose loops die where those of the storey above do.

The filled corners of a round with the parts of a storey on their circles hang on its caps, and
the lower storey of the round has null caps over every room complement missing them, since the
upper storey kills the double point loops of the lower caps.

## Main definitions and results

* `DiscEmbedding.IsHung`: hung pieces.
* `DiscEmbedding.Round.exists_isHung`: what hangs on the caps of a round.
* `DiscEmbedding.Round.hasNullCaps`: null caps over a smaller room.
-/

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {M : Type*} [TopologicalSpace M]

/-- The set `Z` hangs on the disc `i` of `D`: the double point loops of the disc die in open sets
holding `Z` and the open disc, and the disc with `Z` is a collapsible piece whose loops die in
those which hold also `U`. -/
structure IsHung (J : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] {ι : Type*}
    (D : PlumbedDiscs J M ι) (i : ι) (Z U : Set M) : Prop where
  /-- It is compact. -/
  isCompact : IsCompact Z
  /-- With the disc it squeezes from the rim onto graphs. -/
  isGraphCollapsible : IsGraphCollapsible J (D.disc i ∪ Z) (D.rim i)
  /-- The double point loops of the disc die in open sets holding it and the open disc. -/
  homotopic_refl : ∀ W, IsOpen W → W ⊆ J.interior M →
    (fun x : ℂ => D.toFun i (x, 0)) '' ball 0 1 ∪ Z ⊆ W →
    ∀ pq ∈ D.pairs, pq.1.1 = i → ∀ (x : ↥W) (γ : Path x x),
      (∀ t : I, (γ t : M) = D.toFun i ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
      γ.Homotopic (Path.refl x)
  /-- The loops of the disc with it die in open sets holding them and `U`. -/
  loopNullPiece : ∀ W, IsOpen W → W ⊆ J.interior M → U ⊆ W → D.disc i ∪ Z ⊆ W →
    LoopNullPiece (Subtype.val ⁻¹' (D.disc i ∪ Z) : Set ↥W)

universe v

variable {J : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [T2Space M] [CompleteSpace EM]
  [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- The rows of the pairs on one disc, cut to it, are the arcs which their loops have there. -/
private theorem iUnion_rowLoop_inter {μ : Type*} {ι : Type v} {D : PlumbedDiscs J M ι}
    (P : D.CornerPlan) {i : ι} (pr : μ → (ι × ℂ) × (ι × ℂ))
    (hpr : ∀ c, pr c ∈ D.pairs ∧ (pr c).1.1 = i)
    (hsurj : ∀ pq ∈ D.pairs, pq.1.1 = i → ∃ c, pr c = pq) :
    (⋃ c, P.rowLoop (pr c) ∩ D.disc i) = ⋃ pq ∈ D.pairs, ⋃ (_ : pq.1.1 = i), P.rowLoop pq := by
  refine Subset.antisymm (iUnion_subset fun c y hy => mem_iUnion₂.2
    ⟨_, (hpr c).1, mem_iUnion.2 ⟨(hpr c).2, hy.1⟩⟩)
    (iUnion₂_subset fun pq hpq => iUnion_subset fun hi y hy => ?_)
  obtain ⟨c, rfl⟩ := hsurj pq hpq hi
  exact mem_iUnion.2 ⟨c, hy, hi ▸ P.rowLoop_subset_disc hpq hy⟩

namespace Round

variable {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n m : ℕ} (R : Round J X C n m)

/-- The filled corner of a circle. -/
def cornerFin (k : R.index) : Set M := (R.plan (R.slot k).1).fin (R.slot k).2.1

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- The circle of a corner is the double point loop of its pair. -/
theorem circle_axis (k : R.index) :
    (range fun s : ℝ => R.circle k ((s : ℂ), 0)) =
      range fun s : ℝ => (R.plan (R.slot k).1).loop (R.slot k).2.1 ((s : ℂ), 0) :=
  congrArg range (funext fun s => (R.plan _).circle_line _ s)

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- The filled corners are those of the circles. -/
theorem iUnion_cornerFin : (⋃ d, (R.plan d).fins) = ⋃ k, R.cornerFin k := by
  refine Subset.antisymm (iUnion_subset fun d => iUnion₂_subset fun pq hpq y hy => ?_)
    (iUnion_subset fun k y hy =>
      mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨_, (R.slot k).2.2, hy⟩⟩)
  refine mem_iUnion.2 ⟨R.slot.symm ⟨d, ⟨pq, hpq⟩⟩, ?_⟩
  rwa [cornerFin, R.slot.apply_symm_apply]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- The filled corner of one circle misses that of another and the circle itself. -/
theorem disjoint_cornerFin {k k' : R.index} (hne : k ≠ k') :
    Disjoint (R.cornerFin k) (R.cornerFin k' ∪ range fun s : ℝ => R.circle k' ((s : ℂ), 0)) := by
  rw [circle_axis, cornerFin, cornerFin]
  have hne' : R.slot k ≠ R.slot k' := fun h => hne (R.slot.injective h)
  revert hne'
  generalize R.slot k = a, R.slot k' = b
  obtain ⟨d, pq, hpq⟩ := a
  obtain ⟨d', pq', hpq'⟩ := b
  intro hne'
  by_cases hdd : d = d'
  · subst hdd
    have hpp : pq ≠ pq' := fun h => hne' (by subst h; rfl)
    exact ((R.plan d).disjoint_fin hpq hpq' hpp).union_right
      ((R.plan d).disjoint_fin_range_loop hpq hpq' hpp)
  · refine (R.pairwise_fins hdd).mono (fun y hy => mem_iUnion₂.2 ⟨pq, hpq, hy⟩) ?_
    refine union_subset (fun y hy => Or.inl (mem_iUnion₂.2 ⟨pq', hpq', hy⟩))
      (((R.plan d').range_loop_subset hpq').trans (union_subset_union
        (fun y hy => mem_iUnion₂.2 ⟨pq', hpq', hy⟩) (((R.plan d').rowLoop_subset_disc hpq').trans
          (subset_iUnion d'.1.2.disc pq'.1.1))))

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- A filled corner meets the lower storey and what is under it in the double point loop. -/
theorem cornerFin_inter (k : R.index) :
    R.cornerFin k ∩ (R.body ∪ X) ⊆ (R.plan (R.slot k).1).rowLoop (R.slot k).2.1 := by
  rintro y ⟨hy, hy'⟩
  have hyf : y ∈ (R.plan (R.slot k).1).fins := mem_iUnion₂.2 ⟨_, (R.slot k).2.2, hy⟩
  have hoff := disjoint_left.1 (R.disjoint_fins _) hyf
  rcases hy' with hy' | hy'
  · have hcap : y ∈ ⋃ d ∈ R.caps, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 :=
      not_not.1 fun h => hoff (Or.inr ⟨hy', h⟩)
    simp only [mem_iUnion] at hcap
    obtain ⟨d, hd, i, x, hx, rfl⟩ := hcap
    have hsupp : d.2.toFun i (x, 0) ∈ d.2.support :=
      mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩
    by_cases hdk : (R.slot k).1 = ⟨d, hd⟩
    · refine (R.plan (R.slot k).1).fin_inter_support_subset (R.slot k).2.2 ⟨hy, ?_⟩
      rw [hdk]
      exact hsupp
    · exact absurd (Or.inr hsupp) (disjoint_left.1 (R.pairwise_fins hdk) hyf)
  · exact absurd (Or.inl hy') hoff

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- A filled corner meets a set standing on the circles only in their lines. -/
theorem cornerFin_inter_subset {k k' : R.index} {L : Set M}
    (hL : L ∩ R.top = range fun s : ℝ => R.circle k' ((s : ℂ), 0)) :
    R.cornerFin k ∩ L ⊆ range fun s : ℝ => R.circle k' ((s : ℂ), 0) :=
  fun y hy => hL.subset ⟨hy.2, Or.inr (by
    rw [iUnion_cornerFin]
    exact mem_iUnion.2 ⟨k, hy.1⟩)⟩

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- What stands on the circle of a corner meets with the filled corner the round and what is under
it in the row. -/
theorem piece_inter {k : R.index} {L : Set M}
    (hL : L ∩ R.top = range fun s : ℝ => R.circle k ((s : ℂ), 0)) :
    (R.cornerFin k ∪ L) ∩ (R.body ∪ X) ⊆
      (R.plan (R.slot k).1).rowLoop (R.slot k).2.1 := by
  rintro y ⟨hy | hy, hy'⟩
  · exact R.cornerFin_inter k ⟨hy, hy'⟩
  · have hyl := hL.subset ⟨hy, hy'.elim (fun h => Or.inl (Or.inr h))
      fun h => Or.inl (Or.inl h)⟩
    rw [circle_axis] at hyl
    exact ((R.plan (R.slot k).1).range_loop_subset (R.slot k).2.2 hyl).elim
      (fun h => R.cornerFin_inter k ⟨h, hy'⟩) id

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- Two circles with what stands on them and their filled corners are apart. -/
theorem disjoint_piece {k k' : R.index} (hne : k ≠ k') {L L' : Set M}
    (hL : L ∩ R.top = range fun s : ℝ => R.circle k ((s : ℂ), 0))
    (hL' : L' ∩ R.top = range fun s : ℝ => R.circle k' ((s : ℂ), 0)) (hd : Disjoint L L') :
    Disjoint (R.cornerFin k ∪ L) (R.cornerFin k' ∪ L') := by
  refine disjoint_left.2 fun y hy hy' => ?_
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · exact disjoint_left.1 (R.disjoint_cornerFin hne) hy (Or.inl hy')
  · exact disjoint_left.1 (R.disjoint_cornerFin hne) hy
      (Or.inr (R.cornerFin_inter_subset hL' ⟨hy, hy'⟩))
  · exact disjoint_left.1 (R.disjoint_cornerFin hne.symm) hy'
      (Or.inr (R.cornerFin_inter_subset hL ⟨hy', hy⟩))
  · exact disjoint_left.1 hd hy hy'

omit [LocallyPathConnectedSpace M] in
/-- **What hangs on the caps of a round**: on each the filled corners of its double points and
the parts over their circles of a storey standing on these, whose loops die in sets holding `U`
when the double point loops of its caps die there. -/
theorem exists_isHung {m' : ℕ} {P' : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S' U : Set M}
    (h : IsStorey J R.top R.circle m' P' S') (hU : ∀ d ∈ P', d.2.HasNullDoubleLoops U)
    (hPU : ∀ d ∈ P', ∀ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 ⊆ U) :
    ∃ Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M,
      (∀ s, s.1 ∈ R.caps → IsHung J s.1.2 s.2 (Z s) U ∧
        Z s ∩ (R.body ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1) ∧
      (∀ s t, s.1 ∈ R.caps → t.1 ∈ R.caps → s ≠ t → Disjoint (Z s) (Z t)) ∧
      (⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ R.caps}, Z s) =
        (⋃ d, (R.plan d).fins) ∪ S' := by
  classical
  have := R.finite_index
  obtain ⟨-, -, -, -, -, -, -, hcaps, -⟩ := R.storey.exists_components
  obtain ⟨L, hS', hLd, hLc, hLX, hLcol, -⟩ := h.exists_components
  let pl : ∀ k, (R.slot k).1.1.2.CornerPlan := fun k => R.plan (R.slot k).1
  let G : R.index → Set M := fun k => (pl k).rowLoop (R.slot k).2.1
  let Q : R.index → Set M := fun k => R.cornerFin k ∪ L k
  let o : R.index → Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 := fun k =>
    ⟨(R.slot k).1.1, (R.slot k).2.1.1.1⟩
  have hline : ∀ k, (range fun s : ℝ => R.circle k ((s : ℂ), 0)) ⊆ L k := fun k =>
    (hLX k).symm.subset.trans inter_subset_left
  have hQS : ∀ k, Q k ∩ (R.body ∪ X) ⊆ G k := fun k => R.piece_inter (hLX k)
  have hQd : Pairwise (Disjoint on Q) := fun k k' hkk =>
    R.disjoint_piece hkk (hLX k) (hLX k') (hLd hkk)
  have hQc : ∀ k, IsCompact (Q k) := fun k =>
    ((pl k).isCompact_fin (R.slot k).2.2).union (hLc k)
  have hGdisc : ∀ k, G k ⊆ (o k).1.2.disc (o k).2 := fun k =>
    (pl k).rowLoop_subset_disc (R.slot k).2.2
  have hGopen : ∀ k, G k ⊆ (fun x : ℂ => (o k).1.2.toFun (o k).2 (x, 0)) '' ball 0 1 := fun k => by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 ((pl k).norm_lt _ (R.slot k).2.2 r hr))
  have hpart : ∀ k, R.cornerFin k ∩ L k ⊆
      range fun s : ℝ => (pl k).loop (R.slot k).2.1 ((s : ℂ), 0) := fun k =>
    R.circle_axis k ▸ R.cornerFin_inter_subset (hLX k)
  let Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M := fun s =>
    ⋃ k : {k // o k = s}, Q k
  refine ⟨Z, fun s hs => ⟨?_, ?_⟩, fun s t _ _ hst => ?_, ?_⟩
  · have hdisc : s.1.2.disc s.2 ⊆ R.body :=
      (subset_iUnion s.1.2.disc s.2).trans (hcaps _ hs).2
    have hdiscc : IsClosed (s.1.2.disc s.2) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn fun x hx =>
        (s.1.2.contMDiffAt_disc s.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)).1
          |>.continuousAt.continuousWithinAt).isClosed
    have hQdisc : ∀ k, Q k ∩ s.1.2.disc s.2 ⊆ G k := fun k y hy =>
      hQS k ⟨hy.1, Or.inl (hdisc hy.2)⟩
    -- the double point loops die
    have hdie : ∀ W, IsOpen W → W ⊆ J.interior M →
        (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 ∪ Z s ⊆ W →
        ∀ pq ∈ s.1.2.pairs, pq.1.1 = s.2 → ∀ (x : ↥W) (γ : Path x x),
          (∀ t : I, (γ t : M) = s.1.2.toFun s.2 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
          γ.Homotopic (Path.refl x) := by
      intro W hW _ hsub pq hpq hi x γ hγ
      obtain ⟨k, hk⟩ : ∃ k, R.slot k = ⟨⟨s.1, hs⟩, ⟨pq, hpq⟩⟩ :=
        ⟨R.slot.symm _, R.slot.apply_symm_apply _⟩
      have hok : o k = s := by
        simp only [o]
        rw [hk]
        exact Sigma.ext rfl (heq_of_eq hi)
      rw [← hi] at hγ
      have hZW : Q k ⊆ W :=
        (subset_iUnion (fun k : {k // o k = s} => Q k) ⟨k, hok⟩).trans
          (subset_union_right.trans hsub)
      obtain ⟨P'', hP'', -⟩ := h.restrict hS' hLd hLc hLX (fun _ : Unit => k)
        (injective_of_subsingleton _)
      refine (R.plan ⟨s.1, hs⟩).homotopic_refl_doubleLoop hpq
        (fun x hx => hsub (Or.inl (hi ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hx)))) ?_
        (fun y δ hδ => ?_) γ hγ
      · have := subset_union_left.trans hZW
        rwa [cornerFin, hk] at this
      · refine hP''.homotopic_refl_core (exists_nhds_loops_null J hW)
          (iUnion_subset fun _ => subset_union_right.trans hZW) () δ fun t => ?_
        rw [hδ t]
        show _ = R.circle k _
        rw [circle, hk]
        exact ((R.plan ⟨s.1, hs⟩).circle_line _ _).symm
    refine
      { isCompact := isCompact_iUnion fun k => hQc k
        isGraphCollapsible := ?_
        homotopic_refl := hdie
        loopNullPiece := ?_ }
    · refine IsGraphCollapsible.hang (G := fun k : {k // o k = s} => G k)
        (fun k => (pl k).isGraphCollapsible_fin_union (R.slot k).2.2
          (R.circle_axis k ▸ hLcol k) (hLc k).isClosed (R.circle_axis k ▸ hline k) (hpart k))
        (fun k => (hQc k).isClosed) (fun a b hab => hQd fun e => hab (Subtype.ext e))
        (fun k => ((pl k).rowLoop_subset (R.slot k).2.2).trans
          (union_subset_union_right _ (R.circle_axis k ▸ hline k)))
        (fun k => ((pl k).isCompact_rowLoop (R.slot k).2.2).isClosed) hdiscc
        (fun k => hQdisc k) fun F hF hFR => ?_
      obtain ⟨A, hA, hAd, hFA, hAG, hsq⟩ :=
        (R.plan ⟨s.1, hs⟩).exists_squeezesOnto_disc_rowLoops s.2 hF hFR
      have hk : ∀ k : {k // o k = s}, ∃ pq : {pq // pq ∈ s.1.2.pairs},
          R.slot k = ⟨⟨s.1, hs⟩, pq⟩ ∧ pq.1.1.1 = s.2 := by
        rintro ⟨k, rfl⟩
        exact ⟨(R.slot k).2, rfl, rfl⟩
      choose pr hpr hpri using hk
      have hG : ∀ k : {k // o k = s}, G k = (R.plan ⟨s.1, hs⟩).rowLoop (pr k).1 := fun k => by
        simp only [G, pl]
        rw [hpr k]
      refine ⟨A, hA, hAd, hFA, fun k => hG k ▸ hAG _ (pr k).2 (hpri k), ?_⟩
      simp only [hG]
      rwa [iUnion_rowLoop_inter _ (fun k => (pr k).1) (fun k => ⟨(pr k).2, hpri k⟩)
        fun pq hpq hi => ?_]
      have hek := R.slot.apply_symm_apply ⟨⟨s.1, hs⟩, ⟨pq, hpq⟩⟩
      have hok : o (R.slot.symm ⟨⟨s.1, hs⟩, ⟨pq, hpq⟩⟩) = s := by
        simp only [o]
        rw [hek]
        exact Sigma.ext rfl (heq_of_eq hi)
      exact ⟨⟨_, hok⟩, congrArg Subtype.val
        (eq_of_heq (Sigma.ext_iff.1 ((hpr ⟨_, hok⟩).symm.trans hek)).2)⟩
    · intro W hW hWi hUW hsub
      have hsmall := exists_nhds_loops_null J hW
      have hdW : s.1.2.disc s.2 ⊆ W := subset_union_left.trans hsub
      have hpieces : ∀ k : {k // o k = s}, LoopNullPiece (Subtype.val ⁻¹' Q k : Set ↥W) := by
        rintro ⟨k, hk⟩
        have hQW : Q k ⊆ W := (subset_iUnion (fun k : {k // o k = s} => Q k) ⟨k, hk⟩).trans
          (subset_union_right.trans hsub)
        obtain ⟨P'', hP'', hsub'', -⟩ := h.restrict hS' hLd hLc hLX (fun _ : Unit => k)
          (injective_of_subsingleton _)
        obtain ⟨K, hK, -, -, -, -, -, -, hnull⟩ := hP''.exists_components
        rw [iUnion_const] at hK
        have hKk : L k = K () := hK.trans (Subset.antisymm (iUnion_subset fun u => subset_rfl)
          (subset_iUnion K ()))
        refine (pl k).loopNullPiece_fin_union (R.slot k).2.2 hsmall (subset_union_left.trans hQW)
          (hKk ▸ hnull W hsmall ((iUnion_subset fun _ => subset_union_right).trans hQW)
            (fun d' hd' => ?_) ())
          (R.circle_axis k ▸ hline k) (hpart k)
        obtain ⟨d, hd, g, hg, he⟩ := hsub'' d' hd'
        rw [he]
        refine PlumbedDiscs.HasNullDoubleLoops.comap fun pq hpq hself _ x γ hγ => ?_
        have hin : ∀ t, (γ t : M) ∈ U := fun t => by
          rw [hγ]
          obtain ⟨h1, h2⟩ := d.2.norm_pairs pq hpq
          exact hPU d hd pq.1.1 (mem_image_of_mem _ (convex_ball (0 : ℂ) 1
            (mem_ball_zero_iff.2 (by linarith [d.2.radius_pos]))
            (mem_ball_zero_iff.2 (by linarith [d.2.radius_pos])) (by linarith [t.2.2]) t.2.1
            (by ring)))
        let x' : ↥U := ⟨x, by simpa using hin 0⟩
        let γ' : Path x' x' :=
          { toFun := fun t => ⟨γ t, hin t⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext (by simp [x'])
            target' := Subtype.ext (by simp [x']) }
        exact Path.Homotopic.of_forall_eq (fun _ => Subtype.ext rfl)
          (fun _ => Subtype.ext rfl)
          ((hU d hd pq hpq hself x' γ' hγ).map (ContinuousMap.inclusion hUW))
      suffices hall : ∀ t : Finset {k // o k = s}, LoopNullPiece
          (Subtype.val ⁻¹' (s.1.2.disc s.2 ∪ ⋃ k ∈ t, Q k) : Set ↥W) by
        have := Fintype.ofFinite {k // o k = s}
        simpa [Z] using hall Finset.univ
      intro t
      induction t using Finset.induction with
      | empty =>
        refine LoopNullPiece.of_forall fun G _ τ => ?_
        simpa using s.1.2.isPotentialPiece_disc τ hsmall s.2 hdW fun pq hpq hi _ x γ hγ =>
          (τ.map_homotopic (hdie W hW hWi (union_subset
            ((image_mono ball_subset_closedBall).trans hdW) (subset_union_right.trans hsub))
            pq hpq hi x γ hγ)).trans (PathTransport.map_refl τ _)
      | insert a t hat ih =>
        rw [Finset.set_biUnion_insert, union_left_comm, union_comm, preimage_union]
        refine ih.union hsmall (hpieces a) ?_
        have hpc := (pl a).isPathConnected_rowLoop (R.slot a.1).2.2
        have hGd : G a ⊆ s.1.2.disc s.2 := (hGdisc a).trans (by rw [a.2])
        have hGW : G a ⊆ W := hGd.trans hdW
        convert hpc.preimage_coe hGW using 1
        rw [← preimage_inter]
        refine congrArg _ (Subset.antisymm ?_ fun y hy => ⟨Or.inl ?_,
          ((pl a).rowLoop_subset (R.slot a.1).2.2).trans
            (union_subset_union_right _ (R.circle_axis a ▸ hline a)) hy⟩)
        · rintro y ⟨hy | hy, hya⟩
          · exact hQdisc a ⟨hya, hy⟩
          · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
            exact absurd hya (disjoint_left.1
              (hQd fun h : (e : R.index) = a => hat ((Subtype.ext h : e = a) ▸ he)) hye)
        · exact hGd hy
  · rintro y ⟨hy, hy'⟩
    obtain ⟨⟨k, rfl⟩, hyk⟩ := mem_iUnion.1 hy
    exact hGopen k (hQS k ⟨hyk, hy'⟩)
  · refine disjoint_iUnion_left.2 fun k => disjoint_iUnion_right.2 fun k' => hQd fun e => hst ?_
    rw [← k.2, ← k'.2, e]
  · rw [iUnion_cornerFin, hS', ← iUnion_union_distrib]
    refine Subset.antisymm (iUnion₂_subset fun s _ => iUnion_subset fun k =>
      subset_iUnion Q k.1) (iUnion_subset fun k y hy => ?_)
    exact mem_iUnion₂.2 ⟨o k, (R.slot k).1.2, mem_iUnion.2 ⟨⟨k, rfl⟩, hy⟩⟩

/-- **The state of a round** over any room missing `X` which holds the round and a storey on its
circles: the double point loops of the lower caps die by that storey. -/
theorem hasNullCaps (hn : 6 ≤ n) (hC : ∀ k, IsTube J circlePeriods (C k)) {m' : ℕ}
    {P' : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S' : Set M}
    (h : IsStorey J R.top R.circle m' P' S') {V : Set M} (hV : IsOpen V)
    (hVi : V ⊆ J.interior M) (hVX : Disjoint V X)
    (hin : ((R.body ∪ ⋃ d, (R.plan d).fins) ∪ S') \ X ⊆ V) :
    HasNullCaps J Vᶜ C := by
  obtain ⟨hcl, -, hspec, -⟩ := R.storey.storeyBody_spec hC
  obtain ⟨L, hS', -, -, hLX, -⟩ := h.exists_components
  have hlines : ∀ (k) (s : ℝ), C k ((s : ℂ), 0) ∈ X := fun k s => by
    obtain ⟨K, -, -, -, hKX, -⟩ := R.storey.exists_components
    exact ((hKX k).superset ⟨s, rfl⟩).2
  refine ⟨n, R.caps, R.body, hn, ?_, fun d hd pq hpq hself x γ hγ => ?_⟩
  · refine (R.storey.union_base (Z := Vᶜ \ X) ?_).of_base (fun y hy => ?_)
      fun k s hm => disjoint_left.1 hVX hm (hlines k s)
    · exact disjoint_left.2 fun y hy hy' => hy'.1 (hin ⟨Or.inl (Or.inl hy), hy'.2⟩)
    · by_cases hyX : y ∈ X
      exacts [Or.inl hyX, Or.inr ⟨hy, hyX⟩]
  set W := (J.interior M \ Vᶜ) \ storeyBody R.caps R.body with hWdef
  have hW : IsOpen W := by
    rw [hWdef, show J.interior M \ Vᶜ = V by rw [sdiff_compl, inter_eq_right.2 hVi]]
    exact hV.sdiff hcl
  have hmem : ∀ y ∈ V, y ∉ storeyBody R.caps R.body → y ∈ W := fun y hy hy' =>
    ⟨⟨hVi hy, fun h => h hy⟩, hy'⟩
  have hcap : ∀ (i : d.1) (z : ℂ), ‖z‖ < 1 → d.2.toFun i (z, 0) ∈ W := fun i z hz => by
    have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
    have hzX := R.storey.toFun_cap_notMem d hd i z hz'
    refine hmem _ (hin ⟨Or.inl (Or.inl ((hspec d hd).2.2
      (mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hz.le, rfl⟩))), hzX⟩) fun hb => ?_
    exact hb.2 (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, z, hz', rfl⟩⟩)
  have hfins : ∀ d, (R.plan d).fins ⊆ W := fun d y hy => by
    have hoff := disjoint_left.1 (R.disjoint_fins d) hy
    exact hmem y (hin ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨d, hy⟩)), fun h => hoff (Or.inl h)⟩)
      fun h => hoff (Or.inr h)
  have hS'W : S' ⊆ W := fun y hy => by
    by_cases hyt : y ∈ R.top
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hS' ▸ hy)
      have hyl : y ∈ range fun s : ℝ => R.circle k ((s : ℂ), 0) := (hLX k).subset ⟨hk, hyt⟩
      rw [circle_axis] at hyl
      rcases (R.plan (R.slot k).1).range_loop_subset (R.slot k).2.2 hyl with hy' | hy'
      · exact hfins _ (mem_iUnion₂.2 ⟨_, (R.slot k).2.2, hy'⟩)
      · obtain ⟨r, hr, rfl⟩ := hy'
        have hz := (R.plan (R.slot k).1).norm_lt _ (R.slot k).2.2 r hr
        generalize R.slot k = a at hz ⊢
        have hz' := mem_ball_zero_iff.2 hz
        refine hmem _ (hin ⟨Or.inl (Or.inl ((hspec _ a.1.2).2.2
          (mem_iUnion.2 ⟨_, _, mem_closedBall_zero_iff.2 hz.le, rfl⟩))),
          R.storey.toFun_cap_notMem _ a.1.2 _ _ hz'⟩) fun hb => ?_
        exact hb.2 (mem_iUnion₂.2 ⟨_, a.1.2, mem_iUnion.2 ⟨_, _, hz', rfl⟩⟩)
    · simp only [top, mem_union, not_or] at hyt
      exact hmem y (hin ⟨Or.inr hy, hyt.1.1⟩) fun hb => hyt.1.2 hb.1
  refine (R.plan ⟨d, hd⟩).homotopic_refl_doubleLoop hpq (hcap pq.1.1)
    ((subset_biUnion_of_mem (u := (R.plan ⟨d, hd⟩).fin) hpq).trans (hfins ⟨d, hd⟩))
    (fun y δ hδ => ?_) γ hγ
  refine h.homotopic_refl_core (exists_nhds_loops_null J hW) hS'W
    (R.slot.symm ⟨⟨d, hd⟩, ⟨pq, hpq⟩⟩) δ fun t => ?_
  rw [hδ t, circle, R.slot.apply_symm_apply]
  exact ((R.plan ⟨d, hd⟩).circle_line _ _).symm

end Round

end DiscEmbedding

end
