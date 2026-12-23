/-
The target of an F-move.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnFMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwoPieces
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.DrawnStars
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# The target of an F-move

An F-move removes a cut, and the edges which end there are contracted.  If a sphere with at most
three holes is left, then on one side of the cut there is at most one other boundary circle.  The
edge to this circle, together with the two edges to the cut, is one new edge, and the other edges
stay.  So the marking before the move and the cut determine the marking after it up to isotopy.

## Main definition

* `FurtherTheorems.MaximalMarkings.IsFused`: markings whose edges are unions of edges of a finer one.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isFused`: so are the edges after an F-move, up to isotopy.
* `FurtherTheorems.MaximalMarkings.IsFMove.equiv`: an F-move is determined by its cut.
-/

open scoped Manifold ContDiff
open Metric Set Jordan Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The lowest points on one side of a round circle. -/
def sideVertices (R : ℝ) (a : Finset ℂ) (b r : ℝ) (B : Set ℂ) : Set ℂ :=
  insert (b - r * Complex.I) (vertices R a) ∩ B

/-- The arcs `L v` join the point `p` to the lowest points on the side `B` of a round circle.  They
run in the lower half of this side and meet only in `p`. -/
structure IsSideStar (R : ℝ) (a : Finset ℂ) (b r : ℝ) (B B' : Set ℂ) (L : ℂ → Set ℂ) (p : ℂ) :
    Prop where
  isArc : ∀ v ∈ sideVertices R a b r B, IsArc (L v) p v
  subset : ∀ v ∈ sideVertices R a b r B, L v \ {v} ⊆ (openHoledDisc R a \ B') ∩ {z | z.im ≤ 0}
  inter_eq : ∀ v ∈ sideVertices R a b r B, ∀ w ∈ sideVertices R a b r B, v ≠ w →
    L v ∩ L w = {p}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N K : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S} {B B' : Set ℂ} {L L' : ℂ → Set ℂ}
  {p p' : ℂ} {U : Set S}

/-- The edges on one side of a new round cut form a star. -/
theorem IsDrawnCut.exists_isSideStar (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') :
    ∃ L p, IsSideStar R a b r B B' L p ∧ seamsIn N.edges (φ '' (openHoledDisc R a \ B')) =
      (fun v => φ '' L v) '' sideVertices R a b r B := by
  have := X.t2Space
  obtain ⟨R₁, a₁, T, hT⟩ := hB.exists_isSideMap h.isRoundCut
  obtain ⟨himg, hl⟩ := h.isLowerChart_comp hB hT
  obtain ⟨A, p, hA, he⟩ := hl.exists_isLowerStar
  have hv {v : ℂ} (hv : v ∈ sideVertices R a b r B) : T.symm v ∈ vertices R₁ a₁ :=
    hT.symm_mem_vertices hB h.isRoundCut h.isLowerChart.isRowDisc hv.1 hv.2
  refine ⟨fun v => T '' A (T.symm v), T p, ⟨fun v h => ?_, fun v h => ?_, fun v h w h' hne => ?_⟩,
    ?_⟩
  · have := (hA.isArc _ (hv h)).image T.continuous.continuousOn T.injective.injOn
    rwa [T.apply_symm_apply] at this
  · rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
    obtain ⟨h₁, h₂⟩ := hA.subset _ (hv h) ⟨hz, fun e => hne (by rw [e]; exact T.apply_symm_apply v)⟩
    exact ⟨(hT.mem_openHoledDisc z).2 h₁,
      sign_nonpos_iff.1 ((hT.isAxial.sign_im z).trans_le (sign_nonpos_iff.2 h₂))⟩
  · rw [← image_inter T.injective, hA.inter_eq _ (hv h) _ (hv h') (T.symm.injective.ne hne),
      image_singleton]
  · rw [← himg, he]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨T v, ⟨hT.mapsTo_vertices hv, ?_⟩, ?_⟩
      · exact ((hT.mem_holedDisc v).2 (vertices_subset_holedDisc hT.isRowDisc.mem
          hT.isRowDisc.half_lt hv)).2
      · simp only [T.symm_apply_apply, image_comp]
    · rintro _ ⟨v, h, rfl⟩
      exact ⟨_, hv h, by simp only [image_comp]⟩

theorem IsSides.mem_or_mem (hB : IsSides b r B B') (z : ℂ) : z ∈ B ∨ z ∈ B' := by
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (le_or_gt (dist z b) r).imp id fun h h' => (mem_ball.1 h').not_gt h
  · exact (lt_or_ge (dist z b) r).symm.imp (fun h h' => (mem_ball.1 h').not_ge h) le_of_lt

theorem IsSides.lowest_mem (hB : IsSides b r B B') (hr : 0 < r) : (b - r * Complex.I : ℂ) ∈ B := by
  have h : dist (b - r * Complex.I : ℂ) b = r := by simp [abs_of_pos hr]
  rcases hB with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [h.le, fun h' => (mem_ball.1 h').ne h]

/-- If a disc has at most two holes, then there is at most one boundary circle on one of the sides
of a round cut. -/
theorem IsRoundCut.exists_isSides (h : IsRoundCut R a b r) (hR : IsRowDisc R a) (ha : a.card ≤ 2) :
    ∃ B B', IsSides b r B B' ∧ (vertices R a ∩ B).Subsingleton := by
  by_contra! hB
  have hfin : (vertices R a).Finite := (a.finite_toSet.image _).insert _
  have : Finite (vertices R a) := hfin
  have h₁ := one_lt_ncard_iff_nontrivial.2
    (hB (closedBall (b : ℂ) r) (ball (b : ℂ) r)ᶜ (.inl ⟨rfl, rfl⟩))
  have h₂ := one_lt_ncard_iff_nontrivial.2
    (hB (ball (b : ℂ) r)ᶜ (closedBall (b : ℂ) r) (.inr ⟨rfl, rfl⟩))
  have hd : Disjoint (vertices R a ∩ closedBall (b : ℂ) r) (vertices R a ∩ (ball (b : ℂ) r)ᶜ) :=
    disjoint_left.2 fun v hv hv' => (vertex_bounds hR.mem hR.half_lt hv.1).2.2
      (h.subset (le_antisymm hv.2 (not_lt.1 hv'.2)))
  have h₃ := ncard_le_ncard (union_subset inter_subset_left inter_subset_left) hfin
    (s := vertices R a ∩ closedBall (b : ℂ) r ∪ vertices R a ∩ (ball (b : ℂ) r)ᶜ)
  rw [ncard_union_eq hd (hfin.inter_of_left _) (hfin.inter_of_left _)] at h₃
  have h₄ : (vertices R a).ncard ≤ a.card + 1 := (ncard_insert_le _ _).trans
    (Nat.succ_le_succ ((ncard_image_le a.finite_toSet).trans (ncard_coe_finset a).le))
  omega

/-- **The stars on both sides of a round cut make up a star** when there is at most one circle on
one of the sides. -/
theorem IsSideStar.isLowerStar (hL : IsSideStar R a b r B B' L p)
    (hL' : IsSideStar R a b r B' B L' p') (hB : IsSides b r B B') (h : IsRoundCut R a b r)
    (hR : IsRowDisc R a) (hs : (vertices R a ∩ B).Subsingleton) : IsLowerStar R a (fun v =>
      open Classical in if v ∈ B then L' (b - r * Complex.I) ∪ (L (b - r * Complex.I) ∪ L v)
        else L' v) p' := by
  set q : ℂ := b - r * Complex.I with hq
  have hqB := hB.lowest_mem h.pos
  have hqB' := hB.symm.lowest_mem h.pos
  have hqo : q ∈ openHoledDisc R a := h.subset (by simp [hq, abs_of_pos h.pos])
  have hqi : q.im ≤ 0 := by simp [hq, h.pos.le]
  have hqs : q ∈ sideVertices R a b r B := ⟨mem_insert _ _, hqB⟩
  have hqs' : q ∈ sideVertices R a b r B' := ⟨mem_insert _ _, hqB'⟩
  have hv {v : ℂ} (hv : v ∈ vertices R a) : v ∉ openHoledDisc R a :=
    (vertex_bounds hR.mem hR.half_lt hv).2.2
  have hne {v : ℂ} (h : v ∈ vertices R a) : q ≠ v := fun e => hv h (e ▸ hqo)
  have hvB {v : ℂ} (h : v ∈ vertices R a) (h' : v ∈ B) : v ∈ sideVertices R a b r B :=
    ⟨mem_insert_of_mem _ h, h'⟩
  have hvB' {v : ℂ} (h : v ∈ vertices R a) (h' : v ∉ B) : v ∈ sideVertices R a b r B' :=
    ⟨mem_insert_of_mem _ h, (hB.mem_or_mem v).resolve_left h'⟩
  have hLB {v : ℂ} (hv : v ∈ sideVertices R a b r B) : L v ⊆ B := fun z hz => by
    by_cases e : z = v
    · exact e ▸ hv.2
    · exact (hB.mem_or_mem z).resolve_right (hL.subset v hv ⟨hz, e⟩).1.2
  have hLB' {v : ℂ} (hv : v ∈ sideVertices R a b r B') {z : ℂ} (hz : z ∈ L' v) (hzB : z ∈ B) :
      z = v := by_contra fun e => (hL'.subset v hv ⟨hz, e⟩).1.2 hzB
  refine ⟨fun v hva => ?_, fun v hva => ?_, fun v hva w hwa hvw => ?_⟩
  · split_ifs with hvb
    · refine (hL'.isArc q hqs').union ((hL.isArc q hqs).symm.union (hL.isArc v (hvB hva hvb))
        (hL.inter_eq q hqs v (hvB hva hvb) (hne hva))) (Subset.antisymm ?_ ?_)
      · exact fun z hz => hLB' hqs' hz.1
          (hz.2.elim (fun h => hLB hqs h) fun h => hLB (hvB hva hvb) h)
      · exact singleton_subset_iff.2 ⟨(hL'.isArc q hqs').right_mem, .inl (hL.isArc q hqs).right_mem⟩
    · exact hL'.isArc v (hvB' hva hvb)
  · split_ifs with hvb
    · rintro z ⟨hz, hzv⟩
      by_cases hzq : z = q
      · exact hzq ▸ ⟨hqo, hqi⟩
      rcases hz with hz | hz | hz
      · have := hL'.subset q hqs' ⟨hz, hzq⟩
        exact ⟨this.1.1, this.2⟩
      · have := hL.subset q hqs ⟨hz, hzq⟩
        exact ⟨this.1.1, this.2⟩
      · have := hL.subset v (hvB hva hvb) ⟨hz, hzv⟩
        exact ⟨this.1.1, this.2⟩
    · exact fun z hz => have := hL'.subset v (hvB' hva hvb) hz; ⟨this.1.1, this.2⟩
  · have key {v w : ℂ} (hva : v ∈ vertices R a) (hwa : w ∈ vertices R a) (hvb : v ∈ B)
        (hwb : w ∉ B) : (L' q ∪ (L q ∪ L v)) ∩ L' w = {p'} := by
      rw [union_inter_distrib_right, hL'.inter_eq q hqs' w (hvB' hwa hwb) (hne hwa),
        union_eq_left.2]
      rintro z ⟨hz, hzw⟩
      have hzB : z ∈ B := hz.elim (fun h => hLB hqs h) fun h => hLB (hvB hva hvb) h
      exact (hwb (hLB' (hvB' hwa hwb) hzw hzB ▸ hzB)).elim
    split_ifs with hvb hwb hwb
    · exact (hvw (hs ⟨hva, hvb⟩ ⟨hwa, hwb⟩)).elim
    · exact key hva hwa hvb hwb
    · rw [inter_comm]
      exact key hwa hva hwb hvb
    · exact hL'.inter_eq v (hvB' hva hvb) w (hvB' hwa hwb) hvw

/-- A connected set over a part of a leg of a star lies in this leg. -/
theorem IsLowerStar.subset_of_image_subset (hL : IsLowerStar R a L p) (h : IsRowDisc R a)
    {C : Set (Set S)} {P : Set S} (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) {w : ℂ} {s : Set ℂ} (hw : w ∈ vertices R a)
    (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s) (he : φ '' s ⊆ φ '' L w)
    (hne : (φ '' s ∩ φ '' openHoledDisc R a).Nonempty) : s ⊆ L w := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hzo⟩ := hne
  have hzo := mem_open_of_apply_mem hφ (hs hz) hzo
  obtain ⟨y, hy, hyz⟩ := he (mem_image_of_mem φ hz)
  have hLs : L w ⊆ holedDisc R a := fun z hz => (hL.subset_lowerHalf h hw hz).1
  have hyo := mem_open_of_apply_mem hφ (hLs hy) (hyz ▸ mem_image_of_mem φ hzo)
  obtain rfl := hφ.2.1 hyo hzo hyz
  have key := hL.eq_of_image_eq h hC hφ hw (union_subset hs hLs)
    (hsc.union y hz hy (hL.isArc w hw).isConnected.isPreconnected)
    (by rw [image_union, union_eq_right.2 he])
  exact key ▸ subset_union_left

/-- In the subsurface `U` the edges of the marking `K` are unions of edges of the finer marking `N`,
which has one more cut there with the point `x`.  The distinguished edge of `K` contains the
distinguished edge of `N` which does not end in `x`. -/
structure IsFused (N K : Marking X) (U : Set S) (x : S) : Prop where
  edges : ∀ A ∈ seamsIn K.edges U, A ⊆ ⋃₀ seamsIn N.edges U
  distinguished : ∃ D ∈ seamsIn N.distinguished U, x ∉ D ∧ ∀ A ∈ seamsIn K.distinguished U, D ⊆ A

/-- A chart which draws the finer marking below draws the fused one below. -/
theorem IsFused.isDrawnBelow (h : IsFused N K (φ '' openHoledDisc R a) (φ (b - r * Complex.I)))
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hR : IsRowDisc R a) (hφ : IsPieceChart X K.curves (K.points ∪ X.markedPoints) R a φ) :
    IsDrawnBelow K R a ∅ {s | -R * Complex.I ∈ s} φ := by
  have hE := hN.2.2.2.2
  obtain ⟨A, p, hA, he⟩ := (isPieceStar K hφ.2.2.1).exists_isLowerStar (isCutSystem K) hR hφ
    fun B hB x hx => by
      obtain ⟨C, hC, hxC⟩ := h.edges B hB hx
      obtain ⟨s, hs, -, rfl, -⟩ := hE C hC
      exact image_mono hs hxC
  refine hA.isDrawnBelow hR hφ he ?_
  obtain ⟨D, hD, hxD, hDA⟩ := h.distinguished
  obtain ⟨B, hB⟩ := exists_seamsIn_distinguished_eq hR hφ
  have hBK := hB.superset rfl
  obtain ⟨w, hw, rfl⟩ := he.subset ⟨K.distinguished_subset hBK.1, hBK.2⟩
  obtain ⟨s, hs, hsc, hsD, hd⟩ := hE D ⟨N.distinguished_subset hD.1, hD.2⟩
  have h₀ : -R * Complex.I ∈ s := (hd.1 hD.1).resolve_right fun h' =>
    hxD (hsD ▸ mem_image_of_mem φ h'.1)
  have h₁ : -R * Complex.I ∈ A w := hA.subset_of_image_subset hR (isCutSystem K) hφ hw
    (hs.trans inter_subset_left) hsc (hsD ▸ hDA _ hBK) (hsD ▸ hD.2) h₀
  exact hB.trans (congrArg singleton
    ((hA.image_eq_iff hR hφ (mem_insert _ _) hw).2 h₁))

/-- **After an F-move the edges are fused**, up to isotopy, when at most two holes are left. -/
theorem exists_isFused (hag : Marking.AgreeOutside (φ '' openHoledDisc R a) N M)
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hM : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ) (ha : a.card ≤ 2) :
    ∃ K : Marking X, M ≈ K ∧ Marking.AgreeOutside (φ '' openHoledDisc R a) M K ∧
      IsCutComponent I K.curves (φ '' openHoledDisc R a) ∧
      IsFused N K (φ '' openHoledDisc R a) (φ (b - r * Complex.I)) := by
  have h := isDrawnCut_of_isDrawnBelow hag hN hM
  have hR := h.isLowerChart.isRowDisc
  have hφ := h.isLowerChart.isPieceChart
  obtain ⟨B, B', hB, hs⟩ := h.isRoundCut.exists_isSides hR ha
  obtain ⟨L, p, hL, hLe⟩ := h.exists_isSideStar hB
  obtain ⟨L', p', hL', hLe'⟩ := h.exists_isSideStar hB.symm
  have hK := hL.isLowerStar hL' hB h.isRoundCut hR hs
  obtain ⟨K, hMK, hMK', hKφ, he, hd⟩ := hK.exists_equiv hM
  have hmem {B B' : Set ℂ} {L : ℂ → Set ℂ} (hLe : seamsIn N.edges (φ '' (openHoledDisc R a \ B')) =
      (fun v => φ '' L v) '' sideVertices R a b r B) {v : ℂ} (hv : v ∈ sideVertices R a b r B) :
      φ '' L v ∈ seamsIn N.edges (φ '' openHoledDisc R a) :=
    have := hLe.superset (mem_image_of_mem _ hv)
    ⟨this.1, this.2.mono (inter_subset_inter_right _ (image_mono sdiff_subset))⟩
  refine ⟨K, hMK, hMK', hKφ.isPieceChart.2.2.1, fun A hA => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := he.subset hA
    have hq := hB.lowest_mem h.isRoundCut.pos
    have hq' := hB.symm.lowest_mem h.isRoundCut.pos
    dsimp only
    split_ifs with hvB
    · rw [image_union, image_union]
      exact union_subset (subset_sUnion_of_mem (hmem hLe' ⟨mem_insert _ _, hq'⟩))
        (union_subset (subset_sUnion_of_mem (hmem hLe ⟨mem_insert _ _, hq⟩))
          (subset_sUnion_of_mem (hmem hLe ⟨mem_insert_of_mem _ hv, hvB⟩)))
    · exact subset_sUnion_of_mem (hmem hLe' ⟨mem_insert_of_mem _ hv,
        (hB.mem_or_mem v).resolve_left hvB⟩)
  -- the edge to the outer circle, which is distinguished before the move
  have hv : -R * Complex.I ∈ vertices R a := mem_insert _ _
  obtain ⟨T, hT, hTo, hTv, hTK⟩ : ∃ T : Set ℂ, φ '' T ∈ seamsIn N.edges (φ '' openHoledDisc R a) ∧
      T \ {-R * Complex.I} ⊆ openHoledDisc R a \ {b - r * Complex.I} ∧ -R * Complex.I ∈ T ∧
        T ⊆ open Classical in if -R * Complex.I ∈ B then
          L' (b - r * Complex.I) ∪ (L (b - r * Complex.I) ∪ L (-R * Complex.I))
            else L' (-R * Complex.I) := by
    by_cases hvB : -R * Complex.I ∈ B
    · have hv' : -R * Complex.I ∈ sideVertices R a b r B := ⟨mem_insert_of_mem _ hv, hvB⟩
      refine ⟨_, hmem hLe hv', fun z hz => ⟨(hL.subset _ hv' hz).1.1, ?_⟩,
        (hL.isArc _ hv').right_mem, ?_⟩
      · rintro rfl
        exact (hL.subset _ hv' hz).1.2 (hB.symm.lowest_mem h.isRoundCut.pos)
      · rw [if_pos hvB]
        exact subset_union_right.trans subset_union_right
    · have hv' : -R * Complex.I ∈ sideVertices R a b r B' :=
        ⟨mem_insert_of_mem _ hv, (hB.mem_or_mem _).resolve_left hvB⟩
      refine ⟨_, hmem hLe' hv', fun z hz => ⟨(hL'.subset _ hv' hz).1.1, ?_⟩,
        (hL'.isArc _ hv').right_mem, ?_⟩
      · rintro rfl
        exact (hL'.subset _ hv' hz).1.2 (hB.lowest_mem h.isRoundCut.pos)
      · rw [if_neg hvB]
  have hvo := (vertex_bounds hR.mem hR.half_lt hv).2.2
  have hvD := vertices_subset_holedDisc hR.mem hR.half_lt hv
  have hqo : (b - r * Complex.I : ℂ) ∈ openHoledDisc R a :=
    h.isRoundCut.subset (by simp [abs_of_pos h.isRoundCut.pos])
  refine ⟨φ '' T, ⟨?_, hT.2⟩, ?_, fun A hA => (hd.subset hA).symm ▸ image_mono hTK⟩
  · obtain ⟨s, hs, hsc, hsT, hd⟩ := hN.2.2.2.2 _ hT
    refine hd.2 (.inl ?_)
    obtain ⟨z, hz, hzv⟩ := hsT.superset (mem_image_of_mem φ hTv)
    have hzK := hK.subset_of_image_subset hR (isCutSystem M) hφ hv (hs.trans inter_subset_left) hsc
      (hsT ▸ image_mono hTK) (hsT ▸ hT.2) hz
    by_contra hzR
    exact hvo (mem_open_of_apply_mem hφ hvD (hzv ▸ mem_image_of_mem φ
      (hK.subset _ hv ⟨hzK, fun e => hzR (e ▸ hz)⟩).1))
  · rintro ⟨z, hz, hzq⟩
    by_cases e : z = -R * Complex.I
    · exact hvo (e ▸ mem_open_of_apply_mem hφ (e ▸ hvD) (hzq ▸ mem_image_of_mem φ hqo))
    · exact (hTo ⟨hz, e⟩).2 (hφ.2.1 (hTo ⟨hz, e⟩).1 hqo hzq)

/-- A subsurface without cuts is a piece. -/
theorem isCutComponent_of_isAdapted (h : M.IsAdapted U) (hc : {c ∈ M.curves | c ⊆ U} = ∅) :
    IsCutComponent I M.curves U := by
  obtain ⟨D, hD, hDU⟩ := h
  refine (isCutComponent_iff_of_subset hDU Subset.rfl hD (fun c hcM => ?_) Subset.rfl).2 hDU
  refine or_iff_not_imp_left.2 fun hcD => by_contra fun hcU => hc.subset ⟨hcM, ?_⟩
  refine subset_of_isPreconnected hDU (M.isSimpleClosedCurve c hcM).isConnected.isPreconnected
    (fun y hy => mem_region.2 ⟨disjoint_left.1 (M.disjoint_boundary c hcM) hy, fun d hd hyd =>
      disjoint_left.1 (M.pairwise_disjoint hcM (hD hd) fun e => hcD (e ▸ hd)) hy hyd⟩)
    (not_disjoint_iff_nonempty_inter.1 hcU)

/-- A marking has no edges in a closed sphere without cuts. -/
theorem seamsIn_eq_empty_of_sphere (hU : IsCutComponent I M.curves U) (hT : IsOfType U 0 0 0) :
    seamsIn M.edges U = ∅ := by
  rcases isPieceStar M hU with ⟨R, a, _, _, φ, ⟨ha, hd, v, hv, hv', -⟩, hφ, rfl, -⟩ | ⟨-, he, -⟩
  · exact ((IsRowDisc.not_isCompact ⟨half_lt_of_vertex hv hv', ha, hd⟩ hφ)
      (isCompact_iff_compactSpace.2 hT.compactSpace)).elim
  · exact he

/-- An F-move removes a cut `c` from a piece `U` of the marking after the move: this piece is a
closed sphere, or a chart draws both markings there. -/
theorem IsFMove.exists_isCutComponent (h : IsFMove N M) : ∃ U c : Set S,
    IsCutComponent I M.curves U ∧ Marking.AgreeOutside U N M ∧ c ⊆ U ∧
      N.curves = insert c M.curves ∧ (IsOfType U 0 0 0 ∨
        ∃ (R : ℝ) (a : Finset ℂ) (b r : ℝ) (φ : ℂ → S), φ '' openHoledDisc R a = U ∧
          φ '' sphere (b : ℂ) r = c ∧ IsDrawnBelow N R a {sphere (b : ℂ) r}
            {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ ∧
          IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ) := by
  have key {U c : Set S} (hag : Marking.AgreeOutside U N M) (hN : {d ∈ N.curves | d ⊆ U} = {c})
      (hM : {d ∈ M.curves | d ⊆ U} = ∅) : IsCutComponent I M.curves U ∧ c ⊆ U ∧
        N.curves = insert c M.curves := by
    refine ⟨isCutComponent_of_isAdapted hag.2.1 hM, (hN.superset rfl).2, ?_⟩
    have hM' : {d ∈ M.curves | ¬ d ⊆ U} = M.curves := sep_eq_self_iff_mem_true.2 fun d hd hdU =>
      hM.subset ⟨hd, hdU⟩
    rw [← hM', ← hag.2.2.1, insert_eq, ← hN]
    ext d
    simp only [mem_union, mem_ofPred_eq]
    tauto
  rcases h with ⟨R, a, b, r, φ, -, hag, hN, hM⟩ | ⟨U, c, hU, hag, hN, hM⟩
  · obtain ⟨h₁, h₂, h₃⟩ := key hag (hN.2.2.2.1.trans image_singleton)
      (hM.2.2.2.1.trans (image_empty _))
    exact ⟨_, _, h₁, hag, h₂, h₃, .inr ⟨R, a, b, r, φ, rfl, rfl, hN, hM⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := key hag hN hM
    exact ⟨U, c, h₁, hag, h₂, h₃, .inl hU⟩

/-- **An F-move is determined by its cut**: up to isotopy it leads from one marking to one maximal
marking only. -/
theorem IsFMove.equiv {M₁ M₂ : Marking X} (h₁ : IsFMove N M₁) (h₂ : IsFMove N M₂)
    (hc : M₁.curves = M₂.curves)
    (hm : ∀ U : Set S, IsCutComponent I M₁.curves U → ∃ n ≤ 3, IsOfType U 0 0 n) : M₁ ≈ M₂ := by
  obtain ⟨U, c, hU, hag₁, hcU, hN, h₁⟩ := h₁.exists_isCutComponent
  obtain ⟨U', c', hU', hag₂, hcU', hN', h₂⟩ := h₂.exists_isCutComponent
  obtain rfl : c = c' := (hN'.subset (hN.superset (mem_insert _ _))).resolve_right fun h =>
    not_subset_piece (isCutSystem M₁) hU (hc ▸ h) hcU
  have hcN : c ∈ N.curves := hN ▸ mem_insert _ _
  obtain ⟨x, hx, -⟩ := N.existsUnique_point c hcN
  obtain rfl : U' = U := (eq_or_disjoint hU (hc ▸ hU')).resolve_right fun h =>
    disjoint_left.1 h (hcU' hx.2) (hcU hx.2)
  have hag := agreeOutside_trans (agreeOutside_symm hag₁) hag₂
  by_cases hT : IsOfType U' 0 0 0
  · have he := seamsIn_eq_empty_of_sphere hU hT
    have he' := seamsIn_eq_empty_of_sphere hU' hT
    have hd {M : Marking X} (h : seamsIn M.edges U' = ∅) : seamsIn M.distinguished U' = ∅ :=
      subset_eq_empty (show seamsIn M.distinguished U' ⊆ seamsIn M.edges U' from
        fun A hA => ⟨M.distinguished_subset hA.1, hA.2⟩) h
    rw [eq_of_agreeOutside hag hU hU' (he.trans he'.symm) ((hd he).trans (hd he').symm)]
  obtain ⟨R₁, a₁, b₁, r₁, φ₁, rfl, hc₁, hNφ₁, hMφ₁⟩ := h₁.resolve_left hT
  obtain ⟨R₂, a₂, b₂, r₂, φ₂, hφ, hc₂, hNφ₂, hMφ₂⟩ := h₂.resolve_left hT
  have h₁ := isDrawnCut_of_isDrawnBelow hag₁ hNφ₁ hMφ₁
  have h₂ := isDrawnCut_of_isDrawnBelow (hφ.symm ▸ hag₂) hNφ₂ hMφ₂
  have ha : a₁.card ≤ 2 := by
    obtain ⟨n, hn, hT'⟩ := hm _ hU
    have hR := h₁.isLowerChart.isRowDisc
    have := ((FurtherTheory.Marking.isOfType_image (by linarith [hR.half_lt])
      (fun z hz => (hR.mem z hz).2) hR.pairwise h₁.isLowerChart.isPieceChart).type_unique hT').2.2
    omega
  have hlow {M : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S} (h : IsDrawnCut R a φ b r N M) :
      φ (b - r * Complex.I) ∈ N.points ∧ φ (b - r * Complex.I) ∈ φ '' sphere (b : ℂ) r :=
    ⟨h.points ▸ mem_insert _ _, mem_image_of_mem φ (by simp [abs_of_pos h.isRoundCut.pos])⟩
  have hx : φ₁ (b₁ - r₁ * Complex.I) = φ₂ (b₂ - r₂ * Complex.I) :=
    (N.existsUnique_point c hcN).unique (hc₁ ▸ hlow h₁) (hc₂ ▸ hlow h₂)
  obtain ⟨K, hMK, hMK', hUK, hK⟩ := exists_isFused hag₁ hNφ₁ hMφ₁ ha
  have hKM := agreeOutside_trans (agreeOutside_symm hMK') hag
  obtain ⟨hcK, hpK⟩ := curves_points_eq hKM hUK hU'
  rw [hx, ← hφ] at hK
  exact Setoid.trans hMK ((hK.isDrawnBelow hNφ₂ h₂.isLowerChart.isRowDisc
    (by rw [hcK, hpK]; exact h₂.isLowerChart.isPieceChart)).equiv hMφ₂ (hφ ▸ hKM))

end FurtherTheorems.MaximalMarkings
