/-
Cutting a pair of balls out of another.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BallGlue
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Join

/-!
# Cutting a pair of balls

A ball embedded in the sides of a pair of balls cuts a pair of its own out of it when it meets
the free part in that of given figures.  The cut out pair may take the sides the other way round,
as behind a cross.  Two balls glued along discs meet a glued free part in the free parts.

## Main definitions

* `Canon.ShadowRow.IsFigurePair`: two figures fit to be those of a pair of balls;
* `Canon.ShadowRow.IsBallGluing`: two balls glued along discs of their spheres;
* `Canon.ShadowRow.glueSphere`: what a glued ball does to the sphere less the disc;
* `Canon.ShadowRow.IsPieceOf`: one of the two parts of a pair.

## Main results

* `Canon.ShadowRow.IsBallGluing.isCircleGluing`: the spheres are glued along circles;
* `Canon.ShadowRow.IsBallGluing.mem_glue_iff`: what of either ball is in a glued set;
* `Canon.ShadowRow.BallPair.exists_isPieceOf`: the pair cut out;
* `Canon.ShadowRow.IsPieceOf.toBall_eq_iff`: what lies on either part.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two figures with the same nodes at the ends, the same sides of bands and the same closed free
part. -/
structure IsFigurePair {N B : Type*} (F : Bool → RibbonFigure TwoSphere N B) : Prop where
  free_eq : (F true).free = (F false).free
  isClosed_free : IsClosed (F true).free
  ends_eq : (F true).ends = (F false).ends
  band_side : ∀ e, ∀ p ∈ bandDomain, p.2 = -1 ∨ p.2 = 1 → (F true).band e p = (F false).band e p

theorem IsFigurePair.free_eq_bool {N B : Type*} {F : Bool → RibbonFigure TwoSphere N B}
    (h : IsFigurePair F) (b c : Bool) : (F b).free = (F c).free := by
  cases b <;> cases c <;> simp [h.free_eq]

/-- Two balls glued along discs of their spheres: `exists_ballGlue`. -/
structure IsBallGluing (d d' : ℂ → TwoSphere) (e : Bool → E3 → E3) : Prop where
  continuousOn : ∀ s, ContinuousOn (e s) (closedBall 0 1)
  injOn : ∀ s, InjOn (e s) (closedBall 0 1)
  cover : e false '' closedBall 0 1 ∪ e true '' closedBall 0 1 = closedBall 0 1
  eq_iff : ∀ x ∈ closedBall (0 : E3) 1, ∀ y ∈ closedBall (0 : E3) 1, (e false x = e true y ↔
    ∃ w ∈ closedBall (0 : ℂ) 1, x = d w ∧ y = d' w)
  norm_eq_one_iff : ∀ s, ∀ x ∈ closedBall (0 : E3) 1,
    (‖e s x‖ = 1 ↔ ‖x‖ = 1 ∧ ∀ w ∈ ball (0 : ℂ) 1, x ≠ cond s d' d w)

theorem exists_isBallGluing {d d' : ℂ → TwoSphere} (hd : IsDiscMap d) (hd' : IsDiscMap d') :
    ∃ e, IsBallGluing d d' e := by
  obtain ⟨e, he, hc, hm, hn⟩ := exists_ballGlue hd hd'
  exact ⟨e, fun s => (he s).1, fun s => (he s).2, hc, hm, hn⟩

/-- What a glued ball does to the sphere less the open disc; the identity on the disc. -/
def glueSphere (e : E3 → E3) (x : TwoSphere) : TwoSphere :=
  if h : ‖e x‖ = 1 then ⟨e x, mem_sphere_zero_iff_norm.2 h⟩ else x

namespace IsBallGluing

variable {d d' : ℂ → TwoSphere} {e : Bool → E3 → E3} (h : IsBallGluing d d' e)

include h

theorem coe_glueSphere {s : Bool} {x : TwoSphere} (hx : x ∉ cond s d' d '' ball 0 1) :
    (glueSphere (e s) x : E3) = e s x := by
  rw [glueSphere, dif_pos ((h.norm_eq_one_iff s x (sphere_subset_closedBall x.2)).2
    ⟨mem_sphere_zero_iff_norm.1 x.2, fun w hw e' => hx ⟨w, hw, (Subtype.ext e').symm⟩⟩)]

/-- The spheres of glued balls are glued along the circles of the discs. -/
theorem isCircleGluing :
    IsCircleGluing d d' (glueSphere (e false)) (glueSphere (e true)) := by
  have hc : ∀ s, ContinuousOn (glueSphere (e s)) (cond s d' d '' ball 0 1)ᶜ := fun s => by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    exact (((h.continuousOn s).comp continuous_subtype_val.continuousOn
      fun x _ => sphere_subset_closedBall x.2).congr fun x hx => h.coe_glueSphere hx)
  have hi : ∀ s, InjOn (glueSphere (e s)) (cond s d' d '' ball 0 1)ᶜ := fun s x hx y hy e' => by
    have h' := congrArg Subtype.val e'
    rw [h.coe_glueSphere hx, h.coe_glueSphere hy] at h'
    exact Subtype.ext (h.injOn s (sphere_subset_closedBall x.2) (sphere_subset_closedBall y.2) h')
  refine ⟨hc false, hc true, hi false, hi true, fun x hx y hy => ?_, eq_univ_of_forall fun z => ?_⟩
  · rw [Subtype.ext_iff, h.coe_glueSphere (s := false) hx, h.coe_glueSphere (s := true) hy,
      h.eq_iff _ (sphere_subset_closedBall x.2) _ (sphere_subset_closedBall y.2)]
    constructor
    · rintro ⟨w, hw, hxw, hyw⟩
      refine ⟨w, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).antisymm
        (not_lt.1 fun hlt => ?_)), Subtype.ext hxw, Subtype.ext hyw⟩
      exact hx ⟨w, mem_ball_zero_iff.2 hlt, (Subtype.ext hxw).symm⟩
    · rintro ⟨w, hw, rfl, rfl⟩
      exact ⟨w, sphere_subset_closedBall hw, rfl, rfl⟩
  · have key : ∀ s, ∀ x ∈ closedBall (0 : E3) 1, e s x = z →
        z ∈ glueSphere (e s) '' (cond s d' d '' ball 0 1)ᶜ := fun s x hx e' => by
      obtain ⟨h1, h2⟩ := (h.norm_eq_one_iff s x hx).1 (e' ▸ mem_sphere_zero_iff_norm.1 z.2)
      have hxs : (⟨x, mem_sphere_zero_iff_norm.2 h1⟩ : TwoSphere) ∉ cond s d' d '' ball 0 1 :=
        fun ⟨w, hw, hw'⟩ => h2 w hw (congrArg Subtype.val hw').symm
      exact ⟨_, hxs, Subtype.ext ((h.coe_glueSphere hxs).trans e')⟩
    rcases h.cover.superset (sphere_subset_closedBall z.2) with ⟨x, hx, e'⟩ | ⟨x, hx, e'⟩
    exacts [.inl (key false x hx e'), .inr (key true x hx e')]

end IsBallGluing

namespace IsBallGluing

variable {d d' : ℂ → TwoSphere} {e : Bool → E3 → E3} (h : IsBallGluing d d' e)

include h

/-- What of either ball is in two glued sets of the spheres that agree on the circles. -/
theorem mem_glue_iff {A B : Set TwoSphere} (hA : ∀ x ∈ A, x ∉ d '' ball 0 1)
    (hB : ∀ x ∈ B, x ∉ d' '' ball 0 1) (hmid : ∀ w ∈ sphere (0 : ℂ) 1, d w ∈ A ↔ d' w ∈ B) (s : Bool)
    {x : E3} (hx : x ∈ closedBall (0 : E3) 1) :
    e s x ∈ Subtype.val '' (glueSphere (e false) '' A ∪ glueSphere (e true) '' B) ↔
      x ∈ Subtype.val '' cond s B A := by
  have hoff : ∀ t, ∀ u ∈ cond t B A, u ∉ cond t d' d '' ball 0 1 := fun t => by
    cases t; exacts [hA, hB]
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨t, u, hu, rfl⟩ : ∃ t, ∃ u ∈ cond t B A, glueSphere (e t) u = z := by
      rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      exacts [⟨false, u, hu, rfl⟩, ⟨true, u, hu, rfl⟩]
    rw [h.coe_glueSphere (hoff t u hu)] at hzx
    have hcircle : ∀ (t : Bool) (w : ℂ), w ∈ closedBall (0 : ℂ) 1 → (u : E3) = cond t d' d w →
        cond t d' d w ∈ cond t B A → w ∈ sphere (0 : ℂ) 1 := fun t w hw _ hm =>
      mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hw).antisymm
        (not_lt.1 fun hlt => hoff t _ hm ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩))
    rcases Bool.eq_or_eq_not t s with rfl | rfl
    · exact ⟨u, hu, h.injOn t (sphere_subset_closedBall u.2) hx hzx⟩
    cases s
    · obtain ⟨w, hw, hxw, huw⟩ := (h.eq_iff x hx u (sphere_subset_closedBall u.2)).1 hzx.symm
      have hu' : d' w ∈ B := Subtype.ext huw ▸ hu
      exact ⟨d w, (hmid w (hcircle true w hw huw hu')).2 hu', hxw.symm⟩
    · obtain ⟨w, hw, huw, hxw⟩ := (h.eq_iff u (sphere_subset_closedBall u.2) x hx).1 hzx
      have hu' : d w ∈ A := Subtype.ext huw ▸ hu
      exact ⟨d' w, (hmid w (hcircle false w hw huw hu')).1 hu', hxw.symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ?_, h.coe_glueSphere (hoff s u hu)⟩
    cases s
    exacts [.inl (mem_image_of_mem _ hu), .inr (mem_image_of_mem _ hu)]

end IsBallGluing

variable {Y : Type*} [TopologicalSpace Y] {N B : Type*}

theorem isFigurePair_const {F : RibbonFigure TwoSphere N B} (h : IsClosed F.free) :
    IsFigurePair fun _ : Bool => F :=
  ⟨rfl, h, rfl, fun _ _ _ _ => rfl⟩

theorem BallPair.mem_support_iff {Q : BallPair Y N B} {y : Y} :
    y ∈ Q.support ↔ ∃ c, y ∈ Q.side c :=
  ⟨fun h => h.elim (⟨true, ·⟩) (⟨false, ·⟩),
    fun ⟨c, hc⟩ => by cases c; exacts [.inr hc, .inl hc]⟩

/-- The pair `Q` is the part of `P` that a glued ball `e` covers, with sides exchanged or not. -/
structure IsPieceOf {N' B' : Type*} (P : BallPair Y N B) (e : E3 → E3) (s : Bool)
    (Q : BallPair Y N' B') : Prop where
  side_eq : ∀ c, Q.side c =
    {y | y ∈ P.side (xor c s) ∧ P.toBall (xor c s) y ∈ e '' closedBall 0 1}
  apply_toBall : ∀ c, ∀ y ∈ Q.side c, e (Q.toBall c y) = P.toBall (xor c s) y

/-- A point over the image of a point of a glued ball is in the part, over that point. -/
theorem IsPieceOf.toBall_eq_iff {N' B' : Type*} {P : BallPair Y N B} {e : E3 → E3} {s : Bool}
    {Q : BallPair Y N' B'} (h : IsPieceOf P e s Q) (he : InjOn e (closedBall 0 1)) {c : Bool}
    {y : Y} {x : E3} (hx : x ∈ closedBall (0 : E3) 1) :
    y ∈ P.side (xor c s) ∧ P.toBall (xor c s) y = e x ↔ y ∈ Q.side c ∧ Q.toBall c y = x := by
  constructor
  · rintro ⟨hy, e'⟩
    have hQ : y ∈ Q.side c := by
      rw [h.side_eq]
      exact ⟨hy, x, hx, e'.symm⟩
    refine ⟨hQ, he ((Q.bijOn_toBall c).mapsTo hQ) hx ?_⟩
    rw [h.apply_toBall c y hQ, e']
  · rintro ⟨hy, rfl⟩
    exact ⟨((h.side_eq c).subset hy).1, (h.apply_toBall c y hy).symm⟩

/-- A glued ball carries a pair of its own, if the free part is that of given figures there. -/
theorem BallPair.exists_isPieceOf [T2Space Y] {N' B' : Type*} (P : BallPair Y N B)
    {e : E3 → E3} (hec : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1))
    (hem : MapsTo e (closedBall 0 1) (closedBall 0 1))
    {F : Bool → RibbonFigure TwoSphere N' B'} (hF : IsFigurePair F) (t : Bool)
    (hiff : ∀ x ∈ closedBall (0 : E3) 1, e x ∈ Subtype.val '' (P.figure true).free ↔
      x ∈ Subtype.val '' (F true).free) :
    ∃ Q : BallPair Y N' B', Q.figure = F ∧ IsPieceOf P e t Q := by
  let inv : E3 → E3 := invFunOn (e) (closedBall 0 1)
  have hinv : ∀ x ∈ e '' closedBall (0 : E3) 1,
      inv x ∈ closedBall (0 : E3) 1 ∧ e (inv x) = x :=
    fun x hx => ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  have hcomp : IsCompact (e '' closedBall (0 : E3) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hec
  have hsub : e '' closedBall (0 : E3) 1 ⊆ closedBall (0 : E3) 1 := hem.image_subset
  have hinvc : ContinuousOn inv (e '' closedBall (0 : E3) 1) :=
    Canon.continuousOn_invFunOn (isCompact_closedBall _ _) hec hei
  refine ⟨{
    side := fun c => {y | y ∈ P.side (xor c t) ∧
      P.toBall (xor c t) y ∈ e '' closedBall (0 : E3) 1}
    toBall := fun c y => inv (P.toBall (xor c t) y)
    figure := F
    isCompact_side := fun c => (P.isCompact_side _).of_isClosed_subset
      ((P.continuousOn_toBall _).preimage_isClosed_of_isClosed (P.isCompact_side _).isClosed
        hcomp.isClosed) inter_subset_left
    continuousOn_toBall := fun c => hinvc.comp ((P.continuousOn_toBall _).mono fun y hy => hy.1)
      fun y hy => hy.2
    bijOn_toBall := fun c => ⟨fun y hy => (hinv _ hy.2).1, fun x hx y hy e' => ?_,
      fun x hx => ?_⟩
    free_eq := hF.free_eq
    isClosed_free := hF.isClosed_free
    ends_eq := hF.ends_eq
    band_side := hF.band_side
    mem_other_iff := fun c y ⟨hy, hyi⟩ => ?_
    toBall_eq := fun y ⟨ht, hf⟩ => ?_ }, rfl, fun c => rfl, fun c y hy => (hinv _ hy.2).2⟩
  · refine (P.bijOn_toBall _).injOn hx.1 hy.1 ?_
    rw [← (hinv _ hx.2).2, ← (hinv _ hy.2).2]
    exact congrArg (e) e'
  · obtain ⟨y, hy, hyx⟩ := (P.bijOn_toBall (xor c t)).surjOn (hsub (mem_image_of_mem _ hx))
    refine ⟨y, ⟨hy, hyx ▸ mem_image_of_mem _ hx⟩, ?_⟩
    simp only [inv, hyx]
    exact hei.leftInvOn_invFunOn hx
  · have hnot : xor (!c) t = !(xor c t) := by cases c <;> cases t <;> rfl
    show y ∈ P.side (xor (!c) t) ∧ _ ↔ inv (P.toBall (xor c t) y) ∈ _
    rw [hnot, hF.free_eq_bool c true, ← hiff _ (hinv _ hyi).1, (hinv _ hyi).2,
      ← P.free_eq_bool (xor c t) true, ← P.mem_other_iff _ y hy]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    have heq : P.toBall (!(xor c t)) y = P.toBall (xor c t) y := by
      cases hh : xor c t
      · rw [hh] at hy h; exact P.toBall_eq y ⟨h, hy⟩
      · rw [hh] at hy h; exact (P.toBall_eq y ⟨hy, h⟩).symm
    rwa [heq]
  · cases t
    · exact congrArg inv (P.toBall_eq y ⟨ht.1, hf.1⟩)
    · exact congrArg inv (P.toBall_eq y ⟨hf.1, ht.1⟩).symm

end Canon.ShadowRow

end
