/-
Drawings reflected in a horizontal plane.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Basic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.UpsideDown
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCubes

/-!
# Drawings reflected in a horizontal plane

A picture without coupons reflected in the plane `y = 0`, the directions of its ribbons turned
round and the framing vectors reflected, is again framed to the left, and its ribbons point up
where they did.  So a drawing of a diagram onto no ends becomes a drawing of that diagram upside
down.

## Main definitions

* `Canon.Skein.RibbonPicture.mirrored`

## Main results

* `Canon.Skein.IsDrawing.mirrored`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open SlicedTangle (Slice Generator IsPath NoCoupon)

universe u

variable {κ : Type u}

/-- The picture reflected in the plane `y = 0`, the directions turned round. -/
def RibbonPicture.mirrored (P : SpacePicture κ (NoCoupon κ)) : SpacePicture κ (NoCoupon κ) :=
  ((fun d => (tangentMap (𝓡 3) (𝓡 3) cutReflection d.framed,
      negVector (𝓡 3) (tangentMap (𝓡 3) (𝓡 3) cutReflection d.direction), d.colour)) '' P.ribbons,
    ∅)

/-- The reflection as a scaling of the coordinates. -/
theorem cutReflection_eq_axisAffine : cutReflection = axisAffine ![1, -1, 1] 0 := by
  funext z
  ext i
  fin_cases i <;> simp [cutReflection, axisAffine]

private lemma coord_reflected (i : Fin 3) (w : TangentBundle (𝓡 3) Space) :
    coord i (tangentMap (𝓡 3) (𝓡 3) cutReflection w) =
      (![1, -1, 1] : Fin 3 → ℝ) i * coord i w := by
  rw [cutReflection_eq_axisAffine]
  exact (congrArg (coord i) (tangentMap_axisAffine _ 0 w.proj w.2)).trans (axisScale_apply _ w.2 i)

variable {P : SpacePicture κ (NoCoupon κ)} {a b : ℝ}

/-- The points of the reflected picture. -/
theorem RibbonPicture.ribbonSet_mirrored (P : SpacePicture κ (NoCoupon κ)) :
    P.mirrored.ribbonSet = cutReflection '' P.ribbonSet := by
  simp only [RibbonPicture.ribbonSet, RibbonPicture.mirrored, RibbonPicture.ribbons, image_image]
  rfl

/-- The points of the reflected picture, coupons being absent. -/
theorem RibbonPicture.points_mirrored (P : SpacePicture κ (NoCoupon κ)) :
    P.mirrored.points = cutReflection '' P.ribbonSet := by
  rw [RibbonPicture.points, RibbonPicture.ribbonSet_mirrored]
  simp [RibbonPicture.mirrored, RibbonPicture.coupons]

/-- A part of the reflected picture is the reflected part. -/
theorem RibbonPicture.restrict_mirrored (P : SpacePicture κ (NoCoupon κ)) (U : Set Space) :
    P.mirrored.restrict U = (P.restrict (cutReflection ⁻¹' U)).mirrored := by
  refine Prod.ext (Set.ext fun d => ?_) (eq_empty_of_forall_notMem fun c hc => hc.1)
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hU⟩
    exact ⟨d, ⟨hd, hU⟩, rfl⟩
  · rintro ⟨d, ⟨hd, hU⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, hU⟩

/-- Reflecting twice gives back the picture without its coupons. -/
theorem RibbonPicture.mirrored_mirrored (P : SpacePicture κ (NoCoupon κ)) :
    P.mirrored.mirrored = (P.ribbons, ∅) := by
  have hd : MDifferentiable (𝓡 3) (𝓡 3) cutReflection := by
    rw [cutReflection_eq_axisAffine]
    exact (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
  have hT : ∀ v, tangentMap (𝓡 3) (𝓡 3) cutReflection
      (tangentMap (𝓡 3) (𝓡 3) cutReflection v) = v := fun v => by
    rw [← comp_apply (f := tangentMap (𝓡 3) (𝓡 3) cutReflection), ← tangentMap_comp hd hd,
      show cutReflection ∘ cutReflection = id from funext cutReflection_cutReflection,
      tangentMap_id]
    rfl
  have hneg : ∀ v : TangentBundle (𝓡 3) Space, negVector (𝓡 3)
      (tangentMap (𝓡 3) (𝓡 3) cutReflection (negVector (𝓡 3)
        (tangentMap (𝓡 3) (𝓡 3) cutReflection v))) = v := fun v => by
    conv_rhs => rw [← hT v]
    generalize tangentMap (𝓡 3) (𝓡 3) cutReflection v = w
    obtain ⟨p, q⟩ := w
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    show -(mfderiv (𝓡 3) (𝓡 3) cutReflection p (-q)) = _
    rw [map_neg, neg_neg]
  refine Prod.ext ?_ rfl
  simp only [RibbonPicture.mirrored, RibbonPicture.ribbons, image_image]
  refine (image_congr fun d _ => ?_).trans (image_id' _)
  exact Prod.ext (hT _) (Prod.ext (hneg _) rfl)

/-- Strands after the reflection, numbered in any way: the same ends. -/
theorem IsStrands.mirrored {n m : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ) (σ : Fin m ≃ Fin n)
    {e' : Fin m → TangleEnd κ} (he : ∀ j, e' j = e (σ j)) {lo' hi' : Fin m → ℝ}
    (hlo : ∀ j, lo' j = -hi (σ j)) (hhi : ∀ j, hi' j = -lo (σ j)) :
    IsStrands P.mirrored e' lo' hi' fun j y => cutReflection (γ (σ j) (-y)) := by
  obtain ⟨hcont, hheight, hset, hd⟩ := h
  have hI : ∀ j y, y ∈ Icc (lo' j) (hi' j) ↔ -y ∈ Icc (lo (σ j)) (hi (σ j)) := fun j y => by
    rw [hlo, hhi, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hc : Continuous cutReflection := by unfold cutReflection; fun_prop
  refine ⟨fun j => hc.comp_continuousOn
      ((hcont (σ j)).comp continuous_neg.continuousOn fun y hy => (hI j y).1 hy),
    fun j y hy => ?_, ?_, ?_⟩
  · simp [cutReflection, hheight (σ j) (-y) ((hI j y).1 hy)]
  · rw [RibbonPicture.ribbonSet_mirrored, hset, image_iUnion, ← σ.surjective.iUnion_comp]
    refine iUnion_congr fun j => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨-y, (hI j _).2 (by rwa [neg_neg]), by simp only [neg_neg]⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, ⟨-y, (hI j y).1 hy, rfl⟩, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨⟨h2, hfr⟩, hi''⟩ := hd r hr
    refine ⟨⟨?_, ?_⟩, fun j y hy he' => ?_⟩
    · show coord 2 (tangentMap (𝓡 3) (𝓡 3) cutReflection r.framed) = 0
      rw [coord_reflected, h2, mul_zero]
    · simp only [RibbonPoint.framed, RibbonPoint.direction, coord_neg, coord_reflected]
      simp only [RibbonPoint.framed, RibbonPoint.direction] at hfr
      simp
      nlinarith
    · have hy' : -y ∈ Ioo (lo (σ j)) (hi (σ j)) := by
        rw [hlo, hhi] at hy
        constructor <;> linarith [hy.1, hy.2]
      have hz : r.framed.proj = γ (σ j) (-y) :=
        LeftInverse.injective cutReflection_cutReflection he'
      obtain ⟨h1, h3⟩ := hi'' (σ j) (-y) hy' hz
      rw [he]
      refine ⟨h1, ?_⟩
      simp only [RibbonPoint.direction, coord_neg, coord_reflected]
      cases hb : (e (σ j)).2 <;> simp only [hb, RibbonPoint.direction, cond_true, cond_false]
        at h3 ⊢ <;> simpa using h3

/-- Vertical strands after the reflection. -/
theorem IsVertical.mirrored {s : List (TangleEnd κ)} (h : IsVertical P s a b) :
    IsVertical P.mirrored s (-b) (-a) := by
  obtain ⟨-, γ, hγ, hlt⟩ := h
  refine ⟨rfl, _, hγ.mirrored (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    fun i j hij y hy => ?_⟩
  simpa [cutReflection] using hlt i j hij (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- An elementary tangle after the reflection is it upside down. -/
theorem IsElementary.mirrored {g : Generator κ (NoCoupon κ)} (h : IsElementary P a b g) :
    IsElementary P.mirrored (-b) (-a) g.upsideDown := by
  have hm' : ∀ {m}, m ∈ Ioo a b → -m ∈ Ioo (-b) (-a) := fun hm =>
    ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, m, hm, hγ, hlo, hhi, heq, hdepth⟩ := h
    refine ⟨rfl, _, -m, hm' hm,
      hγ.mirrored (Equiv.swap 0 1) (Fin.forall_fin_two.2 ⟨by simp, by simp⟩) (fun _ => rfl)
        (fun _ => rfl), fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · simpa [cutReflection] using hhi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simpa [cutReflection] using hlo (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simp [cutReflection, heq]
    · cases o <;> simpa [cutReflection] using hdepth
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨rfl, _, -m, hm' hm,
      hγ.mirrored (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      by simp [heq], fun t ht => ?_⟩
    simpa [cutReflection] using hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨rfl, _, -m, hm' hm,
      hγ.mirrored (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      by simp [heq], fun t ht => ?_⟩
    simpa [cutReflection] using hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | coupon box => exact box.elim

/-- A slice after the reflection is it upside down. -/
theorem IsSlice.mirrored {x : Slice κ (NoCoupon κ)} (h : IsSlice P x a b) :
    IsSlice P.mirrored x.upsideDown (-b) (-a) := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  have hI : ∀ {y}, y ∈ Icc (-b) (-a) ↔ -y ∈ Icc a b := fun {y} => by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨fun y => p (-y), fun y => q (-y),
    hp.comp continuous_neg.continuousOn fun y hy => hI.1 hy,
    hq.comp continuous_neg.continuousOn fun y hy => hI.1 hy,
    fun y hy => hpq _ (hI.1 hy), fun z hz' hy => ?_, ?_, ?_, ?_⟩
  · rw [RibbonPicture.points_mirrored] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw1 : w 1 ∈ Icc a b := by simpa [cutReflection] using hI.1 hy
    simpa [cutReflection] using hz w (.inl hw) hw1
  all_goals rw [RibbonPicture.restrict_mirrored]
  · show IsVertical _ x.left _ _
    convert hl.mirrored using 3
    ext z; simp [cutReflection, and_comm, le_neg, neg_le]
  · show IsElementary _ _ _ x.gen.upsideDown
    convert hm.mirrored using 3
    ext z; simp [cutReflection, and_comm, le_neg, neg_le]
  · show IsVertical _ x.right _ _
    convert hr.mirrored using 3
    ext z; simp [cutReflection, and_comm, le_neg, neg_le]

/-- Arcs run backwards are arcs. -/
theorem RibbonPicture.IsOfArcs.reversed (h : P.IsOfArcs) :
    RibbonPicture.IsOfArcs (((fun d : RibbonPoint κ (𝓡 3) Space =>
      (d.framed, negVector (𝓡 3) d.direction, d.colour)) '' P.ribbons, ∅) :
        SpacePicture κ (NoCoupon κ)) := by
  obtain ⟨n, c, x, hc, hone, hP⟩ := h
  have hflip : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨n, fun i t => c i (1 - t), x,
    fun i => (hc i).comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hflip,
    fun i j s hs t ht e => hone i j _ (hflip hs) _ (hflip ht) e, ?_⟩
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun u => (c i (1 - u)).proj) (Icc 0 1) t =
        -derivWithin (fun u => (c i u).proj) (Icc 0 1) (1 - t) := by
    intro i t ht
    have hd : DifferentiableWithinAt ℝ (fun u => (c i u).proj) (Icc 0 1) (1 - t) :=
      ((((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : Space → Type _)).comp_contMDiffOn
        (hc i)) _ (hflip ht)).mdifferentiableWithinAt (by simp)).differentiableWithinAt
    have := hd.hasDerivWithinAt.scomp t ((hasDerivWithinAt_id t (Icc 0 1)).const_sub 1) hflip
    simp only [neg_one_smul] at this
    exact this.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hm : ∀ (g : ℝ → Space) (t : ℝ),
      (((tangentMapWithin 𝓘(ℝ) (𝓡 3) g (Icc 0 1) ⟨t, (1 : ℝ)⟩).2 : Space)) =
        derivWithin g (Icc 0 1) t := fun g t => by
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) g (Icc 0 1) t (1 : ℝ) : Space) = _
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  show _ '' P.ribbons = _
  rw [hP, image_iUnion]
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩
    refine ⟨1 - t, hflip ht, r, hr, ?_⟩
    refine Prod.ext (by simp [RibbonPoint.framed]) (Prod.ext ?_ rfl)
    refine Bundle.TotalSpace.ext (by simp [RibbonPoint.direction, negVector]) (heq_of_eq ?_)
    exact ((congrArg (fun v : Space => -(r • v)) (hm _ t)).trans (by
      rw [← smul_neg]
      exact congrArg (r • ·) (by rw [hvel i _ (hflip ht), sub_sub_cancel]))).trans
        (congrArg (fun v : Space => r • v) (hm _ (1 - t))).symm
  · rintro _ ⟨t, ht, r, hr, rfl⟩
    refine ⟨_, ⟨1 - t, hflip ht, r, hr, rfl⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact ((congrArg (fun v : Space => -(r • v)) (hm _ (1 - t))).trans
      ((smul_neg r _).symm.trans (congrArg (r • ·) (hvel i t ht).symm))).trans
        (congrArg (fun v : Space => r • v) (hm _ t)).symm

/-- The reflected picture of arcs is one of arcs. -/
theorem RibbonPicture.IsOfArcs.mirrored (h : P.IsOfArcs) : P.mirrored.IsOfArcs := by
  have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ cutReflection := by
    rw [cutReflection_eq_axisAffine]
    exact (contDiff_axisAffine _ _).contMDiff
  have := (h.map hR (LeftInverse.injective cutReflection_cutReflection)).reversed
  convert this using 2
  show _ '' P.ribbons = _ '' (_ '' P.ribbons)
  rw [image_image]
  rfl

/-- A word that ends in no ends, reflected and put below a word from its first ends. -/
theorem IsWordPicture.mirrored (hQ : P.coupons = ∅) :
    ∀ {w : List (Slice κ (NoCoupon κ))} {s : List (TangleEnd κ)} {a b B : ℝ}
      {v : List (Slice κ (NoCoupon κ))} {t : List (TangleEnd κ)},
      IsPath s w [] → IsWordPicture P w s a b → a < b → -a < B → IsPath s v t →
      IsWordPicture P.mirrored v s (-a) B →
      IsWordPicture P.mirrored (w.reverse.map Slice.upsideDown ++ v) [] (-b) B
  | [], s, a, b, B, v, t, hw, h, hab, _, hv, hV => by
    obtain rfl : s = [] := hw
    have hempty : ∀ z ∈ P.mirrored.points, z 1 ∉ Icc (-b) (-a) := by
      intro z hz hy
      obtain ⟨-, γ, ⟨-, -, hset, -⟩, -⟩ := h
      rw [RibbonPicture.points_mirrored] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      have hu1 : u 1 ∈ Icc a b := by
        simp [cutReflection] at hy
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have : u ∈ (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet := by
        rw [RibbonTangle.restrict_ribbonSet]
        exact ⟨hu, hu1⟩
      rw [hset] at this
      obtain ⟨i, -⟩ := mem_iUnion.1 this
      exact i.elim0
    rw [List.reverse_nil, List.map_nil, List.nil_append]
    cases v with
    | nil =>
      show IsVertical _ _ _ _
      rw [RibbonPicture.restrict_congr _ (U' := {z | z 1 ∈ Icc (-a) B}) fun z hz => ?_]
      · exact hV.of_nil
      · exact ⟨fun hy => ⟨le_of_not_gt fun h' => hempty z hz ⟨hy.1, h'.le⟩, hy.2⟩,
          fun hy => ⟨(neg_le_neg hab.le).trans hy.1, hy.2⟩⟩
    | cons x v =>
      obtain ⟨c, hc, hx, hV⟩ := hV
      exact ⟨c, ⟨(neg_lt_neg hab).trans hc.1, hc.2⟩,
        hx.extend rfl hv.1 (neg_le_neg hab.le) hc.1.le hempty, hV⟩
  | x :: w, s, a, b, B, v, t, hw, h, hab, haB, hv, hV => by
    obtain ⟨c, hc, hx, hW⟩ := h
    obtain rfl : x.src = s := hw.1
    have hstep : IsWordPicture P.mirrored (x.upsideDown :: v) x.tgt (-c) B :=
      ⟨-a, ⟨neg_lt_neg hc.1, haB⟩, hx.mirrored, x.tgt_upsideDown.symm ▸ hV⟩
    have := IsWordPicture.mirrored hQ (v := x.upsideDown :: v) hw.2 hW hc.2
      ((neg_lt_neg hc.1).trans haB) ⟨x.src_upsideDown, x.tgt_upsideDown.symm ▸ hv⟩ hstep
    simpa using this

/-- **A drawing of a diagram onto no ends, reflected, draws the diagram upside down.** -/
theorem IsDrawing.mirrored {s : List (TangleEnd κ)} {d : SlicedTangle κ (NoCoupon κ) s []}
    (h : IsDrawing P d) :
    IsDrawing P.mirrored d.upsideDown := by
  have hQ : P.coupons = ∅ := eq_empty_of_forall_notMem fun c _ => c.2.box.elim
  have hbox : ∀ z ∈ P.mirrored.points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := fun z hz => by
    rw [RibbonPicture.points_mirrored] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simpa [cutReflection] using h.1 u (.inl hu)
  refine ⟨hbox, ?_, h.2.2.mirrored⟩
  obtain ⟨w, hw⟩ := d
  obtain ⟨-, hP, -⟩ := h
  change IsWordPicture P w s (-1) 1 at hP
  show IsWordPicture _ (w.reverse.map Slice.upsideDown) [] (-1) 1
  cases w with
  | nil =>
    obtain rfl : s = [] := hw
    show IsVertical _ _ _ _
    rw [RibbonPicture.restrict_mirrored]
    have := (show IsVertical _ _ _ _ from hP).mirrored
    rw [neg_neg] at this
    convert this using 3
    ext z
    simp [cutReflection, and_comm, le_neg, neg_le]
  | cons x w =>
    obtain ⟨c, hc, hx, hW⟩ := hP
    obtain ⟨m, hm, hbot, hx⟩ := hx.trim hQ
    obtain rfl : x.src = s := hw.1
    have hV : IsWordPicture P.mirrored [] x.src (-m) 1 := by
      show IsVertical _ _ _ _
      rw [RibbonPicture.restrict_mirrored]
      have := hbot.mirrored
      rw [neg_neg] at this
      convert this using 3
      ext z
      simp [cutReflection, and_comm, le_neg, neg_le]
    simpa using IsWordPicture.mirrored hQ (w := x :: w) (t := x.src) (v := []) hw
      ⟨c, ⟨hm.2, hc.2⟩, hx, hW⟩ (hm.2.trans hc.2) (by linarith [hm.1]) rfl hV

end Canon.Skein

end
