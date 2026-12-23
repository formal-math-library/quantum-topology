/-
From a disc attached along the collar of a puncture to the marked disc, through tidy joints.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Joints
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Triangular
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SurfaceCharts

/-!
# The path of tidy joints to the marked interval of a puncture

A joint whose disc is the plane attached along the collar of a puncture, and whose map is isotopic
to the identity through maps keeping the axis, moving the disc's diameter away from the puncture,
and misses the segments from the puncture to the disc, is joined to the marked interval through
tidy joints: the radial push is switched on, the map is undone beneath it, and the disc moves to
the marked one near the puncture.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.pushedJoint`: a disc and a pushed map missing it.
* `FactorizationHomology.Bridge.Puncture.familyDisc`: the discs near the puncture.

## Main results

* `FactorizationHomology.Bridge.Puncture.exists_tidyPath`.
-/

open Set Metric Topology
open Canon (SurfaceOrientation DiscEmbeddings PlaneDisc)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

universe u

theorem spreadDisc_axis {z w : PlaneDisc} (hz : (z : ℂ).im = 0) (hw : (w : ℂ).im = 0) :
    (spreadDisc z).im = 0 ∧ ((z : ℂ).re ≤ (w : ℂ).re → (spreadDisc z).re ≤ (spreadDisc w).re) := by
  have him : ∀ v : PlaneDisc, (v : ℂ).im = 0 → (spreadDisc v).im = 0 := fun v hv => by
    rw [← squeeze_spreadDisc v, squeeze_one_im] at hv
    exact (div_eq_zero_iff.1 hv).resolve_right (by positivity)
  refine ⟨him z hz, fun h => ?_⟩
  rw [← squeeze_spreadDisc z, ← squeeze_spreadDisc w, squeeze_one_re, squeeze_one_re, norm_sq_eq,
    norm_sq_eq, him z hz, him w hw] at h
  refine (strictMono_div_sqrt (k := 1) one_pos zero_le_one).le_iff_le.1 ?_
  simpa using h

/-! ### The discs near the puncture -/

/-- The scale of the family at a time. -/
def scaleAt (t : I) : ℝ :=
  max (1 / 4) (|2 * (t : ℝ) - 1| * 3 - 2)

/-- The time inside the family at a time. -/
def timeAt (t : I) : I :=
  projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)

theorem scaleAt_pos (t : I) : 0 < scaleAt t :=
  lt_max_of_lt_left (by norm_num)

theorem scaleAt_le_one (t : I) : scaleAt t ≤ 1 := by
  refine max_le (by norm_num) ?_
  have h : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  linarith

theorem timeAt_cases (t : I) : timeAt t = 0 ∨ timeAt t = 1 ∨ scaleAt t ≤ 1 / 4 := by
  rcases le_or_gt (3 * (t : ℝ)) 1 with h | h
  · exact Or.inl (projIcc_of_le_left zero_le_one (sub_nonpos.2 h))
  rcases le_or_gt 2 (3 * (t : ℝ)) with h' | h'
  · exact Or.inr (Or.inl (projIcc_of_right_le zero_le_one (by linarith)))
  · refine Or.inr (Or.inr (max_le le_rfl ?_))
    have : |2 * (t : ℝ) - 1| ≤ 1 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- The map of the plane at a time of the movement of the disc. -/
def pathCoord (t : I) : ℂ → ℂ :=
  discFamily (scaleAt t) (timeAt t)

theorem norm_pathCoord_lt (t : I) (w : ℂ) : ‖pathCoord t w‖ < 3 / 8 :=
  norm_discFamily_lt (scaleAt_pos t) _ (scaleAt_le_one t) (timeAt_cases t) w

theorem pathCoord_mem (t : I) (w : ℂ) :
    pathCoord t w ∈ ball (0 : ℂ) 1 ∧ pathCoord t w ≠ 0 :=
  ⟨mem_ball_zero_iff.2 ((norm_pathCoord_lt t w).trans (by norm_num)), fun h =>
    (familyRe_neg (scaleAt_pos t) (timeAt t) w).ne (congrArg Complex.re h)⟩

theorem continuous_pathCoord : Continuous fun q : I × ℂ => pathCoord q.1 q.2 :=
  continuous_discFamily (by unfold scaleAt; fun_prop) (fun t => (scaleAt_pos t).ne')
    (continuous_projIcc.comp (by fun_prop))

theorem continuous_pathCoord_right (t : I) : Continuous (pathCoord t) :=
  continuous_pathCoord.comp (Continuous.prodMk_right t)

theorem injective_pathCoord (t : I) : Function.Injective (pathCoord t) :=
  injective_discFamily (scaleAt_pos t) _

theorem isPlaneOrientationPreservingAt_pathCoord (t : I) (p : ℂ) :
    Canon.IsPlaneOrientationPreservingAt (pathCoord t) p :=
  isPlaneOrientationPreservingAt_discFamily (scaleAt_pos t) _ p

theorem pathCoord_zero : pathCoord 0 = attachedCoord := by
  rw [pathCoord, show scaleAt 0 = 1 by norm_num [scaleAt],
    show timeAt 0 = 0 from projIcc_of_le_left zero_le_one (by norm_num)]
  exact discFamily_one_zero

theorem pathCoord_one : pathCoord 1 = markedCoord := by
  rw [pathCoord, show scaleAt 1 = 1 by norm_num [scaleAt],
    show timeAt 1 = 1 from projIcc_of_right_le zero_le_one (by norm_num)]
  exact discFamily_one_one

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1)

/-- The discs near the puncture, in the coordinates there. -/
def familyDisc (t : I) : DiscEmbeddings (punctured d) 1 :=
  d.planeDiscs (fun _ z => pathCoord t ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm z))
    (fun _ => (continuous_pathCoord_right t).comp_continuousOn
      OpenPartialHomeomorph.univUnitBall.continuousOn_symm)
    (fun _ _ _ => pathCoord_mem t _)
    (fun i j _ hz _ hw h => ⟨Subsingleton.elim i j,
      OpenPartialHomeomorph.univUnitBall.symm.injOn hz hw (injective_pathCoord t h)⟩)
    fun _ _ hz => ((SurfaceOrientation.isPositiveAt_plane
      (continuous_pathCoord_right t).continuousAt
      (isPlaneOrientationPreservingAt_pathCoord t _)).comp
        (isPlaneOrientationPreservingAt_univUnitBall_symm hz)
        (OpenPartialHomeomorph.univUnitBall.symm.continuousAt hz) Filter.univ_mem
        (continuous_pathCoord_right t).continuousOn (injective_pathCoord t).injOn).preserves

theorem familyDisc_apply (t : I) (z : PlaneDisc) :
    ((familyDisc d t).1 (0, z) : S) = d.coord.symm (pathCoord t (spreadDisc z)) :=
  rfl

theorem coord_familyDisc (t : I) (z : PlaneDisc) :
    ((familyDisc d t).1 (0, z) : S) ∈ d.coord.source ∧
      d.coord ((familyDisc d t).1 (0, z)) = pathCoord t (spreadDisc z) := by
  have hm : pathCoord t (spreadDisc z) ∈ d.coord.target :=
    d.coord_target.symm ▸ (pathCoord_mem t _).1
  rw [familyDisc_apply]
  exact ⟨d.coord.map_target hm, d.coord.right_inv hm⟩

theorem continuous_familyDisc : Continuous (familyDisc d) :=
  Canon.DiscEmbeddings.continuous_of_discs fun _ => continuous_induced_rng.2
    (d.continuousOn_coord_symm.comp_continuous
      (continuous_pathCoord.comp
        (continuous_fst.prodMk (spreadDisc.continuous.comp continuous_snd)))
      fun q => (pathCoord_mem q.1 _).1)

theorem isAxisDisc_familyDisc (t : I) : IsAxisDisc d (familyDisc d t) := by
  intro z hz
  obtain ⟨hs, hc⟩ := coord_familyDisc d t z
  obtain ⟨him, hre⟩ := discFamily_axis (scaleAt_pos t) (timeAt t) (spreadDisc_axis hz hz).1
  refine ⟨⟨hs, by rw [hc]; exact him, by rw [hc]; exact hre⟩, fun w hw h => ?_⟩
  rw [hc, (coord_familyDisc d t w).2]
  have hzw := (spreadDisc_axis hz hw).2 h
  have := (strictMono_familyRe (scaleAt_pos t) (timeAt t) 0).monotone hzw
  have e : ∀ v : PlaneDisc, (v : ℂ).im = 0 → (⟨(spreadDisc v).re, 0⟩ : ℂ) = spreadDisc v :=
    fun v hv => Complex.ext rfl (spreadDisc_axis hv hv).1.symm
  rw [e z hz, e w hw] at this
  exact this

/-! ### Pushed joints -/

/-- A disc and a map of the surface pushed radially, missing it. -/
def pushedJoint (t : I) (D : DiscEmbeddings (punctured d) 1)
    (g : C(({d.centrePoint}ᶜ : Set S), ({d.centrePoint}ᶜ : Set S))) (hg : IsOpenEmbedding g)
    (hpos : ∀ {h : ℂ → ({d.centrePoint}ᶜ : Set S)} {p : ℂ}, (punctured d).IsPositiveAt h p →
      (punctured d).IsPositiveAt (fun z => g (h z)) p)
    (hmiss : ∀ x z, d.puncturePush (t, g x) ≠ D.1 (0, z)) : Joint (punctured d) :=
  ⟨(D, ⟨fun x => d.puncturePush (t, g x),
      d.puncturePush.continuous.comp (continuous_const.prodMk g.continuous)⟩),
    (d.isOpenEmbedding_puncturePush t).comp hg,
    fun hh => d.isPositiveAt_puncturePush_comp t (hpos hh), hmiss⟩

theorem continuous_pushedJoint {X : Type*} [TopologicalSpace X] {t : X → I}
    {D : X → DiscEmbeddings (punctured d) 1}
    {g : X → C(({d.centrePoint}ᶜ : Set S), ({d.centrePoint}ᶜ : Set S))} (ht : Continuous t)
    (hD : Continuous D)
    (hg : Continuous fun q : X × ({d.centrePoint}ᶜ : Set S) => g q.1 q.2)
    (he : ∀ x, IsOpenEmbedding (g x))
    (hp : ∀ x {h : ℂ → ({d.centrePoint}ᶜ : Set S)} {p : ℂ}, (punctured d).IsPositiveAt h p →
      (punctured d).IsPositiveAt (fun z => g x (h z)) p)
    (hm : ∀ x y z, d.puncturePush (t x, g x y) ≠ (D x).1 (0, z)) :
    Continuous fun x => pushedJoint d (t x) (D x) (g x) (he x) (hp x) (hm x) := by
  have h : Continuous fun q : X × ({d.centrePoint}ᶜ : Set S) =>
      d.puncturePush (t q.1, g q.1 q.2) :=
    d.puncturePush.continuous.comp ((ht.comp continuous_fst).prodMk hg)
  exact (hD.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ h)).subtype_mk _

/-- The full push carries everything off the points nearer to the puncture than `3/8`. -/
theorem puncturePush_one_ne (y : ({d.centrePoint}ᶜ : Set S)) {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1)
    (hq' : ‖q‖ < 3 / 8) : (d.puncturePush (1, y) : S) ≠ d.coord.symm q := fun h => by
  have ht : q ∈ d.coord.target := d.coord_target.symm ▸ hq
  replace h : d.pushPoint 1 y = d.coord.symm q := h
  by_cases hy : (y : S) ∈ d.coord.source
  · rw [d.pushPoint_of_mem 1 hy] at h
    have e := d.injOn_coord_symm
      (DiscEmbeddings.radialPush_mem (by simp) (d.coord_mem_ball hy)) hq h
    rw [← e, Canon.norm_radialPush zero_le_one (d.coord_ne_zero hy y.2)] at hq'
    exact (Canon.lt_pushRadius_one (norm_pos_iff.2 (d.coord_ne_zero hy y.2))).not_gt hq'
  · rw [d.pushPoint_of_notMem 1 hy] at h
    exact hy (h ▸ d.coord.map_target ht)

/-- A stage of the push carries nothing from outside the segment between the puncture and a point
to that point. -/
theorem puncturePush_ne (t : I) (y : ({d.centrePoint}ᶜ : Set S)) {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1)
    (hy : ∀ μ ∈ Ioc (0 : ℝ) 1, (y : S) ≠ d.coord.symm ((μ : ℂ) * q)) :
    (d.puncturePush (t, y) : S) ≠ d.coord.symm q := fun h => by
  replace h : d.pushPoint t y = d.coord.symm q := h
  by_cases hs : (y : S) ∈ d.coord.source
  · rw [d.pushPoint_of_mem t hs] at h
    have e := d.injOn_coord_symm (DiscEmbeddings.radialPush_mem t.2 (d.coord_mem_ball hs)) hq h
    have hn := norm_pos_iff.2 (d.coord_ne_zero hs y.2)
    have hp := Canon.pushRadius_pos t.2.1 hn
    have hle : ‖d.coord y‖ ≤ Canon.pushRadius t ‖d.coord y‖ :=
      le_add_of_nonneg_right (mul_nonneg t.2.1 (le_max_left _ _))
    refine hy (‖d.coord y‖ / Canon.pushRadius t ‖d.coord y‖)
      ⟨div_pos hn hp, (div_le_one hp).2 hle⟩ ?_
    rw [← e, Canon.radialPush, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ hp.ne',
      div_self hn.ne', Complex.ofReal_one, one_mul, d.coord.left_inv hs]
  · rw [d.pushPoint_of_notMem t hs] at h
    exact hy 1 ⟨one_pos, le_rfl⟩ (by simpa using h)

/-- A joint with the disc attached along the collar and a map isotopic to the identity along the
axis is joined to the marked interval through tidy joints. -/
theorem exists_tidyPath (J : Joint (punctured d))
    (hJ : ∀ z, (J.disc.1 (0, z) : S) = d.coord.symm (attachedCoord (spreadDisc z)))
    (G : C(I × ({d.centrePoint}ᶜ : Set S), ({d.centrePoint}ᶜ : Set S)))
    (hG₀ : ∀ x, G (0, x) = J.map x) (hG₁ : ∀ x, G (1, x) = x)
    (hemb : ∀ t, IsOpenEmbedding fun x => G (t, x))
    (hpos : ∀ (t : I) {h : ℂ → ({d.centrePoint}ᶜ : Set S)} {p : ℂ},
      (punctured d).IsPositiveAt h p → (punctured d).IsPositiveAt (fun z => G (t, h z)) p)
    (hax : ∀ t, IsAxisMap d fun x => G (t, x))
    (hback : ∀ t (z : PlaneDisc), (z : ℂ).im = 0 →
      (d.coord (G (t, J.disc.1 (0, z)))).re ≤ (d.coord (J.disc.1 (0, z))).re)
    (hshadow : ∀ x z, ∀ μ ∈ Ioc (0 : ℝ) 1,
      (J.map x : S) ≠ d.coord.symm ((μ : ℂ) * attachedCoord (spreadDisc z))) :
    ∃ Γ : Path J (Joint.ofMarked d.punctureInterval), ∀ t, IsTidy d (Γ t) := by
  have hD : J.disc = familyDisc d 0 := DiscEmbeddings.ext fun i z => by
    obtain rfl := Fin.eq_zero i
    exact Subtype.ext ((hJ z).trans (by rw [familyDisc_apply, pathCoord_zero]))
  let g : I → C(({d.centrePoint}ᶜ : Set S), ({d.centrePoint}ᶜ : Set S)) := fun t =>
    G.comp ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _))
  have hg : Continuous fun q : I × ({d.centrePoint}ᶜ : Set S) => g q.1 q.2 := G.continuous
  have hfar : ∀ (s : I) (y) z, d.puncturePush (1, y) ≠ (familyDisc d s).1 (0, z) := fun s y z h =>
    puncturePush_one_ne d y (pathCoord_mem s _).1 (norm_pathCoord_lt s _)
      ((congrArg Subtype.val h).trans (familyDisc_apply d s z))
  have hnear : ∀ (t : I) x z, d.puncturePush (t, g 0 x) ≠ (familyDisc d 0).1 (0, z) :=
    fun t x z h => by
      refine puncturePush_ne d t (g 0 x) (pathCoord_mem 0 _).1 (fun μ hμ e => ?_)
        ((congrArg Subtype.val h).trans (familyDisc_apply d 0 z))
      rw [pathCoord_zero] at e
      exact hshadow x z μ hμ ((congrArg Subtype.val (hG₀ x).symm).trans e)
  let P₁ := fun t => pushedJoint d t (familyDisc d 0) (g 0) (hemb 0) (hpos 0) (hnear t)
  let P₂ := fun s => pushedJoint d 1 (familyDisc d 0) (g s) (hemb s) (hpos s)
    fun x z => hfar 0 _ z
  let P₃ := fun s => pushedJoint d 1 (familyDisc d s) (g 1) (hemb 1) (hpos 1)
    fun x z => hfar s _ z
  let γ₁ : Path J (P₁ 1) :=
    { toFun := P₁
      continuous_toFun := continuous_pushedJoint d (t := fun t => t)
        (D := fun _ => familyDisc d 0) (g := fun _ => g 0) continuous_id continuous_const
        (hg.comp ((continuous_const (y := (0 : I))).prodMk continuous_snd)) _ _ _
      source' := Joint.ext (fun z => congrArg (fun e => e.1 (0, z)) hD.symm)
        fun x => (d.puncturePush_zero _).trans (hG₀ x)
      target' := rfl }
  let γ₂ : Path (P₁ 1) (P₂ 1) :=
    { toFun := P₂
      continuous_toFun := continuous_pushedJoint d (t := fun _ => 1)
        (D := fun _ => familyDisc d 0) (g := g) continuous_const continuous_const hg _ _ _
      source' := rfl
      target' := rfl }
  let γ₃ : Path (P₂ 1) (Joint.ofMarked d.punctureInterval) :=
    { toFun := P₃
      continuous_toFun := continuous_pushedJoint d (t := fun _ => 1)
        (D := familyDisc d) (g := fun _ => g 1) continuous_const (continuous_familyDisc d)
        (hg.comp ((continuous_const (y := (1 : I))).prodMk continuous_snd)) _ _ _
      source' := rfl
      target' := Joint.ext (fun z => Subtype.ext (by
        change ((familyDisc d 1).1 (0, z) : S) = (d.punctureInterval.disc.1 (0, z) : S)
        rw [familyDisc_apply, pathCoord_one, d.punctureInterval_disc, markedCoord,
          squeeze_spreadDisc]))
        fun x => congrArg (fun y => d.puncturePush (1, y)) (hG₁ x) }
  have tidy : ∀ t s : I, IsAxisMap d fun x => d.puncturePush (t, G (s, x)) := fun t s =>
    (isAxisMap_puncturePush d t).comp d (hax s)
  have back : ∀ (t s : I) (z : PlaneDisc), (z : ℂ).im = 0 →
      (d.coord (d.puncturePush (t, G (s, (familyDisc d 0).1 (0, z))))).re ≤
        (d.coord ((familyDisc d 0).1 (0, z))).re := fun t s z hz => by
    refine (re_puncturePush_le d t (hax s _ ((isAxisDisc_familyDisc d 0) z hz).1).1).trans ?_
    rw [← hD]
    exact hback s z hz
  refine ⟨γ₁.trans (γ₂.trans γ₃), fun t => ?_⟩
  refine Canon.forall_path_trans (Q := IsTidy d) γ₁ _ (fun s => ?_)
    (fun s => Canon.forall_path_trans (Q := IsTidy d) γ₂ γ₃ (fun r => ?_) (fun r => ?_) s) t
  · exact ⟨isAxisDisc_familyDisc d 0, tidy s 0, back s 0⟩
  · exact ⟨isAxisDisc_familyDisc d 0, tidy 1 r, back 1 r⟩
  · refine ⟨isAxisDisc_familyDisc d r, tidy 1 1, fun z hz => ?_⟩
    change (d.coord (d.puncturePush (1, G (1, (familyDisc d r).1 (0, z))))).re ≤
      (d.coord ((familyDisc d r).1 (0, z))).re
    rw [hG₁]
    exact re_puncturePush_le d 1 ((isAxisDisc_familyDisc d r) z hz).1

end FactorizationHomology.Bridge.Puncture

end
