/-
Joints along the axis of a puncture, and the marked interval there.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Rotation
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Joint
import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSlide

/-!
# Tidy joints beside a puncture

A disc beside a puncture is on the axis when its real diameter runs along the axis towards the
puncture, a map of the punctured surface keeps the axis when it moves the axis into itself without
changing its order, and a joint is tidy when its disc and map are so and the map moves the diameter
of the disc away from the puncture.
For a tidy joint the two halves of the disc, and the disc with its image, are axial pairs.  The
marked interval of the puncture is tidy, its motion runs through axial pairs, and its loop beside
its own disc is the loop of a separated pair.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.IsAxisDisc`, `IsAxisMap`, `IsTidy`: the conditions.

## Main results

* `FactorizationHomology.Bridge.Puncture.isAxial_motion`: the motion of the marked interval.
* `FactorizationHomology.Bridge.Puncture.relabel_punctureLoop`: its loop is a turn loop.
-/

open Set Metric Topology
open Canon (SurfaceOrientation DiscEmbeddings DiscConfiguration PlaneDisc planeDiscCentre)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1)

/-- The real diameter of the disc runs along the axis towards the puncture. -/
def IsAxisDisc (D : DiscEmbeddings (punctured d) 1) : Prop :=
  ∀ z : PlaneDisc, (z : ℂ).im = 0 → OnAxis d (D.1 (0, z)) ∧ ∀ w : PlaneDisc, (w : ℂ).im = 0 →
    (z : ℂ).re ≤ (w : ℂ).re → (d.coord (D.1 (0, z))).re ≤ (d.coord (D.1 (0, w))).re

/-- The map moves the axis into itself and keeps its order. -/
def IsAxisMap (f : ({d.centrePoint}ᶜ : Set S) → ({d.centrePoint}ᶜ : Set S)) : Prop :=
  ∀ x, OnAxis d x → OnAxis d (f x) ∧
    ∀ y, OnAxis d y → (d.coord x).re ≤ (d.coord y).re → (d.coord (f x)).re ≤ (d.coord (f y)).re

/-- The disc of the joint is on the axis and its map keeps the axis and moves the diameter of the
disc away from the puncture. -/
def IsTidy (J : Joint (punctured d)) : Prop :=
  IsAxisDisc d J.disc ∧ IsAxisMap d J.map ∧ ∀ z : PlaneDisc, (z : ℂ).im = 0 →
    (d.coord (J.map (J.disc.1 (0, z)))).re ≤ (d.coord (J.disc.1 (0, z))).re

omit [T2Space S] in
theorem isAxisMap_id : IsAxisMap d id := fun _ hx => ⟨hx, fun _ _ h => h⟩

omit [T2Space S] in
theorem IsAxisMap.comp {f g : ({d.centrePoint}ᶜ : Set S) → ({d.centrePoint}ᶜ : Set S)}
    (hf : IsAxisMap d f) (hg : IsAxisMap d g) : IsAxisMap d (f ∘ g) := fun x hx => by
  obtain ⟨hgx, hmono⟩ := hg x hx
  exact ⟨(hf _ hgx).1, fun y hy h => (hf _ hgx).2 _ (hg y hy).1 (hmono y hy h)⟩

/-- A pair cut out of a disc on the axis along its real diameter, the first disc moved along the
axis, is axial. -/
theorem isAxial_of_halves {D : DiscEmbeddings (punctured d) 1} (hD : IsAxisDisc d D)
    {f : ({d.centrePoint}ᶜ : Set S) → ({d.centrePoint}ᶜ : Set S)} (hf : IsAxisMap d f)
    {e : DiscEmbeddings (punctured d) 2} (u : Fin 2 → PlaneDisc → PlaneDisc)
    (hu : ∀ i (z : PlaneDisc), (z : ℂ).im = 0 → (u i z : ℂ).im = 0)
    (hu' : ∀ i (z : PlaneDisc), (z : ℂ).im = 0 → 0 ≤ (z : ℂ).re →
      (u i planeDiscCentre : ℂ).re ≤ (u i z : ℂ).re)
    (hu₀ : (u 0 planeDiscCentre : ℂ).re ≤ (u 1 planeDiscCentre : ℂ).re)
    (hle : (d.coord (f (D.1 (0, u 0 planeDiscCentre)))).re ≤
      (d.coord (D.1 (0, u 0 planeDiscCentre))).re)
    (h₀ : ∀ z, e.1 (0, z) = f (D.1 (0, u 0 z))) (h₁ : ∀ z, e.1 (1, z) = D.1 (0, u 1 z)) :
    IsAxial d e := by
  have hc : (planeDiscCentre : ℂ).im = 0 := by simp [planeDiscCentre]
  have hax : ∀ i (z : PlaneDisc), (z : ℂ).im = 0 → OnAxis d (D.1 (0, u i z)) := fun i z hz =>
    (hD _ (hu i z hz)).1
  refine ⟨Fin.forall_fin_two.2 ⟨fun z hz hz' => ?_, fun z hz hz' => ?_⟩, ?_⟩
  · rw [DiscEmbeddings.centres, h₀, h₀]
    exact ⟨(hf _ (hax 0 z hz)).1, (hf _ (hax 0 _ hc)).2 _ (hax 0 z hz)
      ((hD _ (hu 0 _ hc)).2 _ (hu 0 z hz) (hu' 0 z hz hz'))⟩
  · rw [DiscEmbeddings.centres, h₁, h₁]
    exact ⟨hax 1 z hz, (hD _ (hu 1 _ hc)).2 _ (hu 1 z hz) (hu' 1 z hz hz')⟩
  · rw [DiscEmbeddings.centres, DiscEmbeddings.centres, h₀, h₁]
    exact hle.trans ((hD _ (hu 0 _ hc)).2 _ (hu 1 _ hc) hu₀)

omit [T2Space S] in
/-- A pair exchanged. -/
theorem relabel_swapFirst_apply {M : Type*} [TopologicalSpace M] {o' : SurfaceOrientation M}
    (e : DiscEmbeddings o' 2) (i : Fin 2) (z : PlaneDisc) :
    ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp e).1 (i, z) =
      e.1 (Canon.swapFirst 0 i, z) :=
  congrArg e.1 (Prod.ext rfl (Subtype.ext
    (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel])))

/-- The two halves of a disc on the axis are an axial pair. -/
theorem isAxial_pair {D : DiscEmbeddings (punctured d) 1} (hD : IsAxisDisc d D) :
    IsAxial d ((DiscConfiguration.pair 0).precomp D) :=
  isAxial_of_halves d hD (isAxisMap_id d) (fun i z => ((DiscConfiguration.pair 0).toFun (i, z)).2)
    (fun i z hz => by fin_cases i <;> simp [DiscConfiguration.toFun, DiscConfiguration.pair, hz])
    (fun i z _ hz => by
      fin_cases i <;>
        simp [DiscConfiguration.toFun, DiscConfiguration.pair, planeDiscCentre, hz])
    (by norm_num [DiscConfiguration.toFun, DiscConfiguration.pair, planeDiscCentre]) le_rfl
    (fun _ => rfl) fun _ => rfl

/-- The disc of a tidy joint with its image, exchanged, is an axial pair. -/
theorem isAxial_join {J : Joint (punctured d)} (hJ : IsTidy d J) :
    IsAxial d ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
      (J.joinEmbedding J.disc)) := by
  refine isAxial_of_halves d hJ.1 hJ.2.1 (fun _ z => z) (fun _ _ hz => hz)
    (fun _ z _ hz => by simpa [planeDiscCentre] using hz) le_rfl
    (hJ.2.2 _ (by simp [planeDiscCentre]))
    (fun z => (relabel_swapFirst_apply _ 0 z).trans rfl)
    fun z => (relabel_swapFirst_apply _ 1 z).trans rfl

/-- Each stage of the radial push keeps the axis. -/
theorem isAxisMap_puncturePush (t : I) : IsAxisMap d fun x => d.puncturePush (t, x) := by
  have key : ∀ x, OnAxis d x → OnAxis d (d.puncturePush (t, x)) ∧
      (d.coord (d.puncturePush (t, x))).re = -Canon.pushRadius t (-(d.coord x).re) := by
    rintro x ⟨hs, hi, hr⟩
    have hn : ‖d.coord x‖ = -(d.coord x).re := by
      rw [← Complex.abs_re_eq_norm.2 hi, abs_of_neg hr]
    have hm := DiscEmbeddings.radialPush_mem t.2 (d.coord_mem_ball hs)
    have hv : (d.puncturePush (t, x) : S) = d.coord.symm (Canon.radialPush t (d.coord x)) :=
      d.pushPoint_of_mem t hs
    have hc : d.coord (d.puncturePush (t, x)) = Canon.radialPush t (d.coord x) :=
      (congrArg d.coord hv).trans (d.coord.right_inv (d.coord_target.symm ▸ hm))
    have hre : (d.coord (d.puncturePush (t, x))).re = -Canon.pushRadius t (-(d.coord x).re) := by
      rw [hc, Canon.radialPush, Complex.re_ofReal_mul, hn, div_neg, neg_mul,
        div_mul_cancel₀ _ hr.ne]
    refine ⟨⟨hv ▸ d.coord.map_target (d.coord_target.symm ▸ hm), ?_, ?_⟩, hre⟩
    · rw [hc, Canon.radialPush, Complex.im_ofReal_mul, hi, mul_zero]
    · rw [hre]
      exact neg_neg_of_pos (Canon.pushRadius_pos t.2.1 (neg_pos.2 hr))
  intro x hx
  refine ⟨(key x hx).1, fun y hy h => ?_⟩
  rw [(key x hx).2, (key y hy).2]
  exact neg_le_neg ((Canon.strictMono_pushRadius t.2.1 t.2.2).monotone (neg_le_neg h))

/-- Each stage of the radial push moves the axis away from the puncture. -/
theorem re_puncturePush_le (t : I) {x : ({d.centrePoint}ᶜ : Set S)} (hx : OnAxis d x) :
    (d.coord (d.puncturePush (t, x))).re ≤ (d.coord x).re := by
  obtain ⟨hs, hi, hr⟩ := hx
  have hm := DiscEmbeddings.radialPush_mem t.2 (d.coord_mem_ball hs)
  rw [show (d.puncturePush (t, x) : S) = d.coord.symm (Canon.radialPush t (d.coord x)) from
      d.pushPoint_of_mem t hs, d.coord.right_inv (d.coord_target.symm ▸ hm), Canon.radialPush,
    Complex.re_ofReal_mul]
  refine mul_le_of_one_le_left hr.le ?_
  rw [one_le_div (norm_pos_iff.2 (d.coord_ne_zero hs x.2))]
  exact le_add_of_nonneg_right (mul_nonneg t.2.1 (le_max_left _ _))

/-- The marked disc of the puncture in the coordinates. -/
theorem coord_punctureDisc (z : PlaneDisc) :
    (d.punctureInterval.disc.1 (0, z) : S) ∈ d.coord.source ∧
      d.coord (d.punctureInterval.disc.1 (0, z)) = -(1 / 4) + 1 / 8 * (z : ℂ) := by
  have hm : -(1 / 4) + 1 / 8 * (z : ℂ) ∈ d.coord.target := by
    simpa [DiscEmbeddings.coord_target] using (Canon.orbitPoint_mem norm_one z.2).1
  rw [d.punctureInterval_disc]
  exact ⟨d.coord.map_target hm, d.coord.right_inv hm⟩

/-- The marked interval of the puncture is a tidy joint. -/
theorem isTidy_ofMarked : IsTidy d (Joint.ofMarked d.punctureInterval) := by
  have hD : IsAxisDisc d d.punctureInterval.disc := fun z hz => ?_
  · exact ⟨hD, isAxisMap_puncturePush d 1, fun z hz => re_puncturePush_le d 1 (hD z hz).1⟩
  obtain ⟨hs, hc⟩ := coord_punctureDisc d z
  refine ⟨⟨hs, ?_, ?_⟩, fun w _ h => ?_⟩
  · rw [hc]
    simp [hz]
  · rw [hc]
    have := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 z.2)
    simp
    linarith [(abs_lt.1 this).2]
  · rw [hc, (coord_punctureDisc d w).2]
    simp
    linarith

/-- The motion of the marked interval runs through axial pairs. -/
theorem isAxial_motion (t : I) : IsAxial d (d.punctureInterval.motion t) := by
  have hD : IsAxisDisc d d.punctureInterval.disc := (isTidy_ofMarked d).1
  refine Canon.forall_path_trans (Q := IsAxial d)
    (d.punctureInterval.halfPushPath _) _ (fun s => ?_) (fun s => ?_) t
  · refine isAxial_of_halves d hD (isAxisMap_puncturePush d s)
      (fun i z => ((DiscConfiguration.pair 0).toFun (i, z)).2) (fun i z hz => ?_)
      (fun i z _ hz => ?_) ?_ (re_puncturePush_le d s (hD _ ?_).1) (fun z => rfl)
      fun z => d.punctureInterval.pushBy_zero _
    · fin_cases i <;> simp [DiscConfiguration.toFun, DiscConfiguration.pair, hz]
    · fin_cases i <;>
        simp [DiscConfiguration.toFun, DiscConfiguration.pair, planeDiscCentre, hz]
    · norm_num [DiscConfiguration.toFun, DiscConfiguration.pair, planeDiscCentre]
    · simp [DiscConfiguration.toFun, DiscConfiguration.pair, planeDiscCentre]
  · refine isAxial_of_halves d hD (isAxisMap_puncturePush d 1)
      (fun i z => (((Canon.MarkedInterval.growHalves 0).config s).toFun (i, z)).2)
      (fun i z hz => ?_) (fun i z _ hz => ?_) ?_ (re_puncturePush_le d 1 (hD _ ?_).1)
      (fun z => ?_) fun z => ?_
    · fin_cases i <;> simp [DiscConfiguration.toFun, Canon.MarkedInterval.growHalves, hz]
    · have := s.2.1
      fin_cases i <;>
        simp [DiscConfiguration.toFun, Canon.MarkedInterval.growHalves, planeDiscCentre] <;>
        positivity
    · have := s.2.2
      simp [DiscConfiguration.toFun, Canon.MarkedInterval.growHalves, planeDiscCentre]
      linarith
    · simp [DiscConfiguration.toFun, Canon.MarkedInterval.growHalves, planeDiscCentre]
    · exact (relabel_swapFirst_apply
        (d.punctureInterval.join 1 (d.punctureInterval.join 0
          ((DiscConfiguration.drop 0).precomp d.punctureInterval.disc)))
        0 (((Canon.MarkedInterval.growHalves 0).config s).toFun (0, z)).2).trans rfl
    · exact (relabel_swapFirst_apply
        (d.punctureInterval.join 1 (d.punctureInterval.join 0
          ((DiscConfiguration.drop 0).precomp d.punctureInterval.disc)))
        1 (((Canon.MarkedInterval.growHalves 0).config s).toFun (1, z)).2).trans rfl

/-- The disc of the marked interval with its push, exchanged, is separated. -/
theorem isSeparated_join : IsSeparated d ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
    (d.punctureInterval.join 1 d.punctureInterval.disc)) := by
  intro z w
  obtain ⟨hs, hc⟩ := coord_punctureDisc d z
  obtain ⟨hs', hc'⟩ := coord_punctureDisc d w
  have hm := DiscEmbeddings.radialPush_mem (t := 1) (by simp) (d.coord_mem_ball hs)
  have h0 : ((d.punctureInterval.push (d.punctureInterval.disc.1 (0, z))) : S) =
      d.coord.symm (Canon.radialPush 1 (d.coord (d.punctureInterval.disc.1 (0, z)))) :=
    d.pushPoint_of_mem 1 hs
  have hne : d.coord (d.punctureInterval.disc.1 (0, z)) ≠ 0 :=
    d.coord_ne_zero hs (d.punctureInterval.disc.1 (0, z)).2
  rw [relabel_swapFirst_apply, relabel_swapFirst_apply]
  change (d.punctureInterval.push (d.punctureInterval.disc.1 (0, z)) : S) ∈ d.coord.source ∧
    (d.punctureInterval.disc.1 (0, w) : S) ∈ d.coord.source ∧
    ‖d.coord (d.punctureInterval.disc.1 (0, w))‖ <
      ‖d.coord (d.punctureInterval.push (d.punctureInterval.disc.1 (0, z)) : S)‖
  rw [h0]
  refine ⟨d.coord.map_target (d.coord_target.symm ▸ hm), hs', ?_⟩
  rw [d.coord.right_inv (d.coord_target.symm ▸ hm), hc', Canon.norm_radialPush zero_le_one hne]
  have hb := (Canon.norm_orbitPoint_bounds norm_one w.2).2
  rw [mul_one] at hb
  exact hb.trans (Canon.lt_pushRadius_one (norm_pos_iff.2 hne))

/-- The loop of the marked disc beside itself, exchanged, turns the nearer disc round. -/
theorem relabel_punctureLoop (t : I) :
    (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        (d.punctureLoop d.punctureInterval.disc t) =
      turnLoop d _ (isSeparated_join d) t := by
  refine DiscEmbeddings.ext
    (Fin.forall_fin_two.2 ⟨fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩)
  · change _ = d.coord.symm (turnMap d _ (loopFactor t) 0 z)
    rw [turnMap_zero, d.coord.left_inv ((isSeparated_join d).mem_source d 0 z),
      relabel_swapFirst_apply, relabel_swapFirst_apply]
    rfl
  · change _ = d.coord.symm (turnMap d _ (loopFactor t) 1 z)
    rw [turnMap_one, relabel_swapFirst_apply, relabel_swapFirst_apply]
    have hc := (coord_punctureDisc d (turnDisc (loopFactor t)⁻¹ z)).2
    refine congrArg d.coord.symm ?_
    have hv : ((turnDisc (loopFactor t)⁻¹ z : PlaneDisc) : ℂ) =
        ((loopFactor t)⁻¹ : Circle) * (z : ℂ) := rfl
    refine Eq.trans ?_ (congrArg ((loopFactor t : ℂ) * ·) hc).symm
    rw [hv, mul_add, mul_left_comm _ (1 / 8 : ℂ), ← mul_assoc (loopFactor t : ℂ),
      ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul, loopFactor, Circle.coe_exp]
    simp [mul_comm]

end FactorizationHomology.Bridge.Puncture

end
