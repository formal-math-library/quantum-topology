/-
Shadows and discs carried across a finger.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscPush
import Canon.Lemmas.FloerAnalysis.LINK.Moves.FingerModel
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Analysis.Complex.Circle

/-!
# Shadows and discs across a finger

A surface lies in a space as the middle of a box, and the box meets one set in the vertical axis
and a second one, equal to the first outside the box, in the bent line.  The map of the model
carries avoiding homotopies in the closed lower side from the first set to the second.  The paths
on the surface are pushed off the disc of the box, except for a last radius, and then along it
past the new circle.

## Main definitions and results

* `FloerAnalysis.Link.Finger.IsBox`: such a box.
* `FloerAnalysis.Link.Finger.IsBox.exists_transfer`: shadows are carried.
* `FloerAnalysis.Link.Finger.IsBox.exists_disc`, `FloerAnalysis.Link.Finger.IsBox.exists_cap`:
  old discs are carried and the new circle bounds a cap.
* `FloerAnalysis.Link.Finger.IsBox.short_arc`: the shadow of the short arc.
-/

noncomputable section

open Set Function Metric Topology
open FloerAnalysis.BP

namespace Manifold

/-- The implant of a continuous family of maps, each the identity off an open set with closed
compact hull in the domain of the parametrisation, is continuous in both variables. -/
theorem continuousOn_implantOn {P E M : Type*} [TopologicalSpace P] [TopologicalSpace E]
    [TopologicalSpace M] [T2Space M] [Nonempty E] {q : E → M} {W C O : Set E} {I : Set P}
    {h : P × E → E} (hI : IsClosed I) (hq : ContinuousOn q W) (hinj : InjOn q W) (hC : IsCompact C)
    (hCW : C ⊆ W) (hOC : O ⊆ C) (hqO : IsOpen (q '' O)) (hh : Continuous h)
    (hW : ∀ t ∈ I, MapsTo (fun z => h (t, z)) W W) (hid : ∀ t ∈ I, ∀ z ∉ O, h (t, z) = z) :
    ContinuousOn (fun a : P × M => implantOn q W (fun z => h (a.1, z)) a.2) (I ×ˢ univ) := by
  have hK : IsClosed (q '' C) := (hC.image_of_continuousOn (hq.mono hCW)).isClosed
  refine ContinuousOn.mono (s := I ×ˢ (q '' C) ∪ I ×ˢ (q '' O)ᶜ) ?_ fun a ha => ?_
  · refine ContinuousOn.union_of_isClosed ?_ ?_ (hI.prod hK) (hI.prod hqO.isClosed_compl)
    · have hinv : ContinuousOn (fun a : P × M => (a.1, invFunOn q C a.2)) (I ×ˢ (q '' C)) :=
        continuous_fst.continuousOn.prodMk ((Jordan.continuousOn_invFunOn hC (hq.mono hCW)
          (hinj.mono hCW)).comp continuous_snd.continuousOn fun a ha => ha.2)
      refine (hq.comp (hh.comp_continuousOn hinv) fun a ha => ?_).congr fun a ha => ?_
      · exact hW a.1 ha.1 (hCW (invFunOn_mem (by obtain ⟨z, hz, hza⟩ := ha.2; exact ⟨z, hz, hza⟩)))
      · obtain ⟨z, hz, hza⟩ := ha.2
        show implantOn q W _ a.2 = q (h (a.1, invFunOn q C a.2))
        rw [← hza, implantOn_apply hinj _ (hCW hz), (hinj.mono hCW).leftInvOn_invFunOn hz]
    · exact continuous_snd.continuousOn.congr fun a ha =>
        implantOn_of_notMem_image hinj (fun z hz => hid a.1 ha.1 z hz) ha.2
  · by_cases hm : a.2 ∈ q '' C
    · exact .inl ⟨ha.1, hm⟩
    · exact .inr ⟨ha.1, fun h => hm (image_mono hOC h)⟩

end Manifold

namespace FloerAnalysis.Link.Finger

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- The map `q` parametrises a box about the disc `ψ` of the surface `c`: below and on the middle
plane it is in `A`, the set `B` meets it in the axis and `B'`, equal to `B` outside, in the bent
line.  Horizontally it is the disc in the squeezed coordinate `h`. -/
structure IsBox (c : S → M) (A B B' : Set M) (ψ : ℂ → S) (R : ℝ) (h : ℂ → ℂ)
    (q : ℂ × ℝ → M) : Prop where
  two_lt : 2 < R
  squeeze_continuous : Continuous h
  squeeze_injective : Injective h
  squeeze_eq : ∀ z, ‖z‖ ≤ 2 → h z = z
  norm_squeeze : ∀ z, ‖z‖ ≤ 61 → ‖h z‖ < R
  squeeze_ray : ∀ z, ∃ a : ℝ, 0 < a ∧ h z = a • z
  continuous : Continuous c
  injective : Injective c
  mem : ∀ x, c x ∈ A
  disc_continuousOn : ContinuousOn ψ (closedBall 0 R)
  disc_injOn : InjOn ψ (closedBall 0 R)
  disc_isOpen : IsOpen (ψ '' ball 0 R)
  squeeze_isOpen : IsOpen ((ψ ∘ h) '' ball 0 55)
  box_continuousOn : ContinuousOn q (ball 0 61)
  box_injOn : InjOn q (ball 0 61)
  box_isOpen : IsOpen (q '' ball 0 55)
  box_zero : ∀ z, ‖z‖ < 61 → q (z, 0) = c (ψ (h z))
  box_range : ∀ p ∈ ball (0 : ℂ × ℝ) 61, q p ∈ range c → p.2 = 0
  box_side : ∀ p ∈ ball (0 : ℂ × ℝ) 61, q p ∈ A ↔ p.2 ≤ 0
  box_fst : ∀ p ∈ ball (0 : ℂ × ℝ) 61, q p ∈ B ↔ p.1 = 0
  box_snd : ∀ p ∈ ball (0 : ℂ × ℝ) 61, q p ∈ B' ↔ ∃ t, p = curve t
  outside : ∀ x ∉ q '' closedBall 0 50, x ∈ B' ↔ x ∈ B
  off_centre : ∀ w ∈ closedBall (0 : ℂ) R, w ≠ 0 → c (ψ w) ∉ B

namespace IsBox

variable {c : S → M} {A B B' : Set M} {ψ : ℂ → S} {R : ℝ} {h : ℂ → ℂ} {q : ℂ × ℝ → M}

omit [TopologicalSpace S] [TopologicalSpace M] in
private theorem mem_box {z : ℂ} (hz : ‖z‖ < 61) : ((z, 0) : ℂ × ℝ) ∈ ball (0 : ℂ × ℝ) 61 := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  simpa using hz

omit [TopologicalSpace S] [TopologicalSpace M] in
private theorem closedBall_subset_box : closedBall (0 : ℂ × ℝ) 50 ⊆ ball (0 : ℂ × ℝ) 61 :=
  closedBall_subset_ball (by norm_num)

/-- The map of the box into itself dented by `s`. -/
abbrev dented (q : ℂ × ℝ → M) (s : ℝ) : M → M :=
  Manifold.implantOn q (ball (0 : ℂ × ℝ) 61) (dent s)

/-- The dented map in the box. -/
theorem dented_apply (hb : IsBox c A B B' ψ R h q) (s : ℝ) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ × ℝ) 61) : dented q s (q p) = q (dent s p) :=
  Manifold.implantOn_apply hb.box_injOn _ hp

/-- The dented map outside the box. -/
theorem dented_of_notMem (hb : IsBox c A B B' ψ R h q) (s : ℝ) {x : M}
    (hx : x ∉ q '' closedBall 0 50) : dented q s x = x :=
  Manifold.implantOn_of_notMem_image hb.box_injOn (fun _ hp => dent_of_notMem hp s) hx

/-- The dented maps are continuous in both variables. -/
theorem continuousOn_dented [T2Space M] (hb : IsBox c A B B' ψ R h q) :
    ContinuousOn (fun a : ℝ × M => dented q a.1 a.2) (Icc 0 1 ×ˢ univ) :=
  Manifold.continuousOn_implantOn (C := closedBall 0 55) (O := ball 0 55) (h := fun a => dent a.1 a.2)
    isClosed_Icc hb.box_continuousOn hb.box_injOn (isCompact_closedBall _ _)
    (closedBall_subset_ball (by norm_num)) ball_subset_closedBall hb.box_isOpen continuous_dent
    (fun _ hs => dent_mapsTo hs)
    fun s _ z hz => dent_of_notMem (fun hz' => hz (closedBall_subset_ball (by norm_num) hz')) s

/-- The carrying map is continuous. -/
theorem continuous_dented [T2Space M] (hb : IsBox c A B B' ψ R h q) : Continuous (dented q 1) := by
  rw [← continuousOn_univ]
  exact hb.continuousOn_dented.comp (continuous_const.prodMk continuous_id).continuousOn
    fun x _ => ⟨right_mem_Icc.2 zero_le_one, mem_univ x⟩

/-- The dented maps keep the lower side. -/
theorem dented_mem (hb : IsBox c A B B' ψ R h q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : M}
    (hx : x ∈ A) : dented q s x ∈ A := by
  by_cases hm : x ∈ q '' ball (0 : ℂ × ℝ) 61
  · obtain ⟨p, hp, rfl⟩ := hm
    rw [hb.dented_apply s hp, hb.box_side _ (dent_mapsTo hs hp)]
    exact (dent_snd_le hs.1 p).trans ((hb.box_side p hp).1 hx)
  · rwa [show dented q s x = x from Manifold.implantOn_of_notMem _ hm]

/-- **The carrying map.**  A point of the lower side off `B` goes to one off `B'`. -/
theorem dented_notMem (hb : IsBox c A B B' ψ R h q) {x : M} (hxA : x ∈ A) (hxB : x ∉ B) :
    dented q 1 x ∉ B' := by
  by_cases hm : x ∈ q '' closedBall 0 50
  · obtain ⟨p, hp, rfl⟩ := hm
    have hpW := closedBall_subset_box hp
    have hp2 := (hb.box_side p hpW).1 hxA
    rw [hb.dented_apply 1 hpW, hb.box_snd _ (dent_mapsTo (right_mem_Icc.2 zero_le_one) hpW)]
    rintro ⟨t, ht⟩
    change carry p = curve t at ht
    have ht0 : height t ≤ 0 := by
      have h1 : (dent 1 p).2 ≤ p.2 := dent_snd_le zero_le_one p
      rw [show dent 1 p = curve t from ht] at h1
      exact h1.trans hp2
    rcases height_nonpos_iff.1 ht0 with h1 | h1
    · refine hxB ((hb.box_fst p hpW).2 ?_)
      have h2 : carry p = carry (0, height t) := by rw [ht, carry_axis ht0, param_height h1]
      rw [carry_injective h2]
    · exact carry_ne_curve hp2 h1 ht
  · rw [hb.dented_of_notMem 1 hm]
    exact fun hx => hxB ((hb.outside x hm).1 hx)

/-- The centre of the disc is on `B`. -/
theorem centre_mem (hb : IsBox c A B B' ψ R h q) : c (ψ 0) ∈ B := by
  have h1 := hb.box_zero 0 (by simp)
  rw [hb.squeeze_eq 0 (by simp)] at h1
  rw [← h1]
  exact (hb.box_fst _ (mem_box (by simp))).2 rfl

/-- A point of the surface off the open disc is outside the box. -/
theorem notMem_box (hb : IsBox c A B B' ψ R h q) {x : S} (hx : x ∉ ψ '' ball 0 R) :
    c x ∉ q '' ball (0 : ℂ × ℝ) 61 := by
  rintro ⟨⟨z, t⟩, hp, hpx⟩
  have h0 : t = 0 := hb.box_range (z, t) hp ⟨x, hpx.symm⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
  rw [h0, hb.box_zero z hp.1] at hpx
  exact hx ⟨h z, mem_ball_zero_iff.2 (hb.norm_squeeze z hp.1.le), hb.injective hpx⟩

/-- The horizontal push of the surface along the disc. -/
abbrev pushed (ψ : ℂ → S) (h : ℂ → ℂ) : S → S :=
  Manifold.implantOn (ψ ∘ h) (ball (0 : ℂ) 61) (push 0)

/-- A point of the squeezed disc is a point of the disc. -/
theorem injOn_squeezed (hb : IsBox c A B B' ψ R h q) : InjOn (ψ ∘ h) (ball (0 : ℂ) 61) :=
  fun z hz z' hz' he => hb.squeeze_injective (hb.disc_injOn
    (mem_closedBall_zero_iff.2 (hb.norm_squeeze z (mem_ball_zero_iff.1 hz).le).le)
    (mem_closedBall_zero_iff.2 (hb.norm_squeeze z' (mem_ball_zero_iff.1 hz').le).le) he)

/-- The push of the surface keeps the disc of radius sixty one. -/
theorem push_mapsTo : MapsTo (push 0) (ball (0 : ℂ) 61) (ball (0 : ℂ) 61) := fun z hz => by
  have h1 := dent_mapsTo (left_mem_Icc.2 zero_le_one) (mem_box (mem_ball_zero_iff.1 hz))
  rw [dent_of_snd_eq_zero, zero_mul, neg_zero, mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h1
  exact mem_ball_zero_iff.2 h1.1

/-- The dented map at level zero is the push. -/
theorem dented_zero (hb : IsBox c A B B' ψ R h q) (x : S) :
    dented q 0 (c x) = c (pushed ψ h x) := by
  by_cases hx : x ∈ (ψ ∘ h) '' ball (0 : ℂ) 61
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [pushed, Manifold.implantOn_apply hb.injOn_squeezed _ hz, comp_apply, comp_apply,
      ← hb.box_zero z (mem_ball_zero_iff.1 hz), hb.dented_apply 0 (mem_box (mem_ball_zero_iff.1 hz)),
      dent_of_snd_eq_zero, zero_mul, neg_zero,
      hb.box_zero _ (mem_ball_zero_iff.1 (push_mapsTo hz))]
  · rw [pushed, Manifold.implantOn_of_notMem _ hx]
    refine Manifold.implantOn_of_notMem _ ?_
    rintro ⟨⟨z, t⟩, hp, hpx⟩
    have h0 : t = 0 := hb.box_range (z, t) hp ⟨x, hpx.symm⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
    rw [h0, hb.box_zero z hp.1] at hpx
    exact hx ⟨z, mem_ball_zero_iff.2 hp.1, hb.injective hpx⟩

/-- The push of the surface is continuous. -/
theorem continuous_pushed [T2Space S] (hb : IsBox c A B B' ψ R h q) :
    Continuous (pushed ψ h) := by
  have h1 := Manifold.continuousOn_implantOn (P := Unit) (I := univ) (q := ψ ∘ h)
    (W := ball (0 : ℂ) 61) (C := closedBall 0 55) (O := ball 0 55) (h := fun a => push 0 a.2)
    isClosed_univ (hb.disc_continuousOn.comp hb.squeeze_continuous.continuousOn fun z hz =>
      mem_closedBall_zero_iff.2 (hb.norm_squeeze z (mem_ball_zero_iff.1 hz).le).le)
    hb.injOn_squeezed (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num))
    ball_subset_closedBall hb.squeeze_isOpen (by unfold push; fun_prop) (fun _ _ => push_mapsTo)
    fun _ _ z hz => ?_
  · rw [← continuousOn_univ]
    exact h1.comp (continuous_const.prodMk continuous_id (f := fun _ : S => ())).continuousOn
      fun x _ => ⟨mem_univ _, mem_univ x⟩
  · have h2 := dent_of_notMem (p := (z, 0)) (fun hz' => hz (mem_ball_zero_iff.2 (by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hz'
      linarith [hz'.1]))) 0
    rw [dent_of_snd_eq_zero, zero_mul, neg_zero] at h2
    exact (Prod.ext_iff.1 h2).1

/-- A point of the surface off the open disc, or on the radius towards one, is pushed off the
segment and the new circle, and the pushed point is joined to the dented one off `B'`. -/
theorem dented_ray (hb : IsBox c A B B' ψ R h q) {x : S}
    (hx : x ∉ ψ '' ball 0 R ∨ ∃ r ∈ Icc (0 : ℝ) R, x = ψ r) :
    pushed ψ h x ∉ ψ '' sphere (-(1 / 2) : ℂ) 1 ∧
      (x ≠ ψ 0 → c x ∉ B → ∀ s ∈ Icc (0 : ℝ) 1, dented q s (c x) ∉ B') := by
  have hR := hb.two_lt
  have hcircle : ∀ w : ℂ, w ∈ sphere (-(1 / 2) : ℂ) 1 → w ∈ ball (0 : ℂ) R ∧ w.re ≤ 1 / 2 := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have h1 := norm_le_norm_add_norm_sub' w (-(1 / 2) : ℂ)
    have h2 := (Complex.abs_re_le_norm (w - -(1 / 2))).trans_eq hw
    have h3 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
    simp [abs_le] at h2
    exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith [h2.2]⟩
  by_cases hin : x ∈ (ψ ∘ h) '' ball (0 : ℂ) 61
  · obtain ⟨z, hz, rfl⟩ := hin
    have hzR : h z ∈ ball (0 : ℂ) R :=
      mem_ball_zero_iff.2 (hb.norm_squeeze z (mem_ball_zero_iff.1 hz).le)
    rcases hx with hx | ⟨r, hr, hxr⟩
    · exact absurd ⟨h z, hzR, rfl⟩ hx
    have hhr : h z = (r : ℂ) := hb.disc_injOn (ball_subset_closedBall hzR)
      (mem_closedBall_zero_iff.2 (by simpa [abs_of_nonneg hr.1] using hr.2)) hxr
    obtain ⟨a, ha, hha⟩ := hb.squeeze_ray z
    have hzr : z = ((r / a : ℝ) : ℂ) := by
      rw [hhr, Complex.real_smul] at hha
      rw [Complex.ofReal_div, hha, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ha.ne')]
    set y := r / a with hy
    have hy0 : 0 ≤ y := div_nonneg hr.1 ha.le
    have hp : push 0 z = ((y + max 0 (min 1 (2 - y / 20)) : ℝ) : ℂ) := by
      simp [push, hzr, param_zero, offset_of_abs_le, abs_of_nonneg hy0]
    have hy1 : 1 ≤ y + max 0 (min 1 (2 - y / 20)) := by
      rcases le_or_gt y 20 with h1 | h1
      · rw [min_eq_left (by linarith), max_eq_right zero_le_one]; linarith
      · linarith [le_max_left (0 : ℝ) (min 1 (2 - y / 20))]
    refine ⟨?_, fun hne hxB s hs => ?_⟩
    · rw [pushed, Manifold.implantOn_apply hb.injOn_squeezed _ hz, comp_apply]
      rintro ⟨w, hw, hwz⟩
      obtain ⟨hwR, hre⟩ := hcircle w hw
      have h1 : w = h (push 0 z) := hb.disc_injOn (ball_subset_closedBall hwR)
        (mem_closedBall_zero_iff.2
          (hb.norm_squeeze _ (mem_ball_zero_iff.1 (push_mapsTo hz)).le).le) hwz
      have h2 : ‖w‖ ≤ 2 := by
        rw [mem_sphere, dist_eq_norm] at hw
        have h4 := norm_le_norm_add_norm_sub' w (-(1 / 2) : ℂ)
        have h3 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
        linarith
      have h3 : push 0 z = w := hb.squeeze_injective (h1.symm.trans (hb.squeeze_eq w h2).symm)
      rw [← h3, hp, Complex.ofReal_re] at hre
      linarith
    · have hz0 : z ≠ 0 := fun h0 => hne (by simp [h0, hb.squeeze_eq 0 (by simp)])
      have hW := mem_box (mem_ball_zero_iff.1 hz)
      rw [comp_apply, ← hb.box_zero z (mem_ball_zero_iff.1 hz), hb.dented_apply s hW,
        hb.box_snd _ (dent_mapsTo hs hW), dent_of_snd_eq_zero]
      rintro ⟨t, ht⟩
      refine segment_ne_curve hz0 ?_ hs ?_ ht
      · rintro ⟨v, hv, hvz⟩
        rw [hp] at hvz
        have := Complex.ofReal_injective hvz
        linarith [hv.2]
      · have h5 : -(s * depth (push 0 z)) = height t := (Prod.ext_iff.1 ht).2
        linarith [mul_nonneg hs.1 (depth_mem (push 0 z)).1]
  · have hout : c x ∉ q '' closedBall 0 50 := by
      rintro ⟨⟨z, t⟩, hp, hpx⟩
      have hp' := closedBall_subset_box hp
      have h0 : t = 0 := hb.box_range (z, t) hp' ⟨x, hpx.symm⟩
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp'
      rw [h0, hb.box_zero z hp'.1] at hpx
      exact hin ⟨z, mem_ball_zero_iff.2 hp'.1, hb.injective hpx⟩
    refine ⟨?_, fun _ hxB s _ => ?_⟩
    · rw [pushed, Manifold.implantOn_of_notMem _ hin]
      rintro ⟨w, hw, rfl⟩
      have h2 : ‖w‖ ≤ 2 := by
        rw [mem_sphere, dist_eq_norm] at hw
        have h4 := norm_le_norm_add_norm_sub' w (-(1 / 2) : ℂ)
        have h3 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
        linarith
      exact hin ⟨w, mem_ball_zero_iff.2 (by linarith), by simp [hb.squeeze_eq w h2]⟩
    · rw [hb.dented_of_notMem s hout]
      exact fun hx => hxB ((hb.outside _ hout).1 hx)

/-- **Shadows are carried.**  A path on the surface which is homotopic to an arc in the lower side
off `B` gives one, off the new circle too, which is homotopic to the carried arc off `B'`. -/
theorem exists_transfer [T2Space S] [T2Space M] (hb : IsBox c A B B' ψ R h q) {σ : ℝ → S}
    {γ : ℝ → M} {avoid : Set S} (hdis : Disjoint (ψ '' closedBall 0 R) avoid)
    (hσ : ContinuousOn σ (Icc 0 1)) (hav : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid)
    (hG : IsAvoidingHomotopic A B (c ∘ σ) γ) (h0 : σ 0 ∉ ψ '' ball 0 R)
    (h1 : σ 1 = ψ 0 ∨ σ 1 ∉ ψ '' ball 0 R) :
    ∃ σ' : ℝ → S, ContinuousOn σ' (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, σ' s ∉ avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1) ∧
      IsAvoidingHomotopic A B' (c ∘ σ') (dented q 1 ∘ γ) := by
  have hR : 0 < R := two_pos.trans hb.two_lt
  set χ : ℂ → S := fun w => ψ (-w) with hχdef
  have hneg : ∀ w : ℂ, w ∈ closedBall (0 : ℂ) R → -w ∈ closedBall (0 : ℂ) R := fun w hw => by
    simpa using hw
  have hχ : ContinuousOn χ (closedBall 0 R) :=
    hb.disc_continuousOn.comp continuous_neg.continuousOn hneg
  have hχi : InjOn χ (closedBall 0 R) := fun w hw w' hw' he =>
    neg_injective (hb.disc_injOn (hneg w hw) (hneg w' hw') he)
  have himg : χ '' ball 0 R = ψ '' ball 0 R := by
    rw [show χ = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg, neg_ball, neg_zero]
  have hχo : IsOpen (χ '' ball 0 R) := himg ▸ hb.disc_isOpen
  have hcB : ∀ w ∈ closedBall (0 : ℂ) R, w ≠ 0 → c (χ w) ∉ B := fun w hw hw0 =>
    hb.off_centre _ (hneg w hw) (neg_ne_zero.2 hw0)
  have hχ0 : χ 0 = ψ 0 := by simp [hχdef]
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ≠ χ 0 := fun s hs he =>
    hG.notMem hs (by rw [comp_apply, he, hχ0]; exact hb.centre_mem)
  have hne0 : σ 0 ≠ χ 0 := fun he => h0 (he ▸ hχ0 ▸ mem_image_of_mem ψ (mem_ball_self hR))
  -- off the open disc, except for a last radius
  obtain ⟨σ₁, hσ₁, hhom, hform⟩ : ∃ σ₁ : ℝ → S, ContinuousOn σ₁ (Icc 0 1) ∧
      IsAvoidingHomotopic A B (c ∘ σ₁) (c ∘ σ) ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ₁ s ∉ avoid ∧
        (σ₁ s ∉ ψ '' ball 0 R ∨ ∃ r ∈ Icc (0 : ℝ) R, σ₁ s = ψ r) := by
    have hrim : ∀ y ∈ χ '' sphere (0 : ℂ) R, y ∉ avoid ∧ y ∉ ψ '' ball 0 R := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨fun h' => disjoint_left.1 hdis ⟨-w, hneg w (sphere_subset_closedBall hw), rfl⟩ h',
        fun h' => ?_⟩
      rw [← himg] at h'
      obtain ⟨v, hv, hvw⟩ := h'
      have := hχi (ball_subset_closedBall hv) (sphere_subset_closedBall hw) hvw
      subst this
      exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hw)
    have houtside : ∀ y : S, y ∉ χ '' closedBall 0 R → y ∉ ψ '' ball 0 R := fun y hy h' =>
      hy (image_mono ball_subset_closedBall (himg.symm ▸ h'))
    rcases h1 with h1 | h1
    · have hne' : ∀ s ∈ Ico (0 : ℝ) 1, σ s ≠ χ 0 := fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact hne0
        · exact hne s ⟨hs0, hs.2⟩
      obtain ⟨σ₁, hc, -, hhom, m, hm, hA, hB⟩ := exists_push_into_centre hχ hχi hR hχo
        hb.continuous hb.mem hcB hσ (himg.symm ▸ h0) (h1.trans hχ0.symm) hne'
        fun s hs => hG.notMem hs
      refine ⟨σ₁, hc, hhom, fun s hs => ?_⟩
      rcases le_or_gt s m with hsm | hsm
      · rcases hA s ⟨hs.1, hsm⟩ with ⟨⟨u, hu, hus⟩, hout⟩ | h'
        · exact ⟨hus ▸ hav u hu, .inl (houtside _ hout)⟩
        · exact ⟨(hrim _ h').1, .inl (hrim _ h').2⟩
      · have hrm : R * (1 - s) / (1 - m) ∈ Icc (0 : ℝ) R := by
          refine ⟨div_nonneg (mul_nonneg hR.le (sub_nonneg.2 hs.2)) (by linarith [hm.2]), ?_⟩
          rw [div_le_iff₀ (by linarith [hm.2])]
          nlinarith
        have he : σ₁ s = ψ ((R * (1 - s) / (1 - m) : ℝ) : ℂ) := by
          rw [hB s ⟨hsm.le, hs.2⟩, hχdef]
          simp
        refine ⟨fun h' => disjoint_left.1 hdis ⟨_, mem_closedBall_zero_iff.2 ?_, he.symm⟩ h',
          .inr ⟨_, hrm, he⟩⟩
        rw [Complex.norm_real, Real.norm_of_nonneg hrm.1]
        exact hrm.2
    · have hne' : ∀ s ∈ Icc (0 : ℝ) 1, σ s ≠ χ 0 := fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact hne0
        rcases hs.2.eq_or_lt with rfl | hs1
        · exact fun he => h1 (he ▸ hχ0 ▸ mem_image_of_mem ψ (mem_ball_self hR))
        · exact hne s ⟨hs0, hs1⟩
      refine ⟨fun s => pushMap χ 0 R 1 (σ s), (continuousOn_pushMap hχ hχi hR hχo).comp
          (continuousOn_const.prodMk hσ) fun s hs => ⟨right_mem_Icc.2 zero_le_one, hne' s hs⟩,
        isAvoidingHomotopic_push hχ hχi hR hχo hb.continuous hb.mem hcB hσ (himg.symm ▸ h0)
          (himg.symm ▸ h1) hne' fun s hs => hG.notMem hs, fun s hs => ?_⟩
      dsimp only
      rcases pushMap_cases hχi hR (right_mem_Icc.2 zero_le_one) (hne' s hs) with
        ⟨hout, he⟩ | ⟨w, -, -, he, hsph⟩
      · rw [he]; exact ⟨hav s hs, .inl (houtside _ hout)⟩
      · rw [he]
        exact ⟨(hrim _ (mem_image_of_mem χ (hsph rfl))).1,
          .inl (hrim _ (mem_image_of_mem χ (hsph rfl))).2⟩
  have hcar : IsAvoidingHomotopic A B' (fun s => dented q 1 (c (σ₁ s))) (dented q 1 ∘ γ) :=
    (hhom.trans hG).map hb.continuous_dented.continuousOn
      (fun x hx => hb.dented_mem (right_mem_Icc.2 zero_le_one) hx) fun x hxA hxB =>
        hb.dented_notMem hxA hxB
  have hav' : ∀ s ∈ Icc (0 : ℝ) 1, pushed ψ h (σ₁ s) ∉ avoid := fun s hs h' => by
    by_cases hin : σ₁ s ∈ (ψ ∘ h) '' ball (0 : ℂ) 61
    · obtain ⟨z, hz, hzs⟩ := hin
      rw [← hzs, pushed, Manifold.implantOn_apply hb.injOn_squeezed _ hz] at h'
      exact disjoint_left.1 hdis ⟨h (push 0 z), mem_closedBall_zero_iff.2
        (hb.norm_squeeze _ (mem_ball_zero_iff.1 (push_mapsTo hz)).le).le, rfl⟩ h'
    · rw [pushed, Manifold.implantOn_of_notMem _ hin] at h'
      exact (hform s hs).1 h'
  refine ⟨fun s => pushed ψ h (σ₁ s), hb.continuous_pushed.comp_continuousOn hσ₁,
    fun s hs h' => h'.elim (hav' s hs) (hb.dented_ray (hform s hs).2).1, ?_⟩
  refine IsAvoidingHomotopic.trans ⟨fun a => dented q a.2 (c (σ₁ a.1)), ?_, fun s hs => ⟨?_, rfl⟩,
    fun t ht => ?_, fun a ha => hb.dented_mem ha.2 (hb.mem _), fun s hs t ht => ?_⟩ hcar
  · exact hb.continuousOn_dented.comp (continuous_snd.continuousOn.prodMk
      (hb.continuous.comp_continuousOn (hσ₁.comp continuous_fst.continuousOn fun a ha => ha.1)))
      fun a ha => ⟨ha.2, mem_univ _⟩
  · exact hb.dented_zero _
  · -- the ends stay
    have hfix : ∀ x : S, (x ∉ ψ '' ball 0 R ∨ x = ψ 0) →
        dented q t (c x) = c (pushed ψ h x) := by
      rintro x (hx | rfl)
      · rw [← hb.dented_zero]
        rw [hb.dented_of_notMem t fun h' => hb.notMem_box hx (image_mono closedBall_subset_box h'),
          hb.dented_of_notMem 0 fun h' => hb.notMem_box hx (image_mono closedBall_subset_box h')]
      · rw [← hb.dented_zero]
        have hz := hb.box_zero 0 (by simp)
        rw [hb.squeeze_eq 0 (by simp)] at hz
        rw [← hz, hb.dented_apply t (mem_box (by simp)), hb.dented_apply 0 (mem_box (by simp)),
          dent_of_snd_eq_zero, dent_of_snd_eq_zero, push_zero_zero]
        have : depth (1 : ℂ) = 0 := le_antisymm (not_lt.1 fun hd => by
          have := re_lt_of_depth_pos hd
          norm_num at this) (depth_mem _).1
        simp [this]
    have hends := hhom.ends
    refine ⟨hfix _ (.inl ?_), hfix _ ?_⟩
    · rw [← hb.injective hends.1]; exact h0
    · rcases h1 with h1 | h1
      · exact .inr ((hb.injective hends.2).symm.trans h1)
      · exact .inl ((hb.injective hends.2) ▸ h1)
  · have hnB : c (σ₁ s) ∉ B := hhom.notMem hs
    exact (hb.dented_ray (hform s (Ioo_subset_Icc_self hs)).2).2
      (fun he => hnB (he ▸ hb.centre_mem)) hnB t (Ico_subset_Icc_self ht)

/-- A disc of the lower side with rim off the box is carried to one off `B'` with the same rim. -/
theorem exists_disc [T2Space M] (hb : IsBox c A B B' ψ R h q) {F : C(closedBall (0 : ℂ) 1, M)}
    (hF : range F ⊆ A \ B) {a : Circle → S}
    (hFa : ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c (a u))
    (hout : Disjoint (ψ '' closedBall 0 R) (range a)) :
    ∃ F' : C(closedBall (0 : ℂ) 1, M), range F' ⊆ A \ B' ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F' ζ = c (a u) := by
  refine ⟨(⟨_, hb.continuous_dented⟩ : C(M, M)).comp F, ?_, fun ζ u hu => ?_⟩
  · rintro _ ⟨ζ, rfl⟩
    obtain ⟨h1, h2⟩ := hF (mem_range_self ζ)
    exact ⟨hb.dented_mem (right_mem_Icc.2 zero_le_one) h1, hb.dented_notMem h1 h2⟩
  · show dented q 1 (F ζ) = _
    rw [hFa ζ u hu]
    exact hb.dented_of_notMem 1 fun h' => hb.notMem_box
      (fun h'' => disjoint_left.1 hout (image_mono ball_subset_closedBall h'') (mem_range_self u))
      (image_mono closedBall_subset_box h')

/-- The new circle bounds a cap in the lower side off `B'`. -/
theorem exists_cap (hb : IsBox c A B B' ψ R h q) :
    ∃ F : C(closedBall (0 : ℂ) 1, M), range F ⊆ A \ B' ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = c (ψ (-(1 / 2) + u)) := by
  set f : closedBall (0 : ℂ) 1 → ℂ × ℝ := fun ζ => (-(1 / 2) + (ζ : ℂ), -(1 - ‖(ζ : ℂ)‖ ^ 2))
  have hz : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ ≤ 1 := fun ζ => mem_closedBall_zero_iff.1 ζ.2
  have h3 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
  have hf : ∀ ζ, f ζ ∈ ball (0 : ℂ × ℝ) 61 := fun ζ => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_neg]
    refine ⟨(norm_add_le _ _).trans_lt (by linarith [hz ζ]), abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      nlinarith [hz ζ, norm_nonneg (ζ : ℂ)]
  refine ⟨⟨fun ζ => q (f ζ), hb.box_continuousOn.comp_continuous (by fun_prop) hf⟩, ?_, ?_⟩
  · rintro _ ⟨ζ, rfl⟩
    refine ⟨(hb.box_side _ (hf ζ)).2 ?_, fun h' => ?_⟩
    · show -(1 - ‖(ζ : ℂ)‖ ^ 2) ≤ 0
      nlinarith [hz ζ, norm_nonneg (ζ : ℂ)]
    · obtain ⟨t, ht⟩ := (hb.box_snd _ (hf ζ)).1 h'
      exact curve_ne_cap (hz ζ) ht.symm
  · intro ζ u hu
    have hn : ‖(ζ : ℂ)‖ = 1 := by rw [hu, Circle.norm_coe]
    have h1 : ‖-(1 / 2 : ℂ) + u‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [h3, Circle.norm_coe]; norm_num)
    show q (f ζ) = _
    rw [show f ζ = (-(1 / 2) + (u : ℂ), 0) by simp [f, hu, Circle.norm_coe],
      hb.box_zero _ (by linarith), hb.squeeze_eq _ h1]

/-- **The short arc.**  The segment of the surface under the short arc is a shadow of it, off the
new circle. -/
theorem short_arc (hb : IsBox c A B B' ψ R h q) :
    IsAvoidingHomotopic A B' (fun s => c (ψ ((-s : ℝ) : ℂ))) (fun s => q (curve s)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ψ ((-s : ℝ) : ℂ) ∉ ψ '' sphere (-(1 / 2) : ℂ) 1 := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      t * height s ≤ 0 ∧ ((((-s : ℝ) : ℂ), t * height s) : ℂ × ℝ) ∈ ball (0 : ℂ × ℝ) 61 := by
    intro s hs t ht
    have hh : height s ≤ 0 := height_nonpos_iff.2 (.inr hs)
    refine ⟨mul_nonpos_of_nonneg_of_nonpos ht.1 hh, ?_⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hs.1, Real.norm_eq_abs, abs_lt]
    have := neg_half_lt_height hs
    exact ⟨by linarith [hs.2], by nlinarith [ht.1, ht.2],
      by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hh]⟩
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, offset s = -s := fun s hs =>
    offset_of_abs_le (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
  refine ⟨⟨fun a => q (((-a.1 : ℝ) : ℂ), a.2 * height a.1), ?_, fun s hs => ⟨?_, ?_⟩,
    fun t ht => ?_, fun a ha => ?_, fun s hs t ht h' => ?_⟩, fun s hs => ?_⟩
  · exact hb.box_continuousOn.comp (((Complex.continuous_ofReal.comp continuous_fst.neg).prodMk
      (continuous_snd.mul (continuous_height.comp continuous_fst))).continuousOn)
      fun a ha => (hmem a.1 ha.1 a.2 ha.2).2
  · have hn : ‖((-s : ℝ) : ℂ)‖ ≤ 1 := by
      simpa [abs_of_nonneg hs.1] using hs.2
    simp only [zero_mul]
    rw [hb.box_zero _ (by linarith), hb.squeeze_eq _ (by linarith)]
  · simp only [one_mul, curve, hoff s hs]
  · have h0 : height 0 = 0 := height_eq_zero_iff.2 (.inr (.inl rfl))
    constructor
    · simp only [h0, mul_zero, neg_zero, Complex.ofReal_zero]
      rw [hb.box_zero 0 (by simp), hb.squeeze_eq 0 (by simp)]
    · simp only [height_one, mul_zero]
      rw [hb.box_zero _ (by simp), hb.squeeze_eq _ (by simp)]
  · exact (hb.box_side _ (hmem a.1 ha.1 a.2 ha.2).2).2 (hmem a.1 ha.1 a.2 ha.2).1
  · obtain ⟨u, hu⟩ :=
      (hb.box_snd _ (hmem s (Ioo_subset_Icc_self hs) t (Ico_subset_Icc_self ht)).2).1 h'
    exact shrink_ne_curve hs ht hu
  · rintro ⟨w, hw, he⟩
    rw [mem_sphere, dist_eq_norm] at hw
    have h3 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
    have h4 := norm_le_norm_add_norm_sub' w (-(1 / 2) : ℂ)
    have hR := hb.two_lt
    have := hb.disc_injOn (mem_closedBall_zero_iff.2 (by linarith)) (mem_closedBall_zero_iff.2
      (show ‖((-s : ℝ) : ℂ)‖ ≤ R by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs.1]
        linarith [hs.2])) he
    rw [this, show ((-s : ℝ) : ℂ) - -(1 / 2) = ((1 / 2 - s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at hw
    have : |1 / 2 - s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    linarith

end IsBox

end FloerAnalysis.Link.Finger

end
