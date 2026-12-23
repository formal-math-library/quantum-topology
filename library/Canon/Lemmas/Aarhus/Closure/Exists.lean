/-
Every string link has a closure.
-/
import Canon.Lemmas.Aarhus.Closure.Glue
import Canon.Lemmas.Aarhus.Closure.Rings
import Canon.Lemmas.Tangle.StringProduct

/-!
# Every string link has a closure

A string link is moved, with its ends fixed, to one whose strands are vertical at the faces of the
box. These strands take the place of the vertical strands inside the nested rings.

* `Aarhus.Closure.IsClosurePicture.closesTo`: the tangle of a closure picture closes to its link.
* `TangleB.IsStringLink.exists_closesTo`: every string link has a closure.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

variable {n : ℕ} {p : Fin n → ℝ}

namespace Aarhus.Closure

/-- A string link that is isotopic to the tangle of a closure picture closes to its link. -/
theorem IsClosurePicture.closesTo {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {a b : Fin n → ℝ}
    (hP : IsClosurePicture p h γ a b) {T : TangleB n 0} (hT : T.IsStringLink p)
    (hTP : T.FixedEndIsotopic hP.tangle) : T.ClosesTo hP.isLink.link := by
  have hh : h = T.height := hTP.height_eq.symm
  refine ⟨⟨p, hT⟩, hP.tangle, hP.isLink.link, hTP, fun i => ?_, Knot.Link.IsotopicB.refl _,
    fun i => ⟨IsClosurePicture.time a b i, ?_, ?_, ?_, fun s _ => rfl, fun t ht => ?_⟩⟩
  · rw [hP.tangle_arc_zero, (hT.2 i).1, hh]
  · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  · exact fun s _ t _ hst => by
      have := mul_lt_mul_of_pos_left hst (sub_pos.2 (hP.a_lt_b i))
      simp only [IsClosurePicture.time]
      linarith
  · have := hP.b_lt i
    simp only [IsClosurePicture.time]
    linarith
  · have h0 : IsClosurePicture.time a b i 0 = a i := by simp [IsClosurePicture.time]
    have h1 : IsClosurePicture.time a b i 1 = b i := by simp [IsClosurePicture.time]
    rw [h0, h1] at ht
    exact hP.outside i t ht

/-- Strands of the box that are vertical at its faces are the part in the box of a closure
picture. -/
theorem exists_picture_of_vertical {S : TangleB n 0} (hS : S.IsStringLink p)
    (hv : ∀ i, IsVerticalAt (S.arc i) (p i) 0 ∧ IsVerticalAt (S.arc i) (p i) 1) :
    ∃ (γ : Fin n → ℝ → ℝ × ℝ × ℝ) (a b : Fin n → ℝ) (hP : IsClosurePicture p S.height γ a b),
      S.FixedEndIsotopic hP.tangle := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := fun i => by
    have := S.arc_zero_mem i
    rw [(hS.2 i).1, hS.1] at this
    exact ⟨this.1, this.2.1⟩
  have hinj : Injective p := fun i j he =>
    (S.arc_injective i j 0 m0 0 m0 (by rw [(hS.2 i).1, (hS.2 j).1, he])).1
  have hα := ringAngle_pos hmem S.height_pos
  obtain ⟨γ, δ, hN, -, -⟩ := exists_normal (isClosurePicture_nestedRing hinj hmem S.height_pos)
    fun i => ⟨isVerticalAt_nestedRing hmem S.height_pos i (by rw [abs_neg, abs_of_pos (hα i)]),
      isVerticalAt_nestedRing hmem S.height_pos i (by rw [abs_of_pos (hα i)])⟩
  choose φ hφs hφd _ hφ0 hφπ hφt hφb using fun i => exists_unit_param (S.arc_contDiff i)
    zero_lt_one (by linarith [Real.two_le_pi]) (hv i).1 (hv i).2
  have hmono : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hφd i)
  have hφm : ∀ i, ∀ t ∈ Icc 0 π, φ i t ∈ Icc (0 : ℝ) 1 := fun i t ht =>
    ⟨hφ0 i ▸ (hmono i).monotone ht.1, hφπ i ▸ (hmono i).monotone ht.2⟩
  have hd : ∀ i, ∀ t ∈ Icc 0 π, deriv (fun t => S.arc i (φ i t)) t ≠ 0 := fun i t ht =>
    ((((S.arc_contDiff i).differentiable (by simp)) (φ i t)).hasDerivAt.scomp t
      (((hφs i).differentiable (by simp)) t).hasDerivAt).deriv.trans_ne
        (smul_ne_zero (hφd i t).ne' (S.arc_deriv_ne_zero i _ (hφm i t ht)))
  have hi : ∀ i j, ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, S.arc i (φ i s) = S.arc j (φ j t) →
      i = j ∧ s = t := fun i j s hs t ht he => by
    obtain ⟨rfl, hst⟩ := S.arc_injective i j _ (hφm i s hs) _ (hφm j t ht) he
    exact ⟨rfl, (hmono i).injective hst⟩
  obtain ⟨γ', δ', hN', he⟩ := hN.exists_glue_arcs (fun i => (S.arc_contDiff i).comp (hφs i)) hd hi
    (fun i => by simpa [height, (hS.2 i).1] using hφt i)
    (fun i => by simpa [height, (hS.2 i).2] using hφb i)
    fun i t ht => hS.1 ▸ S.arc_mem_openBox i _ ⟨hφ0 i ▸ hmono i ht.1, hφπ i ▸ hmono i ht.2⟩
  refine ⟨γ', _, _, hN'.picture, (isReparam_of_image_subset (T := S)
    (T' := hN'.picture.tangle) hS.1 rfl
    (fun i => (hN'.picture.tangle_arc_zero i).trans (hS.2 i).1.symm)
    (fun i => (hN'.picture.tangle_arc_one i).trans (hS.2 i).2.symm)
    fun i => ?_).fixedEndIsotopic⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : π * s ∈ Icc 0 π :=
    ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
  exact ⟨φ i (π * s), hφm i _ hs', (he i hs').trans (hN'.tangle_arc i s).symm⟩

end Aarhus.Closure

namespace TangleB

open Aarhus.Closure

/-- **Every string link has a closure.** -/
theorem IsStringLink.exists_closesTo {T : TangleB n 0} (hT : T.IsStringLink p) :
    ∃ L, T.ClosesTo L := by
  obtain ⟨S, hTS, hs, hv, he⟩ := exists_fixedEndIsotopic_straight_of_descending hT.2
  have hS : S.IsStringLink p := ⟨hTS.width_eq.symm.trans hT.1, he⟩
  obtain ⟨γ, a, b, hP, hSP⟩ := exists_picture_of_vertical hS fun i => by
    have hd := hs.deriv_snd_snd i
    obtain ⟨⟨ε, hε, hline⟩, -⟩ := hs i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [deriv_height (S.arc_contDiff i)]
      exact hd.2.1 (by rw [(he i).1])
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      simp [(hline t ht).1, (he i).1, (hv i).1]
    · rw [deriv_height (S.arc_contDiff i)]
      exact hd.2.2.1 (by rw [(he i).2])
    · filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hε] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := (hline (t - 1) ht).2
      rw [add_sub_cancel] at this
      simp [this, (he i).2, (hv i).2]
  exact ⟨_, hP.closesTo hT (hTS.trans hSP)⟩

end TangleB

end
