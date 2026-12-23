/-
Discs followed by a saddle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.SaddleAt
import Canon.Lemmas.BarNatan.DiskCob3.SaddleEuler
import Canon.Lemmas.BarNatan.Proofs.DiscCount
import Canon.Lemmas.BarNatan.Proofs.Discs
import Canon.Lemmas.Khovanov.MarkedRegion.Stack

/-!
# Discs followed by a saddle

A saddle joins two boundary circles or splits one.  In the first case the discs followed by the
saddle are discs; in the second case the discs are those of the other smoothing followed by the
saddle upside down.

## Main results

* `BarNatan.DiskCob3.discs_comp_saddle`
-/

open Set Metric Topology CategoryTheory AlgebraicTopology
open FurtherNotions (pieces subset_of_mem_pieces nonempty_of_mem_pieces)
open BarNatan.Underlying (border)

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain)

variable {B : Set ℂ} {S T T' : DiskCob3 B} {C D : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ}

/-- A cobordism on top of another one has no closed components if each component of the upper one
reaches the boundary of the cylinder, and each component of the lower one does so below the top. -/
theorem border_nonempty_stack (hC : IsCobordism S T C) (hD : IsCobordism T T' D)
    (h : ∀ P ∈ pieces C, (border P).Nonempty)
    (h' : ∀ P ∈ pieces D, ∃ q ∈ border P, q.2 < 1) :
    ∀ P ∈ pieces (stack C D), (border P).Nonempty := by
  have hl : lower.symm '' D ⊆ stack C D := stack_eq_union C D ▸ subset_union_left
  have hu : upper.symm '' C ⊆ stack C D := stack_eq_union C D ▸ subset_union_right
  have key : ∀ {X : Set (ℂ × ℝ)} {g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} {p q : ℂ × ℝ}, g '' X ⊆ stack C D →
      p ∈ X → q ∈ connectedComponentIn X p → g q ∈ connectedComponentIn (stack C D) (g p) := by
    intro X g p q hX hp hq
    refine (isPreconnected_connectedComponentIn.image g
      g.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem g (mem_connectedComponentIn hp)) ?_ (mem_image_of_mem g hq)
    exact (image_mono (connectedComponentIn_subset X p)).trans hX
  have hlow : ∀ p ∈ D, (border (connectedComponentIn (stack C D) (lower.symm p))).Nonempty := by
    intro p hp
    obtain ⟨⟨z, t⟩, ⟨hq, hq'⟩, ht⟩ := h' _ ⟨p, hp, rfl⟩
    refine ⟨lower.symm (z, t), key hl hp hq, fun h1 => hq' ?_⟩
    rw [lower_symm_apply] at h1
    exact ⟨h1.1, by linarith [h1.2.1], ht⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [stack_eq_union] at hp
  rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact hlow p hp
  obtain ⟨⟨z, t⟩, hq, hq'⟩ := h _ ⟨p, hp, rfl⟩
  have h1 := key hu hp hq
  have hqC := connectedComponentIn_subset C p hq
  rcases (EmbeddedCob3.mem_solidCylinder.1 (hC.subset_solidCylinder hqC)).2.1.eq_or_lt with rfl | ht
  · rw [connectedComponentIn_eq h1]
    have hz : z ∈ T.curve := by
      obtain ⟨ε, hε, h2⟩ := hC.exists_bottom
      exact (h2 z 0 le_rfl hε).1 hqC
    have hz' : (z, (1 : ℝ)) ∈ D := by
      obtain ⟨ε, hε, h2⟩ := hD.exists_top
      exact (h2 z 1 (by linarith) le_rfl).2 hz
    have h2 : upper.symm (z, 0) = lower.symm (z, 1) := by
      rw [upper_symm_apply, lower_symm_apply, zero_add]
    rw [h2]
    exact hlow _ hz'
  · refine ⟨_, h1, fun h2 => hq' ?_⟩
    rw [upper_symm_apply] at h2
    exact ⟨h2.1, ht, by linarith [h2.2.2]⟩

theorem eulerCharacteristic_stack (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hC : IsCobordism S T C) (hD : IsCobordism T T' D) : eulerCharacteristic (stack C D) =
      eulerCharacteristic C + eulerCharacteristic D - eulerCharacteristic (curtain T.curve) := by
  have hv : ∀ {S T : DiskCob3 B} {C : Set (ℂ × ℝ)}, IsCobordism S T C → EmbeddedCob3.IsVertical C :=
    fun {S T C} hC => by
      obtain ⟨ε, hε, h⟩ := hC.exists_bottom
      obtain ⟨δ, hδ, h'⟩ := hC.exists_top
      refine ⟨min ε δ, lt_min hε hδ, fun z t => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
      · rw [h z t h1 (h2.trans_le (min_le_left _ _)), h z 0 le_rfl hε]
      · rw [h' z t (by linarith [min_le_right ε δ]) h2, h' z 1 (by linarith) le_rfl]
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨⟨N, hN⟩, -⟩ := eulerCharacteristic_eq_sum hB hB1 (isCobordism_curtain T)
  let e : ContinuousMap.HomotopyEquiv (curtain T.curve) T.curve :=
    (Homeomorph.Set.prod T.curve (Icc (0 : ℝ) 1)).toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
        (ContractibleSpace.hequiv_unit _).some).trans (Homeomorph.prodPUnit _).toHomotopyEquiv)
  have h1 : eulerCharacteristic (curtain T.curve) = eulerCharacteristic T.curve :=
    eulerCharacteristic_eq_of_homotopyEquiv e
  rw [h1]
  refine Supplements.MarkedRegion.eulerCharacteristic_stack
    (fun p hp => (hC.subset_solidCylinder hp).2) (fun p hp => (hD.subset_solidCylinder hp).2)
    (hv hC) (hv hD) (fun z => ?_) (fun z => ?_)
    (eulerCharacteristic_eq_sum hB hB1 hC).1 (eulerCharacteristic_eq_sum hB hB1 hD).1
    ⟨N, hN.of_homotopyEquiv e.symm⟩
  · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
    exact h z 0 le_rfl hε
  · obtain ⟨ε, hε, h⟩ := hD.exists_top
    exact h z 1 (by linarith) le_rfl

/-- Over its disc a saddle is the model. -/
theorem SaddleAt.mem_iff_mem_saddle (h : SaddleAt T T' C k a) {w : ℂ} (hw : ‖w‖ ≤ 1) {t : ℝ} :
    (k w, t) ∈ C ↔ (w, t) ∈ saddle a := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [h.inside w t hw ht]
    exact (and_iff_right ⟨mem_closedBall_zero_iff.2 hw, ht⟩).symm
  · exact iff_of_false (fun h1 => ht (h.isCobordism.subset_solidCylinder h1).2) fun h1 => ht h1.1.2

theorem SaddleAt.eulerCharacteristic_eq (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (h : SaddleAt T T' C k a) :
    eulerCharacteristic (curtain T.curve) = eulerCharacteristic C + 1 := by
  let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := k.prodCongr (Homeomorph.refl ℝ)
  have e : ∀ X : Set (ℂ × ℝ), g ⁻¹' X ≃ₜ X := fun X => g.subtype fun _ => Iff.rfl
  have f : ∀ {T T' : DiskCob3 B} {C : Set (ℂ × ℝ)}, IsCobordism T T' C →
      ∃ N, IsHomologyFinite ↥(g ⁻¹' C) N := fun hC => by
    obtain ⟨⟨N, hN⟩, -⟩ := eulerCharacteristic_eq_sum hB hB1 hC
    exact ⟨N, hN.of_homeomorph (e _).symm⟩
  rw [← eulerCharacteristic_eq_of_homeomorph (e C),
    ← eulerCharacteristic_eq_of_homeomorph (e (curtain T.curve))]
  refine eulerCharacteristic_of_saddle h.sq_eq_one (b := -a) (by rw [neg_sq, h.sq_eq_one])
    (fun p hp => h.mem_iff_mem_saddle hp) (fun p hp => ?_) (fun p hp => h.outside _ _ ?_)
    (f h.isCobordism) (f (isCobordism_curtain T))
  · obtain ⟨w, t⟩ := p
    obtain ⟨ε, hε, htop⟩ := h.isCobordism.exists_top
    change (k w, t) ∈ curtain T.curve ↔ (‖w‖ ≤ 1 ∧ crossingFun (-a) w = 0) ∧ _
    rw [EmbeddedCob3.mem_curtain, ← htop (k w) 1 (by linarith) le_rfl,
      h.inside w 1 hp (right_mem_Icc.2 zero_le_one), ramp_of_ge (by norm_num), and_iff_right hp]
    rfl
  · exact fun h1 => hp.not_gt (mem_ball_zero_iff.1 (k.injective.mem_set_image.1 h1))

theorem exists_mem_saddle_zero (a : ℝ) : ∃ w : ℂ, (w, (0 : ℝ)) ∈ saddle a := by
  refine ⟨Circle.exp (Real.pi / 4), ?_⟩
  have h1 : ‖(Circle.exp (Real.pi / 4) : ℂ)‖ = 1 := Circle.norm_coe _
  refine ⟨EmbeddedCob3.mem_solidCylinder.2 ⟨h1.le, le_rfl, zero_le_one⟩, ?_⟩
  change crossingFun _ (Circle.exp (Real.pi / 4) : ℂ) = 0
  rw [crossingFun, h1, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero, sub_zero,
    Circle.coe_exp, ← Complex.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]

/-- Each component of a saddle reaches the bottom. -/
theorem SaddleAt.exists_bottom (h : SaddleAt T T' C k a) {p : ℂ × ℝ} (hp : p ∈ C) :
    ∃ z, (z, (0 : ℝ)) ∈ connectedComponentIn C p := by
  have key : ∀ {X : Set (ℂ × ℝ)} {p : ℂ × ℝ} {z : ℂ}, IsPreconnected X → X ⊆ C → p ∈ X →
      (z, (0 : ℝ)) ∈ X → ∃ z, (z, (0 : ℝ)) ∈ connectedComponentIn C p :=
    fun hX hXC hp hz => ⟨_, hX.subset_connectedComponentIn hp hXC hz⟩
  obtain ⟨z, t⟩ := p
  by_cases hz : z ∈ k '' ball 0 1
  · obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w₀, hw₀⟩ := exists_mem_saddle_zero a
    obtain ⟨e, -⟩ := isBallPair_saddle h.sq_eq_one
    have := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
    have h1 : IsConnected (saddle a) := isConnected_iff_connectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous)
    refine key (h1.isPreconnected.image (Prod.map k id) (by fun_prop)) ?_
      (mem_image_of_mem _ ((h.mem_iff_mem_saddle (mem_ball_zero_iff.1 hw).le).1 hp))
      (mem_image_of_mem _ hw₀)
    rintro _ ⟨⟨v, s⟩, hv, rfl⟩
    exact (h.mem_iff_mem_saddle (mem_closedBall_zero_iff.1 hv.1.1)).2 hv
  · have h1 := (h.outside z t hz).1 hp
    refine key (X := {z} ×ˢ Icc 0 1) (z := z) (isPreconnected_singleton.prod isPreconnected_Icc) ?_
      ⟨rfl, h1.2⟩ ⟨rfl, by simp⟩
    rintro ⟨z', s⟩ ⟨rfl, hs⟩
    exact (h.outside _ s hz).2 ⟨h1.1, hs⟩

/-- **Discs followed by a saddle.** -/
theorem discs_comp_saddle (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) (h : SaddleAt T T' C k a) :
    discs hB S T ≫ homMk C h.isCobordism = discs hB S T' ∨
      discs hB S T = discs hB S T' ≫ reverse (homMk C h.isCobordism) := by
  have key : ∀ {T T' : DiskCob3 B} {C : Set (ℂ × ℝ)} {a : ℝ} (h : SaddleAt T T' C k a),
      ∃ m : ℕ, ((pieces (rim S T')).ncard : ℤ) = (pieces (rim S T)).ncard - 1 + 2 * m ∧
        (m = 0 → discs hB S T ≫ homMk C h.isCobordism = discs hB S T') := by
    intro T T' C a h
    obtain ⟨C₀, hC₀, hd⟩ := exists_isDiscs hB S T
    have hb : ∀ P ∈ pieces C₀, (border P).Nonempty := fun P hP =>
      border_nonempty_of_homeomorph hB hB1 hC₀ hP (hd P hP).some
    have hb' : ∀ P ∈ pieces C, ∃ q ∈ border P, q.2 < 1 := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨z, hz⟩ := h.exists_bottom hp
      exact ⟨_, ⟨hz, fun h => h.2.1.false⟩, zero_lt_one⟩
    obtain ⟨m₀, h1, h2⟩ := exists_ncard_pieces_rim hB hB1 hC₀ hb
    obtain ⟨m, h3, h4⟩ := exists_ncard_pieces_rim hB hB1 (hC₀.stack h.isCobordism)
      (border_nonempty_stack hC₀ h.isCobordism hb hb')
    rw [eulerCharacteristic_stack hB hB1 hC₀ h.isCobordism,
      h.eulerCharacteristic_eq hB hB1] at h3
    rw [h2.2 hd] at h1
    refine ⟨m, by omega, fun hm => ?_⟩
    rw [← (homMk_eq_discs hB hC₀).2 hd, homMk_comp_homMk, homMk_eq_discs]
    exact h4.1 hm
  obtain ⟨m, hm, h1⟩ := key h
  obtain ⟨m', hm', h2⟩ := key h.reverse
  have h3 : m = 0 ∨ m' = 0 := by omega
  refine h3.imp h1 fun h3 => ?_
  rw [reverse_homMk, h2 h3]

end BarNatan.DiskCob3

end
