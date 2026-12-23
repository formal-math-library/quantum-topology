/-
Tubed pieces are pairs of normal discs with a tube parallel to an edge.
-/
import Canon.Lemmas.Checks.NormalSurface.DiscPairs

/-!
# Tubed pieces as pairs of discs with a tube

The library defines a tubed piece of a tetrahedron by a model, two flat discs with a straight tube,
up to homeomorphisms that preserve the faces.  Here it is shown to be the same as an annulus which
arises from two disjoint normal discs when one attaches a tube that is parallel to an edge.

A tube is parallel to an edge when it runs inside a cube which has the edge, or rather the part of
it between the two discs, as one of its own edges.  The tube is the wall of a round hole through the
cube, from the side in the one disc to the side in the other.

## Main definitions and results

* `NormalSurface.Checks.tubedDiscs`: two sets with a tube between them.
* `NormalSurface.Checks.isTubedPiece_iff`: the tubed pieces are the pairs of disjoint normal discs
  with a tube that is parallel to an edge.
-/

open Set Function Topology unitInterval NormalSurfaces

namespace NormalSurface.Checks

variable {π : Equiv.Perm (Fin 4)} {h c d : Fin 4 → ℝ} {r : ℝ}
  {f g : I × I × I → stdSimplex ℝ (Fin 4)} {A D E : Set (stdSimplex ℝ (Fin 4))}

/-- The squared distance from the axis of the cube, which goes from the middle of the bottom to
the middle of the top. -/
noncomputable def axisDistSq (p : I × I × I) : ℝ :=
  ((p.1 : ℝ) - 1 / 2) ^ 2 + ((p.2.1 : ℝ) - 1 / 2) ^ 2

/-- The sets `D` and `E` with a tube between them.  The cube `f` goes from `D` to `E`; the round
tube of radius `1/4` along its axis is added, and what is inside the tube is taken away. -/
def tubedDiscs (D E : Set (stdSimplex ℝ (Fin 4))) (f : I × I × I → stdSimplex ℝ (Fin 4)) :
    Set (stdSimplex ℝ (Fin 4)) :=
  {z | z ∈ D ∪ E ∧ ∀ p, f p = z → 1 / 16 ≤ axisDistSq p} ∪ f '' {p | axisDistSq p = 1 / 16}

/-- The tube in a cube is the tube of the model, when the cube is straight near its axis. -/
theorem tubedDiscs_eq_image (hr : 0 < r) (Ψ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
    (hg : ∀ p, axisDistSq p ≤ 1 / 16 → Ψ (g p) = f p ∧
      (g p : Fin 4 → ℝ) (π 2) = 4 * r * p.1 ∧ (g p : Fin 4 → ℝ) (π 3) = 4 * r * p.2.1 ∧
        affineValue c (g p) * affineValue d (g p) ≤ 0)
    (hz : ∀ (z : stdSimplex ℝ (Fin 4)) (x y : I), axisDistSq (x, y, 0) ≤ 1 / 16 →
      (z : Fin 4 → ℝ) (π 2) = 4 * r * x → (z : Fin 4 → ℝ) (π 3) = 4 * r * y →
        affineValue c z * affineValue d z ≤ 0 → ∃ t, g (x, y, t) = z) :
    tubedDiscs (Ψ '' {z | affineValue c z = 0}) (Ψ '' {z | affineValue d z = 0}) f =
      Ψ '' tubedModel π c d r := by
  have hr2 : 0 < r ^ 2 := by positivity
  -- the distance from the axis in the straight cube
  have hdist : ∀ p, axisDistSq p ≤ 1 / 16 →
      tubeRadiusSq π r (g p) = r ^ 2 * (16 * axisDistSq p) := fun p hp => by
    rw [tubeRadiusSq, (hg p hp).2.1, (hg p hp).2.2.1, axisDistSq]
    ring
  have hsurj : ∀ z, tubeRadiusSq π r z ≤ r ^ 2 → affineValue c z * affineValue d z ≤ 0 →
      ∃ p, axisDistSq p ≤ 1 / 16 ∧ g p = z := by
    intro z hrad hv
    have hrad' := hrad
    simp only [tubeRadiusSq] at hrad
    have h2 : (z : Fin 4 → ℝ) (π 2) / (4 * r) ∈ I :=
      ⟨div_nonneg (coord_nonneg z (π 2)) (by positivity), by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg ((z : Fin 4 → ℝ) (π 3) - 2 * r)]⟩
    have h3 : (z : Fin 4 → ℝ) (π 3) / (4 * r) ∈ I :=
      ⟨div_nonneg (coord_nonneg z (π 3)) (by positivity), by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg ((z : Fin 4 → ℝ) (π 2) - 2 * r)]⟩
    have e2 : (z : Fin 4 → ℝ) (π 2) = 4 * r * (⟨_, h2⟩ : I) :=
      (mul_div_cancel₀ _ (by positivity)).symm
    have e3 : (z : Fin 4 → ℝ) (π 3) = 4 * r * (⟨_, h3⟩ : I) :=
      (mul_div_cancel₀ _ (by positivity)).symm
    have h1 : ∀ t, axisDistSq (⟨_, h2⟩, ⟨_, h3⟩, t) ≤ 1 / 16 := fun t => by
      rw [tubeRadiusSq, e2, e3] at hrad'
      have : r ^ 2 * (16 * axisDistSq (⟨_, h2⟩, ⟨_, h3⟩, t)) ≤ r ^ 2 * 1 :=
        le_trans (le_of_eq (by simp only [axisDistSq]; ring)) (hrad'.trans (mul_one _).ge)
      linarith [le_of_mul_le_mul_left this hr2]
    obtain ⟨t, ht⟩ := hz z _ _ (h1 0) e2 e3 hv
    exact ⟨_, h1 t, ht⟩
  have hmem : ∀ z, Ψ z ∈ Ψ '' {z | affineValue c z = 0} ∪ Ψ '' {z | affineValue d z = 0} ↔
      affineValue c z = 0 ∨ affineValue d z = 0 := fun z =>
    or_congr Ψ.injective.mem_set_image Ψ.injective.mem_set_image
  ext w
  obtain ⟨z, rfl⟩ := Ψ.surjective w
  rw [Ψ.injective.mem_set_image]
  constructor
  · rintro (⟨hw, hout⟩ | ⟨p, hp, hpz⟩)
    · rw [hmem] at hw
      refine Or.inl ⟨hw, ?_⟩
      by_contra hlt
      obtain ⟨p, hp, rfl⟩ := hsurj z (not_le.1 hlt).le (mul_eq_zero.2 hw).le
      have h1 := hout p (hg p hp).1.symm
      rw [hdist p hp] at hlt
      nlinarith
    · have hp' : axisDistSq p = 1 / 16 := hp
      obtain ⟨e, -, -, hv⟩ := hg p hp'.le
      obtain rfl : g p = z := Ψ.injective (e.trans hpz)
      refine Or.inr ⟨?_, hv⟩
      rw [hdist p hp'.le, hp']
      ring
  · rintro (⟨hw, hout⟩ | ⟨hrad, hv⟩)
    · refine Or.inl ⟨(hmem z).2 hw, fun p hp => ?_⟩
      by_contra hlt
      have h1 := not_le.1 hlt
      obtain rfl : g p = z := Ψ.injective ((hg p h1.le).1.trans hp)
      rw [hdist p h1.le] at hout
      nlinarith
    · obtain ⟨p, hp, rfl⟩ := hsurj z hrad.le hv
      refine Or.inr ⟨p, ?_, (hg p hp).1.symm⟩
      rw [hdist p hp] at hrad
      have : 16 * axisDistSq p = 1 := mul_left_cancel₀ hr2.ne' (hrad.trans (mul_one _).symm)
      exact (by linarith : axisDistSq p = 1 / 16)

/-- The two flat discs at the heights `1/2` and `3/2` bear a tube. -/
theorem IsHeight.isTubeData (hh : IsHeight π h) (hne : ∀ i, h i ≠ 1 / 2 ∧ h i ≠ 3 / 2)
    (hr : 0 < r) (hr' : 64 * r ≤ 1) :
    IsTubeData π (fun i => h i - 1 / 2) (fun i => h i - 3 / 2) r := by
  refine ⟨fun i => ⟨sub_ne_zero.2 (hne i).1, sub_ne_zero.2 (hne i).2⟩, ?_, ?_, ?_, ?_, ?_, hr,
    by linarith, fun x hx => ?_⟩
  · norm_num [hh.fst]
  · norm_num [hh.snd]
  · norm_num [hh.fst]
  · norm_num [hh.snd]
  · intro x hx
    rw [affineValue_sub_const] at hx ⊢
    intro h'
    linarith
  · simp only [affineValue_sub_const, affineValue_perm π h, hh.fst, hh.snd]
    have hs := sum_perm π x
    have h2 := coord_nonneg x (π 2)
    have h3 := coord_nonneg x (π 3)
    have a2 : (x : Fin 4 → ℝ) (π 2) ≤ 3 * r := by
      simp only [tubeRadiusSq] at hx
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 3) - 2 * r)]
    have a3 : (x : Fin 4 → ℝ) (π 3) ≤ 3 * r := by
      simp only [tubeRadiusSq] at hx
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 2) - 2 * r)]
    have b2 := mul_nonneg (hh.mem (π 2)).1 h2
    have b3 := mul_nonneg (hh.mem (π 3)).1 h3
    have c2 := mul_le_mul_of_nonneg_right (hh.mem (π 2)).2 h2
    have c3 := mul_le_mul_of_nonneg_right (hh.mem (π 3)).2 h3
    constructor <;> intro h0 <;> rw [h0] at hs ⊢ <;> constructor <;> linarith

/-- **Two flat discs with a tube in a cube at an edge are a tubed piece.** -/
theorem IsEdgeCube.isTubedPiece_of_isHeight (hh : IsHeight π h)
    (hne : ∀ i, h i ≠ 1 / 2 ∧ h i ≠ 3 / 2)
    (hf : IsEdgeCube π {z | affineValue h z = 1 / 2} {z | affineValue h z = 3 / 2} f) :
    IsTubedPiece (tubedDiscs {z | affineValue h z = 1 / 2} {z | affineValue h z = 3 / 2} f) := by
  obtain ⟨Ψ, r, g, hΨ, hD, hE, hr, hr', hg, hg'⟩ := hf.exists_straight hh
  refine ⟨Ψ, π, _, _, r, hΨ, hh.isTubeData hne hr hr', ?_⟩
  have himg : ∀ a : ℝ, (∀ z, affineValue h (Ψ z) = a ↔ affineValue h z = a) →
      {z | affineValue h z = a} = Ψ '' {z | affineValue (fun i => h i - a) z = 0} := fun a ha => by
    ext w
    obtain ⟨z, rfl⟩ := Ψ.surjective w
    rw [Ψ.injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, ha, affineValue_sub_const,
      sub_eq_zero]
  rw [himg _ hD, himg _ hE]
  refine tubedDiscs_eq_image hr Ψ (g := g) (fun p hp => ⟨?_, (hg' p).1, (hg' p).2.1, ?_⟩)
    fun z x y _ h2 h3 hv => ?_
  · rw [axisDistSq] at hp
    refine hg p ?_ ?_ <;>
      nlinarith [sq_nonneg ((p.1 : ℝ) - 1 / 2), sq_nonneg ((p.2.1 : ℝ) - 1 / 2)]
  · have hv := hf.height_mem (0, 0, p.2.2)
    rw [affineValue_sub_const, affineValue_sub_const, (hg' p).2.2]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hv.1]) (by linarith [hv.2])
  · rw [affineValue_sub_const, affineValue_sub_const] at hv
    have hv' : affineValue h z ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      constructor <;> by_contra hlt <;> nlinarith [not_le.1 hlt]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := I))
      (f := fun t : I => affineValue h (f (0, 0, t)))
      ((continuous_affineValue h).comp (hf.continuous.comp (by fun_prop))).continuousOn
      (show affineValue h z ∈ Icc (affineValue h (f (0, 0, 0))) (affineValue h (f (0, 0, 1))) by
        rwa [show affineValue h (f (0, 0, 0)) = 1 / 2 from (hf.mem_bottom _).2 rfl,
          show affineValue h (f (0, 0, 1)) = 3 / 2 from (hf.mem_top _).2 rfl])
    obtain ⟨e2, e3, e1⟩ := hg' (x, y, t)
    exact ⟨t, hh.ext (e2.trans h2.symm) (e3.trans h3.symm) (e1.trans ht)⟩

/-- A homeomorphism that preserves the faces carries a cube at an edge to one. -/
theorem IsEdgeCube.image (hf : IsEdgeCube π D E f)
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ) :
    IsEdgeCube π (φ '' D) (φ '' E) (φ ∘ f) where
  continuous := φ.continuous.comp hf.continuous
  injective := φ.injective.comp hf.injective
  apply_eq_zero_iff p i := (hφ _ i).trans (hf.apply_eq_zero_iff p i)
  mem_bottom p := φ.injective.mem_set_image.trans (hf.mem_bottom p)
  mem_top p := φ.injective.mem_set_image.trans (hf.mem_top p)

/-- The cube upside down. -/
theorem IsEdgeCube.flip (hf : IsEdgeCube π D E f) :
    IsEdgeCube π E D (fun p => f (p.1, p.2.1, σ p.2.2)) where
  continuous := hf.continuous.comp (by fun_prop)
  injective p q e := by
    have h := hf.injective e
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (symm_bijective.injective h.2.2))
  apply_eq_zero_iff p := hf.apply_eq_zero_iff _
  mem_bottom p := (hf.mem_top _).trans symm_eq_one
  mem_top p := (hf.mem_bottom _).trans symm_eq_zero

/-- The two discs with the tube are carried along. -/
theorem image_tubedDiscs (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
    (D E : Set (stdSimplex ℝ (Fin 4))) (f : I × I × I → stdSimplex ℝ (Fin 4)) :
    φ '' tubedDiscs D E f = tubedDiscs (φ '' D) (φ '' E) (φ ∘ f) := by
  rw [tubedDiscs, image_union, tubedDiscs, image_comp]
  congr 1
  ext w
  obtain ⟨z, rfl⟩ := φ.surjective w
  simp only [← image_union, φ.injective.mem_set_image, mem_ofPred_eq, comp_apply,
    φ.injective.eq_iff]

/-- The order of the discs does not matter. -/
theorem tubedDiscs_flip (D E : Set (stdSimplex ℝ (Fin 4)))
    (f : I × I × I → stdSimplex ℝ (Fin 4)) :
    tubedDiscs E D (fun p => f (p.1, p.2.1, σ p.2.2)) = tubedDiscs D E f := by
  rw [tubedDiscs, tubedDiscs, union_comm E D]
  congr 1
  · ext z
    refine and_congr_right fun _ => ⟨fun h p hp => ?_, fun h p hp => ?_⟩
    · exact h (p.1, p.2.1, σ p.2.2) (by simpa using hp)
    · exact h (p.1, p.2.1, σ p.2.2) hp
  · ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1, σ p.2.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1, σ p.2.2), hp, by simp⟩

/-- **Two disjoint normal discs with a tube along an edge are a tubed piece.** -/
theorem IsEdgeCube.isTubedPiece (hf : IsEdgeCube π D E f) (hD : IsNormalDisc D)
    (hE : IsNormalDisc E) (hd : Disjoint D E) : IsTubedPiece (tubedDiscs D E f) := by
  have hedge : ∀ t, f (0, 0, t) ∈ edgeOf (π 0) (π 1) := fun t i h0 h1 => by
    rw [hf.apply_eq_zero_iff]
    obtain ⟨k, rfl⟩ := π.surjective i
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [absurd rfl h0, absurd rfl h1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  obtain ⟨h, φ, hh, hne, hφ, hDE⟩ := exists_flat hD hE hd
    ⟨_, (hf.mem_bottom (0, 0, 0)).2 rfl, hedge 0⟩ ⟨_, (hf.mem_top (0, 0, 1)).2 rfl, hedge 1⟩
  have himg : IsTubedPiece (φ '' tubedDiscs D E f) := by
    rw [image_tubedDiscs]
    have hf' := hf.image hφ
    rcases hDE with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hf' ⊢
    · exact hf'.isTubedPiece_of_isHeight hh hne
    · rw [← tubedDiscs_flip]
      exact hf'.flip.isTubedPiece_of_isHeight hh hne
  obtain ⟨ψ, π', c, d, r, hψ, hdata, e⟩ := himg
  refine ⟨ψ.trans φ.symm, π', c, d, r, fun x a => ?_, hdata, ?_⟩
  · have := hφ (φ.symm (ψ x)) a
    rw [φ.apply_symm_apply] at this
    exact this.symm.trans (hψ x a)
  · rw [show ⇑(ψ.trans φ.symm) = φ.symm ∘ ψ from rfl, image_comp, ← e, ← image_comp,
      φ.symm_comp_self, image_id]

/-- A space is shrunk towards the origin into a region bounded by finitely many hyperplanes, and a
compact part of the region stays where it is. -/
theorem exists_shrink {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [Finite ι] [Nonempty ι] {l : ι → V → ℝ} (hl : ∀ j, Continuous (l j))
    (hs : ∀ j (s : ℝ) w, l j (s • w) = (1 - s) * l j 0 + s * l j w) (h0 : ∀ j, 0 < l j 0)
    {B : Set V} (hB : IsCompact B) (hlB : ∀ w ∈ B, ∀ j, 0 < l j w) :
    ∃ θ : V → ℝ, Continuous θ ∧ (∀ w, 0 < θ w) ∧ (∀ w ∈ B, θ w = 1) ∧
      Injective (fun w => θ w • w) ∧ ∀ w j, 0 < l j (θ w • w) := by
  have := Fintype.ofFinite ι
  let p : V → ℝ := Finset.univ.sup' Finset.univ_nonempty fun j w => 1 - l j w / l j 0
  have hp : Continuous p := Continuous.finset_sup' Finset.univ_nonempty fun j _ =>
    continuous_const.sub ((hl j).div_const _)
  have hpj : ∀ w j, 1 - l j w / l j 0 ≤ p w := fun w j => by
    rw [show p w = _ from Finset.sup'_apply _ _ _]
    exact Finset.le_sup' (fun j => 1 - l j w / l j 0) (Finset.mem_univ j)
  have hpx : ∀ w, ∃ j, p w = 1 - l j w / l j 0 := fun w => by
    rw [show p w = _ from Finset.sup'_apply _ _ _]
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j => 1 - l j w / l j 0
    exact ⟨j, hj⟩
  have hscale : ∀ (s : ℝ) w j, 1 - l j (s • w) / l j 0 = s * (1 - l j w / l j 0) := fun s w j => by
    rw [hs, add_div, mul_div_assoc, mul_div_assoc, div_self (h0 j).ne']
    ring
  have hps : ∀ s : ℝ, 0 ≤ s → ∀ w, p (s • w) = s * p w := fun s hs0 w => by
    obtain ⟨j, hj⟩ := hpx w
    obtain ⟨i, hi⟩ := hpx (s • w)
    refine le_antisymm ?_ ?_
    · rw [hi, hscale]
      exact mul_le_mul_of_nonneg_left (hpj w i) hs0
    · rw [hj, ← hscale]
      exact hpj _ j
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w ∈ B, p w ≤ ρ := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, fun w hw => hw.elim⟩
    obtain ⟨w, hw, hmax⟩ := hB.exists_isMaxOn hne hp.continuousOn
    refine ⟨max 0 (p w), le_max_left _ _, max_lt one_pos ?_, fun v hv =>
      (hmax hv).trans (le_max_right _ _)⟩
    obtain ⟨j, hj⟩ := hpx w
    rw [hj]
    exact sub_lt_self _ (div_pos (hlB w hw j) (h0 j))
  let m : V → ℝ := fun w => 1 + max 0 (p w - ρ)
  have hm : ∀ w, 0 < m w := fun w => add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)
  have key : ∀ w (s : ℝ), 1 < s → m (s • w) < s * m w := fun w s hs1 => by
    simp only [m, hps s (by linarith)]
    rcases le_total (s * p w - ρ) 0 with h | h
    · rw [max_eq_left h, add_zero]
      nlinarith [le_max_left 0 (p w - ρ)]
    · rw [max_eq_right h]
      nlinarith [le_max_right 0 (p w - ρ), mul_pos (sub_pos.2 hs1) (sub_pos.2 hρ1)]
  refine ⟨fun w => (m w)⁻¹, (by fun_prop : Continuous m).inv₀ fun w => (hm w).ne',
    fun w => inv_pos.2 (hm w), fun w hw => ?_, fun w v e => ?_, fun w j => ?_⟩
  · simp only [m]
    rw [max_eq_left (sub_nonpos.2 (hρ w hw)), add_zero, inv_one]
  · have hw : w = (m w / m v) • v := by
      have := congrArg (fun u => m w • u) e
      simpa only [smul_smul, mul_inv_cancel₀ (hm w).ne', one_smul, div_eq_mul_inv] using this
    have hv : v = (m v / m w) • w := by
      conv_rhs => rw [hw]
      rw [smul_smul, ← hw, div_mul_div_cancel₀ (hm w).ne', div_self (hm v).ne', one_smul]
    rcases lt_trichotomy (m w / m v) 1 with h | h | h
    · have h1 := key w (m v / m w) ((one_lt_div (hm w)).2 ((div_lt_one (hm v)).1 h))
      rw [← hv, div_mul_cancel₀ _ (hm w).ne'] at h1
      exact absurd h1 (lt_irrefl _)
    · rw [hw, h, one_smul]
    · have h1 := key v _ h
      rw [← hw, div_mul_cancel₀ _ (hm v).ne'] at h1
      exact absurd h1 (lt_irrefl _)
  · have h1 : (m w)⁻¹ * (1 - l j w / l j 0) < 1 := by
      rw [inv_mul_lt_one₀ (hm w)]
      refine (hpj w j).trans_lt ?_
      simp only [m]
      rcases le_total (p w - ρ) 0 with h | h
      · rw [max_eq_left h]
        linarith
      · rw [max_eq_right h]
        linarith
    rw [← hscale] at h1
    have h2 : 0 < l j ((m w)⁻¹ • w) / l j 0 := by linarith
    exact (div_pos_iff_of_pos_right (h0 j)).1 h2

/-- The coordinates of a flat disc are continuous. -/
theorem continuous_flatCoords (C : Fin 4 → ℝ) (k : Fin 4) :
    Continuous fun w : ℝ × ℝ => flatCoords C w.1 w.2 k := by
  fin_cases k <;> simp [flatCoords, flatSol] <;> fun_prop

/-- The coordinates of a flat disc are affine. -/
theorem flatCoords_mul (C : Fin 4 → ℝ) (s a b : ℝ) (k : Fin 4) :
    flatCoords C (s * a) (s * b) k = (1 - s) * flatCoords C 0 0 k + s * flatCoords C a b k := by
  fin_cases k <;> simp [flatCoords, flatSol] <;> ring

/-- A flat disc crosses the edge between its ends. -/
theorem flatCoords_zero_pos {C : Fin 4 → ℝ} (h0 : C 0 < 0) (h1 : 0 < C 1) :
    0 < flatCoords C 0 0 0 ∧ 0 < flatCoords C 0 0 1 := by
  have hd : 0 < C 1 - C 0 := by linarith
  have hs : flatSol C 0 0 = -C 0 / (C 1 - C 0) := by simp [flatSol]
  constructor <;> simp only [flatCoords, hs] <;> simp
  · rw [div_lt_one hd]
    linarith
  · exact div_pos (by linarith) hd

/-- **The tube of the model lies in a cube at the edge.** -/
theorem exists_edgeCube (h : IsTubeData π c d r) : ∃ g : I × I × I → stdSimplex ℝ (Fin 4),
    IsEdgeCube π {z | affineValue c z = 0} {z | affineValue d z = 0} g ∧
      tubedDiscs {z | affineValue c z = 0} {z | affineValue d z = 0} g = tubedModel π c d r := by
  have hT := isTube_of_isTubeData h
  have hr := hT.fst.radius_pos
  have hc : c (π 1) - c (π 0) ≠ 0 := by linarith [h.2.1, h.2.2.1]
  have hd : d (π 1) - d (π 0) ≠ 0 := by linarith [h.2.2.2.1, h.2.2.2.2.1]
  set C := c ∘ π
  set D := d ∘ π
  -- the square is shrunk to a part over which both discs are inside
  let l : Bool × Bool → ℝ × ℝ → ℝ := fun j w =>
    flatCoords (if j.1 then C else D) (4 * r * w.1) (4 * r * w.2) (if j.2 then 0 else 1)
  let B : Set (ℝ × ℝ) := {w | (w.1 - 1 / 2) ^ 2 + (w.2 - 1 / 2) ^ 2 ≤ 1 / 16}
  have hB : IsCompact B := by
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun w hw => ?_
    have hw' : (w.1 - 1 / 2) ^ 2 + (w.2 - 1 / 2) ^ 2 ≤ 1 / 16 := hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (w.1 - 1 / 2), sq_nonneg (w.2 - 1 / 2)]
  obtain ⟨θ, hθ, hθ0, hθB, hθi, hθl⟩ := exists_shrink (l := l)
    (fun j => (continuous_flatCoords _ _).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ => (4 * r * w.1, 4 * r * w.2)))
    (fun j s w => by
      simp only [l, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        mul_zero, mul_left_comm _ s, flatCoords_mul _ s])
    (fun j => by
      simp only [l, Prod.fst_zero, Prod.snd_zero, mul_zero]
      have h1 := flatCoords_zero_pos hT.fst.neg hT.fst.pos
      have h2 := flatCoords_zero_pos hT.snd.neg hT.snd.pos
      obtain ⟨i, j⟩ := j
      cases i <;> cases j
      exacts [h2.2, h2.1, h1.2, h1.1]) hB
    (fun w hw j => by
      have hw' : (4 * r * w.1 - 2 * r) ^ 2 + (4 * r * w.2 - 2 * r) ^ 2 ≤ r ^ 2 := by
        have hw' : (w.1 - 1 / 2) ^ 2 + (w.2 - 1 / 2) ^ 2 ≤ 1 / 16 := hw
        calc _ = 16 * r ^ 2 * ((w.1 - 1 / 2) ^ 2 + (w.2 - 1 / 2) ^ 2) := by ring
          _ ≤ 16 * r ^ 2 * (1 / 16) := by gcongr
          _ = r ^ 2 := by ring
      simp only [l]
      split_ifs
      exacts [hT.fst.inner _ _ hw' _, hT.fst.inner _ _ hw' _, hT.snd.inner _ _ hw' _,
        hT.snd.inner _ _ hw' _])
  let a : I × I × I → ℝ := fun p => 4 * r * (θ (p.1, p.2.1) * p.1)
  let b : I × I × I → ℝ := fun p => 4 * r * (θ (p.1, p.2.1) * p.2.1)
  have ha : ∀ p, 0 ≤ a p := fun p => mul_nonneg (by positivity) (mul_nonneg (hθ0 _).le p.1.2.1)
  have hb : ∀ p, 0 ≤ b p := fun p => mul_nonneg (by positivity) (mul_nonneg (hθ0 _).le p.2.1.2.1)
  have hpos : ∀ p, (0 < flatCoords C (a p) (b p) 0 ∧ 0 < flatCoords C (a p) (b p) 1) ∧
      0 < flatCoords D (a p) (b p) 0 ∧ 0 < flatCoords D (a p) (b p) 1 := fun p =>
    ⟨⟨hθl (p.1, p.2.1) (true, true), hθl (p.1, p.2.1) (true, false)⟩,
      hθl (p.1, p.2.1) (false, true), hθl (p.1, p.2.1) (false, false)⟩
  have hCk : ∀ p k, 0 ≤ flatCoords C (a p) (b p) k := fun p k => by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [(hpos p).1.1.le, (hpos p).1.2.le, ha p, hb p]
  have hDk : ∀ p k, 0 ≤ flatCoords D (a p) (b p) k := fun p k => by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    exacts [(hpos p).2.1.le, (hpos p).2.2.le, ha p, hb p]
  let v : I × I × I → Fin 4 → ℝ := fun p k =>
    (1 - p.2.2) * flatCoords C (a p) (b p) k + p.2.2 * flatCoords D (a p) (b p) k
  have hv : ∀ p, (fun i => v p (π.symm i)) ∈ stdSimplex ℝ (Fin 4) := fun p =>
    ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.2 p.2.2.2.2) (hCk p _))
      (mul_nonneg p.2.2.2.1 (hDk p _)), by
      rw [Equiv.sum_comp π.symm (v p)]
      simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, sum_flatCoords]
      ring⟩
  let g : I × I × I → stdSimplex ℝ (Fin 4) := fun p => ⟨_, hv p⟩
  have hg : ∀ p k, (g p : Fin 4 → ℝ) (π k) = v p k := fun p k =>
    congrArg (v p) (π.symm_apply_apply k)
  have hg2 : ∀ p, (g p : Fin 4 → ℝ) (π 2) = a p := fun p => by
    rw [hg]
    simp [v, flatCoords]
    ring
  have hg3 : ∀ p, (g p : Fin 4 → ℝ) (π 3) = b p := fun p => by
    rw [hg]
    simp [v, flatCoords]
    ring
  have hg1 : ∀ p, (g p : Fin 4 → ℝ) (π 1) =
      (1 - p.2.2) * flatSol C (a p) (b p) + p.2.2 * flatSol D (a p) (b p) := fun p => hg p 1
  have hne : ∀ p, flatSol D (a p) (b p) - flatSol C (a p) (b p) ≠ 0 := fun p =>
    sub_ne_zero.2 (hT.apart _ _ (hCk p)).symm
  have hcv : ∀ p, affineValue c (g p) = (c (π 1) - c (π 0)) *
      (p.2.2 * (flatSol D (a p) (b p) - flatSol C (a p) (b p))) := fun p => by
    rw [affineValue_eq_mul π c hc, hg1, hg2, hg3]
    ring
  have hdv : ∀ p, affineValue d (g p) = (d (π 1) - d (π 0)) *
      ((p.2.2 - 1) * (flatSol D (a p) (b p) - flatSol C (a p) (b p))) := fun p => by
    rw [affineValue_eq_mul π d hd, hg1, hg2, hg3]
    ring
  have hab : Continuous fun p : I × I × I => (a p, b p) := by fun_prop
  have hcube : IsEdgeCube π {z | affineValue c z = 0} {z | affineValue d z = 0} g := by
    refine ⟨Continuous.subtype_mk (continuous_pi fun i => ?_) _, fun p q e => ?_, fun p i => ?_,
      fun p => ?_, fun p => ?_⟩
    · exact ((continuous_const.sub (by fun_prop)).mul ((continuous_flatCoords C _).comp hab)).add
        (Continuous.mul (by fun_prop) ((continuous_flatCoords D _).comp hab))
    · have e2 : a p = a q := by rw [← hg2, ← hg2, e]
      have e3 : b p = b q := by rw [← hg3, ← hg3, e]
      have e1 := hcv p
      rw [e, hcv q, ← e2, ← e3, mul_right_inj' hc, mul_left_inj' (hne p)] at e1
      have hr4 : 4 * r ≠ 0 := by positivity
      have hw := hθi (Prod.ext (mul_left_cancel₀ hr4 e2) (mul_left_cancel₀ hr4 e3) :
        θ (p.1, p.2.1) • ((p.1 : ℝ), (p.2.1 : ℝ)) = θ (q.1, q.2.1) • ((q.1 : ℝ), (q.2.1 : ℝ)))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hw))
        (Prod.ext (Subtype.ext (congrArg Prod.snd hw)) (Subtype.ext e1.symm))
    · obtain ⟨k, rfl⟩ := π.surjective i
      simp only [π.injective.eq_iff]
      have hr4 : 4 * r ≠ 0 := by positivity
      obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · have : 0 < (g p : Fin 4 → ℝ) (π 0) := by
          rw [hg]
          rcases p.2.2.2.1.eq_or_lt with h0 | h0
          · simp only [v, ← h0, sub_zero, one_mul, zero_mul, add_zero, (hpos p).1.1]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 p.2.2.2.2) (hpos p).1.1.le)
              (mul_pos h0 (hpos p).2.1)
        simp [this.ne']
      · have : 0 < (g p : Fin 4 → ℝ) (π 1) := by
          rw [hg]
          rcases p.2.2.2.1.eq_or_lt with h0 | h0
          · simp only [v, ← h0, sub_zero, one_mul, zero_mul, add_zero, (hpos p).1.2]
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 p.2.2.2.2) (hpos p).1.2.le)
              (mul_pos h0 (hpos p).2.2)
        simp [this.ne']
      · rw [hg2]
        simp [a, hr.ne', (hθ0 _).ne']
      · rw [hg3]
        simp [b, hr.ne', (hθ0 _).ne']
    · rw [mem_ofPred_eq, hcv, mul_eq_zero, or_iff_right hc, mul_eq_zero, or_iff_left (hne p)]
      simp
    · rw [mem_ofPred_eq, hdv, mul_eq_zero, or_iff_right hd, mul_eq_zero, or_iff_left (hne p),
        sub_eq_zero]
      simp
  refine ⟨g, hcube, ?_⟩
  have hsmall : ∀ p : I × I × I, axisDistSq p ≤ 1 / 16 → a p = 4 * r * p.1 ∧ b p = 4 * r * p.2.1 :=
    fun p hp => by
      have h1 : θ (p.1, p.2.1) = 1 := hθB _ hp
      simp only [a, b, h1, one_mul, and_self]
  have himg := tubedDiscs_eq_image (f := g) (g := g) (c := c) (d := d) (π := π) hr
    (Homeomorph.refl _) (fun p hp => ⟨rfl, (hg2 p).trans (hsmall p hp).1,
      (hg3 p).trans (hsmall p hp).2, ?_⟩) fun z x y hxy h2 h3 hz => ?_
  · simpa using himg
  · rw [hcv, hdv]
    have h1 : 0 < c (π 1) - c (π 0) := by linarith [h.2.1, h.2.2.1]
    have h2 : 0 < d (π 1) - d (π 0) := by linarith [h.2.2.2.1, h.2.2.2.2.1]
    have h3 := mul_nonneg p.2.2.2.1 (sub_nonneg.2 p.2.2.2.2)
    have h4 := mul_nonneg (mul_nonneg (mul_pos h1 h2).le h3)
      (sq_nonneg (flatSol D (a p) (b p) - flatSol C (a p) (b p)))
    linarith
  · have hp := hsmall (x, y, 0) hxy
    have hs := hne (x, y, 0)
    rw [affineValue_eq_mul π c hc, affineValue_eq_mul π d hd, h2, h3] at hz
    rw [hp.1, hp.2] at hs
    set S := flatSol C (4 * r * x) (4 * r * y)
    set T := flatSol D (4 * r * x) (4 * r * y)
    obtain ⟨t, ht⟩ : ∃ t, (z : Fin 4 → ℝ) (π 1) - S = t * (T - S) :=
      ⟨_, (div_mul_cancel₀ _ hs).symm⟩
    have hcd : 0 < (c (π 1) - c (π 0)) * (d (π 1) - d (π 0)) * (T - S) ^ 2 := by
      have h1 : 0 < c (π 1) - c (π 0) := by linarith [h.2.1, h.2.2.1]
      have h2 : 0 < d (π 1) - d (π 0) := by linarith [h.2.2.2.1, h.2.2.2.2.1]
      positivity
    have hz' : (c (π 1) - c (π 0)) * (d (π 1) - d (π 0)) * (T - S) ^ 2 * (t * (t - 1)) ≤ 0 := by
      refine le_trans (le_of_eq ?_) hz
      rw [ht, show (z : Fin 4 → ℝ) (π 1) - T = (t - 1) * (T - S) by linarith]
      ring
    have ht' := nonpos_of_mul_nonpos_right hz' hcd
    have htI : t ∈ I := by constructor <;> by_contra hlt <;> nlinarith [not_le.1 hlt]
    obtain ⟨e2, e3⟩ := hsmall (x, y, ⟨t, htI⟩) hxy
    refine ⟨⟨t, htI⟩, ext_of_perm π ?_ ((hg2 _).trans (e2.trans h2.symm))
      ((hg3 _).trans (e3.trans h3.symm))⟩
    rw [hg1, e2, e3]
    show (1 - t) * S + t * T = _
    linarith

/-- **The tubed pieces are the annuli obtained from two disjoint normal discs by attaching a tube
parallel to an edge.**  The tube lies in a cube along the edge between the two discs. -/
theorem isTubedPiece_iff : IsTubedPiece A ↔ ∃ (D E : Set (stdSimplex ℝ (Fin 4)))
    (π : Equiv.Perm (Fin 4)) (f : I × I × I → stdSimplex ℝ (Fin 4)), IsNormalDisc D ∧
      IsNormalDisc E ∧ Disjoint D E ∧ IsEdgeCube π D E f ∧ A = tubedDiscs D E f := by
  constructor
  · rintro ⟨φ, π, c, d, r, hφ, h, rfl⟩
    obtain ⟨g, hg, hgA⟩ := exists_edgeCube h
    refine ⟨_, _, π, φ ∘ g, ⟨φ, c, hφ, fun i => (h.1 i).1, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, rfl⟩,
      ⟨φ, d, hφ, fun i => (h.1 i).2, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2.1⟩, rfl⟩,
      (disjoint_image_iff φ.injective).2 (Set.disjoint_left.2 h.2.2.2.2.2.1), hg.image hφ, ?_⟩
    rw [← image_tubedDiscs, hgA]
  · rintro ⟨D, E, π, f, hD, hE, hd, hf, rfl⟩
    exact hf.isTubedPiece hD hE hd

end NormalSurface.Checks
