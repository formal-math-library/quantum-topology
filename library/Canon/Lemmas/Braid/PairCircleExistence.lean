/-
Every simple closed curve around two punctures of the disc comes from the circle of a pair.
-/
import Canon.Lemmas.Braid.PairCircleTransport
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.DiscMove
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Manifold.MovePoints

/-!
# Every curve around two punctures

Every simple closed curve in the punctured disc that has exactly two of the punctures in its inside
is carried by a homeomorphism of the punctured disc to the small circle around two neighbouring
punctures.

## Main results

* `Braid.exists_image_pairCircle_eq`: such a homeomorphism.
-/

noncomputable section

open Metric Set Jordan

open scoped Manifold

namespace Braid

/-- A finite set in a connected open set of the plane moves to any other with equally many
points. -/
theorem exists_homeomorph_image_finite_eq {W S T : Set ℂ} (hW : IsOpen W) (hW' : IsPreconnected W)
    (hS : S.Finite) (hT : T.Finite) (hSW : S ⊆ W) (hTW : T ⊆ W) (h : S.ncard = T.ncard) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z ∉ W, k z = z) ∧ k '' S = T := by
  have := hS.to_subtype
  have := hT.to_subtype
  obtain ⟨e⟩ := Finite.card_eq.1 h
  obtain ⟨φ, hφ, hφW, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.finrank_real_complex]; norm_num) hW hW'
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (x := fun s : S => (s : ℂ))
    (y := fun s : S => (e s : ℂ)) Subtype.val_injective (Subtype.val_injective.comp e.injective)
    (fun s => hSW s.2) fun s => hTW (e s).2
  refine ⟨φ.toHomeomorph, hφW, ?_⟩
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h1 : φ s = e ⟨s, hs⟩ := hφ ⟨s, hs⟩
    change φ s ∈ T
    rw [h1]
    exact (e ⟨s, hs⟩).2
  · intro hw
    refine ⟨e.symm ⟨w, hw⟩, (e.symm ⟨w, hw⟩).2, ?_⟩
    have h1 := hφ (e.symm ⟨w, hw⟩)
    rwa [e.apply_symm_apply] at h1

/-- A homeomorphism of the plane that moves only points of the open disc and keeps the punctures
gives one of the punctured disc. -/
theorem exists_discHomeoGroup_eq {P : Finset (ball (0 : ℂ) 1)} {k : ℂ ≃ₜ ℂ}
    (hk : ∀ z ∉ ball (0 : ℂ) 1, k z = z) (hP : ∀ z, k z ∈ punctures P ↔ z ∈ punctures P) :
    ∃ g : discHomeoGroup P, ∀ z, (g.1 z : ℂ) = k z := by
  have key : ∀ l : ℂ ≃ₜ ℂ, (∀ z ∉ ball (0 : ℂ) 1, l z = z) → ∀ z ∈ closedBall (0 : ℂ) 1,
      l z ∈ closedBall (0 : ℂ) 1 := fun l hl z hz => by
    by_contra hc
    have h1 := l.injective (hl (l z) fun h => hc (ball_subset_closedBall h))
    exact hc (by rw [h1]; exact hz)
  have hk' : ∀ z ∉ ball (0 : ℂ) 1, k.symm z = z := fun z hz => by
    rw [k.symm_apply_eq, hk z hz]
  refine ⟨⟨{ toFun := fun z => ⟨k z, key k hk z z.2⟩
             invFun := fun z => ⟨k.symm z, key k.symm hk' z z.2⟩
             left_inv := fun z => Subtype.ext (k.symm_apply_apply z)
             right_inv := fun z => Subtype.ext (k.apply_symm_apply z)
             continuous_toFun := by fun_prop
             continuous_invFun := by fun_prop }, fun z hz => Subtype.ext (hk z ?_),
    fun z => hP z⟩, fun z => rfl⟩
  rw [mem_ball_zero_iff, hz]
  exact lt_irrefl 1

/-- The open disc without a smaller closed disc is connected. -/
theorem isPreconnected_ball_diff_closedBall {m : ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (h : ρ < ρ')
    (hm : closedBall m ρ' ⊆ ball (0 : ℂ) 1) : IsPreconnected (ball (0 : ℂ) 1 \ closedBall m ρ) := by
  have hsph : sphere m ρ' ⊆ ball (0 : ℂ) 1 \ closedBall m ρ := fun z hz =>
    ⟨hm (sphere_subset_closedBall hz), fun hz' =>
      absurd (mem_closedBall.1 hz') (not_le.2 (by rwa [mem_sphere.1 hz]))⟩
  have hx : m + (ρ' : ℂ) ∈ sphere m ρ' := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (hρ.trans h).le]
  refine isPreconnected_of_forall (m + ρ') fun y hy => ?_
  have hy0 : ρ < ‖y - m‖ := not_le.1 fun hc => hy.2 (mem_closedBall_iff_norm.2 hc)
  have hy1 : 0 < ‖y - m‖ := hρ.trans hy0
  have hρ' : 0 < ρ' := hρ.trans h
  -- the point of the ray through `y` on the circle
  let w : ℂ := m + ((ρ' / ‖y - m‖ : ℝ) : ℂ) * (y - m)
  have hw : w ∈ sphere m ρ' := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy1.ne']
  refine ⟨segment ℝ y w ∪ sphere m ρ', union_subset (fun z hz => ⟨?_, ?_⟩) hsph, Or.inr hx,
    Or.inl (left_mem_segment ℝ _ _), ?_⟩
  · exact (convex_ball (0 : ℂ) 1).segment_subset hy.1 (hsph hw).1 hz
  · rw [segment_eq_image'] at hz
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
    have e : y + θ • (w - y) - m = ((1 - θ + θ * (ρ' / ‖y - m‖) : ℝ) : ℂ) * (y - m) := by
      simp only [w, Complex.real_smul]
      push_cast
      ring
    have h0 : 0 ≤ θ * (ρ' / ‖y - m‖) := by positivity
    rw [mem_closedBall_iff_norm, not_le, e, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), add_mul, mul_assoc, div_mul_cancel₀ _ hy1.ne']
    rcases le_total θ (1 / 2) with h2 | h2 <;> nlinarith
  · exact IsPreconnected.union w (right_mem_segment ℝ _ _) hw (convex_segment _ _).isPreconnected
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _)

/-- The punctures in the disc of a pair. -/
theorem closedBall_inter_punctures {n : ℕ} {j : ℕ} (hj : j < n - 1) :
    closedBall (standardMid n j : ℂ) (2 / ((n : ℝ) + 1)) ∩ punctures (standardPunctures n) =
      {(standardCoord n j : ℂ), (standardCoord n (j + 1) : ℂ)} := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  ext z
  rw [mem_inter_iff, mem_closedBall_iff_norm, mem_punctures_standardPunctures, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨h, l, rfl⟩
    rw [norm_standardCoord_sub_standardMid, div_le_div_iff_of_pos_right hn, abs_le] at h
    have h1 : (l : ℕ) ≤ j + 1 := by
      have : ((l : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.1 this
      omega
    have h2 : j ≤ (l : ℕ) := by
      have : (j : ℝ) < ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.1 this
      omega
    rcases Nat.lt_or_ge j l with h3 | h3
    · exact Or.inr (by rw [show (l : ℕ) = j + 1 by omega])
    · exact Or.inl (by rw [show (l : ℕ) = j by omega])
  · have h3 : ∀ l : ℕ, l = j ∨ l = j + 1 → ‖(standardCoord n l : ℂ) - (standardMid n j : ℂ)‖ ≤
        2 / ((n : ℝ) + 1) := fun l hl => by
      rw [norm_standardCoord_sub_standardMid]
      gcongr
      rcases hl with rfl | rfl
      · norm_num
      · push_cast
        norm_num
    rintro (rfl | rfl)
    · exact ⟨h3 j (Or.inl rfl), ⟨j, by omega⟩, rfl⟩
    · exact ⟨h3 (j + 1) (Or.inr rfl), ⟨j + 1, by omega⟩, rfl⟩

/-- The punctures are finitely many. -/
theorem finite_punctures (P : Finset (ball (0 : ℂ) 1)) : (punctures P).Finite :=
  P.finite_toSet.image _

/-- **Every curve around two punctures.**  A simple closed curve in the open disc that passes
through no puncture and has exactly two of them in its inside is the image of the circle around the
punctures `j` and `j + 1` under a homeomorphism of the punctured disc. -/
theorem exists_image_pairCircle_eq {n : ℕ} {J : Set ℂ} (hJ : IsJordanCurve J)
    (hJ1 : J ⊆ ball 0 1) (hJP : Disjoint J (punctures (standardPunctures n)))
    (h2 : (inside J ∩ punctures (standardPunctures n)).ncard = 2) (j : Fin (n - 1)) :
    ∃ g : discHomeoGroup (standardPunctures n),
      (fun z => (g.1 z : ℂ)) '' pairCircle n j = J := by
  set P := punctures (standardPunctures n) with hPdef
  have hPf : P.Finite := finite_punctures _
  have hPb : P ⊆ ball 0 1 := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  set m : ℂ := ((standardMid n j : ℝ) : ℂ) with hm
  set ρ : ℝ := 2 / ((n : ℝ) + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- a larger disc about the centre
  have hlarge : closedBall m (5 / 2 / ((n : ℝ) + 1)) ⊆ ball (0 : ℂ) 1 := fun z hz => by
    have h3 := norm_standardMid_add_le j.isLt (le_refl (3 / ((n : ℝ) + 1)))
    have h4 : 5 / 2 / ((n : ℝ) + 1) < 3 / ((n : ℝ) + 1) := by gcongr; norm_num
    have h5 := norm_sub_norm_le z m
    have h6 := mem_closedBall_iff_norm.1 hz
    rw [mem_ball_zero_iff]
    linarith
  have hρ5 : ρ < 5 / 2 / ((n : ℝ) + 1) := by rw [hρdef]; gcongr; norm_num
  have hBsub : closedBall m ρ ⊆ ball (0 : ℂ) 1 := (closedBall_subset_closedBall hρ5.le).trans hlarge
  -- the curve bounds an embedded disc
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hJΨ : J = Ψ.symm '' sphere 0 1 := by
    rw [← hΨ, ← image_comp, Ψ.symm_comp_self, image_id]
  have hin : inside J = Ψ.symm '' ball 0 1 := by
    rw [hJΨ]
    exact inside_image_sphere Ψ.symm.continuous.continuousOn Ψ.symm.injective.injOn
  have hcl : Ψ.symm '' closedBall 0 1 ⊆ ball (0 : ℂ) 1 := by
    rw [← ball_union_sphere, image_union, ← hin, ← hJΨ]
    exact union_subset (hJ.inside_subset_ball (hJ1.trans ball_subset_closedBall)) hJ1
  -- it moves to the disc of the pair
  have haff : (fun z : ℂ => m + ρ * z) '' closedBall 0 1 = closedBall m ρ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hx)
    · intro hz
      obtain ⟨x, hx⟩ := exists_coord hρ (mem_closedBall_iff_norm.1 hz)
      exact ⟨x, x.2, hx⟩
  obtain ⟨k, hk, hk'⟩ := exists_homeomorph_image_disc_eq (U := ball (0 : ℂ) 1) isOpen_ball
    (convex_ball _ _).isPreconnected (γ := Ψ.symm) (γ' := fun z => m + ρ * z)
    Ψ.symm.continuous.continuousOn Ψ.symm.injective.injOn hcl (by fun_prop)
    (fun x _ y _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel h))
    (haff ▸ hBsub)
  rw [haff] at hk'
  have hkin : k '' inside J = ball m ρ := by
    rw [hin, ← interior_closedBall m hρ.ne', ← hk', ← interior_closedBall (0 : ℂ) one_ne_zero,
      Ψ.symm.image_interior, k.image_interior]
  have hkJ : k '' J = sphere m ρ := by
    rw [hJΨ, ← frontier_closedBall m hρ.ne', ← hk', ← frontier_closedBall (0 : ℂ) one_ne_zero,
      Ψ.symm.image_frontier, k.image_frontier]
  -- the punctures inside and outside the curve
  have hkP : k '' P ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hc
    exact hc (by rw [k.injective (hk _ hc)]; exact hPb hz)
  have hQ := closedBall_inter_punctures j.isLt
  rw [← hPdef, ← hm, ← hρdef] at hQ
  have hQb : closedBall m ρ ∩ P ⊆ ball m ρ := by
    rw [hQ]
    have h3 : 1 / ((n : ℝ) + 1) < ρ := by rw [hρdef]; gcongr; norm_num
    rintro _ (rfl | rfl)
    · rw [mem_ball_iff_norm, hm, norm_standardCoord_sub_standardMid]
      norm_num
      simpa using h3
    · rw [mem_ball_iff_norm, hm, norm_standardCoord_sub_standardMid]
      push_cast
      norm_num
      simpa using h3
  have hQ2 : (closedBall m ρ ∩ P).ncard = 2 := by
    rw [hQ]
    refine ncard_pair fun h => ?_
    have h4 := Complex.ofReal_injective h
    rw [standardCoord, standardCoord, div_left_inj' hn.ne'] at h4
    push_cast at h4
    linarith
  obtain ⟨φ₁, h11, h12⟩ := exists_homeomorph_image_finite_eq (W := ball m ρ)
    (S := k '' (inside J ∩ P)) (T := closedBall m ρ ∩ P) isOpen_ball
    (convex_ball _ _).isPreconnected ((hPf.inter_of_right _).image _) (hPf.inter_of_right _)
    (by rw [← hkin]; exact image_mono inter_subset_left) hQb
    (by rw [ncard_image_of_injective _ k.injective, h2, hQ2])
  have hout : (P \ inside J).ncard = (P \ closedBall m ρ).ncard := by
    have h3 := ncard_inter_add_ncard_sdiff_eq_ncard P (inside J) hPf
    have h4 := ncard_inter_add_ncard_sdiff_eq_ncard P (closedBall m ρ) hPf
    rw [inter_comm, h2] at h3
    rw [inter_comm, hQ2] at h4
    omega
  obtain ⟨φ₂, h21, h22⟩ := exists_homeomorph_image_finite_eq (W := ball (0 : ℂ) 1 \ closedBall m ρ)
    (S := k '' (P \ inside J)) (T := P \ closedBall m ρ) (isOpen_ball.sdiff isClosed_closedBall)
    (isPreconnected_ball_diff_closedBall hρ hρ5 hlarge) (hPf.sdiff.image _) hPf.sdiff
    (by
      rintro _ ⟨z, ⟨hz, hzJ⟩, rfl⟩
      refine ⟨hkP ⟨z, hz, rfl⟩, fun hc => ?_⟩
      rw [← ball_union_sphere, ← hkin, ← hkJ, ← image_union, k.injective.mem_set_image] at hc
      exact hc.elim hzJ fun h => disjoint_left.1 hJP h hz)
    (sdiff_subset_sdiff_left hPb) (by rw [ncard_image_of_injective _ k.injective, hout])
  -- the composite keeps the punctures and carries the curve to the circle
  let H : ℂ ≃ₜ ℂ := k.trans (φ₁.trans φ₂)
  have hH : ∀ z ∉ ball (0 : ℂ) 1, H z = z := fun z hz => by
    change φ₂ (φ₁ (k z)) = z
    rw [hk z hz, h11 z fun h => hz (hBsub (ball_subset_closedBall h)), h21 z fun h => hz h.1]
  have hfix : ∀ z ∈ closedBall m ρ, φ₂ z = z := fun z hz => h21 z fun h => h.2 hz
  have hHP : H '' P = P := by
    rw [← inter_union_sdiff P (inside J), inter_comm, image_union]
    have e1 : H '' (inside J ∩ P) = closedBall m ρ ∩ P := by
      change (φ₂ ∘ φ₁ ∘ k) '' (inside J ∩ P) = _
      rw [image_comp, image_comp, h12]
      refine (image_congr (g := id) fun z hz => hfix z hz.1).trans (image_id _)
    have e2 : H '' (P \ inside J) = P \ closedBall m ρ := by
      change (φ₂ ∘ φ₁ ∘ k) '' (P \ inside J) = _
      rw [image_comp, image_comp, ← h22]
      refine congrArg _ ((image_congr (g := id) ?_).trans (image_id _))
      rintro _ ⟨z, ⟨hz, hzJ⟩, rfl⟩
      exact h11 _ fun h => hzJ (by rwa [← hkin, k.injective.mem_set_image] at h)
    rw [e1, e2, inter_comm, inter_union_sdiff, inter_comm, inter_union_sdiff]
  have hHJ : H '' J = sphere m ρ := by
    change (φ₂ ∘ φ₁ ∘ k) '' J = _
    rw [image_comp, image_comp, hkJ]
    have e1 : φ₁ '' sphere m ρ = sphere m ρ := (image_congr (g := id) fun z hz => h11 z fun h =>
      (mem_ball.1 h).ne (mem_sphere.1 hz)).trans (image_id _)
    rw [e1]
    exact (image_congr (g := id) fun z hz => hfix z (sphere_subset_closedBall hz)).trans
      (image_id _)
  obtain ⟨g, hg⟩ := exists_discHomeoGroup_eq (P := standardPunctures n) hH fun z => by
    rw [← hPdef]
    conv_lhs => rw [← hHP]
    exact H.injective.mem_set_image
  refine ⟨g⁻¹, ?_⟩
  change (fun z => (g.1.symm z : ℂ)) '' pairCircle n j = J
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h3 : H (g.1.symm z) ∈ H '' J := by
      rw [hHJ, ← hg, g.1.apply_symm_apply]
      exact mem_sphere_iff_norm.2 hz
    exact H.injective.mem_set_image.1 h3
  · intro hw
    let w' : closedBall (0 : ℂ) 1 := ⟨w, ball_subset_closedBall (hJ1 hw)⟩
    refine ⟨g.1 w', ?_, congrArg Subtype.val (g.1.symm_apply_apply w')⟩
    change ‖(g.1 w' : ℂ) - _‖ = _
    rw [hg]
    exact mem_sphere_iff_norm.1 (hHJ ▸ mem_image_of_mem H hw)

end Braid
