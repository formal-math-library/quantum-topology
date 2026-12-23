import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Canon.Lemmas.Riemannian.Elliptisation.InfiniteGroup
import Canon.Manifold3.Irreducible

/-!
# Nonseparating spheres meet a null-homologous core at least twice

A sphere off the core bounds a ball if the complement of the core is irreducible, so it separates.
A sphere that meets a thin tube in one meridian disc is crossed once by the core, and so gives a map
to the circle that turns along the core.

## Main results

* `Canon.SpherePair.one_lt_card_of_isPreconnected_compl`
-/

noncomputable section

open Set Metric Filter Topology Function

namespace Canon.SpherePair

variable {M : Type*} [TopologicalSpace M] {f : Circle × ℂ → M}
  {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}

/-- Near a compact set off the middle of a collar there is a thin band of the collar that misses
it. -/
theorem exists_band_disjoint (hc : IsOpenEmbedding c) {K : Set M} (hK : IsClosed K)
    (hd : ∀ y, c (y, 0) ∉ K) : ∃ a > 0, ∀ y t, |t| ≤ a → c (y, t) ∉ K := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      c (y, t) ∉ K := isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
    ContinuousAt.preimage_mem_nhds (x := ((0 : ℝ), y))
      (hc.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
      (hK.isOpen_compl.mem_nhds (hd y))
  obtain ⟨a, ha, hb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨a / 2, by linarith, fun y t ht => hb ?_ y (mem_univ y)⟩
  rw [Real.dist_eq, sub_zero]
  linarith

/-- A sphere off the core of a tube with irreducible complement separates. -/
theorem not_isPreconnected_compl_of_disjoint [T2Space M] (hf : Continuous f)
    (hirr : Manifold3.IsIrreducible ↥(coreCircle f)ᶜ) (hc : IsOpenEmbedding c)
    (hd : ∀ y, c (y, 0) ∉ coreCircle f) : ¬ IsPreconnected (range fun y => c (y, 0))ᶜ := by
  have hK : IsClosed (coreCircle f) :=
    (isCompact_range (hf.comp (continuous_id.prodMk continuous_const))).isClosed
  obtain ⟨a, ha, hb⟩ := exists_band_disjoint hc hK hd
  let sq : ℝ → ℝ := fun t => a * (Homeomorph.unitBall (E := ℝ) t : ℝ)
  have hsq : IsOpenEmbedding sq :=
    (Homeomorph.mulLeft₀ a ha.ne').isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hsqa : ∀ t, |sq t| ≤ a := fun t => by
    have h := (Homeomorph.unitBall (E := ℝ) t).2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
    simp only [sq, abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le h.le
  have hsq0 : sq 0 = 0 := by simp [sq]
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ↥(coreCircle f)ᶜ :=
    fun q => ⟨c (q.1, sq q.2), hb q.1 _ (hsqa q.2)⟩
  have hdo : IsOpenEmbedding d :=
    IsOpenEmbedding.of_comp d hK.isOpen_compl.isOpenEmbedding_subtypeVal
      (hc.comp (IsOpenEmbedding.id.prodMap hsq))
  obtain ⟨g, hg, hgo, hgs⟩ := hirr d hdo
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set A := range fun y => c (y, 0)
  set i : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := fun x => (g x : M)
  have hi : Injective i := Subtype.val_injective.comp hg.injective
  set U := i '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hU : IsOpen U := by
    rw [show U = Subtype.val '' (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) from
      (image_image _ _ _).symm]
    exact hK.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hgo
  have hB : IsClosed (range i) :=
    (isCompact_range (continuous_subtype_val.comp hg.continuous)).isClosed
  have hA : i '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = A := by
    rw [show i '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      Subtype.val '' (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) from
      (image_image _ _ _).symm, hgs, ← range_comp]
    exact congrArg range (funext fun y => by simp [d, hsq0])
  intro hpre
  obtain ⟨x, hx, hxU, hxB⟩ := hpre U (range i)ᶜ hU hB.isOpen_compl
    (fun x hx => by
      by_contra h
      rw [mem_union, not_or, notMem_compl_iff] at h
      obtain ⟨⟨x, rfl⟩, h⟩ := And.intro h.2 h.1
      rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h1 | h1
      · exact h ⟨x, h1, rfl⟩
      · exact hx (hA ▸ ⟨x, h1, rfl⟩))
    (by
      refine ⟨i ⟨0, by simp⟩, fun h => ?_, ⟨0, by simp⟩, by simp, rfl⟩
      rw [← hA] at h
      obtain ⟨z, hz, hzi⟩ := h
      rw [hi hzi] at hz
      simp at hz)
    ⟨f (1, 0), fun ⟨y, hy⟩ => hd y ⟨1, hy.symm⟩, fun ⟨z, hz⟩ => (g z).2 ⟨1, hz.symm⟩⟩
  exact hxB (image_subset_range _ _ hxU)

/-- A window about a crossing point, open in the ambient space and meeting the middle of the
collar in one slice, has its two halves on opposite sides. -/
theorem exists_opposite_sides (hc : IsOpenEmbedding c) {ψ : ℝ × ℂ → M} (hψc : Continuous ψ)
    (hψo : IsOpenMap ψ) {y₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h0 : ψ 0 = c (y₀, 0))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmid : ∀ p ∈ ball (0 : ℝ × ℂ) ρ, ψ p ∈ range (fun y => c (y, 0)) ↔ p.1 = 0) :
    ∃ (r : ℝ) (T : ℝ → ℝ), 0 < r ∧ r ≤ ρ ∧ ContinuousOn T (Icc (-r) r) ∧ T (-r) * T r < 0 ∧
      ∀ s ∈ Icc (-r) r, ∃ y, ψ (s, 0) = c (y, T s) := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hψc.continuousAt.preimage_mem_nhds
    (hc.isOpen_range.mem_nhds (show ψ 0 ∈ range c from h0 ▸ mem_range_self _)))
  set e := min η ρ
  have he : 0 < e := lt_min hη hρ
  set B := ball (0 : ℝ × ℂ) e
  let side : M → ℝ := Function.extend c Prod.snd fun _ => 1
  have hside : ∀ q, side (c q) = q.2 := fun q => hc.injective.extend_apply _ _ q
  let G : ℝ × ℂ → ℝ := side ∘ ψ
  have hGc : ∀ p ∈ B, ∃ y, ψ p = c (y, G p) := fun p hp => by
    obtain ⟨q, hq⟩ := hball (ball_subset_ball (min_le_left _ _) hp)
    exact ⟨q.1, by simp only [G, comp_apply, ← hq, hside]⟩
  have hG : ContinuousOn G B := fun p hp => by
    obtain ⟨q, hq⟩ := hball (ball_subset_ball (min_le_left _ _) hp)
    refine (ContinuousAt.comp (g := side) ?_ hψc.continuousAt).continuousWithinAt
    rw [← hq, ← hc.continuousAt_iff]
    exact continuous_snd.continuousAt.congr (.of_forall fun x => (hside x).symm)
  have hG0 : ∀ p ∈ B, G p = 0 ↔ p.1 = 0 := fun p hp => by
    rw [← hmid p (ball_subset_ball (min_le_right _ _) hp)]
    obtain ⟨y, hy⟩ := hGc p hp
    refine ⟨fun h => ⟨y, by rw [hy, h]⟩, ?_⟩
    rintro ⟨w, hw⟩
    exact (congrArg Prod.snd (hc.injective (hy.symm.trans hw.symm)))
  have hhalf : ∀ H : Set (ℝ × ℂ), Convex ℝ H → (∀ p ∈ H, p.1 ≠ 0) →
      ∀ p ∈ B ∩ H, ∀ q ∈ B ∩ H, 0 < G p → 0 < G q := by
    intro H hH hne p hp q hq hpos
    by_contra! hneg
    obtain ⟨x, hx, hx0⟩ := ((convex_ball (0 : ℝ × ℂ) e).inter hH).isPreconnected.intermediate_value
      hq hp (hG.mono inter_subset_left) (show (0 : ℝ) ∈ Icc (G q) (G p) from ⟨hneg, hpos.le⟩)
    exact hne x hx.2 ((hG0 x hx.1).1 hx0)
  have hlin : IsLinearMap ℝ (fun p : ℝ × ℂ => p.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hpB : ∀ s : ℝ, |s| < e → ((s, 0) : ℝ × ℂ) ∈ B := fun s hs => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hs, he⟩
  have hr : ∀ s ∈ Icc (-(e / 2)) (e / 2), |s| < e := fun s hs =>
    (abs_le.2 hs).trans_lt (by linarith)
  have h₁ := hpB (e / 2) (hr _ ⟨by linarith, le_rfl⟩)
  have h₂ := hpB (-(e / 2)) (hr _ ⟨le_rfl, by linarith⟩)
  refine ⟨e / 2, fun s => G (s, 0), by linarith, by linarith [min_le_right η ρ],
    hG.comp (by fun_prop) (fun s hs => hpB s (hr s hs)), ?_, fun s hs => hGc _ (hpB s (hr s hs))⟩
  have ne₁ : G (e / 2, 0) ≠ 0 := fun h => by have : e / 2 = 0 := (hG0 _ h₁).1 h; linarith
  have ne₂ : G (-(e / 2), 0) ≠ 0 := fun h => by have : -(e / 2) = 0 := (hG0 _ h₂).1 h; linarith
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1
    (((hψo B isOpen_ball).preimage hc.continuous).mem_nhds
    (show c (y₀, 0) ∈ ψ '' B from ⟨0, mem_ball_self he, h0⟩))
  have hval : ∀ t : ℝ, |t| < δ → ∃ p ∈ B, G p = t := fun t ht => by
    obtain ⟨p, hp, hpe⟩ := hδB (show (y₀, t) ∈ ball (y₀, (0 : ℝ)) δ by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_lt_iff]
      exact ⟨hδ, ht⟩)
    exact ⟨p, hp, by simp only [G, comp_apply, hpe, hside]⟩
  have hcase : ∀ p ∈ B, G p ≠ 0 → (0 < G p ↔ 0 < G (e / 2, 0)) ∨
      (0 < G p ↔ 0 < G (-(e / 2), 0)) := fun p hp hne => by
    rcases lt_or_gt_of_ne (fun h => hne ((hG0 p hp).2 h)) with h | h
    · exact .inr ⟨hhalf _ (convex_halfSpace_lt hlin 0) (fun x hx => ne_of_lt hx) p ⟨hp, h⟩ _
        ⟨h₂, show -(e / 2) < 0 by linarith⟩,
        hhalf _ (convex_halfSpace_lt hlin 0) (fun x hx => ne_of_lt hx) _
        ⟨h₂, show -(e / 2) < 0 by linarith⟩ p ⟨hp, h⟩⟩
    · exact .inl ⟨hhalf _ (convex_halfSpace_gt hlin 0) (fun x hx => ne_of_gt hx) p ⟨hp, h⟩ _
        ⟨h₁, show (0 : ℝ) < e / 2 by linarith⟩,
        hhalf _ (convex_halfSpace_gt hlin 0) (fun x hx => ne_of_gt hx) _
        ⟨h₁, show (0 : ℝ) < e / 2 by linarith⟩ p ⟨hp, h⟩⟩
  obtain ⟨p, hp, hpv⟩ := hval (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨q, hq, hqv⟩ := hval (-(δ / 2)) (by rw [abs_of_neg (by linarith)]; linarith)
  have hpp : 0 < G p := by linarith
  have hqq : G q < 0 := by linarith
  show G (-(e / 2), 0) * G (e / 2, 0) < 0
  rcases lt_or_gt_of_ne ne₁ with a | a <;> rcases lt_or_gt_of_ne ne₂ with b | b
  · rcases hcase p hp hpp.ne' with h | h
    · exact absurd (h.1 hpp) a.not_gt
    · exact absurd (h.1 hpp) b.not_gt
  · exact mul_neg_of_pos_of_neg b a
  · exact mul_neg_of_neg_of_pos b a
  · rcases hcase q hq hqq.ne with h | h
    · exact absurd (h.2 a) hqq.not_gt
    · exact absurd (h.2 b) hqq.not_gt

/-- If a sphere meets a thin tube in one meridian disc then some map to the circle does not lift
along the core. -/
theorem exists_circle_map_of_crossing_once [T2Space M] (hf : IsOpenEmbedding f)
    (hc : IsOpenEmbedding c)
    {z₀ : Circle} {ε : ℝ} (hε : 0 < ε)
    (hZ : ∀ z w, ‖w‖ < ε → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z = z₀)) :
    ∃ φ : C(M, Circle), ¬ ∃ θ : C(Circle, ℝ), ∀ z, Circle.exp (θ z) = φ (f (z, 0)) := by
  let ψ : ℝ × ℂ → M := fun p => f (z₀ * Circle.exp p.1, p.2)
  have hψc : Continuous ψ := hf.continuous.comp (by fun_prop)
  have hψo : IsOpenMap ψ := hf.isOpenMap.comp
    (((Homeomorph.mulLeft z₀).isOpenMap.comp
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).prodMap IsOpenMap.id)
  obtain ⟨y₀, hy₀⟩ := (hZ z₀ 0 (by simpa using hε)).2 rfl
  have hsmall : ∀ s : ℝ, |s| < 2 * Real.pi → z₀ * Circle.exp s = z₀ → s = 0 := fun s hs he => by
    rw [mul_eq_left, Circle.exp_eq_one] at he
    obtain ⟨n, hn⟩ := he
    rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at hs
    have h1 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    rw [← Int.cast_abs] at h1
    have : |n| < 1 := by exact_mod_cast h1
    simp [hn, abs_eq_zero.1 (le_antisymm (by omega) (abs_nonneg n))]
  have hρ : 0 < min ε Real.pi := lt_min hε Real.pi_pos
  obtain ⟨r, T, hr, hrρ, hT, hTneg, hTc⟩ := exists_opposite_sides hc hψc hψo
    (show ψ 0 = c (y₀, 0) by simpa [ψ] using hy₀.symm) hρ fun p hp => by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
      rw [hZ _ _ (hp.2.trans_le (min_le_left _ _))]
      refine ⟨hsmall _ ?_, fun h => by rw [h, Circle.exp_zero, mul_one]⟩
      linarith [hp.1.trans_le (min_le_right ε _), Real.norm_eq_abs p.1, Real.pi_pos]
  have hrπ : r ≤ Real.pi := hrρ.trans (min_le_right _ _)
  set J := Icc r (2 * Real.pi - r)
  have hJ : IsClosed ((fun s => ψ (s, 0)) '' J) :=
    (isCompact_Icc.image (hψc.comp (by fun_prop))).isClosed
  obtain ⟨b, hb, hband⟩ := exists_band_disjoint hc hJ fun y ⟨s, hs, hse⟩ => by
    have hz : f (z₀ * Circle.exp s, 0) ∈ range fun y => c (y, 0) := ⟨y, hse.symm⟩
    rw [hZ _ _ (by simpa using hε)] at hz
    have : s = 0 := hsmall s (by rw [abs_of_pos (hr.trans_le hs.1)]; linarith [hs.2]) hz
    linarith [hs.1]
  have hne₁ : T r ≠ 0 := fun h => by rw [h, mul_zero] at hTneg; exact lt_irrefl _ hTneg
  have hne₂ : T (-r) ≠ 0 := fun h => by rw [h, zero_mul] at hTneg; exact lt_irrefl _ hTneg
  set a := min b (min |T r| |T (-r)|)
  have ha : 0 < a := lt_min hb (lt_min (abs_pos.2 hne₁) (abs_pos.2 hne₂))
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨φ, hφ, hout⟩ := FundamentalGroup.exists_circle_map_of_collar hc ha
  refine ⟨φ, fun ⟨θ, hθ⟩ => ?_⟩
  let Θ : ℝ → ℝ := fun s => θ (z₀ * Circle.exp s)
  have hΘ : Continuous Θ := θ.continuous.comp (by fun_prop)
  have hΘe : ∀ s, Circle.exp (Θ s) = φ (ψ (s, 0)) := fun s => hθ _
  have hconst : ∀ K : Set ℝ, IsPreconnected K → ∀ L : ℝ → ℝ, ContinuousOn L K →
      (∀ s ∈ K, Circle.exp (Θ s) = Circle.exp (L s)) →
      ∀ s ∈ K, ∀ u ∈ K, Θ s - L s = Θ u - L u := fun K hK L hL he s hs u hu =>
    Circle.isCoveringMap_exp.constOn_of_comp hK (hΘ.continuousOn.sub hL)
      (fun x hx y hy => by
        rw [Pi.sub_apply, Pi.sub_apply, Circle.exp_sub, Circle.exp_sub, he x hx, he y hy,
          div_self', div_self'])
      hs hu
  have h1 := hconst J isPreconnected_Icc (fun _ => 0) continuousOn_const (fun s hs => by
    rw [Circle.exp_zero, hΘe]
    refine hout _ fun ⟨q, hq, hqe⟩ => hband q.1 q.2 ?_ ⟨s, hs, hqe.symm⟩
    exact (abs_le.2 hq.2).trans (min_le_left _ _))
    r ⟨le_rfl, by linarith⟩ (2 * Real.pi - r) ⟨by linarith, le_rfl⟩
  let L : ℝ → ℝ := fun s => Real.pi * (max (-1) (min 1 (T s / a)) + 1)
  have hL : ContinuousOn L (Icc (-r) r) :=
    (Continuous.comp_continuousOn (g := fun x : ℝ => Real.pi * (max (-1) (min 1 (x / a)) + 1))
      (by fun_prop) hT)
  have h2 := hconst (Icc (-r) r) isPreconnected_Icc L hL (fun s hs => by
    obtain ⟨y, hy⟩ := hTc s hs
    rw [hΘe, hy, hφ]) r ⟨by linarith, le_rfl⟩ (-r) ⟨le_rfl, by linarith⟩
  have hper : Θ (-r) = Θ (2 * Real.pi - r) := by
    simp only [Θ]
    rw [sub_eq_add_neg (2 * Real.pi), Circle.exp_add, Circle.exp_two_pi, one_mul]
  have hend : ∀ x : ℝ, a ≤ |x| → 0 < x → max (-1) (min 1 (x / a)) = 1 := fun x hle h => by
    rw [abs_of_pos h] at hle
    rw [min_eq_left ((one_le_div ha).2 hle), max_eq_right (by norm_num)]
  have hend' : ∀ x : ℝ, a ≤ |x| → x < 0 → max (-1) (min 1 (x / a)) = -1 := fun x hle h => by
    rw [abs_of_neg h] at hle
    have : x / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith
    rw [min_eq_right (by linarith), max_eq_left this]
  have l₁ : a ≤ |T r| := (min_le_right _ _).trans (min_le_left _ _)
  have l₂ : a ≤ |T (-r)| := (min_le_right _ _).trans (min_le_right _ _)
  simp only [L] at h2
  rcases mul_neg_iff.1 hTneg with ⟨p, q⟩ | ⟨p, q⟩
  · rw [hend _ l₂ p, hend' _ l₁ q] at h2
    linarith [Real.pi_pos]
  · rw [hend' _ l₂ p, hend _ l₁ q] at h2
    linarith [Real.pi_pos]

/-- **Two points.** A sphere that does not separate meets a core with irreducible complement, along
which all maps to the circle lift, at least twice. -/
theorem one_lt_card_of_isPreconnected_compl [T2Space M] (hf : IsOpenEmbedding f)
    (hirr : Manifold3.IsIrreducible ↥(coreCircle f)ᶜ)
    (hnull : ∀ φ : C(M, Circle), ∃ θ : C(Circle, ℝ), ∀ z, Circle.exp (θ z) = φ (f (z, 0)))
    (hc : IsOpenEmbedding c) (hn : IsPreconnected (range fun y => c (y, 0))ᶜ) (Z : Finset Circle)
    {ε : ℝ} (hε : 0 < ε)
    (hZ : ∀ z w, ‖w‖ < ε → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) : 1 < Z.card := by
  by_contra! hle
  rcases Finset.card_le_one_iff_subset_singleton.1 hle with ⟨z₀, hz₀⟩
  rcases Finset.subset_singleton_iff.1 hz₀ with rfl | rfl
  · refine not_isPreconnected_compl_of_disjoint hf.continuous hirr hc (fun y ⟨z, hz⟩ => ?_) hn
    simpa using (hZ z 0 (by simpa using hε)).1 ⟨y, hz.symm⟩
  · obtain ⟨φ, hφ⟩ := exists_circle_map_of_crossing_once hf hc hε (z₀ := z₀)
      fun z w hw => by simpa using hZ z w hw
    exact hφ (hnull φ)

end Canon.SpherePair

end
