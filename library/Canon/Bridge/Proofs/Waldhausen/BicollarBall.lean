/-
Bicollared spheres bound balls where smoothly collared spheres bound topological balls.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SphereBall

/-!
# Bicollared spheres from smooth spheres

A bicollar of a topological sphere carries a smooth collared sphere that separates its two ends.
If that sphere bounds a topological ball in a set, then the ball and the part of the bicollar
beyond it form an open copy of three-space in the set, and Brown's theorem gives a ball bounded
by the topological sphere.  Only a topological ball is asked of the smooth sphere, so that any
smooth notion of embedded ball can be fed in.

## Main results

* `Manifold3.exists_ball_of_bicollar_of_smoothCollar`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- If every smoothly collared sphere in a set bounds a topological ball in the set, then every
bicollared sphere in the set does. -/
theorem exists_ball_of_bicollar_of_smoothCollar (o : ManifoldOrientation (𝓡 3) N) {O : Set N}
    (hb : ∀ c : sphere (0 : E3) 1 × ℝ → N,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c → Injective c → range c ⊆ O →
        ∃ f : closedBall (0 : E3) 1 → N, IsEmbedding f ∧ range f ⊆ O ∧
          f '' {p | ‖(p : E3)‖ = 1} = range fun u => c (u, 0))
    {e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N} (he : IsOpenEmbedding e) (hO : range e ⊆ O) :
    ∃ f : closedBall (0 : E3) 1 → N, IsEmbedding f ∧ range f ⊆ O ∧
      f '' {p | ‖(p : E3)‖ = 1} = range fun u => e (u, ⟨0, by simp⟩) := by
  classical
  have hint : manifoldInterior 3 N = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hN : manifoldBoundary 3 N = ∅ := manifoldBoundary_eq_empty_iff.2 hint
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let eL : sphere (0 : E3) 1 × ℝ → N := e ∘ (Homeomorph.refl _).prodCongr line
  have heL : IsOpenEmbedding eL := he.comp (Homeomorph.isOpenEmbedding _)
  let U : TopologicalSpace.Opens N := ⟨range eL, heL.isOpen_range⟩
  have hUO : (U : Set N) ⊆ O := fun y hy => hO <| by
    obtain ⟨q, rfl⟩ := hy
    exact mem_range_self _
  let eU : sphere (0 : E3) 1 × ℝ ≃ₜ U := heL.isEmbedding.toHomeomorph
  have : SigmaCompactSpace U := eU.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨H, c₀, R, hH, hend, hcl, hci, hzero, hpos, hc0⟩ :=
    Smoothing.exists_sphereCollar (o.restrict U) eU
  have hc₀ : IsOpenEmbedding c₀ :=
    IsLocalHomeomorph.isOpenEmbedding_of_injective hcl.isLocalHomeomorph hci
  let c : sphere (0 : E3) 1 × ℝ → N := fun q => (c₀ q : N)
  have hc : IsOpenEmbedding c := U.isOpen.isOpenEmbedding_subtypeVal.comp hc₀
  have hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c := fun q =>
    (hcl q).comp (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _)
  -- the smooth sphere bounds a ball
  obtain ⟨fB, hfB, hfO, hfS⟩ := hb c hcd hc.injective
    (range_subset_iff.2 fun q => hUO (c₀ q).2)
  have hfc : Continuous fB := hfB.continuous
  have hfi : Injective fB := hfB.injective
  have hFc : IsClosed (range fB) := (isCompact_range hfc).isClosed
  -- each side of the collar is inside the ball or off it
  have hio : IsOpen (range fB \ range fun u => c (u, 0)) := hfS ▸ isOpen_range_sdiff_of_ball hfB
  have hoff : ∀ u t, t ≠ (0 : ℝ) → c (u, t) ∉ range fun u => c (u, 0) := fun u t ht ⟨v, hv⟩ =>
    ht (congrArg Prod.snd (hc.injective hv)).symm
  -- one side is off the ball, the other inside it
  obtain ⟨σ, hσ, houtσ, hinσ⟩ := exists_sides_of_ball one_pos hc.continuous.continuousOn
    hc.injective.injOn (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)) hfB hfS
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : E3) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- coordinates in which the far end of that side is at infinity
  let P₀ : sphere (0 : E3) 1 × ℝ ≃ₜ ({0}ᶜ : Set E3) :=
    ((Homeomorph.refl _).prodCongr
      ((Homeomorph.mulLeft₀ σ hσ0).trans Real.expOrderIso.toHomeomorph)).trans
      (homeomorphUnitSphereProd E3).symm
  let P : sphere (0 : E3) 1 × ℝ → E3 := fun q => P₀ q
  have hP : IsOpenEmbedding P :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp P₀.isOpenEmbedding
  have hPn : ∀ q, ‖P q‖ = Real.exp (σ * q.2) := fun q => by
    show ‖Real.exp (σ * q.2) • (q.1 : E3)‖ = _
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hP0 : ∀ q, P q ≠ 0 := fun q => (P₀ q).2
  have hPsurj : ∀ x : E3, x ≠ 0 → ∃ q, P q = x := fun x hx =>
    ⟨P₀.symm ⟨x, hx⟩, congrArg Subtype.val (P₀.apply_symm_apply ⟨x, hx⟩)⟩
  let g : E3 → N := fun x => eL (invFun P x)
  have hgP : ∀ q, g (P q) = eL q := fun q => congrArg eL (leftInverse_invFun hP.injective q)
  have hgc : ContinuousOn g {0}ᶜ := continuousOn_iff_continuous_domRestrict.2
    ((heL.continuous.comp P₀.symm.continuous).congr fun x => by
      conv_rhs => rw [← P₀.apply_symm_apply x]
      exact (hgP _).symm)
  have hgi : InjOn g {0}ᶜ := fun x hx y hy h => by
    obtain ⟨q, rfl⟩ := hPsurj x hx
    obtain ⟨q', rfl⟩ := hPsurj y hy
    rw [hgP, hgP] at h
    rw [heL.injective h]
  let κ : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → E3 := fun q => P (eU.symm (c₀ (q.1, (q.2 : ℝ))))
  have hκ : IsOpenEmbedding κ := hP.comp (eU.symm.isOpenEmbedding.comp (hc₀.comp
    ((IsOpenEmbedding.id).prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)))
  have hgκ : ∀ q, g (κ q) = c (q.1, (q.2 : ℝ)) := fun q => by
    show g (P _) = (c₀ _ : N)
    rw [hgP]
    exact congrArg Subtype.val (eU.apply_symm_apply (c₀ (q.1, (q.2 : ℝ))))
  obtain ⟨B, hBc, hBfr, hBi, hBo, -, φ, hφ⟩ := exists_ball_of_collar one_lt_rank hκ
  -- the height on space
  let G₀ : E3 → ℝ := fun x => if x = 0 then -1 else σ * H (eU (invFun P x))
  have hG₀P : ∀ q, G₀ (P q) = σ * H (eU q) := fun q => by
    simp [G₀, hP0, leftInverse_invFun hP.injective q]
  have hG₀near : ∀ x, ‖x‖ < Real.exp (-R) → G₀ x = -1 := fun x hx => by
    by_cases h : x = 0
    · simp [G₀, h]
    obtain ⟨⟨u, t⟩, rfl⟩ := hPsurj x h
    rw [hPn, Real.exp_lt_exp] at hx
    rw [hG₀P]
    rcases hσ with rfl | rfl
    · rw [(hend u t).1 (by linarith)]; norm_num
    · rw [(hend u t).2 (by linarith)]; norm_num
  have hG₀far : ∀ x, Real.exp R ≤ ‖x‖ → G₀ x = 1 := fun x hx => by
    obtain ⟨⟨u, t⟩, rfl⟩ := hPsurj x fun h => by
      rw [h, norm_zero] at hx
      exact absurd hx (Real.exp_pos R).not_ge
    rw [hPn, Real.exp_le_exp] at hx
    rw [hG₀P]
    rcases hσ with rfl | rfl
    · rw [(hend u t).2 (by linarith)]; norm_num
    · rw [(hend u t).1 (by linarith)]; norm_num
  have hG₀c : Continuous G₀ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : ‖x‖ < Real.exp (-R)
    · exact (continuousAt_const (y := (-1 : ℝ))).congr (Filter.EventuallyEq.symm
        (Filter.eventually_of_mem
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hx) hG₀near))
    · obtain ⟨q, rfl⟩ := hPsurj x fun h => hx (h ▸ by simpa using Real.exp_pos (-R))
      refine hP.continuousAt_iff.1 ?_
      rw [show G₀ ∘ P = fun q => σ * H (eU q) from funext hG₀P]
      exact (continuous_const.mul (hH.comp eU.continuous)).continuousAt
  have hfr0 : ∀ x, G₀ x = 0 ↔ x ∈ frontier B := fun x => by
    rw [hBfr]
    constructor
    · intro hx
      obtain ⟨q, rfl⟩ := hPsurj x fun h => by simp [G₀, h] at hx
      rw [hG₀P, mul_eq_zero, or_iff_right hσ0] at hx
      obtain ⟨u, hu⟩ := hzero.le hx
      exact ⟨u, congrArg P ((eU.symm_apply_eq).2 hu)⟩
    · rintro ⟨u, rfl⟩
      rw [hG₀P]
      simp [(hc0 u 0).2 rfl]
  obtain ⟨M, hM⟩ := hBc.isBounded.subset_closedBall 0
  obtain ⟨x₁, hx₁⟩ : ∃ x : E3, ‖x‖ = |M| + Real.exp R + 1 :=
    ⟨EuclideanSpace.single 0 (|M| + Real.exp R + 1), by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]⟩
  have hx₁B : x₁ ∉ B := fun h => by
    linarith [mem_closedBall_zero_iff.1 (hM h), le_abs_self M, Real.exp_pos R]
  have hx₁G : G₀ x₁ = 1 := hG₀far x₁ (by linarith [abs_nonneg M, Real.exp_pos R])
  have hposB : ∀ x ∉ B, 0 < G₀ x := fun x hx => by
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := hBo.intermediate_value hx hx₁B hG₀c.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hx₁G ▸ zero_le_one⟩)
    exact hy (hBc.isClosed.frontier_subset ((hfr0 y).1 hy0))
  have h0B : (0 : E3) ∈ interior B := by
    by_contra h
    have h0 : G₀ 0 = -1 := by simp [G₀]
    by_cases h' : (0 : E3) ∈ B
    · have := (hfr0 0).2 ⟨subset_closure h', h⟩
      rw [h0] at this
      norm_num at this
    · have := hposB 0 h'
      rw [h0] at this
      norm_num at this
  have hfB' : fB '' {p | ‖(p : E3)‖ = 1} = g '' frontier B := by
    rw [hfS, hBfr, ← range_comp]
    exact congrArg range (funext fun u => (hgκ (u, ⟨0, by simp⟩)).symm)
  -- a point on each side of the frontier near the collar
  have hnear : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ (v : sphere (0 : E3) 1) (t : Ioo (-1 : ℝ) 1),
        0 < s * (t : ℝ) ∧ 0 < s * σ * G₀ (κ (v, t)) := fun s hs => by
    refine ⟨u₀, ⟨s / 2, by rcases hs with rfl | rfl <;> norm_num⟩, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · rw [hG₀P, eU.apply_symm_apply, show s * σ * (σ * H (c₀ (u₀, s / 2))) =
        s * H (c₀ (u₀, s / 2)) by rw [mul_assoc, ← mul_assoc σ, hσσ, one_mul]]
      rcases hs with rfl | rfl
      · simpa using (hpos u₀ (1 / 2)).2 (by norm_num)
      · rcases lt_trichotomy (H (c₀ (u₀, -1 / 2))) 0 with h | h | h
        · linarith
        · exact absurd ((hc0 _ _).1 h) (by norm_num)
        · exact absurd ((hpos _ _).1 h) (by norm_num)
  obtain ⟨v, t, ht, hvt⟩ := hnear σ hσ
  obtain ⟨w, s, hs, hws⟩ := hnear (-σ) (by rcases hσ with rfl | rfl <;> norm_num)
  rw [hσσ, one_mul] at hvt
  rw [neg_mul, hσσ, neg_one_mul, neg_pos] at hws
  have hgo : ∀ x, x ≠ 0 → g x ∈ range (fun u => c (u, 0)) → x ∈ frontier B := fun x hx h => by
    rw [← hfS, hfB'] at h
    obtain ⟨y, hy, e'⟩ := h
    have hy0 : y ≠ 0 := fun e'' => hy.2 (e''.symm ▸ h0B)
    exact hgi hy0 hx e' ▸ hy
  have hne : ∀ x ∉ B, x ≠ 0 := fun x hx h => hx (h ▸ interior_subset h0B)
  have hout : ∀ x ∉ B, g x ∉ range fB := by
    have hB' : IsPreconnected (g '' Bᶜ) := hBo.image g (hgc.mono fun x hx => hne x hx)
    rcases hB'.subset_or_subset hio hFc.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact (em (g x ∈ range fB)).imp
          (fun h => ⟨h, fun h' => hx (hBc.isClosed.frontier_subset (hgo x (hne x hx) h'))⟩) id)
      with h | h
    · exfalso
      have hvB : κ (v, t) ∉ interior B := fun hi => by
        have hconn : G₀ (κ (v, t)) ≤ 0 := by
          by_contra hlt
          obtain ⟨y, hy, hy0⟩ := hBi.intermediate_value
            h0B hi hG₀c.continuousOn (show (0 : ℝ) ∈ Icc (G₀ 0) _ from
              ⟨by simp [G₀], (not_le.1 hlt).le⟩)
          exact ((hfr0 y).1 hy0).2 hy
        linarith
      have hvB' : κ (v, t) ∉ B := fun hB => by
        have := (hfr0 _).2 ⟨subset_closure hB, hvB⟩
        linarith
      have := (h ⟨κ (v, t), hvB', rfl⟩).1
      rw [hgκ] at this
      exact houtσ v t (abs_lt.2 t.2) ht this
    · exact fun x hx => h ⟨x, hx, rfl⟩
  obtain ⟨G, hG, hGB, hGg⟩ := exists_isOpenEmbedding_of_ball hgc hgi hBc h0B φ hφ hfB hfB' hout
  -- the ball and the outside cover the bicollar
  have hin : ∀ x ∈ interior B, x ≠ 0 → g x ∈ range fB := by
    have hW : IsPreconnected (interior B \ {0}) := by
      let k : E3 → E3 := fun x => (φ.symm ⟨(Homeomorph.unitBall x : E3),
        ball_subset_closedBall (Homeomorph.unitBall x).2⟩ : E3)
      have hkc : Continuous k := by fun_prop
      have hki : Injective k := fun x y h => Homeomorph.unitBall.injective (Subtype.ext
        (Subtype.mk.inj (φ.symm.injective (Subtype.ext h))))
      have hkr : range k = interior B := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          by_contra hi
          have hmem := (φ.symm ⟨(Homeomorph.unitBall y : E3),
            ball_subset_closedBall (Homeomorph.unitBall y).2⟩).2
          have h1 := (hφ _).2 (show k y ∈ frontier B from ⟨subset_closure hmem, hi⟩)
          rw [show φ ⟨k y, hmem⟩ = _ from φ.apply_symm_apply _] at h1
          exact (mem_ball_zero_iff.1 (Homeomorph.unitBall y).2).ne h1
        · intro hx
          have hlt : ‖(φ ⟨x, interior_subset hx⟩ : E3)‖ < 1 :=
            (mem_closedBall_zero_iff.1 (φ _).2).lt_of_ne fun h => ((hφ _).1 h).2 hx
          refine ⟨Homeomorph.unitBall.symm ⟨_, mem_ball_zero_iff.2 hlt⟩, ?_⟩
          simp [k]
      obtain ⟨y, hy⟩ := hkr.ge h0B
      have : k '' {y}ᶜ = interior B \ {0} := by
        rw [image_compl_eq_range_sdiff_image hki, hkr, image_singleton, hy]
      rw [← this]
      exact (isConnected_compl_singleton_of_one_lt_rank one_lt_rank y).isPreconnected.image k
        hkc.continuousOn
    have hwB : κ (w, s) ∈ interior B \ {0} := by
      refine ⟨?_, hP0 _⟩
      have hwB' : κ (w, s) ∈ B := by
        by_contra h
        linarith [hposB _ h]
      by_contra hi
      have := (hfr0 _).2 ⟨subset_closure hwB', hi⟩
      linarith
    intro x hx hx0
    refine ((hW.image g (hgc.mono fun y hy => hy.2)).subset_left_of_subset_union hio
      hFc.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset) ?_
      ⟨_, mem_image_of_mem g hwB, ?_⟩ (mem_image_of_mem g ⟨hx, hx0⟩)).1
    · rintro _ ⟨y, hy, rfl⟩
      exact (em (g y ∈ range fB)).imp (fun h => ⟨h, fun h' => (hgo y hy.2 h').2 hy.1⟩) id
    · rw [hgκ]
      refine ⟨hinσ w s (abs_lt.2 s.2) (by linarith), hoff _ _ fun h0 => ?_⟩
      simp only at h0
      rw [h0, mul_zero] at hs
      exact lt_irrefl _ hs
  have hGO : range G ⊆ O := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B
    · exact hfO (hGB.le (mem_image_of_mem G hx))
    · obtain ⟨q, rfl⟩ := hPsurj x (hne x hx)
      rw [hGg _ hx, hgP]
      exact hUO (mem_range_self q)
  have heG : range e ⊆ range G := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := ((Homeomorph.refl _).prodCongr line).surjective q
    have heq : e q = g (P q') := by rw [hgP, ← hq']; rfl
    rw [heq]
    by_cases hx : P q' ∈ B
    · refine image_subset_range _ _ (hGB.ge ?_)
      by_cases hi : P q' ∈ interior B
      · exact hin _ hi (hP0 _)
      · exact image_subset_range _ _ (hfB'.ge (mem_image_of_mem g ⟨subset_closure hx, hi⟩))
    · exact ⟨_, hGg _ hx⟩
  -- Brown's theorem in those coordinates
  let κ₂ : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → E3 := fun q =>
    hG.isEmbedding.toHomeomorph.symm ⟨e q, heG (mem_range_self q)⟩
  have hκ₂ : IsOpenEmbedding κ₂ := hG.isEmbedding.toHomeomorph.symm.isOpenEmbedding.comp
    ⟨he.isEmbedding.codRestrict _ _, by
      have : range (Set.codRestrict e (range G) fun q => heG (mem_range_self q)) =
          Subtype.val ⁻¹' range e := range_codRestrict _
      exact this ▸ he.isOpen_range.preimage continuous_subtype_val⟩
  have hGκ₂ : ∀ q, G (κ₂ q) = e q := fun q => congrArg Subtype.val
    (hG.isEmbedding.toHomeomorph.apply_symm_apply ⟨e q, heG (mem_range_self q)⟩)
  obtain ⟨A, hAc, hAfr, -, -, -, ψA, hψA⟩ := exists_ball_of_collar one_lt_rank hκ₂
  refine ⟨fun p => G (ψA.symm p), hG.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp ψA.symm.isEmbedding),
    (range_subset_iff.2 fun p => hGO (mem_range_self _)), ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := (hψA (ψA.symm p)).1 (by rw [ψA.apply_symm_apply]; exact hp)
    obtain ⟨u, hu⟩ := hAfr.le this
    exact ⟨u, (hGκ₂ _).symm.trans (congrArg G hu)⟩
  · rintro ⟨u, rfl⟩
    have hmem := hAfr.ge (mem_range_self u)
    refine ⟨ψA ⟨_, hAc.isClosed.frontier_subset hmem⟩, (hψA _).2 hmem, ?_⟩
    simp only [ψA.symm_apply_apply, hGκ₂]

/-- If every smoothly embedded sphere in a set bounds a topological ball in the set, then every
bicollared sphere in the set does. -/
theorem exists_ball_of_bicollar_of_isSmoothEmbedding (o : ManifoldOrientation (𝓡 3) N) {O : Set N}
    (hb : ∀ g : sphere (0 : E3) 1 → N,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g → range g ⊆ O →
        ∃ f : closedBall (0 : E3) 1 → N, IsEmbedding f ∧ range f ⊆ O ∧
          f '' {p | ‖(p : E3)‖ = 1} = range g)
    {e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N} (he : IsOpenEmbedding e) (hO : range e ⊆ O) :
    ∃ f : closedBall (0 : E3) 1 → N, IsEmbedding f ∧ range f ⊆ O ∧
      f '' {p | ‖(p : E3)‖ = 1} = range fun u => e (u, ⟨0, by simp⟩) := by
  refine exists_ball_of_bicollar_of_smoothCollar o (fun c hc hci hcO => hb _ ?_
    (range_subset_iff.2 fun u => hcO (mem_range_self _))) he hO
  have hsec : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun u : sphere (0 : E3) 1 => (u, (0 : ℝ)) := contMDiff_id.prodMk contMDiff_const
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (hc.contMDiff.comp hsec)
    (hci.comp fun u v h => (Prod.ext_iff.1 h).1) fun u => ?_
  rw [show (fun u : sphere (0 : E3) 1 => c (u, 0)) = c ∘ fun u => (u, (0 : ℝ)) from rfl,
    mfderiv_comp u ((hc.contMDiff _).mdifferentiableAt (by simp))
    ((hsec u).mdifferentiableAt (by simp))]
  refine ((hc (u, 0)).mfderivToContinuousLinearEquiv (by simp)).injective.comp fun v w h => ?_
  rw [mfderiv_prod_left (I' := 𝓘(ℝ))] at h
  exact congrArg Prod.fst h

end Manifold3

end
