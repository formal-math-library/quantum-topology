/-
Seamed discs in the surface of a cut ball lift to it.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.LiftAlong
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamHalf

/-!
# Lifts of seamed discs

A seamed disc in the surface of a cut ball which meets the curves only along its seams has one
lift over its interior, hence one over the whole disc.  If the two edges of a seam had one lift at
a point, then so at all points; but the opposite rim over an interior point of a seam is
approached from off the discs, and there every point lies over the disc, so is on the lift.

## Main result

* `BorderedFloer.Gluing.IsSeamDisc.exists_isSeamLift`.
-/

noncomputable section

open Set Metric Function Topology Filter

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {J K : Type*} [Finite J] [Finite K]
  {U F : Set X} {c : K ⊕ J → Set X} {G : E3 → X} {d : (K ⊕ J) × Bool → E2 → E3} {κ : E2 → X}
  {e : J × Bool → ℝ → E2}

/-- **A seamed disc in the surface lifts to the cut ball.** -/
theorem IsSeamDisc.exists_isSeamLift (hκ : IsSeamDisc κ e) (h : IsBallCut U F c G d)
    (hF : MapsTo κ (closedBall 0 1) F) (hmem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, κ (e p u) ∈ c (.inr p.1))
    (hex : ∀ x ∈ closedBall (0 : E2) 1, ∀ i, κ x ∈ c i →
      ∃ p : J × Bool, i = .inr p.1 ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = e p u)
    (hnhds : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, κ '' closedBall 0 1 ∈ 𝓝[F] κ (e (s, true) u)) :
    ∃ l, IsSeamLift F c G κ e l := by
  classical
  have hin : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, e p u ∈ closedBall (0 : E2) 1 := fun p u hu =>
    sphere_subset_closedBall (hκ.mapsTo_edge p hu)
  have hoff : ∀ x ∈ ball (0 : E2) 1, κ x ∉ ⋃ i, c i := fun x hx hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨p, -, u, hu, rfl⟩ := hex x (ball_subset_closedBall hx) i hi
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 (hκ.mapsTo_edge p hu))
  obtain ⟨l, hlc, hlK, hlG⟩ := exists_continuousOn_lift_of_convex
    (D := ball (0 : E2) 1) (C := closedBall (0 : E2) 1) (g := κ) (convex_ball _ _)
    (isCompact_closedBall (0 : E3) 1) h.continuousOn_map hκ.continuousOn_map
    (fun x hx => h.image_eq.symm ▸ h.subset (hF hx)) ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])
    (fun x hx y hy y' hy' e1 e2 => (h.unique_of_notMem_curve hy hy'
      (e1.symm ▸ hF (ball_subset_closedBall hx)) (e1.symm ▸ hoff x hx) (e2.trans e1.symm)).1.symm)
    fun x _ => h.finite_fibre _
  have hls : MapsTo l (closedBall 0 1) (sphere 0 1) := fun x hx =>
    ((h.mem_iff (hlK hx)).1 ((hlG x hx).symm ▸ hF hx)).1
  have hlim : IsClosed (l '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : E2) 1).image_of_continuousOn hlc).isClosed
  let R : J → Bool → Set E3 := fun s b => d (.inr s, b) '' sphere 0 1
  have hrc : ∀ s b, IsClosed (R s b) := fun s b =>
    ((isCompact_sphere (0 : E2) 1).image_of_continuousOn
      ((h.continuousOn_disc _).mono sphere_subset_closedBall)).isClosed
  have hR : ∀ s b, ∀ u ∈ Icc (0 : ℝ) 1, ∃ t, l (e (s, b) u) ∈ R s t := fun s b u hu => by
    obtain ⟨t, θ, hθ, he⟩ := h.exists_eq_disc_of_mem_curve (hlK (hin _ u hu)) (i := .inr s)
      ((hlG _ (hin _ u hu)).symm ▸ hmem (s, b) u hu)
    exact ⟨t, θ, hθ, he.symm⟩
  have hRd : ∀ {s t t'} {y : E3}, y ∈ R s t → y ∈ R s t' → t = t' := by
    rintro s t t' y ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
    exact (congrArg Prod.snd (h.disc_injective (sphere_subset_closedBall hz')
      (sphere_subset_closedBall hz) e').1).symm
  -- at an interior point the two edges have different lifts
  have hne : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, l (e (s, true) u) ≠ l (e (s, false) u) := by
    intro s u hu heq
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨t, θ, hθ, hy⟩ := hR s true u hu'
    have hθb := sphere_subset_closedBall hθ
    set y' := d (.inr s, !t) θ with hy'₀
    have hGy' : G y' = κ (e (s, true) u) := by
      rw [hy'₀, h.apply_disc_not _ _ hθb, hy, hlG _ (hin _ u hu')]
    set T : Set E3 := sphere (0 : E3) 1 \ ⋃ q, d q '' closedBall 0 1 with hT
    have hTF : ∀ {w}, w ∈ T → w ∈ closedBall (0 : E3) 1 ∧ G w ∈ F := fun {w} hw =>
      ⟨sphere_subset_closedBall hw.1, (h.mem_iff (sphere_subset_closedBall hw.1)).2
        ⟨hw.1, fun q hq => hw.2 (mem_iUnion.2 ⟨q, image_mono ball_subset_closedBall hq⟩)⟩⟩
    have hcl : y' ∈ closure T := h.rim_subset_closure _ ⟨θ, hθ, rfl⟩
    have hne : (𝓝[T] y').NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hty : Tendsto G (𝓝[T] y') (𝓝[F] κ (e (s, true) u)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hGy' ▸ ?_,
        eventually_nhdsWithin_of_forall fun w hw => (hTF hw).2⟩
      exact (h.continuousOn_map y' (h.disc_mem_closedBall _ hθb)).mono_left
        (nhdsWithin_mono _ fun w hw => (hTF hw).1)
    have hev : ∀ᶠ w in 𝓝[T] y', w ∈ l '' closedBall 0 1 := by
      filter_upwards [hty.eventually (hnhds s u hu), self_mem_nhdsWithin] with w hw hwT
      obtain ⟨x, hx, hxw⟩ := hw
      refine ⟨x, hx, ?_⟩
      have hwc : G w ∉ ⋃ i, c i := fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        obtain ⟨b, φ, hφ, rfl⟩ := h.exists_eq_disc_of_mem_curve (hTF hwT).1 hi
        exact hwT.2 (mem_iUnion.2 ⟨_, φ, sphere_subset_closedBall hφ, rfl⟩)
      exact (h.unique_of_notMem_curve (hTF hwT).1 (hlK hx) (hTF hwT).2 hwc
        ((hlG x hx).trans hxw)).1
    obtain ⟨z, hz, hzy⟩ := hlim.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hev
    have hzl : l z = l (e (s, true) u) := by
      have hκz : κ z = κ (e (s, true) u) := (hlG z hz).symm.trans ((congrArg G hzy).trans hGy')
      rcases hκ.eq_or_of_apply_eq hz (hin _ u hu') hκz with rfl | ⟨s', b, v, hv, rfl, h2⟩
      · rfl
      obtain ⟨hq, rfl⟩ := hκ.edge_injective hu' hv h2
      obtain ⟨rfl, hb⟩ := Prod.mk.injEq .. ▸ hq
      cases b
      · exact heq.symm
      · exact absurd hb (by simp)
    have hyy : d (.inr s, !t) θ = d (.inr s, t) θ := by
      exact (hzy.symm.trans hzl).trans hy.symm
    exact Bool.not_ne_self t (congrArg Prod.snd (h.disc_injective hθb hθb hyy).1)
  -- hence at all points
  have hedge : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, l (e (s, true) u) ≠ l (e (s, false) u) := by
    intro s u hu heq
    have hc : ∀ b, ContinuousOn (fun v => l (e (s, b) v)) (Icc 0 1) := fun b =>
      hlc.comp (hκ.continuousOn_edge _) (hin _)
    set B : Set (E3 × E3) := R s true ×ˢ R s false ∪ R s false ×ˢ R s true
    have hcov : (fun v => (l (e (s, true) v), l (e (s, false) v))) '' Icc 0 1 ⊆
        diagonal E3 ∪ B := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨t, θ, hθ, ht⟩ := hR s true v hv
      obtain ⟨t', θ', hθ', ht'⟩ := hR s false v hv
      have hG : G (d (.inr s, t) θ) = G (d (.inr s, t') θ') := by
        rw [ht, ht', hlG _ (hin _ v hv), hlG _ (hin _ v hv), hκ.apply_edge s v hv]
      obtain rfl := h.rim_eq_or hθ hθ' hG
      rcases eq_or_ne t t' with rfl | hne'
      · exact .inl (ht.symm.trans ht')
      · right
        obtain rfl : t' = !t := Bool.eq_not.2 (Ne.symm hne')
        cases t
        · exact .inr ⟨⟨θ, hθ, ht⟩, θ, hθ, ht'⟩
        · exact .inl ⟨⟨θ, hθ, ht⟩, θ, hθ, ht'⟩
    have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨⟨y₁, y₂⟩, -, hy1, hy2⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc.image _ ((hc true).prodMk (hc false))) (diagonal E3) B isClosed_diagonal
      (((hrc s true).prod (hrc s false)).union ((hrc s false).prod (hrc s true))) hcov
      ⟨_, ⟨u, hu, rfl⟩, heq⟩
      ⟨_, ⟨1 / 2, h12, rfl⟩, (hcov ⟨1 / 2, h12, rfl⟩).resolve_left
        (hne s (1 / 2) (by norm_num))⟩
    obtain rfl : y₁ = y₂ := hy1
    rcases hy2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (hRd h1 h2) (by decide)
  refine ⟨l, hlc, fun x hx y hy he => ?_, hls, hlG, hF, hmem, hex⟩
  have hG : κ x = κ y := by rw [← hlG x hx, ← hlG y hy, he]
  rcases hκ.eq_or_of_apply_eq hx hy hG with h' | ⟨s, b, u, hu, rfl, rfl⟩
  · exact h'
  · cases b
    · exact absurd he.symm (hedge s u hu)
    · exact absurd he (hedge s u hu)

end BorderedFloer.Gluing
