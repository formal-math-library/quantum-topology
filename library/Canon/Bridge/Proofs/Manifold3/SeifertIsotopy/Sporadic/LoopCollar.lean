/-
The collar in the face of an arc that closes up on a side.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ArcChain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerChord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TwistPath
import Canon.Lemmas.Surface.PlaneChartsDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip

/-!
# The collar of a closed arc

An arc that is a cycle by itself on a side is a circle. A strip about the circle has one half in
the side: near an inner point by the two sides of the arc, near the vertex by the sector of the
corner, and so all round; in particular the strip is not twisted. This half lies in the face beside
the arc, and it lifts to the cover along the chain of the arc.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_loopCollar`
* `Manifold3.SeifertIsotopy.IsGraphSide.exists_halfCollar`
-/

open Set Function Topology Filter Metric Port Surface
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- The boundary of a sector within its closure is on its two rays. -/
theorem mem_rays_of_mem_closure_sector {k : ℕ} {u z : ℂ} (hk : 2 ≤ k) (hu : u ^ k = 1)
    (hz : z ∈ closure (sector k u)) (hz' : z ∉ sector k u) :
    z = 0 ∨ ∃ x : ℝ, 0 < x ∧ (z = (x : ℂ) * u ∨ z = (x : ℂ) * (u * rayStep k)) := by
  rcases eq_or_ne z 0 with h0 | h0
  · exact Or.inl h0
  by_cases hs : z ∈ Surface.star k
  · obtain ⟨v, x, hv, -, hx, rfl⟩ := exists_ray hs h0
    refine Or.inr ⟨x, hx, ?_⟩
    rcases eq_or_eq_of_mem_closure_sector hk hu hv hx hz with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · obtain ⟨v, hv, hzv⟩ := exists_mem_sector hk hs
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 hz _ (isOpen_sector k v) hzv
    exact absurd (eq_of_mem_sector hk hu hv hp' hp ▸ hzv) hz'

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

/-- **The collar of an arc that closes up**, with its lift. -/
theorem exists_loopCollar (hX : ∀ x : S, ∃ φ : OpenPartialHomeomorph S ℂ, x ∈ φ.source) {l : ℤ}
    (hloop : ((l + sh : ℤ) : ZMod n) = l) {y : S}
    (hy : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y)) :
    ∃ (Q : C(ℝ × I, S)) (L : C(ℝ × I, Cover)),
      (∀ p p', Q p = Q p' → p.2 = p'.2 ∧ ∃ m : ℤ, p'.1 = p.1 + m) ∧
      (∀ x s, Q (x + 1, s) = Q (x, s)) ∧ (∀ x, Q (x, 0) = c l (fractTime x)) ∧
      (∀ x (s : I), 0 < s → Q (x, s) ∈ connectedComponentIn (graph P c)ᶜ y) ∧
      IsOpen (Q '' (univ ×ˢ Ioo 0 1)) ∧
      (∀ p, Φ (coverMap (L p)) = j (Q p)) ∧ (∀ x, L (x, 0) = chainArc b sh t l x) ∧
      ∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus := by
  classical
  set γ : ℝ → S := fun x => c l (fractTime x) with hγdef
  -- the arc as a periodic curve
  have hchain : ∀ x : ℝ,
      coverMap (chainArc b sh t l x) = coverMap (b l (fractTime x)) := fun x => by
    show coverMap (shift _ (b (l + ⌊x⌋ * sh) (fractTime x))) = _
    rw [coverMap_shift]
    refine h.coverMap_congr ?_ _
    have hsh : ((sh : ℤ) : ZMod n) = 0 := by simpa using hloop
    push_cast
    rw [hsh, mul_zero, add_zero]
  have hjγ : ∀ x, Φ (coverMap (chainArc b sh t l x)) = j (γ x) := fun x => by rw [hchain, h.lift]
  have hγc : Continuous γ := hj.continuous_iff.2 (by
    rw [show (j ∘ γ) = fun x => Φ (coverMap (chainArc b sh t l x)) from funext fun x => (hjγ x).symm]
    exact Φ.continuous.comp (coverMap.continuous.comp (continuous_chainArc h.glue l)))
  have hγp : Periodic γ 1 := fun x => congrArg (c l) (Subtype.ext (Int.fract_add_one x))
  have hint : ∀ x : ℝ, Int.fract x ≠ 0 → (0 : I) < fractTime x ∧ fractTime x < 1 := fun x hx =>
    ⟨lt_of_le_of_ne (fractTime x).2.1 fun he => hx (congrArg Subtype.val he).symm,
      show Int.fract x < 1 from Int.fract_lt_one x⟩
  have hvtx : ∀ x : ℝ, Int.fract x = 0 → γ x = c l 0 := fun x hx =>
    congrArg (c l) (Subtype.ext hx)
  have hγi : ∀ x x', γ x = γ x' → ∃ m : ℤ, x' = x + m := fun x x' he => by
    have hff : Int.fract x = Int.fract x' := by
      by_cases hx : Int.fract x = 0
      · by_cases hx' : Int.fract x' = 0
        · rw [hx, hx']
        · obtain ⟨h0, h1⟩ := hint x' hx'
          exact absurd (he ▸ hvtx x hx ▸ (hP.ends _).1) (hP.interior_notMem _ _ h0 h1)
      · obtain ⟨h0, h1⟩ := hint x hx
        exact congrArg Subtype.val (hP.interior_injective _ _ _ _ h0 h1 he).2
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hff.symm
    exact ⟨m, by linarith⟩
  have hγG : ∀ x, γ x ∈ graph P c := fun x => Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := Canon.exists_curveStrip hX hγc hγp hγi
  have hΘopen : ∀ O : Set (ℝ × ℝ), IsOpen O → ∀ x₀ : ℝ, O ⊆ ball (x₀, (0 : ℝ)) (1 / 2) →
      IsOpen (Θ '' O) := by
    intro O hO x₀ hsub
    refine Brouwer.isOpen_image_of_injOn_of_charts (E := ℝ × ℝ) (F := ℂ) (by simp)
      (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩) hX hO hΘ.continuousOn
      fun p hp p' hp' he => ?_
    have h1 := hsub hp
    have h2 := hsub hp'
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at h1 h2
    obtain ⟨m, hm⟩ := hΘi p p' (by linarith [h1.2]) (by linarith [h2.2]) he
    have hp1 : p'.1 = p.1 + m := congrArg Prod.fst hm
    have hm0 : m = 0 := by
      have := abs_lt.1 h1.1
      have := abs_lt.1 h2.1
      have ha : (m : ℝ) < 1 := by linarith
      have hb : (-1 : ℝ) < m := by linarith
      have : m < 1 := by exact_mod_cast ha
      have : -1 < m := by exact_mod_cast hb
      omega
    subst hm0
    rw [hm]
    simp
  -- the halves
  have hoffline : ∀ z : ℝ × ℝ, z.2 ≠ 0 → |z.2| ≤ 1 → ∀ x, Θ z ≠ γ x := fun z hz hz1 x he => by
    obtain ⟨m, hm⟩ := hΘi (x, 0) z (by simp) hz1 (by rw [hΘ0, he])
    exact hz (by rw [hm]; simp)
  set Valid : ℝ → ℝ → Prop := fun σ' x => ∀ᶠ z in 𝓝 (x, (0 : ℝ)), 0 < σ' * z.2 → j (Θ z) ∈ U
  have hhalf : ∀ (σ' x₀ r : ℝ), IsPreconnected (ball (x₀, (0 : ℝ)) r ∩ {z | 0 < σ' * z.2}) :=
    fun σ' x₀ r => ((convex_ball _ _).inter (convex_halfSpace_gt
      (f := fun z : ℝ × ℝ => σ' * z.2) ⟨fun p p' => by simp [mul_add],
        fun a p => by simp [mul_left_comm]⟩ 0)).isPreconnected
  have hsmall : ∀ x₀ : ℝ, ∀ N ∈ 𝓝 (γ x₀), ∃ r > 0, r ≤ 1 / 2 ∧
      ∀ z ∈ ball (x₀, (0 : ℝ)) r, Θ z ∈ N := fun x₀ N hN => by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
      (hΘ.continuousAt.preimage_mem_nhds (x := (x₀, (0 : ℝ))) (by rwa [hΘ0]))
    exact ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _,
      fun z hz => hsub (ball_subset_ball (min_le_left _ _) hz)⟩
  have himgnhds : ∀ (x₀ r : ℝ), 0 < r → r ≤ 1 / 2 → Θ '' ball (x₀, (0 : ℝ)) r ∈ 𝓝 (γ x₀) :=
    fun x₀ r hr hr' => (hΘopen _ isOpen_ball x₀ (ball_subset_ball hr')).mem_nhds
      ⟨_, mem_ball_self hr, hΘ0 x₀⟩
  -- at an inner point just one half is in the side
  have hinner : ∀ x₀, Int.fract x₀ ≠ 0 →
      (Valid 1 x₀ ∨ Valid (-1) x₀) ∧ ¬(Valid 1 x₀ ∧ Valid (-1) x₀) := by
    intro x₀ hx₀
    obtain ⟨h0, h1⟩ := hint x₀ hx₀
    set Fc : Set S := ↑P ∪ ⋃ l' ∈ {l' : ZMod n | l' ≠ l}, range (c l')
    have hFc : IsClosed Fc := P.finite_toSet.isClosed.union
      ((Set.toFinite _).isClosed_biUnion fun l' _ => (isCompact_range (c l').continuous).isClosed)
    have hxF : γ x₀ ∉ Fc := by
      rintro (hm | hm)
      · exact hP.interior_notMem _ _ h0 h1 hm
      · obtain ⟨l', hl', s, hs⟩ := mem_iUnion₂.1 hm
        exact hl' (hP.interior_injective _ _ _ _ h0 h1 hs.symm).1.symm
    obtain ⟨r, hr, hr', hsub⟩ := hsmall x₀ _ (inter_mem (hFc.isOpen_compl.mem_nhds hxF)
      (h.near _ (hγG x₀)))
    have hoff : ∀ z ∈ ball (x₀, (0 : ℝ)) r, z.2 ≠ 0 → Θ z ∉ graph P c := fun z hz hz0 hG => by
      have hz1 : |z.2| ≤ 1 := by
        have := (max_lt_iff.1 (Prod.dist_eq.symm.trans_lt (Metric.mem_ball.1 hz))).2
        rw [Real.dist_eq, sub_zero] at this
        linarith
      rcases hG with hm | hm
      · exact (hsub z hz).1 (Or.inl hm)
      obtain ⟨l', s, hs⟩ := mem_iUnion.1 hm
      by_cases hl' : l' = (l : ZMod n)
      · subst hl'
        rcases eq_or_ne s 1 with rfl | hs1
        · refine (hsub z hz).1 (Or.inl ?_)
          rw [← hs]
          exact (hP.ends _).2
        · refine hoffline z hz0 hz1 s ?_
          rw [← hs]
          exact congrArg (c l) (Subtype.ext (Int.fract_eq_self.2
            ⟨s.2.1, (show (s : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 hs1)⟩).symm)
      · exact (hsub z hz).1 (Or.inr (mem_biUnion (show l' ∈ {l' | l' ≠ _} from hl') ⟨s, hs⟩))
    have hfill : ∀ σ' : ℝ, ∀ z₁ ∈ ball (x₀, (0 : ℝ)) r, 0 < σ' * z₁.2 → j (Θ z₁) ∈ U →
        Valid σ' x₀ := by
      intro σ' z₁ hz₁ hσz hz₁U
      filter_upwards [ball_mem_nhds _ hr] with z hz hσ'z
      have hpre : IsPreconnected ((fun p => j (Θ p)) '' (ball (x₀, (0 : ℝ)) r ∩
          {p | 0 < σ' * p.2})) :=
        (hhalf σ' x₀ r).image _ (j.continuous.comp hΘ).continuousOn
      refine hpre.subset_left_of_subset_union h.isOpen isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) ?_
        ⟨j (Θ z₁), mem_image_of_mem (fun p => j (Θ p)) (show z₁ ∈ _ ∩ _ from ⟨hz₁, hσz⟩), hz₁U⟩
        (mem_image_of_mem (fun p => j (Θ p)) (show z ∈ _ ∩ _ from ⟨hz, hσ'z⟩))
      rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      by_contra hc
      rw [mem_union, not_or, mem_compl_iff, not_not] at hc
      exact hoff w hw (fun h2 => by simp [h2] at hw')
        ((hsub w hw).2 ⟨hc.2, fun hi => hc.1 (interior_subset hi)⟩)
    refine ⟨?_, fun hboth => ?_⟩
    · obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hU⟩ := mem_closure_iff_nhds.1 (h.side l _ h0 h1).1 _
        (himgnhds x₀ r hr hr')
      rcases lt_trichotomy z₁.2 0 with hs | hs | hs
      · exact Or.inr (hfill (-1) z₁ hz₁ (by linarith) hU)
      · exfalso
        refine h.notMem_of_mem_graph (?_ : Θ z₁ ∈ graph P c) hends hU
        rw [show z₁ = (z₁.1, 0) from Prod.ext rfl hs, hΘ0]
        exact hγG _
      · exact Or.inl (hfill 1 z₁ hz₁ (by linarith) hU)
    · obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.1 (hboth.1.and hboth.2)
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := mem_closure_iff_nhds.1 (h.side l _ h0 h1).2 _
        (himgnhds x₀ (min r₂ (1 / 2)) (lt_min hr₂ (by norm_num)) (min_le_right _ _))
      have hb := hr₂sub (ball_subset_ball (min_le_left _ _) hz)
      rcases lt_trichotomy z.2 0 with hs | hs | hs
      · exact hz' (Or.inl (hb.2 (by linarith)))
      · refine hz' (Or.inr ?_)
        rw [show z = (z.1, 0) from Prod.ext rfl hs, hΘ0]
        exact hγG _
      · exact hz' (Or.inl (hb.1 (by linarith)))
  -- at the vertex a half is in the sector of the corner
  have hcorner : ∀ x₀, Int.fract x₀ = 0 → Valid 1 x₀ ∨ Valid (-1) x₀ := by
    intro x₀ hx₀
    obtain ⟨e, k, he, he0, -, -⟩ := hP.fan (c l 0) (Or.inl (hP.ends _).1)
    obtain ⟨u, hu⟩ := h.exists_cornerSector hP hj hends he l (by rw [hloop]; exact he0.symm)
    obtain ⟨R, hR, hRU⟩ := h.exists_ball_mem_side hP hj hends he hu
    have hk := he.two_le
    have hk0 : k ≠ 0 := by omega
    -- small points of the two rays are on the curve
    have hout : c (l + sh : ℤ) = c l := congrArg c hloop
    obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ, ∀ v, (v = u ∨ v = u * rayStep k) →
        ∃ w, γ w = e ((x : ℂ) * v) := by
      have key : ∀ (v : ℂ) (ε₀ : I), IsRayEnd e (c l) ε₀ v →
          ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ, ∃ w, γ w = e ((x : ℂ) * v) := fun v ε₀ hv => by
        obtain ⟨ρ, hρ, hs⟩ := hv.2 univ univ_mem
        refine ⟨ρ, hρ, fun x hx => ?_⟩
        obtain ⟨s, -, h0, h1, he'⟩ := hs x hx
        refine ⟨s, ?_⟩
        rw [← he']
        exact congrArg (c l) (Subtype.ext (Int.fract_eq_self.2 ⟨s.2.1, h1⟩))
      rcases hu.rays with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [hout] at hb
      · obtain ⟨ρ₁, h₁, hs₁⟩ := key _ _ ha
        obtain ⟨ρ₂, h₂, hs₂⟩ := key _ _ hb
        refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, fun x hx v hv => ?_⟩
        rcases hv with rfl | rfl
        exacts [hs₁ x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩,
          hs₂ x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩]
      · obtain ⟨ρ₁, h₁, hs₁⟩ := key _ _ ha
        obtain ⟨ρ₂, h₂, hs₂⟩ := key _ _ hb
        refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, fun x hx v hv => ?_⟩
        rcases hv with rfl | rfl
        exacts [hs₂ x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩,
          hs₁ x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩]
    set R' := min R ρ
    have hR' : 0 < R' := lt_min hR hρ
    obtain ⟨r, hr, hr', hsub⟩ := hsmall x₀ _ (show e '' ball 0 R' ∈ 𝓝 (γ x₀) by
      rw [hvtx x₀ hx₀, ← he0]
      exact he.isOpenEmbedding.isOpenMap.image_mem_nhds (ball_mem_nhds 0 hR'))
    -- a point of the small sector
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
      (he.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds (x := 0)
        (show Θ '' ball (x₀, (0 : ℝ)) r ∈ 𝓝 (e 0) by
          rw [he0, ← hvtx x₀ hx₀]
          exact himgnhds x₀ r hr hr'))
    set z₁ : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.exp ((π / k : ℝ) * Complex.I) * u
    have hkR : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hz₁ : z₁ ∈ sector k u := polar_mem_sector hk hu.pow_eq (half_pos hδ)
      (div_pos Real.pi_pos hkR) (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hkR)
    obtain ⟨p₁, hp₁, hp₁e⟩ : e z₁ ∈ Θ '' ball (x₀, (0 : ℝ)) r := hδsub (by
      rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_eq_one_of_pow_eq_one hu.pow_eq hk0, mul_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ).le]
      exact half_lt_self hδ)
    have hp₁0 : p₁.2 ≠ 0 := fun h2 => by
      refine notMem_star_of_mem_sector hk hu.pow_eq hz₁ ((he.mem_iff z₁).1 ?_)
      rw [← hp₁e, show p₁ = (p₁.1, 0) from Prod.ext rfl h2, hΘ0]
      exact hγG _
    have hkey : ∀ σ' : ℝ, 0 < σ' * p₁.2 → Valid σ' x₀ := by
      intro σ' hσ'
      set G : Set ℂ := e ⁻¹' (Θ '' (ball (x₀, (0 : ℝ)) r ∩ {z | 0 < σ' * z.2}))
      have himg : e '' G = Θ '' (ball (x₀, (0 : ℝ)) r ∩ {z | 0 < σ' * z.2}) :=
        image_preimage_eq_of_subset (by
          rintro _ ⟨z, hz, rfl⟩
          exact image_subset_range _ _ (hsub z hz.1))
      have hGc : IsPreconnected G := he.isOpenEmbedding.isInducing.isPreconnected_image.1
        (himg ▸ (hhalf σ' x₀ r).image _ hΘ.continuousOn)
      have hGball : G ⊆ ball 0 R' := by
        rintro z ⟨w, hw, hwz⟩
        obtain ⟨z', hz', he'⟩ := hsub w hw.1
        rwa [← he.isOpenEmbedding.injective (he'.trans hwz)]
      have hGsec : G ⊆ sector k u := by
        refine hGc.subset_left_of_subset_union (isOpen_sector k u) isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) ?_ ⟨z₁, ⟨p₁, ⟨hp₁, hσ'⟩, hp₁e⟩, hz₁⟩
        rintro z ⟨w, ⟨hw, hw'⟩, hwz⟩
        by_contra hc
        rw [mem_union, not_or, mem_compl_iff, not_not] at hc
        have hw1 : |w.2| ≤ 1 := by
          have := (max_lt_iff.1 (Prod.dist_eq.symm.trans_lt (Metric.mem_ball.1 hw))).2
          rw [Real.dist_eq, sub_zero] at this
          linarith
        have hw0 : w.2 ≠ 0 := fun h2 => by simp [h2] at hw'
        rcases mem_rays_of_mem_closure_sector hk hu.pow_eq hc.2 hc.1 with rfl | ⟨x, hx, hzx⟩
        · exact hoffline w hw0 hw1 x₀ (by rw [hwz, he0, hvtx x₀ hx₀])
        · have hxn : x < R' := by
            have := hGball ⟨w, ⟨hw, hw'⟩, hwz⟩
            rw [mem_ball_zero_iff] at this
            rcases hzx with rfl | rfl <;>
              simpa [Complex.norm_eq_one_of_pow_eq_one hu.pow_eq hk0,
                Complex.norm_eq_one_of_pow_eq_one (rayStep_pow hk0) hk0, abs_of_pos hx] using this
          have hxρ : x ∈ Ioc (0 : ℝ) ρ := ⟨hx, hxn.le.trans (min_le_right _ _)⟩
          rcases hzx with rfl | rfl
          · obtain ⟨w', hw''⟩ := hρs x hxρ u (Or.inl rfl)
            exact hoffline w hw0 hw1 w' (hwz.trans hw''.symm)
          · obtain ⟨w', hw''⟩ := hρs x hxρ _ (Or.inr rfl)
            exact hoffline w hw0 hw1 w' (hwz.trans hw''.symm)
      filter_upwards [ball_mem_nhds _ hr] with z hz hσ'z
      obtain ⟨g, hg, hge⟩ := himg.ge (mem_image_of_mem Θ (show z ∈ _ ∩ _ from ⟨hz, hσ'z⟩))
      rw [← hge]
      exact hRU g ⟨hGsec hg, ball_subset_ball (min_le_left _ _) (hGball hg)⟩
    rcases lt_or_gt_of_ne hp₁0 with hs | hs
    · exact Or.inr (hkey (-1) (by linarith))
    · exact Or.inl (hkey 1 (by linarith))
  -- the same half all along
  have hopenV : ∀ σ', IsOpen {x | Valid σ' x} := fun σ' => by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually
      (eventually_eventually_nhds.2 hx)
  have hdisjV : ∀ x, ¬(Valid 1 x ∧ Valid (-1) x) := fun x hx => by
    obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.1
      (((hopenV 1).inter (hopenV (-1))).mem_nhds hx)
    -- a point nearby that is not a vertex
    obtain ⟨x', hx', hx'0⟩ : ∃ x' ∈ ball x a, Int.fract x' ≠ 0 := by
      by_cases h0 : Int.fract x = 0
      · refine ⟨x + min (a / 2) (1 / 2), ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
          linarith [min_le_left (a / 2) (1 / 2)]
        · have hxz : x = (⌊x⌋ : ℝ) := by
            rw [← sub_eq_zero]
            exact h0
          rw [hxz, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨by positivity,
            by linarith [min_le_right (a / 2) (1 / 2)]⟩]
          exact (by positivity : (0 : ℝ) < min (a / 2) (1 / 2)).ne'
      · exact ⟨x, mem_ball_self ha, h0⟩
    exact (hinner x' hx'0).2 (hsub hx')
  have hsomeV : ∀ x, Valid 1 x ∨ Valid (-1) x := fun x => by
    by_cases h0 : Int.fract x = 0
    exacts [hcorner x h0, (hinner x h0).1]
  obtain ⟨σ', hσ', hall⟩ : ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧ ∀ x, Valid σ' x := by
    rcases hsomeV 0 with h0 | h0
    · exact ⟨1, Or.inl rfl, fun x => isPreconnected_univ.subset_left_of_subset_union (hopenV 1)
        (hopenV (-1)) (disjoint_left.2 fun x h1 h2 => hdisjV x ⟨h1, h2⟩)
        (fun x _ => hsomeV x) ⟨0, mem_univ _, h0⟩ (mem_univ x)⟩
    · exact ⟨-1, Or.inr rfl, fun x => isPreconnected_univ.subset_left_of_subset_union (hopenV (-1))
        (hopenV 1) (disjoint_left.2 fun x h1 h2 => hdisjV x ⟨h2, h1⟩)
        (fun x _ => (hsomeV x).symm) ⟨0, mem_univ _, h0⟩ (mem_univ x)⟩
  have hε1 : ε = 1 := by
    refine hε.resolve_right fun hneg => hdisjV 0 ?_
    have hc : Continuous fun z : ℝ × ℝ => ((z.1 + 1, -z.2) : ℝ × ℝ) := by fun_prop
    have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), 0 < σ' * -z.2 → j (Θ (z.1 + 1, -z.2)) ∈ U :=
      (hc.tendsto' (0, 0) (1, 0) (by simp)).eventually (hall 1)
    have h2 : Valid (-σ') 0 := h1.mono fun z hz hpos => by
      have := hz (by linarith)
      rwa [hΘp, hneg, neg_one_mul, neg_neg] at this
    rcases hσ' with rfl | rfl
    · exact ⟨hall 0, h2⟩
    · exact ⟨by simpa using h2, hall 0⟩
  subst hε1
  simp only [one_mul] at hΘp
  have hσabs : |σ'| = 1 := (abs_eq zero_le_one).2 hσ'
  have hσσ : σ' * σ' = 1 := by rcases hσ' with rfl | rfl <;> norm_num
  -- a width for all times
  obtain ⟨δ, hδ, hδ1, hδU⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧
      ∀ x v : ℝ, |v| ≤ δ → 0 < σ' * v → j (Θ (x, v)) ∈ U := by
    have key : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ' * v → j (Θ (x, v)) ∈ U :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
        (continuous_snd.prodMk continuous_fst).tendsto' ((0 : ℝ), x) (x, (0 : ℝ)) rfl
          |>.eventually (hall x)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 key
    refine ⟨min (δ / 2) (1 / 4), by positivity, min_le_right _ _, fun x v hv hpos => ?_⟩
    have hper : Periodic (fun x => Θ (x, v)) 1 := fun x => hΘp x v
    obtain ⟨x', hx', (he : Θ (x, v) = Θ (x', v))⟩ := hper.exists_mem_Ico₀ one_pos x
    rw [he]
    refine hsub ?_ x' ⟨hx'.1, hx'.2.le⟩ hpos
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [min_le_left (δ / 2) (1 / 4)]
  set Q : C(ℝ × I, S) := ⟨fun p => Θ (p.1, σ' * δ * p.2), hΘ.comp (by fun_prop)⟩
  have hwidth : ∀ s : I, |σ' * δ * (s : ℝ)| ≤ δ := fun s => by
    rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hδ, abs_of_nonneg s.2.1]
    exact mul_le_of_le_one_right hδ.le s.2.2
  have hQU : ∀ x (s : I), 0 < s → j (Q (x, s)) ∈ U := fun x s hs =>
    hδU x _ (hwidth s) (by
      rw [← mul_assoc, ← mul_assoc, hσσ, one_mul]
      exact mul_pos hδ hs)
  have hQ0 : ∀ x, Q (x, 0) = γ x := fun x => by
    show Θ (x, σ' * δ * ((0 : I) : ℝ)) = γ x
    simp [hΘ0]
  have hQoff : ∀ x (s : I), 0 < s → Q (x, s) ∉ graph P c := fun x s hs hG =>
    h.notMem_of_mem_graph hG hends (hQU x s hs)
  have hQface : ∀ x (s : I), 0 < s → Q (x, s) ∈ connectedComponentIn (graph P c)ᶜ y := by
    set A : Set (ℝ × I) := univ ×ˢ Ioc 0 1
    have hA : IsPreconnected A := isPreconnected_univ.prod isPreconnected_Ioc
    set z₀ := Q (1 / 2, 1)
    have hmem : ∀ p ∈ A, Q p ∈ connectedComponentIn (graph P c)ᶜ z₀ := fun p hp =>
      (hA.image Q Q.continuous.continuousOn).subset_connectedComponentIn
        ⟨(1 / 2, 1), ⟨mem_univ _, zero_lt_one, le_rfl⟩, rfl⟩
        (fun _ ⟨p', hp', he⟩ => he ▸ hQoff p'.1 p'.2 hp'.2.1) (mem_image_of_mem Q hp)
    have hhalf' : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    obtain ⟨h0, h1⟩ := hint (1 / 2) (by rw [hhalf']; norm_num)
    have hadj := h.isAdjacentFace_of_mem_closure hP hj hends (l := l) h0 h1 (y := z₀) (by
      refine (mem_closure_iff_nhds.2 fun N hN => ?_)
      change N ∈ 𝓝 (γ (1 / 2)) at hN
      rw [← hQ0] at hN
      have hcl : ((1 / 2 : ℝ), (0 : I)) ∈ closure A := by
        rw [closure_prod_eq, closure_univ, closure_Ioc zero_ne_one]
        exact ⟨mem_univ _, le_rfl, zero_le_one⟩
      obtain ⟨p, hpN, hpA⟩ := mem_closure_iff_nhds.1 hcl _
        (Q.continuous.continuousAt.preimage_mem_nhds hN)
      exact ⟨Q p, hpN, hmem p hpA, hQU p.1 p.2 hpA.2.1⟩)
    intro x s hs
    rw [h.isAdjacentFace_unique hP hj hends hy hadj]
    exact hmem _ ⟨mem_univ _, hs, s.2.2⟩
  -- the preimages in the solid torus
  have hpre : ∀ p : ℝ × I, ∃ w, Φ w = j (Q p) ∧ (p.2 = 0 → w = coverMap (chainArc b sh t l p.1)) ∧
      (0 < p.2 → w ∈ openSolidTorus) := fun p => by
    rcases eq_or_ne p.2 0 with hp | hp
    · refine ⟨coverMap (chainArc b sh t l p.1), ?_, fun _ => rfl, fun h2 => absurd hp h2.ne'⟩
      rw [hjγ, show p = (p.1, 0) from Prod.ext rfl hp, hQ0]
    · obtain ⟨w, hw, hwe⟩ := h.image_eq.ge (hQU p.1 p.2 (unitInterval.pos_iff_ne_zero.2 hp))
      exact ⟨w, hwe, fun h2 => absurd h2 hp, fun _ => hw⟩
  choose w hw hw0 hwo using hpre
  have huniq : ∀ p : ℝ × I, 0 < p.2 → ∀ x, Φ x = j (Q p) → x = w p := fun p hp x hx => by
    have hxo : x ∈ openSolidTorus := by_contra fun hh =>
      h.boundary_notMem x hh (hx ▸ hQU p.1 p.2 hp)
    exact congrArg Subtype.val (h.isOpenEmbedding.injective (a₁ := ⟨x, hxo⟩)
      (a₂ := ⟨w p, hwo p hp⟩) (hx.trans (hw p).symm))
  have hV : ∀ G : Set SolidTorus, IsOpen G → ∀ p₀ : ℝ × I,
      (∀ x, Φ x = j (Q p₀) → x ∈ G) → ∀ᶠ p in 𝓝 p₀, w p ∈ G := fun G hG p₀ hp₀ => by
    have hV' : IsOpen (Φ '' Gᶜ)ᶜ :=
      ((hG.isClosed_compl.isCompact.image Φ.continuous).isClosed).isOpen_compl
    filter_upwards [(j.continuous.comp Q.continuous).continuousAt.preimage_mem_nhds (hV'.mem_nhds
      (show j (Q p₀) ∈ (Φ '' Gᶜ)ᶜ from fun ⟨x, hx, hxe⟩ => hx (hp₀ x hxe)))] with p hp
    by_contra hwG
    exact hp ⟨w p, hwG, hw p⟩
  have hcpos : ∀ p : ℝ × I, 0 < p.2 → ContinuousAt w p := fun p hp =>
    continuousAt_def.2 fun N hN => by
      obtain ⟨N', hN', hN'o, hpN'⟩ := _root_.mem_nhds_iff.1 hN
      exact mem_of_superset (hV N' hN'o p fun x hx => huniq p hp x hx ▸ hpN')
        fun q hq => hN' hq
  have hcinner : ∀ x : ℝ, Int.fract x ≠ 0 → ContinuousAt w (x, 0) := fun x hx =>
    continuousAt_def.2 fun N hN => by
      obtain ⟨N', hN', hN'o, hpN'⟩ := _root_.mem_nhds_iff.1 hN
      obtain ⟨h0, h1⟩ := hint x hx
      refine mem_of_superset (hV N' hN'o (x, 0) fun z hz => ?_) fun q hq => hN' hq
      rw [hQ0] at hz
      rw [hw0 _ rfl] at hpN'
      rwa [h.fibre_arc l _ h0 h1 z hz, ← hchain]
  have hwc : Continuous w := by
    refine continuous_iff_continuousAt.2 fun ⟨x₀, s₀⟩ => ?_
    rcases eq_or_ne s₀ 0 with rfl | hs₀
    swap
    · exact hcpos _ (unitInterval.pos_iff_ne_zero.2 hs₀)
    by_cases hx₀ : Int.fract x₀ = 0
    swap
    · exact hcinner x₀ hx₀
    refine continuousAt_def.2 fun N hN => ?_
    obtain ⟨N', hN', hN'o, hpN'⟩ := _root_.mem_nhds_iff.1 hN
    rw [hw0 _ rfl] at hpN'
    set w₀ := coverMap (chainArc b sh t l x₀)
    set C : Finset SolidTorus := ((Finset.univ : Finset (ZMod n)).image fun i =>
      coverMap (b i.cast 0)).erase w₀
    obtain ⟨G, G', hG, hG', hwG, hCG, hGG⟩ : ∃ G G' : Set SolidTorus, IsOpen G ∧ IsOpen G' ∧
        w₀ ∈ G ∧ ↑C ⊆ G' ∧ Disjoint G G' := by
      obtain ⟨G, G', hG, hG', ha, hb, hd⟩ := SeparatedNhds.of_isCompact_isCompact
        (isCompact_singleton (x := w₀)) C.finite_toSet.isCompact
        (disjoint_singleton_left.2 fun hm => (Finset.mem_erase.1 (Finset.mem_coe.1 hm)).1 rfl)
      exact ⟨G, G', hG, hG', ha rfl, hb, hd⟩
    have hev := hV ((G ∩ N') ∪ G') ((hG.inter hN'o).union hG') (x₀, 0) fun z hz => by
      rw [hQ0, hvtx x₀ hx₀] at hz
      obtain ⟨i, rfl⟩ := h.fibre_vertex _ (hP.ends _).1 z hz
      by_cases hh : coverMap (b i 0) = w₀
      · exact Or.inl (hh ▸ ⟨hwG, hpN'⟩)
      · exact Or.inr (hCG (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hh, Finset.mem_image.2
          ⟨(i : ZMod n), Finset.mem_univ _, h.coverMap_congr (ZMod.intCast_zmod_cast _) 0⟩⟩)))
    obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.1 hev
    obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.1
      ((coverMap.continuous.comp (continuous_chainArc h.glue l)).continuousAt.preimage_mem_nhds
        (x := x₀) ((hG.inter hN'o).mem_nhds ⟨hwG, hpN'⟩))
    set r := min (min r₁ r₂) (1 / 2)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by norm_num)
    set B : Set (ℝ × I) := ball x₀ r ×ˢ {s : I | 0 < s ∧ (s : ℝ) < r}
    have hBc : IsPreconnected B := by
      refine (convex_ball x₀ r).isPreconnected.prod ?_
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [show Subtype.val '' {s : I | 0 < s ∧ (s : ℝ) < r} = Ioo 0 r from
        Subset.antisymm (by rintro _ ⟨s, ⟨a, b⟩, rfl⟩; exact ⟨a, b⟩) fun v hv =>
          ⟨⟨v, hv.1.le, by linarith [hv.2, min_le_right (min r₁ r₂) (1 / 2)]⟩, ⟨hv.1, hv.2⟩, rfl⟩]
      exact isPreconnected_Ioo
    have hBball : ∀ p : ℝ × I, p.1 ∈ ball x₀ r → (p.2 : ℝ) < r → p ∈ ball (x₀, (0 : I)) r₁ :=
      fun p h1 h2 => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
          Icc.coe_zero, sub_zero, abs_of_nonneg p.2.2.1]
        exact ⟨(Metric.mem_ball.1 h1).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
          h2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    -- a point of the half box in `G`
    obtain ⟨p₁, hp₁, hp₁G⟩ : ∃ p₁ ∈ B, w p₁ ∈ G ∩ N' := by
      set x₁ := x₀ + r / 2
      have hx₁ : Int.fract x₁ ≠ 0 := by
        rw [show x₁ = (⌊x₀⌋ : ℝ) + r / 2 by
          have : x₀ - ⌊x₀⌋ = 0 := hx₀
          simp only [x₁]
          linarith, Int.fract_intCast_add, Int.fract_eq_self.2
            ⟨by linarith, by linarith [min_le_right (min r₁ r₂) (1 / 2)]⟩]
        linarith
      have hb₁ : x₁ ∈ ball x₀ r := by
        rw [Metric.mem_ball, Real.dist_eq]
        simp only [x₁, add_sub_cancel_left]
        rw [abs_of_pos (half_pos hr)]
        linarith
      have h1 : w (x₁, 0) ∈ G ∩ N' := by
        rw [hw0 _ rfl]
        exact hr₂sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hb₁)
      have hcl : (x₁, (0 : I)) ∈ closure B := by
        rw [closure_prod_eq]
        refine ⟨subset_closure hb₁, ?_⟩
        rw [mem_closure_iff_nhds]
        intro O hO
        obtain ⟨a, ha, hsub'⟩ := Metric.mem_nhds_iff.1 hO
        refine ⟨⟨min (a / 2) (r / 2), by positivity, by
          linarith [min_le_right (a / 2) (r / 2), min_le_right (min r₁ r₂) (1 / 2)]⟩, hsub' ?_,
          show (0 : ℝ) < min (a / 2) (r / 2) by positivity,
          show min (a / 2) (r / 2) < r by linarith [min_le_right (a / 2) (r / 2)]⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
          abs_of_pos (show (0 : ℝ) < min (a / 2) (r / 2) by positivity)]
        linarith [min_le_left (a / 2) (r / 2)]
      obtain ⟨p, hp, hpB⟩ := mem_closure_iff_nhds.1 hcl _ ((hcinner x₁ hx₁).preimage_mem_nhds
        ((hG.inter hN'o).mem_nhds h1))
      exact ⟨p, hpB, hp⟩
    have hBG : w '' B ⊆ G ∩ N' := by
      refine (hBc.image w fun p hp => (hcpos p hp.2.1).continuousWithinAt)
        |>.subset_left_of_subset_union (hG.inter hN'o) hG' (hGG.mono_left inter_subset_left)
          ?_ ⟨_, mem_image_of_mem w hp₁, hp₁G⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hr₁sub (hBball p hp.1 hp.2.2)
    refine mem_of_superset (prod_mem_nhds (ball_mem_nhds x₀ hr) (ball_mem_nhds (0 : I) hr)) ?_
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg s.2.1] at hs
    rcases eq_or_ne s 0 with rfl | hs0
    · show w (x, 0) ∈ N
      rw [hw0 _ rfl]
      exact hN' (hr₂sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)).2
    · exact hN' (hBG ⟨(x, s), ⟨hx, unitInterval.pos_iff_ne_zero.2 hs0, hs⟩, rfl⟩).2
  -- the lift
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  set f₁ : C(ℝ × I, Circle) := ⟨fun p => (w p).1, continuous_fst.comp hwc⟩
  have hf₀ : Circle.exp (chainArc b sh t l 0).1 = f₁ (0, 0) := by
    show _ = (w (0, 0)).1
    rw [hw0 _ rfl]
    rfl
  obtain ⟨ℓ, ⟨hℓ0, hℓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f₁
    (0, 0) (chainArc b sh t l 0).1 hf₀
  set L : C(ℝ × I, Cover) := ⟨fun p => (ℓ p, (w p).2), ℓ.continuous.prodMk
    (continuous_snd.comp hwc)⟩
  have hLw : ∀ p, coverMap (L p) = w p := fun p =>
    Prod.ext (congrFun hℓ p) rfl
  have hℓchain : ∀ x, ℓ (x, 0) = (chainArc b sh t l x).1 := fun x => by
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun x : ℝ => ℓ (x, 0)) (g₂ := fun x => (chainArc b sh t l x).1)
      (by fun_prop) (continuous_fst.comp (continuous_chainArc h.glue l)) ?_ 0 hℓ0) x
    funext x
    refine (congrFun hℓ (x, 0)).trans ?_
    show (w (x, 0)).1 = _
    rw [hw0 _ rfl]
    rfl
  refine ⟨Q, L, ?_, fun x s => hΘp x _, hQ0, hQface, ?_, fun p => by rw [hLw, hw],
    fun x => ?_, fun x s hs => by rw [hLw]; exact hwo _ hs⟩
  · intro p p' he
    obtain ⟨m, hm⟩ := hΘi (p.1, σ' * δ * p.2) (p'.1, σ' * δ * p'.2)
      ((hwidth p.2).trans (by linarith)) ((hwidth p'.2).trans (by linarith)) he
    rw [one_zpow, one_mul] at hm
    have hne : σ' * δ ≠ 0 := mul_ne_zero (fun h0 => by simp [h0] at hσabs) hδ.ne'
    exact ⟨(Subtype.ext (mul_left_cancel₀ hne (congrArg Prod.snd hm))).symm, m,
      congrArg Prod.fst hm⟩
  · -- the open collar
    have himg : Q '' (univ ×ˢ Ioo 0 1) = ⋃ x₀ : ℝ,
        Θ '' (ball (x₀, (0 : ℝ)) (1 / 2) ∩ {z | 0 < σ' * z.2 ∧ σ' * z.2 < δ}) := by
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨⟨x, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
        refine ⟨x, _, ⟨?_, ?_, ?_⟩, rfl⟩
        · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_self,
            abs_zero, sub_zero]
          exact ⟨by norm_num, (hwidth s).trans_lt (by linarith)⟩
        · show 0 < σ' * (σ' * δ * (s : ℝ))
          rw [← mul_assoc, ← mul_assoc, hσσ, one_mul]
          exact mul_pos hδ hs0
        · show σ' * (σ' * δ * (s : ℝ)) < δ
          rw [← mul_assoc, ← mul_assoc, hσσ, one_mul]
          exact mul_lt_of_lt_one_right hδ hs1
      · rintro ⟨x₀, ⟨x, v⟩, ⟨-, h0, h1⟩, rfl⟩
        simp only at h0 h1
        refine ⟨(x, ⟨σ' * v / δ, (div_nonneg h0.le hδ.le), (div_le_one hδ).2 h1.le⟩),
          ⟨mem_univ _, show 0 < σ' * v / δ from div_pos h0 hδ,
            show σ' * v / δ < 1 from (div_lt_one hδ).2 h1⟩, ?_⟩
        show Θ (x, σ' * δ * (σ' * v / δ)) = Θ (x, v)
        congr 2
        field_simp
        linear_combination v * hσσ
    rw [himg]
    exact isOpen_iUnion fun x₀ => hΘopen _ (isOpen_ball.inter
      ((isOpen_lt (g := fun z : ℝ × ℝ => σ' * z.2) continuous_const (by fun_prop)).inter
        (isOpen_lt (f := fun z : ℝ × ℝ => σ' * z.2) (by fun_prop) continuous_const)))
      x₀ inter_subset_left
  · exact Prod.ext (hℓchain x) (show (w (x, 0)).2 = _ by rw [hw0 _ rfl]; rfl)

/-- The collar of a closed arc is a half collar in the face beside it, and its lift is the chain on
the arc. -/
theorem exists_halfCollar (hX : ∀ x : S, ∃ φ : OpenPartialHomeomorph S ℂ, x ∈ φ.source) {l : ℤ}
    (hloop : ((l + sh : ℤ) : ZMod n) = l) {y : S}
    (hy : IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y)) :
    ∃ (Q : C(ℝ × I, S)) (L : C(ℝ × I, Cover)),
      IsHalfCollar Q (connectedComponentIn (graph P c)ᶜ y) ∧
      (∀ x, Q (x, 0) = c l (fractTime x)) ∧ (∀ p, Φ (coverMap (L p)) = j (Q p)) ∧
      (∀ x, L (x, 0) = chainArc b sh t l x) ∧
      ∀ x (s : I), 0 < s → coverMap (L (x, s)) ∈ openSolidTorus := by
  obtain ⟨Q, L, hinj, hper, h0, hmem, hopen, hL, hL0, hLo⟩ :=
    h.exists_loopCollar hP hj hends hX hloop hy
  exact ⟨Q, L, ⟨hper, hinj, hmem, fun x hx => connectedComponentIn_subset _ _ hx
    (h0 x ▸ Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)), hopen⟩, h0, hL, hL0, hLo⟩

end IsGraphSide

end Manifold3.SeifertIsotopy

end
