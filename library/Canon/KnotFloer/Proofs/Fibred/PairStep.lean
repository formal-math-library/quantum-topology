/-
The germ of `R₋` is onto from two good sheets of opposite classes.
-/
import Canon.KnotFloer.Proofs.Fibred.GermCollar
import Canon.KnotFloer.Proofs.Fibred.OpenSide
import Canon.KnotFloer.Proofs.Fibred.PairCore
import Canon.KnotFloer.Proofs.Fibred.SheetEntryGerm
import Canon.KnotFloer.Proofs.Fibred.SlabBottom
import Canon.KnotFloer.Proofs.Fibred.TubeFacts
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet

/-!
# The pair step for one part of the edge

Let two sheets of a piece have maps with a product of zero class.  If the bottoms of their slabs
are equivalences, cocycles modulo two of the cover of the first are rigid over the germ along `R₋`,
the tube of the second has an integral correction on its bad components and the good components of
the second sheet have cocycle bases over the germ, then the germ is onto in the open piece.

## Main results

* `FarFloer.FibredDetection.eventually_isGroupoidOnto_sideGerm_of_pair`
-/

noncomputable section

open Set Filter Topology Real Canon Canon.Sutured Canon.Sutured.Piece
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {P : Piece N} {φ ψ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The open tube in turns. -/
theorem setOf_arg_eq_openTube (hψ : P.IsSheet ψ) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 4) :
    {x | 0 < P.height x ∧ |(ψ x).arg| < 2 * π * a} = openTube P ψ (sin (2 * π * a)) := by
  rw [← sheetTube_inter_eq_openTube hψ ha ha']
  exact Set.ext fun x => ⟨fun h => ⟨h.1, le_of_lt h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The slab and tube inclusions in turns. -/
theorem isGroupoidEquiv_turns (hψ : P.IsSheet ψ) {a η : ℝ} (ha : 0 < a) (ha' : a < 1 / 4)
    (hslab : IsGroupoidEquiv (slabBottom P ψ η (sin (2 * π * a))) (cutInterior P ψ))
    (htube : IsGroupoidEquiv (openTube P ψ (sin (2 * π * a)) ∩
      ({x | (ψ x).im < 0} ∪ sideGerm P.height P.sign η)) (openTube P ψ (sin (2 * π * a)))) :
    IsGroupoidEquiv ({x | 0 < P.height x ∧ ψ x ≠ 1} ∩
      ({x | 0 < (ψ x).arg ∧ (ψ x).arg < 2 * π * a} ∪ sideGerm P.height P.sign η))
      {x | 0 < P.height x ∧ ψ x ≠ 1} ∧
    IsGroupoidEquiv ({x | 0 < P.height x ∧ |(ψ x).arg| < 2 * π * a} ∩
      ({x | (ψ x).arg < 0} ∪ sideGerm P.height P.sign η))
      {x | 0 < P.height x ∧ |(ψ x).arg| < 2 * π * a} := by
  have hset := setOf_arg_eq_openTube hψ ha ha'
  refine ⟨?_, ?_⟩
  · convert hslab using 1
    · ext x
      simp only [slabBottom, cutInterior, mem_inter_iff, mem_union, mem_ofPred_eq, collarAbove]
      constructor
      · rintro ⟨hM, ⟨h1, h2⟩ | hU⟩
        · have hmem : x ∈ openTube P ψ (sin (2 * π * a)) :=
            hset ▸ ⟨hM.1, by rw [abs_of_pos h1]; exact h2⟩
          have him : 0 ≤ (ψ x).im := Complex.arg_nonneg_iff.1 h1.le
          have hne : (ψ x).im ≠ 0 := fun h0 => h1.ne'
            (Complex.arg_eq_zero_iff.2 ⟨hmem.2.1.le, h0⟩)
          exact ⟨.inl ⟨hM.1, hmem.2.1, lt_of_le_of_ne him hne.symm,
            (le_abs_self _).trans_lt hmem.2.2⟩, hM⟩
        · exact ⟨.inr hU, hM⟩
      · rintro ⟨⟨h0, hre, h1, h2⟩ | hU, hM⟩
        · have hmem : x ∈ {x | 0 < P.height x ∧ |(ψ x).arg| < 2 * π * a} := by
            rw [hset]
            exact ⟨h0, hre, by rwa [abs_of_pos h1]⟩
          have harg : 0 < (ψ x).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le)
            fun he => h1.ne' (Complex.arg_eq_zero_iff.1 he.symm).2
          exact ⟨hM, .inl ⟨harg, (le_abs_self _).trans_lt hmem.2⟩⟩
        · exact ⟨hM, .inr hU⟩
    · rfl
  · rw [hset]
    convert htube using 4
    simp [Complex.arg_neg_iff]

/-- **The pair step for `R₋`.** -/
theorem eventually_isGroupoidOnto_sideGerm_of_pair (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hnull : IsNullSheet P (φ * ψ))
    (hslab : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (slabBottom P φ η a) (cutInterior P φ))
    (hslab' : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (slabBottom P ψ η a) (cutInterior P ψ))
    (hrigid : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ q ∈ sideCover P.height φ, ∃ q', q'.1 ∈ sideGerm P.height P.sign η ∧
        JoinedIn (sideCover P.height φ) q q') ∧
      ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover P.height φ) Φ →
        (∀ c d (p : Path c d), (∀ u, p u ∈ sideCover P.height φ ∧
          (p u).1 ∈ sideGerm P.height P.sign η) → Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm P.height P.sign η →
          d.1 ∈ sideGerm P.height P.sign η → (∀ u, p u ∈ sideCover P.height φ) → Φ c d p = 1)
    (hfree : ∀ᶠ η in 𝓝[>] (0 : ℝ), IsPathConnected (sideGerm P.height P.sign η) →
      ∀ o : sideGerm P.height P.sign η,
        IsFreeGroup (FundamentalGroup (sideGerm P.height P.sign η) o))
    {e : ℝ}
    (hbeta : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ β : N → ℝ, ContinuousOn β P.side ∧
      (∀ x ∈ P.side, (x ∉ sheetTube P.height ψ a ∨ x ∈ goodTube P ψ e) → ∃ k : ℤ, β x = k) ∧
      ∀ x ∈ sheetTube P.height ψ a, x ∉ goodTube P ψ e → ∃ k : ℤ,
        (k : ℝ) + a < (ψ x).arg / (2 * π) - β x ∧ (ψ x).arg / (2 * π) - β x < k + 1 - a)
    (he : 0 < e)
    (hbasis : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (n : ℕ) (u v : Fin n → N) (E : ∀ i, Path (u i) (v i)),
      IsCocycleBasis (openSheet P ψ ∩ goodTube P ψ e)
        (openSheet P ψ ∩ goodTube P ψ e ∩ sideGerm P.height P.sign η) E) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  obtain ⟨e₁, he₁, hTφ⟩ := exists_isGroupoidEquiv_half_openTube hφ
  obtain ⟨e₂, he₂, hTψ⟩ := exists_isGroupoidEquiv_half_openTube hψ
  obtain ⟨e₃, he₃, hC₀⟩ := exists_isGroupoidEquiv_openSheet_openTube hψ
  filter_upwards [hslab, hslab', hrigid, hfree, hbasis,
    Ioc_mem_nhdsGT (lt_min he₁ (lt_min he₂ he₃))] with η hsl hsl' ⟨hjoin, hrig⟩ hfr ⟨n, u, v, E, hE⟩
      hη
  have hπ := Real.pi_pos
  set b : ℝ := min (1 / 8) (min e (min e₁ (min e₂ e₃) / (2 * π)))
  have hb : 0 < b := lt_min (by norm_num) (lt_min he (div_pos
    (lt_min he₁ (lt_min he₂ he₃)) two_pi_pos))
  have hsin : Tendsto (fun a => sin (2 * π * a)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (by fun_prop : Continuous fun a : ℝ => sin (2 * π * a)).tendsto 0
      simp only [mul_zero, sin_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with a ha
      exact sin_pos_of_pos_of_lt_pi (mul_pos two_pi_pos ha.1) (by nlinarith [ha.2])
  obtain ⟨a, hsa, hsa', ⟨β, hβ, hβint, hβbad⟩, ha, hab⟩ :=
    ((hsin.eventually hsl).and ((hsin.eventually hsl').and
      (hbeta.and (Ioc_mem_nhdsGT hb)))).exists
  have ha4 : a < 1 / 4 := (hab.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hae : a ≤ e := hab.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs0 : 0 < sin (2 * π * a) :=
    sin_pos_of_pos_of_lt_pi (mul_pos two_pi_pos ha) (by nlinarith)
  have hsle : sin (2 * π * a) ≤ min e₁ (min e₂ e₃) := by
    refine (sin_le (mul_pos two_pi_pos ha).le).trans ?_
    have := hab.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ two_pi_pos] at this
    linarith
  obtain ⟨hslabφ, htubeφ⟩ := isGroupoidEquiv_turns hφ ha ha4 hsa
    (hTφ _ ⟨hs0, hsle.trans (min_le_left _ _)⟩ η (hη.2.trans (min_le_left _ _)) _ (.inl rfl)).1
  obtain ⟨hslabψ, htubeψ⟩ := isGroupoidEquiv_turns hψ ha ha4 hsa'
    (hTψ _ ⟨hs0, hsle.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ η
      (hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))) _ (.inl rfl)).1
  -- the angle of the product
  obtain ⟨θ, hθ, hθe⟩ := hnull
  have hsub : {x | 0 < P.height x} ⊆ P.side := fun x hx => le_of_lt (show 0 < P.height x from hx)
  obtain ⟨Cθ, hCθ⟩ := P.isCompact_side.exists_bound_of_continuousOn (hθ.div_const (2 * π))
  obtain ⟨Cβ, hCβ⟩ := P.isCompact_side.exists_bound_of_continuousOn hβ
  -- the base over the germ
  set Good := goodTube P ψ e
  set Tub : Set N := {x | 0 < P.height x ∧ |(ψ x).arg| < 2 * π * a}
  have hTube : Tub ⊆ sheetTube P.height ψ e := fun x hx =>
    sheetTube_mono hae ⟨le_of_lt hx.1, hx.2⟩
  have hsat : ∀ {x y : N} (p : Path x y), (∀ t, p t ∈ Tub) → x ∈ Good → ∀ t, p t ∈ Good := by
    intro x y p hp hx t
    have hmem : p t ∈ connectedComponentIn (sheetTube P.height ψ e) x :=
      (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, p.source⟩
        (range_subset_iff.2 fun t => hTube (hp t)) (mem_range_self t)
    refine ⟨hTube (hp t), ?_⟩
    rw [← connectedComponentIn_eq hmem]
    exact hx.2
  obtain ⟨hC0T, hC0U⟩ := hC₀ _ ⟨hs0, hsle.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hset : Tub = openTube P ψ (sin (2 * π * a)) := setOf_arg_eq_openTube hψ ha ha4
  have hC0T' : IsGroupoidEquiv (openSheet P ψ ∩ Good) (Tub ∩ Good) := by
    refine IsGroupoidEquiv.inter_saturated ?_ hsat
    rw [hset]
    exact hC0T
  have hC0U' : IsGroupoidEquiv (openSheet P ψ ∩ sideGerm P.height P.sign η ∩ Good)
      (Tub ∩ sideGerm P.height P.sign η ∩ Good) := by
    refine IsGroupoidEquiv.inter_saturated ?_ fun p hp => hsat p fun t => (hp t).1
    rw [hset]
    exact hC0U η (hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))) _ (.inl rfl)
  have hE' : IsCocycleBasis (Tub ∩ Good) (Tub ∩ Good ∩ sideGerm P.height P.sign η) E := by
    have h1 := hE.trans hC0T' inter_subset_left
    rw [inter_right_comm (openSheet P ψ), inter_right_comm Tub] at hC0U'
    exact h1.of_onto hC0U'.toIsGroupoidOnto inter_subset_left
  have hR : {x | (0 < P.height x ∧ |(ψ x).arg| < 2 * π * a) ∧ ∃ i : ℤ, β x = i} = Tub ∩ Good := by
    ext x
    refine ⟨fun ⟨hx, i, hi⟩ => ⟨hx, ?_⟩,
      fun ⟨hx, hg⟩ => ⟨hx, hβint x (le_of_lt hx.1) (.inr hg)⟩⟩
    by_contra hg
    obtain ⟨k, h1, h2⟩ := hβbad x ⟨le_of_lt hx.1, hx.2⟩ hg
    obtain ⟨h3, h4⟩ := abs_lt.1 hx.2
    have h5 : -a < (ψ x).arg / (2 * π) := by rw [lt_div_iff₀ two_pi_pos]; linarith
    have h6 : (ψ x).arg / (2 * π) < a := by rw [div_lt_iff₀ two_pi_pos]; linarith
    rw [hi] at h1 h2
    have h7 : ((k + i : ℤ) : ℝ) < 0 := by push_cast; linarith
    have h8 : (-1 : ℝ) < ((k + i : ℤ) : ℝ) := by push_cast; linarith
    have h9 : k + i < 0 := by exact_mod_cast h7
    have h10 : -1 < k + i := by exact_mod_cast h8
    omega
  -- nonempty germ
  obtain ⟨x₀, hx₀⟩ := (isPathConnected_openSide P).nonempty
  have hn : ∀ x, 0 < P.height x → ‖φ x‖ = 1 := fun x hx => hφ.norm_eq_one x hx.le
  obtain ⟨t₀, ht₀⟩ := exists_mem_sideCover hn hx₀
  obtain ⟨q₀, hq₀, -⟩ := hjoin _ ht₀
  refine isGroupoidOnto_of_opposite_sheets (α := fun x => θ x / (2 * π))
    (isPathConnected_openSide P) (hφ.contMDiff.continuous.continuousOn)
    (hψ.contMDiff.continuous.continuousOn) hn ((hθ.div_const _).mono hsub) (fun x hx => ?_)
    (isOpen_sideGerm P.continuous_height P.continuous_sign η) (sideGerm_subset _ _ _) ⟨_, hq₀⟩
    hfr (fun q => ?_) (fun d hd h0 {c c'} hc hc' p => ?_) ha ha4 hslabφ htubeφ hslabψ htubeψ
    (hβ.mono hsub) (C := max Cθ Cβ) (fun x hx => ⟨(hCθ x (hsub hx)).trans (le_max_left _ _),
      (hCβ x (hsub hx)).trans (le_max_right _ _)⟩)
    (fun x hx hx' => hβint x (hsub hx) (.inl fun h => (h.2.trans_le hx').false))
    (fun x hx hx' => ?_) (e := E) ?_
  · rw [← Pi.mul_apply φ ψ x, ← hθe x (hsub hx), mul_div_cancel₀ _ two_pi_pos.ne']
  · obtain ⟨q', hq', hj⟩ := hjoin q.1 q.2
    exact ⟨⟨q', hj.target_mem⟩, hq', ⟨(hj.somePath.subtypeMk hj.somePath_mem)⟩⟩
  · obtain ⟨Ψ, hΨ, hΨe⟩ := exists_cocycle_of_subtype hd
    have h1 := hrig Ψ hΨ (fun c₁ d₁ r hr => by
      rw [hΨe r fun t => (hr t).1]
      exact h0 _ fun t => (hr t).2) c.1 c'.1 (p.map continuous_subtype_val) hc hc'
      fun t => (p t).2
    rw [hΨe _ fun t => (p t).2] at h1
    exact (VanKampen.congr_of_forall_eq d _ _ fun t => Subtype.ext rfl).trans h1
  · by_cases hg : x ∈ Good
    · exact .inl (hβint x (hsub hx) (.inr hg))
    · exact .inr (hβbad x ⟨le_of_lt hx, hx'⟩ hg)
  · rw [hR]
    exact hE'

end FarFloer.FibredDetection
