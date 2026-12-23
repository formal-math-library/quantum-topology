/-
Lemmas only: curves that off small discs are near a curve with a node.
-/
import Canon.Lemmas.BareCurves.CleanPart
import Canon.Lemmas.BareCurves.Node.DiscsOrNeck
import Canon.Lemmas.BareCurves.Node.NodeSeries
import Canon.Lemmas.BareCurves.Node.OuterDiscs
import Canon.Lemmas.BareCurves.Node.OuterNeck
import Canon.Lemmas.BareCurves.Node.TailedSurface

/-!
# Curves near a curve with a node, off small discs

A curve that off small discs is a surface near a curve with a node consists of discs near the node,
or of a neck.  In the first case it is a small motion of the curve.  In the second it is a surface
near the curve, with tails and a neck.

## Main results

* `BareCurves.IsNecked`: surfaces with tails and a neck.
* `BareCurves.HasSheets.exists_forall_isOuterPart`: curves near a curve with a node.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

/-- The set `R` is, at the time `t`, the image of **the surface `w` with the tails `ε k * T` and a
neck**: a neck over a disc, outside of it the sheets of `w` with their tails, and elsewhere `w`. -/
def IsNecked {X S : Type} (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)) {n : ℕ} (Ω : Set ℂ)
    (κ : Fin n → ℂ → S) (ε : Fin n → ℂ) (t : ℝ) (T : Series × Series) (w : S → X) (R : Set X) :
    Prop :=
  ∃ (x y : Series × Series) (V B : Series) (m ρ : ℝ), ‖V - monomial 0‖ ≤ 1 / 2 ∧
    (Ω = halfDisc 2 → 0 < ρ) ∧ (Ω = ball 0 2 → ρ < 0) ∧ HasSheetSeries φ Ω κ ε t w x y ∧
    (∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
      (y.1.inner s + T.1.outer s) ^ 2 = V.inner s ^ 2 * ((s - m) ^ 2 + 4 * ρ) ∧
      y.2.inner s + T.2.outer s = B.inner s * (y.1.inner s + T.1.outer s)) ∧
    ∀ z, z ∈ R ↔ (∃ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) ∧ z = w p) ∨
      (∃ k, ∃ a ∈ Ω, 1 / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4 ∧ (t, z) ∈ U ∧
        φ t z = φ t (w (κ k a)) + cutTail (ε k) T a) ∨
      ∃ k, ∃ a ∈ Ω, |ρ| ≤ ‖a‖ ^ 2 ∧ ‖a‖ ≤ 3 / 4 ∧ (t, z) ∈ U ∧ ‖φ t z 0‖ < 1 ∧
        neckChart m x.1 x.2 V B (φ t z) = ![a - ρ / a, ε k * (a + ρ / a), 0]

/-- Near surfaces map a closed set to the same open sets. -/
theorem eventually_mapsTo_nearTangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [CompactSpace S] {u : S → X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {K : Set S}
    (hK : IsClosed K) {V : Set X} (hV : IsOpen V) (h : MapsTo u K V) :
    ∀ᶠ f in nearTangent E u, MapsTo f K V := by
  have h1 (p : S) : (p, u p) ∈ Kᶜ ×ˢ univ ∪ univ ×ˢ V := by
    by_cases hp : p ∈ K
    exacts [.inr ⟨mem_univ _, h hp⟩, .inl ⟨hp, mem_univ _⟩]
  filter_upwards [eventually_forall_mk_mem hu
    ((hK.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hV)) h1] with f hf p hp
  exact ((hf p).resolve_left fun h2 => h2.1 hp).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → u.carrier}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Small discs round the node are separated from the rest of the curve. -/
theorem HasSheets.separatedNhds (h : HasSheets J' i t₀ u.toFun φ U Ω κ)
    (huu : ∀ x y, u.toFun x = u.toFun y → x = y ∨ ∃ k l, x = κ k 0 ∧ y = κ l 0) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (hr : r < 2) :
    SeparatedNhds (u.toFun '' {p | ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ s ∧ κ k a = p})
      (u.toFun '' {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < r ∧ κ k a = p}ᶜ) := by
  have hΩ0 : (0 : ℂ) ∈ Ω := by rcases h.domain with h0 | h0 <;> simp [h0, halfDisc]
  refine SeparatedNhds.of_isCompact_isCompact
    ((h.isClosed_sheets (hsr.trans hr)).isCompact.image u.continuous_toFun)
    ((h.isOpen_discs r).isClosed_compl.isCompact.image u.continuous_toFun) (disjoint_left.2 ?_)
  rintro _ ⟨p, ⟨k, a, ha, has, rfl⟩, rfl⟩ ⟨p', hp', he⟩
  have h0r : ‖(0 : ℂ)‖ < r := by
    rw [norm_zero]
    exact hs.trans_lt hsr
  refine hp' ?_
  by_cases h0 : a = 0
  · subst h0
    rcases huu _ _ he with h1 | ⟨l, -, h1, -⟩
    exacts [⟨k, 0, hΩ0, h0r, h1.symm⟩, ⟨l, 0, hΩ0, h0r, h1.symm⟩]
  · exact ⟨k, a, ha, has.trans_lt hsr, (h.eq_of_eq k a ha h0 _ he).symm⟩

/-- A holomorphic immersion has complex tangent planes. -/
theorem hasComplexPlaneAt_of_isHolomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {L : Set X} {u : BareMap L}
    (hu : u.IsHolomorphic fun _ => J) {p : u.carrier}
    (hu' : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) :
    HasComplexPlaneAt J u.toFun p := by
  refine ⟨hu', fun v hv => ⟨turn v,
    (FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic hJ hu p v).symm, ?_⟩⟩
  rw [← im_conj_planeEquiv_mul, planeEquiv_turn, im_conj_mul_I_mul]
  exact Complex.normSq_pos.2 fun h => hv (planeEquiv.map_eq_zero_iff.1 h)

/-- **Curves near a curve with a node**: a curve that off small discs is a surface near `u` is a
small motion of `u`, or a surface with tails and a neck. -/
theorem HasSheets.exists_forall_isOuterPart (h : HasSheets J' i t₀ u.toFun φ U Ω κ)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hJ : IsSmoothFamily J' t₀)
    (hσ : σ.IsTamed (J' t₀)) (hu : u.IsHolomorphic (fun _ => J' t₀))
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {ε : Fin n → ℂ}
    (hε : IsNodeKind Ω ε)
    (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i → ∃ k, p = κ k 0)
    (huu : ∀ x y, u.toFun x = u.toFun y → x = y ∨ ∃ k l, x = κ k 0 ∧ y = κ l 0)
    {x₀ y₀ : Series × Series} (hxy : HasSheetSeries φ Ω κ ε t₀ u.toFun x₀ y₀)
    (hy1 : ‖y₀.1 - monomial 1‖ ≤ 1 / 8) {𝒰 : Set (u.carrier → X)} (h𝒰 : 𝒰 ∈ nearTangent E u.toFun)
    {𝒯 : Set (Series × Series)} (h𝒯 : 𝒯 ∈ 𝓝 0) :
    ∃ r > 0, r < 2 ∧ ∃ V, IsOpen V ∧ (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ r → u.toFun (κ k a) ∈ V) ∧
      ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u.toFun, ∀ (v : BareMap (range i))
        (e : u.carrier → v.carrier), v.IsHolomorphic (fun _ => J' q.1) →
        IsOuterPart E φ U Ω κ r q.1 v e q.2 → (∀ y ∉ e '' offNode Ω κ r, v.toFun y ∈ V) →
          (∃ e' : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e' ∈ 𝒰) ∨
          ∃ T ∈ 𝒯, ∃ w ∈ 𝒰, IsTailed J' i φ U Ω κ ε (q.1, T) w ∧ IsClean E v ∧
            IsNecked φ U Ω κ ε q.1 T w (range v.toFun) := by
  have hE : Module.finrank ℝ E = 6 := hi.2.1.trans (by simp)
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := hu.1
  obtain ⟨O, hO, hOJ, -⟩ := id hJ
  have hJ₀ : IsAlmostComplexStructure (J' t₀) := hOJ _ (mem_of_mem_nhds hO)
  have huJ := FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic hJ₀ hu
  have hup (p : u.carrier) := hasComplexPlaneAt_of_isHolomorphic hJ₀ hu (hu' p)
  -- the sizes
  obtain ⟨η₀, hη₀, htail⟩ := h.exists_isTailed hE hus hε hxy h𝒰
  obtain ⟨η₁, hη₁, hη𝒯⟩ := Metric.mem_nhds_iff.1 h𝒯
  obtain ⟨η, hη, hη0, hη1, hη2⟩ : ∃ η > 0, η ≤ η₀ ∧ η < η₁ ∧ η ≤ 1 / 8 :=
    ⟨min η₀ (min (η₁ / 2) (1 / 8)), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, hδ, hdisc, hneck⟩ := h.exists_forall_series hus hup u.mapsTo_boundary hε hxy hη
  obtain ⟨r, hr, hr1, hrδ⟩ : ∃ r > 0, r ≤ 1 / 16 ∧ 2 * r ≤ δ :=
    ⟨min (1 / 16) (δ / 2), by positivity, min_le_left _ _,
      by linarith [min_le_right (1 / 16) (δ / 2)]⟩
  -- the surfaces near the curve
  obtain ⟨V₁, V₂, hV₁, hV₂, hDV₁, hDV₂, hVV⟩ :=
    h.separatedNhds huu (s := 1 / 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)
  have hΩ0 : (0 : ℂ) ∈ Ω := by rcases h.domain with h0 | h0 <;> simp [h0, halfDisc]
  have h0 (k : Fin n) {c : ℝ} (hc : 0 < c) : κ k 0 ∈ {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < c ∧ κ k a = p} :=
    ⟨k, 0, hΩ0, by rwa [norm_zero], rfl⟩
  have hclean := eventually_injOn_and_mem_boundary hi hc hJ₀ hσ hu.1 (fun p _ => hu.2 p) hu'
    (h.isOpen_discs (1 / 2)).isClosed_compl
    (fun p hp p' _ he => (huu p p' he).resolve_right fun ⟨k, _, h1, _⟩ =>
      hp (h1 ▸ h0 k (by norm_num)))
    fun p hp hpi => by
      by_contra hpb
      obtain ⟨k, rfl⟩ := huL p ((𝓡∂ 2).compl_boundary (M := u.carrier) ▸ hpb) hpi
      exact hp (h0 k (by norm_num))
  have hm₁ := eventually_mapsTo_nearTangent hus (h.isClosed_sheets (s := 1 / 2) (by norm_num)) hV₁
    fun p hp => hDV₁ ⟨p, hp, rfl⟩
  have hm₂ := eventually_mapsTo_nearTangent hus (h.isOpen_discs 1).isClosed_compl hV₂
    fun p hp => hDV₂ ⟨p, hp, rfl⟩
  refine ⟨r, hr, by linarith, V₁, hV₁,
    fun k a ha har => hDV₁ ⟨_, ⟨k, a, ha, by linarith, rfl⟩, rfl⟩, ?_⟩
  filter_upwards [htail, eventually_forall_hasComplexPlaneAt hJ hus hu' huJ,
    h.eventually_norm_sub_le hus (s := 5 / 4) (by norm_num)
      (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_snd.eventually (hclean.and (hm₁.and hm₂)), tendsto_fst.eventually hO]
    with ⟨t, w⟩ htail hplane hclose ⟨hclean, hm₁, hm₂⟩ ht v e hv ho hoV
  replace hclose := hclose ho.contMDiff
  obtain ⟨hwi, hwd, hwb⟩ := hclean ho.contMDiff ho.mapsTo
  replace htail := htail ho.contMDiff ho.mapsTo (fun p hp => hplane p
    (ho.mem_range (h.isOpen_off (by linarith)) (hOJ _ ht) hv (offNode_subset (by linarith) hp)))
    fun k a ha ha1 => (ho.apply_zero k a ha ha1).2
  have hve (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (har : r < ‖a‖) :
      v.toFun (e (κ k a)) = w (κ k a) := ho.apply_eq _ (h.apply_mem_offNode k ha har)
  have hcl (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha1 : ‖a‖ ≤ 5 / 4) (j : Fin 3) :
      ‖φ t (w (κ k a)) j - φ t₀ (u.toFun (κ k a)) j‖ ≤ min δ (1 / 2) :=
    (norm_le_pi_norm (φ t (w (κ k a)) - φ t₀ (u.toFun (κ k a))) j).trans (hclose k a ha ha1).2.1
  have hb : interior Ω ∩ {a : ℂ | 1 / 2 < ‖a‖ ∧ ‖a‖ < 15 / 8} ⊆ ball 0 (15 / 8) :=
    fun a ha => mem_ball_zero_iff.2 ha.2.2
  rcases (ho.isSheetedPart h hv hr (by linarith)).exists_discs_or_neck hε (by linarith)
    (by linarith) (by norm_num) (by norm_num) hy1 (fun k a ha ha1 => by
      have h1 := hcl k a ha (by linarith) 1
      rw [hxy k a ha ha1.le] at h1
      rw [hve k a ha (by linarith)]
      exact h1.trans (min_le_right _ _)) with ⟨s, A, B, hd, hds⟩ | ⟨m, ρ, A, V, hn⟩
  · left
    have hwA (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (har : 2 * r < ‖a‖) (ha1 : ‖a‖ < 15 / 8) (j : Fin 3) :
        φ t (w (κ k a)) j = A j a + ε k * B j a := by
      rw [← hve k a ha (by linarith), ← hds k a ha har ha1]
      exact (hd.apply_disc k a ha ha1).2.2 j
    obtain ⟨x, y, hx, hy, hxyA⟩ := hdisc A B hd.isRealOn fun k a ha ha1 j => by
      rw [← hwA k a ha (by linarith) (by linarith)]
      exact (hcl k a ha ha1.le j).trans (min_le_left _ _)
    obtain ⟨w', hw', hT', hxy', hsh, hww⟩ := htail (fun k => differentiableOn_pi.2 fun j =>
        (((hd.isRealOn j).1.1.mono hb).add (((hd.isRealOn j).2.1.mono hb).const_mul (ε k))).congr
          fun a ha => hwA k a (interior_subset ha.1) (by linarith [ha.2.1]) ha.2.2 j)
      x y 0 (hx.trans hη0) (hy.trans hη0) (by simpa using hη₀.le) fun k a ha ha1 ha2 => by
        have h1 := hxyA a ha2
        ext j
        fin_cases j
        · exact (ho.apply_zero k a ha (by linarith)).2
        · exact (hwA k a ha (by linarith) (by linarith) 1).trans (by simp [h1, outer])
        · exact (hwA k a ha (by linarith) (by linarith) 2).trans (by simp [h1, outer])
    obtain ⟨e', he'⟩ := ho.exists_diffeomorph h hv hr (by linarith) hd hds hwd hT'.contMDiff
      (fun p => (hT'.hasComplexPlaneAt_of_zero h hus hup p).1) (fun k a ha ha1 => by
        have h1 := hd.apply_disc k a ha ha1
        refine h.isFlatChart.injOn t (ho.mem_and_norm_lt_or_exists (by linarith) h1.1).1
          (hT'.mem k a ha ha1) ?_
        rcases le_or_gt ‖a‖ 1 with ha2 | ha2
        · have h2 := hxyA a ha2
          rw [hxy' k a ha ha2]
          ext j
          fin_cases j
          · exact h1.2.1
          · exact (h1.2.2 1).trans (by simp [h2])
          · exact (h1.2.2 2).trans (by simp [h2])
        · rw [hds k a ha (by linarith) ha1, hve k a ha (by linarith),
            ← hsh k a ha (by linarith) ha1, cutTail_zero, add_zero])
      fun p hp => (hww p fun k a ha ha1 => (hp k a ha (by linarith)).symm).symm
    exact ⟨e', he' ▸ hw'⟩
  · right
    have hwA (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (har : 1 / 2 ≤ ‖a‖) (ha1 : ‖a‖ < 15 / 8) (j : Fin 3) :
        φ t (w (κ k a)) j = A j a + ε k * V j a * neckRoot m ρ a := by
      rw [← hve k a ha (by linarith)]
      exact hn.apply_sheet k a ha (by linarith) ha1 j
    have hρ : |ρ| ≤ r ^ 2 := by linarith [hn.abs_le']
    have hroot {a : ℂ} (ha : 1 / 2 ≤ ‖a‖) : 4 * |ρ| < ‖a - m‖ ^ 2 := by
      have h1 := norm_sub_norm_le a m
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      nlinarith [hn.abs_le]
    obtain ⟨x, y, T, C, hx, hy, hT, hC, hxyA⟩ := hneck m ρ A V (hn.abs_le.trans hrδ)
      (hρ.trans (by nlinarith)) hn.isRealOn fun k a ha ha1 j => by
        rw [← hwA k a ha (by linarith) (by linarith)]
        exact (hcl k a ha ha1.le j).trans (min_le_left _ _)
    obtain ⟨w', hw', hT', hxy', hsh, hww⟩ := htail (fun k => differentiableOn_pi.2 fun j =>
        (((hn.isRealOn j).1.1.mono hb).add ((((hn.isRealOn j).2.1.mono hb).const_mul (ε k)).mul
          fun a ha => (differentiableAt_neckRoot (hroot ha.2.1.le)).differentiableWithinAt)).congr
            fun a ha => hwA k a (interior_subset ha.1) ha.2.1.le ha.2.2 j)
      x y T (hx.trans hη0) (hy.trans hη0) (hT.trans hη0) fun k a ha ha1 ha2 => by
        have h1 := hxyA a ha2
        ext j
        fin_cases j
        · exact (ho.apply_zero k a ha (by linarith)).2
        · exact (hwA k a ha ha1 (by linarith) 1).trans (by simp [h1, h1.1.2.2 ha1, mul_assoc])
        · exact (hwA k a ha ha1 (by linarith) 2).trans (by simp [h1, h1.2.2.2 ha1, mul_assoc])
    have hC1 : ‖C.1 - monomial 0‖ ≤ 1 / 2 := by
      have h1 := (shift.le_opNorm (y₀.1 - monomial 1)).trans
        (mul_le_mul norm_shift_le hy1 (norm_nonneg _) zero_le_one)
      rw [map_sub, shift_monomial] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub C.1 (shift y₀.1) (monomial 0)
      exact h2.trans (by linarith [show ‖shift y₀.1 - monomial 0‖ ≤ 1 * (1 / 8) from h1])
    obtain ⟨B, hB⟩ := (bijective_mulInner (hC1.trans_lt (by norm_num))).2 C.2
    have hB' {s : ℂ} (hs : ‖s‖ ≤ 1) : B.inner s * V 1 s = V 2 s := by
      rw [← (hxyA s hs).1.2.1, ← (hxyA s hs).2.2.1, ← hB, inner_mulInner hs, mul_comm]
    have hoff (c : ℝ) : offNode Ω κ c ⊆ {p | ∃ k, ∃ a ∈ Ω, ‖a‖ < c ∧ κ k a = p}ᶜ :=
      fun p hp ⟨k, a, ha, hac, he⟩ => hp k a ha hac.le he.symm
    refine ⟨T, hη𝒯 (mem_ball_zero_iff.2 (hT.trans_lt hη1)), w', hw', hT',
      ho.isClean h hv hr hr1 hn (hwi.mono (hoff _)) hwd
        (fun p hp => hwb p (hoff _ (offNode_subset (by norm_num) hp))) hVV hoV
        (fun k a ha ha1 => hm₁ ⟨k, a, ha, ha1, rfl⟩) (hm₂.mono_left (hoff 1)),
      x, y, C.1, B, m, ρ, hC1, hn.pos, hn.neg, hxy', fun s hs hs1 => ?_,
      ho.mem_range_iff h hv hr hr1 hn hww hsh fun s hs =>
        ⟨(hxyA s hs).1.1, (hxyA s hs).2.1, (hxyA s hs).1.2.1, hB' hs⟩⟩
    have h1 := hxyA s hs1
    rw [h1.1.2.2 hs, h1.2.2.2 hs, h1.1.2.1, mul_pow, sq_neckRoot (hroot hs), ← hB' hs1, mul_assoc]
    exact ⟨rfl, rfl⟩

end BareCurves
