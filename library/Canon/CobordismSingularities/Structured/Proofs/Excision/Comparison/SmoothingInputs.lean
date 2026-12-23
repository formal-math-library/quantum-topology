import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedInputs
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.SmoothingMember
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedDefect
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedField
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedSmoothing

/-!
# The banded smoothing of the doubles of a roomy family of configurations

The doubled strata of a roomy family of structured configurations, smooth on some faces, are
smoothed in coordinates with their bands, keeping them over the faces, so finely that points are
near their feet against the widths of the bands and over nearby times, and that the smoothed
doubles are cut over intervals enlarged by a margin.

## Main results

* `IsConfigFamily.surjective_lastTimes_double`: the doubles of a member are cut where it is.
* `exists_isOpen_time_near`: nearness of times keeps over compact sets of the box.
* `IsConfigFamily.exists_doubleSmoothing`
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (chartBase chartIncl chartDrop chartSphere chartBox
  isOpen_chartBox Coords exists_cutInputs)
open CobordismSingularities.StrataSmoothing (StrataCoords IsFootFamily foot)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

/-- **Nearness of times.** There is an open condition on two times and a parameter, met by equal
times over an open set, under which the first time is over a compact subset of the set when the
second is near one of its points. -/
theorem exists_isOpen_time_near {T V : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Bx : Set (T × V)} (hBx : IsOpen Bx) :
    ∃ N : Set ((T × T) × V), IsOpen N ∧ (∀ x ∈ Bx, ((x.1, x.1), x.2) ∈ N) ∧
      ∀ x ∈ Bx, ∃ O C, IsOpen O ∧ x ∈ O ∧ IsCompact C ∧ C ⊆ Bx ∧
        ∀ (t' t : T) (s : V), ((t', t), s) ∈ N → (t, s) ∈ O → (t', s) ∈ C := by
  classical
  have := FiniteDimensional.proper ℝ T
  have := FiniteDimensional.proper ℝ (T × V)
  let r : T × V → ℝ := fun y ↦ if (Bxᶜ).Nonempty then min 1 (Metric.infDist y Bxᶜ / 2) else 1
  have hr : Continuous r := by
    by_cases hne : (Bxᶜ).Nonempty
    · simp only [r, if_pos hne]
      exact continuous_const.min ((Metric.continuous_infDist_pt _).div_const 2)
    · simp only [r, if_neg hne]
      exact continuous_const
  have hr0 : ∀ y ∈ Bx, 0 < r y := fun y hy ↦ by
    by_cases hne : (Bxᶜ).Nonempty
    · simp only [r, if_pos hne]
      exact lt_min one_pos
        (half_pos ((hBx.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h ↦ h hy))
    · simp only [r, if_neg hne]
      exact one_pos
  have hball : ∀ y ∈ Bx, ∀ t' : T, dist t' y.1 ≤ r y → (t', y.2) ∈ Bx := fun y hy t' hd ↦ by
    by_contra hn
    have hne : (Bxᶜ).Nonempty := ⟨_, hn⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := y) (show (t', y.2) ∈ Bxᶜ from hn)
    have h2 : r y ≤ Metric.infDist y Bxᶜ / 2 := by simp [r, if_pos hne]
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] at h1
    linarith [hr0 y hy]
  refine ⟨{x | dist x.1.1 x.1.2 < r (x.1.2, x.2)},
    isOpen_lt (continuous_fst.fst.dist continuous_fst.snd)
      (hr.comp (continuous_fst.snd.prodMk continuous_snd)),
    fun x hx ↦ by simpa using hr0 x hx, fun x hx ↦ ?_⟩
  obtain ⟨C₀, hC₀, hxC₀, hC₀B⟩ := exists_compact_subset hBx hx
  let f : (T × V) × T → T × V := fun y ↦ (y.1.1 + r y.1 • y.2, y.1.2)
  refine ⟨interior C₀, f '' (C₀ ×ˢ Metric.closedBall 0 1), isOpen_interior, hxC₀,
    (hC₀.prod (isCompact_closedBall _ _)).image ((continuous_fst.fst.add
      ((hr.comp continuous_fst).smul continuous_snd)).prodMk continuous_fst.snd), ?_, ?_⟩
  · rintro _ ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
    refine hball y (hC₀B hy) _ ?_
    rw [mem_closedBall_zero_iff] at hu
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 y (hC₀B hy))]
    exact mul_le_of_le_one_right (hr0 y (hC₀B hy)).le hu
  · intro t' t s hN hO
    have hy : (t, s) ∈ C₀ := interior_subset hO
    have h0 := hr0 _ (hC₀B hy)
    refine ⟨((t, s), (r (t, s))⁻¹ • (t' - t)), ⟨hy, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0,
        inv_mul_le_iff₀ h0, mul_one, ← dist_eq_norm]
      exact le_of_lt hN
    · simp [f, smul_smul, mul_inv_cancel₀ h0.ne']

variable {v : ExtSimplex l → ConfigMember X m K} {G : ParamFamily n n m K (ExtSimplex l)} {M : ℕ}

/-- **Cuts of doubles.** Where the projection onto the tangent space of a member surjects onto
the times from `i`, so does that of its double. -/
theorem IsConfigFamily.surjective_lastTimes_double (hv : IsConfigFamily v)
    (hG : G.member = fun s ↦ (v s).base)
    (hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) {j : ℕ} (hj : j ≤ n)
    {q : Coords n M × (Fin l → ℝ)} (hq : q ∈ doubleSet v j)
    {P : Coords n M →L[ℝ] Coords n M}
    (hP : LinearMap.range P.toLinearMap = StrataCoords.tangent (doubleSet v j) q)
    {P' : Coords n (n + 2 + M) →L[ℝ] Coords n (n + 2 + M)}
    (hP' : LinearMap.range P'.toLinearMap = Submodule.span ℝ (tangentConeAt ℝ
      {e | paramIncl (n + 2 + M) (e, (ExtSimplex.chart l).symm q.2) ∈ G.total}
      (chartBase n j M + chartIncl n M q.1)))
    {i : Fin n} (hi : Function.Surjective ((CobordismLow.lastTimes (n + 2 + M) i).comp P')) :
    Function.Surjective ((CobordismLow.lastTimes M i).comp P) := by
  intro w
  obtain ⟨a, ha⟩ := hi w
  obtain ⟨S₀, t, hturn, hiff⟩ := hv.exists_isTurnable_member (M := M) hG q.2 j
  have hq' := (mem_doubleSet_iff hG).1 hq
  set y := chartBase n j M + chartIncl n M q.1
  set T := Submodule.span ℝ (tangentConeAt ℝ
    {e | paramIncl (n + 2 + M) (e, (ExtSimplex.chart l).symm q.2) ∈ G.total} y)
  set sph := (chartSphere n j M hj).toLinearMap
  set Td := StrataCoords.tangent (doubleSet (M := M) v j) q
  have hsph : ∀ w : Fin j → ℝ, ∃ u ∈ T, sph u = w ∧ u.2 = 0 := fun w ↦ by
    have he : inclPoint M (q.1, t) ∈ CobordismSingularities.Excision.placePoint j ⁻¹' S₀ := by
      rw [mem_preimage, ← CobordismSingularities.Excision.inclPoint_chartBase_add (q := (q.1, t))]
      exact (hiff _).1 hq'
    obtain ⟨u, hu, huw, hu2⟩ := hturn.chartSphere_surjective hj he w
    refine ⟨u, ?_, huw, hu2⟩
    show u ∈ Submodule.span ℝ _
    rwa [show {e | paramIncl (n + 2 + M) (e, (ExtSimplex.chart l).symm q.2) ∈ G.total} =
      {x | (x, t) ∈ inclPoint (n + 2 + M) ⁻¹' S₀} from Set.ext hiff]
  have hι : Function.Injective (chartIncl n M).toLinearMap :=
    Function.LeftInverse.injective (g := chartDrop n M)
      CobordismSingularities.Excision.chartDrop_chartIncl
  -- the placed tangent vectors of the double are those of the member without sphere coordinates
  have hle : Td.map (chartIncl n M).toLinearMap ≤ T ⊓ LinearMap.ker sph := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 fun u hu ↦ ⟨Submodule.subset_span ?_,
      CobordismSingularities.Excision.chartSphere_chartIncl hj _⟩
    have hd : HasFDerivAt (fun e ↦ chartBase n j M + chartIncl n M e) (chartIncl n M) q.1 :=
      (chartIncl n M).hasFDerivAt.const_add _
    exact tangentConeAt_mono (by rintro _ ⟨e, he, rfl⟩; exact (mem_doubleSet_iff hG).1 he)
      (hd.hasFDerivWithinAt.mapsTo_tangent_cone hu)
  have hT : Module.finrank ℝ T = n :=
    ((G.isFibrewiseSubmanifold_total hN).preimage
      (ExtSimplex.chart l).symm.continuous).finrank_span_tangentConeAt (p := (y, q.2)) hq'
  have hker : Module.finrank ℝ (T ⊓ LinearMap.ker sph : Submodule ℝ _) ≤ n - j := by
    have hsur : Function.Surjective (sph.comp T.subtype) := fun w ↦
      let ⟨u, hu, huw, _⟩ := hsph w
      ⟨⟨u, hu⟩, huw⟩
    have h := (sph.comp T.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsur, finrank_top, hT, Module.finrank_fin_fun] at h
    rw [← Submodule.map_comap_subtype, ← LinearMap.ker_comp,
      ← (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq]
    omega
  have heq : Td.map (chartIncl n M).toLinearMap = T ⊓ LinearMap.ker sph := by
    refine Submodule.eq_of_le_of_finrank_le hle (hker.trans_eq ?_)
    rw [← (Submodule.equivMapOfInjective _ hι _).finrank_eq]
    exact ((hv.isFibrewiseSubmanifold_doubleSet hG hN hj).finrank_span_tangentConeAt hq).symm
  have hu : P' a ∈ T := hP'.le ⟨a, rfl⟩
  obtain ⟨u₀, hu₀, hu₀s, hu₀2⟩ := hsph (sph (P' a))
  obtain ⟨d, hd, hde⟩ : P' a - u₀ ∈ Td.map (chartIncl n M).toLinearMap := by
    rw [heq]
    exact ⟨T.sub_mem hu hu₀, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hu₀s, sub_self]⟩
  obtain ⟨b, rfl⟩ : d ∈ LinearMap.range P.toLinearMap := hP.ge hd
  refine ⟨b, ?_⟩
  rw [← ha]
  funext r
  have h2 := congrArg (fun e : Coords n (n + 2 + M) ↦ e.2 r.1) hde
  simp only [Prod.snd_sub, hu₀2, sub_zero] at h2
  exact h2
/-- **Smoothing of the doubles.** The doubles of a roomy family of configurations, smooth on
some faces, have a smoothing as banded strata which keeps them over these faces. -/
theorem IsConfigFamily.exists_doubleSmoothing (hv : IsConfigFamily v) (hX : IsLinkData X)
    (hkn : k ≤ n) (hr : IsRoomyFamily fun s ↦ (v s).base) {F : Finset (Fin (l + 1))}
    (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ (M : ℕ) (hk : k ≤ M) (G : ParamFamily n n m K (ExtSimplex l)),
      G.member = (fun s ↦ (v s).base) ∧
        (∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β)) ∧
          ∃ δ wd Γ g W Z, IsDoubleSmoothing hk v G (faceUnion F) δ wd Γ g W Z := by
  classical
  obtain ⟨G, hG⟩ := hv.fieldFamily.isMemberFamily
  obtain ⟨N₀, hN₀⟩ := G.exists_forall_isParamFamilyIn
  obtain ⟨r, hfaces⟩ := exists_isSmoothFamilyOn_faces (G := G) (hG ▸ hF)
  let M := max (max N₀ r) k
  have hkM : k ≤ M := le_max_right _ _
  have hN : ∀ β, IsParamFamilyIn n (n + 2 + M) G.grid (G.part β) := fun β ↦
    (hN₀ β).mono (((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_add_left M (n + 2)))
  have hsm := hfaces (n + 2 + M)
    (((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_add_left M (n + 2)))
  let ch := ExtSimplex.chart l
  set B := configCoords n hkM
  let S : Fin (k + 1) → Set (Coords n M × (Fin l → ℝ)) := fun j ↦ doubleSet (M := M) v j
  have hjn : ∀ j : Fin (k + 1), (j : ℕ) ≤ n := fun j ↦ (Nat.lt_succ_iff.1 j.isLt).trans hkn
  -- the bands and the defects
  obtain ⟨ε, hε⟩ := hv.exists_configWidth hG
  have hb := hε.isBandedStrata hv hX hkn hG hN hkM
  let Γ : Set ((Fin l → ℝ) → Fin l → ℝ) := {ψ | ∃ j ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l,
    ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧ (∀ v, (γ v).1 j = 0) ∧ ψ = ch ∘ γ}
  have hΓ := hε.isSmoothAlong_of_faces hv hkn hG hN hsm (Γ := Γ) fun ψ hψ ↦ hψ
  have hw := hε.isWidthOn (M := M) hkM
  obtain ⟨c, W₀, C₀, hc, hc1, hC⟩ := B.exists_bandedField hb hw hΓ
  obtain ⟨g, W, hg, -⟩ := B.exists_bandedDefect hb hΓ (hw.const_mul hc)
    (fun q hq ↦ mul_le_of_le_one_left (hw.pos q hq).le hc1) hC
  let wd : (Fin n → ℝ) × (Fin l → ℝ) → ℝ := fun x ↦ c * ε x / 2
  have hwdc : Continuous wd := (continuous_const.mul hε.smooth.continuous).div_const 2
  have hwd0 : ∀ x ∈ chartBox G.grid, 0 < wd x := fun x hx ↦ half_pos (mul_pos hc (hε.pos x hx))
  have hwdε : ∀ x ∈ chartBox G.grid, wd x ≤ ε x := fun x hx ↦ by
    have := mul_le_of_le_one_left (hε.pos x hx).le hc1
    have := hwd0 x hx
    simp only [wd] at this ⊢
    linarith
  -- the cuts
  have hr' : IsRoomyFamily fun s ↦ G.member s := by rwa [hG]
  obtain ⟨_, _, δ, R', -, -, -, hδ, -, hSR', hR'spec⟩ := exists_cutInputs hN hr'
  let lo : ∀ i, Fin (K i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.lo i j).comp ⟨ch.symm, ch.symm.continuous⟩ - δ
  let hi : ∀ i, Fin (K i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.hi i j).comp ⟨ch.symm, ch.symm.continuous⟩ + δ
  choose Ri hRi hRiS hRiinj using fun j ↦ StrataSmoothing.exists_isOpen_injOn_tangent
    (hg.isOpen j) (hg.controlled j).smooth (hg.subset j) (hg.ker_eq j)
  let R : Fin (k + 1) → Set ((Coords n M × (Fin l → ℝ)) × (Coords n M →L[ℝ] Coords n M)) :=
    fun j ↦ Ri j ∩ {z | ∀ i jj, z.1.1.2 i ∈ Icc (lo i jj z.1.2) (hi i jj z.1.2) →
      Function.Surjective ((CobordismLow.lastTimes M i).comp z.2)}
  have hR : ∀ j, IsOpen (R j) := fun j ↦
    (hRi j).inter (isOpen_setOfPred_surjective_lastTimes lo hi)
  have hSR : ∀ j, ∀ q ∈ S j, ∀ P : Coords n M →L[ℝ] Coords n M, IsIdempotentElem P →
      LinearMap.range P.toLinearMap = StrataCoords.tangent (S j) q → (q, P) ∈ R j := by
    intro j q hq P hP hrange
    set y := chartBase n (j : ℕ) M + chartIncl n M q.1
    set T := Submodule.span ℝ (tangentConeAt ℝ
      {e | paramIncl (n + 2 + M) (e, ch.symm q.2) ∈ G.total} y)
    obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype T)
    let P' : Coords n (n + 2 + M) →L[ℝ] Coords n (n + 2 + M) :=
      LinearMap.toContinuousLinearMap (T.subtype ∘ₗ π)
    have hfix : ∀ u : T, π u = u := LinearMap.congr_fun hπ
    have hP' : IsIdempotentElem P' := ContinuousLinearMap.ext fun x ↦ by
      show ((π ((π x : T) : Coords n (n + 2 + M))) : Coords n (n + 2 + M)) = (π x : T)
      rw [hfix]
    have hrange' : LinearMap.range P'.toLinearMap = T := le_antisymm
      (by rintro _ ⟨x, rfl⟩; exact (π x).2) fun x hx ↦ ⟨x, congrArg Subtype.val (hfix ⟨x, hx⟩)⟩
    have hspec := hR'spec (y, q.2) P'
      (hSR' (y, q.2) ((mem_doubleSet_iff hG).1 hq) P' hP' hrange')
    refine ⟨hRiS j q hq P hP hrange, fun i jj h ↦ hv.surjective_lastTimes_double hG hN (hjn j) hq
      hrange hrange' (hspec.2 i jj ?_)⟩
    show (0 + q.1.2) i ∈ _
    rwa [zero_add]
  -- nearness to the feet
  let τ := ContinuousLinearMap.snd ℝ (Fin M → ℝ) (Fin n → ℝ)
  obtain ⟨Nc, hNc, hNcS, hNccpt⟩ := StrataSmoothing.exists_isOpen_compact_over
    (E := Coords n M) (τ := τ) (isOpen_chartBox G.grid)
  obtain ⟨Nt, hNt, hNtS, htime⟩ := exists_isOpen_time_near (isOpen_chartBox G.grid)
  let G₀ : Fin (k + 1) → Set ((Coords n M × (Fin l → ℝ)) × Coords n M) := fun _ ↦
    (Nc ∩ (fun x ↦ ((x.1.1.2, x.2.2), x.1.2)) ⁻¹' Nt) ∩
      ({x | dist x.2 x.1.1 < min 1 (wd (x.1.1.2, x.1.2) / 64)} ∩
        {x | wd (x.1.1.2, x.1.2) < 2 * wd (x.2.2, x.1.2)})
  have hwda : Continuous fun x : (Coords n M × (Fin l → ℝ)) × Coords n M ↦ wd (x.1.1.2, x.1.2) :=
    hwdc.comp (continuous_fst.fst.snd.prodMk continuous_fst.snd)
  have hG₀ : ∀ j, IsOpen (G₀ j) := fun _ ↦
    (hNc.inter (hNt.preimage ((continuous_fst.fst.snd.prodMk continuous_snd.snd).prodMk
      continuous_fst.snd))).inter
    ((isOpen_lt (continuous_snd.dist continuous_fst.fst)
      (continuous_const.min (hwda.div_const 64))).inter
      (isOpen_lt hwda (continuous_const.mul
        (hwdc.comp (continuous_snd.snd.prodMk continuous_fst.snd)))))
  have hdom : ∀ (j : Fin (k + 1)), ∀ q ∈ S j, (q.1.2, q.2) ∈ chartBox G.grid :=
    fun j q hq ↦ coordBase_mem_chartBox hG hN hq
  have hSG₀ : ∀ j, ∀ p ∈ S j, (p, p.1) ∈ G₀ j := fun j p hp ↦ by
    have h0 := hwd0 _ (hdom j p hp)
    refine ⟨⟨hNcS p (hdom j p hp), hNtS _ (hdom j p hp)⟩, ?_,
      lt_mul_of_one_lt_left h0 one_lt_two⟩
    show dist p.1 p.1 < _
    rw [dist_self]
    exact lt_min one_pos (div_pos h0 (by norm_num))
  -- the smoothing
  obtain ⟨A, O, Q, N, -, hseg, hZ, hZc, hnear⟩ := StrataCoords.IsBandedDefect.exists_smoothing B
    (τ := τ) (isOpen_chartBox G.grid)
    (fun j x ↦ by
      show (B.proj j x).2 = x.2
      rw [configCoords_proj, Generic.levelProj_snd])
    (fun _ ↦ rfl) hb (fun j K' hK' hK'c ↦ isCompact_doubleSet hG hN hK' hK'c) hg
    ((hwdc.comp (continuous_fst.snd.prodMk continuous_snd)).continuousOn)
    (fun q hq ↦ hwd0 _ hq) (fun q hq ↦ hwdε _ hq) (isClosed_faceUnion F)
    (CobordismSingularities.Excision.isCommonRelSmooth_faceUnion F fun j a ha γ hγ hγ0 ↦
      (hg.controlled j).joint _ ⟨a, ha, γ, hγ, hγ0, rfl⟩)
    hG₀ hSG₀ hR hSR
  set Z := fun j ↦ StrataSmoothing.segmentZeros A τ Q (g j) (N j)
  have hmem : ∀ j, ∀ z ∈ Z j, (z.1, z.2.1) ∈ W j := fun j z hz ↦ (hseg j).subset_dom hz.1
  have hnear' : ∀ j, ∀ z ∈ Z j, ((foot (g j) z, z.2.1), z.1) ∈ G₀ j := hnear
  refine ⟨M, hkM, G, hG, hN, δ, wd, Γ, g, W, Z,
    { continuousOn_width := hwdc.continuousOn
      width_pos := hwd0
      strata :=
        { hb with
          proj_mem := fun i j hij q hq h ↦
            hb.proj_mem i j hij q hq (h.trans_le (hwdε _ (hb.dom j q hq)))
          slide_mem := fun i j hij q hq h a ha ↦ hb.slide_mem i j hij q hq
            (h.trans_le (hwdε _ (hb.dom j q hq))) a (ha.trans_le (hwdε _ (hb.dom j q hq)))
          submersive := fun i j hij q hq h ↦
            hb.submersive i j hij q hq (h.trans_le (hwdε _ (hb.dom j q hq))) }
      defect := hg
      zeros := hZ
      feet := fun j ↦
        { submanifold_base := hb.submanifold j
          isOpen := hg.isOpen j
          subset := hg.subset j
          smooth := (hg.controlled j).smooth
          eq_zero := hg.eq_zero j
          foot_mem := hg.foot_mem j
          submanifold := (hseg j).smoothing.isFibrewiseSubmanifold
          compact_over := fun x s hx ↦ hNccpt (hg.controlled j).smooth (hmem j) (hZc j)
            (fun z hz ↦ (hnear' j z hz).1.1) x s (hdom j (x, s) hx)
          mem := hmem j
          mem_zero_iff := (hseg j).smoothing.mem_zero_iff
          injOn := fun z hz ↦ by
            have hz' := hRiinj j _ _ ((hseg j).smoothing.mem z hz).2.1
              ((hseg j).smoothing.isIdempotentElem z hz)
            rw [(hseg j).smoothing.range_eq z hz] at hz'
            exact hz'.2 }
      compact := hZc
      dist_lt := fun j z hz ↦ (hnear' j z hz).2.1
      width_near := fun j z hz ↦ (hnear' j z hz).2.2
      time_near := fun x hx ↦ by
        obtain ⟨O, C, hO, hxO, hC, hCB, hnb⟩ := htime x hx
        exact ⟨O, C, hO, hxO, hC, hCB, fun j z hz hzO ↦ hnb _ _ _ (hnear' j z hz).1.2 hzO⟩
      margin_pos := hδ
      cuts := fun j z hz i b h w ↦ by
        obtain ⟨u, hu⟩ := ((hseg j).smoothing.mem z hz).2.2 i b h w
        exact ⟨_, ((hseg j).smoothing.range_eq z hz).le ⟨u, rfl⟩, hu⟩
      mem_iff_of_mem := fun j ↦ (hseg j).smoothing.mem_iff_of_mem
      smooth_one := fun j ↦ (hseg j).smoothing.isSmoothFamilyOn_one }⟩

end CobordismSingularities.Structured.Excision
