/-
Exteriors of tubes cut along a torus, as exteriors of two more tubes.
-/
import Canon.Bridge.Proofs.TuraevViro.CoreOrientation
import Canon.Bridge.Proofs.TuraevViro.SpliceSum
import Canon.Bridge.Proofs.TuraevViro.TorusCutAndFill
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes

/-!
# The exterior of tubes cut along a torus

A closed oriented manifold with framed tubes and a collared torus off them is cut along the torus
and filled: the exterior of the tubes less the band about the torus is the exterior of two more
tubes in the new manifold, and the sum of squared values on the coloured cores grows at most by
the factor `m` at the level `2 m + 1` when the band is put back.

## Main results

* `Canon.IsFramedLinkTubes.exists_disjoint_compact`: tubes squeezed off a compact set.
* `Canon.IsFramedLinkTubes.exists_cutExterior`
-/

noncomputable section

open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff

namespace Canon.IsFramedLinkTubes

variable {k : ℕ} {X : ClosedOrientedManifold 3} {t : Fin k → Circle × ℂ → X.carrier}

/-- The plane squeezed into the disc of radius `R`, the unit circle staying in place. -/
private def squeezeTo (R : ℝ) (w : ℂ) : ℂ := BorromeanTubes.squeeze R ((√(R ^ 2 - 1))⁻¹ • w)

private theorem norm_squeezeTo_lt_one_iff {R : ℝ} (hR : 1 < R) (w : ℂ) :
    ‖squeezeTo R w‖ < 1 ↔ ‖w‖ < 1 := by
  have h1 : 0 < R ^ 2 - 1 := by nlinarith
  have hs : √(R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt h1.le
  have hsp : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.2 h1
  rw [squeezeTo, BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
    norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set s := √(R ^ 2 - 1)
  rw [show R * ((√(1 + (s⁻¹ * ‖w‖) ^ 2))⁻¹ * (s⁻¹ * ‖w‖)) =
    R * (s⁻¹ * ‖w‖) / √(1 + (s⁻¹ * ‖w‖) ^ 2) by ring, div_lt_one (by positivity),
    Real.lt_sqrt (by positivity)]
  rw [show (R * (s⁻¹ * ‖w‖)) ^ 2 = R ^ 2 * (‖w‖ ^ 2 / s ^ 2) by ring,
    show (s⁻¹ * ‖w‖) ^ 2 = ‖w‖ ^ 2 / s ^ 2 by ring, hs]
  have hu : ‖w‖ ^ 2 = ‖w‖ ^ 2 / (R ^ 2 - 1) * (R ^ 2 - 1) := by field_simp
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

private theorem exists_squeezeTo_eq {R : ℝ} (hR : 1 < R) {v : ℂ} (hv : ‖v‖ < R) :
    ∃ w, squeezeTo R w = v := by
  have hs : √(R ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith : 0 < R ^ 2 - 1)).ne'
  have hR0 : R ≠ 0 := by linarith
  have hb : R⁻¹ • v ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_one₀
      (by linarith)]
    exact hv
  refine ⟨√(R ^ 2 - 1) • OpenPartialHomeomorph.univUnitBall.symm (R⁻¹ • v), ?_⟩
  rw [squeezeTo, inv_smul_smul₀ hs, BorromeanTubes.squeeze,
    OpenPartialHomeomorph.univUnitBall.right_inv hb, smul_inv_smul₀ hR0]

/-- **Tubes squeezed off a compact set.**  A compact set off the closed unit tubes is avoided by
tubes with the same open unit tubes. -/
theorem exists_disjoint_compact (h : IsFramedLinkTubes X.orientation t) {K : Set X.carrier}
    (hK : IsCompact K) (hd : ∀ i (q : Circle × ℂ), ‖q.2‖ ≤ 1 → t i q ∉ K) :
    ∃ t' : Fin k → Circle × ℂ → X.carrier, IsFramedLinkTubes X.orientation t' ∧
      (∀ i q, t' i q ∉ K) ∧ ∀ i, t' i '' {q | ‖q.2‖ < 1} = t i '' {q | ‖q.2‖ < 1} := by
  have hev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i (q : Circle × ℂ), ‖q.2‖ ≤ 1 + δ → t i q ∉ K := by
    refine eventually_all.2 fun i => ?_
    have hC : IsCompact (t i ⁻¹' K ∩ {q | ‖q.2‖ ≤ 2}) := by
      refine IsCompact.inter_left ?_ (hK.isClosed.preimage (h.tube i).isOpenEmbedding.continuous)
      rw [show {q : Circle × ℂ | ‖q.2‖ ≤ 2} = univ ×ˢ Metric.closedBall (0 : ℂ) 2 by ext q; simp]
      exact isCompact_univ.prod (isCompact_closedBall _ _)
    rcases (t i ⁻¹' K ∩ {q | ‖q.2‖ ≤ 2}).eq_empty_or_nonempty with he | hne
    · filter_upwards [eventually_le_nhds one_pos] with δ hδ q hq hqK
      exact (he ▸ notMem_empty q) ⟨hqK, show ‖q.2‖ ≤ 2 by linarith⟩
    · obtain ⟨q₀, hq₀, hmin⟩ :=
        hC.exists_isMinOn hne (f := fun q : Circle × ℂ => ‖q.2‖) continuous_snd.norm.continuousOn
      have h1 : 1 < ‖q₀.2‖ := not_le.1 fun hle => hd i q₀ hle hq₀.1
      filter_upwards [eventually_le_nhds one_pos,
        eventually_lt_nhds (sub_pos.2 h1)] with δ hδ hδ' q hq hqK
      have := isMinOn_iff.1 hmin q ⟨hqK, show ‖q.2‖ ≤ 2 by linarith⟩
      linarith
  obtain ⟨δ, hδ, hδ'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  have hR : 1 < 1 + δ := lt_add_of_pos_right 1 hδ'
  let τ : Fin k → Circle × ℂ → X.carrier := fun i q => t i (q.1, squeezeTo (1 + δ) q.2)
  have hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i) := fun i p => by
    have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeezeTo (1 + δ)) p.2 :=
      ((LinearEquiv.smulOfUnit (Units.mk0 (√((1 + δ) ^ 2 - 1))⁻¹ (inv_ne_zero
        (Real.sqrt_pos.2 (by nlinarith : 0 < (1 + δ) ^ 2 - 1)).ne')) :
          ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.2).comp _ _
        (BorromeanTubes.isLocalDiffeomorph_squeeze (by linarith) _)
    exact (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap hs).comp _ _
      ((h.tube i).isLocalDiffeomorph _)
  have hinj : ∀ i, Injective (τ i) := fun i p q e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((h.tube i).isOpenEmbedding.injective e)
    exact Prod.ext e1 (smul_right_injective ℂ (inv_ne_zero
      (Real.sqrt_pos.2 (by nlinarith : 0 < (1 + δ) ^ 2 - 1)).ne')
        (BorromeanTubes.injective_squeeze (by linarith) e2))
  have he : ∀ i, IsOpenEmbedding (τ i) := fun i => .of_continuous_injective_isOpenMap
    (hl i).contMDiff.continuous (hinj i) (hl i).isOpenMap
  obtain ⟨t', ht', himg⟩ := exists_isFramedLinkTubes_of_isLocalDiffeomorph X.orientation he hl
    (fun i j hij => (h.disjoint hij).mono (range_comp_subset_range _ (t i))
      (range_comp_subset_range _ (t j)))
  refine ⟨t', ht', fun i q => ?_, fun i => ?_⟩
  · obtain ⟨p, -, hp⟩ : t' i q ∈ τ i '' {p | (fun _ : ℝ => True) ‖p.2‖} :=
      himg i (fun _ => True) ▸ mem_image_of_mem _ trivial
    exact hp ▸ hδ i _ (BorromeanTubes.norm_squeeze_lt (by linarith) _).le
  · refine (himg i fun x => x < 1).trans (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (norm_squeezeTo_lt_one_iff hR p.2).2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨w, hw⟩ := exists_squeezeTo_eq hR (v := p.2) (lt_trans hp hR)
      refine ⟨(p.1, w), ?_, congrArg (t i) (Prod.ext rfl hw)⟩
      exact (norm_squeezeTo_lt_one_iff hR w).1 (hw ▸ hp)

/-- **The exterior cut along a torus.**  For tubes off a smooth collar of a torus there are two
more tubes in the manifold cut along the torus and filled whose exterior is that of the tubes less
the band, and at every level `2 m + 1` the sum of squared values on the cores of the tubes is at
most `m` times that on all cores of the new tubes. -/
theorem exists_cutExterior (ht : IsFramedLinkTubes X.orientation t)
    {c : (Circle × Circle) × ℝ → X.carrier} (hc : IsOpenEmbedding c)
    (hcd : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c p)
    (hdis : ∀ i q, t i q ∉ range c) :
    ∃ (A : ClosedOrientedManifold 3) (T : Fin (k + 2) → Circle × ℂ → A.carrier),
      IsFramedLinkTubes A.orientation T ∧
      Nonempty (↥((⋃ i, t i '' {q | ‖q.2‖ < 1}) ∪ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ≃ₜ
        ↥(⋃ j, T j '' {q | ‖q.2‖ < 1})ᶜ) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (a : ℂˣ), IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) →
        ∀ θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ,
        (∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W)) →
        ∀ (Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ), IsClosedFunctional θ (2 * m + 1) Φ →
        ∀ (Ψ : SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ), IsClosedFunctional θ (2 * m + 1) Ψ →
        ∀ (C : FramedLink (𝓡 3) A.carrier) (e : Fin (k + 2) ≃ Fin C.numComponents),
        (∀ j u, C.band (e j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
        ∀ (CX : FramedLink (𝓡 3) X.carrier) (eX : Fin k ≃ Fin CX.numComponents),
        (∀ j u, CX.band (eX j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
        ∑ col : Fin k → Fin m, ‖Ψ (SkeinModule.threadEach X.orientation a CX
            fun i => Chebyshev.S ℂ ((col (eX.symm i) : ℕ) : ℤ))‖ ^ 2 ≤
          m * ∑ col : Fin (k + 2) → Fin m, ‖Φ (SkeinModule.threadEach A.orientation a C
            fun i => Chebyshev.S ℂ ((col (e.symm i) : ℕ) : ℤ))‖ ^ 2 := by
  classical
  obtain ⟨A, b, f₁, f, hb, hd₁, ho₁, hi₁, hd, ho, hi, hseam, hmeet, hcover, hrange, hside, hext⟩ :=
    exists_cutTorusFilling hc hcd
  set D : Set A.carrier := {z | ∀ i, z ∉ coreCircle (b i)}
  have hD : IsOpen D := by
    have hcl : IsClosed (⋃ i, coreCircle (b i)) := isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((hb.tube i).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
    convert hcl.isOpen_compl using 1
    ext z
    simp [D]
  have htD : ∀ i q, t i q ∈ f '' D := fun i q => by
    rw [hrange]
    exact fun ⟨p, _, e⟩ => hdis i q ⟨p, e⟩
  have : Nonempty A.carrier := ⟨b 0 (1, 0)⟩
  have hfc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f D :=
    fun z hz => (hd z hz).contMDiffAt.contMDiffWithinAt
  have hinv := fun z (hz : z ∈ D) => map_nhds_and_contMDiffAt_invFunOn hD hfc hi hz
    ((hd z hz).mfderivToContinuousLinearEquiv (by simp)).bijective
  set g : X.carrier → A.carrier := invFunOn f D
  have hopen : IsOpen (f '' D) := isOpen_iff_mem_nhds.2 fun _ ⟨z, hz, e⟩ => by
    rw [← e, ← (hinv z hz).1]
    exact image_mem_map (hD.mem_nhds hz)
  have hgd : ∀ y ∈ f '' D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y ∧
      PreservesOrientationAt X.orientation A.orientation g y := by
    rintro y ⟨z, hz, rfl⟩
    have hgz : g (f z) = z := hi.leftInvOn_invFunOn hz
    have hid : f ∘ g =ᶠ[𝓝 (f z)] id :=
      eventually_of_mem (hopen.mem_nhds ⟨z, hz, rfl⟩) fun w hw => invFunOn_eq hw
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f z) :=
      (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (g (f z)) from hgz.symm ▸ hd z hz).of_comp
        (hinv z hz).2.continuousAt
        (((Diffeomorph.refl (𝓡 3) X.carrier ∞).isLocalDiffeomorph _).congr_of_eventuallyEq hid)
    exact ⟨hl, PreservesOrientationAt.of_comp_left (g := f) (hgz.symm ▸ ho z hz)
      ((preservesOrientationAt_id (f z)).congr hid)
      ((hgz.symm ▸ hd z hz : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (g (f z))).mdifferentiableAt
        (by simp))
      (hl.mdifferentiableAt (by simp))⟩
  have hgi : InjOn g (f '' D) := fun y hy y' hy' e => by
    rw [← invFunOn_eq hy, ← invFunOn_eq hy']
    exact congrArg f e
  let T : Fin (k + 2) → Circle × ℂ → A.carrier := Fin.append (fun i => g ∘ t i) b
  have hTl : ∀ i, T (Fin.castAdd 2 i) = g ∘ t i := fun i => Fin.append_left _ _ i
  have hTr : ∀ i, T (Fin.natAdd k i) = b i := fun i => Fin.append_right _ _ i
  have hgt : ∀ i q, f (g (t i q)) = t i q := fun i q => invFunOn_eq (htD i q)
  have hgmem : ∀ i q, g (t i q) ∈ D := fun i q => invFunOn_mem (htD i q)
  have hdisb : ∀ i j q q', g (t i q) ≠ b j q' := fun i j q q' e => by
    rcases eq_or_ne q'.2 0 with h0 | h0
    · exact hgmem i q j ⟨q'.1, by rw [e]; exact congrArg (b j) (Prod.ext rfl h0.symm)⟩
    · exact hdis i q (hgt i q ▸ e.symm ▸ hside j q' h0)
  have hT : IsFramedLinkTubes A.orientation T := by
    refine ⟨fun j => ?_, fun j j' hjj => ?_, inferInstance⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [hTl]
        exact (ht.tube i).comp_of_range_subset (U := f '' D) (range_subset_iff.2 (htD i)) hgi
          (fun y hy => (hgd y hy).1) fun y hy => (hgd y hy).2
      · rw [hTr]
        exact hb.tube i
    · show Disjoint (range (T j)) (range (T j'))
      revert hjj
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) j' <;> intro hjj <;>
          simp only [hTl, hTr]
      · refine disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ => ?_
        exact disjoint_left.1 (ht.disjoint fun h : i = i' => hjj (h ▸ rfl)) ⟨q, rfl⟩
          ⟨q', hgi (htD i' q') (htD i q) (hq'.trans hq.symm)⟩
      · exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ => hdisb i i' q q' (hq.trans hq'.symm)
      · exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ => hdisb i' i q' q (hq'.trans hq.symm)
      · exact hb.disjoint fun h : i = i' => hjj (h ▸ rfl)
  refine ⟨A, T, hT, ?_, fun m hm a ha θ hθ Φ hΦ Ψ hΨ C e hC CX eX hCX => ?_⟩
  · -- the two exteriors
    set E : Set A.carrier := (⋃ j, T j '' {q | ‖q.2‖ < 1})ᶜ
    set B : Set X.carrier := ((⋃ i, t i '' {q | ‖q.2‖ < 1}) ∪ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
    have hEb : ∀ z ∈ E, z ∈ (⋃ i, b i '' {q | ‖q.2‖ < 1})ᶜ := fun z hz hz' => by
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hz'
      exact hz (mem_iUnion.2 ⟨Fin.natAdd k i, q, hq, by rw [hTr]; exact e⟩)
    have hED : ∀ z ∈ E, z ∈ D := fun z hz i ⟨x, hx⟩ =>
      hEb z hz (mem_iUnion.2 ⟨i, (x, 0), by simp, hx⟩)
    have hmaps : ∀ z ∈ E, f z ∈ B := fun z hz => by
      rintro (h | h)
      · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
        refine hz (mem_iUnion.2 ⟨Fin.castAdd 2 i, q, hq, ?_⟩)
        rw [hTl]
        exact hi (hgmem i q) (hED z hz) ((hgt i q).trans e)
      · exact (hext.subset ⟨z, hEb z hz, rfl⟩) h
    let φ : E → B := fun z => ⟨f z, hmaps z z.2⟩
    have hφc : Continuous φ :=
      (continuousOn_iff_continuous_domRestrict.1 (hfc.continuousOn.mono hED)).subtype_mk _
    have hφb : Bijective φ := by
      refine ⟨fun z z' e => Subtype.ext (hi (hED _ z.2) (hED _ z'.2) (congrArg Subtype.val e)),
        fun y => ?_⟩
      obtain ⟨z, hz, e⟩ : (y : X.carrier) ∈ f '' (⋃ i, b i '' {q | ‖q.2‖ < 1})ᶜ :=
        hext ▸ fun h => y.2 (.inr h)
      have hzD : z ∈ D := fun i ⟨x, hx⟩ => hz (mem_iUnion.2 ⟨i, (x, 0), by simp, hx⟩)
      refine ⟨⟨z, fun hzT => ?_⟩, Subtype.ext e⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hzT
      revert hj
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [hTl]
        rintro ⟨q, hq, rfl⟩
        exact y.2 (.inl (mem_iUnion.2 ⟨i, q, hq, (hgt i q).symm.trans e⟩))
      · rw [hTr]
        exact fun h => hz (mem_iUnion.2 ⟨i, h⟩)
    have : CompactSpace E := isCompact_iff_compactSpace.1 (isOpen_iUnion fun j =>
      (hT.tube j).isOpenEmbedding.isOpenMap _
        (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl.isCompact
    exact ⟨(hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)).symm⟩
  obtain ⟨C₁, e₁, hC₁, -⟩ := CircleSurgery.isFramedLinkTubes_pairTubes.exists_straightCores
  obtain ⟨Φ₁, hΦ₁, hsum⟩ :=
    CircleSurgery.exists_closedFunctional_pairTubes hm ha hθ C₁ e₁ hC₁
  rw [← hsum]
  refine TubeExterior.sum_norm_sq_threadEach_splice_le hm ha hθ
    CircleSurgery.isFramedLinkTubes_pairTubes hT (f := f) hd₁ ?_ ho₁ ?_ hi₁ ?_ ?_ ?_ ?_ hΦ₁ hΦ hΨ
    C₁ e₁ hC₁
    C e hC CX eX ?_
  all_goals simp only [hTr, hTl]
  exacts [hd, ho, hi, hseam, hmeet, hcover, fun j u => (hCX j u).trans
    (congrArg (fun g => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ Link.tubeCover) _)
      (funext fun q => (hgt j q).symm))]

end Canon.IsFramedLinkTubes

end
