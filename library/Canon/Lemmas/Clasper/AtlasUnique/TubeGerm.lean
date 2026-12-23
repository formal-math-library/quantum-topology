/-
Making two atlases agree near the part of the plane under the tubes.
-/
import Canon.Lemmas.Clasper.AtlasUnique.PlanePush

/-!
# Straightening near the plane of the tubes

Two atlases with the same incidences and twists which agree in the plane under the standard tubes
are carried, by a push inside the set covered by the first, to agree on a neighbourhood of that
part of the plane.  The transition is joined to the identity linearly, first cut off towards the
middles of the bands, then on the bands.

## Main results

* `Clasper.IsAtlas.exists_push_germ`.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-- A linear map of `ℝ × ℂ` which is the identity on the plane of height `0` and does not kill
the height is bijective. -/
theorem bijective_of_fix_plane {A : ℝ × ℂ →L[ℝ] ℝ × ℂ} (h : ∀ v : ℂ, A (0, v) = (0, v))
    (h1 : (A (1, 0)).1 ≠ 0) : Bijective A := by
  have key : ∀ p : ℝ × ℂ, A p = p.1 • A (1, 0) + (0, p.2) := fun p => by
    conv_lhs => rw [show p = p.1 • ((1 : ℝ), (0 : ℂ)) + (0, p.2) by simp]
    rw [map_add, map_smul, h]
  have hinj : Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun p hp => by
    have e : p.1 • A (1, 0) + (0, p.2) = 0 := (key p).symm.trans hp
    have e1 : p.1 = 0 := by simpa [h1] using congrArg Prod.fst e
    have e2 : p.2 = 0 := by simpa [e1] using congrArg Prod.snd e
    exact Prod.ext e1 e2
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **A cut-off transition near a compact part of the plane.**  If `F` is the identity on the
plane of height `0` near `K` and has positive Jacobian, the isotopy which moves along `F - id`,
weighted by `η`, is realised near `K` by a family supported in `O`. -/
theorem exists_germFamily {K : Set ℂ} (hK : IsCompact K) {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hKD : ∀ z ∈ K, ((0 : ℝ), z) ∈ D) {F : ℝ × ℂ → ℝ × ℂ} (hF : ContDiffOn ℝ ∞ F D)
    (hdet : ∀ p ∈ D, 0 < (fderiv ℝ F p).det)
    (hplane : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, F (0, w) = (0, w)) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηr : ∀ z, η z ∈ Icc (0 : ℝ) 1) {O V : Set (ℝ × ℂ)} (hO : IsOpen O) (hV : IsOpen V)
    (hfix : ∀ p ∈ V ∩ D, η p.2 • (F p - p) = 0)
    (hmaps : ∀ z ∈ K, ((0 : ℝ), z) ∈ O ∨ ((0 : ℝ), z) ∈ V) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily O Θ ∧
      ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' K), Θ 1 p = p + η p.2 • (F p - p) := by
  let f : ℝ → ℝ × ℂ → ℝ × ℂ := fun s p => p + (s * η p.2) • (F p - p)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ D) :=
    contDiff_snd.contDiffOn.add (((contDiff_fst.mul
      (hη.comp (contDiff_snd.comp contDiff_snd))).contDiffOn).smul
      ((hF.comp contDiff_snd.contDiffOn fun p hp => hp.2).sub contDiff_snd.contDiffOn))
  have hfK : ∀ s, ∀ z ∈ K, f s (0, z) = (0, z) := fun s z hz => by
    simp [f, (hplane z hz).self_of_nhds]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (fun z => ((0 : ℝ), z)) '' K,
      Bijective (fderiv ℝ (f s) p) := by
    rintro s hs _ ⟨z, hz, rfl⟩
    have hzD := hKD z hz
    have hF0 : F (0, z) = (0, z) := (hplane z hz).self_of_nhds
    have hd : HasFDerivAt F (fderiv ℝ F (0, z)) (0, z) :=
      ((hF.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hzD)).hasFDerivAt
    have hb : ∀ v : ℂ, fderiv ℝ F (0, z) (0, v) = (0, v) := fun v => by
      let ι : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
      have hd' : HasFDerivAt F (fderiv ℝ F (0, z)) (ι z) := hd
      have h1 := hd'.comp z ι.hasFDerivAt
      have h2 : HasFDerivAt (F ∘ ι) ι z := ι.hasFDerivAt.congr_of_eventuallyEq
        ((hplane z hz).mono fun w hw => hw)
      exact DFunLike.congr_fun (h1.unique h2) v
    have hα : 0 < (fderiv ℝ F (0, z) (1, 0)).1 := by
      have h1 := hdet _ hzD
      rw [det_eq_of_plane _ fun v => by rw [hb]] at h1
      have e : (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
          ((fderiv ℝ F (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) =
          ContinuousLinearMap.id ℝ ℂ := ContinuousLinearMap.ext fun v => by simp [hb]
      rw [e] at h1
      simpa [ContinuousLinearMap.det] using h1
    have hmul : DifferentiableAt ℝ (fun p : ℝ × ℂ => s * η p.2) (0, z) :=
      ((differentiableAt_const s).mul
        ((hη.differentiable (by simp) z).comp _ differentiableAt_snd))
    have hA := (hasFDerivAt_id ((0 : ℝ), z)).add
      (hmul.hasFDerivAt.smul (hd.sub (hasFDerivAt_id _)))
    rw [(show HasFDerivAt (f s) _ ((0 : ℝ), z) from hA).fderiv]
    refine bijective_of_fix_plane (fun v => ?_) (ne_of_gt ?_)
    · simp [hF0, hb]
    · simp [hF0]
      obtain ⟨w0, w1⟩ := hηr z
      have h2 : 0 ≤ s * η z := mul_nonneg hs.1 w0
      have h3 : s * η z ≤ 1 := mul_le_one₀ hs.2 w0 w1
      rcases eq_or_lt_of_le h3 with h4 | h4
      · rw [h4]; linarith
      · nlinarith [mul_nonneg h2 hα.le]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) ((fun z => ((0 : ℝ), z)) '' K) := by
    rintro s - _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    rwa [hfK s z hz, hfK s z' hz'] at e
  have hmaps' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (fun z => ((0 : ℝ), z)) '' K, f s p ∈ O ∨ p ∈ V := by
    rintro s - _ ⟨z, hz, rfl⟩
    rw [hfK s z hz]
    exact hmaps z hz
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending
    (hK.image (by fun_prop)) hD (image_subset_iff.2 hKD) hf (fun p _ => by simp [f]) hO hV
    (fun s p hp => by simp [f, mul_smul, hfix p hp]) hinj hder hmaps'
  refine ⟨Θ, hΘ, hev.mono fun p hp => ?_⟩
  rw [hp 1, hτ1]
  simp [f]

variable {nl nd nn : ℕ}

/-- The part of the plane under the tubes short of the middles of the bands. -/
def innerPlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set ℂ :=
  tubePlane c ∩ {z | ∀ k, slotCoord k z ≤ 22 / 10}

/-- A cut-off function for the part short of the middles of the bands. -/
theorem exists_innerCutoff (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ (∀ z, η z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝ˢ (innerPlane c), η z = 1) ∧
      ∀ z k, 24 / 10 ≤ slotCoord k z → η z = 0 := by
  have hA : IsCompact (innerPlane c) := by
    refine (isCompact_tubePlane c).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (slotCoord k).continuous continuous_const
  have hU : IsOpen {z : ℂ | ∀ k, slotCoord k z < 24 / 10} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (slotCoord k).continuous continuous_const
  obtain ⟨η, h1, h2, h3, C, -, hCU, h4⟩ := exists_contDiff_eq_one_near hA hU
    fun z hz k => (hz.2 k).trans_lt (by norm_num)
  exact ⟨η, h1, h2, h3, fun z k hz => h4 z fun hzC => (hCU hzC k).not_ge hz⟩

/-- The support of the straightening at a constituent. -/
def innerBox (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set (ℝ × ℂ) :=
  coreDomain c ∩ {p | |p.1| < 1 / 2 ∧ ∀ k, slotCoord k p.2 < 5 / 2}

/-- The box at a constituent is open. -/
theorem isOpen_innerBox (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsOpen (innerBox c) := by
  have h : IsOpen {p : ℝ × ℂ | ∀ k, slotCoord k p.2 < 5 / 2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((slotCoord k).continuous.comp continuous_snd) continuous_const
  exact (isOpen_coreDomain c).inter ((isOpen_lt continuous_fst.abs continuous_const).inter h)

/-- The support of the straightening on a band. -/
def middleBox : Set (ℝ × ℂ) := {b | |b.1| < 1 / 2 ∧ |b.2.re| < 11 / 20 ∧ |b.2.im| < 43 / 20}

/-- The box on a band is open. -/
theorem isOpen_middleBox : IsOpen middleBox :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const).inter
      (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const))

/-- The support on a band lies in the box around it. -/
theorem middleBox_subset : middleBox ⊆ bandBox := fun _ hb =>
  ⟨hb.1.trans (by norm_num), hb.2.1.trans (by norm_num), hb.2.2.trans (by norm_num)⟩

/-- The point under the tubes given by band coordinates. -/
theorem bandLine_mem_tubePlane {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hx : endConstituent x = c) {w : ℂ}
    (hw : w ∈ bandRings) : bandLine (endSlot x) w ∈ tubePlane c :=
  mem_iUnion.2 ⟨⟨x, hx⟩, Or.inr ⟨w, hw, rfl⟩⟩

/-- The coordinates of a point in band coordinates. -/
theorem slotCoord_bandLine_le {k : Fin 3} {w : ℂ} (hw : w ∈ bandPlane) {r : ℝ} (hr : 11 / 10 ≤ r)
    (h : w.re + 13 / 5 ≤ r) (j : Fin 3) : slotCoord j (bandLine k w) ≤ r := by
  rcases eq_or_ne j k with rfl | hj
  · rwa [slotCoord_bandLine]
  · exact ((slotCoord_other_bandShift hj (mem_bandBox_of_mem_bandPlane hw)).le).trans hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {ne : ℕ} {leaf leaf' : Fin nl → Set M} {diskLeaf diskLeaf' : Fin nd → Set M}
  {node node' : Fin nn → Set M} {edge edge' : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [FiniteDimensional ℝ E] in
/-- A point with small coordinates at a constituent is not in the part of a band box where both
coordinates along the band are large. -/
theorem IsAtlas.chart_ne_bandChart
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c)
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {b : ℝ × ℂ} (hb : b ∈ bandBox) {r : ℝ}
    (hr : ∀ k, slotCoord k p.2 < r) (h1 : r ≤ b.2.re + 13 / 5) (h2 : r ≤ -b.2.re + 13 / 5) :
    χ c p ≠ bandChart χ x b := by
  intro he
  rcases h.chart_eq_bandChart x hb hp he with ⟨-, e⟩ | ⟨y, -, -, -, e⟩
  · have := hr (endSlot x)
    rw [e, slotCoord_slotRot_bandShift] at this
    linarith
  · have := hr (endSlot y)
    rw [e, slotCoord_slotRot_bandShift, bandSwap_re] at this
    linarith

/-- The straightening at one constituent. -/
theorem IsAtlas.exists_innerFamily (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf' diskLeaf' node' edge' ends twist χ') (c : Fin nl ⊕ Fin nd ⊕ Fin nn)
    (hpl : ∀ᶠ z in 𝓝ˢ (tubePlane c), χ c (0, z) = χ' c (0, z)) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily (innerBox c) Θ ∧
      (∀ᶠ z in 𝓝ˢ (tubePlane c ∩ {z | ∀ k, slotCoord k z ≤ 51 / 20}), Θ 1 (0, z) = (0, z)) ∧
      ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' innerPlane c), χ c (Θ 1 p) = χ' c p := by
  obtain ⟨η, hη, hηr, hη1, hη0⟩ := exists_innerCutoff c
  obtain ⟨F, hD, hF, hFp, hFu⟩ := exists_spaceTransition (isOpen_coreDomain c)
    ((h.1 c).mono (coreDomain_subset c)) (fun p hp => (h.2.1 c p hp.1).2) (h.injOn_coreDomain c)
    (isOpen_coreDomain c) ((h'.1 c).mono (coreDomain_subset c)) (fun p hp => (h'.2.1 c p hp.1).2)
  let K : Set ℂ := tubePlane c ∩ {z | ∀ k, slotCoord k z ≤ 51 / 20}
  have hK : IsCompact K := by
    refine (isCompact_tubePlane c).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (slotCoord k).continuous continuous_const
  have hcore : ∀ z ∈ K, ((0 : ℝ), z) ∈ coreDomain c := by
    intro z hz
    refine ⟨?_, fun k => (hz.2 k).trans_lt (by norm_num)⟩
    rcases tubePlane_cases hz.1 with ⟨hi, hn⟩ | ⟨x, hx, w, hw, rfl⟩
    · exact coreDomain_subset c (mk_mem_coreDomain_of_mem_interior (by norm_num)
        ⟨hi, fun hb => by linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hb)]⟩)
    · subst hx
      exact slotRot_bandShift_mem_chartDomain x (mem_bandBox_of_mem_bandPlane hw.1)
  have hev : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ((0 : ℝ), w) ∈ coreDomain c ∧ χ c (0, w) = χ' c (0, w) :=
    fun z hz => Filter.Eventually.and (((isOpen_coreDomain c).preimage (by fun_prop : Continuous
      fun w : ℂ => ((0 : ℝ), w))).mem_nhds (hcore z hz)) (nhds_le_nhdsSet hz.1 hpl)
  have hmem : ∀ z ∈ K, ((0 : ℝ), z) ∈ coreDomain c ∩ χ' c ⁻¹' (χ c '' coreDomain c) := fun z hz =>
    ⟨hcore z hz, _, hcore z hz, (hev z hz).self_of_nhds.2⟩
  obtain ⟨Θ, hΘ, hΘev⟩ := exists_germFamily hK hD hmem hF (fun p hp => (hFp p hp).2.2)
    (fun z hz => (hev z hz).mono fun w hw => hFu _ hw.1 _ hw.1 hw.2) hη hηr (isOpen_innerBox c)
    (V := ⋃ k, {p : ℝ × ℂ | 49 / 20 < slotCoord k p.2})
    (isOpen_iUnion fun k =>
      isOpen_lt continuous_const ((slotCoord k).continuous.comp continuous_snd))
    (fun p hp => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp.1
      have hk : 49 / 20 < slotCoord k p.2 := hk
      rw [hη0 p.2 k (by linarith), zero_smul])
    (fun z hz => by
      by_cases hall : ∀ k, slotCoord k z < 5 / 2
      · exact Or.inl ⟨hcore z hz, by norm_num, hall⟩
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
        show 49 / 20 < slotCoord k z
        linarith)
  refine ⟨Θ, hΘ, ?_, ?_⟩
  · rw [eventually_nhdsSet_iff_forall]
    intro z hz
    filter_upwards [((Continuous.prodMk continuous_const continuous_id).tendsto z).eventually
      (nhds_le_nhdsSet (mem_image_of_mem _ hz) hΘev), hev z hz] with w hw hw'
    simp only [id_eq] at hw
    rw [hw, hFu _ hw'.1 _ hw'.1 hw'.2]
    simp
  · have hsub : innerPlane c ⊆ K := fun z hz =>
      ⟨hz.1, fun k => (hz.2 k).trans (by norm_num)⟩
    have hfst : ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' innerPlane c), η p.2 = 1 := by
      rw [eventually_nhdsSet_iff_forall]
      rintro _ ⟨z, hz, rfl⟩
      exact (continuous_snd.tendsto ((0 : ℝ), z)).eventually (nhds_le_nhdsSet hz hη1)
    filter_upwards [nhdsSet_mono (image_mono hsub) hΘev, hfst,
      hD.mem_nhdsSet.2 (image_subset_iff.2 fun z hz => hmem z (hsub hz))] with p hp hη hpD
    rw [hp, hη, one_smul, add_sub_cancel, (hFp p hpD).2.1]

variable [T2Space M]

/-- The straightenings at all constituents. -/
theorem IsAtlas.exists_push_inner (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf' diskLeaf' node' edge' ends twist χ')
    (hpl : ∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), χ c (0, z) = χ' c (0, z)) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Φ ∧
      (∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), Φ (χ c (0, z)) = χ c (0, z)) ∧
      ∀ c, ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' innerPlane c), Φ (χ c p) = χ' c p := by
  choose Θ hΘ hΘ0 hΘ1 using fun c => h.exists_innerFamily h' c (hpl c)
  have hsub : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, innerBox c ⊆ coreDomain c :=
    fun c => inter_subset_left
  choose P hP hPq using fun c => (hΘ c).exists_isPush Manifold3.stdOrientationRealComplex
    (isOpen_innerBox c) ((h.1 c).mono ((hsub c).trans (coreDomain_subset c)))
    (fun p hp => (h.2.1 c p (coreDomain_subset c (hsub c hp))).2)
    ((h.injOn_coreDomain c).mono (hsub c))
  have hdisj : Pairwise fun c c' => Disjoint (χ c '' innerBox c) (χ c' '' innerBox c') := by
    intro c c' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    exact hne (h.core_eq (hsub c' hp') (hsub c hp) he).1.symm
  obtain ⟨Φ, hΦ, hΦS, hΦid⟩ := Manifold.exists_isPush_pieces hP hdisj
  have hval : ∀ c, ∀ p ∈ coreDomain c, Φ (χ c p) = χ c (Θ c 1 p) := by
    intro c p hp
    by_cases hpO : p ∈ innerBox c
    · rw [hΦS c _ (mem_image_of_mem _ hpO), hPq c p hpO]
    · rw [(hΘ c).eq_of_notMem 1 hpO, hΦid]
      rintro c' ⟨p', hp', he⟩
      obtain ⟨rfl, rfl⟩ := h.core_eq (hsub c' hp') hp he
      exact hpO hp'
  refine ⟨Φ, hΦ.mono (iUnion_subset fun c => (image_mono ((hsub c).trans
    (coreDomain_subset c))).trans (subset_iUnion (fun c => χ c '' chartDomain c) c)),
    fun c => ?_, fun c => ?_⟩
  · -- the plane is fixed
    have hcase : ∀ c, ∀ z ∈ tubePlane c, (∀ k, slotCoord k z < 13 / 5) →
        ∀ᶠ w in 𝓝 z, Φ (χ c (0, w)) = χ c (0, w) := by
      intro c z hz hk
      have hzc : ∀ᶠ w in 𝓝 z, ((0 : ℝ), w) ∈ coreDomain c := by
        refine ((isOpen_coreDomain c).preimage (by fun_prop : Continuous fun w : ℂ =>
          ((0 : ℝ), w))).mem_nhds ⟨?_, hk⟩
        rcases tubePlane_cases hz with ⟨hi, hn⟩ | ⟨x, hx, w, hw, rfl⟩
        · exact coreDomain_subset c (mk_mem_coreDomain_of_mem_interior (by norm_num)
            ⟨hi, fun hb => by linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hb)]⟩)
        · subst hx
          exact slotRot_bandShift_mem_chartDomain x (mem_bandBox_of_mem_bandPlane hw.1)
      by_cases hall : ∀ k, slotCoord k z ≤ 51 / 20
      · filter_upwards [hzc, nhds_le_nhdsSet (show z ∈ tubePlane c ∩ {z | ∀ k,
          slotCoord k z ≤ 51 / 20} from ⟨hz, hall⟩) (hΘ0 c)] with w hw hw'
        rw [hval c _ hw, hw']
      · push Not at hall
        obtain ⟨k, hk'⟩ := hall
        filter_upwards [hzc, ((slotCoord k).continuous.tendsto z).eventually
          (eventually_gt_nhds (show (5 : ℝ) / 2 < slotCoord k z by linarith))] with w hw hw'
        rw [hval c _ hw, (hΘ c).eq_of_notMem 1 fun hO => (hO.2.2 k).not_gt hw']
    rw [eventually_nhdsSet_iff_forall]
    intro z hz
    rcases tubePlane_cases hz with ⟨hi, -⟩ | ⟨x, hx, w, hw, rfl⟩
    · exact hcase c z hz fun k => ((interior_subset hi).2 k).trans_lt (by norm_num)
    subst hx
    rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
    · refine hcase _ _ hz fun k => ?_
      rcases eq_or_ne k (endSlot x) with rfl | hk
      · rw [slotCoord_bandLine]; linarith
      · exact lt_trans (slotCoord_other_bandShift hk (mem_bandBox_of_mem_bandPlane hw.1))
          (by norm_num)
    · have hsmall : ∀ᶠ v in 𝓝 (bandLine (endSlot x) w),
          ((0 : ℝ), bandUnline (endSlot x) v) ∈ bandBox ∧
            |(bandUnline (endSlot x) v).re| < 1 / 20 := by
        refine ((continuous_bandUnline _).tendsto _).eventually
          (p := fun u => ((0 : ℝ), u) ∈ bandBox ∧ |u.re| < 1 / 20) ?_
        rw [bandUnline_bandLine]
        exact Filter.Eventually.and ((isOpen_bandBox.preimage (by fun_prop : Continuous fun u : ℂ =>
          ((0 : ℝ), u))).mem_nhds (mem_bandBox_of_mem_bandPlane hw.1))
          ((Complex.continuous_re.abs.tendsto w).eventually
            (eventually_lt_nhds (show |w.re| < 1 / 20 by rw [hzero]; norm_num)))
      filter_upwards [hsmall] with v ⟨hv, hv'⟩
      refine hΦid _ fun c' ⟨p', hp', he⟩ => ?_
      obtain ⟨v1, v2⟩ := abs_lt.1 hv'
      refine h.chart_ne_bandChart (x := x) (coreDomain_subset c' (hsub c' hp')) hv hp'.2.2
        (by simp only; linarith) (by simp only; linarith) ?_
      simp only [bandChart, slotRot_bandShift_zero, bandLine_bandUnline]
      exact he
    · -- seen from the other end
      obtain ⟨e, b, hxe⟩ : ∃ e b, ends x = (e, b) := ⟨_, _, rfl⟩
      let y := ends.symm (e, !b)
      have hne : x ≠ y := fun hh => by
        have := congrArg (fun z => (ends z).2) hh
        simp [y, hxe] at this
      have hxy : (ends x).1 = (ends y).1 := by simp [y, hxe]
      let σ : ℂ → ℂ := fun u => (bandSwap (twist (ends x).1) (0, u)).2
      have hσc : Continuous σ := by
        simp only [σ]
        cases twist (ends x).1
        · simpa [bandSwap] using continuous_neg
        · exact (Complex.continuous_conj.neg : Continuous fun z : ℂ => -conj z)
      have hσw : σ w ∈ bandRings := bandSwap_mem_bandRings _ hw
      have hre : (σ w).re = -w.re := bandSwap_re _ _
      have h1 := hcase _ _ (bandLine_mem_tubePlane (x := y) rfl hσw) fun k => by
        rcases eq_or_ne k (endSlot y) with rfl | hk
        · rw [slotCoord_bandLine, hre]; linarith
        · exact lt_trans (slotCoord_other_bandShift hk (b := (0, σ w))
            (mem_bandBox_of_mem_bandPlane hσw.1))
            (by norm_num)
      have h2 : ∀ᶠ v in 𝓝 (bandLine (endSlot x) w),
          ((0 : ℝ), bandUnline (endSlot x) v) ∈ bandBox ∧
            Φ (χ (endConstituent y) (0, bandLine (endSlot y) (σ (bandUnline (endSlot x) v)))) =
              χ (endConstituent y) (0, bandLine (endSlot y) (σ (bandUnline (endSlot x) v))) := by
        refine ((continuous_bandUnline _).tendsto _).eventually
          (p := fun u => ((0 : ℝ), u) ∈ bandBox ∧
            Φ (χ (endConstituent y) (0, bandLine (endSlot y) (σ u))) =
              χ (endConstituent y) (0, bandLine (endSlot y) (σ u))) ?_
        rw [bandUnline_bandLine]
        exact Filter.Eventually.and ((isOpen_bandBox.preimage (by fun_prop : Continuous fun u : ℂ =>
          ((0 : ℝ), u))).mem_nhds (mem_bandBox_of_mem_bandPlane hw.1))
          ((((continuous_bandLine _).comp hσc).tendsto w).eventually h1)
      filter_upwards [h2] with v ⟨hv, hv'⟩
      have e1 : χ (endConstituent x) (0, v) =
          χ (endConstituent y) (0, bandLine (endSlot y) (σ (bandUnline (endSlot x) v))) := by
        have := h.bandChart_bandSwap hne hxy hv
        rw [bandSwap_zero] at this
        simpa only [bandChart, slotRot_bandShift_zero, bandLine_bandUnline] using this
      rw [e1, hv']
  · rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨z, hz, rfl⟩
    have hzc : ((0 : ℝ), z) ∈ coreDomain c := by
      refine ⟨?_, fun k => (hz.2 k).trans_lt (by norm_num)⟩
      rcases tubePlane_cases hz.1 with ⟨hi, hn⟩ | ⟨x, hx, w, hw, rfl⟩
      · exact coreDomain_subset c (mk_mem_coreDomain_of_mem_interior (by norm_num)
          ⟨hi, fun hb => by linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hb)]⟩)
      · subst hx
        exact slotRot_bandShift_mem_chartDomain x (mem_bandBox_of_mem_bandPlane hw.1)
    filter_upwards [(isOpen_coreDomain c).mem_nhds hzc,
      nhds_le_nhdsSet (mem_image_of_mem _ hz) (hΘ1 c)] with p hp hp'
    rw [hval c p hp, hp']

omit [T2Space M] in
/-- The straightening on one band. -/
theorem IsAtlas.exists_middleFamily (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf' diskLeaf' node' edge' ends twist χ')
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : x ≠ y) (hxy : (ends x).1 = (ends y).1)
    (hpl : ∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), χ c (0, z) = χ' c (0, z))
    (hin : ∀ c, ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' innerPlane c), χ c p = χ' c p) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily middleBox Θ ∧
      ∀ᶠ b in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' bandRings),
        bandChart χ x (Θ 1 b) = bandChart χ' x b := by
  obtain ⟨F, hD, hF, hFp, hFu⟩ := exists_spaceTransition isOpen_bandBox (h.contMDiffOn_bandChart x)
    (fun b hb => h.preservesAt_bandChart x hb) (h.injOn_bandChart x) isOpen_bandBox
    (h'.contMDiffOn_bandChart x) (fun b hb => h'.preservesAt_bandChart x hb)
  have hev : ∀ z ∈ bandRings, ∀ᶠ w in 𝓝 z,
      ((0 : ℝ), w) ∈ bandBox ∧ bandChart χ x (0, w) = bandChart χ' x (0, w) := fun z hz =>
    Filter.Eventually.and ((isOpen_bandBox.preimage (by fun_prop : Continuous fun w : ℂ =>
      ((0 : ℝ), w))).mem_nhds (mem_bandBox_of_mem_bandPlane hz.1))
      (((continuous_bandLine (endSlot x)).tendsto z).eventually
        (nhds_le_nhdsSet (bandLine_mem_tubePlane rfl hz) (hpl (endConstituent x))))
  have hmem : ∀ z ∈ bandRings,
      ((0 : ℝ), z) ∈ bandBox ∩ bandChart χ' x ⁻¹' (bandChart χ x '' bandBox) := fun z hz =>
    ⟨mem_bandBox_of_mem_bandPlane hz.1, _, mem_bandBox_of_mem_bandPlane hz.1,
      (hev z hz).self_of_nhds.2⟩
  -- near the two ends the atlases agree already
  have hin' : ∀ x, ∀ z ∈ bandRings, z.re ≤ -(11 / 20) →
      ∀ᶠ b in 𝓝 ((0 : ℝ), z), bandChart χ x b = bandChart χ' x b := by
    intro x z hz hre
    have hc : Continuous fun b : ℝ × ℂ => slotRot (endSlot x) (bandShift b) :=
      ((contDiff_slotRot _).comp contDiff_bandShift).continuous
    refine (hc.tendsto _).eventually
      (p := fun p => χ (endConstituent x) p = χ' (endConstituent x) p)
      (nhds_le_nhdsSet ?_ (hin (endConstituent x)))
    refine ⟨bandLine (endSlot x) z, ⟨bandLine_mem_tubePlane rfl hz, fun j => ?_⟩,
      (slotRot_bandShift_zero _ _).symm⟩
    exact slotCoord_bandLine_le hz.1 (by norm_num) (by linarith) j
  obtain ⟨Θ, hΘ, hΘev⟩ := exists_germFamily isCompact_bandRings hD hmem hF
    (fun p hp => (hFp p hp).2.2) (fun z hz => (hev z hz).mono fun w hw => hFu _ hw.1 _ hw.1 hw.2)
    (contDiff_const (c := (1 : ℝ))) (fun _ => ⟨zero_le_one, le_rfl⟩) isOpen_middleBox
    (V := interior {b | b ∈ bandBox ∧ bandChart χ x b = bandChart χ' x b}) isOpen_interior
    (fun b hb => by
      obtain ⟨h1, h2⟩ := interior_subset hb.1
      rw [one_smul, hFu _ h1 _ h1 h2, sub_self])
    (fun z hz => by
      have hzb := mem_bandBox_of_mem_bandPlane hz.1
      by_cases hre : |z.re| < 11 / 20
      · exact Or.inl ⟨by norm_num, hre, hz.1.2.trans_lt (by norm_num)⟩
      refine Or.inr (mem_interior_iff_mem_nhds.2 ?_)
      rcases abs_choice z.re with e | e <;> rw [e, not_lt] at hre
      · have hc : Continuous (bandSwap (twist (ends x).1)) := by
          cases twist (ends x).1
          · exact (continuous_fst.prodMk continuous_snd.neg :
              Continuous fun b : ℝ × ℂ => (b.1, -b.2))
          · exact (continuous_fst.neg.prodMk (Complex.continuous_conj.comp continuous_snd).neg :
              Continuous fun b : ℝ × ℂ => (-b.1, -conj b.2))
        have h1 : ∀ᶠ b in 𝓝 (bandSwap (twist (ends x).1) (0, z)),
            bandChart χ y b = bandChart χ' y b := by
          rw [bandSwap_zero]
          exact hin' y _ (bandSwap_mem_bandRings _ hz) (by rw [bandSwap_re]; simp only; linarith)
        filter_upwards [(hc.tendsto _).eventually h1, isOpen_bandBox.mem_nhds hzb] with b hb hbb
        exact ⟨hbb, by rw [h.bandChart_bandSwap hne hxy hbb, h'.bandChart_bandSwap hne hxy hbb, hb]⟩
      · filter_upwards [hin' x z hz (by linarith), isOpen_bandBox.mem_nhds hzb] with b hb hbb
        exact ⟨hbb, hb⟩)
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [hΘev, hD.mem_nhdsSet.2 (image_subset_iff.2 hmem)] with b hb hbD
  rw [hb, one_smul, add_sub_cancel, (hFp b hbD).2.1]

/-- The straightenings on all bands. -/
theorem IsAtlas.exists_push_middle (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf' diskLeaf' node' edge' ends twist χ')
    (hpl : ∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), χ c (0, z) = χ' c (0, z))
    (hin : ∀ c, ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' innerPlane c), χ c p = χ' c p) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Φ ∧
      ∀ c, ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' tubePlane c), Φ (χ c p) = χ' c p := by
  let xe : Fin ne → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := fun e => ends.symm (e, false)
  have hxe : ∀ e, (ends (xe e)).1 = e := fun e => by simp [xe]
  have hxy : ∀ e, xe e ≠ ends.symm (e, true) := fun e hh =>
    Bool.false_ne_true (congrArg Prod.snd (ends.symm.injective hh))
  choose Θ hΘ hΘev using fun e => h.exists_middleFamily h' (hxy e) (by simp [xe]) hpl hin
  choose P hP hPq using fun e => (hΘ e).exists_isPush Manifold3.stdOrientationRealComplex
    isOpen_middleBox ((h.contMDiffOn_bandChart (xe e)).mono middleBox_subset)
    (fun b hb => h.preservesAt_bandChart (xe e) (middleBox_subset hb))
    ((h.injOn_bandChart (xe e)).mono middleBox_subset)
  have hdisj : Pairwise fun e e' => Disjoint (bandChart χ (xe e) '' middleBox)
      (bandChart χ (xe e') '' middleBox) := by
    intro e e' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', he⟩
    rcases h.bandChart_eq_bandChart (middleBox_subset hb) (middleBox_subset hb') he with
      ⟨e1, -⟩ | ⟨-, e1, -⟩
    · exact hne (by rw [← hxe e, ← hxe e', e1])
    · rw [hxe, hxe] at e1
      exact hne e1.symm
  obtain ⟨Φ, hΦ, hΦS, hΦid⟩ := Manifold.exists_isPush_pieces hP hdisj
  have hval : ∀ e, ∀ b ∈ bandBox, Φ (bandChart χ (xe e) b) = bandChart χ (xe e) (Θ e 1 b) := by
    intro e b hb
    by_cases hbO : b ∈ middleBox
    · rw [hΦS e _ (mem_image_of_mem _ hbO), hPq e b hbO]
    · rw [(hΘ e).eq_of_notMem 1 hbO, hΦid]
      rintro e' ⟨b', hb', he⟩
      rcases h.bandChart_eq_bandChart hb (middleBox_subset hb') he with ⟨e1, e2⟩ | ⟨e1, e3, -⟩
      · exact hbO (e2 ▸ hb')
      · rw [hxe, hxe] at e3
        exact e1 (by rw [e3])
  refine ⟨Φ, hΦ.mono (iUnion_subset fun e => ?_), ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact mem_iUnion.2
      ⟨_, mem_image_of_mem _ (slotRot_bandShift_mem_chartDomain _ (middleBox_subset hb))⟩
  have hB : ∀ x, ∀ w ∈ bandRings,
      ∀ᶠ b in 𝓝 ((0 : ℝ), w), Φ (bandChart χ x b) = bandChart χ' x b := by
    intro x w hw
    have hbox := isOpen_bandBox.mem_nhds (mem_bandBox_of_mem_bandPlane hw.1)
    obtain ⟨e, c, hx⟩ : ∃ e c, ends x = (e, c) := ⟨_, _, rfl⟩
    have hxs : x = ends.symm (e, c) := by rw [← hx, Equiv.symm_apply_apply]
    cases c with
    | false =>
      filter_upwards [nhds_le_nhdsSet (mem_image_of_mem _ hw) (hΘev e), hbox] with b hb hbb
      rw [show x = xe e from hxs, hval e b hbb, hb]
    | true =>
      have hne : x ≠ xe e := fun hh => hxy e (hh.symm.trans hxs)
      have he : (ends x).1 = (ends (xe e)).1 := by rw [hxe, hx]
      have hex : (ends x).1 = e := by rw [hx]
      have hc : Continuous (bandSwap (twist e)) := by
        cases twist e
        · exact (continuous_fst.prodMk continuous_snd.neg :
            Continuous fun b : ℝ × ℂ => (b.1, -b.2))
        · exact (continuous_fst.neg.prodMk (Complex.continuous_conj.comp continuous_snd).neg :
            Continuous fun b : ℝ × ℂ => (-b.1, -conj b.2))
      have h1 : ∀ᶠ b in 𝓝 (bandSwap (twist e) (0, w)),
          bandChart χ (xe e) (Θ e 1 b) = bandChart χ' (xe e) b := by
        rw [bandSwap_zero]
        exact nhds_le_nhdsSet (mem_image_of_mem _ (bandSwap_mem_bandRings _ hw)) (hΘev e)
      filter_upwards [(hc.tendsto _).eventually h1, hbox] with b hb hbb
      rw [h.bandChart_bandSwap hne he hbb, h'.bandChart_bandSwap hne he hbb, hex,
        hval e _ (bandSwap_mem_bandBox _ hbb), hb]
  intro c
  rw [eventually_nhdsSet_iff_forall]
  rintro _ ⟨ζ, hζ, rfl⟩
  rcases tubePlane_cases hζ with ⟨hi, hn⟩ | ⟨x, hx, w, hw, rfl⟩
  · have hcore : ((0 : ℝ), ζ) ∈ coreDomain c := mk_mem_coreDomain_of_mem_interior (by norm_num)
      ⟨hi, fun hb => by linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hb)]⟩
    have hin2 : ζ ∈ innerPlane c :=
      ⟨hζ, fun k => ((interior_subset hi).2 k).trans (by norm_num)⟩
    have hlt : ∀ᶠ p in 𝓝 ((0 : ℝ), ζ), ∀ k, slotCoord k p.2 < 41 / 20 :=
      eventually_all.2 fun k =>
        (((slotCoord k).continuous.comp continuous_snd).tendsto _).eventually
        (eventually_lt_nhds (((interior_subset hi).2 k).trans_lt (by norm_num)))
    filter_upwards [nhds_le_nhdsSet (mem_image_of_mem _ hin2) (hin c),
      (isOpen_coreDomain c).mem_nhds hcore, hlt] with p hp hpc hpk
    rw [hΦid, hp]
    rintro e ⟨b, hb, he⟩
    obtain ⟨b1, b2⟩ := abs_lt.1 hb.2.1
    exact h.chart_ne_bandChart hpc.1 (middleBox_subset hb) hpk (by linarith) (by linarith) he.symm
  · subst hx
    have hc : Continuous fun p : ℝ × ℂ => (p.1, bandUnline (endSlot x) p.2) :=
      continuous_fst.prodMk ((continuous_bandUnline _).comp continuous_snd)
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), bandLine (endSlot x) w),
        Φ (bandChart χ x (p.1, bandUnline (endSlot x) p.2)) =
          bandChart χ' x (p.1, bandUnline (endSlot x) p.2) := by
      refine (hc.tendsto _).eventually
        (p := fun b => Φ (bandChart χ x b) = bandChart χ' x b) ?_
      simp only [bandUnline_bandLine]
      exact hB x w hw
    filter_upwards [h1] with p hp
    have e : slotRot (endSlot x) (bandShift (p.1, bandUnline (endSlot x) p.2)) = p :=
      Prod.ext rfl (bandLine_bandUnline (endSlot x) p.2)
    simpa only [bandChart, e] using hp

/-- **Straightening near the plane of the tubes.** -/
theorem IsAtlas.exists_push_germ (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf' diskLeaf' node' edge' ends twist χ')
    (hpl : ∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), χ c (0, z) = χ' c (0, z)) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Φ ∧
      ∀ c, ∀ᶠ p in 𝓝ˢ ((fun z => ((0 : ℝ), z)) '' tubePlane c), Φ (χ c p) = χ' c p := by
  obtain ⟨Φ₁, hΦ₁, hfix, hin⟩ := h.exists_push_inner h' hpl
  obtain ⟨h₁, hN⟩ := h.map_push hΦ₁
  obtain ⟨Φ₂, hΦ₂, hev⟩ := h₁.exists_push_middle h'
    (fun c => by
      filter_upwards [hfix c, hpl c] with z hz hz'
      exact hz.trans hz') hin
  exact ⟨Φ₁.trans Φ₂, hΦ₁.trans (hN ▸ hΦ₂), hev⟩

end Clasper
