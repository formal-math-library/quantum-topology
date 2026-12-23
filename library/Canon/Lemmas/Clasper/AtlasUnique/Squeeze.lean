/-
Squeezing the standard tubes of an atlas towards the plane of the surface.
-/
import Canon.Lemmas.Clasper.AtlasUnique.TubeGerm

/-!
# Squeezing the tubes of an atlas

For every `ε ∈ (0, 1]` a push inside the set covered by an atlas multiplies the height by `ε` over
the parts of the plane under the standard tubes, for heights at most `3/10`.  It is made of one
push short of the middles of the bands and one on the bands.

## Main results

* `Clasper.IsAtlas.exists_push_squeeze`.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-- A linear map of `ℝ × ℂ` over the identity of the plane which does not kill the height is
bijective. -/
theorem bijective_of_over_plane {A : ℝ × ℂ →L[ℝ] ℝ × ℂ} (h : ∀ p, (A p).2 = p.2)
    (h1 : (A (1, 0)).1 ≠ 0) : Bijective A := by
  have hinj : Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun p hp => by
    have hp2 : p.2 = 0 := by rw [← h p]; exact congrArg Prod.snd hp
    have e : p = p.1 • ((1 : ℝ), (0 : ℂ)) := by ext <;> simp [hp2]
    have hp1 : (A p).1 = 0 := congrArg Prod.fst hp
    rw [e, map_smul] at hp1
    have : p.1 = 0 := by simpa [h1] using hp1
    exact Prod.ext this hp2
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **Scaling the height.**  A family of factors in `(0, 1]` over a compact part `K` of the plane
is realised, for heights at most `3/10`, by a family supported in `O`. -/
theorem exists_heightFamily {k : ℝ → ℂ → ℝ} (hk : ContDiff ℝ ∞ (uncurry k))
    (hk0 : ∀ z, k 0 z = 1) {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V)
    (hfix : ∀ s, ∀ z ∈ V, k s z = 1) (hkr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, k s z ∈ Ioc (0 : ℝ) 1)
    {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hmaps : ∀ z ∈ K, (∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ((a, z) : ℝ × ℂ) ∈ O) ∨ z ∈ V) :
    ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily O Θ ∧
      ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ z ∈ K, Θ 1 (a, z) = (k 1 z * a, z) := by
  let f : ℝ → ℝ × ℂ → ℝ × ℂ := fun s p => (k s p.2 * p.1, p.2)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ univ) :=
    (((hk.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  obtain ⟨J, hJ⟩ : ∃ J, J = Icc (-(3 / 10) : ℝ) (3 / 10) := ⟨_, rfl⟩
  rw [← hJ] at hmaps ⊢
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (J ×ˢ K) := by
    intro s hs p hp q hq e
    have e2 : p.2 = q.2 := (congrArg Prod.snd e :)
    have e1 : k s p.2 * p.1 = k s q.2 * q.1 := (congrArg Prod.fst e :)
    rw [← e2] at e1
    exact Prod.ext (mul_left_cancel₀ (hkr s hs _ hp.2).1.ne' e1) e2
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ J ×ˢ K, Bijective (fderiv ℝ (f s) p) := by
    intro s hs p hp
    have hks : DifferentiableAt ℝ (k s) p.2 :=
      ((hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) p.2
    have hA : HasFDerivAt (f s) _ p :=
      ((hks.hasFDerivAt.comp p hasFDerivAt_snd).mul hasFDerivAt_fst).prodMk hasFDerivAt_snd
    rw [hA.fderiv]
    refine bijective_of_over_plane (fun q => rfl) ?_
    simpa using (hkr s hs _ hp.2).1.ne'
  have hmaps' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ J ×ˢ K, f s p ∈ O ∨ p ∈ (univ : Set ℝ) ×ˢ V := by
    intro s hs p hp
    rcases hmaps p.2 hp.2 with h | h
    · refine Or.inl (h _ ?_)
      obtain ⟨k0, k1⟩ := hkr s hs _ hp.2
      have h1 := hp.1
      rw [hJ, mem_Icc, ← abs_le] at h1 ⊢
      rw [abs_mul, abs_of_pos k0]
      nlinarith [abs_nonneg p.1]
    · exact Or.inr ⟨mem_univ _, h⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending
    ((hJ ▸ isCompact_Icc : IsCompact J).prod hK) isOpen_univ (subset_univ _) hf
    (fun p _ => by simp [f, hk0]) hO (isOpen_univ.prod hV)
    (fun s p hp => by simp [f, hfix s p.2 hp.1.2]) hinj hder hmaps'
  refine ⟨Θ, hΘ, fun a ha z hz => ?_⟩
  have h := hev.self_of_nhdsSet (a, z) ⟨ha, hz⟩ 1
  rwa [hτ1] at h

variable {nl nd nn : ℕ}

/-- A point of small height under the tubes, short of the middles of the bands, is in the core. -/
theorem mk_mem_coreDomain_of_mem_tubePlane {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {a : ℝ}
    (ha : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {z : ℂ} (hz : z ∈ tubePlane c)
    (hk : ∀ k, slotCoord k z < 13 / 5) : ((a, z) : ℝ × ℂ) ∈ coreDomain c := by
  refine ⟨?_, hk⟩
  rcases tubePlane_cases hz with ⟨hi, hn⟩ | ⟨x, hx, w, hw, rfl⟩
  · exact coreDomain_subset c (mk_mem_coreDomain_of_mem_interior ha
      ⟨hi, fun hb => by linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hb)]⟩)
  · subst hx
    have hb : ((a, w) : ℝ × ℂ) ∈ bandBox :=
      ⟨abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩, (mem_bandBox_of_mem_bandPlane hw.1).2⟩
    exact slotRot_bandShift_mem_chartDomain x hb

/-- A point of small height over the part of the rings over the band is in its box. -/
theorem mk_mem_bandBox_of_mem_bandRings {a : ℝ} (ha : a ∈ Icc (-(3 / 10) : ℝ) (3 / 10)) {z : ℂ}
    (hz : z ∈ bandRings) : ((a, z) : ℝ × ℂ) ∈ bandBox :=
  ⟨(abs_le.2 ha).trans_lt (by norm_num), (mem_bandBox_of_mem_bandPlane hz.1).2⟩

/-- A symmetry of the band read at a given height. -/
theorem bandSwap_mk (t : Bool) (a : ℝ) (w : ℂ) :
    bandSwap t (a, w) = (if t then -a else a, (bandSwap t (0, w)).2) := by
  cases t <;> simp [bandSwap]

/-- The symmetries of the band are smooth in its plane. -/
theorem contDiff_bandSwap_snd (t : Bool) : ContDiff ℝ ∞ fun z : ℂ => (bandSwap t (0, z)).2 := by
  cases t
  · exact (contDiff_id.neg : ContDiff ℝ ∞ fun z : ℂ => -z)
  · exact (Complex.conjCLE.contDiff.neg : ContDiff ℝ ∞ fun z : ℂ => -conj z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **Squeezing.** -/
theorem IsAtlas.exists_push_squeeze (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) S ∧
      ∀ c, ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ z ∈ tubePlane c,
        S (χ c (a, z)) = χ c (ε * a, z) := by
  choose η hη hηr hη1 hη0 using fun c : Fin nl ⊕ Fin nd ⊕ Fin nn => exists_innerCutoff c
  -- the factor short of the middles
  let k₁ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ → ℂ → ℝ := fun c s z => 1 - s * η c z * (1 - ε)
  have hk₁ : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, k₁ c s z ∈ Icc ε 1 := fun c s hs z => by
    obtain ⟨a, b⟩ := hηr c z
    have h0 : 0 ≤ s * η c z := mul_nonneg hs.1 a
    have h1 : s * η c z ≤ 1 := mul_le_one₀ hs.2 a b
    exact ⟨by simp only [k₁]; nlinarith, by simp only [k₁]; nlinarith⟩
  have hfam₁ : ∀ c, ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily (innerBox c) Θ ∧
      ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10),
        ∀ z ∈ tubePlane c ∩ {z | ∀ k, slotCoord k z ≤ 51 / 20},
          Θ 1 (a, z) = (k₁ c 1 z * a, z) := fun c => by
    refine exists_heightFamily (V := ⋃ k, {z | 49 / 20 < slotCoord k z})
      (contDiff_const.sub ((contDiff_fst.mul ((hη c).comp contDiff_snd)).mul contDiff_const))
      (fun z => by simp [k₁]) ?_
      (isOpen_iUnion fun k => isOpen_lt continuous_const (slotCoord k).continuous)
      (fun s z hz => ?_) (fun s hs z _ => ⟨hε0.trans_le (hk₁ c s hs z).1, (hk₁ c s hs z).2⟩)
      (isOpen_innerBox c) fun z hz => ?_
    · refine (isCompact_tubePlane c).inter_right ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le (slotCoord k).continuous continuous_const
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      have hk : 49 / 20 < slotCoord k z := hk
      simp [k₁, hη0 c z k (by linarith)]
    · by_cases hall : ∀ k, slotCoord k z < 5 / 2
      · refine Or.inl fun a ha => ⟨mk_mem_coreDomain_of_mem_tubePlane
          ⟨by linarith [ha.1], by linarith [ha.2]⟩ hz.1 fun k => (hall k).trans (by norm_num),
          (abs_le.2 ha).trans_lt (by norm_num), hall⟩
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
        show 49 / 20 < slotCoord k z
        linarith
  choose Θ hΘ hΘv using hfam₁
  have hsub : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, innerBox c ⊆ coreDomain c :=
    fun c => inter_subset_left
  choose P hP hPq using fun c => (hΘ c).exists_isPush Manifold3.stdOrientationRealComplex
    (isOpen_innerBox c) ((h.1 c).mono ((hsub c).trans (coreDomain_subset c)))
    (fun p hp => (h.2.1 c p (coreDomain_subset c (hsub c hp))).2)
    ((h.injOn_coreDomain c).mono (hsub c))
  have hdisj₁ : Pairwise fun c c' => Disjoint (χ c '' innerBox c) (χ c' '' innerBox c') := by
    intro c c' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    exact hne (h.core_eq (hsub c' hp') (hsub c hp) he).1.symm
  obtain ⟨S₁, hS₁, hS₁S, hS₁id⟩ := Manifold.exists_isPush_pieces hP hdisj₁
  have hcore : ∀ c, ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ z ∈ tubePlane c,
      (∀ k, slotCoord k z < 13 / 5) → S₁ (χ c (a, z)) = χ c (k₁ c 1 z * a, z) := by
    intro c a ha z hz hk
    have hp := mk_mem_coreDomain_of_mem_tubePlane (a := a)
      ⟨by linarith [ha.1], by linarith [ha.2]⟩ hz hk
    have hval : S₁ (χ c (a, z)) = χ c (Θ c 1 (a, z)) := by
      by_cases hO : (a, z) ∈ innerBox c
      · rw [hS₁S c _ (mem_image_of_mem _ hO), hPq c _ hO]
      · rw [(hΘ c).eq_of_notMem 1 hO, hS₁id]
        rintro c' ⟨p', hp', he⟩
        obtain ⟨rfl, rfl⟩ := h.core_eq (hsub c' hp') hp he
        exact hO hp'
    by_cases hall : ∀ k, slotCoord k z ≤ 51 / 20
    · rw [hval, hΘv c a ha z ⟨hz, hall⟩]
    · push Not at hall
      obtain ⟨k, hk'⟩ := hall
      rw [hval, (hΘ c).eq_of_notMem 1 fun hO => (hO.2.2 k).not_gt (by
        show (5 : ℝ) / 2 < slotCoord k z
        linarith)]
      simp [k₁, hη0 c z k (by linarith)]
  -- the bands
  let xe : Fin ne → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := fun e => ends.symm (e, false)
  let ye : Fin ne → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := fun e => ends.symm (e, true)
  have hxe : ∀ e, (ends (xe e)).1 = e := fun e => by simp [xe]
  have hye : ∀ e, (ends (ye e)).1 = e := fun e => by simp [ye]
  have hxy : ∀ e, xe e ≠ ye e := fun e hh =>
    Bool.false_ne_true (congrArg Prod.snd (ends.symm.injective hh))
  let σ : Fin ne → ℂ → ℂ := fun e z => (bandSwap (twist e) (0, z)).2
  let α : Fin ne → ℂ → ℝ := fun e z =>
    k₁ (endConstituent (xe e)) 1 (bandLine (endSlot (xe e)) z)
  let β : Fin ne → ℂ → ℝ := fun e z =>
    k₁ (endConstituent (ye e)) 1 (bandLine (endSlot (ye e)) (σ e z))
  have hfar : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, ∀ z : ℂ, -(1 / 5) ≤ z.re →
      k₁ (endConstituent x) 1 (bandLine (endSlot x) z) = 1 := fun x z hz => by
    simp [k₁, hη0 _ _ (endSlot x) (show 24 / 10 ≤ slotCoord (endSlot x) (bandLine (endSlot x) z) by
      rw [slotCoord_bandLine]; linarith)]
  have hσre : ∀ e z, (σ e z).re = -z.re := fun e z => bandSwap_re _ _
  have hαβ : ∀ e z, α e z = 1 ∨ β e z = 1 := fun e z => by
    rcases le_total 0 z.re with hz | hz
    · exact Or.inl (hfar _ _ (by linarith))
    · exact Or.inr (hfar _ _ (by rw [hσre]; linarith))
  have hα : ∀ e z, α e z ∈ Icc ε 1 := fun e z => hk₁ _ 1 ⟨zero_le_one, le_rfl⟩ _
  have hβ : ∀ e z, β e z ∈ Icc ε 1 := fun e z => hk₁ _ 1 ⟨zero_le_one, le_rfl⟩ _
  have hpos : ∀ e z, 0 < α e z * β e z := fun e z =>
    mul_pos (hε0.trans_le (hα e z).1) (hε0.trans_le (hβ e z).1)
  let k₂ : Fin ne → ℝ → ℂ → ℝ := fun e s z => 1 - s + s * (ε / (α e z * β e z))
  have hk₁c : ∀ c, ContDiff ℝ ∞ (k₁ c 1) := fun c =>
    contDiff_const.sub ((contDiff_const.mul (hη c)).mul contDiff_const)
  have hline : ∀ k, ContDiff ℝ ∞ (bandLine k) := fun k =>
    contDiff_const.mul (contDiff_id.add contDiff_const)
  have hk₂ : ∀ e, ContDiff ℝ ∞ (uncurry (k₂ e)) := fun e =>
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul
      ((contDiff_const.div (((hk₁c _).comp (hline _)).mul
        ((hk₁c _).comp ((hline _).comp (contDiff_bandSwap_snd _))))
        fun z => (hpos e z).ne').comp contDiff_snd))
  have hfull : ∀ x, ∀ w ∈ bandRings, w.re ≤ -(1 / 2) →
      ∀ᶠ z in 𝓝 w, k₁ (endConstituent x) 1 (bandLine (endSlot x) z) = ε := fun x w hw hre => by
    have hmem : bandLine (endSlot x) w ∈ innerPlane (endConstituent x) :=
      ⟨bandLine_mem_tubePlane rfl hw, fun j =>
        slotCoord_bandLine_le hw.1 (by norm_num) (by linarith) j⟩
    filter_upwards [((continuous_bandLine _).tendsto w).eventually
      (nhds_le_nhdsSet hmem (hη1 (endConstituent x)))] with z hz
    simp [k₁, hz]
  have hfam₂ : ∀ e, ∃ Θ : ℝ → ℝ × ℂ → ℝ × ℂ, IsSupportedFamily middleBox Θ ∧
      ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ z ∈ bandRings, Θ 1 (a, z) = (k₂ e 1 z * a, z) := by
    intro e
    refine exists_heightFamily (V := interior {z | α e z * β e z = ε}) (hk₂ e)
      (fun z => by simp [k₂]) isCompact_bandRings isOpen_interior (fun s z hz => ?_)
      (fun s hs z _ => ?_) isOpen_middleBox fun z hz => ?_
    · have : α e z * β e z = ε := interior_subset (s := {z | α e z * β e z = ε}) hz
      simp [k₂, this, hε0.ne']
    · have hle : ε ≤ α e z * β e z := by
        rcases hαβ e z with h1 | h1 <;> rw [h1]
        · simpa using (hβ e z).1
        · simpa using (hα e z).1
      have hq : ε / (α e z * β e z) ≤ 1 := (div_le_one (hpos e z)).2 hle
      have hq0 : 0 < ε / (α e z * β e z) := div_pos hε0 (hpos e z)
      refine ⟨?_, ?_⟩ <;> simp only [k₂]
      · rcases eq_or_lt_of_le hs.1 with rfl | h1
        · norm_num
        · nlinarith [hs.2, mul_pos h1 hq0]
      · nlinarith [hs.1, mul_le_mul_of_nonneg_left hq hs.1]
    · by_cases hre : |z.re| < 11 / 20
      · exact Or.inl fun a ha => ⟨(abs_le.2 ha).trans_lt (by norm_num), hre,
          hz.1.2.trans_lt (by norm_num)⟩
      refine Or.inr (mem_interior_iff_mem_nhds.2 ?_)
      rcases abs_choice z.re with e' | e' <;> rw [e', not_lt] at hre
      · have h1 : ∀ᶠ v in 𝓝 z, β e v = ε :=
          ((contDiff_bandSwap_snd (twist e)).continuous.tendsto z).eventually
            (hfull (ye e) _ (bandSwap_mem_bandRings _ hz)
              (by rw [bandSwap_re]; simp only; linarith))
        filter_upwards [h1, (Complex.continuous_re.tendsto z).eventually
          (eventually_gt_nhds (show 0 < z.re by linarith))] with v hv hv'
        show α e v * β e v = ε
        rw [hv, show α e v = 1 from hfar _ _ (by linarith), one_mul]
      · filter_upwards [hfull (xe e) z hz (by linarith),
          (Complex.continuous_re.tendsto z).eventually
          (eventually_lt_nhds (show z.re < 0 by linarith))] with v hv hv'
        show α e v * β e v = ε
        rw [show α e v = ε from hv, show β e v = 1 from hfar _ _ (by rw [hσre]; linarith), mul_one]
  choose Υ hΥ hΥv using hfam₂
  choose R hR hRq using fun e => (hΥ e).exists_isPush Manifold3.stdOrientationRealComplex
    isOpen_middleBox ((h.contMDiffOn_bandChart (xe e)).mono middleBox_subset)
    (fun b hb => h.preservesAt_bandChart (xe e) (middleBox_subset hb))
    ((h.injOn_bandChart (xe e)).mono middleBox_subset)
  have hdisj₂ : Pairwise fun e e' => Disjoint (bandChart χ (xe e) '' middleBox)
      (bandChart χ (xe e') '' middleBox) := by
    intro e e' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', he⟩
    rcases h.bandChart_eq_bandChart (middleBox_subset hb) (middleBox_subset hb') he with
      ⟨e1, -⟩ | ⟨-, e1, -⟩
    · exact hne (by rw [← hxe e, ← hxe e', e1])
    · rw [hxe, hxe] at e1
      exact hne e1.symm
  obtain ⟨S₂, hS₂, hS₂S, hS₂id⟩ := Manifold.exists_isPush_pieces hR hdisj₂
  have hval₂ : ∀ e, ∀ b ∈ bandBox, S₂ (bandChart χ (xe e) b) = bandChart χ (xe e) (Υ e 1 b) := by
    intro e b hb
    by_cases hbO : b ∈ middleBox
    · rw [hS₂S e _ (mem_image_of_mem _ hbO), hRq e b hbO]
    · rw [(hΥ e).eq_of_notMem 1 hbO, hS₂id]
      rintro e' ⟨b', hb', he⟩
      rcases h.bandChart_eq_bandChart hb (middleBox_subset hb') he with ⟨e1, e2⟩ | ⟨e1, e3, -⟩
      · exact hbO (e2 ▸ hb')
      · rw [hxe, hxe] at e3
        exact e1 (by rw [e3])
  have hband₁ : ∀ e, ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ w ∈ bandRings,
      S₁ (bandChart χ (xe e) (a, w)) = bandChart χ (xe e) (α e w * β e w * a, w) := by
    intro e a ha w hw
    have hlt : ∀ (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (v : ℂ), v ∈ bandRings → v.re < 0 →
        ∀ j, slotCoord j (bandLine (endSlot x) v) < 13 / 5 := fun x v hv hneg j => by
      rcases eq_or_ne j (endSlot x) with rfl | hj
      · rw [slotCoord_bandLine]; linarith
      · exact lt_trans (slotCoord_other_bandShift hj (b := (0, v))
          (mem_bandBox_of_mem_bandPlane hv.1)) (by norm_num)
    have hb := mk_mem_bandBox_of_mem_bandRings ha hw
    rcases lt_trichotomy w.re 0 with hneg | hzero | hposre
    · rw [show β e w = 1 from hfar _ _ (by rw [hσre]; linarith), mul_one]
      exact hcore _ a ha _ (bandLine_mem_tubePlane rfl hw) (hlt _ w hw hneg)
    · rw [show α e w = 1 from hfar _ _ (by linarith),
        show β e w = 1 from hfar _ _ (by rw [hσre]; linarith), one_mul, one_mul, hS₁id]
      rintro c ⟨p, hp, he⟩
      exact h.chart_ne_bandChart (coreDomain_subset c (hsub c hp)) hb hp.2.2
        (by simp only; rw [hzero]; norm_num) (by simp only; rw [hzero]; norm_num) he
    · rw [show α e w = 1 from hfar _ _ (by linarith), one_mul]
      have hσ := bandSwap_mem_bandRings (twist e) hw
      have hswap := h.bandChart_bandSwap (hxy e) ((hxe e).trans (hye e).symm) hb
      rw [hxe, bandSwap_mk] at hswap
      have ha' : (if twist e then -a else a) ∈ Icc (-(3 / 10) : ℝ) (3 / 10) := by
        split_ifs
        · exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
        · exact ha
      have h1 := hcore _ _ ha' _ (bandLine_mem_tubePlane (x := ye e) rfl hσ)
        (hlt _ _ hσ (by rw [bandSwap_re]; simp only; linarith))
      have hβa : β e w * a ∈ Icc (-(3 / 10) : ℝ) (3 / 10) := by
        obtain ⟨b0, b1⟩ := hβ e w
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos (hε0.trans_le b0)]
        nlinarith [abs_le.2 ha, abs_nonneg a]
      rw [hswap, h.bandChart_bandSwap (hxy e) ((hxe e).trans (hye e).symm)
        (mk_mem_bandBox_of_mem_bandRings hβa hw), hxe,
        bandSwap_mk (twist e) (β e w * a) w]
      refine h1.trans ?_
      show χ (endConstituent (ye e)) _ = χ (endConstituent (ye e)) _
      congr 1
      refine Prod.ext ?_ rfl
      show β e w * (if twist e then -a else a) = if twist e then -(β e w * a) else β e w * a
      split_ifs <;> ring
  have hband : ∀ x, ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ w ∈ bandRings,
      S₂ (S₁ (bandChart χ x (a, w))) = bandChart χ x (ε * a, w) := by
    have hmain : ∀ e, ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ w ∈ bandRings,
        S₂ (S₁ (bandChart χ (xe e) (a, w))) = bandChart χ (xe e) (ε * a, w) := by
      intro e a ha w hw
      have hga : α e w * β e w * a ∈ Icc (-(3 / 10) : ℝ) (3 / 10) := by
        have h1 : α e w * β e w ≤ 1 :=
          mul_le_one₀ (hα e w).2 (hε0.le.trans (hβ e w).1) (hβ e w).2
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos (hpos e w)]
        nlinarith [abs_le.2 ha, abs_nonneg a]
      rw [hband₁ e a ha w hw, hval₂ e _ (mk_mem_bandBox_of_mem_bandRings hga hw),
        hΥv e _ hga w hw]
      congr 2
      simp only [k₂, sub_self, zero_add, one_mul]
      rw [← mul_assoc, div_mul_cancel₀ _ (hpos e w).ne']
    intro x a ha w hw
    obtain ⟨e, b, hx⟩ : ∃ e b, ends x = (e, b) := ⟨_, _, rfl⟩
    have hxs : x = ends.symm (e, b) := by rw [← hx, Equiv.symm_apply_apply]
    cases b with
    | false => rw [show x = xe e from hxs]; exact hmain e a ha w hw
    | true =>
      have hne : x ≠ xe e := fun hh => hxy e (hh.symm.trans hxs)
      have he : (ends x).1 = (ends (xe e)).1 := by rw [hxe, hx]
      have ha' : (if twist e then -a else a) ∈ Icc (-(3 / 10) : ℝ) (3 / 10) := by
        split_ifs
        · exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
        · exact ha
      have hεa : ε * a ∈ Icc (-(3 / 10) : ℝ) (3 / 10) := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hε0]
        nlinarith [abs_le.2 ha, abs_nonneg a]
      rw [h.bandChart_bandSwap hne he (mk_mem_bandBox_of_mem_bandRings ha hw),
        h.bandChart_bandSwap hne he (mk_mem_bandBox_of_mem_bandRings hεa hw),
        show (ends x).1 = e by rw [hx], bandSwap_mk (twist e) a w, bandSwap_mk (twist e) (ε * a) w,
        hmain e _ ha' _ (bandSwap_mem_bandRings _ hw)]
      congr 2
      split_ifs <;> ring
  refine ⟨S₁.trans S₂, (hS₁.mono (iUnion_subset fun c => ?_)).trans
    (hS₂.mono (iUnion_subset fun e => ?_)), fun c a ha z hz => ?_⟩
  · exact (image_mono ((hsub c).trans (coreDomain_subset c))).trans
      (subset_iUnion (fun c => χ c '' chartDomain c) c)
  · rintro _ ⟨b, hb, rfl⟩
    exact mem_iUnion.2
      ⟨_, mem_image_of_mem _ (slotRot_bandShift_mem_chartDomain _ (middleBox_subset hb))⟩
  rw [Diffeomorph.coe_trans, comp_apply]
  rcases tubePlane_cases hz with ⟨hi, -⟩ | ⟨x, hx, w, hw, rfl⟩
  · have hk : ∀ k, slotCoord k z ≤ 2 := (interior_subset hi).2
    have hη : η c z = 1 :=
      (hη1 c).self_of_nhdsSet z ⟨hz, fun k => (hk k).trans (by norm_num)⟩
    rw [hcore c a ha z hz fun k => (hk k).trans_lt (by norm_num)]
    rw [show k₁ c 1 z = ε by simp [k₁, hη], hS₂id]
    rintro e ⟨b, hb, he⟩
    obtain ⟨b1, b2⟩ := abs_lt.1 hb.2.1
    have hεa : ε * a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
      rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hε0]
      nlinarith [abs_le.2 ha, abs_nonneg a]
    exact h.chart_ne_bandChart (coreDomain_subset c (mk_mem_coreDomain_of_mem_tubePlane hεa hz
      fun k => (hk k).trans_lt (by norm_num))) (middleBox_subset hb) (r := 41 / 20)
      (fun k => (hk k).trans_lt (by norm_num)) (by linarith) (by linarith) he.symm
  · subst hx
    exact hband x a ha w hw

end Clasper
