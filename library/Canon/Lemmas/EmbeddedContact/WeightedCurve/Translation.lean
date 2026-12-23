/-
Translations of holomorphic curves, of their intersections with discs and of broken limits.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Pieces

/-!
# Translations of limits

Holomorphic curves in a symplectisation can be moved in the direction of the line.  This changes
neither the curves nor their intersections with discs, and limits move as well.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.shift`: translations of curves are curves.
* `EmbeddedContact.IsIntersectionCount.shift`: their intersections with discs.
* `EmbeddedContact.IsBrokenLimit.comp`: subsequences have the same broken limits.
-/

open Filter Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

private theorem raise_neg_raise_self {N : Type*} (s : ℝ) (p : ℝ × N) :
    raise (-s) (raise s p) = p := by
  simp [raise]

private theorem raise_raise_neg_self {N : Type*} (s : ℝ) (p : ℝ × N) :
    raise s (raise (-s) p) = p := by
  simp [raise]

omit [IsManifold (𝓡 3) ∞ M] in
private theorem contMDiff_raise_const (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise s : ℝ × M → ℝ × M) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => p.1 + s :=
    h.contMDiff.comp contMDiff_fst
  exact h1.prodMk contMDiff_snd

section Intersections

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] {Δ : ℝ × M → ℝ × M → ℂ × ℂ} {Ω : Set (D × D')} {g : D → ℝ × M}
  {g' : D' → ℝ × M} {n : ℤ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
private theorem continuous_raise_raise (s : ℝ) :
    Continuous fun r : (ℝ × M) × ℝ × M => (raise s r.1, raise s r.2) := by
  have h : Continuous (raise s : ℝ × M → ℝ × M) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  exact h.prodMap h

/-- **Differences** of points are differences of the points moved by `s`. -/
theorem IsDifference.comp_raise (hΔ : IsDifference α Δ) (s : ℝ) :
    IsDifference α fun p q => Δ (raise s p) (raise s q) where
  contMDiff := hΔ.contMDiff.comp
    (((contMDiff_raise_const s).comp contMDiff_fst).prodMk
      ((contMDiff_raise_const s).comp contMDiff_snd))
  self q := hΔ.self _
  eventually_eq := by
    have h1 := (continuous_raise_raise (M := M) s).tendsto_nhdsSet
      (s := diagonal (ℝ × M)) (t := diagonal (ℝ × M)) fun r hr => congrArg (raise s) hr
    filter_upwards [h1.eventually hΔ.eventually_eq] with r hr h0
    have h2 := congrArg (raise (-s)) (hr h0)
    rwa [raise_neg_raise_self, raise_neg_raise_self] at h2
  sign_det {g g' z w} hg hg' h := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 (raise s : ℝ × M → ℝ × M) :=
      (contMDiff_raise_const s).of_le (by simp)
    have h2 (f : ℂ → ℝ × M) (x : ℂ) : pairDeriv (fun y => raise s (f y)) x = pairDeriv f x :=
      pairDeriv_shift f s x
    refine (hΔ.sign_det (h1.contMDiffAt.comp _ hg) (h1.contMDiffAt.comp _ hg')
      (congrArg (raise s) h)).trans ?_
    simp only [intersectionSign, Function.comp_def]
    rewrite (transparency := .default) [h2 g z, h2 g' w]
    rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
private theorem mem_detected_comp_raise (Δ : ℝ × M → ℝ × M → ℂ × ℂ) (s : ℝ)
    (q : (ℝ × M) × ℝ × M) : q ∈ detected (fun p q => Δ (raise s p) (raise s q)) ↔
      (raise s q.1, raise s q.2) ∈ detected Δ := by
  have h1 : IsOpenMap fun r : (ℝ × M) × ℝ × M => (raise s r.1, raise s r.2) :=
    IsOpenMap.of_inverse (continuous_raise_raise (-s))
      (fun r => Prod.ext (raise_raise_neg_self s _) (raise_raise_neg_self s _))
      fun r => Prod.ext (raise_neg_raise_self s _) (raise_neg_raise_self s _)
  have h2 := h1.preimage_interior_eq_interior_preimage (continuous_raise_raise s)
    {q | Δ q.1 q.2 = 0 → q.1 = q.2}
  have h3 : {q : (ℝ × M) × ℝ × M | Δ (raise s q.1) (raise s q.2) = 0 → q.1 = q.2} =
      (fun r => (raise s r.1, raise s r.2)) ⁻¹' {q | Δ q.1 q.2 = 0 → q.1 = q.2} :=
    ext fun r => imp_congr_right fun _ =>
      (Function.LeftInverse.injective (raise_neg_raise_self s)).eq_iff.symm
  rw [detected, h3, ← h2]
  rfl

/-- **Intersection numbers** do not change if both surfaces are moved. -/
theorem HasIntersectionNumber.raise (h : HasIntersectionNumber α Ω g g' n) (s : ℝ) :
    HasIntersectionNumber α Ω (fun x => EmbeddedContact.raise s (g x))
      (fun x => EmbeddedContact.raise s (g' x)) n := fun Δ hΔ => by
  have h1 := h _ (hΔ.comp_raise s)
  simpa only [mem_detected_comp_raise] using h1

end Intersections

variable {u : Parametrisation M} {c : (ℂ → ℝ × M) → ℤ} {Z : Set (ℝ × M)}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem Parametrisation.shift_shift (s t : ℝ) : (u.shift s).shift t = u.shift (s + t) := by
  simp only [Parametrisation.shift, add_assoc]
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem Parametrisation.shift_zero : u.shift 0 = u := by
  simp [Parametrisation.shift]

/-- **Translations of holomorphic curves** are holomorphic curves. -/
theorem Parametrisation.IsTamedCurve.shift (h : u.IsTamedCurve α X) (s : ℝ) :
    (u.shift s).IsTamedCurve α X := by
  obtain ⟨hc, hT, hconn, hM, hs, hhol, hend, z, hz, hone, himm⟩ := h
  have h1 (z : u.Domain) : curveDeriv (u.shift s) z = curveDeriv u z :=
    ContinuousLinearMap.ext fun v => congrFun (pairDeriv_shift u.map s z) v
  refine ⟨hc, hT, hconn, hM, (contMDiff_raise_const s).comp_contMDiffOn hs, fun z hz v => ?_,
    fun p hp => ?_, z, hz, fun y hy hyz => hone y hy ?_, ?_⟩
  · exact (DFunLike.congr_fun (h1 z) _).trans
      ((hhol z hz v).trans (congrArg _ (DFunLike.congr_fun (h1 z) v).symm))
  · obtain ⟨σ, C, k, hk⟩ := hend p hp
    exact ⟨σ, C, k, hk.shift s⟩
  · exact (Function.LeftInverse.injective (raise_neg_raise_self s)) hyz
  · exact (h1 z).trans_ne himm

/-- **Intersections of discs** with a curve that is moved. -/
theorem IsIntersectionCount.shift (h : IsIntersectionCount α u c) (s : ℝ) :
    IsIntersectionCount α (u.shift s) fun D => c fun z => raise (-s) (D z) := fun D hD h0 => by
  have h1 := (h _ ((contMDiff_raise_const (-s)).comp hD) fun z hz hZ => h0 z hz (by
    rw [image_shift]
    exact mem_image_raise_iff.2 hZ)).raise s
  simp only [Function.comp_apply, raise_raise_neg_self] at h1
  exact h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Intersections of discs** with a set that is moved. -/
theorem IsDiscCount.image_raise (h : IsDiscCount Z c) (s : ℝ) :
    IsDiscCount (raise s '' Z) fun D => c fun z => raise (-s) (D z) where
  eq_of_eqOn _ _ hD := h.eq_of_eqOn _ _ fun _ hz => congrArg _ (hD hz)
  eq_of_homotopy _ hH h0 := h.eq_of_homotopy _ ((contMDiff_raise_const (-s)).comp hH)
    fun t ht z hz hZ => h0 t ht z hz (mem_image_raise_iff.2 hZ)
  eq_neg _ hD h0 := h.eq_neg _ ((contMDiff_raise_const (-s)).comp hD) fun z hz hZ =>
    h0 z hz (mem_image_raise_iff.2 hZ)
  eq_sum _ B hD hB hB' h0 := h.eq_sum _ B ((contMDiff_raise_const (-s)).comp hD) hB hB'
    fun z hz hZ => h0 z hz (mem_image_raise_iff.2 hZ)

/-- **Translations of currents** are currents. -/
theorem IsTamedCurrent.translate {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
    (h : IsTamedCurrent α X p m 𝒞) (s : ℝ) :
    IsTamedCurrent α X p m (EmbeddedContact.translate s 𝒞) := by
  classical
  obtain ⟨u, P, N, hu, hp, hm⟩ := h
  have h1 : (EmbeddedContact.translate s 𝒞).support = 𝒞.support.image (raise s '' ·) :=
    Finsupp.mapDomain_support_of_injective (translate_injective s) 𝒞
  have h2 (S : ↥(EmbeddedContact.translate s 𝒞).support) : ∃ R : ↥𝒞.support,
      raise s '' (R : Set (ℝ × M)) = S := by
    obtain ⟨R, hR, e⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 h1 _).1 S.2)
    exact ⟨⟨R, hR⟩, e⟩
  choose f hf using h2
  have hfb : Function.Bijective f := by
    refine ⟨fun S S' hS => Subtype.ext ?_, fun R => ?_⟩
    · rw [← hf S, ← hf S', hS]
    · refine ⟨⟨raise s '' R, (Finset.ext_iff.1 h1 _).2 (Finset.mem_image_of_mem _ R.2)⟩, ?_⟩
      exact Subtype.ext (translate_injective s (hf _))
  have h3 (S : ↥(EmbeddedContact.translate s 𝒞).support) :
      EmbeddedContact.translate s 𝒞 (S : Set (ℝ × M)) = 𝒞 (f S : Set (ℝ × M)) := by
    conv_lhs => rw [← hf S]
    exact translate_apply s 𝒞 _
  refine ⟨fun S => (u (f S)).shift s, fun S => P (f S), fun S => N (f S), fun S =>
    ⟨(hu _).1.shift s, ?_, (hu _).2.2.shift s⟩, ?_, ?_⟩
  · rw [image_shift, (hu _).2.1]
    exact hf S
  · simp only [h3]
    exact hp.trans (hfb.sum_comp fun R : ↥𝒞.support => 𝒞 (R : Set (ℝ × M)) • P R).symm
  · simp only [h3]
    exact hm.trans (hfb.sum_comp fun R : ↥𝒞.support => 𝒞 (R : Set (ℝ × M)) • N R).symm

/-- **The image** of a holomorphic curve is closed. -/
theorem Parametrisation.IsTamedCurve.isClosed_image [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) (h : u.IsTamedCurve α X) : IsClosed u.image := by
  obtain ⟨hc, hT, -, -, hs, -, hend, -⟩ := h
  choose! σ C k hk using hend
  refine isClosed_of_closure_subset fun x hx => ?_
  have h1 := (isCompact_setOf_abs_height_le hs.continuousOn
    (fun p hp => (hk p hp).tendsToEnd hα) (|x.1| + 1)).image_of_continuousOn
      (hs.continuousOn.mono fun z hz => hz.1)
  have h2 : ∀ᶠ y : ℝ × M in 𝓝 x, |y.1| < |x.1| + 1 :=
    (continuous_fst.abs.tendsto x).eventually_lt_const (lt_add_one _)
  have h3 := h1.isClosed.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.1 hx).and_eventually h2).mono fun y hy => ?_) tendsto_id
  · exact image_mono (fun z hz => hz.1) h3
  · obtain ⟨⟨z, hz, rfl⟩, hy⟩ := hy
    exact ⟨z, ⟨hz, hy.le⟩, rfl⟩

/-- **The support** of a current is closed. -/
theorem IsTamedCurrent.isClosed [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
    (h : IsTamedCurrent α X p m 𝒞) : IsClosed {x | currentWeight 𝒞 x ≠ 0} := by
  obtain ⟨u, P, N, hu, -⟩ := h
  have h1 : {x | currentWeight 𝒞 x ≠ 0} = ⋃ S ∈ 𝒞.support, S := by
    ext x
    simp [currentWeight_ne_zero_iff]
  rw [h1]
  refine 𝒞.support.finite_toSet.isClosed_biUnion fun S hS => ?_
  obtain ⟨h2, h3, -⟩ := hu ⟨S, hS⟩
  have h4 := h2.isClosed_image hα
  rwa [h3] at h4

variable {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}

/-- **Sets that are moved** have the same limits at heights that are moved. -/
theorem TendstoCurve.image_raise {Ω : Set (ℝ × M)} {a : ℕ → ℝ} {m : ℝ × M → ℕ}
    (h : TendstoCurve α X Ω Z c a m) (s : ℕ → ℝ) : TendstoCurve α X Ω (fun n => raise (s n) '' Z n)
      (fun n D => c n fun z => raise (-s n) (D z)) (fun n => a n + s n) m where
  eventually_notMem K hK hKΩ hm := (h.eventually_notMem K hK hKΩ hm).mono fun n hn p hp hZ =>
    hn p hp (by simpa [raise_raise] using mem_image_raise_iff.1 hZ)
  eventually_eq φ D hφ hD hDΩ h0 hr hm hs :=
    (h.eventually_eq φ D hφ hD hDΩ h0 hr hm hs).mono fun n hn => by simpa [raise_raise] using hn

variable {k : ℕ} {a : ℕ → Fin k → ℝ} {𝒞 : Fin k → Set (ℝ × M) →₀ ℕ} {r : Fin (k + 1) → Set M →₀ ℕ}

/-- **Subsequences** have the same broken limits. -/
theorem IsBrokenLimit.comp (h : IsBrokenLimit α X Z c a 𝒞 r) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsBrokenLimit α X (Z ∘ φ) (c ∘ φ) (a ∘ φ) 𝒞 r where
  isTamedCurrent := h.isTamedCurrent
  action_lt := h.action_lt
  tendsto_sub i j hij := (h.tendsto_sub i j hij).comp hφ.tendsto_atTop
  tendstoCurve i := (h.tendstoCurve i).comp hφ
  tendstoCurve_between χ b j hχ := h.tendstoCurve_between (φ ∘ χ) b j (hφ.comp hχ)

/-- **Sets that are moved** have the same broken limits at heights that are moved. -/
theorem IsBrokenLimit.image_raise (h : IsBrokenLimit α X Z c a 𝒞 r) (s : ℕ → ℝ) :
    IsBrokenLimit α X (fun n => raise (s n) '' Z n) (fun n D => c n fun z => raise (-s n) (D z))
      (fun n i => a n i + s n) 𝒞 r where
  isTamedCurrent := h.isTamedCurrent
  action_lt := h.action_lt
  tendsto_sub i j hij := by simpa using h.tendsto_sub i j hij
  tendstoCurve i := (h.tendstoCurve i).image_raise s
  tendstoCurve_between χ b j hχ h1 h2 := by
    have h3 := (h.tendstoCurve_between χ (fun n => b n - s (χ n)) j hχ
      (fun i hi => (h1 i hi).congr fun n => by ring)
      fun i hi => (h2 i hi).congr fun n => by ring).image_raise (s ∘ χ)
    simp only [Function.comp_apply, sub_add_cancel] at h3
    exact h3

/-- **Heights that converge** to other ones: the broken limits are moved. -/
theorem IsBrokenLimit.add [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) (h : IsBrokenLimit α X Z c a 𝒞 r)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {b : ℕ → Fin k → ℝ} {s : Fin k → ℝ}
    (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (s i))) :
    IsBrokenLimit α X Z c (fun n i => a n i + b n i) (fun i => translate (-s i) (𝒞 i)) r where
  isTamedCurrent i := (h.isTamedCurrent i).translate _
  action_lt := h.action_lt
  tendsto_sub i j hij := ((h.tendsto_sub i j hij).atTop_add ((hb j).sub (hb i))).congr fun n => by
    ring
  tendstoCurve i := by
    have h1 := (h.tendstoCurve i).add hc ((h.isTamedCurrent i).isClosed hα) (hb i)
    have h2 : currentWeight (translate (-s i) (𝒞 i)) = currentWeight (𝒞 i) ∘ raise (s i) :=
      funext fun x => by rw [currentWeight_translate, neg_neg, Function.comp_apply]
    rwa [← h2] at h1
  tendstoCurve_between χ b' j hχ h1 h2 := by
    have h3 (i : Fin k) := (hb i).comp hχ.tendsto_atTop
    exact h.tendstoCurve_between χ b' j hχ
      (fun i hi => ((h1 i hi).atTop_add (h3 i)).congr fun n => by simp; ring)
      fun i hi => ((h2 i hi).atTop_add (h3 i).neg).congr fun n => by simp; ring

end EmbeddedContact
