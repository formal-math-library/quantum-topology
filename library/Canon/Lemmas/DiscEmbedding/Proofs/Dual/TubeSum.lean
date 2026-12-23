/-
The connected sum of two thickened sheets along an arc in a third.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.DiscEmbedding.Dual.SumNeck
import Canon.Lemmas.DiscEmbedding.Plumbing.Fibres
import Canon.Lemmas.DiscEmbedding.Plumbing.Straighten
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.EdgeModel

/-!
# The connected sum of two thickened sheets along an arc

Two thickened sheets meet a third one transversely at the ends of an arc in it.  They are joined
by a tube round the arc.  The result is a thickened punctured sheet: far out it is the first
sheet, near the puncture the second one turned inside out, so the two meetings with the third
sheet disappear and none appears.

Near the arc one local diffeomorphism carries the segment, with the planes over its ends, to the
three sheets.  Changes of fibres over small discs carry the two thickenings to it, and the neck
lies in these coordinates.

## Main results

* `DiscEmbedding.exists_tubeSum`: the sum.
-/

open Set Function Filter Topology Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- A linear isometry of the plane which is the identity or conjugation is its own inverse. -/
private theorem apply_apply_of_refl_or_conj {L : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hL : L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = Complex.conjLIE) (z : ℂ) : L (L z) = z := by
  rcases hL with rfl | rfl <;> simp

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A thickening is changed over an arbitrarily small disc to agree near a point of its plane with
a second one of the same plane, up to conjugation of the fibres. -/
private theorem exists_fibreMatch {A Q : ℂ × ℂ → M}
    (hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ A 0)
    (hQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Q 0)
    (heq : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), x.2 = 0 → Q x = A x) :
    ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, (L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = Complex.conjLIE) ∧
      ∀ r > (0 : ℝ), ∃ Ψ : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ Ψ ∧ (∀ x : ℂ, Ψ (x, 0) = (x, 0)) ∧
        (∀ x : ℂ, Bijective (fderiv ℝ Ψ (x, 0))) ∧ (∀ p, r ≤ ‖p.1‖ → Ψ p = p) ∧
        ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), A (Ψ (p.1, L p.2)) = Q p := by
  obtain ⟨G, D, hG, hAG, hD, hD0⟩ := exists_normalGerm (z := 0) hA hQ heq
  obtain ⟨L, hL, hdet⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
      (L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = Complex.conjLIE) ∧
        0 < D.det * LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    rcases lt_or_gt_of_ne hD0 with h | h
    · refine ⟨Complex.conjLIE, Or.inr rfl, ?_⟩
      rw [Complex.det_conjLIE]
      linarith
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, Or.inl rfl, by simpa using h⟩
  refine ⟨L, hL, fun r hr => ?_⟩
  set l : ℂ →L[ℝ] ℂ := L.toContinuousLinearEquiv.toContinuousLinearMap
  set S : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, L p.2) with hS
  have hSc : ContDiff ℝ ∞ S := contDiff_fst.prodMk (l.contDiff.comp contDiff_snd)
  have hS0 : S 0 = 0 := by simp [hS]
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by
    have h := hSc.continuous.tendsto (0 : ℂ × ℂ)
    rwa [hS0] at h
  have hGS : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ (G ∘ S) p ∧ (p.2 = 0 → (G ∘ S) p = p) :=
    (hSt.eventually hG).mono fun p hp => ⟨hp.1.comp p hSc.contDiffAt, fun h0 => by
      have hSp : S p = p := Prod.ext rfl (by simp [hS, h0])
      rw [comp_apply, hp.2 (by rw [hSp]; exact h0), hSp]⟩
  obtain ⟨O, hOsub, hO, h0O⟩ := _root_.eventually_nhds_iff.1 hGS
  obtain ⟨Ψ, hΨ, hΨ0, hΨb, hΨid, hΨe⟩ := Plumbing.exists_extension (ψ := G ∘ S) hO h0O
    (fun p hp => (hOsub p hp).1.contDiffWithinAt) (fun x hx => (hOsub _ hx).2 rfl)
    (by
      have hd : HasFDerivAt (fun n => ((G ∘ S) ((0 : ℂ), n)).2) (D.comp l) 0 :=
        HasFDerivAt.comp (g := fun n => (G (0, n)).2) (f := fun n => L n) (0 : ℂ)
          (by simpa using hD) l.hasFDerivAt
      have hd' : HasFDerivAt (fun n => ((G ∘ S) ((0 : ℂ), n)).2)
          ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
            ((fderiv ℝ (G ∘ S) 0).comp (.inr ℝ ℂ ℂ))) 0 :=
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _
          (hGS.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt).comp
          (f := fun n : ℂ => ((0 : ℂ), n)) 0 (hasFDerivAt_prodMk_right (0 : ℂ) (0 : ℂ))
      rw [← hd.unique hd']
      exact lt_of_lt_of_eq hdet (LinearMap.det_comp (D : ℂ →ₗ[ℝ] ℂ) (l : ℂ →ₗ[ℝ] ℂ)).symm) hr
  refine ⟨Ψ, hΨ, hΨ0, hΨb, hΨid, ?_⟩
  filter_upwards [hSt.eventually hΨe, hAG] with p hp hpA
  rw [show (p.1, L p.2) = S p from rfl, hp, comp_apply,
    show S (S p) = p from Prod.ext rfl (apply_apply_of_refl_or_conj hL p.2)]
  exact hpA

/-- The maps of the model which are regular at a point and send it into an open set form a
neighbourhood. -/
private theorem eventually_regular {S : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {p : ℂ × ℂ} (hS : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ S q) (hb : Bijective (fderiv ℝ S p))
    (hp : S p ∈ U) :
    ∀ᶠ q in 𝓝 p, S q ∈ U ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ S q := by
  obtain ⟨e, hpe, he⟩ := isLocalDiffeomorphAt_of_injective_fderiv hS hb.1
  filter_upwards [e.open_source.mem_nhds hpe, hS.self_of_nhds.continuousAt.eventually_mem
    (hU.mem_nhds hp)] with q hq hqU
  exact ⟨hqU, e, hq, he⟩

variable [T2Space M]

/-- **The connected sum of two thickened sheets along an arc.**  The sheets `A` and `K` meet the
immersed plane `h` transversely at the ends of an arc of it, inside `O`.  The sum `Φ` is a
thickened punctured plane: for `R ≤ ‖x‖` it is `A` and for `‖x‖ ≤ r` it is `K` turned inside out,
both up to an immersion of the fibres along their rays and an isometry.  In between its core is
embedded in `O` and misses `h` on `Z₀` and the rests of the cores of `A` and `K`. -/
theorem exists_tubeSum {A K : ℂ × ℂ → M} {h : ℂ → M}
    (hA : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ A p)
    (hAint : ∀ p, (𝓡∂ 4).IsInteriorPoint (A p))
    (hK : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K p)
    (hKint : ∀ p, (𝓡∂ 4).IsInteriorPoint (K p))
    (hh : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ h) (hhi : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) h x))
    (hhint : ∀ x, (𝓡∂ 4).IsInteriorPoint (h x))
    {Z₀ : Set ℂ} (hZ₀ : IsCompact Z₀) (hsegZ : ∀ t : ℝ, t ∈ Icc (-1) 1 → (t : ℂ) ∈ Z₀)
    (hhinjZ : InjOn h Z₀) (hA0 : A (0, 0) = h (-1)) (hK0 : K (0, 0) = h 1)
    (hAt : Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (fun y => A (y, 0)) (-1) 0))
    (hKt : Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) h (fun y => K (y, 0)) 1 0))
    {O : Set M} (hO : IsOpen O) (hhO : ∀ t : ℝ, t ∈ Icc (-1) 1 → h t ∈ O)
    {ε : ℝ} (hε : 0 < ε) (hAinj : InjOn (fun y => A (y, 0)) (closedBall 0 ε))
    (hKinj : InjOn (fun y => K (y, 0)) (closedBall 0 ε))
    (hAhZ : ∀ y : ℂ, ‖y‖ ≤ ε → ∀ z ∈ Z₀, A (y, 0) = h z → y = 0)
    (hKhZ : ∀ y : ℂ, ‖y‖ ≤ ε → ∀ z ∈ Z₀, K (y, 0) = h z → y = 0) :
    ∃ (Φ : ℂ × ℂ → M) (r R c : ℝ) (κ σ θ : ℂ → ℂ),
      0 < r ∧ r < R ∧ R < ε ∧ 0 < c ∧ c / r < ε ∧
      ((∀ x : ℂ, κ x = (c : ℂ) / x) ∨ ∀ x : ℂ, κ x = (c : ℂ) / conj x) ∧
      (ContDiff ℝ ∞ σ ∧ (∀ v, Injective (fderiv ℝ σ v)) ∧
        ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ v, ∃ a : ℝ, 0 < a ∧ σ v = L (a • v)) ∧
      (ContDiff ℝ ∞ θ ∧ (∀ v, Injective (fderiv ℝ θ v)) ∧
        ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ v, ∃ a : ℝ, 0 < a ∧ θ v = L (a • v)) ∧
      (∀ x v, x ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Φ (x, v) ∧
        (𝓡∂ 4).IsInteriorPoint (Φ (x, v))) ∧
      (∀ x v, R ≤ ‖x‖ → Φ (x, v) = A (x, σ v)) ∧
      (∀ x v, x ≠ 0 → ‖x‖ ≤ r → Φ (x, v) = K (κ x, θ v)) ∧
      InjOn (fun x => Φ (x, 0)) {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R} ∧
      ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → Φ (x, 0) ∈ O ∧
        (∀ y : ℂ, R < ‖y‖ → ‖y‖ ≤ ε → Φ (x, 0) ≠ A (y, 0)) ∧
        (∀ y : ℂ, c / r < ‖y‖ → ‖y‖ ≤ ε → Φ (x, 0) ≠ K (y, 0)) ∧ ∀ z ∈ Z₀, Φ (x, 0) ≠ h z := by
  classical
  have hhinj : InjOn (fun t : ℝ => h t) (Icc (-1) 1) := fun s hs t ht he =>
    Complex.ofReal_injective (hhinjZ (hsegZ s hs) (hsegZ t ht) he)
  have hAh : ∀ y : ℂ, ‖y‖ ≤ ε → ∀ t : ℝ, t ∈ Icc (-1) 1 → A (y, 0) = h t → y = 0 :=
    fun y hy t ht => hAhZ y hy t (hsegZ t ht)
  have hKh : ∀ y : ℂ, ‖y‖ ≤ ε → ∀ t : ℝ, t ∈ Icc (-1) 1 → K (y, 0) = h t → y = 0 :=
    fun y hy t ht => hKhZ y hy t (hsegZ t ht)
  -- the two cores
  set a : ℂ → M := fun y => A (y, 0) with ha
  set k : ℂ → M := fun y => K (y, 0) with hk
  have hι : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun y : ℂ => (y, (0 : ℂ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hAc : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ A := fun p => (hA p).contMDiffAt
  have hKc : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K := fun p => (hK p).contMDiffAt
  have hac : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ a := hAc.comp hι
  have hkc : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ k := hKc.comp hι
  -- coordinates along the arc
  obtain ⟨S₁, hS₁, hS₁h, hS₁a, -⟩ := exists_crossingSum hh hac (a := -1) (b := 0) hA0.symm
    (hhint _) hAt
  obtain ⟨S₂, hS₂, hS₂h, hS₂k, -⟩ := exists_crossingSum hh hkc (a := 1) (b := 0) hK0.symm
    (hhint _) hKt
  have hhor : ∀ {s : ℂ} {S : ℂ × ℂ → M}, (∀ᶠ σ in 𝓝 s, S (σ, 0) = h σ) →
      ∀ᶠ x in 𝓝 (s, (0 : ℂ)), x.2 = 0 → S x = h x.1 := fun hs =>
    (continuous_fst.continuousAt.eventually hs).mono fun x hx h0 => by
      rw [show x = (x.1, 0) from Prod.ext rfl h0]
      exact hx
  obtain ⟨L, hL, P, hP₁, hP₂, hP⟩ :=
    exists_arcPiece_or_conj hh hhi hhint hS₁ hS₂ (hhor hS₁h) (hhor hS₂h)
  have hPa : ∀ᶠ y in 𝓝 (0 : ℂ), P (-1, y) = a y := by
    filter_upwards [(Continuous.prodMk_right (-1 : ℂ)).continuousAt.eventually hP₁, hS₁a]
      with y h1 h2
    rw [h1, h2]
  have hPk : ∀ᶠ y in 𝓝 (0 : ℂ), P (1, L y) = k y := by
    have hLt : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [((Continuous.prodMk_right (1 : ℂ)).tendsto (0 : ℂ)).comp hLt |>.eventually hP₂,
      hS₂k] with y h1 h2
    rw [comp_apply] at h1
    rw [h1, apply_apply_of_refl_or_conj hL, h2]
  -- an open set of the coordinates on which they are injective
  set seg : Set (ℂ × ℂ) := (fun t : ℝ => ((t : ℂ), (0 : ℂ))) '' Icc (-1) 1
  have hsegc : IsCompact seg := isCompact_Icc.image (by fun_prop)
  have hsegP : ∀ t : ℝ, t ∈ Icc (-1) 1 → P ((t : ℂ), 0) = h t := fun t ht => (hP t ht).2.1
  obtain ⟨N₀, hN₀, hsegN₀, hN₀inj⟩ := InjOn.exists_isOpen_superset (f := P) (s := seg)
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
      rw [hsegP s hs, hsegP t ht] at he
      simp [hhinj hs ht he])
    hsegc (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hP t ht).1.contMDiffAt.continuousAt)
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨e, hte, he⟩ := (hP t ht).1
      exact ⟨e.source, e.open_source.mem_nhds hte, fun u hu v hv huv =>
        e.toPartialEquiv.injOn hu hv (by rw [← he hu, ← he hv]; exact huv)⟩)
  set N := N₀ ∩ interior {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ P p ∧
      (𝓡∂ 4).IsInteriorPoint (P p) ∧ P p ∈ O ∧ (p.2 = 0 → P p = h p.1)}
  have hN : IsOpen N := hN₀.inter isOpen_interior
  have hsegN : seg ⊆ N := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hsegN₀ ⟨t, ht, rfl⟩, mem_interior_iff_mem_nhds.2 ?_⟩
    obtain ⟨hl, hv, hfix⟩ := hP t ht
    have hc := hl.contMDiffAt.continuousAt
    obtain ⟨e, hte, he⟩ := hl
    filter_upwards [e.open_source.mem_nhds hte, hfix,
      hc.eventually_mem (hO.mem_nhds (hv.symm ▸ hhO t ht)),
      hc.eventually_mem (((𝓡∂ 4).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds
        (hv.symm ▸ hhint t))] with p hp hpf hpO hpi
    exact ⟨⟨e, hp, he⟩, hpi, hpO, hpf⟩
  have hNinj : InjOn P N := hN₀inj.mono inter_subset_left
  have hNP : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ P p ∧
      (𝓡∂ 4).IsInteriorPoint (P p) ∧ P p ∈ O ∧ (p.2 = 0 → P p = h p.1) := fun p hp =>
    (interior_subset hp.2 :)
  have hm1 : ((-1 : ℂ), (0 : ℂ)) ∈ N := hsegN ⟨-1, by norm_num, by simp⟩
  have hp1 : ((1 : ℂ), (0 : ℂ)) ∈ N := hsegN ⟨1, by norm_num, by simp⟩
  -- the radius: near the ends the two cores are apart and in `O`
  have hsep : h (-1) ≠ h 1 := fun he => by
    have := hhinj (x₁ := (-1 : ℝ)) (by norm_num) (x₂ := (1 : ℝ)) (by norm_num) (by simpa using he)
    norm_num at this
  have haK : IsClosed (a '' closedBall 0 ε) :=
    ((isCompact_closedBall 0 ε).image hac.continuous).isClosed
  have hkK : IsClosed (k '' closedBall 0 ε) :=
    ((isCompact_closedBall 0 ε).image hkc.continuous).isClosed
  obtain ⟨R, hR, hRε, hRa, hRk⟩ : ∃ R > (0 : ℝ), R < ε ∧
      (∀ y : ℂ, ‖y‖ ≤ R → a y ∈ O ∧ a y ∉ k '' closedBall 0 ε) ∧
      ∀ y : ℂ, ‖y‖ ≤ R → k y ∈ O ∧ k y ∉ a '' closedBall 0 ε := by
    have h1 : a 0 ∈ O ∩ (k '' closedBall 0 ε)ᶜ := by
      refine ⟨?_, fun ⟨y, hy, hye⟩ => hsep ?_⟩
      · show A (0, 0) ∈ O
        rw [hA0]
        simpa using hhO (-1) (by norm_num)
      · have he : K (y, 0) = h ((-1 : ℝ) : ℂ) :=
          (show K (y, 0) = A (0, 0) from hye).trans (by simp [hA0])
        obtain rfl := hKh y (mem_closedBall_zero_iff.1 hy) (-1) (by norm_num) he
        simpa [hK0] using he.symm
    have h2 : k 0 ∈ O ∩ (a '' closedBall 0 ε)ᶜ := by
      refine ⟨?_, fun ⟨y, hy, hye⟩ => hsep ?_⟩
      · show K (0, 0) ∈ O
        rw [hK0]
        simpa using hhO 1 (by norm_num)
      · have he : A (y, 0) = h ((1 : ℝ) : ℂ) :=
          (show A (y, 0) = K (0, 0) from hye).trans (by simp [hK0])
        obtain rfl := hAh y (mem_closedBall_zero_iff.1 hy) 1 (by norm_num) he
        simpa [hA0] using he
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1
      ((hO.inter hkK.isOpen_compl).preimage hac.continuous) 0 h1
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1
      ((hO.inter haK.isOpen_compl).preimage hkc.continuous) 0 h2
    refine ⟨min (min r₁ r₂) ε / 2, by positivity, ?_, fun y hy => hb₁ ?_, fun y hy => hb₂ ?_⟩
    · linarith [min_le_right (min r₁ r₂) ε]
    · rw [mem_ball_zero_iff]
      linarith [min_le_left (min r₁ r₂) ε, min_le_left r₁ r₂]
    · rw [mem_ball_zero_iff]
      linarith [min_le_left (min r₁ r₂) ε, min_le_right r₁ r₂]
  -- the thickenings in these coordinates
  set TA : ℂ × ℂ → ℂ × ℂ := fun p => (-1 + p.2, p.1) with hTA
  set TK : ℂ × ℂ → ℂ × ℂ := fun p => (1 - conj p.2, L p.1) with hTK
  have hTAc : ContDiff ℝ ∞ TA := (contDiff_const.add contDiff_snd).prodMk contDiff_fst
  have hTKc : ContDiff ℝ ∞ TK :=
    (contDiff_const.sub (Complex.conjCLE.contDiff.comp contDiff_snd)).prodMk
      (L.toContinuousLinearEquiv.contDiff.comp contDiff_fst)
  have hTAl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ TA p := fun p =>
    isLocalDiffeomorphAt_of_leftInverse (g := fun q => (q.2, q.1 + 1))
      (Eventually.of_forall fun _ => hTAc.contDiffAt)
      ((contDiff_snd.prodMk (contDiff_fst.add contDiff_const)).differentiable one_ne_zero _)
      (Eventually.of_forall fun q => by simp [hTA])
  have hTKl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ TK p := fun p =>
    isLocalDiffeomorphAt_of_leftInverse (g := fun q => (L q.2, conj (1 - q.1)))
      (Eventually.of_forall fun _ => hTKc.contDiffAt)
      (((L.toContinuousLinearEquiv.contDiff.comp contDiff_snd).prodMk
        (Complex.conjCLE.contDiff.comp (contDiff_const.sub contDiff_fst))).differentiable
          one_ne_zero _)
      (Eventually.of_forall fun q => by simp [hTK, apply_apply_of_refl_or_conj hL])
  have hTA0 : TA 0 = (-1, 0) := by simp [hTA]
  have hTK0 : TK 0 = (1, 0) := by simp [hTK]
  obtain ⟨LA, hLA, hΨA⟩ := exists_fibreMatch (hA 0) (Q := P ∘ TA)
    (IsLocalDiffeomorphAt.comp _ _ (hTAl 0) (hTA0.symm ▸ (hNP _ hm1).1))
    ((continuous_fst.tendsto' (0 : ℂ × ℂ) 0 rfl).eventually hPa |>.mono fun x hx h0 => by
      rw [comp_apply, hTA, show A x = a x.1 from congrArg A (Prod.ext rfl h0)]
      simpa [h0] using hx)
  obtain ⟨LK, hLK, hΨK⟩ := exists_fibreMatch (hK 0) (Q := P ∘ TK)
    (IsLocalDiffeomorphAt.comp _ _ (hTKl 0) (hTK0.symm ▸ (hNP _ hp1).1))
    ((continuous_fst.tendsto' (0 : ℂ × ℂ) 0 rfl).eventually hPk |>.mono fun x hx h0 => by
      rw [comp_apply, hTK, show K x = k x.1 from congrArg K (Prod.ext rfl h0)]
      simpa [h0] using hx)
  obtain ⟨ΨA, hΨAs, hΨA0, hΨAb, hΨAid, hΨAe⟩ := hΨA R hR
  obtain ⟨ΨK, hΨKs, hΨK0, hΨKb, hΨKid, hΨKe⟩ := hΨK R hR
  obtain ⟨ρ₀, hρ₀, hρball⟩ := Metric.mem_nhds_iff.1 (hΨAe.and (hΨKe.and
    ((hTAc.continuous.continuousAt.eventually_mem (hN.mem_nhds (hTA0.symm ▸ hm1))).and
      (hTKc.continuous.continuousAt.eventually_mem (hN.mem_nhds (hTK0.symm ▸ hp1))))))
  set ρ := min ρ₀ R with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hR
  have hgerm : ∀ u b : ℂ, ‖u‖ < ρ → ‖b‖ < ρ →
      A (ΨA (u, LA b)) = P (TA (u, b)) ∧ K (ΨK (u, LK b)) = P (TK (u, b)) ∧
        TA (u, b) ∈ N ∧ TK (u, b) ∈ N := fun u b hu hb => hρball (show (u, b) ∈ ball 0 ρ₀ by
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (hu.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _)))
  have hcoreA : ∀ u : ℂ, ‖u‖ < ρ → a u = P (-1, u) ∧ ((-1 : ℂ), u) ∈ N := fun u hu => by
    obtain ⟨h1, -, h3, -⟩ := hgerm u 0 hu (by simpa using hρ)
    simp only [map_zero, hΨA0, hTA, add_zero] at h1 h3
    exact ⟨h1, h3⟩
  have hcoreK : ∀ u : ℂ, ‖u‖ < ρ → k u = P (1, L u) ∧ ((1 : ℂ), L u) ∈ N := fun u hu => by
    obtain ⟨-, h2, -, h4⟩ := hgerm u 0 hu (by simpa using hρ)
    simp only [map_zero, hΨK0, hTK, sub_zero] at h2 h4
    exact ⟨h2, h4⟩
  -- the coordinates away from the cores beyond `ρ`
  set far : Set M := a '' (closedBall 0 ε \ ball 0 ρ) ∪ k '' (closedBall 0 ε \ ball 0 ρ) ∪
    h '' (Z₀ \ (fun z : ℂ => (z, (0 : ℂ))) ⁻¹' N)
  have hfar : IsClosed far :=
    ((((isCompact_closedBall 0 ε).diff isOpen_ball).image hac.continuous).isClosed.union
      (((isCompact_closedBall 0 ε).diff isOpen_ball).image hkc.continuous).isClosed).union
      ((hZ₀.diff (hN.preimage (by fun_prop))).image hh.continuous).isClosed
  set N' := N ∩ P ⁻¹' farᶜ
  have hN' : IsOpen N' := (show ContinuousOn P N from fun p hp =>
    (hNP p hp).1.contMDiffAt.continuousAt.continuousWithinAt).isOpen_inter_preimage hN
      hfar.isOpen_compl
  have hsegN' : seg ⊆ N' := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hsegN ⟨t, ht, rfl⟩, ?_⟩
    rw [mem_preimage, hsegP t ht]
    rintro ((⟨y, ⟨hy, hy'⟩, he⟩ | ⟨y, ⟨hy, hy'⟩, he⟩) | ⟨z, ⟨hz, hz'⟩, he⟩)
    · exact hy' (hAh y (mem_closedBall_zero_iff.1 hy) t ht he ▸ mem_ball_self hρ)
    · exact hy' (hKh y (mem_closedBall_zero_iff.1 hy) t ht he ▸ mem_ball_self hρ)
    · exact hz' ((hhinjZ hz (hsegZ t ht) he) ▸ hsegN ⟨t, ht, rfl⟩)
  obtain ⟨U₁, U₂, -, hU₂, hU₁s, hU₂0, hU⟩ := generalized_tube_lemma
    (isCompact_Icc.image Complex.continuous_ofReal : IsCompact
      ((fun t : ℝ => (t : ℂ)) '' Icc (-1) 1))
    (isCompact_singleton (x := (0 : ℂ))) hN'
    (by rintro ⟨z, w⟩ ⟨⟨t, ht, rfl⟩, rfl⟩; exact hsegN' ⟨t, ht, rfl⟩)
  obtain ⟨ρ', hρ', hρ'U⟩ := Metric.isOpen_iff.1 hU₂ 0 (hU₂0 rfl)
  -- the width of the neck
  obtain ⟨δ, hδ, hδρ, hδρ'⟩ : ∃ δ > (0 : ℝ), 4 * δ < ρ ∧ 32 * δ < ρ' :=
    ⟨min (ρ / 5) (ρ' / 33), by positivity, by linarith [min_le_left (ρ / 5) (ρ' / 33)],
      by linarith [min_le_right (ρ / 5) (ρ' / 33)]⟩
  have hδR : 4 * δ < R := hδρ.trans_le (min_le_right _ _)
  set τ : ℂ → ℝ := fun x => ‖x‖ ^ 2 / δ ^ 2 with hτ
  have hτc : Continuous τ := (continuous_norm.pow 2).div_const _
  set inv : ℂ → ℂ := fun x => L ((δ ^ 2 / ‖x‖ ^ 2) • x) with hinv
  have hinvn : ∀ x : ℂ, ‖inv x‖ = δ ^ 2 / ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hinv]
    · rw [hinv, LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      field_simp [norm_ne_zero_iff.2 hx]
  have hτn : ∀ {x : ℂ} {d : ℝ}, 0 ≤ d → τ x < d ^ 2 → ‖x‖ < d * δ := fun {x d} hd hx => by
    rw [hτ, div_lt_iff₀ (by positivity), ← mul_pow] at hx
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hx
  have hτi : ∀ {x : ℂ} {d : ℝ}, x ≠ 0 → 0 < d → 1 / d ^ 2 < τ x → ‖inv x‖ < d * δ :=
    fun {x d} hx hd hxd => by
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [hτ, lt_div_iff₀ (by positivity)] at hxd
      have h1 : δ / d < ‖x‖ := lt_of_pow_lt_pow_left₀ 2 hx0.le (by
        rw [div_pow]
        linarith [show δ ^ 2 / d ^ 2 = 1 / d ^ 2 * δ ^ 2 by ring])
      rw [hinvn, div_lt_iff₀ hx0]
      rw [div_lt_iff₀ hd] at h1
      nlinarith
  -- the core of the neck is in the coordinates
  have hneckU : ∀ x : ℂ, x ≠ 0 → 1 / 16 ≤ τ x → τ x ≤ 4 → sumNeck δ (x, 0) ∈ N' := by
    intro x hx ht1 ht2
    rw [sumNeck_zero]
    refine hU ⟨hU₁s ⟨_, ?_, rfl⟩, hρ'U (mem_ball_zero_iff.2 ?_)⟩
    · exact abs_le.1 (by rw [abs_neg]; exact PairTube.abs_step_le_one _)
    · have ht0 : 0 < τ x := by linarith
      have hq : neckScale (τ x) ≤ 16 := (neckScale_le _).trans (max_le (by norm_num)
        (by rw [inv_le_comm₀ ht0 (by norm_num)]; linarith))
      have hn : ‖x‖ ≤ 2 * δ := by
        have h4 : ‖x‖ ^ 2 ≤ (2 * δ) ^ 2 := by
          rw [hτ, div_le_iff₀ (by positivity)] at ht2
          linarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h4
      rw [norm_smul, Real.norm_of_nonneg (neckScale_pos ht0).le]
      nlinarith [norm_nonneg x, neckScale_pos ht0]
  -- the radius of the fibres
  set K₀ : Set ℂ := {x : ℂ | 1 / 16 ≤ τ x ∧ τ x ≤ 4}
  have hK₀ : IsCompact K₀ := Metric.isCompact_iff_isClosed_bounded.2
    ⟨(isClosed_le continuous_const hτc).inter (isClosed_le hτc continuous_const),
      (Metric.isBounded_iff_subset_closedBall 0).2 ⟨3 * δ, fun x hx =>
        mem_closedBall_zero_iff.2 (hτn (by norm_num) (by linarith [hx.2] : τ x < 3 ^ 2)).le⟩⟩
  have hev : ∀ x ∈ K₀, ∀ᶠ q in 𝓝 (x, (0 : ℂ)), sumNeck δ q ∈ N' ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (sumNeck δ) q := fun x hx => by
    have hx0 : x ≠ 0 := fun h0 => by simp [K₀, hτ, h0] at hx; linarith
    exact eventually_regular hN'
      ((continuous_fst.continuousAt.eventually_ne hx0).mono fun q hq =>
        contDiffAt_sumNeck hδ.ne' hq)
      (bijective_fderiv_sumNeck hδ.ne' hx0) (hneckU x hx0 hx.1 hx.2)
  have hevA : ∀ {Ψ : ℂ × ℂ → ℂ × ℂ}, ContDiff ℝ ∞ Ψ → (∀ x : ℂ, Bijective (fderiv ℝ Ψ (x, 0))) →
      ∀ x : ℂ, ∀ᶠ q in 𝓝 (x, (0 : ℂ)),
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ q := fun hΨ hb x =>
    (eventually_regular isOpen_univ (Eventually.of_forall fun _ => hΨ.contDiffAt) (hb x)
      (mem_univ _)).mono fun q hq => hq.2
  obtain ⟨η, hη, hηρ, hηneck, hηA, hηK⟩ : ∃ η > (0 : ℝ), η ≤ ρ ∧
      (∀ x ∈ K₀, ∀ b : ℂ, ‖b‖ < η → sumNeck δ (x, b) ∈ N' ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (sumNeck δ) (x, b)) ∧
      (∀ x ∈ closedBall (0 : ℂ) R, ∀ b : ℂ, ‖b‖ < η →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ΨA (x, b)) ∧
      ∀ x ∈ closedBall (0 : ℂ) R, ∀ b : ℂ, ‖b‖ < η →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ΨK (x, b) := by
    have key : ∀ {C : Set ℂ} {p : ℂ → ℂ → Prop}, IsCompact C →
        (∀ x ∈ C, ∀ᶠ q in 𝓝 (x, (0 : ℂ)), p q.1 q.2) →
        ∀ᶠ b in 𝓝 (0 : ℂ), ∀ x ∈ C, p x b := fun hC hp =>
      hC.eventually_forall_of_forall_eventually fun x hx =>
        (continuous_swap.tendsto ((0 : ℂ), x)).eventually (hp x hx)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 ((key (p := fun u b => sumNeck δ (u, b) ∈ N' ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (sumNeck δ) (u, b)) hK₀ hev).and
      ((key (p := fun u b => IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ΨA (u, b))
        (isCompact_closedBall (0 : ℂ) R) fun x _ => hevA hΨAs hΨAb x).and
        (key (p := fun u b => IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ΨK (u, b))
          (isCompact_closedBall (0 : ℂ) R) fun x _ => hevA hΨKs hΨKb x)))
    exact ⟨min η ρ, lt_min hη hρ, min_le_right _ _,
      fun x hx b hb => (hball (mem_ball_zero_iff.2 (hb.trans_le (min_le_left _ _)))).1 x hx,
      fun x hx b hb => (hball (mem_ball_zero_iff.2 (hb.trans_le (min_le_left _ _)))).2.1 x hx,
      fun x hx b hb => (hball (mem_ball_zero_iff.2 (hb.trans_le (min_le_left _ _)))).2.2 x hx⟩
  -- off the disc of radius `R` the changes of fibres are the identity
  have hreg : ∀ {Ψ : ℂ × ℂ → ℂ × ℂ}, (∀ p, R ≤ ‖p.1‖ → Ψ p = p) →
      (∀ x ∈ closedBall (0 : ℂ) R, ∀ b : ℂ, ‖b‖ < η →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ (x, b)) →
      ∀ x b : ℂ, ‖b‖ < η → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Ψ (x, b) := by
    intro Ψ hid hin x b hb
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact hin x (mem_closedBall_zero_iff.2 hx) b hb
    have he : ∀ᶠ q in 𝓝 (x, b), Ψ q = q :=
      ((continuous_fst.norm.continuousAt (x := (x, b))).eventually_const_lt hx).mono
        fun q hq => hid q hq.le
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorphAt_of_leftInverse (f := fun q : ℂ × ℂ => q) (g := fun q => q)
        (Eventually.of_forall fun _ => contDiffAt_id) differentiableAt_id
        (Eventually.of_forall fun _ => rfl)) (he.mono fun q hq => hq.symm)
  -- the squeeze of the fibres
  set sq : ℂ → ℂ := fun v => η • OpenPartialHomeomorph.univUnitBall v with hsq
  have hsqs : ContDiff ℝ ∞ sq := OpenPartialHomeomorph.contDiff_univUnitBall.const_smul η
  have hsqn : ∀ v, ‖sq v‖ < η := fun v => by
    have := mem_ball_zero_iff.1 ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source
      (mem_univ v))
    rw [hsq, norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_lt_of_lt_one_right hη this
  have hsqr : ∀ v, ∃ s : ℝ, 0 < s ∧ sq v = s • v := fun v =>
    ⟨η * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹, by positivity, by
      simp [hsq, OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]⟩
  have hsqinv : ∀ v, DifferentiableAt ℝ
      (fun w : ℂ => OpenPartialHomeomorph.univUnitBall.symm (η⁻¹ • w)) (sq v) ∧
      ContDiffAt ℝ ∞ (fun w : ℂ => OpenPartialHomeomorph.univUnitBall.symm (η⁻¹ • w)) (sq v) ∧
      OpenPartialHomeomorph.univUnitBall.symm (η⁻¹ • sq v) = v := fun v => by
    have hmem : η⁻¹ • sq v ∈ ball (0 : ℂ) 1 := by
      simp only [hsq, inv_smul_smul₀ hη.ne']
      exact (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (mem_univ v)
    have hs : ContDiffAt ℝ ∞ (fun w : ℂ => OpenPartialHomeomorph.univUnitBall.symm (η⁻¹ • w))
        (sq v) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm).contDiffAt
        (isOpen_ball.mem_nhds hmem)).comp (sq v) (contDiff_id.const_smul η⁻¹).contDiffAt
    exact ⟨hs.differentiableAt (by simp), hs, by
      simp only [hsq, inv_smul_smul₀ hη.ne']
      exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ v)⟩
  have hσ : ∀ {S : ℂ ≃ₗᵢ[ℝ] ℂ}, ContDiff ℝ ∞ (fun v => S (sq v)) ∧
      (∀ v, Injective (fderiv ℝ (fun v => S (sq v)) v)) ∧
      ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ v, ∃ a : ℝ, 0 < a ∧ S (sq v) = L (a • v) := fun {S} => by
    refine ⟨S.toContinuousLinearEquiv.contDiff.comp hsqs, fun v => ?_, S, fun v => ?_⟩
    · have h := bijective_fderiv_of_leftInverse (hsqs.differentiable (by simp) v) (hsqinv v).1
        fun w => (hsqinv w).2.2
      have he := ((S.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).hasFDerivAt.comp v
        (hsqs.differentiable (by simp) v).hasFDerivAt).fderiv
      rw [show (fun v => S (sq v)) = (S.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) ∘ sq from rfl, he]
      exact S.injective.comp h.1
    · obtain ⟨s, hs, hv⟩ := hsqr v
      exact ⟨s, hs, congrArg S hv⟩
  -- the three pieces
  set FA : ℂ × ℂ → M := fun p => A (ΨA (p.1, LA (sq p.2))) with hFA
  set FK : ℂ × ℂ → M := fun p => K (ΨK (inv p.1, LK (sq p.2))) with hFK
  set FP : ℂ × ℂ → M := fun p => P (sumNeck δ (p.1, sq p.2)) with hFP
  have hchart : ∀ {α : ℂ → ℂ} {S : ℂ ≃ₗᵢ[ℝ] ℂ} (β : ℂ → ℂ) (x v : ℂ),
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ α y ∧ β (α y) = y) → ContDiffAt ℝ ∞ β (α x) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun p => (α p.1, S (sq p.2))) (x, v) := by
    intro α S β x v hα hβ
    refine isLocalDiffeomorphAt_of_leftInverse
      (g := fun q => (β q.1, OpenPartialHomeomorph.univUnitBall.symm (η⁻¹ • S.symm q.2))) ?_ ?_ ?_
    · filter_upwards [continuous_fst.continuousAt.eventually hα] with p hp
      exact (hp.1.comp p contDiffAt_fst).prodMk
        ((S.toContinuousLinearEquiv.contDiff.comp (hsqs.comp contDiff_snd)).contDiffAt)
    · refine ContDiffAt.differentiableAt ?_ (n := ∞) (by simp)
      refine (hβ.comp (f := Prod.fst) (α x, S (sq v)) contDiffAt_fst).prodMk ?_
      have h := (hsqinv v).2.1
      rw [← S.symm_apply_apply (sq v)] at h
      exact h.comp (f := fun q : ℂ × ℂ => S.symm q.2) (α x, S (sq v))
        (S.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).contDiffAt
    · filter_upwards [continuous_fst.continuousAt.eventually hα] with p hp
      exact Prod.ext hp.2 (by simp only [S.symm_apply_apply]; exact (hsqinv p.2).2.2)
  have hFAl : ∀ x v, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ FA (x, v) := fun x v =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (hchart (α := fun y => y) (S := LA) (fun y => y) x v
        (Eventually.of_forall fun y => ⟨contDiffAt_id, rfl⟩) contDiffAt_id)
      (hreg hΨAid hηA x (LA (sq v)) (by rw [LA.norm_map]; exact hsqn v))) (hA _)
  have hinvc : ∀ y : ℂ, y ≠ 0 → ContDiffAt ℝ ∞ inv y := fun y hy =>
    L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y ((contDiffAt_const.div
      ((contDiff_norm_sq ℝ).contDiffAt) (by positivity)).smul contDiffAt_id)
  have hinv0 : ∀ y : ℂ, y ≠ 0 → inv y ≠ 0 := fun y hy => by
    rw [← norm_ne_zero_iff, hinvn]
    positivity
  have hinvinv : ∀ y : ℂ, y ≠ 0 → L (inv (L (inv y))) = y := fun y hy => by
    have hn := hinvn y
    have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    simp only [hinv, apply_apply_of_refl_or_conj hL, norm_smul, Real.norm_of_nonneg
      (show 0 ≤ δ ^ 2 / ‖y‖ ^ 2 by positivity), smul_smul, mul_pow, div_pow]
    rw [show δ ^ 2 / ((δ ^ 2) ^ 2 / (‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2) * (δ ^ 2 / ‖y‖ ^ 2) = 1 by
      field_simp, one_smul]
  have hFKl : ∀ x v, x ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ FK (x, v) :=
    fun x v hx => by
      refine IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (hchart (α := inv) (S := LK) (fun y => L (inv (L y))) x v ?_ ?_)
        (hreg hΨKid hηK (inv x) (LK (sq v)) (by rw [LK.norm_map]; exact hsqn v))) (hK _)
      · filter_upwards [continuousAt_id.eventually_ne hx] with y hy
        exact ⟨hinvc y hy, hinvinv y hy⟩
      · exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
          ((hinvc _ ((L.toLinearEquiv.map_ne_zero_iff).2 (hinv0 x hx))).comp _
            L.toContinuousLinearEquiv.contDiff.contDiffAt)
  have hFPl : ∀ x v, x ∈ K₀ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ FP (x, v) ∧
        (𝓡∂ 4).IsInteriorPoint (FP (x, v)) := fun x v hx => by
    obtain ⟨hmem, hl⟩ := hηneck x hx (sq v) (hsqn v)
    exact ⟨IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (hchart (α := fun y => y) (S := LinearIsometryEquiv.refl ℝ ℂ) (fun y => y) x v
        (Eventually.of_forall fun y => ⟨contDiffAt_id, rfl⟩) contDiffAt_id) hl)
      (hNP _ hmem.1).1, (hNP _ hmem.1).2.1⟩
  -- they agree where they overlap
  have hAP : ∀ p : ℂ × ℂ, 7 / 4 < τ p.1 → τ p.1 < 9 → FA p = FP p := fun p h1 h2 => by
    have hn : ‖p.1‖ < ρ := (hτn (d := 3) (by norm_num) (by linarith)).trans (by linarith)
    show A (ΨA (p.1, LA (sq p.2))) = P (sumNeck δ (p.1, sq p.2))
    rw [(hgerm p.1 _ hn ((hsqn _).trans_le hηρ)).1, sumNeck_of_gt (p := (p.1, sq p.2)) h1]
  have hKP : ∀ p : ℂ × ℂ, p.1 ≠ 0 → 1 / 16 < τ p.1 → τ p.1 < 1 / 4 → FK p = FP p :=
    fun p h0 h1 h2 => by
      have hn : ‖inv p.1‖ < ρ := (hτi (d := 4) h0 (by norm_num) (by linarith)).trans hδρ
      show K (ΨK (inv p.1, LK (sq p.2))) = P (sumNeck δ (p.1, sq p.2))
      rw [(hgerm _ _ hn ((hsqn _).trans_le hηρ)).2.1,
        sumNeck_of_lt (p := (p.1, sq p.2)) (lt_trans (by norm_num) h1) h2, hTK]
      simp only [hinv, apply_apply_of_refl_or_conj hL]
  set Φ : ℂ × ℂ → M := fun p => if 2 < τ p.1 then FA p else if τ p.1 < 1 / 8 then FK p else FP p
    with hΦ
  have hΦl : ∀ x v, x ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Φ (x, v) ∧
      (𝓡∂ 4).IsInteriorPoint (Φ (x, v)) := by
    intro x v hx
    have hnb : ∀ {s : Set ℝ}, IsOpen s → τ x ∈ s → ∀ᶠ p in 𝓝 (x, v), τ p.1 ∈ s := fun hs hm =>
      (hτc.comp continuous_fst).continuousAt.eventually_mem (hs.mem_nhds hm)
    by_cases h1 : 7 / 4 < τ x
    · have he : Φ =ᶠ[𝓝 (x, v)] FA := by
        filter_upwards [hnb isOpen_Ioi h1] with p hp
        simp only [hΦ]
        split_ifs with h2 h3
        · rfl
        · linarith [mem_Ioi.1 hp]
        · exact (hAP p hp (by linarith [not_lt.1 h2])).symm
      exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq (hFAl x v) he.symm,
        he.self_of_nhds.symm ▸ hAint _⟩
    by_cases h2 : τ x < 1 / 4
    · have he : Φ =ᶠ[𝓝 (x, v)] FK := by
        filter_upwards [hnb isOpen_Iio h2, continuous_fst.continuousAt.eventually_ne hx]
          with p hp hp0
        simp only [hΦ]
        split_ifs with h3 h4
        · linarith [mem_Iio.1 hp]
        · rfl
        · exact (hKP p hp0 (by linarith [not_lt.1 h4]) hp).symm
      exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq (hFKl x v hx) he.symm,
        he.self_of_nhds.symm ▸ hKint _⟩
    have he : Φ =ᶠ[𝓝 (x, v)] FP := by
      filter_upwards [hnb isOpen_Ioo (show τ x ∈ Ioo (1 / 8 : ℝ) 2 from
        ⟨by linarith [not_lt.1 h2], by linarith [not_lt.1 h1]⟩)] with p hp
      simp only [hΦ]
      rw [if_neg (not_lt.2 hp.2.le), if_neg (not_lt.2 hp.1.le)]
    obtain ⟨hl, hi⟩ := hFPl x v ⟨by linarith [not_lt.1 h2], by linarith [not_lt.1 h1]⟩
    exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq hl he.symm, he.self_of_nhds.symm ▸ hi⟩
  -- the core in between
  set c := δ ^ 2 with hc
  set r := δ ^ 2 / R with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ / 4 := by
    rw [hr, div_lt_iff₀ hR]
    nlinarith
  have hτR : ∀ x : ℂ, R ≤ ‖x‖ → 16 < τ x := fun x hx => by
    rw [hτ, lt_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  have hτr : ∀ x : ℂ, ‖x‖ ≤ r → τ x < 1 / 16 := fun x hx => by
    rw [hτ, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  have hsq0 : sq 0 = 0 := by simp [hsq]
  have hcases : ∀ x : ℂ, r ≤ ‖x‖ → ‖x‖ ≤ R →
      (7 / 4 < τ x ∧ Φ (x, 0) = a x) ∨ (τ x < 1 / 4 ∧ ‖inv x‖ ≤ R ∧ Φ (x, 0) = k (inv x)) ∨
        (sumNeck δ (x, 0) ∈ N' ∧ Φ (x, 0) = P (sumNeck δ (x, 0))) := by
    intro x hxr hxR
    have hx : x ≠ 0 := norm_ne_zero_iff.1 (hr0.trans_le hxr).ne'
    have hi : ‖inv x‖ ≤ R := by
      rw [hinvn, div_le_iff₀ (hr0.trans_le hxr), mul_comm, ← div_le_iff₀ hR]
      exact hxr
    simp only [hΦ]
    split_ifs with h2 h3
    · exact Or.inl ⟨by linarith, by simp [hFA, hsq0, hΨA0, ha]⟩
    · exact Or.inr (Or.inl ⟨by linarith, hi, by simp [hFK, hsq0, hΨK0, hk]⟩)
    · exact Or.inr (Or.inr ⟨hneckU x hx (by linarith [not_lt.1 h3]) (by linarith [not_lt.1 h2]),
        by simp [hFP, hsq0]⟩)
  have hnx : ∀ {x : ℂ}, r ≤ ‖x‖ → x ≠ 0 := fun hx => norm_ne_zero_iff.1 (hr0.trans_le hx).ne'
  have hNa : ∀ q ∈ N', ∀ u : ℂ, ‖u‖ ≤ ε → P q = a u → ‖u‖ < ρ ∧ q = (-1, u) := by
    intro q hq u hu he
    have hu' : ‖u‖ < ρ := by
      by_contra hn
      exact hq.2 (Or.inl (Or.inl ⟨u, ⟨mem_closedBall_zero_iff.2 hu, fun hb => hn
        (mem_ball_zero_iff.1 hb)⟩, he.symm⟩))
    exact ⟨hu', hNinj hq.1 (hcoreA u hu').2 (he.trans (hcoreA u hu').1)⟩
  have hNk : ∀ q ∈ N', ∀ u : ℂ, ‖u‖ ≤ ε → P q = k u → ‖u‖ < ρ ∧ q = (1, L u) := by
    intro q hq u hu he
    have hu' : ‖u‖ < ρ := by
      by_contra hn
      exact hq.2 (Or.inl (Or.inr ⟨u, ⟨mem_closedBall_zero_iff.2 hu, fun hb => hn
        (mem_ball_zero_iff.1 hb)⟩, he.symm⟩))
    exact ⟨hu', hNinj hq.1 (hcoreK u hu').2 (he.trans (hcoreK u hu').1)⟩
  have hneckA : ∀ x : ℂ, 7 / 4 < τ x → sumNeck δ (x, 0) = (-1, x) := fun x hx => by
    rw [sumNeck_of_gt (p := (x, 0)) hx]
    simp
  have hneckK : ∀ x : ℂ, x ≠ 0 → τ x < 1 / 4 → sumNeck δ (x, 0) = (1, L (inv x)) :=
    fun x hx hxt => by
      rw [sumNeck_of_lt (p := (x, 0)) (by positivity) hxt]
      simp [hinv, apply_apply_of_refl_or_conj hL, hc]
  have hneckinj := injOn_sumNeck_zero hδ.ne'
  refine ⟨Φ, r, R, c, inv, fun v => LA (sq v), fun v => LK (sq v),
    hr0, by linarith, hRε, by positivity, ?_, ?_, hσ, hσ, hΦl, fun x v hx => ?_,
    fun x v hx0 hx => ?_, ?_, ?_⟩
  · rw [hc, hr, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]
    exact hRε
  · rcases hL with rfl | rfl
    · refine Or.inr fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hinv]
      · simp only [hinv, LinearIsometryEquiv.coe_refl, id_eq, Complex.real_smul, hc]
        rw [eq_div_iff ((map_ne_zero _).2 hx), mul_assoc, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast
        field_simp [norm_ne_zero_iff.2 hx]
    · refine Or.inl fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hinv]
      · simp only [hinv, Complex.conjLIE_apply, Complex.real_smul, hc, map_mul,
          Complex.conj_ofReal]
        rw [eq_div_iff hx, mul_assoc, mul_comm (conj x), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast
        field_simp [norm_ne_zero_iff.2 hx]
  · simp only [hΦ, if_pos (show 2 < τ x by linarith [hτR x hx]), hFA]
    rw [hΨAid _ hx]
  · have hi : R ≤ ‖inv x‖ := by
      rw [hinvn, le_div_iff₀ (norm_pos_iff.2 hx0)]
      rw [hr, le_div_iff₀ hR] at hx
      linarith
    simp only [hΦ, if_neg (show ¬ 2 < τ x by linarith [hτr x hx]),
      if_pos (show τ x < 1 / 8 by linarith [hτr x hx]), hFK]
    rw [hΨKid _ hi]
  · -- injectivity of the core
    rintro x ⟨hxr, hxR⟩ y ⟨hyr, hyR⟩ he
    simp only at he
    rcases hcases x hxr hxR with ⟨htx, hx⟩ | ⟨htx, hix, hx⟩ | ⟨hqx, hx⟩ <;>
      rcases hcases y hyr hyR with ⟨hty, hy⟩ | ⟨hty, hiy, hy⟩ | ⟨hqy, hy⟩ <;>
      rw [hx, hy] at he
    · exact hAinj (mem_closedBall_zero_iff.2 (hxR.trans hRε.le))
        (mem_closedBall_zero_iff.2 (hyR.trans hRε.le)) he
    · exact absurd ⟨x, mem_closedBall_zero_iff.2 (hxR.trans hRε.le), he⟩ (hRk _ hiy).2
    · exact hneckinj (hnx hxr) (hnx hyr)
        ((hneckA x htx).trans (hNa _ hqy x (hxR.trans hRε.le) he.symm).2.symm)
    · exact absurd ⟨y, mem_closedBall_zero_iff.2 (hyR.trans hRε.le), he.symm⟩ (hRk _ hix).2
    · have h := congrArg (fun u => L (inv (L u))) (hKinj
        (mem_closedBall_zero_iff.2 (hix.trans hRε.le))
        (mem_closedBall_zero_iff.2 (hiy.trans hRε.le)) he)
      rwa [hinvinv x (hnx hxr), hinvinv y (hnx hyr)] at h
    · exact hneckinj (hnx hxr) (hnx hyr)
        ((hneckK x (hnx hxr) htx).trans (hNk _ hqy _ (hix.trans hRε.le) he.symm).2.symm)
    · exact hneckinj (hnx hxr) (hnx hyr)
        ((hNa _ hqx y (hyR.trans hRε.le) he).2.trans (hneckA y hty).symm)
    · exact hneckinj (hnx hxr) (hnx hyr)
        ((hNk _ hqx _ (hiy.trans hRε.le) he).2.trans (hneckK y (hnx hyr) hty).symm)
    · exact hneckinj (hnx hxr) (hnx hyr) (hNinj hqx.1 hqy.1 he)
  · intro x hxr hxR
    rcases hcases x hxr hxR with ⟨ht, hx⟩ | ⟨ht, hi, hx⟩ | ⟨hq, hx⟩ <;> rw [hx]
    · refine ⟨(hRa x hxR).1, fun y hy hyε he => ?_, fun y hy hyε he => ?_, fun z hz he => ?_⟩
      · have := hAinj (mem_closedBall_zero_iff.2 (hxR.trans hRε.le))
          (mem_closedBall_zero_iff.2 hyε) he
        subst this
        linarith
      · exact (hRa x hxR).2 ⟨y, mem_closedBall_zero_iff.2 hyε, he.symm⟩
      · exact hnx hxr (hAhZ x (hxR.trans hRε.le) z hz he)
    · refine ⟨(hRk _ hi).1, fun y hy hyε he => ?_, fun y hy hyε he => ?_, fun z hz he => ?_⟩
      · exact (hRk _ hi).2 ⟨y, mem_closedBall_zero_iff.2 hyε, he.symm⟩
      · have := hKinj (mem_closedBall_zero_iff.2 (hi.trans hRε.le))
          (mem_closedBall_zero_iff.2 hyε) he
        subst this
        rw [hc, hr, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)] at hy
        linarith
      · exact hinv0 x (hnx hxr) (hKhZ _ (hi.trans hRε.le) z hz he)
    · refine ⟨(hNP _ hq.1).2.2.1, fun y hy hyε he => ?_, fun y hy hyε he => ?_, fun z hz he => ?_⟩
      · linarith [(hNa _ hq y hyε he).1, min_le_right ρ₀ R]
      · rw [hc, hr, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)] at hy
        linarith [(hNk _ hq y hyε he).1, min_le_right ρ₀ R]
      · by_cases hzN : (z, (0 : ℂ)) ∈ N
        · exact sumNeck_zero_snd_ne_zero hδ.ne' (hnx hxr) (congrArg Prod.snd
            (hNinj hq.1 hzN (he.trans ((hNP _ hzN).2.2.2 rfl).symm)))
        · exact hq.2 (Or.inr ⟨z, ⟨hz, hzN⟩, he.symm⟩)

end DiscEmbedding
