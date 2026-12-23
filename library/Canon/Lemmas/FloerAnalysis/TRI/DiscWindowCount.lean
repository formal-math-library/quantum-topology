/-
The count at a marked point over charts of a sequence of polygons.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Windows
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding

/-!
# The count at a marked point over charts of polygons

Let maps of the closed disc be holomorphic where their values lie in the set of the data, miss a
small open set about a marked point on the circle and meet each of its divisors at most `b` times.
In finitely many charts from the strip, which have eventually no point of the disc in common on
compact sets, let them converge off finitely many points of concentration.  Then the points of
the limits on a divisor and the points of concentration near which the region of the marked
point is met are at most `b`.  At a regular point the limits that are maps of the disc are read
by their windings.  The maps may be polygons with any number of sides.

## Main results

* `FloerAnalysis.planeDeriv_comp_of_hasDerivAt`: the derivative after a holomorphic chart.
* `FloerAnalysis.MultiAnalyticData.exists_isOpen_forall_sum_ncard_le_of_charts`: the count.
* `FloerAnalysis.MultiAnalyticData.sum_winding_add_le_of_charts`: the count with the windings.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace (points)

/-- A map of the plane after a holomorphic chart: its derivative, and the equation of Cauchy and
Riemann is kept. -/
theorem planeDeriv_comp_of_hasDerivAt {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {f : ℂ → SymmetricProductSpace S d} {φ : ℂ → ℂ}
    {a w : ℂ} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f (φ w)) (hφ : HasDerivAt φ a w) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (f ∘ φ) w ∧
      (planeDeriv f (φ w) Complex.I = Complex.I • planeDeriv f (φ w) 1 →
        planeDeriv (f ∘ φ) w Complex.I = Complex.I • planeDeriv (f ∘ φ) w 1) := by
  have hr := hφ.hasFDerivAt.restrictScalars ℝ
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w := hr.differentiableAt.mdifferentiableAt
  refine ⟨hf.comp w hd, fun hCR => ?_⟩
  have hcomp : ∀ v : ℂ, planeDeriv (f ∘ φ) w v = planeDeriv f (φ w) (v * a) := fun v => by
    simp only [planeDeriv]
    rw [mfderiv_comp w hf hd, mfderiv_eq_fderiv, hr.fderiv]
    rfl
  have hlin : ∀ c : ℂ, planeDeriv f (φ w) c = c • planeDeriv f (φ w) 1 := fun c => by
    conv_lhs => rw [← re_add_im c, show (c.re : ℂ) + c.im * I = c.re • (1 : ℂ) + c.im • I by
      simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul, hCR]
    conv_rhs => rw [← re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [hcomp, hcomp, hlin, hlin (1 * a), one_mul, mul_smul]

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

variable {w₀ : D.Surface} {G : Set D.Surface} (hGo : IsOpen G) (hwG : w₀ ∈ G)
  (hGcomp : G ⊆ connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀)
  (hGV : ∀ p ∈ G, ∀ t : Fin D.d → D.Surface, (∃ k, t k = p) →
    SymmetricProductSpace.mk t ∈ Δ.nearDiagonal)
  {W : Type*} [UniformSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
  (he : Topology.IsInducing e)
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ k, Bubble.IsHolomorphicIn Δ.nearDiagonal (u k))
  (hcirc : ∀ k (z : ℂ), ‖z‖ = 1 → ∀ p ∈ G, p ∉ points (diskExtension (u k) z))
  {b : ℕ} (hb : ∀ k, ∀ p ∈ G, {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u k) z)}.Finite ∧
    {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u k) z)}.ncard ≤ b)
  {κ : Type*} [Fintype κ] {Φ : ℕ → κ → ℂ → ℂ}
  (hΦc : ∀ k q, ContinuousOn (Φ k q) (Complex.re ⁻¹' Icc 0 1))
  (hΦS : ∀ k q, MapsTo (Φ k q) (Complex.re ⁻¹' Icc 0 1) (closedBall 0 1))
  (hΦe : ∀ k q (w : ℂ), w.re = 0 ∨ w.re = 1 → ‖Φ k q w‖ = 1)
  (hΦd : ∀ k q, DifferentiableOn ℂ (Φ k q) (Complex.re ⁻¹' Ioo 0 1))
  (hΦb : ∀ k q, MapsTo (Φ k q) (Complex.re ⁻¹' Ioo 0 1) (ball 0 1))
  (hΦi : ∀ k q, InjOn (Φ k q) (Complex.re ⁻¹' Ioo 0 1))
  {X B : κ → Set (ℝ × ℝ)} (hX : ∀ q, (X q).Finite)
  (hXΩ : ∀ q, Disjoint (X q) (Ioo (0 : ℝ) 1 ×ˢ univ)) (hB : ∀ q, (B q).Finite)
  (hBS : ∀ q, B q ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X q)
  {g : κ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
  (hg : ∀ q, ContinuousOn (g q) (Icc (0 : ℝ) 1 ×ˢ univ \ X q))
  (hlim : ∀ q, TendstoLocallyUniformlyOn
    (fun k z => e (diskExtension (u k) (Φ k q (z.1 + z.2 * I)))) (fun z => e (g q z)) atTop
    (Icc (0 : ℝ) 1 ×ˢ univ \ (B q ∪ X q)))
  (hsep : ∀ K : κ → Set (ℝ × ℝ), (∀ q, IsCompact (K q)) →
    (∀ q, K q ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X q) → ∀ᶠ k in atTop,
      InjOn (fun s : Σ _ : κ, ℝ × ℝ => Φ k s.1 (s.2.1 + s.2.2 * I))
        {s | s.2 ∈ K s.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ})

include hGo hwG hGcomp hGV he hu hcirc hb hΦc hΦS hΦe hΦd hΦb hΦi hX hXΩ hB hBS hg hlim hsep in
/-- **The count.**  Some nonempty open set near the marked point is such that, where the limits
have finitely many points on the divisor of one of its points, these and the points of
concentration near which the region is met are together at most `b`. -/
theorem exists_isOpen_forall_sum_ncard_le_of_charts :
    ∃ P : Set D.Surface, IsOpen P ∧ P.Nonempty ∧ P ⊆ G ∧ ∀ p ∈ P,
      (∀ q, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (g q z)}.Finite) →
      ∑ q, ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (g q z)}.ncard +
        {z ∈ B q | Δ.MeetsNear w₀
          (fun k y => diskExtension (u k) (Φ k q (y.1 + y.2 * I))) z}.ncard) ≤ b := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  set F : Set D.Surface := ⋃ q, ⋃ z ∈ B q, {p | p ∈ points (g q z)}
  have hFf : F.Finite := finite_iUnion fun q => (hB q).biUnion fun z _ => Multiset.finite_toSet _
  obtain ⟨P, hPo, hPne, hPc, hPsub⟩ := Bubble.exists_isPreconnected_closure_avoid hGo ⟨w₀, hwG⟩ hFf
  have hPG : P ⊆ G := fun p hp => (hPsub (subset_closure hp)).1
  refine ⟨P, hPo, hPne, hPG, fun p hp hA => ?_⟩
  have hin : ∀ z : ℝ × ℝ, z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ((z.1 : ℂ) + z.2 * I) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := fun z hz => by simpa using hz.1
  have hcoord : InjOn (fun z : ℝ × ℝ => (z.1 : ℂ) + z.2 * I) univ := fun z _ z' _ h =>
    Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)
  refine Bubble.sum_ncard_add_le_windows he hV
    (h := fun q k y => diskExtension (u k) (Φ k q (y.1 + y.2 * I)))
    (fun q k => ?_) (fun q k w hw => ?_) hPc (fun p' hp' => hGV p' (hPG hp'))
    (fun q k z hz hzΩ p' hp' => ?_) (fun q k p' hp' => ?_) hX hXΩ hB hBS hg hlim
    (fun q z hz p' hp' hpz => (hPsub hp').2 (mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨z, hz, hpz⟩⟩))
    (fun _ _ hz => hz.1) (fun q z hz => hz.2 P hPo (hPne.imp fun r hr => ⟨hGcomp (hPG hr), hr⟩))
    hp (fun K hK hKX => ?_) hA
  · exact StripDisc.continuousOn_diskExtension.comp
      ((hΦc k q).comp (Continuous.continuousOn (by fun_prop)) fun z hz => by simpa using hz.1)
      fun z hz => hΦS k q (by simpa using hz.1)
  · -- holomorphic where the values are in the set of the data
    have hcomp : (fun y : ℝ × ℝ => diskExtension (u k) (Φ k q (y.1 + y.2 * I))) ∘
        Complex.equivRealProdCLM = diskExtension (u k) ∘ Φ k q := funext fun v => by
      simp [Complex.equivRealProdCLM_apply, re_add_im]
    rw [hcomp]
    have hball := hΦb k q (show w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 from hw)
    have hnhds : Complex.re ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 w :=
      (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hw
    obtain ⟨hd, hCR⟩ := planeDeriv_comp_of_hasDerivAt
      (((hu k).contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hball)).mdifferentiableAt (by simp))
      ((hΦd k q).differentiableAt hnhds).hasDerivAt
    exact ⟨hd, fun hwV => hCR ((hu k).equation _ hball hwV)⟩
  · -- no divisor of `P` over the circle
    refine hcirc k _ (hΦe k q _ ?_) p' (hPG hp')
    rcases hz.1.1.eq_or_lt with h | h
    · exact Or.inl (by simp [← h])
    · exact Or.inr
        (by simpa using le_antisymm hz.1.2 (not_lt.1 fun h' => hzΩ ⟨⟨h, h'⟩, mem_univ _⟩))
  · refine Finite.of_finite_image ((hb k p' (hPG hp')).1.subset ?_)
      ((hΦi k q).comp (hcoord.mono (subset_univ _)) fun z hz => hin z hz.1)
    rintro ζ ⟨z, hz, rfl⟩
    exact ⟨hΦb k q (hin z hz.1), hz.2⟩
  · filter_upwards [hsep K hK hKX] with k hk s hs
    rw [← Finset.card_image_of_injOn (hk.mono fun i hi => (hs i hi).1), ← ncard_coe_finset]
    refine (ncard_le_ncard (fun ζ hζ => ?_) (hb k p (hPG hp)).1).trans (hb k p (hPG hp)).2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hζ)
    exact ⟨hΦb k i.1 (hin _ (hs i hi).1.2), (hs i hi).2⟩

include hGo hwG hGcomp hGV he hu hcirc hb hΦc hΦS hΦe hΦd hΦb hΦi hX hXΩ hB hBS hg hlim hsep in
/-- **The count with the windings.**  Where the limits are maps of the disc, holomorphic in the
set of the data and off the diagonal on the circle, read in charts that match the open strip
with the open disc, their windings about the divisors and the numbers of points of concentration
near which the region is met sum to at most `b`. -/
theorem sum_winding_add_le_of_charts
    {v : κ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ q, Bubble.IsHolomorphicIn Δ.nearDiagonal (v q))
    (hvd : ∀ q (z : ℂ), ‖z‖ = 1 → (points (diskExtension (v q) z)).Nodup)
    (hvc : ∀ q (z : ℂ), ‖z‖ = 1 → ∀ p ∈ G, p ∉ points (diskExtension (v q) z))
    {m : κ → ℤ} (hm : ∀ q, ∀ p ∈ G,
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (v q)) (m q))
    {Ψ : κ → ℂ → ℂ} (hΨ : ∀ q, BijOn (Ψ q) (Complex.re ⁻¹' Ioo 0 1) (ball 0 1))
    (hgv : ∀ q, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      g q z = diskExtension (v q) (Ψ q (z.1 + z.2 * I))) :
    ∑ q, (m q + {z ∈ B q | Δ.MeetsNear w₀
      (fun k y => diskExtension (u k) (Φ k q (y.1 + y.2 * I))) z}.ncard) ≤ b := by
  classical
  obtain ⟨hV, hdiag, -, -⟩ := Δ.data_conditions
  obtain ⟨P, hPo, hPne, hPG, hcount⟩ := Δ.exists_isOpen_forall_sum_ncard_le_of_charts hGo hwG
    hGcomp hGV he hu hcirc hb hΦc hΦS hΦe hΦd hΦb hΦi hX hXΩ hB hBS hg hlim hsep
  obtain ⟨p, hpP, hreg⟩ := Bubble.exists_mem_forall_regular hV hdiag hPo hPne hvd hv
  have hin : ∀ q, ∀ z ∈ closedBall (0 : ℂ) 1, p ∈ points (diskExtension (v q) z) →
      z ∈ ball (0 : ℂ) 1 := fun q z hz h => mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => hvc q z h1 p (hPG hpP) h)
  choose N hN hle using fun q =>
    Bubble.exists_hasMultiplicity_le_ncard_of_forall_regular (hin q) (hreg q)
  have hfib : ∀ t t' : Fin D.d → D.Surface, SymmetricProductSpace.mk t =
      SymmetricProductSpace.mk t' ↔ ∃ σ : Equiv.Perm (Fin D.d), t' = t ∘ σ :=
    SymmetricProductSpace.mk_eq_mk_iff
  have hNm : ∀ q, N q = m q := fun q => HasDiscWinding.unique SymmetricProductSpace.mk_surjective
    (hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk hfib (hN q))
    (hm q p (hPG hpP))
  have hre : ∀ ζ : ℂ, ((((ζ.re, ζ.im) : ℝ × ℝ).1 : ℂ) + ((ζ.re, ζ.im) : ℝ × ℝ).2 * I) = ζ :=
    fun ζ => re_add_im ζ
  have himage : ∀ q, (fun z : ℝ × ℝ => Ψ q (z.1 + z.2 * I)) ''
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (g q z)} =
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (v q) z)} := fun q => by
    refine Subset.antisymm ?_ fun ζ hζ => ?_
    · rintro ζ ⟨z, hz, rfl⟩
      exact ⟨(hΨ q).mapsTo (by simpa using hz.1.1), hgv q z hz.1 ▸ hz.2⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (hΨ q).surjOn hζ.1
      have hξ' : ((ξ.re, ξ.im) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hξ, mem_univ _⟩
      refine ⟨(ξ.re, ξ.im), ⟨hξ', ?_⟩, by simp only [hre]⟩
      rw [hgv q _ hξ', hre]
      exact hζ.2
  have hinj : ∀ q, InjOn (fun z : ℝ × ℝ => Ψ q (z.1 + z.2 * I))
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (g q z)} := fun q z hz z' hz' h => by
    have h' := (hΨ q).injOn (by simpa using hz.1.1) (by simpa using hz'.1.1) h
    exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')
  have hball : ∀ q, {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (v q) z)}.Finite := fun q => by
    obtain ⟨Z, ε, hZ, -, -⟩ := hN q
    refine Z.finite_toSet.subset fun z hz => Finset.mem_coe.2 ?_
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (diskExtension (v q) z)
    have hmem := hz.2
    rw [← ht, SymmetricProductSpace.mem_points_mk] at hmem
    exact (hZ z (ball_subset_closedBall hz.1)).1 ⟨t, ht, hmem⟩
  have hmain := Int.ofNat_le.2 (hcount p hpP fun q =>
    Finite.of_finite_image ((himage q).symm ▸ hball q) (hinj q))
  push_cast at hmain
  refine le_trans (Finset.sum_le_sum fun q _ => add_le_add ?_ le_rfl) hmain
  rw [← hNm q, ← (hinj q).ncard_image, himage q]
  exact hle q

end MultiAnalyticData

end FloerAnalysis

end
