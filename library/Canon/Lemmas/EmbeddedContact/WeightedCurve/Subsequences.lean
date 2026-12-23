/-
Convergence of sets in a symplectisation along subsequences and after translations.
-/
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences.Basic

/-!
# Convergence to curves with multiplicities

The convergence of closed sets with intersection numbers to a curve with multiplicities can be
tested on subsequences, and it is compatible with translations.

## Main results

* `EmbeddedContact.TendstoCurve.comp`: subsequences converge as well.
* `EmbeddedContact.tendstoCurve_of_subseq`: convergence can be tested on subsequences.
* `EmbeddedContact.IsWeightedCurve.isClosed`: the support of a curve is closed.
* `EmbeddedContact.TendstoCurve.add`: translations that converge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Ω : Set (ℝ × M)} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {a b : ℕ → ℝ} {m : ℝ × M → ℕ}

/-- **Subsequences** converge as well. -/
theorem TendstoCurve.comp (h : TendstoCurve α X Ω Z c a m) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoCurve α X Ω (Z ∘ φ) (c ∘ φ) (a ∘ φ) m where
  eventually_notMem K hK hKΩ hm := hφ.tendsto_atTop.eventually (h.eventually_notMem K hK hKΩ hm)
  eventually_eq ψ D hψ hD hDΩ h0 hr hm hs :=
    hφ.tendsto_atTop.eventually (h.eventually_eq ψ D hψ hD hDΩ h0 hr hm hs)

/-- **Convergence can be tested on subsequences.** -/
theorem tendstoCurve_of_subseq (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    TendstoCurve α X Ω (Z ∘ φ ∘ ψ) (c ∘ φ ∘ ψ) (a ∘ φ ∘ ψ) m) : TendstoCurve α X Ω Z c a m := by
  have key {P : ℕ → Prop} (hP : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ n, P (φ n)) : ∀ᶠ n in atTop, P n := by
    by_contra hc
    obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
    obtain ⟨n, hn⟩ := hP φ hφ
    exact hφP n hn
  refine ⟨fun K hK hKΩ hm => key fun φ hφ => ?_,
    fun ψ D hψ hD hDΩ h0 hr hm hs => key fun φ hφ => ?_⟩
  · obtain ⟨ψ, -, hψ⟩ := h φ hφ
    obtain ⟨n, hn⟩ := (hψ.eventually_notMem K hK hKΩ hm).exists
    exact ⟨ψ n, hn⟩
  · obtain ⟨χ, -, hχ⟩ := h φ hφ
    obtain ⟨n, hn⟩ := (hχ.eventually_eq ψ D hψ hD hDΩ h0 hr hm hs).exists
    exact ⟨χ n, hn⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The support** of a curve with multiplicities is closed. -/
theorem IsWeightedCurve.isClosed (h : IsWeightedCurve X univ m) : IsClosed {x | m x ≠ 0} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p (hp : ¬m p ≠ 0) => ?_)
  obtain ⟨n, φ, k, h1, -, -, h2, h3⟩ := h p (mem_univ p)
  rw [not_not, h3, Finset.sum_eq_zero_iff] at hp
  have h4 : IsEmpty (Fin n) := ⟨fun j => (h1 j).1.ne' (hp j (Finset.mem_univ j))⟩
  filter_upwards [h2 univ univ_mem] with q hq hmq
  exact isEmptyElim (hq hmq).choose

section Translation

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem raise_raise (s t : ℝ) (p : ℝ × M) : raise s (raise t p) = raise (t + s) p :=
  Prod.ext (add_assoc _ _ _) rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- `continuous_raise` in every universe. -/
private theorem continuous_raise_aux : Continuous fun p : ℝ × ℝ × M => raise p.1 p.2 :=
  (continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd

omit [IsManifold (𝓡 3) ∞ M] in
/-- `contMDiff_raise` in every universe. -/
private theorem contMDiff_raise_aux (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise s : ℝ × M → ℝ × M) :=
  ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

omit [IsManifold (𝓡 3) ∞ M] in
/-- `pairDeriv_raise` in every universe. -/
private theorem pairDeriv_raise_aux (s : ℝ) (φ : ℂ → ℝ × M) (z : ℂ) :
    pairDeriv (fun z => raise s (φ z)) z = pairDeriv φ z :=
  funext fun h => Prod.ext (DFunLike.congr_fun (heightDeriv_shift (planeMap ∅ φ) s z) h) rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- `IsHolomorphicMap.raise` in every universe. -/
private theorem isHolomorphicMap_raise_aux {U : Set ℂ} {φ : ℂ → ℝ × M}
    (h : IsHolomorphicMap X U φ) (s : ℝ) : IsHolomorphicMap X U fun z => raise s (φ z) :=
  ⟨(contMDiff_raise_aux s).comp_contMDiffOn h.1, fun z hz v => by
    have h1 (v : ℂ) : curveDeriv (planeMap ∅ fun z => raise s (φ z)) z v =
        curveDeriv (planeMap ∅ φ) z v := congrFun (pairDeriv_raise_aux s φ z) v
    rw [h1, h1]
    exact h.2 z hz v⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Points near a compact set in the complement of a closed set, moved a little. -/
private theorem exists_forall_raise (hm : IsClosed {x | m x ≠ 0}) {K : Set (ℝ × M)}
    (hK : IsCompact K) {s : ℝ} (h : ∀ p ∈ K, m (raise s p) = 0) :
    ∃ δ > 0, ∀ t ∈ Icc (s - δ) (s + δ), ∀ p ∈ K, m (raise t p) = 0 := by
  have h1 : ∀ᶠ t in 𝓝 s, ∀ p ∈ K, ¬m (raise t p) ≠ 0 :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      continuous_raise_aux.continuousAt.eventually (hm.isOpen_compl.mem_nhds (not_not.2 (h p hp)))
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  exact ⟨δ, hδ, fun t ht p hp => not_not.1 (h2 (Real.closedBall_eq_Icc ▸ ht) p hp)⟩

/-- **Translations** that converge. -/
theorem TendstoCurve.add (hc : ∀ n, IsDiscCount (Z n) (c n)) (hm : IsClosed {x | m x ≠ 0})
    (h : TendstoCurve α X univ Z c a m) {s : ℝ} (hb : Tendsto b atTop (𝓝 s)) :
    TendstoCurve α X univ Z c (a + b) (m ∘ raise s) := by
  have key {K : Set (ℝ × M)} (hK : IsCompact K) (hmK : ∀ p ∈ K, m (raise s p) = 0) :
      ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (s - δ) (s + δ), ∀ p ∈ K, raise (a n + t) p ∉ Z n := by
    obtain ⟨δ, hδ, h1⟩ := exists_forall_raise hm hK hmK
    refine ⟨δ, hδ, (h.eventually_notMem ((fun q : ℝ × ℝ × M => raise q.1 q.2) ''
      Icc (s - δ) (s + δ) ×ˢ K) ((isCompact_Icc.prod hK).image continuous_raise_aux)
        (subset_univ _) ?_).mono fun n hn t ht p hp => ?_⟩
    · rintro - ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
      exact h1 t ht p hp
    · rw [add_comm, ← raise_raise]
      exact hn _ ⟨(t, p), ⟨ht, hp⟩, rfl⟩
  have hI {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, b n ∈ Icc (s - δ) (s + δ) :=
    hb.eventually (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨fun K hK _ hmK => ?_, fun φ D hφ hD _ h0 hr hm0 hs => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := key hK hmK
    filter_upwards [h1, hI hδ] with n hn hbn using hn _ hbn
  · -- the sphere stays away from the sets
    have hDK : IsCompact (D '' sphere 0 1) := (isCompact_sphere 0 1).image hD.continuous
    obtain ⟨δ, hδ, h1⟩ := key hDK (by
      rintro - ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      by_contra h2
      rw [(hm0 z (mem_closedBall_zero_iff.2 hz1.le)).1 h2, norm_zero] at hz1
      exact zero_ne_one hz1)
    have h2 := h.eventually_eq (fun z => raise s (φ z)) (fun z => raise s (D z))
      (isHolomorphicMap_raise_aux hφ s)
      ((contMDiff_raise_aux s).comp hD) (fun _ _ => mem_univ _) (congrArg _ h0) (fun U hU => by
        have h3 := (continuous_raise_aux.comp (Continuous.prodMk_right (-s))).tendsto
          (raise s (φ 0))
        have h5 : raise (-s) (raise s (φ 0)) = φ 0 := Prod.ext (add_neg_cancel_right _ _) rfl
        rw [Function.comp_apply, h5] at h3
        filter_upwards [h3.eventually (hr U hU)] with q hq
        have h6 : raise s (raise (-s) q) = q := Prod.ext (neg_add_cancel_right _ _) rfl
        simp only [Function.comp_apply, h6] at hq
        refine fun hq0 => ⟨(hq hq0).1, ?_⟩
        obtain ⟨z, hz, hzq⟩ := (hq hq0).2
        exact ⟨z, hz, by rw [hzq, h6]⟩) hm0 (by
        rw [intersectionSign, pairDeriv_raise_aux, pairDeriv_raise_aux]
        exact hs)
    filter_upwards [h1, h2, hI hδ] with n hn hn2 hbn
    have h3 := (hc n).eq_of_homotopy (fun q => raise (a n + (s + q.1 * (b n - s))) (D q.2)) (by
      have h4 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun q : ℝ × ℂ => D q.2 :=
        hD.comp contDiff_snd.contMDiff
      exact (h4.fst.add (ContDiff.contMDiff (by fun_prop))).prodMk h4.snd) fun t ht z hz =>
        hn _ ?_ _ ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h3
      refine h3.symm.trans (Eq.trans ?_ (hn2.trans ?_))
      · exact congrArg (c n) (funext fun z => by rw [raise_raise, add_comm])
      · rw [intersectionSign, pairDeriv_raise_aux, pairDeriv_raise_aux]
        rfl
    · have h4 := (convex_Icc (s - δ) (s + δ)).add_smul_sub_mem
        (x := s) ⟨by linarith, by linarith⟩ hbn ht
      simpa using h4

end Translation

end EmbeddedContact
