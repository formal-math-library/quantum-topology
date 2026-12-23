/-
Maps into the set of a family of bands, read in the strips.
-/
import Canon.Lemmas.Skein.BandTransition
import Canon.Bridge.Proofs.GilmerMasbaum.FlatValues

/-!
# Maps into the set swept out by bands, read in the strips

Near a point that it sends to a core, a smooth map of the plane into the set of a family of bands
factors smoothly through one strip.  So where two families of bands have the same set and the same
cores, a field transverse to the one along the cores is transverse to the other.

## Main results

* `Export.exists_local_strip`: the local factorisation.
* `Export.transverseAt_of_eventually_mem`: the transfer of transversality at a point of a core.
-/

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open Canon.Skein.BoxAlgebra (coreSet)
open Skein.OtherBridge (coreVel coreWidth)

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {b₀ : Fin n → ℝ × ℝ → M}

omit [IsManifold I ∞ M] in
/-- Near a point of one band the set of the family is that band. -/
theorem eventually_mem_band (hb : Skein.IsBandFamily I b₀) {j : Fin n} {p : ℝ × ℝ}
    (hp : |p.2| ≤ 1) :
    ∀ᶠ x in 𝓝 (b₀ j p), x ∈ Skein.bandSet b₀ → x ∈ Skein.band b₀ j := by
  have hne : ∀ k, k ≠ j → ∀ᶠ x in 𝓝 (b₀ j p), x ∉ Skein.band b₀ k := fun k hk => by
    refine (hb.isCompact_band k).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨⟨s, t⟩, ⟨-, ht⟩, h⟩
    exact hk (hb.2.2.2.1 k j s t p.1 p.2 (abs_le.2 ht) hp h).1
  have hall : ∀ᶠ x in 𝓝 (b₀ j p), ∀ k, k ≠ j → x ∉ Skein.band b₀ k :=
    eventually_all.2 fun k => by
      by_cases hk : k = j
      · exact .of_forall fun x h => absurd hk h
      · filter_upwards [hne k hk] with x hx using fun _ => hx
  filter_upwards [hall] with x hx
  rintro ⟨k, s, t, ht, rfl⟩
  by_cases hk : k = j
  · exact hk ▸ ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
  · exact absurd ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩ (hx k hk)

/-- **Maps into the bands factor through a strip.**  Near a point sent to `b₀ j (u, 0)`, a
smooth map of the plane into the set of the bands is `b₀ j` after a smooth map of the plane. -/
theorem exists_local_strip (hb : Skein.IsBandFamily I b₀) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {p : ℝ × ℝ} {j : Fin n} {u : ℝ} (h0 : f p = b₀ j (u, 0))
    (hmem : ∀ᶠ q in 𝓝 p, f q ∈ Skein.bandSet b₀) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ θ p ∧ θ p = (u, 0) ∧
      ∀ᶠ q in 𝓝 p, |(θ q).2| ≤ 1 ∧ b₀ j (θ q) = f q := by
  obtain ⟨θ, hθ, hθ0, N, hN, hθN⟩ :=
    Skein.exists_contDiffAt_transition hf (hb.1 j) h0 (hb.2.2.1 j u 0 (by simp))
  obtain ⟨V, hV, hVN⟩ := hb.exists_nhds_forall_exists j (p₀ := (u, 0)) (by simp) hN
  refine ⟨θ, hθ, hθ0, ?_⟩
  have hev : ∀ᶠ x in 𝓝 (f p), x ∈ V ∧ (x ∈ Skein.bandSet b₀ → x ∈ Skein.band b₀ j) :=
    h0 ▸ (eventually_mem_set.2 hV).and (eventually_mem_band hb (by simp))
  filter_upwards [hmem, hf.continuous.continuousAt.eventually hev] with q hq hqV
  obtain ⟨w, hw, hw1, hwf⟩ := hVN _ hqV.1 (hqV.2 hq)
  rw [hθN q w hw hwf]
  exact ⟨hw1, hwf⟩

/-- **Transversality passes between bands of one set.**  Let the band `b i` near a point of its
core be in the set of the bands `b₀`, with its core in their cores.  Then a field that is smooth
along the cores of `b₀` and nowhere in their planes is smooth along that core near the point and
not in its plane there. -/
theorem transverseAt_of_eventually_mem (hb : Skein.IsBandFamily I b)
    (hb₀ : Skein.IsBandFamily I b₀) {W : M → E}
    (hsm : ∀ j, ContMDiff 𝓘(ℝ) I.tangent ∞
      fun t => (⟨b₀ j (t, 0), W (b₀ j (t, 0))⟩ : TangentBundle I M))
    (hind : ∀ j t, LinearIndependent ℝ
      ![coreVel (I := I) b₀ j t, coreWidth (I := I) b₀ j t, W (b₀ j (t, 0))])
    {i : Fin m} {s : ℝ} (hmem : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), b i q ∈ Skein.bandSet b₀)
    (hcore : ∀ᶠ r in 𝓝 s, b i (r, 0) ∈ coreSet b₀) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t => (⟨b i (t, 0), W (b i (t, 0))⟩ : TangentBundle I M)) s ∧
      LinearIndependent ℝ
        ![coreVel (I := I) b i s, coreWidth (I := I) b i s, W (b i (s, 0))] := by
  obtain ⟨j, u, hu⟩ := hcore.self_of_nhds
  obtain ⟨θ, hθ, hθ0, hev⟩ := exists_local_strip hb₀ (hb.1 i) hu.symm hmem
  let σ : ℝ → ℝ := fun r => (θ (r, 0)).1
  have hθl : ContDiffAt ℝ ∞ (fun r : ℝ => θ (r, 0)) s :=
    hθ.comp s (f := fun r : ℝ => ((r, 0) : ℝ × ℝ)) (by fun_prop)
  have hzero : ∀ᶠ r in 𝓝 s, (θ (r, 0)).2 = 0 ∧ b i (r, 0) = b₀ j (σ r, 0) := by
    filter_upwards [(Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually hev, hcore]
      with r hr hc
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨k, v, hv⟩ := hc
    obtain ⟨-, h3, -⟩ := hb₀.2.2.2.1 j k (θ (r, 0)).1 (θ (r, 0)).2 v 0 h1 (by simp)
      (h2.trans hv.symm)
    exact ⟨h3, by rw [← h2]; exact congrArg (b₀ j) (Prod.ext rfl h3)⟩
  constructor
  · refine (((hsm j).contMDiffAt).comp s
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.comp s hθl) :
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ σ s)).congr_of_eventuallyEq ?_
    filter_upwards [hzero] with r hr
    simp only [Function.comp_apply]
    rw [hr.2]
  · set D := fderiv ℝ θ (s, 0)
    have hdθ : DifferentiableAt ℝ θ (s, 0) := hθ.differentiableAt (by simp)
    have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) v : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (b₀ j) (u, 0) (D v) := fun v => by
      have h1 : b i =ᶠ[𝓝 (s, (0 : ℝ))] b₀ j ∘ θ := hev.mono fun q hq => hq.2.symm
      have h2 := (((hb₀.1 j).mdifferentiableAt (x := θ (s, 0)) (by simp)).hasMFDerivAt.comp
        (s, (0 : ℝ)) hdθ.hasFDerivAt.hasMFDerivAt).mfderiv
      exact (DFunLike.congr_fun h1.mfderiv_eq v).trans ((DFunLike.congr_fun h2 v).trans (by
        rw [hθ0]; rfl))
    have hlin : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) v : E) =
        (D v).1 • coreVel (I := I) b₀ j u + (D v).2 • coreWidth (I := I) b₀ j u := fun v => by
      rw [hd v]
      have e : D v = (D v).1 • ((1 : ℝ), (0 : ℝ)) + (D v).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [e]
      exact ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b₀ j) (u, 0)).map_add _ _).trans
        (congrArg₂ (· + ·) ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b₀ j) (u, 0)).map_smul _ _)
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b₀ j) (u, 0)).map_smul _ _))
    have hD : Injective D := fun v w hvw => hb.2.2.1 i s 0 (by simp)
      ((hd v).trans ((congrArg _ hvw).trans (hd w).symm))
    have hD2 : (D (1, 0)).2 = 0 := by
      have h := (hasFDerivAt_snd.comp (s, (0 : ℝ)) hdθ.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
      exact h.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (hzero.mono fun r hr => hr.1))
    have hd1 : (D (1, 0)).1 ≠ 0 := fun h => by
      have := hD (a₁ := (1, 0)) (a₂ := 0) (by rw [map_zero]; exact Prod.ext h hD2)
      simp at this
    have hd2 : (D (0, 1)).2 ≠ 0 := fun h => by
      have := hD (a₁ := (0, 1)) (a₂ := ((D (0, 1)).1 / (D (1, 0)).1) • (1, 0)) (by
        rw [map_smul]
        exact Prod.ext (by simp [div_mul_cancel₀ _ hd1]) (by simp [hD2, h]))
      simpa using congrArg Prod.snd this
    rw [show W (b i (s, 0)) = W (b₀ j (u, 0)) from congrArg W hu.symm,
      show coreVel (I := I) b i s = _ from hlin (1, 0),
      show coreWidth (I := I) b i s = _ from hlin (0, 1), hD2, zero_smul, add_zero]
    refine Fintype.linearIndependent_iff.2 fun g hg k => ?_
    have h := Fintype.linearIndependent_iff.1 (hind j u)
      ![g 0 * (D (1, 0)).1 + g 1 * (D (0, 1)).1, g 1 * (D (0, 1)).2, g 2] (by
        refine Eq.trans ?_ hg
        simp [Fin.sum_univ_three, add_smul, mul_smul, smul_add]
        module)
    have h1 : g 1 = 0 := (mul_eq_zero.1 (h 1)).resolve_right hd2
    have h0 : g 0 = 0 := (mul_eq_zero.1 (by simpa [h1] using h 0)).resolve_right hd1
    fin_cases k
    exacts [h0, h1, h 2]

end Export

end
