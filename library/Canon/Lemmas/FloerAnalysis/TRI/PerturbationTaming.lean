/-
Small perturbations of a family of nearly symmetric structures are nearly symmetric.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Small perturbations of a family of nearly symmetric structures

Let `Jt a z` be almost complex structures on `Sym^d(S)`, smooth in a parameter `a` and in `z ∈ D`,
equal to the nearly symmetric family `Jt 0 z` on `V` and for `z` off a compact subset of `D`.
For small `a` they are nearly symmetric, as taming is an open condition.

## Main result

* `FloerAnalysis.eventually_isNearlySymmetricPathFor_family`
-/

open Bundle Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A]
  [NormedSpace ℝ A]

/-- A smooth family of almost complex structures that agrees with a nearly symmetric one on `V`
and off a compact set of points consists of nearly symmetric structures near the parameter of
the latter. -/
theorem eventually_isNearlySymmetricPathFor_family [CompactSpace S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (x : S) (v w : ℂ),
      g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {D K : Set P} (hK : IsCompact K) (hKD : K ⊆ D) {U : Set A} (hU : IsOpen U) {a₀ : A}
    (ha₀ : a₀ ∈ U)
    {Jt : A → P → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hsq : ∀ a ∈ U, ∀ z ∈ D, ∀ (x : SymmetricProductSpace S d)
      (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), Jt a z x (Jt a z x v) = -v)
    (hsmooth : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : A × (P × (Fin d → ℂ)) => coefficients (fun _ => Jt b.1 b.2.1) x₀ (0, b.2.2))
      (U ×ˢ (D ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (h₀ : ∀ z ∈ D, IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g fun _ => Jt a₀ z)
    (hfix : ∀ a z x, z ∉ K ∨ x ∈ V → Jt a z x = Jt a₀ z x) :
    ∀ᶠ a in 𝓝 a₀, ∀ z ∈ D, IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g fun _ => Jt a z := by
  -- the family is smooth on the tangent bundle
  have hfam := Scaling.contMDiffOn_of_coefficients_param (P := A × P) (s := U ×ˢ D)
    (J := fun l : A × P => Jt l.1 l.2) fun x₀ =>
      ((hsmooth x₀).comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        fun b hb => ⟨hb.1.1, hb.1.2, hb.2⟩).congr fun b _ => rfl
  let Λ := {l : A × P // l ∈ U ×ˢ K}
  have hJc : Continuous fun b : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨b.2.1, Jt b.1.1.1 b.1.1.2 b.2.1 b.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    hfam.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun b => ⟨⟨b.1.2.1, hKD b.1.2.2⟩, mem_univ _⟩
  have hJV : ∀ (l : Λ), ∀ x ∈ V, ∀ v : Fin d → ℂ, Jt l.1.1 l.1.2 x v = Complex.I • v :=
    fun l x hx v => by
      rw [hfix l.1.1 l.1.2 x (Or.inr hx)]
      exact (h₀ _ (hKD l.2.2)).2.1 0 (left_mem_Icc.2 zero_le_one) x hx v
  -- taming is open in the parameters
  have hloc : ∀ z ∈ K, ∀ᶠ l : A × P in 𝓝 (a₀, z), l.1 ∈ U → l.2 ∈ K →
      ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p w =
          Jt l.1 l.2 (SymmetricProductSpace.mk p)
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
    intro z hz
    obtain ⟨C, -, hC⟩ := exists_forall_sum_sq_le_taming g hV hdiag hg
      (J := fun l : Λ => Jt l.1.1 l.1.2) hJc hJV (l₀ := ⟨(a₀, z), ha₀, hz⟩)
      fun p hp v w hv => (h₀ z (hKD hz)).2.2 0 (left_mem_Icc.2 zero_le_one) p hp v w hv
    obtain ⟨N, hN, hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hC
    filter_upwards [hN] with l hl hlU hlK p hp v w hv hvw
    obtain ⟨h0, hle⟩ := hsub (a := ⟨l, hlU, hlK⟩) hl p (not_not.1 fun h => hp (hdiag ⟨p, h, rfl⟩))
      v w hvw
    refine h0.lt_of_ne fun heq => ?_
    rw [← heq, mul_zero] at hle
    have hpos := sum_inner_self_pos g p hv
    have hnn : 0 ≤ ∑ k, g.inner (p k) (w k) (w k) := by
      rcases eq_or_ne w 0 with rfl | hw
      · exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
      · exact (sum_inner_self_pos g p hw).le
    rw [Finset.sum_add_distrib] at hle
    linarith
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun (a : A) (z : P) => a ∈ U → z ∈ K →
      ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p w =
          Jt a z (SymmetricProductSpace.mk p)
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) hloc,
    hU.mem_nhds ha₀] with a ha haU z hz
  by_cases hzK : z ∈ K
  · refine ⟨⟨fun s _ x v => hsq a haU z hz x v, ?_⟩, fun s _ x hx v => ?_,
      fun s _ p hp => ha z hzK haU hzK p hp⟩
    · exact hfam.comp ((contMDiff_const (c := (a, z))).prodMk contMDiff_snd).contMDiffOn
        fun b _ => ⟨⟨haU, hz⟩, mem_univ _⟩
    · show Jt a z x v = Complex.I • v
      rw [hfix a z x (Or.inr hx)]
      exact (h₀ z hz).2.1 0 (left_mem_Icc.2 zero_le_one) x hx v
  · have h : (fun _ : ℝ => Jt a z) = fun _ => Jt a₀ z := by
      funext _ x
      exact hfix a z x (Or.inl hzK)
    rw [h]
    exact h₀ z hz

end FloerAnalysis
