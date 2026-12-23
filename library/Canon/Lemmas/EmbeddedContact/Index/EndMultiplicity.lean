/-
The multiplicities of the ends of a surface are topological.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Multiplicities of ends

A punctured surface follows a closed orbit several times near a puncture.  This number does not
depend on the complex structure of the surface nor on the parametrisation of the orbit.

## Main result

* `EmbeddedContact.Parametrisation.IsEnd.eq_of_homeomorph`
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction (HasOrder exists_hasOrder)

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [NormalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o o' : Manifold.Orientation (𝓡 3) M}


/-- A function that turns once along a closed orbit. -/
theorem exists_hasWinding_one {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) :
    ∃ q : C(M, ℂ), Ends.HasWinding (fun t => q (γ t)) T 1 := by
  obtain ⟨hT, hγ1, hp, hi⟩ := hγ
  have : Fact (0 < T) := ⟨hT⟩
  have hl (t : ℝ) : hp.lift (t : AddCircle T) = γ t := rfl
  have h1 : IsClosedEmbedding (hp.lift : AddCircle T → M) := by
    refine Continuous.isClosedEmbedding (continuous_quot_lift _ hγ1.1.continuous) fun x y h => ?_
    have h2 (x : AddCircle T) : hp.lift x = γ (AddCircle.equivIco T 0 x) := by
      rw [← hl, AddCircle.coe_equivIco]
    rw [h2, h2] at h
    have h3 (x : AddCircle T) : (AddCircle.equivIco T 0 x : ℝ) ∈ Ico 0 T := by
      simpa using (AddCircle.equivIco T 0 x).2
    exact (AddCircle.equivIco T 0).injective (Subtype.ext (hi (h3 x) (h3 y) h))
  obtain ⟨q, hq⟩ := ContinuousMap.exists_extension h1 (fourier 1 : C(AddCircle T, ℂ))
  have h2 (t : ℝ) : q (γ t) = Complex.exp (2 * Real.pi * (t / T : ℝ) * Complex.I) := by
    refine (DFunLike.congr_fun hq (t : AddCircle T)).trans ?_
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  refine ⟨q, fun t => (h2 t).trans_ne (Complex.exp_ne_zero _), fun t => t / T, by fun_prop,
    fun t => ?_, ?_⟩
  · have h3 : (2 * Real.pi * (t / T : ℝ) * Complex.I : ℂ) =
        ((2 * Real.pi * (t / T) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only
    rw [h2, h3, Complex.norm_exp_ofReal_mul_I]
    simp
  · simp [hT.ne']

namespace Parametrisation

variable {u v : Parametrisation M} {p : u.Domain} {σ σ' : ℤˣ} {C : Set M} {k k' : ℕ}

/-- The multiplicities of the ends of two surfaces with the same points. -/
private theorem IsEnd.dvd_of_homeomorph (hα : IsContactForm o α) (hα' : IsContactForm o' α')
    (φ : u.Domain ≃ₜ v.Domain) (hu : ∀ᶠ z in 𝓝[≠] p, ContinuousAt u.map z)
    (hv : ∀ᶠ z in 𝓝[≠] (φ p), ContinuousAt v.map z) (hφ : ∀ᶠ z in 𝓝[≠] p, v.map (φ z) = u.map z)
    (h : u.IsEnd α p σ C k) (h' : v.IsEnd α' (φ p) σ' C k') : k ∣ k' := by
  obtain ⟨-, γ, T, -, hγ, hC, -⟩ := id h
  obtain ⟨-, γ', T', -, hγ', hC', -⟩ := id h'
  obtain ⟨q, hq⟩ := exists_hasWinding_one hγ'
  have hγc : Continuous γ := hγ.2.1.1.continuous
  have h0 (y : M) (hy : y ∈ C) : q y ≠ 0 := by
    obtain ⟨t, rfl⟩ := hC' ▸ hy
    exact hq.1 t
  obtain ⟨d, hd⟩ := Ends.exists_hasWinding (f := fun t => q (γ t)) (T := T) (by fun_prop)
    (fun t => h0 _ (hC ▸ mem_range_self t)) (by simpa using congrArg q (hγ.2.2.1 0))
  have hp : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ p p), ζ ∈ (chartAt ℂ p).target :=
    nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  have hp' : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ (φ p) (φ p)), ζ ∈ (chartAt ℂ (φ p)).target :=
    nhdsWithin_le_nhds ((chartAt ℂ (φ p)).open_target.mem_nhds (mem_chart_target ℂ (φ p)))
  -- the function on the first surface
  have hK : ∀ᶠ z in 𝓝[≠] p, ContinuousAt (fun z => q (u.map z).2) z ∧ q (u.map z).2 ≠ 0 := by
    have h1 : {y | q y ≠ 0} ∈ 𝓝ˢ C := mem_nhdsSet_iff_forall.2 fun y hy =>
      q.continuous.continuousAt.eventually_ne (h0 y hy)
    filter_upwards [hu, (IsEnd.tendsToEnd hα h).near h1] with z h2 h3
    exact ⟨q.continuous.continuousAt.comp (f := fun z => (u.map z).2) h2.snd,
      h3 0 ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨m, hm⟩ := exists_hasOrder (G := fun ζ => q (u.map ((chartAt ℂ p).symm ζ)).2)
    (a := chartAt ℂ p p) (by
      filter_upwards [(tendsto_chartAt_symm p).eventually hK, hp] with ζ h1 h2
      exact ⟨h1.1.comp (f := (chartAt ℂ p).symm) ((chartAt ℂ p).continuousAt_symm h2), h1.2⟩)
  have h1 := IsEnd.order_eq hα h (fun y _ => q.continuous.continuousAt) hγ hC hd
    (hK.mono fun z h => ⟨h.1, rfl⟩) hm
  -- the change of coordinates
  have hφs : Tendsto (fun ζ => φ.symm ((chartAt ℂ (φ p)).symm ζ)) (𝓝[≠] (chartAt ℂ (φ p) (φ p)))
      (𝓝[≠] p) := by
    refine Tendsto.comp ?_ (tendsto_chartAt_symm (φ p))
    exact (φ.symm.map_punctured_nhds_eq (φ p)).le.trans_eq (by rw [φ.symm_apply_apply])
  have hps : ∀ᶠ z in 𝓝[≠] p, z ∈ (chartAt ℂ p).source :=
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  let g (ζ : ℂ) : u.Domain := φ.symm ((chartAt ℂ (φ p)).symm ζ)
  let f (ζ : ℂ) : ℂ := chartAt ℂ p (g ζ)
  obtain ⟨l, hl⟩ := exists_hasOrder (G := fun ζ => f ζ - chartAt ℂ p p) (a := chartAt ℂ (φ p) (φ p))
    (by
      filter_upwards [hφs.eventually (hps.and self_mem_nhdsWithin), hp'] with ζ h2 h3
      refine ⟨(((chartAt ℂ p).continuousAt h2.1).comp (f := g) (φ.symm.continuous.continuousAt.comp
        ((chartAt ℂ (φ p)).continuousAt_symm h3))).sub continuousAt_const,
          sub_ne_zero.2 fun h => h2.2 ?_⟩
      exact (chartAt ℂ p).injOn h2.1 (mem_chart_source ℂ p) h)
  have h2 := (hm.comp hl (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.comp
    (hφs.mono_right nhdsWithin_le_nhds))).congr
      (F := fun ζ => q (v.map ((chartAt ℂ (φ p)).symm ζ)).2) (by
        filter_upwards [hφs.eventually (hps.and hφ)] with ζ h2
        rw [φ.apply_symm_apply] at h2
        simp only [f, g, (chartAt ℂ p).left_inv h2.1, h2.2])
  have h3 := IsEnd.order_eq hα' h' (fun y _ => q.continuous.continuousAt) hγ' hC' hq
    (K := fun z => q (v.map z).2) (hv.mono fun z hz =>
      ⟨q.continuous.continuousAt.comp (f := fun z => (v.map z).2) hz.snd, rfl⟩) h2
  have h4 : (k : ℤ) ∣ k' := ⟨σ' * σ * d * l, by
    rw [h1] at h3
    linear_combination -(k' : ℤ) * Int.units_coe_mul_self σ' + σ' * h3⟩
  exact_mod_cast h4

/-- **The multiplicities of the ends** of a surface are topological. -/
theorem IsEnd.eq_of_homeomorph (hα : IsContactForm o α) (hα' : IsContactForm o' α')
    (φ : u.Domain ≃ₜ v.Domain) (hu : ∀ᶠ z in 𝓝[≠] p, ContinuousAt u.map z)
    (hv : ∀ᶠ z in 𝓝[≠] (φ p), ContinuousAt v.map z) (hφ : ∀ᶠ z in 𝓝[≠] p, v.map (φ z) = u.map z)
    (h : u.IsEnd α p σ C k) (h' : v.IsEnd α' (φ p) σ' C k') : k = k' := by
  refine Nat.dvd_antisymm (dvd_of_homeomorph hα hα' φ hu hv hφ h h')
    (dvd_of_homeomorph hα' hα φ.symm hv (by simpa) ?_ h' (by simpa))
  rw [← φ.map_punctured_nhds_eq, eventually_map]
  simpa using hφ.mono fun _ => Eq.symm

end Parametrisation

end EmbeddedContact
