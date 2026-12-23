import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Parametrized
import Canon.CobordismProgram.Submanifolds.Proofs.LocalFamily

/-!
# Families of submanifolds parametrised by a compact space

Let a compact space be mapped injectively to a vector space, continuously in a parameter, with
continuous values.  Over an open set of points and parameters the images form a continuous family
of submanifolds when the maps are immersions in charts, smooth along the fibres, for the points
that go there.  The compact space may be a manifold with boundary if the boundary stays outside.

## Main definitions

* `CobordismProgram.Topological.HasChartAt`

## Main results

* `CobordismProgram.Topological.isFamilyOn_of_compact`
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open CobordismSingularities.Collar (isFibrewiseSubmanifold_of_graph)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K Q : Type*} [TopologicalSpace K] [TopologicalSpace Q]
  {φ : K × Q → E} {y : K × Q → D.Value} {v : Q → Member D} {W : Set (E × Q)} {d : ℕ}

/-- Around the point `k` the space `K` has a chart to the vector space `F` in which the maps `φ`
are smooth along fibres, at `q` with injective derivative and with admissible value. -/
def HasChartAt (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : K × Q → E)
    (y : K × Q → D.Value) (k : K) (q : Q) : Prop :=
  ∃ (U : Set F) (c : F → K) (u : F), IsOpen U ∧ u ∈ U ∧ c u = k ∧ (∀ U' ∈ 𝓝 u, c '' U' ∈ 𝓝 k) ∧
    IsSmoothAlongFibres (fun z : F × Q ↦ φ (c z.1, z.2)) (U ×ˢ univ) ∧
    Function.Injective (fibreDeriv (fun z : F × Q ↦ φ (c z.1, z.2)) (u, q)) ∧
    D.IsAdmissible (fibreDeriv (fun z : F × Q ↦ φ (c z.1, z.2)) (u, q)).range (y (k, q))

variable [CompactSpace K]

omit [NormedSpace ℝ E] in
/-- What holds near the points of a compact space over `p` holds over all points near `p`. -/
theorem eventually_of_compact (hφ : Continuous φ) {p : E × Q} {R : K → Q → Prop}
    (h : ∀ k, φ (k, p.2) = p.1 → ∀ᶠ z in 𝓝 (k, p.2), R z.1 z.2) :
    ∀ᶠ p' in 𝓝 p, ∀ k, φ (k, p'.2) = p'.1 → R k p'.2 := by
  have := (isCompact_univ (X := K)).eventually_forall_of_forall_eventually (x₀ := p)
    (P := fun p' k ↦ φ (k, p'.2) = p'.1 → R k p'.2) fun k _ ↦ by
      have hm : Continuous fun z : (E × Q) × K ↦ (z.2, z.1.2) := by fun_prop
      by_cases hk : φ (k, p.2) = p.1
      · exact (hm.continuousAt.eventually (h k hk)).mono fun z hz _ ↦ hz
      · exact eventually_of_mem ((isOpen_ne_fun (hφ.comp hm)
          (continuous_fst.comp continuous_fst)).mem_nhds hk) fun z hz h ↦ absurd h hz
  simpa using this

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Injective images of a compact space form a family** where there are charts. -/
theorem isFamilyOn_of_compact (hF : Module.finrank ℝ F = d) (hφ : Continuous φ) (hy : Continuous y)
    (hinj : ∀ q, Function.Injective fun k ↦ φ (k, q)) (hW : IsOpen W)
    (hv : ∀ k q, v q (φ (k, q)) = some (y (k, q)))
    (hv' : ∀ p ∈ W, p ∈ familyGraph v → ∃ k, φ (k, p.2) = p.1)
    (hc : ∀ k q, (φ (k, q), q) ∈ W → HasChartAt F φ y k q) : IsFamilyOn D d W v := by
  have hgr : ∀ k q, (φ (k, q), q) ∈ familyGraph v := fun k q ↦ by
    simp [familyGraph, carrier, hv]
  have hval : ∀ (p : familyGraph v) (k : K), φ (k, p.1.2) = p.1.1 →
      fieldValue v p = y (k, p.1.2) := fun p k hk ↦
    Option.some_injective _ ((some_fieldValue v p).trans (hk ▸ hv k p.1.2))
  have hpar : ∀ k q, (φ (k, q), q) ∈ W → ∃ (f : F × Q → E) (O : Set (F × Q)) (u : F),
      f (u, q) = φ (k, q) ∧ D.IsAdmissible (fibreDeriv f (u, q)).range (y (k, q)) ∧
        IsParametrization (familyGraph v ∩ W) f O (u, q) := by
    intro k q hkq
    obtain ⟨U, c, u, hU, hu, rfl, hcU, hs, hd, ha⟩ := hc k q hkq
    have hcont : ContinuousOn (fun z : F × Q ↦ (φ (c z.1, z.2), z.2)) (U ×ˢ univ) :=
      ((continuousMultilinearCurryFin0 ℝ F E).continuous.comp_continuousOn (hs.2 0)).prodMk
        continuous_snd.continuousOn
    refine ⟨fun z ↦ φ (c z.1, z.2), U ×ˢ univ ∩ (fun z : F × Q ↦ (φ (c z.1, z.2), z.2)) ⁻¹' W, u,
      rfl, ha, hcont.isOpen_inter_preimage (hU.prod isOpen_univ) hW, ⟨⟨hu, trivial⟩, hkq⟩,
      ⟨fun z hz ↦ hs.1 z hz.1, fun j ↦ (hs.2 j).mono inter_subset_left⟩, hd,
      fun z hz ↦ ⟨hgr _ _, hz.2⟩, fun O' hO' ↦ ?_⟩
    obtain ⟨U', hU', V', hV', hUV⟩ := mem_nhds_prod_iff.1 hO'
    have h₁ := eventually_of_compact hφ (p := (φ (c u, q), q)) (R := fun k _ ↦ k ∈ c '' U')
      fun k hk ↦ by
        obtain rfl := hinj q hk
        exact continuous_fst.continuousAt.eventually (hcU U' hU')
    filter_upwards [h₁, continuous_snd.continuousAt.eventually hV'] with p hp hpV hpS
    obtain ⟨k, hk⟩ := hv' p hpS.2 hpS.1
    obtain ⟨u', hu', rfl⟩ := hp k hk
    exact ⟨(u', p.2), hUV ⟨hu', hpV⟩, Prod.ext hk rfl⟩
  refine ⟨isFibrewiseSubmanifold_of_graph fun p hp ↦ ?_, fun p hp hpW ↦ ?_, ?_, fun p hpW ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hv' p hp.2 hp.1
    obtain ⟨f, O, u, hu, -, h⟩ := hpar k p.2 (by rw [hk]; exact hp.2)
    have := (h.hasSectionAt hF).1
    rwa [hu, hk] at this
  · by_contra hpv
    have h := eventually_of_compact hφ (p := p) (R := fun _ _ ↦ False) fun k hk ↦
      absurd (hk ▸ hgr k p.2 : (p.1, p.2) ∈ familyGraph v) hpv
    obtain ⟨p', hp', hp'S⟩ := (mem_closure_iff_frequently.1 hp).and_eventually h |>.exists
    obtain ⟨k, hk⟩ := hv' p' hp'.2 hp'.1
    exact hp'S k hk
  · refine continuous_iff_continuousAt.2 fun p V hV ↦ ?_
    have h := eventually_of_compact hφ (p := p.1) (R := fun k q ↦ y (k, q) ∈ V) fun k hk ↦
      hy.continuousAt.eventually_mem (by rwa [← hval ⟨p.1, p.2.1⟩ k hk])
    refine mem_map.2 ((continuous_subtype_val.continuousAt.eventually h).mono fun p' hp' ↦ ?_)
    obtain ⟨k, hk⟩ := hv' p'.1 p'.2.2 p'.2.1
    exact mem_of_eq_of_mem (hval ⟨p'.1, p'.2.1⟩ k hk) (hp' k hk)
  · obtain ⟨k, hk⟩ := hv' p.1 hpW p.2
    obtain ⟨f, O, u, hu, ha, h⟩ := hpar k p.1.2 (by rw [hk]; exact hpW)
    have ht := (h.hasSectionAt hF).2
    have hW' : {e | (e, p.1.2) ∈ W} ∈ 𝓝 p.1.1 :=
      (hW.preimage (Continuous.prodMk_left p.1.2)).mem_nhds hpW
    rw [hu, hk, show {e | (e, p.1.2) ∈ familyGraph v ∩ W} = carrier (v p.1.2) ∩ {e | (e, p.1.2) ∈ W}
      from rfl, tangentConeAt_inter_nhds hW'] at ht
    rw [hval p k hk, tangentSpan, ht]
    exact ha

end CobordismProgram.Topological
