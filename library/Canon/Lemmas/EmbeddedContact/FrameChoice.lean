/-
The relative invariants depend on the trivialisation near the orbits only.
-/
import Canon.Lemmas.EmbeddedContact.FrameIndex
import Canon.Lemmas.EmbeddedContact.Intersection.Exists

/-!
# The trivialisation near the orbits

The relative first Chern number, the relative intersection number and the Conley–Zehnder indices
stay the same when the field that gives the trivialisation is changed away from the orbits.  So two
fields for disjoint sets of orbits can be joined to one field for all of them.

## Main results

* `EmbeddedContact.HasRelativeChernNumber.congr_frame`,
  `EmbeddedContact.HasRelativeIntersection.congr_frame`,
  `EmbeddedContact.HasOrbitIndex.congr_frame`: the invariants in another field.
* `EmbeddedContact.exists_joined_field`: two fields are joined.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- Outside a compact set of the punctured surface the points lie near the orbits at the ends. -/
theorem Parametrisation.exists_isCompact_mem [T2Space M] [CompactSpace u.Domain] {V : Set M}
    (h : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m ∧ V ∈ 𝓝ˢ C) :
    ∃ K ⊆ u.interior, IsCompact K ∧ ∀ z ∈ u.interior \ K, (u.map z).2 ∈ V := by
  have h1 : ∀ p ∈ u.punctures, ∃ O : Set u.Domain, IsOpen O ∧ p ∈ O ∧
      ∀ z ∈ O, z ≠ p → (u.map z).2 ∈ V := fun p hpu => by
    obtain ⟨σ, C, m, he, hV⟩ := h p hpu
    obtain ⟨W, hWo, hCW, hWV⟩ := mem_nhdsSet_iff_exists.1 hV
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 ((he.eventually_mem hWo hCW).mono
      fun z hz hzp => hWV (hz hzp))
    exact ⟨O, hOo, hpO, hO⟩
  choose! O hO hpO hOV using h1
  refine ⟨(⋃ p ∈ u.punctures, O p)ᶜ, fun z hz hzp => hz (mem_biUnion hzp (hpO z hzp)),
    (isOpen_biUnion hO).isClosed_compl.isCompact, fun z hz => ?_⟩
  obtain ⟨p, hpu, hzO⟩ := mem_iUnion₂.1 (not_not.1 hz.2)
  exact hOV p hpu z hzO fun e => hz.1 (e ▸ hpu)

/-- The relative first Chern number only depends on the trivialisation near the orbits at the
ends. -/
theorem HasRelativeChernNumber.congr_frame [T2Space M] {c : ℤ} (h : HasRelativeChernNumber α ψ u c)
    (h' : IsFramedSurface α ψ' u) (he : ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m →
      ∀ᶠ x in 𝓝ˢ C, ψ' x = ψ x) : HasRelativeChernNumber α ψ' u c := by
  obtain ⟨hu, s, K, hK, hKu, hs, hα, hψ, hZ⟩ := h
  have := hu.2.1
  obtain ⟨L, hLu, hL, hLψ⟩ := Parametrisation.exists_isCompact_mem (u := u)
    (V := {x | ψ' x = ψ x}) fun p hp => by
      obtain ⟨σ, C, m, h, -⟩ := hu.2.2.2.2 p hp
      exact ⟨σ, C, m, h, he p hp σ C m h⟩
  exact ⟨h', s, K ∪ L, hK.union hL, union_subset hKu hLu, hs, hα, fun z hz =>
    (hψ z ⟨hz.1, fun h => hz.2 (.inl h)⟩).trans (hLψ z ⟨hz.1, fun h => hz.2 (.inr h)⟩).symm, hZ⟩

/-- The relative intersection number only depends on the trivialisation over the orbits at the
ends. -/
theorem HasRelativeIntersection.congr_frame [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {q : ℤ} (h : HasRelativeIntersection α ψ u v q)
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (hu' : IsFramedSurface α ψ' u) (hv' : IsFramedSurface α ψ' v)
    (he : ∀ p ∈ v.punctures, ∀ σ C m, v.IsEnd α p σ C m → ∀ x ∈ C, ψ' x = ψ x) :
    HasRelativeIntersection α ψ' u v q := by
  obtain ⟨hu, hv, P, hP, hP0, hP1, hq⟩ := h
  obtain ⟨P', hP', hP0', -, hP1'⟩ := exists_flow hψ'
  obtain ⟨q', h'⟩ := exists_hasRelativeIntersection_of_motion hα hu' hv' hP' hP0' hP1'
  obtain ⟨-, -, R, hR, hR0, hR1, hq'⟩ := id h'
  have hf := ((isMotion_push hP hP0 hP1).scale (c := fun s => 1 - s)
    (contDiff_const.sub contDiff_id)).comp ((isMotion_push hR hR0 hR1).scale (c := fun s => s)
      contDiff_id)
  have hX : ∀ (s : ℝ) (x : M), ψ' x = ψ x → (1 - s) • ψ x + s • ψ' x = ψ x := fun s x hx => by
    rw [hx]
    have := add_smul (1 - s) s (show EuclideanSpace ℝ (Fin 3) from ψ x)
    rw [sub_add_cancel, one_smul] at this
    exact this.symm
  obtain ⟨ε, ⟨g, S, hg, hS⟩, ⟨g', S', hg', hS'⟩, hε⟩ := (hq.and (hq'.and
    (eventually_count_eq hα hu hv hf fun p hp σ C m h s hs x hx => by
      have h1 := hv.isFrameOn p hp σ C m h x hx
      rwa [← hX s x (he p hp σ C m h x hx)] at h1))).exists
  rwa [hε g g' q q' (by simpa only [zero_mul, hR0, sub_zero, one_mul] using hg)
    (by simpa only [zero_mul, hP0, sub_self, one_mul] using hg') ⟨S, hS⟩ ⟨S', hS'⟩]

/-- The index of a cover only depends on the trivialisation over the orbit. -/
theorem HasOrbitIndex.congr_frame [T2Space M] (hα : Manifold3.IsContactForm o α) {C : Set M}
    {k : ℕ} {n : ℤ} (h : HasOrbitIndex α J ψ C k n) (he : ∀ y ∈ C, ψ' y = ψ y) :
    HasOrbitIndex α J ψ' C k n := by
  obtain ⟨hk, hf, hp, hc, hcJ, φ, γ, T, hφ, hγ, rfl, hn, rfl⟩ := h
  have e : framedFlow α J ψ' φ (γ 0) = framedFlow α J ψ φ (γ 0) := funext fun t => by
    have h1 : φ t (γ 0) ∈ range γ := flow_orbit hα hφ hγ t 0 ▸ mem_range_self _
    simp only [framedFlow, he _ h1, he _ (mem_range_self 0)]
  refine ⟨hk, fun y hy => he y hy ▸ hf y hy, fun y hy => he y hy ▸ hp y hy,
    hc.congr fun y hy => by rw [he y hy], hcJ.congr fun y hy => by rw [he y hy],
    φ, γ, T, hφ, hγ, rfl, e ▸ hn, by rw [e]⟩

/-- A surface stays framed when the field changes away from the orbits at its ends. -/
theorem IsFramedSurface.congr_frame [T2Space M] (h : IsFramedSurface α ψ u)
    (hψ' : Continuous fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (he : ∀ p ∈ u.punctures, ∀ σ C m, u.IsEnd α p σ C m → ∀ x ∈ C, ψ' x = ψ x) :
    IsFramedSurface α ψ' u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun p hp => ?_⟩
  obtain ⟨σ, C, m, h, hf, -⟩ := h5 p hp
  exact ⟨σ, C, m, h, fun y hy => he p hp σ C m h y hy ▸ hf y hy, fun y _ => hψ'.continuousAt⟩

/-- Two fields in the contact planes are joined to one that is the first near one closed set and
the second near another. -/
theorem exists_joined_field [T2Space M] [CompactSpace M] {C C' : Set M} (hC : IsClosed C)
    (hC' : IsClosed C') (hd : Disjoint C C')
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (hα : ∀ x, α x (fun _ => ψ x) = 0) (hα' : ∀ x, α x (fun _ => ψ' x) = 0) :
    ∃ X : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => X x) = 0) ∧ (∀ᶠ x in 𝓝ˢ C, X x = ψ x) ∧ ∀ᶠ x in 𝓝ˢ C', X x = ψ' x := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤) hC hC' hd
  refine ⟨fun x => (1 - χ x) • ψ x + χ x • ψ' x, ?_, fun x => ?_, h0.mono fun x hx => ?_,
    h1.mono fun x hx => ?_⟩
  · exact ((contMDiff_const.sub χ.contMDiff).smul_section hψ).add_section
      (χ.contMDiff.smul_section hψ')
  · have h : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
        A v = 0 → A w = 0 → A (a • v + b • w) = 0 := fun A a b v w hv hw => by
      rw [map_add, map_smul, map_smul, hv, hw, smul_zero, smul_zero, add_zero]
    exact (GaugeAnalysis.covector_apply _ _).symm.trans (h _ _ _ _ _
      ((GaugeAnalysis.covector_apply _ _).trans (hα x)) ((GaugeAnalysis.covector_apply _ _).trans (hα' x)))
  · have h : ∀ v w : EuclideanSpace ℝ (Fin 3), (1 - χ x) • v + χ x • w = v := fun v w => by
      rw [hx, sub_zero, one_smul, zero_smul, add_zero]
    exact h _ _
  · have h : ∀ v w : EuclideanSpace ℝ (Fin 3), (1 - χ x) • v + χ x • w = w := fun v w => by
      rw [hx, sub_self, one_smul, zero_smul, zero_add]
    exact h _ _

end EmbeddedContact
