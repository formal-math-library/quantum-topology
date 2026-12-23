/-
Homeomorphisms of surfaces that need not be compact are isotopic to diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NearInterior
import Canon.Lemmas.Topology.LocalIsotopy

/-!
# Isotopies to diffeomorphisms on open surfaces

A homeomorphism of smooth surfaces without boundary, the first second countable, is isotopic to a
diffeomorphism.  It is made smooth on the compact shells of an exhaustion
(`DecompositionSpace.HasSteps.exists_isotopy_forall`), on each of them by motions in plane charts
(`FurtherTheorems.FibredClass.exists_motion_of_isOpen`).

## Main results

* `Surface.exists_isotopic_diffeomorph`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

open DecompositionSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [LocallyCompactSpace S] [TopologicalSpace S'] [ChartedSpace H S']

/-- A homeomorphism of surfaces is made smooth on a compact set by an isotopy with compact support
near the set. -/
theorem hasSteps_isLocalDiffeomorphAt
    (hS : ∀ x : S, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source)
    (hS' : ∀ x : S', ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, x ∈ c.source) :
    HasSteps (fun (f : S → S') x => IsLocalDiffeomorphAt J J ∞ f x) ∅ := by
  intro G P R U _ hP hPr hR hU hRU
  obtain ⟨C, hC, hRC, hCU⟩ := exists_compact_between hR hU hRU
  obtain ⟨T, hT, hT0, hTC, hTd⟩ := FurtherTheorems.FibredClass.exists_motion_of_isOpen (J := J) G hP
    hPr isOpen_interior hR hRC (fun x _ => hS x) fun x _ => hS' (G x)
  have hoff : ∀ s, ∀ x ∉ C, T s x = x := fun s x hx => hTC s x fun h => hx (interior_subset h)
  have hh : IsHomeomorph fun q : I × S => (q.1, T q.1 q.2) := by
    refine BorderedFloer.isHomeomorph_of_eq_self_off_compact (continuous_fst.prodMk hT)
      ⟨fun q r h => ?_, fun q =>
        ⟨(q.1, (T q.1).symm q.2), Prod.ext rfl ((T q.1).apply_symm_apply _)⟩⟩
      (isCompact_univ.prod hC) fun q hq => Prod.ext rfl (hoff _ _ fun h => hq ⟨mem_univ _, h⟩)
    obtain ⟨t, x⟩ := q
    obtain ⟨t', x'⟩ := r
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((T t).injective h2)
  exact ⟨C, ⟨hh.homeomorph _, fun _ => rfl, fun x => Prod.ext rfl (hT0 x),
    fun t x hx => Prod.ext rfl (hoff t x hx)⟩, hC, hCU, eqOn_empty _ _, hTd⟩

/-- **A homeomorphism of smooth surfaces is isotopic to a diffeomorphism**, also when the surfaces
are not compact. -/
theorem exists_isotopic_diffeomorph [SecondCountableTopology S]
    (hS : ∀ x : S, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source)
    (hS' : ∀ x : S', ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, x ∈ c.source) (F : S ≃ₜ S') :
    ∃ (f : S ≃ₘ⟮J, J⟯ S') (T : I → S ≃ₜ S), Continuous (fun q : I × S => T q.1 q.2) ∧
      (∀ x, T 0 x = x) ∧ ∀ x, f x = F (T 1 x) := by
  obtain ⟨Φ, -, hΦ⟩ := (hasSteps_isLocalDiffeomorphAt hS hS').exists_isotopy_forall
    (fun _ _ _ h h' => IsLocalDiffeomorphAt.congr_of_eventuallyEq h' h) F isClosed_empty
    fun _ h => h.elim
  have hloc : IsLocalDiffeomorph J J ∞ ((Φ.slice 1).trans F) := hΦ
  exact ⟨hloc.diffeomorphOfBijective ((Φ.slice 1).trans F).bijective, Φ.slice,
    continuous_snd.comp Φ.track.continuous, Φ.slice_zero, fun _ => rfl⟩

end Surface
