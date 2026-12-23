import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Compatible
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Smooth structures of surfaces that are given over a closed set

A smooth structure near a closed subset of a surface without boundary, compact or not, extends to
the surface after it is restricted to the interior of the subset.

## Main results

* `Canon.exists_isSmoothFamily_cover_of_isClosed`
-/

open Set Filter
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {𝒜 : Set (OpenPartialHomeomorph X ℂ)}

/-- Two charts change regularly into each other at a point. -/
private def IsCompatibleAt (e χ : OpenPartialHomeomorph X ℂ) (x : X) : Prop :=
  IsRegularAt (e ∘ χ.symm) (χ x) ∧ IsRegularAt (χ ∘ e.symm) (e x)

private theorem IsCompatibleAt.trans {e χ ψ : OpenPartialHomeomorph X ℂ} {x : X}
    (h : IsCompatibleAt e χ x) (h' : IsCompatibleAt χ ψ x) (he : x ∈ e.source) (hχ : x ∈ χ.source)
    (hψ : x ∈ ψ.source) : IsCompatibleAt e ψ x := by
  have key : ∀ {e ψ : OpenPartialHomeomorph X ℂ}, x ∈ ψ.source →
      IsRegularAt (e ∘ χ.symm) (χ x) → IsRegularAt (χ ∘ ψ.symm) (ψ x) →
        IsRegularAt (e ∘ ψ.symm) (ψ x) := fun {e ψ} hψ h h' => by
    have h1 : IsRegularAt (e ∘ χ.symm) ((χ ∘ ψ.symm) (ψ x)) := by
      rwa [Function.comp_apply, ψ.left_inv hψ]
    refine (h1.comp h').congr_of_eventuallyEq ?_
    filter_upwards [(ψ.continuousAt_symm (ψ.map_source hψ)).preimage_mem_nhds
      (χ.open_source.mem_nhds (by rwa [ψ.left_inv hψ]))] with y hy
    exact congrArg e (χ.left_inv hy).symm
  exact ⟨key hψ h.1 h'.1, key he h'.2 h.2⟩

private theorem isCompatibleAt_of_eqOn {e χ : OpenPartialHomeomorph X ℂ} {x : X}
    (hs : χ.source ⊆ e.source) (he : EqOn χ e χ.source) (hx : x ∈ χ.source) :
    IsCompatibleAt e χ x := by
  refine ⟨IsRegularAt.id.congr_of_eventuallyEq ?_, IsRegularAt.id.congr_of_eventuallyEq ?_⟩
  · filter_upwards [χ.open_target.mem_nhds (χ.map_source hx)] with z hz
    rw [Function.comp_apply, ← he (χ.map_target hz), χ.right_inv hz, id]
  · filter_upwards [(e.continuousAt_symm (e.map_source (hs hx))).preimage_mem_nhds
      (χ.open_source.mem_nhds (by rwa [e.left_inv (hs hx)])),
      e.open_target.mem_nhds (e.map_source (hs hx))] with z hz hz'
    rw [Function.comp_apply, he hz, e.right_inv hz', id]

private theorem IsSmoothFamily.isCompatibleAt (h : IsSmoothFamily 𝒜)
    {e χ : OpenPartialHomeomorph X ℂ} (he : e ∈ 𝒜) (hχ : χ ∈ 𝒜) {x : X} (hxe : x ∈ e.source)
    (hxχ : x ∈ χ.source) : IsCompatibleAt e χ x :=
  ⟨h e he x hxe χ hχ hxχ, h χ hχ x hxχ e he hxe⟩

/-- A smooth family over a closed set extends over a compact set. -/
private theorem exists_isSmoothFamily_step [T2Space X] [LocallyCompactSpace X]
    (hX : HasPlaneCharts X) (h𝒜 : IsSmoothFamily 𝒜) {C K : Set X} (hC : IsClosed C)
    (hCA : ∀ x ∈ C, ∃ χ ∈ 𝒜, x ∈ χ.source) (hK : IsCompact K) :
    ∃ ℬ : Set (OpenPartialHomeomorph X ℂ), IsSmoothFamily ℬ ∧
      (∀ x ∈ C ∪ K, ∃ χ ∈ ℬ, x ∈ χ.source) ∧
      ∀ x ∈ C, ∀ e ∈ 𝒜, ∀ χ ∈ ℬ, x ∈ e.source → x ∈ χ.source → IsCompatibleAt e χ x := by
  obtain ⟨D, hD, hKD⟩ := exists_compact_superset hK
  obtain ⟨ℬ, hℬ, hcov, hℬ𝒜⟩ := exists_isSmoothFamily_extend hX h𝒜 (hD.inter_left hC)
    (fun x hx => hCA x hx.1) hK
  let O : Set X := ⋃₀ {s | ∃ χ ∈ ℬ, ∃ e ∈ 𝒜, χ.source ⊆ e.source ∧ EqOn χ e χ.source ∧ s = χ.source}
  have hO : IsOpen O := isOpen_sUnion fun s ⟨χ, _, _, _, _, _, hs⟩ => hs ▸ χ.open_source
  have hCO : C ∩ D ⊆ O := fun x hx => by
    obtain ⟨e, he, hxe⟩ := hCA x hx.1
    obtain ⟨χ, hχ, hxχ, hs, h⟩ := hℬ𝒜 x hx e he hxe
    exact ⟨_, ⟨χ, hχ, e, he, hs, h, rfl⟩, hxχ⟩
  have hOc : ∀ x ∈ O, ∀ e ∈ 𝒜, ∀ χ ∈ ℬ, x ∈ e.source → x ∈ χ.source → IsCompatibleAt e χ x := by
    rintro x ⟨_, ⟨χ', hχ', e', he', hs, h, rfl⟩, hx⟩ e he χ hχ hxe hxχ
    exact ((h𝒜.isCompatibleAt he he' hxe (hs hx)).trans (isCompatibleAt_of_eqOn hs h hx) hxe (hs hx)
      hx).trans (hℬ.isCompatibleAt hχ' hχ hx hxχ) hxe hx hxχ
  have hV : IsOpen ((O ∪ Dᶜ) ∩ Kᶜ) :=
    (hO.union hD.isClosed.isOpen_compl).inter hK.isClosed.isOpen_compl
  refine ⟨(fun χ => χ.restrOpen (interior D) isOpen_interior) '' ℬ ∪
    (fun e => e.restrOpen _ hV) '' 𝒜, ?_, ?_, ?_⟩
  · have key : ∀ e ∈ 𝒜, ∀ χ ∈ ℬ, ∀ x, x ∈ (e.restrOpen _ hV).source →
        x ∈ (χ.restrOpen (interior D) isOpen_interior).source → IsCompatibleAt e χ x :=
      fun e he χ hχ x hx hx' =>
        hOc x (hx.2.1.resolve_right fun h => h (interior_subset hx'.2)) e he χ hχ hx.1 hx'.1
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) x hx _ (⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩) hx'
    · exact hℬ e he x hx.1 χ hχ hx'.1
    · exact (key χ hχ e he x hx' hx).2
    · exact (key e he χ hχ x hx hx').1
    · exact h𝒜 e he x hx.1 χ hχ hx'.1
  · intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨χ, hχ, hxχ⟩ := hcov x (.inr hxK)
      exact ⟨_, .inl ⟨χ, hχ, rfl⟩, hxχ, hKD hxK⟩
    · have hxC := hx.resolve_right hxK
      obtain ⟨e, he, hxe⟩ := hCA x hxC
      exact ⟨_, .inr ⟨e, he, rfl⟩, hxe,
        (em (x ∈ D)).imp (fun h => hCO ⟨hxC, h⟩) id, hxK⟩
  · rintro x hxC e he _ (⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩) hxe hxχ
    · exact hOc x (hCO ⟨hxC, interior_subset hxχ.2⟩) e he χ hχ hxe hxχ.1
    · exact h𝒜.isCompatibleAt he hχ hxe hxχ.1

/-- **Radó's theorem relative to a closed set.** A smooth family of plane charts over a closed set
of a second countable Hausdorff surface extends, inside the set, to one over the surface. -/
theorem exists_isSmoothFamily_cover_of_isClosed [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (hX : HasPlaneCharts X) (h𝒜 : IsSmoothFamily 𝒜) {C : Set X}
    (hC : IsClosed C) (hCA : ∀ x ∈ C, ∃ χ ∈ 𝒜, x ∈ χ.source) :
    ∃ ℬ : Set (OpenPartialHomeomorph X ℂ), IsSmoothFamily ℬ ∧ (∀ x, ∃ χ ∈ ℬ, x ∈ χ.source) ∧
      ∀ χ ∈ 𝒜, χ.restrOpen (interior C) isOpen_interior ∈ ℬ := by
  classical
  set L : CompactExhaustion X := (CompactExhaustion.choice X).shiftr
  let Good : ℕ → Set (OpenPartialHomeomorph X ℂ) → Prop := fun m ℬ =>
    IsSmoothFamily ℬ ∧ ∀ x ∈ C ∪ L m, ∃ χ ∈ ℬ, x ∈ χ.source
  have h0 : Good 0 𝒜 := ⟨h𝒜, fun x hx => hCA x (hx.resolve_right fun h => by
    simp [show L 0 = ∅ from rfl] at h)⟩
  have hcl : ∀ m, IsClosed (C ∪ L m) := fun m => hC.union (L.isCompact m).isClosed
  have hnext : ∀ m ℬ, Good m ℬ → ∃ ℬ', Good (m + 1) ℬ' ∧ ∀ x ∈ C ∪ L m, ∀ e ∈ ℬ, ∀ χ ∈ ℬ',
      x ∈ e.source → x ∈ χ.source → IsCompatibleAt e χ x := by
    rintro m ℬ ⟨h, hc⟩
    obtain ⟨ℬ', h1, h2, h3⟩ := exists_isSmoothFamily_step hX h (hcl m) hc (L.isCompact (m + 1))
    exact ⟨ℬ', ⟨h1, fun x hx => h2 x (hx.imp_left Or.inl)⟩, h3⟩
  choose next hgood hrel using hnext
  let stage : ∀ m, {ℬ // Good m ℬ} :=
    Nat.rec ⟨_, h0⟩ fun m ℬ => ⟨next m ℬ.1 ℬ.2, hgood m ℬ.1 ℬ.2⟩
  have hlater : ∀ m l, m ≤ l → ∀ x ∈ C ∪ L m, ∀ e ∈ (stage m).1, ∀ χ ∈ (stage l).1,
      x ∈ e.source → x ∈ χ.source → IsCompatibleAt e χ x := by
    intro m l hml
    induction l, hml using Nat.le_induction with
    | base => exact fun x _ e he χ hχ hxe hxχ => (stage m).2.1.isCompatibleAt he hχ hxe hxχ
    | succ l hml ih =>
      intro x hx e he χ hχ hxe hxχ
      have hxl : x ∈ C ∪ L l := hx.imp_right fun h => L.subset hml h
      obtain ⟨ψ, hψ, hxψ⟩ := (stage l).2.2 x hxl
      exact (ih x hx e he ψ hψ hxe hxψ).trans (hrel l _ (stage l).2 x hxl ψ hψ χ hχ hxψ hxχ)
        hxe hxψ hxχ
  refine ⟨⋃ m, (fun χ => χ.restrOpen (interior (C ∪ L m)) isOpen_interior) '' (stage m).1,
    fun e he x hxe χ hχ hxχ => ?_, fun x => ?_, fun χ hχ => mem_iUnion.2 ⟨0, χ, hχ, ?_⟩⟩
  · obtain ⟨m, e, hem, rfl⟩ := mem_iUnion.1 he
    obtain ⟨l, χ, hχl, rfl⟩ := mem_iUnion.1 hχ
    rcases le_total m l with hml | hml
    · exact (hlater m l hml x (interior_subset hxe.2) e hem χ hχl hxe.1 hxχ.1).1
    · exact (hlater l m hml x (interior_subset hxχ.2) χ hχl e hem hxχ.1 hxe.1).2
  · obtain ⟨m, hm⟩ := L.exists_mem x
    obtain ⟨χ, hχ, hxχ⟩ := (stage (m + 1)).2.2 x (.inr (L.subset (Nat.le_succ m) hm))
    exact ⟨_, mem_iUnion.2 ⟨m + 1, χ, hχ, rfl⟩, hxχ,
      interior_mono subset_union_right (L.subset_interior_succ m hm)⟩
  · simp [show L 0 = ∅ from rfl]

end Canon
