/-
Path transports patched from potentials on the sets of an open cover.
-/
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FundamentalGroup.CocyclePatch

/-!
# Path transports from local potentials

Functions with values in a group on the sets of an open cover of a compact space, with locally
constant quotients on the overlaps, are the potentials of exactly one path transport.

## Main results

* `PathTransport.IsPotentialOn.of_eventually_eq`: a function that differs from a potential by a
  locally constant factor on the left is a potential.
* `PathTransport.exists_forall_isPotentialOn`: the path transport of a cover with potentials.
* `PathTransport.eq_of_forall_isPotentialOn`: it is unique.
-/

open Set Filter Topology unitInterval

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] {τ τ' : PathTransport X G}

/-- A function that differs from a potential by a locally constant factor on the left is a
potential. -/
theorem IsPotentialOn.of_eventually_eq {P : Set X} {u u' : X → G} (h : τ.IsPotentialOn P u)
    (hc : ∀ x ∈ P, ∀ᶠ y in 𝓝[P] x, u' y * (u y)⁻¹ = u' x * (u x)⁻¹) :
    τ.IsPotentialOn P u' := by
  intro a b γ hγ
  have hl : IsLocallyConstant fun t => u' (γ t) * (u (γ t))⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (γ.continuous.tendsto t)
        (Eventually.of_forall hγ)).eventually (hc _ (hγ t))
  have e := hl.apply_eq_of_preconnectedSpace (0 : I) 1
  simp only [γ.source, γ.target] at e
  rw [h γ hγ, mul_inv_eq_iff_eq_mul.1 e, mul_inv_rev, mul_inv_rev]
  group

/-- A function on an open set that differs from the potentials of an open cover by locally
constant factors on the left is a potential there. -/
theorem isPotentialOn_of_cover {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) {u : ι → X → G} (hu : ∀ i, τ.IsPotentialOn (U i) (u i)) {V : Set X}
    (hV : IsOpen V) {u' : X → G}
    (hc : ∀ i, ∀ x ∈ V ∩ U i, ∀ᶠ y in 𝓝[V ∩ U i] x, u' y * (u i y)⁻¹ = u' x * (u i x)⁻¹) :
    τ.IsPotentialOn V u' := by
  have e : V = ⋃ i, V ∩ U i := by
    rw [← inter_iUnion, iUnion_eq_univ_iff.2 hcov, inter_univ]
  rw [e]
  exact IsPotentialOn.iUnion (fun i => hV.inter (hU i)) fun i =>
    ((hu i).mono inter_subset_right).of_eventually_eq (hc i)

/-- Two path transports with common potentials on the sets of an open cover are equal. -/
theorem eq_of_forall_isPotentialOn {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) {u : ι → X → G} (h : ∀ i, τ.IsPotentialOn (U i) (u i))
    (h' : ∀ i, τ'.IsPotentialOn (U i) (u i)) : τ = τ' :=
  ext' fun γ => eq_of_forall_nhds τ τ' (fun x => by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨U i, (hU i).mem_nhds hi, fun a b δ hδ => (h i δ hδ).trans (h' i δ hδ).symm⟩) γ

/-- On a compact space, functions on the sets of an open cover with locally constant quotients on
the overlaps are the potentials of a path transport. -/
theorem exists_forall_isPotentialOn [CompactSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (u : ι → X → G)
    (hc : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, u j y * (u i y)⁻¹ = u j x * (u i x)⁻¹) :
    ∃ τ : PathTransport X G, ∀ i, τ.IsPotentialOn (U i) (u i) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.2 (hcov x)
  obtain ⟨Ψ, hΨ, hΨi⟩ := VanKampen.exists_isCocycleOn_iUnion (fun i : t => hU i)
    (fun i : t => u i) fun i j x hx => hc i j x hx
  have hall : ∀ x, x ∈ ⋃ i : t, U i := fun x => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  let ι' : C(X, (⋃ i : t, U i : Set X)) := ⟨fun x => ⟨x, hall x⟩, continuous_id.subtype_mk _⟩
  let τ : PathTransport X G :=
    { toFun := fun γ => Ψ _ _ γ
      map_trans := fun γ γ' => hΨ.1 γ γ' (fun _ => hall _) fun _ => hall _
      map_homotopic := fun {x y γ γ'} hγ => hΨ.2 γ γ' (fun _ => hall _) (fun _ => hall _)
        (Path.Homotopic.of_forall_eq (p' := γ.map ι'.continuous) (q' := γ'.map ι'.continuous)
          (fun _ => rfl) (fun _ => rfl) (hγ.map ι')) }
  refine ⟨τ, fun j => isPotentialOn_of_cover (fun i : t => hU i)
    (fun x => mem_iUnion.1 (hall x)) (fun i => fun a b γ hγ => hΨi i γ hγ) (hU j) ?_⟩
  intro i x hx
  exact (hc i j x ⟨hx.2, hx.1⟩).filter_mono nhdsWithin_le_nhds

end PathTransport
