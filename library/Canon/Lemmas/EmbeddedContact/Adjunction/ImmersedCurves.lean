/-
Holomorphic curves that meet their translates as rarely as possible.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Chern
import Canon.Lemmas.EmbeddedContact.Adjunction.TangencyCount

/-!
# Curves that meet their translates rarely

Small translates of a holomorphic curve in a symplectisation meet it near the tangencies to the Reeb
direction, and near critical points and double points.  If there are no more common points than the
tangencies ask for, then the curve is immersed and injective, and it does not meet small translates
at large heights.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.forall_curveDeriv_ne_zero`
* `EmbeddedContact.Parametrisation.IsCurve.injOn_map`
* `EmbeddedContact.Parametrisation.IsCurve.exists_forall_ne_shift`
-/

open Filter Manifold3 Set Topology
open FarFloer.Taubes (curveDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M}

namespace Parametrisation.IsCurve

variable [CompactSpace M] [T2Space M] (hu : u.IsCurve α J) {Z : Finset u.Domain} {m : u.Domain → ℕ}
  (hB : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ S : Finset (u.Domain × u.Domain),
    (∀ r ∈ S, r ∈ u.interior ×ˢ u.interior ∧ u.map r.1 = (u.shift c).map r.2) →
      (S.card : ℤ) ≤ ∑ z ∈ Z, (m z : ℤ))
  (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hZ : ∀ z, z ∈ Z ↔ z ∈ u.interior ∧ IsVerticalAt α u z)
  (hm : ∀ z ∈ Z, HasContactOrder α J u z (m z))
include hu hB hα hJ hZ hm

/-- A curve that has no more common points with its translates than tangencies is immersed. -/
theorem forall_curveDeriv_ne_zero : ∀ z ∈ u.interior, curveDeriv u z ≠ 0 := fun z hz h => by
  have h1 := hu.sum_add_one_le_of_critical hB hα hJ (fun z hz => ⟨((hZ z).1 hz).1, hm z hz⟩)
    ((hZ z).2 ⟨hz, isVerticalAt_of_curveDeriv_eq_zero h⟩) h
  lia

/-- A curve that has no more common points with its translates than tangencies is injective. -/
theorem injOn_map (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    InjOn u.map u.interior :=
  fun z hz z' hz' h => by
    by_contra hne
    have h1 := hu.sum_add_one_le_of_double hB hα hJ (fun z hz => ⟨((hZ z).1 hz).1, hm z hz⟩) he hz
      hz' hne h (hu.forall_curveDeriv_ne_zero hB hα hJ hZ hm z' hz')
    lia

/-- A curve that has no more common points with its translates than tangencies does not meet small
translates at large heights. -/
theorem exists_forall_ne_shift : ∃ S : ℝ, ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ z ∈ u.interior,
    ∀ z' ∈ u.interior, S < |(u.map z).1| → u.map z ≠ (u.shift c).map z' := by
  classical
  have := hu.2.1
  obtain ⟨S, hS⟩ := (Z.image fun z => |(u.map z).1|).exists_le
  obtain ⟨U, hU, hUd⟩ := Z.finite_toSet.t2_separation
  have hN : ∀ z ∈ Z, {r : u.Domain × u.Domain | r.1 ∈ U z ∧ r.2 ∈ U z ∧ r.1 ∈ u.interior ∧
      r.2 ∈ u.interior ∧ |(u.map r.1).1| < S + 1} ∈ 𝓝 (z, z) := by
    intro z hz
    have hzi := ((hZ z).1 hz).1
    have h1 : ContinuousAt (fun r : u.Domain × u.Domain => |(u.map r.1).1|) (z, z) :=
      ((hu.continuousAt hzi).comp (f := Prod.fst) continuousAt_fst).fst.abs
    have h2 := (hU z).2.mem_nhds (hU z).1
    have h3 := hu.isOpen_interior.mem_nhds hzi
    filter_upwards [continuousAt_fst.preimage_mem_nhds h2, continuousAt_snd.preimage_mem_nhds h2,
      continuousAt_fst.preimage_mem_nhds h3, continuousAt_snd.preimage_mem_nhds h3,
      h1.eventually_lt_const (lt_of_le_of_lt (hS _ (Finset.mem_image_of_mem _ hz)) (lt_add_one S))]
      with r h4 h5 h6 h7 h8
    exact ⟨h4, h5, h6, h7, h8⟩
  refine ⟨S + 1, ?_⟩
  filter_upwards [hB, (Finset.eventually_all Z).2 fun z hz => hu.eventually_exists_finset hα hJ
    ((hZ z).1 hz).1 (hm z hz) (hN z hz)] with c hc hcZ z hz z' hz' hS' h
  have h1 := sum_le_of_forall_card_le (P := fun r : u.Domain × u.Domain =>
    (r ∈ u.interior ×ˢ u.interior ∧ u.map r.1 = (u.shift c).map r.2) ∧ |(u.map r.1).1| < S + 1)
    (B := ∑ z ∈ Z, (m z : ℤ) - 1) (fun T hT => ?_) (F := Z) (U := fun z => Prod.fst ⁻¹' U z)
    (k := m) (fun z hz z' hz' hne => (hUd hz hz' hne).preimage _) fun z hz => ?_
  · lia
  · have h2 : (z, z') ∉ T := fun h3 => (hT _ h3).2.not_gt hS'
    have h3 := hc (insert (z, z') T) ((Finset.forall_mem_insert _ _ _).2 ⟨⟨⟨hz, hz'⟩, h⟩,
      fun r hr => (hT r hr).1⟩)
    rw [Finset.card_insert_of_notMem h2] at h3
    push_cast at h3
    linarith
  · obtain ⟨T, hT, hTN⟩ := hcZ z hz
    exact ⟨T, hT, fun r hr => ⟨(hTN r hr).1.1, ⟨⟨(hTN r hr).1.2.2.1, (hTN r hr).1.2.2.2.1⟩,
      (hTN r hr).2⟩, (hTN r hr).1.2.2.2.2⟩⟩

end Parametrisation.IsCurve

end EmbeddedContact
