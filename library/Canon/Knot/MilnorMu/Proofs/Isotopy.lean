/-
Proof that Milnor's numbers modulo their indeterminacy are invariants of ambient isotopy.
-/
import Canon.Knot.MilnorMu.Proofs.WellDefined
import Canon.Lemmas.Knot.PositiveTubeIsotopic

/-!
# Isotopy invariance of Milnor's invariants

A homeomorphism of the sphere isotopic to the identity that carries one link onto another carries
peripheral systems to peripheral systems, hence words of the one link to words of the other.
-/

open Metric Set

namespace Knot

variable {m : ℕ} {L L' : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Ambient isotopic links have the same Milnor words. -/
theorem IsMilnorWords.of_orderedLinkAmbientIsotopic (h : OrderedLinkAmbientIsotopic L L') {q : ℕ}
    {w : Fin m → FreeGroup (Fin m)} (hw : IsMilnorWords L q w) : IsMilnorWords L' q w := by
  obtain ⟨g, Θ, hg, hΘ, hgL⟩ := h
  obtain ⟨x, mer, lon, hsys, hcond⟩ := hw
  have hrange : ∀ i, range (L' i) = g '' range (L i) := fun i => by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨(Θ i).symm t, rfl⟩, by rw [hgL, OrderIso.apply_symm_apply]⟩
    · rintro ⟨-, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, (hgL i t).symm⟩
  have hU : ⋃ i, range (L' i) = g '' ⋃ i, range (L i) := by
    rw [image_iUnion]
    exact iUnion_congr hrange
  let gC : C(↥(⋃ i, range (L i))ᶜ, ↥(⋃ i, range (L' i))ᶜ) :=
    ⟨fun y => ⟨g y, fun hy => y.2 (g.injective.mem_set_image.1 (hU ▸ hy))⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let φ := FundamentalGroup.map gC x
  refine ⟨gC x, fun i => φ (mer i), fun i => φ (lon i), fun i => ?_, fun j => ?_⟩
  · obtain ⟨ν, hν, hd, θ, γ, hθ, hcore, hpar, hmer, hlon⟩ := hsys i
    have hν' : IsPositiveTube (range (L' i)) (g ∘ ν) := hrange i ▸ hν.comp_isotopic hg
    have hd' : ∀ j, j ≠ i → Disjoint (range (g ∘ ν)) (range (L' j)) := fun j hj => by
      rw [range_comp, hrange j]
      exact (disjoint_image_iff g.injective).2 (hd j hj)
    refine ⟨g ∘ ν, hν', hd', (Θ i).symm.trans θ, γ.map gC.continuous, fun t => ?_, fun t => ?_,
      ?_, ?_, ?_⟩
    · have e : (Θ i).symm (t + 2 * Real.pi) = (Θ i).symm t + 2 * Real.pi := by
        rw [OrderIso.symm_apply_eq, hΘ, OrderIso.apply_symm_apply]
      rw [OrderIso.trans_apply, OrderIso.trans_apply, e, hθ]
    · rw [Function.comp_apply, OrderIso.trans_apply, ← hcore, hgL, OrderIso.apply_symm_apply]
    · let gK : C(↥(range (L i))ᶜ, ↥(range (L' i))ᶜ) :=
        ⟨fun y => ⟨g y, fun hy => y.2 (g.injective.mem_set_image.1 (hrange i ▸ hy))⟩,
          (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have e : hν'.isTube.parallel (1, 1) =
          FundamentalGroup.map gK _ (hν.isTube.parallel (1, 1)) :=
        FundamentalGroup.map_comp_apply gK hν.isTube.boundaryTorus (1, 1) _
      rw [e]
      refine (Abelianization.map_of (FundamentalGroup.map gK _) _).symm.trans ?_
      exact (congrArg _ hpar).trans (map_one _)
    · simp only [φ, ← hmer, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
        ← FundamentalGroup.map_comp_apply]
      rfl
    · simp only [φ, ← hlon, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
        ← FundamentalGroup.map_comp_apply]
      rfl
  · have e : FreeGroup.lift (fun i => (φ (mer i))⁻¹) =
        φ.comp (FreeGroup.lift fun i => (mer i)⁻¹) :=
      FreeGroup.ext_hom _ _ fun a => by simp
    have h1 := Subgroup.mem_map_of_mem φ (hcond j)
    rw [Subgroup.map_lowerCentralSeries, map_mul, map_inv, unop_lift_op, map_inv] at h1
    have h2 := Subgroup.lowerCentralSeries_mono (q - 1) le_top h1
    rwa [unop_lift_op, e, MonoidHom.comp_apply]

/-- Milnor's invariants of ambient isotopic ordered oriented links agree.

Route: the problem list gives no proof; the argument is that of Milnor, *Isotopy of links*. The
homeomorphism carries peripheral systems, and so the words for the longitudes, to those of the other
link (`Knot.IsMilnorWords.of_orderedLinkAmbientIsotopic`); local degrees are unchanged as it is
isotopic to the identity (`Knot.IsPositiveTube.comp_isotopic`). The numbers do not depend on the
choices (`Knot.milnorMu_well_defined_proved`), by Milnor's presentation of the nilpotent quotients
of the group of a link (`FreeGroup.comap_lowerCentralSeries_le_milnorRelations`) and his congruences
(`FreeGroup.milnor_congruence`). Departure: he derives that presentation from Wirtinger's; here it
comes from the second homology of the complement (`Knot.IsPeripheralSystem.hasTorusLifting`). -/
theorem milnorMu_of_orderedLinkAmbientIsotopic_proved {n : ℕ}
    (L L' : Fin n → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (_hL : IsTameLink L)
    (hL' : IsTameLink L') (h : OrderedLinkAmbientIsotopic L L')
    (I : List (Fin n)) (hI : 2 ≤ I.length) (q q' : ℕ) (hq : I.length ≤ q) (hq' : I.length ≤ q')
    (w w' : Fin n → FreeGroup (Fin n)) (hw : IsMilnorWords L q w) (hw' : IsMilnorWords L' q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] :=
  milnorMu_well_defined_proved L' hL' I hI q q' hq hq' w w'
    (IsMilnorWords.of_orderedLinkAmbientIsotopic h hw) hw'

end Knot
