import Canon.Anyon.MeasurementOnly
import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection
import Canon.Lemmas.Anyon.MeasurementOnly.Curves
import Canon.Lemmas.Anyon.MeasurementOnly.Dual
import Canon.Lemmas.Anyon.ProtocolProbability

/-!
# Braidings are simulated by measurements

Every computational charge gets one pair created from the vacuum, standing to the left of the
computational anyons. A colour-preserving braid is then simulated by pairwise measurements, each
of which is a measurement along a curve, and the probability bridge turns the protocol that
carries the preparation to its braided form into one that halts almost surely, after a bounded
expected number of steps, in the braided state up to a phase.

* `Anyon.isMeasurementSimulable_of_simulable`: from protocols on strands to curves.
* `Anyon.isMeasurementSimulable_braidMor`: every colour-preserving braid is simulable.
* `Anyon.isMeasurementSimulable_braidMor_iff`: this takes at least one computational anyon.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Filter Topology

namespace Anyon

open TensorCat.Measurement (strands Simulable Carried Carries)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C] {n : ℕ} {b : Fin n → C}

/-- An operation simulated beside one pair for each computational charge is simulable by
measurements alone, if it is unitary. -/
theorem isMeasurementSimulable_of_simulable [Fintype (SimpleClass C)] (hn : 1 ≤ n)
    (hb : ∀ i, Simple (b i)) (p : ∀ i, haveI := hb i; UnitaryDual (b i))
    {U : chargeObj b ⟶ chargeObj b} (hU : U ≫ dagger U = 𝟙 _)
    (h : Simulable (fun a c z => chargeProj z (a ⊗ c)) (unitPairs b hb p) (List.ofFn b)
      (eqToHom (chargeTensor_eq_strands _).symm ≫ U ≫ eqToHom (chargeTensor_eq_strands _))) :
    IsMeasurementSimulable b U := by
  have hl := computationalCharges_pairsFirst b hb p
  have hne : ancillaryCharges (pairsFirst b hb p) ≠ [] := by
    rw [ancillaryCharges_pairsFirst]
    intro h0
    have := congrArg List.length h0
    simp at this
    omega
  refine ⟨pairsFirst b hb p, hl, hne, fun x hx => ?_, ?_⟩
  · rw [ancillaryCharges_pairsFirst] at hx
    exact List.mem_ofFn.1 hx
  have hL : Measurement.pairStrands (unitPairs b hb p) (List.ofFn b) =
      List.ofFn (allCharges (pairsFirst b hb p)).get :=
    (allCharges_pairsFirst b hb p).symm.trans (List.ofFn_get _).symm
  obtain ⟨next, hc⟩ := exists_carries_curveProj (allCharges (pairsFirst b hb p)).get hL h
  have hc' := hc.precomp (eqToHom (chargeTensor_eq_strands (List.ofFn b)))
    (by rw [DaggerCategory.dagger_eqToHom, eqToHom_trans, eqToHom_refl])
  have hE : layoutPreparation b (pairsFirst b hb p) hl ≫
      dagger (layoutPreparation b (pairsFirst b hb p) hl) = 𝟙 _ :=
    layoutPreparation_pairsFirst_isometry b hb p hl
  have hF : (U ≫ layoutPreparation b (pairsFirst b hb p) hl) ≫
      dagger (U ≫ layoutPreparation b (pairsFirst b hb p) hl) = 𝟙 _ := by
    rw [dagger_comp, Category.assoc, reassoc_of% hE, hU]
  have hc'' : Carries (fun γ z => curveProj z γ (allCharges (pairsFirst b hb p)).get) next
      (layoutPreparation b (pairsFirst b hb p) hl)
      (U ≫ layoutPreparation b (pairsFirst b hb p) hl) := by
    rw [layoutPreparation_pairsFirst]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hc'
  obtain ⟨B, θ, hθ⟩ := exists_phase_of_carries_total (p := ⟨next⟩) hc''
    (fun γ z => ⟨dagger_curveProj z γ _, curveProj_comp_self z γ _⟩) hE hF
  exact ⟨⟨next⟩, θ,
    lt_of_le_of_lt (b := (B : ENNReal)) (iSup_le fun ψ => (hθ ψ.1 ψ.2).2.1) ENNReal.coe_lt_top,
    fun ψ hψ => ⟨(hθ ψ hψ).1, (hθ ψ hψ).2.2⟩⟩

/-- Every braid whose permutation carries each charge to a position of equal charge is
simulable by measurements alone. -/
theorem isMeasurementSimulable_braidMor (hn : 1 ≤ n) (hb : ∀ i, Simple (b i))
    (β : Braid.BraidGroup n) (hβ : ∀ i, b (Braid.BraidGroup.toPerm n β i) = b i) :
    IsMeasurementSimulable b (braidMor β b b hβ) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let p : ∀ i, haveI := hb i; UnitaryDual (b i) := fun i =>
    haveI := hb i; (nonempty_unitaryDual (b i)).some
  refine isMeasurementSimulable_of_simulable hn hb p ?_
    (exists_simulable_braidMor isChargeFamily_chargeProj b hb (unitPairs_isometry b hb p)
      (fun i => ⟨(p i).dual, (p i).unitPair, ?_, ?_⟩) β hβ)
  · have h' : ∀ i, b (Braid.BraidGroup.toPerm n β⁻¹ i) = b i := fun i => by
      obtain ⟨j, rfl⟩ := (Braid.BraidGroup.toPerm n β).surjective i
      simpa [map_inv] using (hβ j).symm
    rw [dagger_braidMor β b b hβ h', braidMor_comp_inv]
  · have := hb i
    exact ⟨(p i).exactPairing⟩
  · exact List.mem_map.2 ⟨⟨b i, hb i, p i⟩, List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩

/-- **Without a computational anyon no braid is simulable**, as no ancillary pair can have the
charge of one. -/
theorem isMeasurementSimulable_braidMor_iff (hb : ∀ i, Simple (b i))
    (β : Braid.BraidGroup n) (hβ : ∀ i, b (Braid.BraidGroup.toPerm n β i) = b i) :
    IsMeasurementSimulable b (braidMor β b b hβ) ↔ 1 ≤ n := by
  refine ⟨fun ⟨l, _, hne, hmem, _⟩ => ?_, fun hn => isMeasurementSimulable_braidMor hn hb β hβ⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  exact (hmem x hx).choose.pos

end Anyon
