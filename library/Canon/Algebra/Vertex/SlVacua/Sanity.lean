/-
Tests of the vacua of `sl(N)` at level `K`.
-/
import Canon.Algebra.Vertex.ConformalBlock.Sanity
import Canon.Algebra.Vertex.SlVacua
import Canon.Lemmas.ConformalBlock.Integrable.Unique
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests of the vacua of `sl(N)`

* The chosen module of a weight is any other one, by an equivariant map of the highest weight
  vectors; at level zero it is the line with the zero action, so that the origin of the sphere
  has vacua with non-zero value at the highest weight vector.
* At one point the highest weight vector has value zero under every vacuum unless its weight is
  zero.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT.SlVacuaSanity

/-- At one point a vacuum vanishes at the highest weight vector unless the weight is zero: it
kills what the constant functions make. -/
theorem slVacua_highest_eq_zero {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {N K : ℕ} (hN : 2 ≤ N)
    (P : InsertionData X Unit)
    (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) (hw : w.1 ≠ 0)
    {φ : Module.Dual ℂ (⨂[ℂ] _i : Unit, slModule hN w)} (hφ : φ ∈ slVacua hN P fun _ => w) :
    φ (PiTensorProduct.tprod ℂ fun _ => slHighestVector hN w) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hH := (isIntegrableHighestWeight_slRep hN w).2.2.2.2.1 i
  have h0 := (Submodule.mem_dualAnnihilator φ).1 hφ _ (Submodule.subset_span
    ⟨singleSubSingle (⟨i, by omega⟩ : Fin N) (⟨i + 1, by omega⟩ : Fin N) (1 : ℂ), fun _ => 1,
      fun _ => 1, PiTensorProduct.tprod ℂ fun _ => slHighestVector hN w,
      fun p _ => mdifferentiableAt_const, fun _ => ?_, rfl⟩)
  · simp only [Fintype.sum_unique, PiTensorProduct.map_tprod, Function.update_self] at h0
    rw [show (fun _ : Unit => (slRep hN w).toLieHom (AffineLaurent.loop _ _
        ((1 : LaurentSeries ℂ) ⊗ₜ singleSubSingle (⟨i, by omega⟩ : Fin N)
          (⟨i + 1, by omega⟩ : Fin N) (1 : ℂ))) (slHighestVector hN w)) =
        (w.1 i : ℂ) • fun _ => slHighestVector hN w from funext fun _ => hH] at h0
    rw [Pi.smul_def, MultilinearMap.map_smul_univ, map_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by simpa using hi)
  · exact Filter.Eventually.of_forall fun s => by
      simpa using hasSum_single (f := fun n : ℤ => (1 : LaurentSeries ℂ).coeff n * s ^ n) 0
        fun n hn => by simp [HahnSeries.coeff_one, hn]

/-- The chosen module is isomorphic to every other integrable highest weight module of its weight,
by a map that takes the one highest weight vector to the other. -/
theorem exists_linearEquiv_slRep {N K : ℕ} (hN : 2 ≤ N)
    (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) {M : Type*} [AddCommGroup M]
    [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} (h : IsIntegrableHighestWeight N K w ρ v) :
    ∃ e : slModule hN w ≃ₗ[ℂ] M, (∀ z u, e ((slRep hN w).toLieHom z u) = ρ.toLieHom z (e u)) ∧
      e (slHighestVector hN w) = v := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨-, hv, hpos, hup, hH, hS⟩ := isIntegrableHighestWeight_slRep hN w
  obtain ⟨-, hv', hpos', hup', hH', hS'⟩ := h
  exact AffineLaurent.exists_linearEquiv_highestWeight_sl (slRep hN w) ρ (fun _ _ => rfl)
    (by exact_mod_cast Nat.succ_ne_zero (K + (n + 1))) (fun i => (w.1 i : ℂ)) hv hv'
    (fun f x hf => hpos f hf x) (fun f x hf => hpos' f hf x) (fun i j _ hij => hup i j hij)
    (fun i j _ hij => hup' i j hij) hH hH' hS hS'

/-- At level zero the affine Lie algebra acts on the chosen module by zero. -/
theorem slRep_level_zero (z) (u : slModule le_rfl
    (⟨0, (CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨fun _ => le_rfl, by simp⟩⟩ :
      {w // w ∈ (CartanDatum.typeA (2 - 1)).levelWeights 0})) :
    (slRep le_rfl _).toLieHom z u = 0 := by
  have h : IsIntegrableHighestWeight 2 0 0
      (⟨0, by simp⟩ : AffineLaurent.LevelModule (slTraceForm_lieInvariant 2) (slTraceForm_isSymm 2)
        ((0 : ℕ) : ℂ) ℂ) (1 : ℂ) := by
    refine ⟨?_, one_ne_zero, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i => ?_,
      fun S _ => eq_bot_or_eq_top S⟩
    · exact (CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨fun _ => le_rfl, by simp⟩
    · simp [AffineLaurent.LevelModule.toLieHom]
  obtain ⟨e, he, -⟩ := exists_linearEquiv_slRep le_rfl ⟨0, _⟩ h
  exact e.injective (by rw [he, map_zero]; rfl)

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface in
/-- The origin of the sphere labelled zero at level zero has a vacuum with value one at the
highest weight vector. -/
theorem exists_slVacua_sphere :
    ∃ (P : InsertionData (OnePoint ℂ) Unit)
      (w : {w // w ∈ (CartanDatum.typeA (2 - 1)).levelWeights 0})
      (φ : Module.Dual ℂ (⨂[ℂ] _i : Unit, slModule le_rfl w)),
      φ ∈ slVacua le_rfl P (fun _ => w) ∧
        φ (PiTensorProduct.tprod ℂ fun _ => slHighestVector le_rfl w) ≠ 0 := by
  refine ⟨ConformalBlockTest.origin, ⟨0, (CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨fun _ => le_rfl, by simp⟩⟩, ?_⟩
  set w : {w // w ∈ (CartanDatum.typeA (2 - 1)).levelWeights 0} :=
    ⟨0, (CartanDatum.mem_levelWeights_typeA_iff le_rfl).mpr ⟨fun _ => le_rfl, by simp⟩⟩
  have hne : (PiTensorProduct.tprod ℂ fun _ : Unit => slHighestVector le_rfl w) ≠ 0 := fun h =>
    (isIntegrableHighestWeight_slRep le_rfl w).2.1 (by
      simpa using congrArg (PiTensorProduct.subsingletonEquiv ()) h)
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp hne)
  refine ⟨φ, (Submodule.mem_dualAnnihilator φ).2 fun t ht => ?_, ?_⟩
  · induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, f, c, u, -, -, rfl⟩ := ht
      rw [Fintype.sum_unique,
        show (slRep le_rfl _).toLieHom (AffineLaurent.loop _ _ (c default ⊗ₜ x)) = 0 from
          LinearMap.ext fun v => slRep_level_zero _ v]
      have : PiTensorProduct.map (R := ℂ) (Function.update
          (fun _ : Unit => (LinearMap.id : slModule le_rfl w →ₗ[ℂ] slModule le_rfl w)) default 0) =
          0 :=
        PiTensorProduct.ext (MultilinearMap.ext fun v => by
          simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
            LinearMap.zero_apply]
          exact MultilinearMap.map_coord_zero _ default (by simp))
      rw [this, LinearMap.zero_apply, map_zero]
    | zero => exact map_zero φ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]
  · exact hφ

end CFT.SlVacuaSanity

end
