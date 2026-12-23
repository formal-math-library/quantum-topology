/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.LatticeState
import Canon.Lemmas.ComplementaryLemmas.GroundRingAlgebra
import Canon.Lemmas.ComplementaryLemmas.HQFT.GroupRingAmplitude
import Mathlib.RingTheory.PiTensorProduct

/-!
# The lattice state modules and maps of the ground ring

The ground ring `K` is a non-degenerate algebra over the trivial group.  All its amplitudes send the
tensor of units to the tensor of units.  If every loop in the target is trivial, a curve has at most
one characteristic enriched system: its lattice state module is the line of the tensor of units, and
the lattice map of a surface over the base point sends the tensor of units to the tensor of units.

## Main results

* `ComplementaryLemmas.GroundRing.amplitude_one`: the amplitudes of the ground ring keep the tensor of
  units.
* `ComplementaryLemmas.GroundRing.latticeCobordismMap_unitState`: its lattice maps keep the tensor of
  units.
-/

open Set Topology Topology.CWComplex HQFT
open scoped TensorProduct DirectSum

universe u v

noncomputable section

namespace ComplementaryLemmas.GroundRing

variable {K : Type*} [CommRing K]

/-- The amplitudes of the ground ring send the tensor of units to the tensor of units. -/
theorem amplitude_one {k₀ m k₁ : ℕ} (d : FlagData k₀ m k₁) (g : Fin m → Unit) (g₁ : Fin k₁ → Unit) :
    (isNonDegenerateAlgebra (K := K)).amplitude d g g₁ (PiTensorProduct.tprod K fun _ => 1) =
      PiTensorProduct.tprod K fun _ => 1 := by
  have happ : Fin.append (fun _ : Fin 1 => (1 : K)) (fun _ : Fin 1 => (1 : K)) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  have hpair (n : ℕ) : (List.ofFn fun _ : Fin n => DirectSum.of (fun n => ⨂[K]^n K) 2
      (PiTensorProduct.tprod K fun _ => 1)).prod =
        DirectSum.of (fun n => ⨂[K]^n K) (n * 2) (PiTensorProduct.tprod K fun _ => 1) :=
    LatticeAmplitude.prod_of_tprod_pair fun _ => 1
  simp only [IsNonDegenerateAlgebra.amplitude, LinearMap.comp_apply, canonicalElement_eq,
    TensorProduct.map_tmul, Submodule.coe_subtype, LinearEquiv.coe_coe,
    PiTensorProduct.subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
    TensorPower.tprod_mul_tprod, LinearMap.mulRight_apply, DirectSum.lof_eq_of, happ, hpair]
  have hw (n m : ℕ) : Fin.append (fun _ : Fin n => (1 : K)) (fun _ : Fin m => (1 : K)) =
      fun _ => 1 := funext fun i => Fin.addCases (fun _ => Fin.append_left _ _ _)
        (fun _ => Fin.append_right _ _ _) i
  simp only [DirectSum.of_mul_of, TensorPower.tprod_mul_tprod, hw]
  rw [← DirectSum.lof_eq_of K, DirectSum.component.lof_self, PiTensorProduct.lift.tprod]
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  refine Eq.trans (congrArg (· • _) ?_) (one_smul K _)
  rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  refine Finset.prod_eq_one fun c _ => ?_
  refine (regularTrace_apply _).trans ((mul_one _).trans ?_)
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  exact List.prod_eq_one fun a ha => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    rfl

/-- A tensor power of the ground ring is the line of the tensor of units. -/
theorem bijective_toSpanSingleton {ι : Type*} [Finite ι] :
    Function.Bijective (LinearMap.toSpanSingleton K (⨂[K] _ : ι, (⊤ : Submodule K K))
      (PiTensorProduct.tprod K fun _ => ⟨1, Submodule.mem_top⟩)) := by
  have := Fintype.ofFinite ι
  let e : (⨂[K] _ : ι, (⊤ : Submodule K K)) ≃ₗ[K] K :=
    PiTensorProduct.congr (fun _ => Submodule.topEquiv) ≪≫ₗ
      (PiTensorProduct.constantBaseRingEquiv ι K).toLinearEquiv
  have he : LinearMap.toSpanSingleton K (⨂[K] _ : ι, (⊤ : Submodule K K))
      (PiTensorProduct.tprod K fun _ => ⟨1, Submodule.mem_top⟩) = e.symm.toLinearMap := by
    refine LinearMap.ext_ring (e.injective ?_)
    simp [e, PiTensorProduct.constantBaseRingEquiv_tprod]
  rw [he]
  exact e.symm.bijective

section Target

variable {X : Type v} [TopologicalSpace X] {x : X} [Subsingleton (FundamentalGroup X x)ᵐᵒᵖ]

/-- Without loops in the target every enriched system is trivial. -/
theorem enriched_eq {Y : Type*} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
    {B : BaseVertices (univ : Set Y)}
    (s t : EnrichedPiSystem (univ : Set Y) (FundamentalGroup X x)ᵐᵒᵖ B) : s = t := by
  obtain ⟨ω, g⟩ := s
  obtain ⟨ω', g'⟩ := t
  obtain rfl : ω = ω' := Subsingleton.elim _ _
  exact congrArg _ (PiSystem.ext fun _ => Subsingleton.elim _ _)

variable (X x) in
/-- The trivial enriched system. -/
def trivialSystem (Y : Type*) [TopologicalSpace Y] [CWComplex (univ : Set Y)]
    (B : BaseVertices (univ : Set Y)) :
    EnrichedPiSystem (univ : Set Y) (FundamentalGroup X x)ᵐᵒᵖ B where
  ω := 1
  system := ⟨1, fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Without loops in the target the trivial system is associated with the constant maps. -/
theorem isAssociatedMap_trivialSystem {Y : Type*} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
    {B : BaseVertices (univ : Set Y)} {f : C(Y, X)} (hf : ∀ y, f y = x) :
    (trivialSystem X x Y B).system.IsAssociatedMap f :=
  ⟨fun _ => hf _, fun _ => Subsingleton.elim _ _⟩

variable {M : XManifold.{u} X x 1} [CWComplex (univ : Set M.M)]

/-- The characteristic enriched system of a curve over the base point. -/
def trivialCharacteristic (hM : ∀ m, M.charMap m = x) : M.CharacteristicEnrichedSystem :=
  ⟨trivialSystem X x _ _, M.charMap, isAssociatedMap_trivialSystem hM, .refl _⟩

open scoped Classical in
/-- The tensor of units in the summand of an enriched system. -/
def unitState (d : M.OrientedCWDecomposition) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* Unit)
    (s : M.CharacteristicEnrichedSystem) :
    d.latticeStateModule (fun _ : Unit => (⊤ : Submodule K K)) φ :=
  DirectSum.lof K _ _ s (PiTensorProduct.tprod K fun _ => ⟨1, Submodule.mem_top⟩)

/-- Without loops in the target the lattice state module of the ground ring is the line of the
tensor of units. -/
theorem bijective_toSpanSingleton_unitState (d : M.OrientedCWDecomposition)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* Unit) (s : M.CharacteristicEnrichedSystem) :
    Function.Bijective (LinearMap.toSpanSingleton K _ (unitState (K := K) d φ s)) := by
  classical
  have : Finite (cell (univ : Set M.M) 1) := .of_equiv _ d.edge
  have h : Function.Bijective (DirectSum.lof K _ (fun s : M.CharacteristicEnrichedSystem =>
      d.stateModule (fun _ : Unit => (⊤ : Submodule K K)) φ s.1) s) :=
    ⟨DirectSum.of_injective _, fun z => ⟨z s, DFinsupp.ext fun t => by
      obtain rfl : t = s := Subtype.ext (enriched_eq _ _)
      exact DirectSum.lof_apply _ _ _⟩⟩
  have he : LinearMap.toSpanSingleton K _ (unitState (K := K) d φ s) =
      DirectSum.lof K _ (fun s : M.CharacteristicEnrichedSystem =>
        d.stateModule (fun _ : Unit => (⊤ : Submodule K K)) φ s.1) s ∘ₗ
          LinearMap.toSpanSingleton K _ (PiTensorProduct.tprod K fun _ => ⟨1, Submodule.mem_top⟩) :=
    LinearMap.ext_ring (by simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      one_smul, unitState])
  rw [he]
  exact h.comp bijective_toSpanSingleton

open scoped Classical in
/-- **The lattice map of the ground ring keeps the tensor of units**, for a surface over the base
point. -/
theorem latticeCobordismMap_unitState {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] [CWComplex (univ : Set W.xBase₀.M)]
    [CWComplex (univ : Set W.xBase₁.M)] {d₀ : W.xBase₀.OrientedCWDecomposition}
    {d₁ : W.xBase₁.OrientedCWDecomposition} {m : ℕ} {P : W.FlagPresentation d₀.k m d₁.k}
    (hP : ExtendsDecompositions P) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* Unit)
    (hW : ∀ w, W.charMap w = x) (s₀ : W.xBase₀.CharacteristicEnrichedSystem)
    (s₁ : W.xBase₁.CharacteristicEnrichedSystem) :
    XSurface.latticeCobordismMap (isNonDegenerateAlgebra (K := K)) P φ (unitState d₀ φ s₀) =
      unitState d₁ φ s₁ := by
  have hs : P.ExtendsEnriched s₀ s₁ (trivialSystem X x _ _) :=
    ⟨hP, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, W.charMap,
      isAssociatedMap_trivialSystem hW, .refl _⟩
  let : Unique {s // P.ExtendsEnriched s₀ s₁ s} := ⟨⟨_, hs⟩, fun _ =>
    Subtype.ext (enriched_eq _ _)⟩
  let : Unique W.xBase₁.CharacteristicEnrichedSystem := ⟨⟨s₁⟩, fun _ =>
    Subtype.ext (enriched_eq _ _)⟩
  rw [unitState, XSurface.latticeCobordismMap, DirectSum.toModule_lof, finsum_unique,
    LinearMap.comp_apply]
  refine congrArg _ ?_
  change XSurface.latticeBlock _ _ _ s₀ s₁ _ = _
  rw [XSurface.latticeBlock, finsum_unique, Nat.card_unique, Nat.card_unique, Nat.div_self one_pos,
    one_smul]
  simp only [enrichedAmplitude, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod, Submodule.coe_subtype, amplitude_one]
  exact congrArg _ (funext fun _ => decompose_apply _ 1)

end Target

end ComplementaryLemmas.GroundRing

end
