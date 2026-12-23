import Canon.AlgebraicTopology.HQFT.LatticeState.Sanity
import Canon.AlgebraicTopology.HQFT.LatticeState.Theory
import Canon.Lemmas.ComplementaryLemmas.HQFT.GroundRing
import Canon.Lemmas.ComplementaryLemmas.HQFT.StateSplit
import Canon.Lemmas.DefectTQFT.HQFT.TrivialTheory
import Mathlib.Topology.Separation.Connected

noncomputable section

open Set Topology Topology.CWComplex HQFT
open scoped Manifold TensorProduct DirectSum

universe u v

namespace LatticeStateTheorySanity

open LatticeStateSanity ComplementaryLemmas

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

section HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Characterisation (`Â(M) ⊆ A(M)`): if the lattice state module vanishes, so does `Â(M)`. -/
theorem subsingleton_space [Finite π] {h : IsNonDegenerateAlgebra 𝒜}
    (H : NonDegenerateLatticeHQFT.{u} h X x) (M : XManifold.{u} X x 1)
    [CWComplex (univ : Set M.M)] (d : M.OrientedCWDecomposition)
    [Subsingleton (d.latticeStateModule 𝒜 H.fundamentalGroupEquiv.toMonoidHom)] :
    Subsingleton (H.space M) :=
  ⟨fun _ _ => H.stateMap_injective M d (Subsingleton.elim _ _)⟩

/-- Degenerate case (`Â(∅) = A(∅) = K`): for empty `M` the inclusion `Â(M) → A(M)` is a
bijection, from `stateMap_empty`, the unit isomorphism `Â(∅) ≅ K` of the HQFT and the unique
enriched system of `∅` (`nonempty_unique_of_isEmpty`). -/
theorem stateMap_bijective_of_isEmpty [Finite π] {h : IsNonDegenerateAlgebra 𝒜}
    (H : NonDegenerateLatticeHQFT.{u} h X x) (M : XManifold.{u} X x 1)
    [CWComplex (univ : Set M.M)] (d : M.OrientedCWDecomposition) (hM : IsEmpty M.M) :
    Function.Bijective (H.stateMap M d) := by
  refine ⟨H.stateMap_injective M d, fun y => ?_⟩
  obtain ⟨hu⟩ := nonempty_unique_of_isEmpty hM
  have : IsEmpty (cell (univ : Set M.M) 1) := ⟨fun e => hM.elim (map 1 e 0)⟩
  let s : M.CharacteristicEnrichedSystem := default
  refine ⟨(H.unitIso M hM).symm (PiTensorProduct.isEmptyEquiv _ (y s)), ?_⟩
  rw [H.stateMap_empty M d hM s, LinearEquiv.apply_symm_apply]
  refine DFinsupp.ext fun t => ?_
  obtain rfl : t = s := Subsingleton.elim t s
  rw [DirectSum.lof_apply]
  apply (PiTensorProduct.isEmptyEquiv (cell (univ : Set M.M) 1)).injective
  rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one]

open scoped Classical in
/-- The product of two states is computed in the algebra. If the states of `a ∈ Â(M)` and
`b ∈ Â(N)` are tensors of elements of `L`, in the summands of the restrictions `sM` and `sN` of an
enriched system `s` on `M ⊔ N`, then the state of `a ⊗ b ∈ Â(M ⊔ N)` is the tensor of all of these
elements, in the summand of `s`. -/
theorem stateMap_tensorIso_symm [Finite π] {h : IsNonDegenerateAlgebra 𝒜}
    (H : NonDegenerateLatticeHQFT.{u} h X x) {M N P : XManifold.{u} X x 1}
    [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)]
    {D : M.DisjointUnion N P} {dM : M.OrientedCWDecomposition} {dN : N.OrientedCWDecomposition}
    {dP : P.OrientedCWDecomposition} (hD : IsDisjointUnionDecomposition D dM dN dP)
    (s : P.CharacteristicEnrichedSystem) (sM : M.CharacteristicEnrichedSystem)
    (sN : N.CharacteristicEnrichedSystem)
    (v : ∀ a, 𝒜 (H.fundamentalGroupEquiv (s.1.induced (a, dP.positive a))))
    (vM : ∀ b, 𝒜 (H.fundamentalGroupEquiv (sM.1.induced (b, dM.positive b))))
    (vN : ∀ b, 𝒜 (H.fundamentalGroupEquiv (sN.1.induced (b, dN.positive b))))
    (hM : ∀ a b, IsEdgeImage D.i (a, dP.positive a) (b, dM.positive b) →
      s.1.induced (a, dP.positive a) = sM.1.induced (b, dM.positive b) ∧ (vM b : L) = v a)
    (hN : ∀ a b, IsEdgeImage D.j (a, dP.positive a) (b, dN.positive b) →
      s.1.induced (a, dP.positive a) = sN.1.induced (b, dN.positive b) ∧ (vN b : L) = v a)
    (hωM : ∀ (b : M.baseVertices) (a : P.baseVertices), (a.1.1 : P.M) = D.i b.1.1 →
      s.1.ω a = sM.1.ω b)
    (hωN : ∀ (b : N.baseVertices) (a : P.baseVertices), (a.1.1 : P.M) = D.j b.1.1 →
      s.1.ω a = sN.1.ω b)
    (a : H.space M) (b : H.space N)
    (ha : H.stateMap M dM a = DirectSum.lof K _ _ sM (PiTensorProduct.tprod K vM))
    (hb : H.stateMap N dN b = DirectSum.lof K _ _ sN (PiTensorProduct.tprod K vN)) :
    H.stateMap P dP ((H.tensorIso D).symm (a ⊗ₜ b)) =
      DirectSum.lof K _ _ s (PiTensorProduct.tprod K v) := by
  have hs := LinearMap.congr_fun (H.stateMap_tensor hD) ((H.tensorIso D).symm (a ⊗ₜ b))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, ha, hb] at hs
  refine (latticeStateSplit hD 𝒜 H.fundamentalGroupEquiv.toMonoidHom).injective (hs.trans ?_)
  exact (latticeStateSplit_lof_tprod hD H.fundamentalGroupEquiv.toMonoidHom s sM sN v vM vN hM hN
    hωM hωN).symm

/-- The target must be path connected: two points are not the target of a lattice theory, although
all their loops are trivial. -/
theorem isEmpty_bool [Finite π] (h : IsNonDegenerateAlgebra 𝒜) :
    IsEmpty (NonDegenerateLatticeHQFT.{u} h Bool true) := by
  refine ⟨fun H => ?_⟩
  have := H.isEilenbergMacLaneOne.pathConnectedSpace
  have := PreconnectedSpace.trivial_of_discrete (X := Bool)
  exact Bool.false_ne_true (Subsingleton.elim _ _)

end HQFT

section GroundRing

variable {K : Type*} [CommRing K]

/-- The point is a `K(1, 1)`. -/
theorem isEilenbergMacLaneOne_punit : IsEilenbergMacLaneOne PUnit.{1} PUnit.{1} where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv _ := ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩
  exists_contractible_cover := ⟨PUnit, inferInstance, id, IsCoveringMap.of_discreteTopology _,
    inferInstance⟩

/-- The identification `π₁(pt)ᵐᵒᵖ ≅ 1` of the point. -/
def fundamentalGroupEquivPUnit : (FundamentalGroup PUnit.{1} PUnit.unit)ᵐᵒᵖ ≃* PUnit.{1} :=
  ⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

open scoped Classical in
/-- The lattice theory of the ground ring over the point: `Â(M) = K` is the line of the tensor of
units in `A(M)`, and every `τ(W)` is the identity of `K`. -/
def groundRingLatticeHQFT : NonDegenerateLatticeHQFT.{0}
    (GroundRing.isNonDegenerateAlgebra (K := K)) PUnit.{1} PUnit.unit where
  toHQFT := DefectTQFT.trivialHQFT PUnit.{1} PUnit.unit 1 K
  isEilenbergMacLaneOne := isEilenbergMacLaneOne_punit
  fundamentalGroupEquiv := fundamentalGroupEquivPUnit
  stateMap _ _ d := LinearMap.toSpanSingleton K _
    (GroundRing.unitState (K := K) d _ (GroundRing.trivialCharacteristic fun _ => rfl))
  stateMap_injective _ _ d := (GroundRing.bijective_toSpanSingleton_unitState (K := K) d _ _).injective
  range_stateMap _ _ _ _ d₀ d₁ _ _ hP _ := by
    have h₁ := (GroundRing.bijective_toSpanSingleton_unitState (K := K) d₁
      fundamentalGroupEquivPUnit.toMonoidHom (GroundRing.trivialCharacteristic fun _ => rfl)).surjective
    refine (LinearMap.range_eq_top.2 h₁).trans (LinearMap.range_eq_top.2 fun z => ?_).symm
    obtain ⟨r, rfl⟩ := h₁ z
    exact ⟨r • GroundRing.unitState d₀ _ (GroundRing.trivialCharacteristic fun _ => rfl),
      (map_smul _ _ _).trans (congrArg (r • ·)
        (GroundRing.latticeCobordismMap_unitState hP _ (fun _ => rfl) _ _))⟩
  stateMap_τ _ _ _ _ _ _ _ _ hP := LinearMap.ext_ring ((one_smul K _).trans
    ((congrArg _ (one_smul K _)).trans
      (GroundRing.latticeCobordismMap_unitState hP _ (fun _ => rfl) _ _)).symm)
  stateMap_empty M _ d hM s v := by
    let A (s : M.CharacteristicEnrichedSystem) : Type _ := d.stateModule
      (fun _ : Unit => (⊤ : Submodule K K)) fundamentalGroupEquivPUnit.toMonoidHom s.1
    obtain rfl : s = GroundRing.trivialCharacteristic fun _ => rfl :=
      Subtype.ext (GroundRing.enriched_eq _ _)
    refine (map_smul (DirectSum.lof K _ A _) (show K from v) _).symm.trans ?_
    exact congrArg (fun w => DirectSum.lof K _ A _ ((show K from v) •
      PiTensorProduct.tprod K w)) (funext fun e => hM.elim (map 1 e 0))
  stateMap_tensor hD := LinearMap.ext_ring (by
    refine (congrArg _ (one_smul K _)).trans ((latticeStateSplit_lof_tprod hD _ _
      (GroundRing.trivialCharacteristic fun _ => rfl) (GroundRing.trivialCharacteristic fun _ => rfl)
      _ (fun _ => ⟨1, Submodule.mem_top⟩) (fun _ => ⟨1, Submodule.mem_top⟩)
      (fun _ _ _ => ⟨Subsingleton.elim _ _, rfl⟩) (fun _ _ _ => ⟨Subsingleton.elim _ _, rfl⟩)
      (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _).trans ?_)
    exact (congrArg₂ _ (one_smul K _) (one_smul K _)).symm)

end GroundRing

end LatticeStateTheorySanity

end
