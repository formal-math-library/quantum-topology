/-
The invariant of the category of a quantum group at a level, computed in a unitary model.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedInvariant
import Canon.Bridge.Proofs.ReshetikhinTuraev.EquivalenceSurgery
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelEquivalence

/-!
# The invariant of a level in a unitary model

A braided linear equivalence of modular categories with positive dimensions carries the
multiplicative values of closed oriented 3-manifolds over.  The category of the quantum group of a
simple Lie algebra at a level, `k = 0` included, has a unitary model with positive dimensions, so
its Reshetikhin–Turaev invariants are the values of the surgery formula in this model, where the
weighted colouring sums of doubles are positive semidefinite.

## Main results

* `Canon.IsMultiplicativeReshetikhinTuraevValue.map_equivalence`: the values agree.
* `ReshetikhinTuraev.isInvariant_iff_of_equivalence`: invariants from a model.
* `ReshetikhinTuraev.exists_unitaryModel_quantumGroupCategory`: the model of a level.
-/

noncomputable section

open QuantumGroup CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

universe v₁ v₂ u₁ u₂

namespace Canon

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [RibbonCategory U] [IsModularCategory ℂ U] [Fintype (SimpleClass U)]
  {Q : Type u₂} [Category.{v₂} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsModularCategory ℂ Q] [Fintype (SimpleClass Q)]

/-- A braided linear equivalence of modular categories with positive dimensions carries the
multiplicative values over. -/
theorem IsMultiplicativeReshetikhinTuraevValue.map_equivalence (F : U ⥤ Q) [F.Braided]
    [F.IsEquivalence] [F.Additive] [F.Linear ℂ] (hpU : HasPositiveDimensions U)
    (hpQ : HasPositiveDimensions Q) {M : ClosedOrientedManifold 3} {D x : ℂ}
    (hx : IsMultiplicativeReshetikhinTuraevValue ℂ U D M x) :
    IsMultiplicativeReshetikhinTuraevValue ℂ Q D M x := by
  obtain ⟨hD, n, N, y, hM, hN, rfl⟩ := hx
  have hD' : D ^ 2 = sphericalDim ℂ Q :=
    hD.trans (sphericalDim_eq_of_equivalence F hpU hpQ).symm
  refine ⟨hD', n, N, y, hM, fun i => ?_, rfl⟩
  have := (hN i).connectedSpace
  obtain ⟨z, hz⟩ :=
    Modular.exists_isReshetikhinTuraevValue (C := Q) (N i).carrier (N i).orientation hD'
  exact (hN i).eq_of_equivalence F hpU hpQ hz ▸ hz

end Canon

namespace ReshetikhinTuraev

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]

/-- The invariants of a modular category whose simple objects have positive dimensions are the
multiplicative values of every braided linear equivalent category with positive dimensions. -/
theorem isInvariant_iff_of_equivalence {Q : Type u₂} [Category.{v₂} Q] [Preadditive Q]
    [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} (hmod : TensorCat.IsModular ℂ θ)
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    (hpU : Canon.HasPositiveDimensions U) (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear ℂ] [Finite (Canon.SimpleClass U)] :
    Canon.sphericalDim ℂ U = TensorCat.premodularDim ℂ θ ∧
      ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
        ∀ (M : BordismB.ClosedOrientedManifold 3) (z : ℂ),
          IsInvariant ℂ θ D M.carrier M.orientation z ↔
            Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U D M.toOther z := by
  classical
  have hF : TensorCat.IsFusion ℂ Q := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ Q := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory Q :=
    { toRightRigidCategory := ‹RightRigidCategory Q›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  have hrib := hmod.1.2
  let := TensorCat.toOtherRibbonCategory θ hrib
  have : Canon.IsModularCategory ℂ Q := hmod.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := Q)
  have : Fintype (Canon.SimpleClass Q) := Fintype.ofFinite _
  have : Fintype (Canon.SimpleClass U) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist Q = θ := Iso.ext (NatTrans.ext rfl)
  have hsimple : ∀ X : Q, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hpQ : Canon.HasPositiveDimensions Q := fun X hX => by
    obtain ⟨r, hr, hd⟩ := hpos X hX
    refine ⟨r, hr, ?_⟩
    rw [TensorCat.catDim_toOtherRibbonCategory _ hrib X, ← hd]
    exact (TensorCat.endScalar_smul_id_eq hF.unit_end (TensorCat.ribbonDim _ X)).symm
  have hdim : Canon.sphericalDim ℂ Q = TensorCat.premodularDim ℂ θ :=
    TensorCat.otherSphericalDim_eq ℂ hrib hmod.1
  have hdimU : Canon.sphericalDim ℂ U = TensorCat.premodularDim ℂ θ :=
    (Canon.sphericalDim_eq_of_equivalence F hpU hpQ).symm.trans hdim
  refine ⟨hdimU, fun D hD M z => ?_⟩
  have hDQ : D ^ 2 = Canon.sphericalDim ℂ Q := hD.trans hdim.symm
  have hU : ∀ (N N' : Canon.ClosedOrientedManifold 3) (y y' : ℂ),
      Canon.AreOrientedHomeomorphic N.orientation N'.orientation →
      Canon.IsReshetikhinTuraevValue ℂ Q D N.orientation y →
      Canon.IsReshetikhinTuraevValue ℂ Q D N'.orientation y' → y = y' :=
    fun _ _ _ _ h hy hy' =>
      Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy'
  obtain ⟨x, hx⟩ := Canon.IsMultiplicativeReshetikhinTuraevValue.exists_of_connected
    (C := U) (hD.trans hdimU.symm) (fun Y hY => by
      have := hY
      obtain ⟨y, hy⟩ := Canon.Modular.exists_isReshetikhinTuraevValue Y.carrier Y.orientation
        (hD.trans hdimU.symm)
      exact ⟨Y, y, .refl _, hy⟩) M.toOther
  rw [← htw] at hmod ⊢
  rw [isInvariant_iff_multiplicativeValue hDQ hmod hsimple M z]
  refine ⟨fun hz => ?_, fun hz => hz.map_equivalence F hpU hpQ⟩
  rwa [Canon.IsMultiplicativeReshetikhinTuraevValue.unique hU hz (hx.map_equivalence F hpU hpQ)]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The unitary model of a level.**  For the category of the quantum group of a simple Lie
algebra at a level, `k = 0` included, with a modular structure of the R-matrix, there is a unitary
modular category with positive dimensions and the same dimension whose multiplicative values are
the Reshetikhin–Turaev invariants of the category. -/
theorem exists_unitaryModel_quantumGroupCategory (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ)
    (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
      𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ) :
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U) (_ : MonoidalCategory U)
      (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U) (_ : RigidCategory U)
      (_ : BraidedCategory U) (_ : Canon.RibbonCategory U) (_ : Canon.IsModularCategory ℂ U)
      (_ : Finite (Canon.SimpleClass U)),
      Canon.IsUnitary U ∧ Canon.HasPositiveDimensions U ∧
        Canon.sphericalDim ℂ U = TensorCat.premodularDim ℂ θ ∧
        ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ →
          ∀ (M : BordismB.ClosedOrientedManifold 3) (z : ℂ),
            IsInvariant ℂ θ D M.carrier M.orientation z ↔
              Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U D M.toOther z := by
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, G, _, hU, hpU, _, _, _, -, hpos⟩ :=
    exists_unitaryEquivalence_quantumGroupCategory C hC k s hs hθ hmod
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := U)
  exact ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, this, hU, hpU,
    isInvariant_iff_of_equivalence hmod hpos hpU G⟩

end ReshetikhinTuraev

end
