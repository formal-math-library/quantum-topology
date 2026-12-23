/-
The unitary model of Blanchet's category `H^{N,K}`.
-/
import Canon.Bridge.Proofs.Homfly.UnitaryDescent
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelEquivalence
import Canon.Homfly.SUNSkein
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.QuantumGroup.LevelArithmetic
import Canon.Lemmas.ReshetikhinTuraev.InvariantTransfer
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Canon.Lemmas.TensorCat.AdditiveExtension
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.ModularFull
import Canon.Lemmas.Tilting.TypeA.VectorObject
import Canon.TensorCat.AdditiveCompletion
import Canon.Verlinde.ChernSimons.Proofs.Category

/-!
# The unitary model of `H^{N,K}`

At `s = exp(πi/(N+K))` the evaluation at the vector object carries `H^{N,K}`, completed under
finite direct sums, onto the quantum group category of `sl_N` at level `K`: morphisms negligible
in the skein die in the unitary model of that category, and a braided functor out of a modular
category is fully faithful.

## Main results

* `Homfly.exists_unitaryModel_sunSkein`: the equivalence and the model.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB QuantumGroup
open scoped Manifold ContDiff

namespace Homfly

/-- For `x` and `s` of level `K`, the completion of `H^{N,K}` is equivalent to the quantum group
category of `sl_N` with the same dimension, Gauss sums and invariants, and to a unitary modular
category with positive dimensions. -/
theorem exists_unitaryModel_sunSkein (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)))
    (hx : (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K))))
    (C : CartanDatum (Fin (N - 1))) (hC : C.cartan = CartanMatrix.A (N - 1))
    (hd : ∀ i, C.d i = 1) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    TensorCat.IsModular ℂ θ →
    Nat.card (TensorCat.SimpleClass H) = Nat.card (YoungDiagram.admissible N K) →
    (∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)))
      (_ : RightRigidCategory (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)))
      (θQ : 𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index)) ≅
        𝟭 (Tilting.quantumGroupCategory C (x⁻¹ ^ C.index))),
      Tilting.quantumGroupCategory.IsRMatrixRibbon C x⁻¹ θQ ∧ TensorCat.IsModular ℂ θQ ∧
      TensorCat.premodularDim ℂ θ = TensorCat.premodularDim ℂ θQ ∧
      (∀ ε, TensorCat.gaussSum ℂ θ ε = TensorCat.gaussSum ℂ θQ ε) ∧
      ∀ (d : ℂ) (M : ClosedOrientedManifold 3) (z : ℂ),
        ReshetikhinTuraev.IsInvariant ℂ θ d M.carrier M.orientation z ↔
          ReshetikhinTuraev.IsInvariant ℂ θQ d M.carrier M.orientation z) ∧
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U) (_ : MonoidalCategory U)
      (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U) (_ : RigidCategory U)
      (_ : BraidedCategory U) (_ : Canon.RibbonCategory U) (_ : Canon.IsModularCategory ℂ U)
      (E : U ⥤ H) (_ : E.Braided),
      Canon.IsUnitary U ∧ Canon.HasPositiveDimensions U ∧
        E.IsEquivalence ∧ E.Additive ∧ E.Linear ℂ ∧
        ∀ X : H, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r := by
  intro H θ hmodH hcardH
  obtain rfl := CartanDatum.eq_typeA_of_cartan_eq C hC hd
  have hN1 : 1 ≤ N - 1 := by omega
  have hsimple : (CartanDatum.typeA (N - 1)).IsSimple := CartanDatum.isSimple_typeA hN1
  have hs0 : ((x⁻¹ : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I /
      ((CartanDatum.typeA (N - 1)).lacingNumber *
        (K + (CartanDatum.typeA (N - 1)).dualCoxeterNumber) *
          (CartanDatum.typeA (N - 1)).index)) := by
    rw [Units.val_inv_eq_inv_val, hx, ← Complex.exp_neg,
      CartanDatum.typeA_lacingNumber hN1, CartanDatum.typeA_dualCoxeterNumber,
      CartanDatum.index_typeA, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    congr 1
    rw [show ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) by omega]
    push_cast
    ring
  obtain ⟨bQ, rQ, pQ, θQ, hθQ, hmodQ, hfinQ, eQ, -⟩ :=
    Verlinde.exists_levelCategory (CartanDatum.typeA (N - 1)) hsimple K x⁻¹ hs0
  let Q := Tilting.quantumGroupCategory (CartanDatum.typeA (N - 1))
    (x⁻¹ ^ (CartanDatum.typeA (N - 1)).index)
  obtain ⟨X, hX, hskein, htwist, hdim, ν, ν', hA, h1, hν⟩ :=
    Tilting.quantumGroupCategory.exists_vectorObject N K hN hK x s hs hx
      (CartanDatum.typeA (N - 1)) hC hd hθQ
  have hfusQ : TensorCat.IsFusion ℂ Q := hmodQ.1.1
  have := hfusQ.monoidalPreadditiveB
  have : MonoidalLinear ℂ Q := hfusQ.monoidalLinear
  let Dc : LinearMonoidalCat.{0, 0, 1} ℂ := { carrier := Q }
  obtain ⟨G, iG, hG, hG', hGtw, ⟨e⟩⟩ :=
    CouponSkeinCategory.exists_evaluationFunctor (D := Q) hmodQ.1.2 hskein htwist hdim ν ν' hA
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, E, iE, hU, hpU, hE, hE', hE'', hEtw, hpos⟩ :=
    ReshetikhinTuraev.exists_unitaryEquivalence_quantumGroupCategory
      (CartanDatum.typeA (N - 1)) hsimple K x⁻¹ hs0 hθQ hmodQ
  have hxn : ‖(x : ℂ)‖ = 1 := by
    rw [hx, Complex.norm_exp]
    simp [Complex.div_re]
  have hsn : ‖(s : ℂ)‖ = 1 := by
    rw [hs, Complex.norm_exp]
    simp [Complex.div_re]
  let : BraidedCategory Dc := bQ
  let : RightRigidCategory Dc := rQ
  let : Limits.HasFiniteBiproducts Dc := pQ
  obtain ⟨L, iL, hL, hL', hL'', hLtw⟩ :=
    SUNSkeinCategory.exists_lift_of_unitary (D := Dc) hN x s hxn hsn hU hpU hmodQ E hEtw G
      hGtw e hX ν ν' hA h1 hν
  obtain ⟨F, iF, hF, hF', hF'', hFtw⟩ :=
    TensorCat.exists_additiveExtension (D := Dc) L hLtw
  obtain ⟨hfull, hfaith⟩ := hmodH.full_of_braided hmodQ F
  have hcard : Nat.card (TensorCat.SimpleClass H) = Nat.card (TensorCat.SimpleClass Dc) := by
    rw [hcardH, YoungDiagram.natCard_admissible hN]
    exact Nat.card_congr eQ
  obtain ⟨-, hdimH, hgauss, hinv⟩ :=
    ReshetikhinTuraev.exists_simpleClassEquiv_isInvariant_iff hmodH hmodQ F hFtw hcard
  let _ : Fintype (TensorCat.SimpleClass Dc) := Fintype.ofFinite _
  have : Finite (TensorCat.SimpleClass H) := hmodH.2.1
  have : TensorCat.IsFusion ℂ H := hmodH.1.1
  have : TensorCat.IsFusion ℂ Dc := hfusQ
  have : F.IsEquivalence := TensorCat.isEquivalence_of_card_simpleClass_eq ℂ F hcard
  let _ : F.asEquivalence.functor.Braided := iF
  let _ : F.asEquivalence.inverse.Braided := TensorCat.inverseBraided F.asEquivalence
  have : F.asEquivalence.functor.Additive := hF
  have : F.asEquivalence.functor.Linear ℂ := hF'
  have : F.asEquivalence.inverse.Additive := Equivalence.inverse_additive F.asEquivalence
  have : F.asEquivalence.inverse.Linear ℂ := F.asEquivalence.inverseLinear ℂ
  refine ⟨⟨bQ, rQ, θQ, hθQ, hmodQ, hdimH, hgauss, hinv⟩, U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, E ⋙ F.asEquivalence.inverse, inferInstance, hU,
    hpU, inferInstance, inferInstance, inferInstance, fun Y hY => ?_⟩
  have : Simple (F.obj Y) := simple_obj F Y
  obtain ⟨r, hr, hd'⟩ := hpos (F.obj Y) inferInstance
  exact ⟨r, hr, (TensorCat.ribbonScalarDim_map ℂ F hFtw Y).symm.trans hd'⟩

end Homfly

end
