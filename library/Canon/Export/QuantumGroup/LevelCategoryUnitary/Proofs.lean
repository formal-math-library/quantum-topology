/-
The proof that the level categories of simple Lie algebras are unitary.
-/
import Canon.Export.QuantumGroup.LevelCategoryUnitary.Statements
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelEquivalence
import Canon.Bridge.Proofs.TensorCat.PositiveTwist
import Canon.Bridge.Proofs.TensorCat.Unitary
import Canon.Lemmas.TensorCat.CStar.PositiveRibbon
import Canon.TensorCat.LowRankClassification.Proofs.QuantumGroupModular

/-!
# The level categories of simple Lie algebras are unitary: the proof

The category of the quantum group at a level has a unitary model with positive dimensions and the
same twist, which is unitary.  The simple objects of the model go to the indecomposable tilting
modules of the alcove, which are labelled by the dominant weights of the level.
-/

noncomputable section

namespace Export

open QuantumGroup CategoryTheory MonoidalCategory TensorCat

/-- The simple objects of the category of a quantum group at a level correspond to the dominant
weights of the level. -/
theorem exists_simpleClass_equiv_levelWeights {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index))) :
    ∃ e : TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)) ≃ C.levelWeights k,
      ∀ (S : Tilting.quantumGroupCategory C (s ^ C.index)) (_ : Simple S),
        Tilting.quantumGroupCategory.HasHighestWeight C (s ^ C.index)
          (e (TensorCat.SimpleClass.mk S) : I → ℤ) S := by
  have hα := Tilting.alcove_lacingNumber_mul_eq_levelWeights C hC k
  obtain ⟨-, hS, hI, hE⟩ :=
    Tilting.quantumGroupCategory.isFusion_of_eq_exp C hC (Nat.le_add_left _ k) hs
  rw [hα] at hS hI hE
  choose T hT using fun x : C.levelWeights k => (hS x.1 x.2).1
  have hsimple : ∀ x, Simple ((Tilting.quantumGroupCategory.functor C (s ^ C.index)).obj (T x)) :=
    fun x => (hS x.1 x.2).2 _ (hT x)
  let φ : C.levelWeights k →
      TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)) :=
    fun x => Quotient.mk _ ⟨_, hsimple x⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => Subtype.ext
      (hI x.1 x.2 y.1 y.2 (T x) (T y) (hT x) (hT y) (Quotient.exact h)), fun a => ?_⟩
    induction a using Quotient.ind with | _ X =>
    obtain ⟨x, hx, T', hT', ⟨e⟩⟩ := hE X.1 X.2
    obtain ⟨e'⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C
      (s ^ C.index) hC.1 (hT ⟨x, hx⟩) hT'
    exact ⟨⟨x, hx⟩, Quotient.sound ⟨(Tilting.quantumGroupCategory.functor C (s ^ C.index)).mapIso
      ((Tilting.quantumGroupCategory.tilting C (s ^ C.index)).isoMk e') ≪≫ e.symm⟩⟩
  refine ⟨(Equiv.ofBijective φ hφ).symm, fun S _ => ?_⟩
  obtain ⟨f⟩ :=
    Quotient.exact ((Equiv.ofBijective φ hφ).apply_symm_apply (TensorCat.SimpleClass.mk S))
  exact ⟨_, hT _, ⟨f.symm⟩⟩

/-- The level categories of simple Lie algebras are unitary modular.

Route: the unitary model of the level, `exists_unitaryEquivalence_quantumGroupCategory`, with
its dagger multiplied by signs (`exists_isUnitaryModular_of_other`), for which the twist is unitary;
the simple objects are carried to the indecomposable tilting modules of the alcove, which is the set
of dominant weights of the level. -/
theorem exists_levelCategory_isUnitaryModular_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (κ : ℕ) (hκ : C.dualCoxeterNumber ≤ κ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
        𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))),
      Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ ∧
      ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U)
        (_ : MonoidalCategory U) (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U)
        (_ : RigidCategory U) (_ : BraidedCategory U) (_ : TensorCat.IsFusion ℂ U)
        (_ : TensorCat.DaggerCategory U) (η : 𝟭 U ≅ 𝟭 U)
        (F : U ⥤ Tilting.quantumGroupCategory C (s ^ C.index)) (_ : F.Braided),
        TensorCat.IsUnitaryModular U ∧ TensorCat.IsModular ℂ η ∧
        (∀ X : U, TensorCat.DaggerCategory.dagger (η.hom.app X) = η.inv.app X) ∧
        (∀ X : U, Simple X → ∃ d : ℝ, 0 < d ∧ TensorCat.ribbonScalarDim ℂ η X = (d : ℂ)) ∧
        F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
        (∀ X : U, F.map (η.hom.app X) = θ.hom.app (F.obj X)) ∧
        Finite (TensorCat.SimpleClass U) ∧
        ∃ e : TensorCat.SimpleClass U ≃ C.levelWeights (κ - C.dualCoxeterNumber),
          ∀ (X : U) [Simple X], Tilting.quantumGroupCategory.HasHighestWeight C (s ^ C.index)
            (e (TensorCat.SimpleClass.mk X) : I → ℤ) (F.obj X) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  rw [Nat.add_sub_cancel]
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)) := by rw [hs, Nat.cast_add]
  obtain ⟨b, r, θ, hθ, hmodQ⟩ :=
    Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular C hC _ hκ s hs
  refine ⟨b, r, θ, hθ, ?_⟩
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, G, _, ⟨S⟩, hpos, hG, hGa, hGl, hGθ, -⟩ :=
    ReshetikhinTuraev.exists_unitaryEquivalence_quantumGroupCategory C hC k s hs' hθ hmodQ
  let _ : IsFusion ℂ U := IsFusion.of_otherFusionCategory ℂ U
  obtain ⟨_, _⟩ := exists_isUnitaryModular_of_other S
  have : IsCStarFusion U := FurtherNotions.isCStarFusion U
  have hmodU := isModular_of_otherModular ℂ (C := U)
  obtain ⟨e, he⟩ := exists_simpleClass_equiv_levelWeights C hC k s hs
  refine ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, otherTwist U, G,
    inferInstance, inferInstance, hmodU, fun X => hmodU.dagger_twist X, fun X hX => ?_, hG, hGa,
    hGl, hGθ, hmodU.2.1,
    (SimpleClass.equivOfEquivalence G.asEquivalence).trans e, fun X hX => ?_⟩
  · obtain ⟨d, hd, h⟩ := (isPositiveTwist_otherTwist hpos).2 (SimpleClass.mk X)
    obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso (X := X)
    exact ⟨d, hd, (ribbonScalarDim_eq_of_iso ℂ (otherTwist U) f.symm).trans h⟩
  · exact he (G.obj X) (simple_obj G X)

end Export
