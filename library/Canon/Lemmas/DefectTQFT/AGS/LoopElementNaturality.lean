import Canon.Lemmas.DefectTQFT.AGS.TwistInverse
import Canon.Lemmas.AGS.FamilyLift

/-!
# Twist elements of transported loops

The inverse twist element follows a map that intertwines two families of operators, the extension
of a family by a factor on the right and its transport past a factor on the left. For the loop
round an object it is the twist of the object, up to a Gauss sum.

## Main results

* `DefectTQFT.twistElementInv_intertwine`
* `DefectTQFT.twistElementInv_conjLeft`, `DefectTQFT.twistElementInv_extendRight`
* `DefectTQFT.twistElementInv_monodromy`
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory CategoryTheory.Semisimple
  TensorCat AGS

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {W W' Y : C}

/-- A map that intertwines two operators intertwines their closed strands. -/
theorem strandTrace_intertwine {V : C} (f : W ⟶ W') {h : V ⊗ W ⟶ V ⊗ W} {h' : V ⊗ W' ⟶ V ⊗ W'}
    (e : V ◁ f ≫ h' = h ≫ V ◁ f) : f ≫ strandTrace θ V h' = strandTrace θ V h ≫ f := by
  simp only [strandTrace, Category.assoc, dualEval_comp, ← e]
  rw [← whiskerLeft_dualEval, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- A strand closed beside a further factor. -/
theorem strandTrace_extendRight (Y : C) {V : C} (h : V ⊗ W ⟶ V ⊗ W) :
    strandTrace θ V (extendRight Y h) = strandTrace θ V h ▷ Y := by
  simp only [strandTrace, dualEval_eq, extendRight]
  monoidal

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [Fintype (TensorCat.SimpleClass C)]

/-- A map that intertwines two families intertwines their inverse twist elements. -/
theorem twistElementInv_intertwine (f : W ⟶ W') {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}
    {φ' : ∀ V : C, V ⊗ W' ⟶ V ⊗ W'} (e : ∀ V, V ◁ f ≫ φ' V = φ V ≫ V ◁ f) :
    f ≫ twistElementInv k θ φ' = twistElementInv k θ φ ≫ f := by
  simp only [twistElementInv, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp, strandTrace_intertwine f (e _)]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The inverse twist element of a family extended by a factor on the right. -/
theorem twistElementInv_extendRight (Y : C) (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) :
    twistElementInv k θ (fun V => extendRight Y (φ V)) = twistElementInv k θ φ ▷ Y := by
  simp only [twistElementInv, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    strandTrace_extendRight]

/-- The inverse twist element of a family carried past a factor on the left. -/
theorem twistElementInv_conjLeft (Y : C) (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) :
    twistElementInv k θ (fun V => conjLeft Y (φ V)) = Y ◁ twistElementInv k θ φ := by
  simp only [twistElementInv, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    ← closeOuter_conjLeft, closeOuter]

variable [IsAlgClosed k] [IsFusion k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The inverse twist element of the loop round an object is its twist**, times a Gauss sum. -/
theorem twistElementInv_monodromy (hθ : IsModular k θ) (F : CoendAlgebra C) (X : C) :
    twistElementInv k θ (fun V => (β_ V X).hom ≫ (β_ X V).hom) =
      gaussSum k θ (-1) • θ.hom.app X := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨loop, -, hloop, -⟩ := exists_loopPairing F
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) X
  rw [← invariantOperator_twistKirbyElement_neg_one F (fun V _ => hloop V X),
    twistKirbyElement_loop hθ F hloop _ D]
  have hj : ∀ j, D.π j ≫ D.ι j ≫ twistAt θ X =
      twistScalar k θ (D.idx j).out • (D.π j ≫ D.ι j) := fun j => by
    rw [twistAt_natural, show twistAt θ (D.idx j).out = twistScalar k θ (D.idx j).out • 𝟙 _ from
      (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k _)).symm,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  have hX : twistAt θ X = ∑ j, twistScalar k θ (D.idx j).out • (D.π j ≫ D.ι j) := by
    simp only [← hj, ← Category.assoc, ← Preadditive.sum_comp, D.total, Category.id_comp]
  show _ = gaussSum k θ (-1) • twistAt θ X
  simp only [hX, Finset.smul_sum, smul_smul, Units.val_neg, Units.val_one, neg_neg, zpow_one]

end Linear

end DefectTQFT
