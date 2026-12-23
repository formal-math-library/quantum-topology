/-
A 1-cell that carries the duality data of an object to those of an object with trivial Serre
automorphism is an equivalence.
-/
import Canon.Lemmas.Bicategory.CalabiYauHom

/-!
# Compatible 1-cells of Calabi–Yau objects are equivalences

Let `f : X → Y` be a 1-cell of a symmetric monoidal bicategory that carries the duality data of
`X` to those of `Y`: there are a 1-cell `g : X^∨ → Y^∨` and invertible 2-cells
`ev_X ≅ ev_Y ∘ (f ⊗ g)` and `(f ⊗ g) ∘ ev_X^R ≅ ev_Y^R`.

* The first comparison and the cusp isomorphism of `X` give a 1-cell `p : Y → X` with
  `p ∘ f ≅ 1_X`: the cusp composite of `X` with `ev_Y ∘ (Y ⊗ g)` in the place of `ev_X`.
* The second comparison gives a 1-cell `q : Y → X` with `f ∘ q ≅ S_Y`: the composite that
  defines the Serre automorphism of `Y`, with `ev_X^R` in the place of `ev_Y^R`.

Hence `f` is an equivalence as soon as the Serre automorphism of `Y` is isomorphic to the
identity.  So between Calabi–Yau objects the duality data can be carried along equivalences
only, and the 1-morphisms of Calabi–Yau objects are 1-cells of adjoint equivalences.

## Main results

* `SymMonBicat.AdjointDualPair.TransportAlong.isEquivalence`: a 1-cell with a transport of the
  duality data to an object with trivial Serre automorphism is an equivalence.
* `SymMonBicat.CalabiYauObject.IsCompatible.exists_equivalence`: a 1-cell compatible with the
  trivialisations of two Calabi–Yau objects is the 1-cell of an adjoint equivalence.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

open MonoidalBicategory

variable {C : SymMonBicat.{w, v, u}} {D D' : C.AdjointDualPair}
  {f : D.pair.left ⟶ D'.pair.left}

/-- The 1-cell `p : Y → X` made of the coevaluation of `X`, the 1-cell `g` between the duals
and the evaluation of `Y`: the composite
`Y → Y ⊗ 1 → Y ⊗ (X^∨ ⊗ X) → (Y ⊗ X^∨) ⊗ X → 1 ⊗ X → X`. -/
def retraction (T : D.TransportAlong D' f) : D'.pair.left ⟶ D.pair.left :=
  C.monoidal.tensorUnit.rInvApp D'.pair.left ≫
    C.monoidal.tensorHom (𝟙 D'.pair.left) D.pair.coev ≫
    C.monoidal.assocInvApp D'.pair.left D.pair.right D.pair.left ≫
    C.monoidal.tensorHom (C.monoidal.tensorHom (𝟙 D'.pair.left) T.right ≫ D'.pair.ev)
      (𝟙 D.pair.left) ≫
    C.monoidal.tensorUnit.lApp D.pair.left

/-- The square `(f ⊗ X^∨) ≫ (Y ⊗ g) ≫ ev_Y ≅ ev_X ≫ 1` of the evaluations. -/
def evLegSq (T : D.TransportAlong D' f) :
    C.monoidal.tensorHom f (𝟙 D.pair.right) ≫
        C.monoidal.tensorHom (𝟙 D'.pair.left) T.right ≫ D'.pair.ev ≅
      D.pair.ev ≫ 𝟙 C.monoidal.tensorUnit.unit :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator C.monoidal.tensor f (𝟙 D'.pair.left) (𝟙 D.pair.right) T.right ≪≫
      C.monoidal.tensorHomIso (ρ_ f) (λ_ T.right)) D'.pair.ev ≪≫
    T.evIso.symm ≪≫ (ρ_ D.pair.ev).symm

/-- The 1-cell `p` is a retraction of `f`: the squares of the naturality of the unitors and of
the associator and the comparison of the evaluations carry `f ≫ p` to the left cusp composite
of `X`, which the cusp isomorphism of `X` carries to the identity. -/
def compRetractionIso (T : D.TransportAlong D' f) : f ≫ T.retraction ≅ 𝟙 D.pair.left :=
  FullyDualPair.sqPaste5 (C.monoidal.rInvNat f)
      (C.monoidal.tensorNat (FullyDualPair.sqId f).symm
        (λ_ D.pair.coev ≪≫ (ρ_ D.pair.coev).symm ≪≫
          whiskerLeftIso D.pair.coev (C.monoidal.tensorIdIso D.pair.right D.pair.left).symm))
      (C.monoidal.assocInvNat f (𝟙 D.pair.right) (𝟙 D.pair.left))
      (C.monoidal.tensorNat T.evLegSq (Iso.refl (𝟙 D.pair.left ≫ 𝟙 D.pair.left)))
      (C.monoidal.tensorUnit.lNat (𝟙 D.pair.left)) ≪≫
    ρ_ _ ≪≫ D.pair.cuspLeft

/-- The 1-cell `q : Y → X` made as the Serre automorphism of `Y` with the right adjoint of the
evaluation of `X` in the place of that of `Y`: the composite
`Y → Y ⊗ 1 → Y ⊗ (X ⊗ X^∨) → (Y ⊗ X) ⊗ X^∨ → (X ⊗ Y) ⊗ X^∨ → X ⊗ (Y ⊗ X^∨) → X ⊗ 1 → X`. -/
def serreSection (T : D.TransportAlong D' f) : D'.pair.left ⟶ D.pair.left :=
  C.monoidal.tensorUnit.rInvApp D'.pair.left ≫
    C.monoidal.tensorHom (𝟙 D'.pair.left) D.evR ≫
    C.monoidal.assocInvApp D'.pair.left D.pair.left D.pair.right ≫
    C.monoidal.tensorHom (C.symmetric.braiding.bApp D'.pair.left D.pair.left)
      (𝟙 D.pair.right) ≫
    C.monoidal.assocApp D.pair.left D'.pair.left D.pair.right ≫
    C.monoidal.tensorHom (𝟙 D.pair.left)
      (C.monoidal.tensorHom (𝟙 D'.pair.left) T.right ≫ D'.pair.ev) ≫
    C.monoidal.tensorUnit.rApp D.pair.left

/-- The composite `q ≫ f` is the Serre automorphism of `Y`: the squares of the naturality of
the unitors, of the associators and of the braiding and the comparison of the right adjoints of
the evaluations carry the one to the other. -/
def serreSectionCompIso (T : D.TransportAlong D' f) : T.serreSection ≫ f ≅ D'.serre :=
  (FullyDualPair.sqPaste2 (C.monoidal.rInvNat (𝟙 D'.pair.left))
    (FullyDualPair.sqPaste2
      (C.monoidal.tensorNat (Iso.refl (𝟙 D'.pair.left ≫ 𝟙 D'.pair.left)) T.evRSq)
      (FullyDualPair.sqPaste5 (C.monoidal.assocInvNat (𝟙 D'.pair.left) f T.right)
        (C.monoidal.tensorNat (C.symmetric.braiding.bNat (𝟙 D'.pair.left) f)
          (FullyDualPair.sqId T.right).symm)
        (C.monoidal.assocNat f (𝟙 D'.pair.left) T.right)
        (C.monoidal.tensorNat (FullyDualPair.sqId f).symm
          (ρ_ (C.monoidal.tensorHom (𝟙 D'.pair.left) T.right ≫ D'.pair.ev)).symm)
        (C.monoidal.tensorUnit.rNat f)))).symm ≪≫ λ_ _

/-- A 1-cell `f : X → Y` that carries the duality data of `X` to those of `Y` is an equivalence
when the Serre automorphism of `Y` is isomorphic to the identity. -/
theorem isEquivalence (T : D.TransportAlong D' f) (t : D'.serre ≅ 𝟙 D'.pair.left) :
    IsEquivalence f :=
  ⟨T.retraction, ⟨T.compRetractionIso.symm⟩,
    ⟨whiskerRightIso ((λ_ T.retraction).symm ≪≫
        whiskerRightIso (T.serreSectionCompIso ≪≫ t).symm T.retraction ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso T.serreSection T.compRetractionIso ≪≫ ρ_ _) f ≪≫
      T.serreSectionCompIso ≪≫ t⟩⟩

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

namespace CategoryTheory.Bicategory.SymMonBicat.CalabiYauObject

variable {C : SymMonBicat.{w, v, u}}

/-- A 1-cell that is compatible with the trivialisations of two Calabi–Yau objects is the
1-cell of an adjoint equivalence. -/
theorem IsCompatible.exists_equivalence {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (h : X.IsCompatible Y f) :
    ∃ e : X.dual.pair.left ≌ Y.dual.pair.left, e.hom = f :=
  (isEquivalence_iff_exists_equivalence f).1 h.1

end CategoryTheory.Bicategory.SymMonBicat.CalabiYauObject
