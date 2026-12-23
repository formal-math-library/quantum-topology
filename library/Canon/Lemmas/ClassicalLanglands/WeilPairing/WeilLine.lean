import Canon.Lemmas.ClassicalLanglands.WeilPairing.Bilinear
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PicardFamily

/-!
# The Weil pairing as a line bundle on the square of the Picard stack

Families of vector bundles on a curve over a stack have a Weil pairing, a line bundle on the stack.
For the two universal line bundles over the square of the Picard stack it is the line bundle with
fibre `W(E, M)` at a pair of line bundles.

## Main definitions

* `AlgebraicGeometry.DetCohomology.BundleFamily.weilPairing E M`: the Weil pairing of two families.
* `ClassicalLanglands.weilLine X`: the Weil pairing on `Pic × Pic`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Opposite DerivedGeometry

namespace AlgebraicGeometry

namespace StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {Z : Type w'}
  [Category.{v'} Z] (Φ : Z ⥤ Y)

/-- The inverse image of a tensor product. -/
theorem tensor_pullback (L M : StackModule π) :
    (L.tensor M).pullback Φ = (L.pullback Φ).tensor (M.pullback Φ) :=
  eq_of_map (fun _ => rfl) fun _ => HEq.rfl

/-- The inverse image of a line bundle is a line bundle. -/
theorem IsLineBundle.pullback {L : StackModule π} (hL : L.IsLineBundle) :
    (L.pullback Φ).IsLineBundle :=
  ⟨fun z => hL.isLocallyFree (Φ.obj z)⟩

/-- The inverse image of a dual. -/
theorem dual_pullback {L : StackModule π} (hL : L.IsLineBundle) :
    hL.dual.pullback Φ = (hL.pullback Φ).dual :=
  eq_of_map (fun _ => rfl) fun f => heq_of_eq ((pullback_map _ Φ f).trans
    ((hL.dual_map (Φ.map f)).trans ((hL.pullback Φ).dual_map f).symm))

end StackModule

namespace DetCohomology

namespace StackFamily

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}
  {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop} (F : StackFamily f π P) {Z : Type w'}
  [Category.{v'} Z] (Φ : Z ⥤ Y)

/-- Families with the same values and the same comparison maps are equal. -/
theorem eq_of_map {F G : StackFamily f π P} (h : ∀ a, F.obj a = G.obj a)
    (h' : ∀ {a b} (g : a ⟶ b), HEq (F.map g) (G.map g)) : F = G := by
  obtain ⟨o, _, m, _, _⟩ := F
  obtain ⟨o', _, m', _, _⟩ := G
  obtain rfl : o = o' := funext h
  obtain rfl : @m = @m' := funext fun _ => funext fun _ => funext fun f => eq_of_heq (h' f)
  rfl

/-- The determinants of an inverse image. -/
theorem detModule_pullback (bc : DetBaseChange f P) :
    (F.pullback Φ).detModule bc = (F.detModule bc).pullback Φ :=
  StackModule.eq_of_map (fun _ => rfl) fun _ => HEq.rfl

/-- The inverse image of a family along a map of stacks over the bases. -/
def along {ρ : Z ⥤ Over (Spec (.of k))} (h : Φ ⋙ π = ρ) : StackFamily f ρ P :=
  h ▸ F.pullback Φ

end StackFamily

namespace BundleFamily

section

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))} (E M : BundleFamily f π) {Z : Type w'}
  [Category.{v'} Z] (Φ : Z ⥤ Y)

/-- The tensor product of inverse images. -/
theorem tensor_pullback :
    tensor (E.pullback Φ) (M.pullback Φ) = StackFamily.pullback (E.tensor M) Φ :=
  StackFamily.eq_of_map (fun _ => rfl) fun _ => HEq.rfl

/-- The inverse image of the family of structure sheaves. -/
theorem unit_pullback : unit f (Φ ⋙ π) = StackFamily.pullback (unit f π) Φ :=
  StackFamily.eq_of_map (fun _ => rfl) fun _ => HEq.rfl

end

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}
  (E M : BundleFamily f π)

/-- **The Weil pairing** `D(E ⊗ M) ⊗ D(E)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` of two families of vector bundles. -/
def weilPairing : StackModule π :=
  ((((E.tensor M).detModule (detBaseChangeData f)).tensor
    (E.isLineBundle_detModule (detBaseChangeData f)).dual).tensor
      (M.isLineBundle_detModule (detBaseChangeData f)).dual).tensor
        ((unit f π).detModule (detBaseChangeData f))

/-- At a point it is the Weil pairing of the two bundles. -/
theorem weilPairing_obj (y : Y) :
    (E.weilPairing M).obj y = AlgebraicGeometry.weilPairing (E.obj y) (M.obj y) :=
  rfl

/-- The Weil pairing is a line bundle. -/
theorem isLineBundle_weilPairing : (E.weilPairing M).IsLineBundle :=
  have h (F : BundleFamily f π) :
      (F.isLineBundle_detModule (detBaseChangeData f)).dual.IsLineBundle :=
    ⟨fun y => Scheme.Modules.isLocallyFreeOfRank_one_dual
      ((F.isLineBundle_detModule (detBaseChangeData f)).isLocallyFree y)⟩
  ((((E.tensor M).isLineBundle_detModule _).tensor (h E)).tensor (h M)).tensor
    ((unit f π).isLineBundle_detModule _)

/-- Its class is that of the Weil pairing. -/
theorem class_weilPairing : (E.isLineBundle_weilPairing M).class = E.weilClass M := by
  have h (F : BundleFamily f π) :
      StackModule.IsoClass.mk (F.isLineBundle_detModule (detBaseChangeData f)).dual
        (fun y => ((F.isLineBundle_detModule (detBaseChangeData f)).hasFrames y).dual) =
          ↑(F.detClass (detBaseChangeData f))⁻¹ :=
    StackModule.mk_dual_eq _
  refine Units.ext ?_
  rw [weilClass, Units.val_mul, Units.val_mul, Units.val_mul, ← h, ← h]
  rfl

/-- The Weil pairing of inverse images. -/
theorem weilPairing_pullback {Z : Type w'} [Category.{v'} Z] (Φ : Z ⥤ Y) :
    weilPairing (E.pullback Φ) (M.pullback Φ) = (E.weilPairing M).pullback Φ := by
  have h (F : BundleFamily f π) {L : StackModule (Φ ⋙ π)} (hL : L.IsLineBundle)
      (e : L = (F.detModule (detBaseChangeData f)).pullback Φ) :
      hL.dual = (F.isLineBundle_detModule (detBaseChangeData f)).dual.pullback Φ := by
    subst e
    exact (StackModule.dual_pullback Φ _).symm
  rw [weilPairing, weilPairing, StackModule.tensor_pullback, StackModule.tensor_pullback,
    StackModule.tensor_pullback, ← StackFamily.detModule_pullback, ← StackFamily.detModule_pullback,
    ← tensor_pullback, ← unit_pullback,
    h E _ (StackFamily.detModule_pullback E Φ _), h M _ (StackFamily.detModule_pullback M Φ _)]

end BundleFamily

end DetCohomology

end AlgebraicGeometry

namespace LanglandsStatement.StackLine

open AlgebraicGeometry

variable {k : Type u} [Field k] {Y Z : ClassicalPrestack k}

/-- The spectra under a morphism of prestacks. -/
theorem comp_spectra (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    F.toFunctor.op ⋙ spectra Z = spectra Y :=
  (rfl : _ = (F.toFunctor ⋙ Z.p).op ⋙ algSpec (CommRingCat.of k)).trans
    (congrArg (fun G : Y.obj ⥤ CommAlgCat k => G.op ⋙ algSpec (CommRingCat.of k)) F.w)

end LanglandsStatement.StackLine

namespace ClassicalLanglands

open AlgebraicGeometry LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **The Weil pairing** of the two line bundles of a point of `Pic × Pic`, as a line on it. -/
def weilLine : StackLine (picardSquare X) :=
  .ofBundle (DetCohomology.BundleFamily.isLineBundle_weilPairing
    ((picardFamily X).along _ (StackLine.comp_spectra (picardSquareFst X)))
    ((picardFamily X).along _ (StackLine.comp_spectra (picardSquareSnd X))))

end ClassicalLanglands

end
