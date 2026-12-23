import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformConservative
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.InfinityCat.Operators.AssociativeUnderlyingMap
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Duals of images tensored with images detect equivalences

Let `b : B ⟶ E` and `c : C ⟶ E` be symmetric monoidal functors into a stable symmetric monoidal
infinity-category, such that tensor products of images of an object of `B`, dualisable, and of an
object of `C` detect zero objects.  Then the objects `(b m)^∨ ⊗ c n` of the criterion for
conservative integral transforms detect invertible edges.

## Main results

* `InfinityCat.exists_detectsInvertible_dual_images`: the detection.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

open SymmetricMonoidalInfinityCategory Operators

variable {A B C E : SymmetricMonoidalInfinityCategory.{u}} {bf : B.total ⟶ E.total}
  {cf : C.total ⟶ E.total} (hbf : IsSymmetricMonoidalFunctor B E bf)
  (hcf : IsSymmetricMonoidalFunctor C E cf)
  {f : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}

open leftModuleOfFunctor in
/-- **Objects `(b m)^∨ ⊗ c n` detect equivalences** when tensor products of images of a dualisable
object of `B` and of any object of `C` detect zero objects. -/
theorem exists_detectsInvertible_dual_images
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) f)
    (hhB : hB ≫ associativeMonoidal E.proj = associativeMonoidal B.proj)
    (hhC : hC ≫ associativeMonoidal E.proj = associativeMonoidal C.proj)
    (hBb : hB ≫ Limits.pullback.fst E.proj (NDelta.cut 1) =
      Limits.pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ Limits.pullback.fst E.proj (NDelta.cut 1) =
      Limits.pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    {T : (underlying E.proj : SSet.{u}) ⊗ (underlying E.proj : SSet.{u}) ⟶ underlying E.proj}
    (hT : E.IsTensorProduct T) (hE : IsStableCategory (underlyingSSet E))
    (hdet : ∀ Z : Colours (isOperatorCategory_homotopyIndex E),
      (∀ (m : Colours (isOperatorCategory_homotopyIndex B))
        (n : Colours (isOperatorCategory_homotopyIndex C)),
        (∃ d, Nonempty (ExactPairing m d)) →
          Subsingleton ((colourMap hbf).obj m ⊗ (colourMap hcf).obj n ⟶ Z)) →
      Limits.IsZero Z)
    [IsIso (associativeUnderlying E.proj)] :
    ∃ S : Set ((deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌),
      DetectsInvertible S ∧ ∀ x ∈ S,
        ∃ (m : (tensoredUnderlying (associativeMonoidal A.proj)
            (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) _⦋0⦌)
          (a' : (underlying E.proj : SSet.{u}) _⦋0⦌)
          (c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌),
          IsDualPair (homotopyIndex E.proj)
            (Truncated.HomotopyCategory.mk ((associativeUnderlying E.proj).app _
              ((fibreSource hf.1 0 ≫ fibreMap hB hhB (NDelta.corolla 1)).app _ m)).1)
            (Truncated.HomotopyCategory.mk a'.1) ∧
          Nonempty (hoObj ((fibreMap hC hhC (NDelta.corolla 1) ≫ associativeUnderlying E.proj ≫
            lift (SSet.const a') (𝟙 _) ≫ T).app _ c) ≅
              hoObj ((associativeUnderlying E.proj).app _ x)) := by
  refine ⟨_, detectsInvertible_setOf_iso (asIso (associativeUnderlying E.proj)) hE
      (fun y => ∃ (m : (tensoredUnderlying (associativeMonoidal A.proj)
          (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) _⦋0⦌)
        (a' : (underlying E.proj : SSet.{u}) _⦋0⦌)
        (c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌),
        IsDualPair (homotopyIndex E.proj)
          (Truncated.HomotopyCategory.mk ((associativeUnderlying E.proj).app _
            ((fibreSource hf.1 0 ≫ fibreMap hB hhB (NDelta.corolla 1)).app _ m)).1)
          (Truncated.HomotopyCategory.mk a'.1) ∧
        (fibreMap hC hhC (NDelta.corolla 1) ≫ associativeUnderlying E.proj ≫
          lift (SSet.const a') (𝟙 _) ≫ T).app _ c = y)
      fun z hz => ?_, fun x hx => ?_⟩
  swap
  · obtain ⟨_, ⟨m, a', c, hd, rfl⟩, hi⟩ := hx
    exact ⟨m, a', c, hd, hi⟩
  have := hE.quasicategory
  have := A.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hqA := isDeltaMonoidal_associativeMonoidal A.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have := hqB.isCoCartesianFibration.1
  have := (hf.isLeftTensored_module hqA hqB).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  let L := underlyingToColours E
  have := isEquivalence_underlyingToColours E
  have hsB := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hqA hqB hf)
  have := isIso_associativeUnderlying B.proj
  have := isIso_associativeUnderlying C.proj
  let P := colourMap hbf
  let Q := colourMap hcf
  have hPv : ∀ v, P.obj (objColour (C := B) v) =
      objColour (C := E) ((underlyingFunctor hbf).hom.app _ v) := fun _ => Subtype.ext rfl
  have hQv : ∀ v, Q.obj (objColour (C := C) v) =
      objColour (C := E) ((underlyingFunctor hcf).hom.app _ v) := fun _ => Subtype.ext rfl
  have hZ : Limits.IsZero (objColour (C := E) z) := by
    refine hdet _ fun m n hm => ?_
    obtain ⟨a, ha⟩ := exists_fibreObj_eq B m.1 m.2
    obtain ⟨b, hb⟩ := exists_fibreObj_eq C n.1 n.2
    obtain rfl : objColour a = m := Subtype.ext ha
    obtain rfl : objColour b = n := Subtype.ext hb
    obtain ⟨d, ⟨_⟩⟩ := hm
    obtain ⟨v, hv⟩ := exists_fibreObj_eq B d.1 d.2
    obtain rfl : objColour v = d := Subtype.ext hv
    obtain ⟨m, ⟨i⟩⟩ := hsB.exists_hoObj_iso ((inv (associativeUnderlying B.proj)).app _ v)
    let e := asIso (associativeUnderlying B.proj)
    let e' := asIso (associativeUnderlying C.proj)
    let a' := (underlyingFunctor hbf).hom.app _ a
    let G := fibreMap hB hhB (NDelta.corolla.{u} 1) ≫ associativeUnderlying E.proj
    -- the value at `m` is the image of the dual
    let bm := G.app _ ((fibreSource hf.1 0).app _ m)
    have hG : G.app _ (e.inv.app _ v) = (underlyingFunctor hbf).hom.app _ v :=
      (congrArg (fun k => k.app _ (e.inv.app _ v))
        (fibreMap_associativeUnderlying hbf hhB hBb)).trans
          (congrArg ((underlyingFunctor hbf).hom.app _) (Iso.inv_hom_id_app_apply e _ v))
    have i' : hoObj bm ≅ hoObj ((underlyingFunctor hbf).hom.app _ v) :=
      (hoFunctor.map G).toFunctor.mapIso i ≪≫ eqToIso (congrArg (fun x => hoObj x) hG)
    let _ := Functor.Monoidal.mapExactPairing P (objColour a) (objColour v)
    let _ : ExactPairing (P.obj (objColour v)) (P.obj (objColour a)) :=
      BraidedCategory.exactPairing_swap _ _
    let _ : ExactPairing (objColour (C := E) bm) (P.obj (objColour a)) :=
      exactPairingCongrLeft (X' := P.obj (objColour v)) (L.mapIso i' ≪≫ eqToIso (hPv v).symm)
    let _ : ExactPairing (objColour (C := E) bm) (objColour (C := E) a') :=
      exactPairingCongrRight (Y' := P.obj (objColour a)) (eqToIso (hPv a).symm)
    have hd : IsDualPair (homotopyIndex E.proj) (Truncated.HomotopyCategory.mk bm.1)
        (Truncated.HomotopyCategory.mk a'.1) :=
      isDualPair_of_exactPairing (isOperatorCategory_homotopyIndex E)
        (objColour (C := E) bm) (objColour (C := E) a')
    have hs := hz _ ⟨m, a', e'.inv.app _ b, hd, rfl⟩
    -- the tensor product
    let y := (underlyingFunctor hcf).hom.app _ b
    let w := (lift (SSet.const a') (𝟙 _) ≫ T).app _ y
    obtain ⟨j₀⟩ := nonempty_tensor_objColour_iso (C := E) hT (SSet.const a') (𝟙 _) y
    have hl : P.obj (objColour a) = objColour (C := E) ((SSet.const a').app _ y) :=
      (hPv a).trans (congrArg objColour (SSet.const_app_vertex a' y).symm)
    have j : P.obj (objColour a) ⊗ Q.obj (objColour b) ≅ L.obj (hoObj w) :=
      (eqToIso hl ⊗ᵢ eqToIso (hQv b)) ≪≫ j₀
    have hy : (fibreMap hC hhC (NDelta.corolla 1) ≫ associativeUnderlying E.proj ≫
        lift (SSet.const a') (𝟙 _) ≫ T).app _ (e'.inv.app _ b) = w := by
      refine (congrArg (fun k => (k ≫ lift (SSet.const a') (𝟙 _) ≫ T).app _ (e'.inv.app _ b))
        (fibreMap_associativeUnderlying hcf hhC hCc)).trans ?_
      exact congrArg (fun x => (lift (SSet.const a') (𝟙 _) ≫ T).app _
        ((underlyingFunctor hcf).hom.app _ x)) (Iso.inv_hom_id_app_apply e' _ b)
    rw [hy] at hs
    have K : (P.obj (objColour a) ⊗ Q.obj (objColour b) ⟶ L.obj (hoObj z)) ≃
        (hoObj w ⟶ hoObj z) :=
      (j.homCongr (Iso.refl (L.obj (hoObj z)))).trans
        ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv (X := hoObj w) (Y := hoObj z)).symm
    exact @Equiv.subsingleton _ _ K hs
  obtain ⟨z₀, hz₀⟩ := hE.exists_zero
  exact isZeroVertex_of_iso
    ((isZero_hoObj hz₀).iso (Limits.IsZero.of_full_of_faithful_of_isZero L (hoObj z) hZ)) hz₀

end InfinityCat
