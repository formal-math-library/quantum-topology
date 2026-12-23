import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Comparison
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Evaluation at the point from a model of the bordisms, in any dimension

Framed field theories are coherent transformations out of the bordisms with a frame as field,
evaluated at the point with its standard frame. So evaluation at the point is a weak equivalence
as soon as it is one on a diagram over these bordisms which has a map into it whose composite is
local: only a right inverse up to local maps is needed. The same holds for a diagram with a local
map to the continuous framed bordisms.

## Main definitions

* `CobordismGeneral.Slices.framesIso n`: the continuous framed bordisms as bordisms with a frame.
* `CobordismGeneral.Slices.framesPoint n`: the point with its standard frame.
* `CobordismGeneral.Slices.IsFramedUpTo n`: evaluation at the point is a weak equivalence for
  targets with duals in the dimensions from one to `n`.

## Main results

* `CobordismGeneral.Slices.exists_coreToFieldBord`
* `CobordismGeneral.Slices.isWeakEquivalence_evalPoint_of_isLocal_comp`,
  `isWeakEquivalence_evalPoint_of_isLocal`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.IsLocal continuousBord continuousPoint objectIndex
  exists_coreToContinuousBord)

noncomputable section

namespace CobordismGeneral.Slices

variable (n : ℕ)

/-- The continuous framed bordisms are the bordisms with a field of `n` independent vectors. -/
def framesIso : Functor.uncurry.obj (continuousBord n) ≅
    CobordismLow.Opens.fieldBord (frameType n n) :=
  have := isIso_ofFraming n
  Functor.uncurry.mapIso (Functor.isoWhiskerLeft Bridge.toCanonGamma
    (Functor.curry.mapIso (asIso (ofFraming n))))

/-- The point with its standard framing, as a bordism with a field of `n` vectors. -/
def framesPoint :
    ((CobordismLow.Opens.fieldBord (frameType n n)).obj (objectIndex n)) _⦋0⦌ :=
  ((framesIso n).hom.app (objectIndex n)).app (op ⦋0⦌) (continuousPoint n)

/-- Evaluation at the point is a weak equivalence on the framed field theories with values in
targets with duals, in every dimension from one to `n`. -/
def IsFramedUpTo : Prop :=
  ∀ m, 1 ≤ m → m ≤ n → ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
    IsSymmetricMonoidalComplete D → HasDuals D →
      HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D)

/-- Linking with dimension two: there `framesIso` is that of `CobordismLow.Slices`. -/
theorem framesIso_two : framesIso 2 = CobordismLow.Slices.framesIso :=
  rfl

/-- Linking with dimension two: there `framesPoint` is that of `CobordismLow.DimensionTwo`. -/
theorem framesPoint_two : framesPoint 2 = CobordismLow.DimensionTwo.Framed.framesPoint :=
  rfl

/-- If the composites of the first two and of the last two of three maps in a row are weak
equivalences, so is the composite of all three. -/
theorem isWeakEquivalence_comp_comp {X Y Z T : SSet.{0}} {r : X ⟶ Y} {s : Y ⟶ Z} {e : Z ⟶ T}
    (hrs : HigherCat.IsWeakEquivalence (r ≫ s)) (hse : HigherCat.IsWeakEquivalence (s ≫ e)) :
    HigherCat.IsWeakEquivalence ((r ≫ s) ≫ e) := by
  intro W _
  have b₁ := hrs W
  have b₂ := hse W
  rw [HomotopyClass.precomp_comp] at b₁ b₂ ⊢
  rw [HomotopyClass.precomp_comp]
  refine ⟨?_, ?_⟩
  · exact b₁.1.comp b₂.1.of_comp
  · rw [Function.comp_assoc]
    exact b₁.2.of_comp.comp b₂.2

variable {n} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- **Field theories are coherent transformations out of the bordisms with a frame**, and
evaluation at the point is evaluation at the point with its standard frame. -/
theorem exists_coreToFieldBord (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶
        coherentNat (CobordismLow.Opens.fieldBord (frameType n n)) (Functor.uncurry.obj C),
      IsWeakEquivalence E ∧ HomotopyClass.mk (PBordFrGamma.evalPoint n C) =
        HomotopyClass.mk (E ≫ coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex n)
          (framesPoint n)) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToContinuousBord n C hC
  have hr := Bridge.isWeakEquivalence_precomp (α := (framesIso n).inv)
    (G := Functor.uncurry.obj C) (fun d ↦ isWeakEquivalence_of_isIso _)
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hp : ((framesIso n).inv.app (objectIndex n)).app (op ⦋0⦌) (framesPoint n) =
      continuousPoint n :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((framesIso n).hom_inv_id_app (objectIndex n)) (op ⦋0⦌)) (continuousPoint n)
  refine ⟨E ≫ coherentNat.precomp (framesIso n).inv _, hE.comp hr, hEeval.trans ?_⟩
  rw [Category.assoc, coherentNat.precomp_evalAt, hp]

/-- **Evaluation at the point from a right inverse up to local maps.** Let `φ` map a diagram `X`
to the bordisms with a frame and let `ψ` map `Y` to `X` with a local composite, some element of
`Y` going to the point. If evaluation at its image in `X` is a weak equivalence on the maps from
`X` to `C`, evaluation at the point is one on the framed field theories with values in `C`. -/
theorem isWeakEquivalence_evalPoint_of_isLocal_comp (hC : IsSymmetricMonoidalComplete C)
    {X Y : CobordismLow.Local.Diagram n}
    {φ : X ⟶ CobordismLow.Opens.fieldBord (frameType n n)} {ψ : Y ⟶ X}
    (hloc : Local.IsLocal (ψ ≫ φ)) (y : (Y.obj (objectIndex n)) _⦋0⦌)
    (hy : ((ψ ≫ φ).app (objectIndex n)).app (op ⦋0⦌) y = framesPoint n)
    (heval : IsWeakEquivalence (coherentNat.evalAt (F := X) (G := Functor.uncurry.obj C)
      (objectIndex n) ((ψ.app (objectIndex n)).app (op ⦋0⦌) y))) :
    IsWeakEquivalence (PBordFrGamma.evalPoint n C) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToFieldBord C hC
  refine (hE.comp ?_).of_homotopyClass_eq hEeval.symm
  rw [← hy, ← coherentNat.precomp_evalAt]
  have hrs := hloc C (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  rw [← coherentNat.precomp_evalAt ψ] at heval
  rw [coherentNat.precomp_comp] at hrs ⊢
  exact isWeakEquivalence_comp_comp hrs heval

/-- **Evaluation at the point from a local presentation.** If `f` is a local map to the continuous
framed bordisms, `x` lies over the point and evaluation at `x` of maps into `C` is a weak
equivalence, so is evaluation of framed field theories at the point. -/
theorem isWeakEquivalence_evalPoint_of_isLocal {F : CobordismLow.Local.Diagram n}
    {f : F ⟶ Functor.uncurry.obj (continuousBord n)} (hf : Local.IsLocal f)
    {x : (F.obj (objectIndex n)) _⦋0⦌}
    (hx : (f.app (objectIndex n)).app (op ⦋0⦌) x = continuousPoint n)
    (hC : IsSymmetricMonoidalComplete C)
    (heval : IsWeakEquivalence (coherentNat.evalAt (F := F) (G := Functor.uncurry.obj C)
      (objectIndex n) x)) :
    IsWeakEquivalence (PBordFrGamma.evalPoint n C) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToContinuousBord n C hC
  refine (hE.comp ?_).of_homotopyClass_eq hEeval.symm
  rw [← hx, ← coherentNat.precomp_evalAt]
  exact (hf C (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp heval

end CobordismGeneral.Slices
