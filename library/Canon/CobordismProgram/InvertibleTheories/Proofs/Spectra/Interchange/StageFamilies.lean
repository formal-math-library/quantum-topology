import Canon.CobordismProgram.InfiniteLoop.Proofs.Functoriality
import Canon.CobordismProgram.SpectrumRealisation

/-!
# Maps out of infinite loop spaces with parameters

Maps out of the infinite loop space of a spectrum times a simplicial set are given by compatible
maps out of the stages; maps out of singular sets times the interval are given by continuous
families over the interval; the constant loops of all stages are one vertex.

## Main definitions

* `CobordismProgram.stageDesc`: the map given by compatible maps out of the stages.
* `CobordismProgram.timeMap`, `CobordismProgram.timeMap₂`: maps of continuous families of one and
  two times.
* `CobordismProgram.infiniteLoopBase`: the vertex of the constant loops.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram

section Desc

variable (E : SequentialSpectrum.{0}) {K B : SSet.{0}}
  (f : ∀ q, (loopSystem E).obj q ⊗ K ⟶ B)
  (hf : ∀ q, (loopSystem E).map (homOfLE q.le_succ) ▷ K ≫ f (q + 1) = f q)

/-- The curried maps of compatible maps out of the stages. -/
def stageCocone : Cocone (loopSystem E) where
  pt := (ihom K).obj B
  ι := NatTrans.ofSequence (fun q => MonoidalClosed.curry ((β_ K _).hom ≫ f q)) fun q => by
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
    rw [BraidedCategory.braiding_naturality_right_assoc, hf]

/-- The map out of an infinite loop space times a simplicial set of compatible maps out of the
stages. -/
def stageDesc : infiniteLoop.obj E ⊗ K ⟶ B :=
  (β_ (colimit (loopSystem E)) K).hom ≫
    MonoidalClosed.uncurry (X := B) (colimit.desc (loopSystem E) (stageCocone E f hf))

/-- The map on a stage. -/
theorem ι_stageDesc (q : ℕ) :
    colimit.ι (loopSystem E) q ▷ K ≫ stageDesc E f hf = f q := by
  have h : colimit.ι (loopSystem E) q ≫ colimit.desc (loopSystem E) (stageCocone E f hf) =
      MonoidalClosed.curry (X := B) ((β_ K _).hom ≫ f q) :=
    colimit.ι_desc _ q
  calc colimit.ι (loopSystem E) q ▷ K ≫ stageDesc E f hf
      = ((β_ _ K).hom ≫ K ◁ colimit.ι (loopSystem E) q) ≫ MonoidalClosed.uncurry (X := B)
          (colimit.desc (loopSystem E) (stageCocone E f hf)) :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (BraidedCategory.braiding_naturality_left _ K))
    _ = (β_ _ K).hom ≫ MonoidalClosed.uncurry (X := B)
          (colimit.ι (loopSystem E) q ≫ colimit.desc (loopSystem E) (stageCocone E f hf)) :=
        (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_natural_left _ _).symm)
    _ = (β_ _ K).hom ≫ (β_ K _).hom ≫ f q :=
        congrArg (_ ≫ ·) ((congrArg (MonoidalClosed.uncurry (X := B)) h).trans
          (MonoidalClosed.uncurry_curry _))
    _ = f q := SymmetricCategory.symmetry_assoc _ _ _

/-- The map on a representative. -/
theorem stageDesc_apply (q : ℕ) {k : SimplexCategoryᵒᵖ} (x : ((loopSystem E).obj q).obj k)
    (κ : K.obj k) :
    (stageDesc E f hf).app k ((colimit.ι (loopSystem E) q).app k x, κ) = (f q).app k (x, κ) :=
  congrArg (fun g => g.app k (x, κ)) (ι_stageDesc E f hf q)

end Desc

section Times

variable {A B : TopCat.{0}}

/-- The map of singular sets with a time of a continuous family over the interval. -/
def timeMap (F : C(I × A, B)) : TopCat.toSSet.obj A ⊗ Δ[1] ⟶ TopCat.toSSet.obj B where
  app k := ↾fun p => (TopCat.toSSetObjEquiv _ k).symm
    (F.comp ((intervalWeight p.2).prodMk (TopCat.toSSetObjEquiv _ k p.1)))
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun p => by
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z : 1
    exact congrArg (fun t => F (t, _)) (intervalWeight_map θ p.2 z)

/-- The map of singular sets with two times of a continuous family over the square. -/
def timeMap₂ (F : C((I × I) × A, B)) :
    TopCat.toSSet.obj A ⊗ (Δ[1] ⊗ Δ[1]) ⟶ TopCat.toSSet.obj B where
  app k := ↾fun p => (TopCat.toSSetObjEquiv _ k).symm
    (F.comp (((intervalWeight p.2.1).prodMk (intervalWeight p.2.2)).prodMk
      (TopCat.toSSetObjEquiv _ k p.1)))
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun p => by
    apply (TopCat.toSSetObjEquiv _ l).injective
    ext z : 1
    exact congrArg F (Prod.ext (Prod.ext (intervalWeight_map θ p.2.1 z)
      (intervalWeight_map θ p.2.2 z)) rfl)

end Times

section Base

variable (E : SequentialSpectrum.{0})

/-- The vertex of the constant loop at a stage. -/
def constStage (q : ℕ) : 𝟙_ SSet.{0} ⟶ (loopSystem E).obj q :=
  SSet.const (TopCat.toSSetObj₀Equiv.symm GenLoop.const)

/-- The vertex of the constant loops of an infinite loop space. -/
def infiniteLoopBase : 𝟙_ SSet.{0} ⟶ infiniteLoop.obj E :=
  constStage E 0 ≫ colimit.ι (loopSystem E) 0

/-- The constant loop of every stage is this vertex. -/
theorem constStage_ι (q : ℕ) :
    constStage E q ≫ colimit.ι (loopSystem E) q = infiniteLoopBase E := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← ih, ← colimit.w (loopSystem E) (homOfLE q.le_succ), ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    simp only [loopSystem]
    rw [Functor.ofSequence_map_homOfLE_succ]
    ext k x
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    exact (E.suspendLoop_const q q).symm

/-- A map of spectra keeps the vertex of the constant loops. -/
theorem infiniteLoopBase_map {E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    infiniteLoopBase E ≫ infiniteLoop.map f = infiniteLoopBase E' := by
  ext k x
  refine (infiniteLoop_map_ι _ _).trans
    (congrArg ((colimit.ι (loopSystem E') 0).app k) ?_)
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact GenLoop.ext _ _ fun _ => f.app_base 0

end Base

end CobordismProgram
