import Canon.Bridge.Proofs.FactorizationHomology.Finality.PartFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalCover
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexTransport

/-!
# The spaces of maps in the fibres of parts of slices

The fibre over a vertex `x` of the part of the slice over `y` with vertices in a class receives
the space of maps from `x` to `y` by a weak equivalence, which is one on each of the parts landing
in given Kan parts of the mapping objects.

## Main definitions

* `SSet.coneSlice.fullFibreIso`, `SSet.coneSlice.fibreUnit`
* `SSet.coneSlice.landingIn`

## Main results

* `SSet.coneSlice.isWeakEquivalence_fibreUnit`
* `SSet.coneSlice.isWeakEquivalence_fibreMap_fibreUnit`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon.coherentNerve (cubeSpace cubeUnit cubePart cubePartIso lastVertex)

universe w v u

noncomputable section

namespace SSet

section

variable {M K : SSet.{u}} (e : K ≅ cubeSpace M) {T : SSet.{u}} {P : T _⦋0⦌ → M.Subcomplex}
  {F : T _⦋0⦌ → K.Subcomplex} (hF : ∀ t, F t = (cubePart (P t)).preimage e.hom)

include hF in
theorem le_preimage_cubeUnit_inv (t : T _⦋0⦌) :
    P t ≤ (F t).preimage (cubeUnit M ≫ e.inv) := by
  rw [hF]
  intro n z hz
  show e.hom.app n (e.inv.app n ((cubeUnit M).app n z)) ∈ (cubePart (P t)).obj n
  rw [show e.hom.app n (e.inv.app n ((cubeUnit M).app n z)) = (cubeUnit M).app n z from
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) _]
  intro l c
  exact (P t).map (stdSimplex.objEquiv ((lastVertex.app n.unop).app l c)).op hz

theorem isWeakEquivalence_fibreMap_cubeUnit_inv (t : T _⦋0⦌) [KanComplex (P t : SSet.{u})] :
    Canon.IsWeakEquivalence (mappingSimplex.fibreMap (le_preimage_cubeUnit_inv e hF) t) := by
  let k : (cubePart (P t) : SSet.{u}) ⟶ (F t : SSet.{u}) :=
    Subcomplex.lift ((cubePart (P t)).ι ≫ e.inv) (by
      rintro n - ⟨z, rfl⟩
      rw [hF]
      show e.hom.app n (e.inv.app n z.1) ∈ (cubePart (P t)).obj n
      rw [show e.hom.app n (e.inv.app n z.1) = z.1 from
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) _]
      exact z.2)
  have : IsIso k := by
    refine ⟨Subcomplex.lift ((F t).ι ≫ e.hom) (by
      rintro n - ⟨z, rfl⟩
      exact (Set.ext_iff.1 (congrFun (congrArg Subfunctor.obj (hF t)) n) z.1).1 z.2), ?_, ?_⟩
    · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) z.1
    · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id n) z.1
  have e' : mappingSimplex.fibreMap (le_preimage_cubeUnit_inv e hF) t =
      cubeUnit (P t : SSet.{u}) ≫ (cubePartIso (P t)).hom ≫ k := rfl
  rw [e']
  exact Canon.coherentNerve.isWeakEquivalence_cubeUnit.comp
    ((Canon.IsWeakEquivalence.of_isIso _).comp (.of_isIso k))

end

namespace coneSlice

open overVertex (fullSlice forget)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
  (a : (Δ[0] : SSet.{max w v}) ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v}))

/-- The vertex of the nerve below a vertex of the full part. -/
abbrev underVertex : (SimplicialNerve C) _⦋0⦌ :=
  yonedaEquiv (a ≫ ((SimplicialNerve C).fullSubcomplex_o Q).ι)

/-- A part of the slice inside the part with vertices in a class. -/
abbrev landingIn (P : ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex) :
    (fullSlice y Q : SSet.{max w v}).Subcomplex :=
  (landing P).preimage (fullSlice y Q).ι

theorem underVertex_symm :
    yonedaEquiv.symm (underVertex a) = a ≫ ((SimplicialNerve C).fullSubcomplex_o Q).ι :=
  Equiv.symm_apply_apply _ _

theorem exists_vertex_eq {m : SimplexCategoryᵒᵖ}
    (σ : (vertexFibre (forget y) (yonedaEquiv.symm (underVertex a)) : SSet.{max w v}).obj m) :
    ∃ c, (a.app m c).1 = (forget y).app m σ.1 := by
  obtain ⟨c, hc⟩ := σ.2
  exact ⟨c, Eq.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (underVertex_symm a) m) c :).symm hc⟩

/-- The fibre of the part with vertices in a class is that of the slice. -/
def fullFibreIso :
    (vertexFibre (toPart (fullSlice y Q) le_rfl) a : SSet.{max w v}) ≅
      (vertexFibre (forget y) (yonedaEquiv.symm (underVertex a)) : SSet.{max w v}) where
  hom :=
    { app := fun m ↦ ↾fun z ↦ ⟨z.1.1, by
        obtain ⟨c, hc⟩ := z.2
        exact ⟨c, (ConcreteCategory.congr_hom (NatTrans.congr_app (underVertex_symm a) m) c).trans
          (congrArg Subtype.val hc)⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun m ↦ ↾fun σ ↦ ⟨⟨σ.1, by
        obtain ⟨c, hc⟩ := exists_vertex_eq a σ
        exact mem_fullSlice_of_forget_mem (hc ▸ (a.app m c).2)⟩, by
        obtain ⟨c, hc⟩ := exists_vertex_eq a σ
        exact ⟨c, Subtype.ext hc⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The fibre as the cube space of the space of maps. -/
def fullFibreCubeIso :
    (vertexFibre (toPart (fullSlice y Q) le_rfl) a : SSet.{max w v}) ≅
      cubeSpace (homSpace (underVertex a) y) :=
  fullFibreIso a ≪≫ fibreIso (underVertex a) y

/-- A map as a simplex of the fibre constant on the chains. -/
def fibreUnit : homSpace (underVertex a) y ⟶
    (vertexFibre (toPart (fullSlice y Q) le_rfl) a : SSet.{max w v}) :=
  cubeUnit _ ≫ (fullFibreCubeIso a).inv

theorem isWeakEquivalence_fibreUnit [KanComplex (homSpace (underVertex a) y)] :
    Canon.IsWeakEquivalence (fibreUnit (y := y) a) :=
  Canon.coherentNerve.isWeakEquivalence_cubeUnit.comp (.of_isIso _)

variable {T : SSet.{max w v}}
  (P : T _⦋0⦌ → ∀ A : C, (SimplicialCategory.sHom A (point y)).Subcomplex)

theorem fibreFamily_landingIn (t : T _⦋0⦌) :
    fibreFamily (fun t ↦ landingIn (Q := Q) (P t)) (toPart (fullSlice y Q) le_rfl) a t =
      (cubePart (upPart.{w} (P t (point (underVertex a))))).preimage
        (fullFibreCubeIso a).hom :=
  (congrArg (fun A ↦ Subfunctor.preimage A (fullFibreIso a).hom)
    (landing_preimage_vertexFibre (x := underVertex a) (P t)) :)

theorem upPart_le_preimage_fibreUnit (t : T _⦋0⦌) :
    upPart.{w} (P t (point (underVertex a))) ≤
      (fibreFamily (fun t ↦ landingIn (Q := Q) (P t)) (toPart (fullSlice y Q) le_rfl) a
        t).preimage (fibreUnit a) :=
  le_preimage_cubeUnit_inv (fullFibreCubeIso a) (fibreFamily_landingIn a P) t

theorem isWeakEquivalence_fibreMap_fibreUnit (t : T _⦋0⦌)
    [KanComplex (upPart.{w} (P t (point (underVertex a))) : SSet.{max w v})] :
    Canon.IsWeakEquivalence
      (mappingSimplex.fibreMap (upPart_le_preimage_fibreUnit a P) t) :=
  isWeakEquivalence_fibreMap_cubeUnit_inv (fullFibreCubeIso a) (fibreFamily_landingIn a P) t

end coneSlice

end SSet
