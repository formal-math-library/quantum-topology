/-
Theories of bordisms without critical points which read slices on the nose.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RegularLift
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs

/-!
# Theories which read slices

Over one level of the last time a bordism with a frame of the plane without critical points is
cut in a coloured curve, naturally in the index, and the products of coloured curves are a weak
equivalence onto these bordisms with the cut as inverse. So over every theory of curves without
colours there is a theory of bordisms without critical points whose values on the bordisms over
one level, and on their degeneracies in that direction, are those of the theory at the cuts.

* `FusionFieldTheory.TwoDim.planeSlice`, `planeLevel`: the cuts and the products.
* `FusionFieldTheory.TwoDim.exists_sliceTheory`: **the theory of the cuts.**
* `FusionFieldTheory.TwoDim.precomp_regularFields_sliceTheory`: it is the given theory on the
  products.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon.Bordism CobordismLow
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields colouredFrameType forgetLast appendLast
  appendLastAdjunction forgetAppendIso regularSub toRegular)
open CobordismGeneral.Values (planeFrames)
open FusionFieldTheory.RotationSphere (regularFields forgetColour)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

attribute [local instance] CobordismGeneral.Values.isIso_planeFrames

/-- The bordisms with a frame of the plane without critical points of the last time. -/
abbrev planeRegular : Local.Sub (fieldBord (frameType 2 2)) :=
  regularSub (fieldStructure (frameType 2 2))

/-- Coloured curves times the interval, over one level of the last time. -/
def planeLevel : fieldBord (colouredFrameType Directions) ⟶ appendLast ⋙ planeRegular.toDiagram :=
  Extension.levelProduct ≫ Functor.whiskerLeft appendLast planeFrames

/-- The cuts of the bordisms without critical points over one level of the last time. -/
def planeSlice : appendLast ⋙ planeRegular.toDiagram ⟶ fieldBord (colouredFrameType Directions) :=
  Functor.whiskerLeft appendLast (inv planeFrames) ≫ Extension.levelSlice

/-- Cutting undoes the products. -/
theorem planeLevel_planeSlice : planeLevel ≫ planeSlice = 𝟙 _ := by
  rw [planeLevel, planeSlice, Category.assoc, ← Functor.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
    Functor.whiskerLeft_id', Category.id_comp, Extension.levelProduct_levelSlice]

/-- The bordisms over one level of the last time and their degeneracies in that direction. -/
def planeInclusion :
    forgetLast ⋙ appendLast ⋙ planeRegular.toDiagram ⟶ planeRegular.toDiagram :=
  Functor.whiskerRight appendLastAdjunction.counit planeRegular.toDiagram

/-- These are among all bordisms without critical points. -/
theorem mono_planeInclusion : Mono planeInclusion := by
  have : ∀ d, Mono (planeInclusion.app d) := fun d ↦ by
    have := Extension.isSplitMono_counit d
    exact inferInstanceAs (Mono (planeRegular.toDiagram.map (appendLastAdjunction.counit.app d)))
  exact NatTrans.mono_of_mono_app _

/-- The products factor through the bordisms over one level. -/
theorem planeLevel_planeInclusion :
    Functor.whiskerLeft forgetLast planeLevel ≫ planeInclusion = regularFields := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  let F := fieldBord (colouredFrameType Directions)
  let ε := appendLastAdjunction.counit.app d
  have hε : forgetAppendIso.inv.app (forgetLast.obj d) ≫ forgetLast.map ε = 𝟙 _ :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))
  have key : ∀ {Y Z A B A' B' : SSet.{0}} (i : Y ⟶ Z) (t : Z ⟶ A) (p : A ⟶ B) (m : B ⟶ B')
      (m' : A ⟶ A') (f : Z ⟶ Y) (t' : Y ⟶ A') (p' : A' ⟶ B'),
      t ≫ m' = f ≫ t' → p ≫ m = m' ≫ p' → i ≫ f = 𝟙 Y →
        ((𝟙 Y ≫ i ≫ t) ≫ p) ≫ m = t' ≫ p' := by
    intro Y Z A B A' B' i t p m m' f t' p' h₁ h₂ h₃
    simp only [Category.assoc, Category.id_comp]
    rw [h₂, reassoc_of% h₁, reassoc_of% h₃]
  exact key (F.map (forgetAppendIso.inv.app (forgetLast.obj d)))
    (toRegular.app (appendLast.obj (forgetLast.obj d)))
    (planeFrames.app (appendLast.obj (forgetLast.obj d))) (planeRegular.toDiagram.map ε)
    ((regularSub (framingStructure 2)).toDiagram.map ε) (F.map (forgetLast.map ε))
    (toRegular.app d) (planeFrames.app d) (toRegular.naturality ε).symm
    (planeFrames.naturality ε).symm
    ((F.map_comp _ _).symm.trans ((congrArg F.map hε).trans (F.map_id _)))

/-- The products are weak equivalences onto the bordisms over one level. -/
theorem isWeakEquivalence_planeLevel_app (x : Local.Index 1) :
    HigherCat.IsWeakEquivalence (planeLevel.app x) := by
  let i := (fieldBord (colouredFrameType Directions)).map (forgetAppendIso.inv.app x)
  have h : planeLevel.app x = (i ≫ toRegular.app (appendLast.obj x)) ≫
      planeFrames.app (appendLast.obj x) := by
    change (𝟙 _ ≫ i ≫ toRegular.app (appendLast.obj x)) ≫ planeFrames.app (appendLast.obj x) = _
    rw [Category.id_comp]
  rw [h]
  exact ((isWeakEquivalence_of_isIso i).comp
    (CobordismLow.Slices.isWeakEquivalence_toRegular_app _)).comp (isWeakEquivalence_of_isIso _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The theory of the cuts**: over a theory of curves without colours some theory of bordisms
without critical points has on the bordisms over one level of the last time, and on their
degeneracies, the values of that theory at the cuts. -/
theorem exists_sliceTheory (hC : IsSymmetricMonoidalComplete C)
    (x : (mapSpace (forgetLast ⋙ fieldBord (frameType 1 1)) (Local.model C)) _⦋0⦌) :
    ∃ r : (mapSpace planeRegular.toDiagram (Local.model C)) _⦋0⦌,
      (mapSpace.precomp planeInclusion (Local.model C)).app (op ⦋0⦌) r =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast planeSlice) (Local.model C)).app (op ⦋0⦌)
          ((mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌) x) := by
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have (X : Local.Diagram 2) : SSet.KanComplex (mapSpace X (Local.model C)) :=
    Canon.mapSpace.kanComplex hZ
  have := mono_planeInclusion
  let p := mapSpace.precomp planeInclusion (Local.model C)
  let q := mapSpace.precomp (Functor.whiskerLeft forgetLast planeLevel) (Local.model C)
  let s := mapSpace.precomp (Functor.whiskerLeft forgetLast planeSlice) (Local.model C)
  have : Fibration p := Canon.mapSpace.fibration_precomp planeInclusion hZ
  have hq : HigherCat.IsWeakEquivalence q := (Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_planeLevel_app (forgetLast.obj d))) hZ)
  have hpq : HigherCat.IsWeakEquivalence (p ≫ q) := by
    rw [← Canon.mapSpace.precomp_comp, planeLevel_planeInclusion]
    exact (Bridge.isWeakEquivalence_iff _).1
      (RotationSphere.isWeakEquivalence_precomp_regularFields hC)
  have hsq : s ≫ q = 𝟙 _ := by
    rw [← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp, planeLevel_planeSlice,
      Functor.whiskerLeft_id']
    exact Canon.mapSpace.precomp_id _ _
  let y := (mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌) x
  obtain ⟨r₀, hr₀⟩ := hpq.bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨r₀, rfl⟩ := SSet.π₀.mk_surjective r₀
  have he : SSet.π₀.mk (p.app (op ⦋0⦌) r₀) = SSet.π₀.mk (s.app (op ⦋0⦌) y) := by
    refine hq.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hsq]
    rw [SSet.mapπ₀_mk] at hr₀
    exact hr₀
  obtain ⟨r, hr, -⟩ := Canon.exists_vertex_over p r₀ he
  exact ⟨r, hr⟩

/-- The theory of the cuts is the given theory on the products of coloured curves. -/
theorem precomp_regularFields_sliceTheory
    {x : (mapSpace (forgetLast ⋙ fieldBord (frameType 1 1)) (Local.model C)) _⦋0⦌}
    {r : (mapSpace planeRegular.toDiagram (Local.model C)) _⦋0⦌}
    (h : (mapSpace.precomp planeInclusion (Local.model C)).app (op ⦋0⦌) r =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast planeSlice) (Local.model C)).app (op ⦋0⦌)
        ((mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌) x)) :
    (mapSpace.precomp regularFields (Local.model C)).app (op ⦋0⦌) r =
      (mapSpace.precomp forgetColour (Local.model C)).app (op ⦋0⦌) x := by
  rw [← planeLevel_planeInclusion, Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, h,
    ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp,
    planeLevel_planeSlice, Functor.whiskerLeft_id', Canon.mapSpace.precomp_id]
  rfl

end FusionFieldTheory.TwoDim
