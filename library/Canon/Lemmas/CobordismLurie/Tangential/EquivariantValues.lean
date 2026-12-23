import Canon.CobordismLurie.Equivariant
import Canon.CobordismLurie.FullyDualizableAction
import Canon.Lemmas.CategoryTheory.Monoidal.ModMapUnit
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.FurtherNotions.YonedaRigid.RealisedCategory
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne

/-!
# Equivariant maps to equivalent spaces with an action

Let a simplicial group `G` act freely on `S`.  For a space `A` with an action of `G` and a map from
`A` to a space `Y` on which `G` need not act, the equivariant maps from `S` to `A` are a space over
the maps from `S` to `Y`.  Spaces that are equivalent over `Y`, by equivariant weak equivalences,
give equivalent spaces of equivariant maps over the maps from `S` to `Y`.

The spaces in between need not be Kan complexes.  They are replaced by the singular complexes of
their realisations, on which `G` acts, and these are spaces over `Y` because a Kan complex is a
retract of the singular complex of its realisation.

## Main definitions and results

* `HigherCat.AreWeaklyEquivalentOver U V`: a finite row of weak equivalences over `B` joins the
  simplicial sets `U` and `V` over `B`.
* `HigherCat.equivariantValues S P`: the equivariant maps, over the maps from `S` to `Y`.
* `HigherCat.areWeaklyEquivalentOver_equivariantValues`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open FurtherNotions.YonedaRigid
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- Two simplicial sets over `B` are weakly equivalent over `B` when a finite row of weak
equivalences that commute with the maps to `B`, in either direction, joins them. -/
def AreWeaklyEquivalentOver {B : SSet.{u}} (U V : Over B) : Prop :=
  Relation.EqvGen (fun U V : Over B => ∃ f : U ⟶ V, IsWeakEquivalence f.left) U V

attribute [local instance] monoidalSingular

/-- The unit of realisation and singular complex commutes with products. -/
theorem isMonoidal_unit : NatTrans.IsMonoidal (F₂ := singular.{u}) sSetTopAdj.unit where
  unit := by
    rw [unit_tensorUnit]
    exact Category.id_comp _
  tensor A B := by
    rw [unit_tensor]
    exact Category.id_comp _

attribute [local instance] isMonoidal_unit

/-- The unit of realisation and singular complex is a monomorphism. -/
theorem mono_unit (X : SSet.{u}) : Mono (sSetTopAdj.unit.app X) := by
  have : ∀ k, Mono ((sSetTopAdj.unit.app X).app k) := fun k => by
    obtain ⟨⟨n⟩⟩ := k
    exact (mono_iff_injective _).2 fun s t h => SSet.simplexMap_injective
      ((TopCat.toSSetObjEquiv _ (Opposite.op ⦋n⦌)).symm.injective h)
  exact NatTrans.mono_of_mono_app _

/-- A Kan complex is a retract of the singular complex of its realisation. -/
theorem exists_retraction_unit (Y : SSet.{u}) [SSet.KanComplex Y] :
    ∃ r : singular.obj Y ⟶ Y, sSetTopAdj.unit.app Y ≫ r = 𝟙 Y := by
  have := mono_unit Y
  have := TangleGeneral.anodyneExtensions_of_isWeakEquivalence
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit Y) _
    ((HomotopicalAlgebra.fibration_iff _).1
      ((HomotopicalAlgebra.isFibrant_iff Y).1 inferInstance))
  have sq : CommSq (𝟙 Y) (sSetTopAdj.unit.app Y) (Limits.terminal.from Y)
    (Limits.terminal.from _) := ⟨Limits.terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

variable {G Y : SSet.{u}} [GrpObj G] (S : SSet.{u}) [ModObj G S]

/-- The equivariant maps from `S` to a space `A` with an action of `G` and a map to `Y`, as a space
over the maps from `S` to `Y`. -/
def equivariantValues (P : Σ A : Mod SSet.{u} G, A.X ⟶ Y) : Over ((ihom S).obj Y) :=
  Over.mk ((equivariantHom G S P.1.X).ι ≫ (ihom S).map P.2)

variable {S}

/-- An equivariant weak equivalence over `Y`. -/
theorem exists_hom_equivariantValues (hS : CobordismLurie.IsLevelwiseFree G S)
    {P Q : Σ A : Mod SSet.{u} G, A.X ⟶ Y} [SSet.KanComplex P.1.X] [SSet.KanComplex Q.1.X]
    (f : P.1 ⟶ Q.1) (hf : IsEquivariantWeakEquivalence f) (h : f.hom ≫ Q.2 = P.2) :
    ∃ g : equivariantValues S P ⟶ equivariantValues S Q, IsWeakEquivalence g.left := by
  refine ⟨Over.homMk (CobordismLow.equivariantPostcomp S f.hom) ?_,
    CobordismLow.isWeakEquivalence_equivariantPostcomp hS f.hom hf⟩
  change CobordismLow.equivariantPostcomp S f.hom ≫ (equivariantHom G S Q.1.X).ι ≫
    (ihom S).map Q.2 = (equivariantHom G S P.1.X).ι ≫ (ihom S).map P.2
  have e : CobordismLow.equivariantPostcomp S f.hom ≫ (equivariantHom G S Q.1.X).ι =
      (equivariantHom G S P.1.X).ι ≫ (ihom S).map f.hom := rfl
  rw [← h, Functor.map_comp, ← Category.assoc, e, Category.assoc]

/-- **Equivariant maps to equivalent spaces.**  Kan complexes with an action of `G` that are
equivalent over a Kan complex `Y` receive, from a space `S` on which `G` acts freely, spaces of
equivariant maps that are weakly equivalent over the maps from `S` to `Y`. -/
theorem areWeaklyEquivalentOver_equivariantValues [SSet.KanComplex Y]
    (hS : CobordismLurie.IsLevelwiseFree G S) {P Q : Σ A : Mod SSet.{u} G, A.X ⟶ Y}
    [SSet.KanComplex P.1.X] [SSet.KanComplex Q.1.X] (h : CobordismLurie.AreEquivalentOver P Q) :
    AreWeaklyEquivalentOver (equivariantValues S P) (equivariantValues S Q) := by
  obtain ⟨r, hr⟩ := exists_retraction_unit Y
  have hu (A : SSet.{u}) : IsWeakEquivalence (sSetTopAdj.unit.app A) :=
    CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit A
  let T (P : Σ A : Mod SSet.{u} G, A.X ⟶ Y) : Σ A : Mod SSet.{u} G, A.X ⟶ Y :=
    ⟨(Mod.mapUnit G (F := singular) sSetTopAdj.unit).obj P.1, singular.map P.2 ≫ r⟩
  have hT (P) : SSet.KanComplex (T P).1.X := inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj _))
  have hPT (P) [SSet.KanComplex P.1.X] : AreWeaklyEquivalentOver (equivariantValues S P)
      (equivariantValues S (T P)) := by
    refine .rel _ _ (exists_hom_equivariantValues hS
      ((Mod.toMapUnit G (F := singular) sSetTopAdj.unit).app P.1) (hu _) ?_)
    change sSetTopAdj.unit.app P.1.X ≫ singular.map P.2 ≫ r = P.2
    have e : P.2 ≫ sSetTopAdj.unit.app Y = sSetTopAdj.unit.app P.1.X ≫ singular.map P.2 :=
      sSetTopAdj.unit.naturality P.2
    rw [← Category.assoc, ← e, Category.assoc, hr, Category.comp_id]
  refine (hPT P).trans _ _ _ (.trans _ _ _ ?_ ((hPT Q).symm _ _))
  induction h with
  | rel P Q h =>
    obtain ⟨f, hf, h⟩ := h
    refine .rel _ _ (exists_hom_equivariantValues hS
      ((Mod.mapUnit G (F := singular) sSetTopAdj.unit).map f) ?_ ?_)
    · refine (hu P.1.X).of_comp_left ?_
      rw [show sSetTopAdj.unit.app P.1.X ≫
        ((Mod.mapUnit G (F := singular) sSetTopAdj.unit).map f).hom =
          f.hom ≫ sSetTopAdj.unit.app Q.1.X from (sSetTopAdj.unit.naturality f.hom).symm]
      exact IsWeakEquivalence.comp hf (hu _)
    · change singular.map f.hom ≫ singular.map Q.2 ≫ r = singular.map P.2 ≫ r
      rw [← h, Functor.map_comp, Category.assoc]
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

end HigherCat
