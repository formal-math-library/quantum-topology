import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Mathlib.CategoryTheory.Enriched.EnrichedCat


open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe w v u

set_option quotPrecheck false in
local notation "vtx" i => (SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm i) : Δ[0] ⟶ Δ[1])

namespace CategoryTheory

noncomputable def NFoldSimplicialObject.discreteFirst (m : ℕ) :
    SSet.{u} ⥤ NFoldSimplicialObject (m + 1) DeltaGenerated.{u} :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0) ⋙
    (Functor.whiskeringRight _ _ _).obj (TopCat.discrete ⋙ TopCat.toDeltaGenerated)

namespace InftyNCategory

open NFoldSimplicialObject

variable {m : ℕ}

structure Correspondence (C D : InftyNCategory.{u} (m + 1)) where
  total : InftyNCategory.{u} (m + 1)
  proj : total.obj ⟶ (discreteFirst m).obj Δ[1]
  inclTarget : D.obj ⟶ total.obj
  inclSource : C.obj ⟶ total.obj
  toPointTarget : D.obj ⟶ (discreteFirst m).obj Δ[0]
  toPointSource : C.obj ⟶ (discreteFirst m).obj Δ[0]
  isPullback_target :
    IsPullback inclTarget toPointTarget proj ((discreteFirst m).map (vtx 0))
  isPullback_source :
    IsPullback inclSource toPointSource proj ((discreteFirst m).map (vtx 1))

end InftyNCategory

structure EnrichedCategory.Correspondence (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C D : Type u) [EnrichedCategory V C] [EnrichedCategory V D] where
  obj : C → D → V
  actSource : ∀ c c' d, obj c d ⊗ (c ⟶[V] c') ⟶ obj c' d
  actTarget : ∀ c d d', (d' ⟶[V] d) ⊗ obj c d ⟶ obj c d'
  actSource_id : ∀ c d, (ρ_ _).inv ≫ obj c d ◁ eId V c ≫ actSource c c d = 𝟙 _
  actTarget_id : ∀ c d, (λ_ _).inv ≫ eId V d ▷ obj c d ≫ actTarget c d d = 𝟙 _
  actSource_comp : ∀ c c' c'' d, actSource c c' d ▷ (c' ⟶[V] c'') ≫ actSource c' c'' d =
    (α_ _ _ _).hom ≫ obj c d ◁ eComp V c c' c'' ≫ actSource c c'' d
  actTarget_comp : ∀ c d d' d'', (d'' ⟶[V] d') ◁ actTarget c d d' ≫ actTarget c d' d'' =
    (α_ _ _ _).inv ≫ eComp V d'' d' d ▷ obj c d ≫ actTarget c d d''
  act_comm : ∀ c c' d d', (α_ _ _ _).inv ≫ actTarget c d d' ▷ (c ⟶[V] c') ≫ actSource c c' d' =
    (d' ⟶[V] d) ◁ actSource c c' d ≫ actTarget c' d d'

def EnrichedCategory.CatAdj (V : Type v) [Category.{w} V] [MonoidalCategory V] :=
  EnrichedCat.{w, v, u} V

instance (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    Quiver (EnrichedCategory.CatAdj.{w, v, u} V) where
  Hom C D := @EnrichedCategory.Correspondence V _ _ C.α D.α C.str D.str

end CategoryTheory
