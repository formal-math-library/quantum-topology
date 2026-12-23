import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid

/-!
# Deformations of bordisms of every dimension, natural in the simplices

Two ways to deform the bordisms over the simplices of a simplicial set at once: by placed labelled
patches over each simplex times the interval which agree on faces, and, for fields of any type, by
intervals moving over each simplex times the interval, inside the spans and with submersive
members.

## Main definitions

* `CobordismGeneral.Sites.sweepOfPatches`: the deformation given by labelled patches.
* `CobordismGeneral.Sites.familyOf`, `sweepOfGrid`: the deformation given by moving intervals.
-/

open CategoryTheory Simplicial Opposite Set Function Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation (Coord)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (Sweep IsRegridding regrid regrid_reindex mem_total_regridFamily_iff)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Sites

variable {n : ℕ} {d : Local.Index n} {K : SSet.{0}}

section Patches

variable {A : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    Patches (Canon.TopologicalSimplex L.unop.len × I) n (Bridge.toCanonGamma.obj d.1).card}
  {D : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  (tag : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), Fin (A x).num →
    (Fin n → ℝ) × (Canon.TopologicalSimplex L.unop.len × I) → Fin n → Coord n)

/-- Labelled patches over each simplex times the interval, placed and agreeing on faces, deform
into the labelled bordisms. -/
def sweepOfPatches (hA : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (A x).IsPlaced (D x))
    (ha : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) i, ContinuousOn (tag x i) ((A x).dom i))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L'.unop.len × I)),
        labelled (hA (K.map f x)) (ha (K.map f x)) (a := ⦋b⦌) w =
          labelled (hA x) (ha x) (a := ⦋b⦌)
            (((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)).comp w)) :
    Sweep K ((fieldBord (labelType n)).obj d) where
  value _ x b w := labelled (hA x) (ha x) (a := ⦋b⦌) w
  map_value _ x b c α w := (labelled_comp_map (hA x) (ha x) (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map := hface

end Patches

section Grid

variable {F : FieldType n} (τ : K ⟶ (fieldBord F).obj d)
  (G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len)

/-- The family with fields that a map assigns to a simplex. -/
abbrev familyOf {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    StructuredFamily (fieldStructure F) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop :=
  τ.app L x

/-- Moving intervals which are regular along a simplex regrid it along all maps of parameters. -/
theorem isRegridding_of_movingGrid {L : SimplexCategoryᵒᵖ} {x : K.obj L}
    (hspan : ∀ q r, ((familyOf τ x).family.intervals r).lo 0 q.1 ≤ (G x).lo r 0 q ∧
      (G x).hi r (Fin.last _) q ≤ ((familyOf τ x).family.intervals r).hi (Fin.last _) q.1)
    (hreg : ∀ q (z : Ambient n), (z, q.1) ∈ (familyOf τ x).family.total → z.2 ∈ (G x).span q →
      ∀ r j, z.2 r ∈ Icc ((G x).lo r j q) ((G x).hi r j q) →
        SurjectsOntoTimesFrom (verticalTangent (familyOf τ x).family.total (z, q.1)) r)
    {b : SimplexCategory}
    (w : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex L.unop.len × I)) :
    IsRegridding (familyOf τ x) ((ContinuousMap.fst).comp w) ((G x).grid w) where
  span i s := hspan (w s) i
  regular p hbox hp i j hij := hreg (w p.2) p.1 hp ((MovingGrid.mem_box_grid _ _).1 hbox) i j hij

/-- **Moving the intervals, any dimension and fields.** Intervals moving over each simplex times
the interval, agreeing on faces, inside the spans and regular, deform the bordisms naturally in
the simplices. -/
def sweepOfGrid
    (hG : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L), G (K.map f x) =
      (G x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)))
    (hspan : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) q r,
      ((familyOf τ x).family.intervals r).lo 0 q.1 ≤ (G x).lo r 0 q ∧
      (G x).hi r (Fin.last _) q ≤ ((familyOf τ x).family.intervals r).hi (Fin.last _) q.1)
    (hreg : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) q (z : Ambient n),
      (z, q.1) ∈ (familyOf τ x).family.total → z.2 ∈ (G x).span q →
      ∀ r j, z.2 r ∈ Icc ((G x).lo r j q) ((G x).hi r j q) →
        SurjectsOntoTimesFrom (verticalTangent (familyOf τ x).family.total (z, q.1)) r) :
    Sweep K ((fieldBord F).obj d) where
  value _ x b w := regrid (isRegridding_of_movingGrid τ G (hspan x) (hreg x) (b := ⦋b⦌) w)
  map_value _ x b c α w := regrid_reindex (a := ⦋b⦌) (e := ⦋c⦌) _ α _
  value_map L L' f x b w := by
    have hτ : familyOf τ (K.map f x) =
        (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
      NatTrans.naturality_apply τ f x
    refine StructuredFamily.eq_of_value_eq
      (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))
      fun p hp hp' ↦ ?_
    · change (G (K.map f x)).grid w = _
      rw [hG f x]
      rfl
    · change (timeParam p ∈ ((G (K.map f x)).grid w).box ∧
          (p.1, (w p.2).1) ∈ (familyOf τ (K.map f x)).family.part β) ↔ _
      rw [hG f x, hτ]
      refine and_congr Iff.rfl ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨-, β', hβ, hp⟩ := hp
        exact Option.some_injective _ hβ ▸ hp
      · exact ⟨((familyOf τ x).family.isBordismFamily β).mem_box _ hp, β, rfl, hp⟩
    · have h₁ := ((mem_total_regridFamily_iff (isRegridding_of_movingGrid τ G (hspan (K.map f x))
        (hreg (K.map f x)) (b := ⦋b⦌) w)).1 hp).2
      exact (StructuredFamily.value_congr hτ h₁ (hτ ▸ h₁)).trans rfl

end Grid

end CobordismGeneral.Sites
