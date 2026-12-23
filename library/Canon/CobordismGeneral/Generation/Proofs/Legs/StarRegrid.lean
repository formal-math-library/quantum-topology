import Canon.CobordismGeneral.Generation.Proofs.Legs.StarSqueeze
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates
import Canon.CobordismGeneral.Sites.Proofs.Patches.Sweep

/-!
# The squeeze of a family over a star profile

Let a family with fields, in any dimension, have a star profile in its last two directions whose
graph contains the points at which a member does not submerse onto the last two times.  This is
all that the squeeze asks: its intervals are regular, so it deforms the family, naturally where
the profiles agree.

## Main definitions

* `CobordismGeneral.Generation.starSqueezeSweep`: the deformation of a map of simplicial sets.

## Main results

* `CobordismGeneral.Generation.surjects_starSqueezeGrid`: the moving intervals are regular.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Sites (gridOf familyOf sweepOfGrid)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ}

/-- Outside the graph of a profile over its fold a family submerses onto the last two times. -/
def IsAxis {k : Fin (j + 2) → ℕ} {l : ℕ} (M : BordismFamily (j + 2) m k l)
    (C : StarProfile (lastTwoGrid (gridOf M.intervals))) : Prop :=
  ∀ (z : Ambient (j + 2)) (s : Canon.TopologicalSimplex l), (z, s) ∈ M.total →
    ¬ SurjectsOntoTimesFrom (verticalTangent M.total (z, s)) (Fin.last j).castSucc →
      z.2 (Fin.last j).castSucc ∈ C.foldSet s ∧
        z.2 (Fin.last (j + 1)) = C.profile (z.2 (Fin.last j).castSucc, s)

variable {k : Fin (j + 2) → ℕ} {l : ℕ} {M : BordismFamily (j + 2) m k l}
  {C : StarProfile (lastTwoGrid (gridOf M.intervals))}
  {q : Canon.TopologicalSimplex l × I} {z : Ambient (j + 2)}

/-- **The squeeze is regular**: over each moving interval the member submerses onto the times from
its direction. -/
theorem surjects_starSqueezeGrid (hC : IsAxis M C) (hz : (z, q.1) ∈ M.total)
    (hspan : z.2 ∈ (starSqueezeGrid (gridOf M.intervals) C).span q) (r : Fin (j + 2))
    (i : Fin (k r + 1))
    (hi : z.2 r ∈ Icc ((starSqueezeGrid (gridOf M.intervals) C).lo r i q)
      ((starSqueezeGrid (gridOf M.intervals) C).hi r i q)) :
    SurjectsOntoTimesFrom (verticalTangent M.total (z, q.1)) r := by
  induction r using direction_cases with
  | h₀ a =>
    rw [(starSqueezeGrid_lower _ C a i q).1, (starSqueezeGrid_lower _ C a i q).2] at hi
    exact M.isBordismFamily_total.submersive (z, q.1) hz _ i hi
  | h₁ =>
    by_contra hs
    obtain ⟨hX, hF⟩ := hC z q.1 hz hs
    have hF' := hspan (lastDirections j 1)
    rw [(starSqueezeGrid_lastTwo _ C 1 _).1, (starSqueezeGrid_lastTwo _ C 1 _).2] at hF'
    rw [(starSqueezeGrid_lastTwo _ C 0 i).1, (starSqueezeGrid_lastTwo _ C 0 i).2] at hi
    exact C.notMem_Icc_squeezeGrid (z := q) hX (hF ▸ hF') i hi
  | h₂ =>
    rw [(starSqueezeGrid_lastTwo _ C 1 i).1, (starSqueezeGrid_lastTwo _ C 1 i).2] at hi
    obtain ⟨hlo, hhi⟩ := StarProfile.squeezeGrid_levels (C := C) (z := q) i
    exact M.isBordismFamily_total.submersive (z, q.1) hz _ i
      ⟨hlo.trans hi.1, hi.2.trans hhi⟩

variable {F : FieldType (j + 2)} {d : Local.Index (j + 2)} {K : SSet.{0}}
  (τ : K ⟶ (fieldBord F).obj d)

/-- **The squeeze of a map** into the bordisms by star profiles of its values which agree on
faces. -/
def starSqueezeSweep
    (P : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      StarProfile (lastTwoGrid (gridOf (familyOf τ x).family.intervals)))
    (haxis : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsAxis (familyOf τ x).family (P x))
    (hset : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) t,
      (P (K.map f x)).foldSet t = (P x).foldSet (Canon.TopologicalSimplex.map f.unop t))
    (hprofile : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) t,
      ∀ X ∈ (P x).foldSet (Canon.TopologicalSimplex.map f.unop t),
        (P (K.map f x)).profile (X, t) =
          (P x).profile (X, Canon.TopologicalSimplex.map f.unop t)) :
    Sweep K ((fieldBord F).obj d) :=
  sweepOfGrid τ (fun _ x ↦ starSqueezeGrid (gridOf (familyOf τ x).family.intervals) (P x))
    (fun L L' f x ↦ starSqueezeGrid_eq _ (P x) (P (K.map f x))
      (Canon.TopologicalSimplex.map f.unop)
      (fun r i t ↦ by
        have hτ : familyOf τ (K.map f x) =
            (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
          NatTrans.naturality_apply τ f x
        exact ⟨by rw [hτ]; rfl, by rw [hτ]; rfl⟩)
      (hset f x) (hprofile f x))
    (fun _ x q r ↦ starSqueezeGrid_span _ (P x) r q)
    (fun _ x _ _ hz hspan r i hi ↦ surjects_starSqueezeGrid (haxis x) hz hspan r i hi)

end CobordismGeneral.Generation
