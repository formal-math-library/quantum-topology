import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Yoneda

/-!
# Globular sets up to a fixed dimension

We define the category whose objects are the globes of dimension at most `n`, the presheaves on
it, and, among these, the cells and their boundary spheres. The source is Schommer-Pries's thesis
on two-dimensional extended field theories, §2.7 and §2.9.

The relations `ss = st` and `ts = tt` reduce a word in the generators `s` and `t` to its first
letter, so that for `j < k` there are precisely two morphisms from `j` to `k`. We take this as the
definition: a non-identity morphism is a `Bool`, with `false` standing for the source side, and a
composite inherits the side of its first factor.

## Contents

* `CategoryTheory.GlobeCategory n` is the category of globes; `GlobeCategory.src` and
  `GlobeCategory.tgt` are its generators.
* `CategoryTheory.GlobularSet n` is the category of presheaves on it, and `GlobularSet.cell` gives
  the representables.
* `GlobularSet.boundary k`, for `k ≤ n + 1`, is obtained by gluing two `(k - 1)`-cells along their
  common boundary. It comes with `GlobularSet.boundaryInclusion` and `GlobularSet.collapse`.
* `GlobularSet.acyclic` is the class of maps with the right lifting property against the boundary
  inclusions; `GlobularSet.acyclicFibration` also asks for lifts against the top collapse.
-/

namespace CategoryTheory

open Limits

/-- The globes of dimension at most `n`, each given by its dimension `dim ≤ n`. These are the
objects of the globe category. -/
structure GlobeCategory (n : ℕ) where
  /-- The dimension of the globe. -/
  dim : ℕ
  /-- The bound on the dimension. -/
  le : dim ≤ n

namespace GlobeCategory

variable {N : ℕ}

/-- The morphisms between globes: identities, and for each strictly smaller dimension one face on
either side. -/
inductive Hom {n : ℕ} : GlobeCategory n → GlobeCategory n → Type
  /-- The identity morphism. -/
  | id (x : GlobeCategory n) : Hom x x
  /-- The inclusion of `j` into `k` as the face on the side `ε`. -/
  | face {j k : GlobeCategory n} (below : j.dim < k.dim) (ε : Bool) : Hom j k

/-- The composite of two morphisms of globes. When both are faces, the side of the first one is
kept. -/
def Hom.comp {n : ℕ} {a b c : GlobeCategory n} (f : Hom a b) (g : Hom b c) : Hom a c :=
  match f with
  | .id _ => g
  | .face lt₁ ε =>
    match g with
    | .id _ => .face lt₁ ε
    | .face lt₂ _ => .face (Nat.lt_trans lt₁ lt₂) ε

/-- Globes of dimension at most `N` form a small category. -/
instance : SmallCategory (GlobeCategory N) where
  Hom := GlobeCategory.Hom
  id x := .id x
  comp p q := p.comp q
  id_comp _ := rfl
  comp_id := by
    intro _ _ p
    cases p <;> rfl
  assoc := by
    intro _ _ _ _ p q r
    cases p <;> cases q <;> cases r <;> rfl

variable (i : ℕ) (hi : i < N)

/-- The source generator `s`, from the `i`-globe to the `(i + 1)`-globe. -/
def src : (⟨i, hi.le⟩ : GlobeCategory N) ⟶ ⟨i + 1, hi⟩ :=
  .face i.lt_succ_self false

/-- The target generator `t`, from the `i`-globe to the `(i + 1)`-globe. -/
def tgt : (⟨i, hi.le⟩ : GlobeCategory N) ⟶ ⟨i + 1, hi⟩ :=
  .face i.lt_succ_self true

/-- The globular relations `ss = st` and `ts = tt`, written in the order of the graph: following a
morphism from `m` to `m + 1` by the source or by the target gives the same result. -/
theorem comp_src_eq_comp_tgt (m : ℕ) (hm : m + 1 < N)
    (e : (⟨m, (m.le_succ.trans hm.le)⟩ : GlobeCategory N) ⟶ ⟨m + 1, hm.le⟩) :
    e ≫ src (m + 1) hm = e ≫ tgt (m + 1) hm := by
  rcases e with _ | _
  rfl

end GlobeCategory

/-- The category of globular sets of dimension at most `N`, that is, of set-valued presheaves on
the globe category. -/
abbrev GlobularSet (N : ℕ) :=
  (GlobeCategory N)ᵒᵖ ⥤ Type

namespace GlobularSet

variable {N : ℕ}

/-- The representable globular set on the `i`-dimensional globe, called the `i`-cell. -/
abbrev cell (i : ℕ) (hi : i ≤ N) : GlobularSet N :=
  yoneda.obj ⟨i, hi⟩

/-- The data built at step `k` of the recursive construction of boundaries. Besides the boundary
of the `k`-cell and its inclusion, it records the equation needed to map two `k`-cells, glued along
that boundary, into the `(k + 1)`-cell by source and target. -/
structure BoundaryStage (n k : ℕ) where
  /-- The boundary sphere of the `k`-cell. -/
  sphere : GlobularSet n
  /-- The map from the sphere to the `k`-cell, provided that `k ≤ n`. -/
  inclusion (hi : k ≤ n) : sphere ⟶ cell k hi
  /-- On the sphere, the source and target maps into the `(k + 1)`-cell coincide. -/
  globular (hi : k < n) :
    inclusion hi.le ≫ yoneda.map (GlobeCategory.src k hi) =
      inclusion hi.le ≫ yoneda.map (GlobeCategory.tgt k hi)

/-- The recursive construction of boundaries. It starts from the initial globular set; the boundary
of the `(i + 1)`-cell is then the pushout of two `i`-cells over the boundary of the `i`-cell, and
its inclusion is source on one copy and target on the other. -/
noncomputable def boundaryStage : (i : ℕ) → i ≤ N + 1 → BoundaryStage N i
  | 0, _ =>
    { sphere := ⊥_ _
      inclusion _ := initial.to _
      globular _ := initial.hom_ext _ _ }
  | i + 1, hi =>
    have hiN : i ≤ N := Nat.le_of_succ_le_succ hi
    let stage := boundaryStage i (hiN.trans N.le_succ)
    { sphere := pushout (stage.inclusion hiN) (stage.inclusion hiN)
      inclusion := fun hlt => pushout.desc (yoneda.map (GlobeCategory.src i hlt))
        (yoneda.map (GlobeCategory.tgt i hlt)) (stage.globular hlt)
      globular := fun hlt => by
        refine pushout.hom_ext ?_ ?_ <;>
          simp only [GlobeCategory.comp_src_eq_comp_tgt, ← Functor.map_comp,
            pushout.inl_desc_assoc, pushout.inr_desc_assoc] }

/-- The boundary sphere of the `i`-cell. It makes sense for all `i ≤ N + 1`, one dimension further
than the cells themselves. -/
noncomputable def boundary (i : ℕ) (hi : i ≤ N + 1) : GlobularSet N :=
  (boundaryStage i hi).sphere

variable (i : ℕ) (hi : i ≤ N)

/-- The canonical map from the boundary of the `i`-cell to the `i`-cell. -/
noncomputable def boundaryInclusion : boundary i (hi.trans N.le_succ) ⟶ cell i hi :=
  (boundaryStage i _).inclusion hi

/-- The first of the two `i`-cells making up the boundary of the `(i + 1)`-cell, namely the one on
the source side. -/
noncomputable def boundarySource : cell i hi ⟶ boundary (i + 1) (Nat.succ_le_succ hi) :=
  pushout.inl (boundaryInclusion i hi) (boundaryInclusion i hi)

/-- The second of the two `i`-cells making up the boundary of the `(i + 1)`-cell, namely the one on
the target side. -/
noncomputable def boundaryTarget : cell i hi ⟶ boundary (i + 1) (Nat.succ_le_succ hi) :=
  pushout.inr (boundaryInclusion i hi) (boundaryInclusion i hi)

/-- The fold map from the boundary of the `(i + 1)`-cell to the `i`-cell, which restricts to the
identity on both the source and the target copy. -/
noncomputable def collapse : boundary (i + 1) (Nat.succ_le_succ hi) ⟶ cell i hi :=
  pushout.desc (𝟙 (cell i hi)) (𝟙 (cell i hi)) rfl

/-- A map of globular sets is `i`-acyclic if, for every `m ≤ i`, it has the right lifting property
against the boundary inclusion of the `m`-cell. -/
def acyclic : MorphismProperty (GlobularSet N) :=
  fun _ _ p => ∀ (m : ℕ) (hm : m ≤ i), HasLiftingProperty (boundaryInclusion m (hm.trans hi)) p

/-- An acyclic fibration is a `d`-acyclic map of globular sets of dimension at most `d` which
moreover has the right lifting property against the collapse onto the `d`-cell of the boundary of
the `(d + 1)`-cell. -/
def acyclicFibration (d : ℕ) : MorphismProperty (GlobularSet d) :=
  fun _ _ p => acyclic d le_rfl p ∧ HasLiftingProperty (collapse d le_rfl) p

end GlobularSet

end CategoryTheory
