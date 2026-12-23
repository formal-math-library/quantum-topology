import Canon.CategoryTheory.Monad.Algebra
import Canon.AlgebraicTopology.Operad.Augmentation
import Canon.AlgebraicTopology.LoopSpace.Approximation
import Canon.AlgebraicTopology.LoopSpace.Basic

/-!
# Infinite loop sequences and weak homotopy equivalences

This file collects the notions in which recognition principles for iterated loop spaces are
stated.

* `ContinuousMap.IsWeakHomotopyEquiv`: the continuous maps that are bijective on path components
  and on all homotopy groups, whatever the base point.
* `Operad.UnbasedAlgebra.IsHom`: the maps compatible with the actions of an operad on two spaces.
* `InfiniteLoopSequence`: sequences of based spaces in which every term is identified with the
  loops on its successor. They form a category, which `InfiniteLoopSequence.equivLoopSequence`
  compares with `PointedTopCat.LoopSequence ⊤`, and on which the functors
  `InfiniteLoopSequence.shift` act by reindexing.
-/

universe u v

open CategoryTheory Topology
open Topology.Homotopy unitInterval

namespace ContinuousMap

variable {X : Type u} {T : Type v}
  [TopologicalSpace X] [TopologicalSpace T] (φ : C(X, T))

/-- A continuous map sends path components to path components; this is the resulting function. -/
def onPathComponents :
    ZerothHomotopy X → ZerothHomotopy T :=
  Quotient.map' φ fun _ _ joined => joined.map φ.continuous

/-- The function that a continuous map `φ` induces on homotopy groups indexed by `J`, based at `p`
in the source and at `φ p` in the target. On representatives it is postcomposition with `φ`. -/
def onHomotopyGroup (J : Type*) (p : X) :
    HomotopyGroup J X p → HomotopyGroup J T (φ p) :=
  Quotient.map'
    (fun ω : Ω^ J X p => ⟨φ.comp ω.1, fun s hs => congrArg φ (ω.2 s hs)⟩)
    fun _ _ homotopic => ContinuousMap.HomotopicRel.comp_continuousMap homotopic φ

/-- Weak homotopy equivalences: continuous maps `φ` that are bijective on path components and for
which `π_n X p → π_n T (φ p)` is bijective for all `n` and all base points `p`. When `n ≥ 1` these
are homomorphisms of groups, hence isomorphisms. The case `n = 0` adds nothing to the requirement
on path components.

See more: antieau-elmanto-primer-unstable-motivic p.5
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.198.
See more: Miller, Lectures on Algebraic Topology (18.905/906, 2021), Definition 46.5 -/
def IsWeakHomotopyEquiv : Prop :=
  Function.Bijective (onPathComponents φ) ∧
    ∀ (m : ℕ) (p : X), Function.Bijective (onHomotopyGroup φ (Fin m) p)

end ContinuousMap

/-- The condition that a continuous map between two spaces with an action of the same operad
respects all the operations. For operations of arity `0` it amounts to preserving the base
point. -/
def Operad.UnbasedAlgebra.IsHom
    {P : Operad.{u}} {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (α : P.UnbasedAlgebra X) (β : P.UnbasedAlgebra Y) (g : C(X, Y)) : Prop :=
  ∀ {k : ℕ} (op : P.ops k) (xs : Fin k → X), g (α.act op xs) = β.act op (g ∘ xs)

/-- A sequence of based spaces `Y₀, Y₁, …` together with based homeomorphisms `Yᵢ ≃ ΩYᵢ₊₁`. Here
`Ω` is the space of loops at the base point with the compact-open topology, based at the constant
loop. -/
structure InfiniteLoopSequence :
    Type (u + 1) where
  /-- The space in position `n`. -/
  space : ℕ → Type u
  [top : ∀ n, TopologicalSpace (space n)]
  /-- The chosen point of space `i`. -/
  base : ∀ i,
    space i
  /-- The homeomorphism from each space to the loops on its successor. -/
  toLoop : ∀ n,
    space n ≃ₜ Path (base (n + 1)) (base (n + 1))
  /-- The homeomorphisms take base points to constant loops. -/
  toLoop_base : ∀ n,
    toLoop n (base n) = Path.refl (base (n + 1))

namespace InfiniteLoopSequence

attribute [instance] top

/-- Morphisms of infinite loop sequences: families of based maps `gᵢ` such that the structural
homeomorphisms identify `gᵢ` with `Ωgᵢ₊₁`. -/
@[ext]
structure Hom
    (Y Z : InfiniteLoopSequence.{u}) where
  /-- The map between the spaces in position `i`. -/
  app : ∀ i,
    C(Y.space i, Z.space i)
  /-- The components preserve base points. -/
  app_base : ∀ n,
    app n (Y.base n) = Z.base n
  /-- Looping a component gives the component before it. -/
  toLoop_app : ∀ n a s,
    Z.toLoop n (app n a) s = app (n + 1) (Y.toLoop n a s)

/-- Infinite loop sequences form a category, with composition taken in each position. -/
instance category :
    LargeCategory InfiniteLoopSequence.{u} where
  Hom := Hom
  id A :=
    { app n := ContinuousMap.id (A.space n)
      app_base _ := rfl
      toLoop_app _ _ _ := rfl }
  comp g h :=
    { app n := (h.app n).comp (g.app n)
      app_base n := by
        have e := congrArg (h.app n) (g.app_base n)
        exact e.trans (h.app_base n)
      toLoop_app n a s := by
        have e := h.toLoop_app n (g.app n a) s
        exact e.trans (congrArg (h.app (n + 1)) (g.toLoop_app n a s)) }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

/-- The functor regarding an infinite loop sequence as a loop sequence of pointed topological
spaces. -/
def toLoopSequence :
    InfiniteLoopSequence.{u} ⥤ PointedTopCat.LoopSequence.{u} ⊤ where
  obj A :=
    ⟨fun n => PointedTopCat.of (A.space n.1) (A.base n.1),
      fun n _ =>
        Under.isoMk (TopCat.isoOfHomeo (A.toLoop n)) (TopCat.ext fun _ => A.toLoop_base n)⟩
  map φ :=
    ⟨fun n => Under.homMk (TopCat.ofHom (φ.app n.1)) (TopCat.ext fun _ => φ.app_base n.1),
      fun n _ =>
        Under.UnderMorphism.ext
          (TopCat.ext fun a => Path.ext (funext fun s => φ.toLoop_app n a s))⟩

/-- The functor in the other direction, which unpacks a loop sequence of infinite length in
`PointedTopCat` into its spaces, base points and homeomorphisms. -/
def ofLoopSequence :
    PointedTopCat.LoopSequence.{u} ⊤ ⥤ InfiniteLoopSequence.{u} where
  obj A :=
    { space n := (A.obj ⟨n, le_top⟩).right
      base n := (A.obj ⟨n, le_top⟩).pt
      toLoop n := TopCat.homeoOfIso ((Under.forget _).mapIso (A.iso n le_top))
      toLoop_base n := by
        have w := Under.w (A.iso n le_top).hom
        exact ConcreteCategory.congr_hom w PUnit.unit }
  map φ :=
    { app n := (φ.app ⟨n, le_top⟩).right.hom
      app_base n := by
        have w := Under.w (φ.app ⟨n, le_top⟩)
        exact ConcreteCategory.congr_hom w PUnit.unit
      toLoop_app n a s :=
        congrArg (fun ω : Path _ _ => ω s)
          (ConcreteCategory.congr_hom (congrArg CommaMorphism.right (φ.comm n le_top)) a) }

/-- The two functors above are mutually inverse, so that infinite loop sequences are the same as
loop sequences of infinite length in `PointedTopCat`. -/
def equivLoopSequence :
    InfiniteLoopSequence.{u} ≌ PointedTopCat.LoopSequence.{u} ⊤ :=
  .mk toLoopSequence ofLoopSequence
    (NatIso.ofComponents (fun A => { hom := 𝟙 A, inv := 𝟙 A }) fun _ => Hom.ext rfl)
    (NatIso.ofComponents
      (fun A =>
        { hom :=
            ⟨fun _ => Under.homMk (𝟙 _),
              fun _ _ => Under.UnderMorphism.ext rfl⟩
          inv :=
            ⟨fun _ => Under.homMk (𝟙 _),
              fun _ _ => Under.UnderMorphism.ext rfl⟩ })
      fun _ =>
        PointedTopCat.LoopSequence.Hom.ext rfl)

/-- For `k ≥ 0`, the functor `Δᵏ` forgetting the first `k` spaces: `ΔᵏY` has `Yₖ₊ᵢ` in
position `i`. -/
def shiftNat (k : ℕ) :
    InfiniteLoopSequence.{u} ⥤ InfiniteLoopSequence.{u} where
  obj A :=
    { space := fun n => A.space (k + n)
      top := fun n => A.top (k + n)
      base := fun n => A.base (k + n)
      toLoop := fun n => A.toLoop (k + n)
      toLoop_base := fun n => A.toLoop_base (k + n) }
  map φ :=
    { app := fun n => φ.app (k + n)
      app_base := fun n => φ.app_base (k + n)
      toLoop_app := fun n => φ.toLoop_app (k + n) }

/-- The functor `Δ⁻¹`, which moves every space one position up and puts `ΩY₀` in position `0`. -/
def deshift :
    InfiniteLoopSequence.{u} ⥤ InfiniteLoopSequence.{u} where
  obj A :=
    { space := fun
        | 0 => Path (A.base 0) (A.base 0)
        | m + 1 => A.space m
      top := fun
        | 0 => (inferInstance : TopologicalSpace (Path (A.base 0) (A.base 0)))
        | m + 1 => A.top m
      base := fun
        | 0 => Path.refl _
        | m + 1 => A.base m
      toLoop := fun
        | 0 => Homeomorph.refl _
        | m + 1 => A.toLoop m
      toLoop_base := fun
        | 0 => rfl
        | m + 1 => A.toLoop_base m }
  map φ :=
    { app := fun
        | 0 =>
          ⟨fun ω => (ω.map (φ.app 0).continuous).cast (φ.app_base 0).symm (φ.app_base 0).symm,
            Path.continuous_uncurry_iff.1 ((φ.app 0).continuous.comp continuous_eval)⟩
        | m + 1 => φ.app m
      app_base := fun
        | 0 => Path.ext (funext fun _ => φ.app_base 0)
        | m + 1 => φ.app_base m
      toLoop_app := fun
        | 0 => fun _ _ => rfl
        | m + 1 => φ.toLoop_app m }
  map_id _ := by
    refine Hom.ext (funext fun n => ?_)
    cases n <;> exact rfl
  map_comp _ _ := by
    refine Hom.ext (funext fun n => ?_)
    cases n <;> exact rfl

/-- The functor `Δʲ` for an arbitrary integer `j`. When `j` is negative it is obtained by applying
`InfiniteLoopSequence.deshift` repeatedly. -/
def shift :
    ℤ → (InfiniteLoopSequence.{u} ⥤ InfiniteLoopSequence.{u})
  | .ofNat m => shiftNat m
  | .negSucc m => m.rec deshift fun _ G => G ⋙ deshift

/-- Iterating the structural homeomorphisms identifies `Y₀` with the `k`-fold loop space of `Yₖ`;
this is the adjoint map `Y₀ × Iᵏ → Yₖ`. -/
def loopEval (Y : InfiniteLoopSequence.{u}) :
    (k : ℕ) → Y.space 0 → (Fin k → I) → Y.space k
  | 0, p => fun _ => p
  | m + 1, p => fun s =>
    Y.toLoop m (Y.loopEval m p (s ∘ Fin.castSucc)) (s (Fin.last m))

end InfiniteLoopSequence
