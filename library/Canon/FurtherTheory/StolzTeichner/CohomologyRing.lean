import Canon.FurtherTheory.StolzTeichner.HomotopyRing
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.Convenient.HomSpace

/-!
# Function ring spectra and cohomology rings

The maps from a space `L` to the spaces of an orthogonal ring spectrum `A` form an orthogonal ring
spectrum `A^L`, which is commutative if `A` is. For a compact Hausdorff space `K` and a commutative
ring spectrum `A`, the ring `A⁰(K) = π₀(A^K)` is the zeroth cohomology ring of `K` with coefficients
in `A`.

## Main definitions

* `FurtherTheory.functionRing`: the functor `(A, L) ↦ A^L`.
* `FurtherTheory.cohomologyRing`: the functor `(A, K) ↦ A⁰(K)`.
-/

open CategoryTheory Opposite Topology

noncomputable section

namespace FurtherTheory

open FurtherNotions

/-- The space of maps `L → X` that are continuous along maps from compact Hausdorff spaces to `L`.
-/
abbrev MapSpace (L X : Type) [TopologicalSpace L] [TopologicalSpace X] : Type :=
  ContinuousMapGeneratedBy (fun K : CompHaus.{0} => (K : Type)) L X

namespace MapSpace

variable {L X T : Type} [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace T]

theorem continuous_iff {f : T → MapSpace L X} :
    Continuous f ↔ ∀ {K : CompHaus.{0}} (p : C(K, L)), Continuous fun q : T × K => f q.1 (p q.2) :=
  ContinuousMapGeneratedBy.continuous_iff.trans (forall₂_congr fun _ _ =>
    ⟨fun h => ContinuousMap.continuous_uncurry_of_continuous ⟨_, h⟩,
      fun h => ContinuousMap.continuous_of_continuous_uncurry _ h⟩)

theorem ext {f g : MapSpace L X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

end MapSpace

/-- The ring spectrum `A^L` of maps from a space `L` to an orthogonal ring spectrum `A`: its `n`-th
space is the space of maps `L → A_n`, and its structure is the pointwise one. -/
def functionRingObj (A : OrthogonalRing) (L : Type) [TopologicalSpace L] : OrthogonalRing where
  X n := MapSpace L (A.X n)
  base n := ⟨fun _ => A.base n, continuous_const.continuousGeneratedBy⟩
  act n g f := ⟨fun x => A.act n g (f x), fun _ p =>
    (A.continuous_act n).comp (continuous_const.prodMk (f.prop p))⟩
  σ n m k h f v := ⟨fun x => A.σ n m k h (f x) v, fun _ p =>
    (A.continuous_σ n m k h).comp ((f.prop p).prodMk continuous_const)⟩
  μ n m k h f g := ⟨fun x => A.μ n m k h (f x) (g x), fun _ p =>
    A.continuous_mul h (f.prop p) (g.prop p)⟩
  ι := ⟨fun _ => A.ι, continuous_const.continuousGeneratedBy⟩
  act_one n f := MapSpace.ext fun x => A.act_one n (f x)
  act_mul n g g' f := MapSpace.ext fun x => A.act_mul n g g' (f x)
  act_base n g := MapSpace.ext fun _ => A.act_base n g
  continuous_act n := MapSpace.continuous_iff.2 fun p => (A.continuous_act n).comp
    ((continuous_fst.comp continuous_fst).prodMk ((MapSpace.continuous_iff.1 continuous_snd p).comp
      (continuous_fst.prodMk continuous_snd)))
  continuous_σ n m k h := MapSpace.continuous_iff.2 fun p => (A.continuous_σ n m k h).comp
    ((MapSpace.continuous_iff.1 continuous_fst p).prodMk (continuous_snd.comp continuous_fst))
  kcont_μ _ _ _ h _ f := MapSpace.continuous_iff.2 fun p => A.continuous_mul h
    (MapSpace.continuous_iff.1 (continuous_fst.comp f.continuous) p)
    (MapSpace.continuous_iff.1 (continuous_snd.comp f.continuous) p)
  σ_base n m k h v := MapSpace.ext fun _ => A.σ_base n m k h v
  σ_infty n m k h f := MapSpace.ext fun x => A.σ_infty n m k h (f x)
  σ_zero n f := MapSpace.ext fun x => A.σ_zero n (f x)
  σ_assoc n m p k l h h' f a b := MapSpace.ext fun x => A.σ_assoc n m p k l h h' (f x) a b
  σ_equivariant n m k h g g' g'' hg f v :=
    MapSpace.ext fun x => A.σ_equivariant n m k h g g' g'' hg (f x) v
  μ_base n m k h f g := ⟨MapSpace.ext fun x => (A.μ_base n m k h (A.base n) (g x)).1,
    MapSpace.ext fun x => (A.μ_base n m k h (f x) (A.base m)).2⟩
  μ_equivariant n m k h g g' g'' hg f f' :=
    MapSpace.ext fun x => A.μ_equivariant n m k h g g' g'' hg (f x) (f' x)
  μ_assoc n m p k l h h' f f' f'' :=
    MapSpace.ext fun x => A.μ_assoc n m p k l h h' (f x) (f' x) (f'' x)
  μ_unit n f := ⟨MapSpace.ext fun x => (A.μ_unit n (f x)).1,
    MapSpace.ext fun x => (A.μ_unit n (f x)).2⟩
  σ_eq_μ n m k h f v := MapSpace.ext fun x => A.σ_eq_μ n m k h (f x) v
  central n g hg f t := MapSpace.ext fun x => A.central n g hg (f x) t

/-- The functor `(A, L) ↦ A^L`, covariant in the ring spectrum `A` by composition and contravariant
in the space `L` by precomposition.

See more: schwede-symmetric-spectra p.54
Convention: ring spectra are orthogonal. -/
def functionRing : OrthogonalRing ⥤ TopCat.{0}ᵒᵖ ⥤ OrthogonalRing where
  obj A :=
    { obj L := functionRingObj A L.unop
      map g :=
        { f n f := f.comp ⟨g.unop, g.unop.hom.continuous.continuousGeneratedBy⟩
          continuous_f n := MapSpace.continuous_iff.2 fun p =>
            MapSpace.continuous_iff.1 continuous_id (g.unop.hom.comp p)
          f_base n := rfl
          f_act n C x := rfl
          f_σ n m k h x v := rfl
          f_μ n m k h x y := rfl
          f_ι := rfl } }
  map φ :=
    { app L :=
        { f n := .comp ⟨φ.f n, (φ.continuous_f n).continuousGeneratedBy⟩
          continuous_f n := MapSpace.continuous_iff.2 fun p =>
            (φ.continuous_f n).comp (MapSpace.continuous_iff.1 continuous_id p)
          f_base n := MapSpace.ext fun _ => φ.f_base n
          f_act n C x := MapSpace.ext fun _ => φ.f_act n C _
          f_σ n m k h x v := MapSpace.ext fun _ => φ.f_σ n m k h _ v
          f_μ n m k h x y := MapSpace.ext fun _ => φ.f_μ n m k h _ _
          f_ι := MapSpace.ext fun _ => φ.f_ι } }

/-- The functor `(A, L) ↦ A^L` for commutative ring spectra `A`: the ring spectrum `A^L` is then
commutative too. -/
def commutativeFunctionRing :
    CommutativeRingSpectrum ⥤ TopCat.{0}ᵒᵖ ⥤ CommutativeRingSpectrum where
  obj A := IsCommutativeRing.lift (functionRing.obj A.obj) fun _ n m k h h' _ _ =>
    MapSpace.ext fun _ => A.property n m k h h' _ _
  map φ :=
    { app L := ObjectProperty.homMk ((functionRing.map φ.hom).app L) }

/-- The functor `(A, K) ↦ A⁰(K) = π₀(A^K)`: the zeroth cohomology rings of compact Hausdorff spaces
with coefficients in commutative orthogonal ring spectra. -/
def cohomologyRing :
    CommutativeRingSpectrum ⥤ CompHaus.{0}ᵒᵖ ⥤ CommRingCat.{0} :=
  commutativeFunctionRing ⋙ (Functor.whiskeringLeft _ _ _).obj compHausToTop.op ⋙
    (Functor.whiskeringRight _ _ _).obj homotopyRing

end FurtherTheory
