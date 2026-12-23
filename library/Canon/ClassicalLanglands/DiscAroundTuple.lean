import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCommRingCat

/-!
# The affine disc around a tuple of moving points

For points `x i : S ⟶ X` over a base, the graphs are sections of `X ×_B S → S`; the functions on
the infinitesimal neighbourhoods of their union form a tower, whose limit is the topological ring
of functions on the formal completion. The affine disc is the spectrum of this ring.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]

/-- The ideal in `X ×_B S` of the sum of the graphs of a tuple of `S`-points of `X`, added as
divisors: the product of the ideals of the graphs.  The sources have a smooth curve over a field, an
affine `S` and a non-empty tuple; here `X` and `S` are any schemes over any base, and the tuple may
be empty.

See more: zhu-intro-affine-grassmannians p.38; beilinson-drinfeld-hitchin p.206
Convention: graphs are added as divisors, so the ideals are multiplied; the support and the completion are those of the union. -/
def graphsIdeal (x : ι → (S ⟶ X)) : (pullback X.hom S.hom).IdealSheafData :=
  ∏ i, (pullback.lift (x i).left (𝟙 S.left) (by simp)).ker

/-- The infinitesimal neighbourhoods of the union of the graphs, ordered by inclusion. -/
def graphsNeighbourhood (x : ι → (S ⟶ X)) : ℕ ⥤ Scheme.{u} where
  obj n := (graphsIdeal x ^ (n + 1)).subscheme
  map {n m} h := Scheme.IdealSheafData.inclusion fun U ↦ by
    simpa using Ideal.pow_le_pow_right (Nat.add_le_add_right (leOfHom h) 1)
  map_id n := by
    rw [← cancel_mono (graphsIdeal x ^ (n + 1)).subschemeι]
    simp
  map_comp {n m l} f g := by
    rw [← cancel_mono (graphsIdeal x ^ (l + 1)).subschemeι]
    simp

/-- The projections of the neighbourhoods of the graphs to the test scheme. -/
def graphsProjection (x : ι → (S ⟶ X)) : Cocone (graphsNeighbourhood x) where
  pt := S.left
  ι.app _ := Scheme.IdealSheafData.subschemeι _ ≫ pullback.snd X.hom S.hom
  ι.naturality n m h := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact Scheme.IdealSheafData.inclusion_subschemeι_assoc _ _

/-- A ring with the discrete topology. -/
def discreteRing (R : CommRingCat.{u}) : TopCommRingCat.{u} :=
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  .of R

/-- The topological algebra of functions on the formal completion along the union of the graphs,
over the functions on the test scheme: the limit of the discrete rings of functions on the
infinitesimal neighbourhoods.  `X` is any scheme over any base, not only a smooth curve over a
field, and the tuple may be empty.

See more: zhu-intro-affine-grassmannians p.39
Convention: the formula is used for any test scheme, not only an affine one. -/
def discAlgebra (x : ι → (S ⟶ X)) : Under (discreteRing Γ(S.left, ⊤)) :=
  let F := (graphsNeighbourhood x).op ⋙ Scheme.Γ
  let A := limit F
  let f : A →+* ∀ n, F.obj n := RingHom.pi fun n ↦ (limit.π F n).hom
  let _ (n : ℕᵒᵖ) : TopologicalSpace (F.obj n) := ⊥
  have (n : ℕᵒᵖ) : DiscreteTopology (F.obj n) := ⟨rfl⟩
  let _ : TopologicalSpace A := .induced f inferInstance
  have := continuousAdd_induced f
  have := continuousMul_induced f
  have : IsTopologicalRing A := IsTopologicalSemiring.toIsTopologicalRing ⟨⟩
  have : DiscreteTopology (discreteRing Γ(S.left, ⊤)) := ⟨rfl⟩
  .mk (Y := .of A) ⟨(limit.lift F (Scheme.Γ.mapCone (graphsProjection x).op)).hom,
    continuous_of_discreteTopology⟩

/-- The ring of functions on the formal completion along the union of the graphs.  `X` is any scheme
over any base, not only a smooth curve over a field, and the tuple may be empty.

See more: zhu-intro-affine-grassmannians p.39
Convention: the topological algebra `discAlgebra` as a ring, of which the spectrum is taken: the ring alone is kept, the topology of the source being that of the kernels of the projections; the formula is used for any test scheme, not only an affine one. -/
def discRing (x : ι → (S ⟶ X)) : CommRingCat.{u} :=
  .of (discAlgebra x).right

/-- The affine disc around the tuple: the spectrum of the functions on the formal completion.  The
source has a smooth curve over a field, an affine `S` and a non-empty tuple; here `X` and `S` are
any schemes over any base, and the tuple may be empty.

See more: zhu-intro-affine-grassmannians p.39 -/
def affineDisc (x : ι → (S ⟶ X)) : Scheme.{u} :=
  Spec (discRing x)

/-- The map from an infinitesimal neighbourhood of the graphs to the affine disc. -/
def neighbourhoodToDisc (x : ι → (S ⟶ X)) (n : ℕ) :
    (graphsNeighbourhood x).obj n ⟶ affineDisc x :=
  ((graphsNeighbourhood x).obj n).toSpecΓ ≫
    Spec.map (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n))

/-- A map from the affine disc to `X ×_B S` is the canonical one when it restricts to the
inclusion on every infinitesimal neighbourhood of the graphs.  The source has a smooth curve over a
field, an affine `S` and a non-empty tuple; here `X` and `S` are any schemes over any base, and the
tuple may be empty.

See more: zhu-intro-affine-grassmannians p.39 -/
def IsDiscInclusion (x : ι → (S ⟶ X)) (i : affineDisc x ⟶ pullback X.hom S.hom) : Prop :=
  ∀ n, neighbourhoodToDisc x n ≫ i = (graphsIdeal x ^ (n + 1)).subschemeι

end ClassicalLanglands
