import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.DivisorSurjective

/-!
# Orders of classes of trivialised torus torsors

On an integral locally Noetherian scheme the orders of a torsor of a split torus trivialised on a
non-empty open subset depend only on its isomorphism class.  When the complement consists of
finitely many closed points with discrete valuation rings as local rings, the orders there
identify the classes with the families of linear forms on the characters indexed by these points.

## Main results

* `AlgebraicGeometry.SplitTorus.classOrder`: the order of a class at a point.
* `AlgebraicGeometry.SplitTorus.bijective_classOrder`: the orders classify.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))}

/-- The right action underlying a torsor of a split torus. -/
@[implicit_reducible]
def torsorActObj (P : SchemeTorsor (scheme k M) Y) : RightActObj (scheme k M) P.tot where
  act := P.act
  act_one := P.action.act_one_point
  act_mul := P.action.act_mul

variable [Module.Free ℤ M] [IsIntegral Y.left] [IsLocallyNoetherian Y.left] {U : Y.left.Opens}
  [Nonempty U]

/-- The order at a point of a trivialised torsor. -/
def trivialisedOrder (x : Y.left) [IsDiscreteValuationRing (Y.left.presheaf.stalk x)]
    (a : TrivialisedTorsor (scheme k M) (openInclusion U)) : M →+ ℤ :=
  haveI := a.torsor.flat
  haveI := a.torsor.surjective
  haveI := a.torsor.locallyOfFinitePresentation
  letI := torsorActObj a.torsor
  torsorOrder (π := a.torsor.proj) (β := a.triv) a.torsor.isPullback a.triv_proj x

/-- **The order at a point of a class** of torsors trivialised on an open subset. -/
def classOrder (x : Y.left) [IsDiscreteValuationRing (Y.left.presheaf.stalk x)]
    (c : TrivialisedTorsor.Class (scheme k M) (openInclusion U)) : M →+ ℤ :=
  Quotient.liftOn c (trivialisedOrder x) fun a b ⟨e, he⟩ ↦ by
    have := a.torsor.flat
    have := a.torsor.surjective
    have := a.torsor.locallyOfFinitePresentation
    have := b.torsor.flat
    have := b.torsor.surjective
    have := b.torsor.locallyOfFinitePresentation
    let _ := torsorActObj a.torsor
    let _ := torsorActObj b.torsor
    exact (torsorOrder_map a.torsor.isPullback a.triv_proj b.torsor.isPullback b.triv_proj
      e.hom.hom e.hom.act_hom e.hom.hom_proj he).symm

/-- The order of the class of a trivialised torsor. -/
theorem classOrder_toClass (x : Y.left) [IsDiscreteValuationRing (Y.left.presheaf.stalk x)]
    (a : TrivialisedTorsor (scheme k M) (openInclusion U)) :
    classOrder x a.toClass = trivialisedOrder x a :=
  rfl

/-- The orders vanish on the open subset of the trivialisation. -/
theorem classOrder_eq_zero {x : Y.left} [IsDiscreteValuationRing (Y.left.presheaf.stalk x)]
    (hx : x ∈ U) (c : TrivialisedTorsor.Class (scheme k M) (openInclusion U)) :
    classOrder x c = 0 := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  have := a.torsor.flat
  have := a.torsor.surjective
  have := a.torsor.locallyOfFinitePresentation
  let _ := torsorActObj a.torsor
  exact torsorOrder_eq_zero a.torsor.isPullback a.triv_proj hx

variable [Module.Finite ℤ M]

/-- The orders outside the open subset determine the class. -/
theorem classOrder_injective
    (hdvr : ∀ y ∉ U, IsDiscreteValuationRing (Y.left.presheaf.stalk y))
    {c c' : TrivialisedTorsor.Class (scheme k M) (openInclusion U)}
    (h : ∀ y ∉ U, ∀ [IsDiscreteValuationRing (Y.left.presheaf.stalk y)],
      classOrder y c = classOrder y c') : c = c' := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c'
  have := a.torsor.flat
  have := a.torsor.surjective
  have := a.torsor.locallyOfFinitePresentation
  have := b.torsor.flat
  have := b.torsor.surjective
  have := b.torsor.locallyOfFinitePresentation
  let _ := torsorActObj a.torsor
  let _ := torsorActObj b.torsor
  obtain ⟨e, he, hact, hβ⟩ := exists_iso_of_torsorOrder_eq a.torsor.isPullback a.triv_proj
    b.torsor.isPullback b.triv_proj hdvr h
  exact TrivialisedTorsor.toClass_eq_iff.2 ⟨SchemeTorsor.isoMk e he hact, hβ⟩

/-- **The orders classify** torsors trivialised away from finitely many closed points with
discrete valuation rings as local rings. -/
theorem bijective_classOrder [IsNoetherianRing k] (hfin : (U : Set Y.left)ᶜ.Finite)
    (hcl : ∀ y ∉ U, IsClosed ({y} : Set Y.left))
    (hdvr : ∀ y ∉ U, IsDiscreteValuationRing (Y.left.presheaf.stalk y)) :
    Function.Bijective fun (c : TrivialisedTorsor.Class (scheme k M) (openInclusion U))
      (y : {y : Y.left // y ∉ U}) ↦ haveI := hdvr y.1 y.2; classOrder y.1 c := by
  refine ⟨fun c c' h ↦ classOrder_injective hdvr fun y hy _ ↦ congrFun h ⟨y, hy⟩, fun D ↦ ?_⟩
  classical
  obtain ⟨P, π, inst, hP, _, _, _, β, hβ, hD⟩ := exists_torsorOrder_eq hfin.toFinset
    (fun y hy ↦ hcl y (hfin.mem_toFinset.1 hy)) (fun y hy ↦ hdvr y (hfin.mem_toFinset.1 hy)) U
    (fun y ↦ by simp) (fun y ↦ if hy : y ∉ U then D ⟨y, hy⟩ else 0)
  let T : SchemeTorsor (scheme k M) Y :=
    { tot := P
      proj := π
      action := .ofPoints RightActObj.act RightActObj.act_one RightActObj.act_mul
      act_proj := hP.w
      isPullback := hP
      flat := inferInstance
      surjective := inferInstance
      locallyOfFinitePresentation := inferInstance }
  refine ⟨TrivialisedTorsor.toClass ⟨T, β, hβ⟩, funext fun ⟨y, hy⟩ ↦ ?_⟩
  have := hdvr y hy
  refine (@hD y (hfin.mem_toFinset.2 hy) _).trans ?_
  rw [dif_pos hy]

end AlgebraicGeometry.SplitTorus
