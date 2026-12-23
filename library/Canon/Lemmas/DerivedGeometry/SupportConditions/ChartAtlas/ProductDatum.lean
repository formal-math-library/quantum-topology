import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.KoszulChart
import Canon.Lemmas.InfinityCat.MapEdges
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The datum of a product of charts

For a section `s` of `f` up to a homotopy `h`, a family of charts with compatible edges has a
product: smooth algebras that are the products of those of the charts, points over them, and
edges `a`, `e` and `c` that project to those of the charts and satisfy the equation of a section.

## Main definitions

* `DerivedGeometry.Prestack.ProductDatum`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X V U : Prestack k}

/-- The edges `a` and `e` of a point and its image compose with the homotopy to the identity. -/
def IsSectionPair (s : X ⟶ V) (f : V ⟶ X) {h : X.points ⊗ Δ[1] ⟶ X.points}
    (h₀ : ι₀ ≫ h = Hom.points (s ≫ f)) (h₁ : ι₁ ≫ h = 𝟙 X.points) {x : X.points _⦋0⦌}
    {v : V.points _⦋0⦌} (a : Edge x ((Hom.points f).app _ v))
    (e : Edge v ((Hom.points s).app _ x)) : Prop :=
  homMk a.toTruncated ≫ homMk (e.map (Hom.points f)).toTruncated ≫
    homMk (component h h₀ h₁ x).toTruncated = 𝟙 _

/-- The product of a finite family of charts. -/
structure ProductDatum {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V} {h : X.points ⊗ Δ[1] ⟶ X.points}
    (h₀ : ι₀ ≫ h = Hom.points (s ≫ f)) (h₁ : ι₁ ≫ h = 𝟙 X.points) {m : ℕ}
    (K : Fin m → KoszulChart f s g) where
  /-- the algebra of the point of `X` -/
  A : CommAlgCat.{u} k
  /-- the algebra of the point of `V` -/
  B : CommAlgCat.{u} k
  /-- the algebra of the point of `U` -/
  C : CommAlgCat.{u} k
  smooth_A : Algebra.Smooth k A
  smooth_B : Algebra.Smooth k B
  smooth_C : Algebra.Smooth k C
  /-- the map of `f` -/
  sigma : A ⟶ B
  /-- the map of `s` -/
  eps : B ⟶ A
  /-- the map of `g` -/
  gamma : B ⟶ C
  section_eps : sigma ≫ eps = 𝟙 A
  ker_fg : (RingHom.ker eps.hom).FG
  projective_conormal :
    Module.Projective (B ⧸ RingHom.ker eps.hom) (RingHom.ker eps.hom).Cotangent
  /-- the point of `X` -/
  x : X.points _⦋0⦌
  /-- the point of `V` -/
  v : V.points _⦋0⦌
  /-- the point of `U` -/
  w : U.points _⦋0⦌
  x_proj : X.proj.app _ x = discreteVertex A
  v_proj : V.proj.app _ v = discreteVertex B
  w_proj : U.proj.app _ w = discreteVertex C
  /-- the edge of `f` -/
  a : SSet.Edge x ((Hom.points f).app _ v)
  /-- the edge of `s` -/
  e : SSet.Edge v ((Hom.points s).app _ x)
  /-- the edge of `g` -/
  c : SSet.Edge v ((Hom.points g).app _ w)
  a_over : X.proj.app _ a.edge = (discreteEdge sigma).edge
  e_over : V.proj.app _ e.edge = (discreteEdge eps).edge
  c_over : V.proj.app _ c.edge = (discreteEdge gamma).edge
  isSectionPair : IsSectionPair s f h₀ h₁ a e
  smooth_x : IsSmoothPoint X x
  smooth_v : IsSmoothPoint V v
  smooth_w : IsSmoothPoint U w
  exists_initial : ∃ q : (pointFibreProduct (Hom.points s) v : SSet.{u + 1}) _⦋0⦌,
    IsStronglyInitial q ∧ q.1.1 = x ∧ (slicePointEdge q.1.2).edge = e.edge
  /-- the projections of `A` -/
  projA : ∀ i, A ⟶ (K i).A
  /-- the projections of `B` -/
  projB : ∀ i, B ⟶ (K i).B
  /-- the projections of `C` -/
  projC : ∀ i, C ⟶ (K i).C
  bijective_A : Function.Bijective fun (a : A) i ↦ (projA i).hom a
  bijective_B : Function.Bijective fun (b : B) i ↦ (projB i).hom b
  bijective_C : Function.Bijective fun (c : C) i ↦ (projC i).hom c
  sigma_proj : ∀ i, sigma ≫ projB i = projA i ≫ (K i).sigma
  eps_proj : ∀ i, eps ≫ projA i = projB i ≫ (K i).eps
  gamma_proj : ∀ i, gamma ≫ projC i = projB i ≫ (K i).gamma
  /-- the edge to the point of `X` of a chart -/
  edgeX : ∀ i, SSet.Edge x (K i).x
  /-- the edge to the point of `V` of a chart -/
  edgeV : ∀ i, SSet.Edge v (K i).v
  /-- the edge to the point of `U` of a chart -/
  edgeW : ∀ i, SSet.Edge w (K i).w
  edgeX_over : ∀ i, X.proj.app _ (edgeX i).edge = (discreteEdge (projA i)).edge
  edgeV_over : ∀ i, V.proj.app _ (edgeV i).edge = (discreteEdge (projB i)).edge
  edgeW_over : ∀ i, U.proj.app _ (edgeW i).edge = (discreteEdge (projC i)).edge
  a_comm : ∀ i, homMk a.toTruncated ≫ homMk ((edgeV i).map (Hom.points f)).toTruncated =
    homMk (edgeX i).toTruncated ≫ homMk (K i).a.toTruncated
  e_comm : ∀ i, homMk e.toTruncated ≫ homMk ((edgeX i).map (Hom.points s)).toTruncated =
    homMk (edgeV i).toTruncated ≫ homMk (K i).e.toTruncated
  c_comm : ∀ i, homMk c.toTruncated ≫ homMk ((edgeW i).map (Hom.points g)).toTruncated =
    homMk (edgeV i).toTruncated ≫ homMk (K i).c.toTruncated

end DerivedGeometry.Prestack
