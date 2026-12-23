/-
The ribbon graphs of shells of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.BentStrands
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.StrandDrawings

/-!
# The ribbon graph of a shell

A ball with a decorated sphere as boundary is embedded into itself.  What remains of it without the
image is the shell of the embedding.  A Reshetikhin–Turaev theory sees the shell as a bordism with a
ribbon graph: the lines are ribbons, and on every wall a skeleton is drawn, whose edges are ribbons
coloured by the algebra of the wall.  If the regions belong to several categories, the colours are
objects of their product.

## Main definitions

* `DefectTQFT.RTDefect.IsPieceDrawing h l e`: the strand of the piece `l` of a wall.
* `DefectTQFT.RTDefect.IsDrawnCylinder e g W`: the cylinder over the sphere with the drawing `e`.
* `DefectTQFT.RTDefect.IsShellRibbonisation h f W`: the bordism `W` is the shell of `f` with such a
  ribbon graph.
-/

open ComplementaryLemmas.RTDefect BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR
  MonoidalCategory RibbonGraphB Set TensorCat
open Braid (BraidGroup)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Bend

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] {ι : Type*}
  (V : ι → B)

/-- A turn of a strand at its end.  A strand of the lower row is bent up, so its dual is turned. -/
def bentTurn : ∀ e : Bool × ι, (V e.2 ≅ V e.2) →
    (MappingCylinder.endObj V e ⟶ MappingCylinder.endObj V e)
  | (true, _), f => f.hom
  | (false, _), f => leftAdjointMate f.inv

end Bend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

open MappingCylinder

attribute [local instance] Functor.obj.instComonObj

variable (d) in
/-- The objects at the punctures, in their order on the equator. -/
abbrev endRow (i : Fin (size d.marks)) : (regionProduct E d.regions).carrier :=
  endObj StrandLabel.obj (ends d i)

open MonObj ComonObj Obj in
/-- The drawing `e` is a strand across the piece of wall `l`, which is listed along the wall.  It
starts at the unit of the algebra of the wall, split in two.  Its ends run to the punctures at the
ends of the piece, behind the equator or in front of it like the piece, and are joined to the lines
there by the actions of the algebra.  A full turn of the strand is drawn as a coupon. -/
def IsPieceDrawing (_ : IsEquator d left right back) (l : List ℕ)
    (e : RibbonDiagramB (regionProduct E d.regions).carrier (wordRow (List.ofFn (endRow d)))
      (wordRow (List.ofFn (endRow d)))) : Prop :=
  ∃ b c i j, ∃ m n u t : ℕ, ∃ w s a a',
    (d.around b i)[m]? = some u ∧ (d.around c j)[n]? = some t ∧
    (d.strand b i).actions[m]? = some ⟨w, if b then -1 else 1, a⟩ ∧
    (d.strand c j).actions[n]? = some ⟨w, s, a'⟩ ∧
    IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks b)[i], u] <+: l ∧
    [(d.marks c)[j], t] <+: l.reverse ∧
    let behind : Bool := m < back b i
    let turn := rowTurn (regionProduct E d.regions).twist behind (place ⟨b, i⟩) (place ⟨c, j⟩)
      (if b then m else n) (if b then n else m) (w.mon E).X
    e = strandDiagram behind (η ≫ Δ[(wallFunctor P E _ w.2.1 w.2.2).obj w.1.surface.obj])
      (endRow d) (place ⟨b, i⟩) (place ⟨c, j⟩)
      (turn ▷ _ ≫ endAct d behind (if b then -1 else 1) ⟨b, i⟩ a) (endAct d behind s ⟨c, j⟩ a')

open scoped Manifold ContDiff

section Cylinder

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {Y Y' : FreeMonoidalCategory (B × Bool)} {S : DecoratedSurface B}

/-- The bordism `W` is a cylinder over the sphere with the drawing `e` in it, and its inner end is
read through `g`: the points of the inner sphere, with the lower ends of `e`, are carried by `g` to
the outer one, and so is the drawing at every height.  The weight is `0`. -/
def IsDrawnCylinder (e : RibbonDiagramB B Y Y')
    (g : (faceSphere (RibbonDiagramB.boundary Y)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (W : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary Y)) S) : Prop :=
  ∃ ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S.surface.carrier),
    CGP.IsCylinderMap W.toBordismB g ψ ∧
    W.graph.figure = Figure.image (𝓡∂ (2 + 1))
      (fun p => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one p.2.2, g (facePoint (p.1, p.2.1))))
      ({z ∈ e.figure.1 | z.1 ∈ openCube}, e.figure.2) ∧
    W.weight = 0

end Cylinder

/-- The diffeomorphism `g` of the sphere with a row of punctures is the map `f` of the decorated
sphere in a chart, up to an isotopy that keeps the punctures. -/
def IsDrawnAs (h : IsEquator d left right back) (f : d.sphere.Space ≃ₜ d.sphere.Space)
    (g : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier) :
    Prop :=
  let N := size d.marks
  ∃ (c : d.sphere.Space ≃ₜ OnePoint ℂ)
    (H : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
      (ClosedOrientedManifold.sphere 2).carrier)),
    IsEquatorChart h c ∧ (∀ t, Function.Bijective fun x => H (t, x)) ∧
      (∀ x, H (0, rowChart N (c x)) = rowChart N (c (f x))) ∧ (∀ x, H (1, x) = g x) ∧
      ∀ t (i : Fin N), H (t, rowChart N (i : ℂ)) = H (0, rowChart N (i : ℂ))

/-- The bordism `W` is a ribbonisation of the shell of a map `f` of the decorated sphere that keeps
the punctures.

It is a cylinder over the sphere whose inner end is read through `f`.  The lines are ribbons.
Across every piece of wall between two punctures runs a strand of the algebra of the wall.  The map
carries the framing of the strand at a puncture past some walls, and a coupon turns it back. -/
def IsPuncturedRibbonisation (h : IsEquator d left right back)
    (f : d.sphere.Space ≃ₜ d.sphere.Space)
    (W : DecoratedCobordism (strandSphere d) (strandSphere d)) : Prop :=
  ∃ (β : BraidGroup (size d.marks)) (π : Equiv.Perm (Puncture d.marks)) (r : Puncture d.marks → ℤ)
    (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj) (T : ∀ i, endRow d i ⟶ endRow d i)
    (ls : List (List ℕ)) (es : List (RibbonDiagramB (regionProduct E d.regions).carrier
      (wordRow (List.ofFn (endRow d))) (wordRow (List.ofFn (endRow d)))))
    (g : (strandSphere d).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (strandSphere d).surface.carrier),
    (0 < size d.marks → IsDrawnAs h f g ∧ HasRibbonBraid h f β π r) ∧ MovesLike β g ∧
    (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) ∧
    (∀ q, T (place q) = eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)) ≫
      bentTurn StrandLabel.obj (q.1, d.strand q.1 q.2) (ρ q.1 q.2) ≫
        eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)).symm) ∧
    ls.Nodup ∧ (∀ l, l ∈ ls ↔ ∃ e, IsPieceDrawing h l e) ∧ ls.Forall₂ (IsPieceDrawing h) es ∧
    IsDrawnCylinder (es.foldr .comp (rowCoupons (endRow d) T)) g W

/-- The bordism `W` is a **ribbonisation** `R(H_f, t)` of the shell `H_f` of a map `f` of the
decorated sphere: what remains of the ball on this sphere when its image under an embedding that
restricts to `f` is removed.

It is the cylinder over the sphere, and its inner end is read through `f`.  The lines are straight
ribbons, and so are the lines over the punctures on the walls.  Between two of them every wall is a
rectangle, and one strand of the algebra of the wall cuts it into two discs.  Every vertex has three
edges, so this is an admissible skeleton `t`; another one gives the same map
(`DefectTQFT.RTDefect.IsSkeletonChange.map_eq`).  Where `f` turns the tangent vector at a puncture
past walls, the ribbon carries the isomorphism of the cyclic structure of its label.  The punctures
on the walls are chosen, so `f` is first moved, by maps of the decorated sphere, until it keeps
them.

See more: cmrss-reshetikhin-turaev-tqfts p.17
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.25
See more: crs-orbifolds-reshetikhin-turaev p.13 -/
def IsShellRibbonisation (h : IsEquator d left right back) (f : d.sphere.Space ≃ₜ d.sphere.Space)
    (W : DecoratedCobordism (strandSphere d) (strandSphere d)) : Prop :=
  ∃ f', Homeomorph.IsotopicThrough (decoratedGroup d.sphere) f f' ∧ IsPuncturedRibbonisation h f' W

end DefectTQFT.RTDefect

end
