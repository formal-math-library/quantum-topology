/-
The labels of points of theories with surface defects.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing

/-!
# Labels of points

A point is labelled by a state of the sphere of regions, walls and lines around it: a morphism from
the product of the objects of the lines that arrive at the point to that of the lines that leave it.
For this the sphere is put around the morphism, so that an equator runs through all punctures, with
the arriving lines in a lower row and the leaving ones in an upper row.  The cylinder over the
sphere adds a strand of the algebra of a wall along every piece of the wall between two punctures,
and these strands may not change the morphism.

## Main definitions

* `DefectTQFT.RTDefect.PointLabel h`: the labels of a point with a surface around it that has the
  equator `h`.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj ComonObj Obj

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Strands

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- A strand of `A` that enters left of a row of objects, passes those before the place `p` and is
joined to the object at `p` by `f`. -/
def passAlong (behind : Bool) {A : B} {n : ℕ} (X : Fin n → B) (p : Fin n) :
    (A ⊗ X p ⟶ X p) → (A ⊗ orderedTensor X ⟶ orderedTensor X) :=
  p.succRecOn
    (motive := fun n p => ∀ X : Fin n → B,
      (A ⊗ X p ⟶ X p) → (A ⊗ orderedTensor X ⟶ orderedTensor X))
    (fun _ _ f => (α_ _ _ _).inv ≫ f ▷ _)
    (fun _ _ pass X f => (α_ _ _ _).inv ≫ strandCrossing behind A (X 0) ▷ _ ≫ (α_ _ _ _).hom ≫
      X 0 ◁ pass (fun i => X i.succ) f) X

/-- A strand of `A` that starts at `s`, with its right end joined to an object by `p` and then its
left end by `q`. -/
def joinEnds {A M N K : B} (s : 𝟙_ B ⟶ A ⊗ A) (p : A ⊗ M ⟶ N) (q : A ⊗ N ⟶ K) : M ⟶ K :=
  (λ_ M).inv ≫ s ▷ M ≫ (α_ A A M).hom ≫ A ◁ p ≫ q

/-- The turn of a strand that runs from the place `i` of a row to the place `j` of the same row: a
full one to the right in front of the row and to the left behind it.  If it comes back to the same
place, its ends are the walls `m` and `n` there, which are counted in this direction. -/
def rowTurn (θ : 𝟭 B ≅ 𝟭 B) (behind : Bool) (i j m n : ℕ) (A : B) : A ⟶ A :=
  if if i = j then m < n else i < j ↔ behind = false then θ.hom.app A else 𝟙 A

/-- The morphism `f` from a lower row of objects to an upper one with a strand of `A` along a piece
of a wall.  It starts at `s` and runs from the place `i` of the row `b`, where `a` joins it to the
object as the wall `m`, to the place `j` of the row `c`, where `a'` joins it as the wall `n`.  The
first `back` walls at the place `i` are behind `f` and the others in front of it. -/
def alongWall (θ : 𝟭 B ≅ 𝟭 B) {r : Bool → ℕ} {X : ∀ b, Fin (r b) → B} {A : B} (s : 𝟙_ B ⟶ A ⊗ A)
    (back m n : ℕ) (b c : Bool) (i : Fin (r b)) (j : Fin (r c)) (a : A ⊗ X b i ⟶ X b i)
    (a' : A ⊗ X c j ⟶ X c j) (f : orderedTensor (X false) ⟶ orderedTensor (X true)) :
    orderedTensor (X false) ⟶ orderedTensor (X true) :=
  let behind : Bool := m < back
  let turn := rowTurn θ behind i j m n A
  match b, c, passAlong behind (X b) i a, passAlong behind (X c) j a' with
  | false, true, p, q => joinEnds s (p ≫ f) q
  | true, false, p, q => joinEnds (s ≫ (β_ A A).inv) (q ≫ f) p
  | false, false, p, q => joinEnds s p (turn ▷ _ ≫ q) ≫ f
  | true, true, p, q => f ≫ joinEnds s (turn ▷ _ ≫ p) q

end Strands

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] Functor.obj.instComonObj

/-- The surface `d` has an equator with the ends `left` and `right`: a circle of edges in regions
which runs from the left end through the positive punctures to the right end and back through the
negative ones, with the tangent vectors to the right.  Seen from above, the walls at a puncture are
met counterclockwise: the first `back b i` behind the equator from the right to the left and then
those in front of it. -/
def IsEquator (d : SphereDrawing P E) (left right : ℕ)
    (back : ∀ b, Fin (d.marks b).length → ℕ) : Prop :=
  left ≠ right ∧ (∀ v ∈ [left, right], ∃ c, d.sphere.label {v} = some ⟨3, c⟩) ∧
    Cycle.Chain (fun u w => ∃ c, d.sphere.label {u, w} = some ⟨3, c⟩)
      (left :: d.marks true ++ right :: (d.marks false).reverse : List ℕ) ∧
    ∀ b i, ∃ l, [l, (d.marks b)[i], d.tangent b i] <:+: left :: d.marks b ++ [right] ∧
      IsAround d.sphere (d.marks b)[i] (if b then 1 else -1)
        (d.tangent b i :: (d.around b i).take (back b i) ++ l :: (d.around b i).drop (back b i))

/-- A label of a point with the surface `d` around it: a state of this surface.  The labels are the
state space `Z(S)` of the sphere `S` around the point: in every Reshetikhin–Turaev theory their
states are, once each, the image of the map of the ribbonised cylinder over `S`
(`DefectTQFT.RTDefect.exists_drawing_and_bijOn`).  This is the colimit over the punctures on the
walls (`DefectTQFT.RTDefect.PointLabel.bijective_directLimit`), one vector space for all drawings of
`S` (`DefectTQFT.RTDefect.PointLabel.exists_equiv`).

Convention: Z(S) is im Φ in Hom(X₁⊗…, Y₁⊗…), the space of R(S,τ); Φ is the product of one idempotent per piece of wall, so im Φ is what all pieces fix; parametrised neighbourhoods (KMRS 2.3), so no invariance; any drawing stands for its class; several categories: their product; negative points: reversed spheres; the invariance that is not asked is that under symmetries of the sphere, "irrelevant" in CRS, so all of Z(S) are labels; a class has one drawing in the source and here all of them, as part of the data; the standard position of S² is a circle of edges, with v along it, and all such circles give the same states.

The sphere is parametrised: an equator puts it into standard position.  Then the morphisms from the
product of the objects at the negative punctures to that of the objects at the positive ones are the
space of `R(S, τ)`.  The cylinder over the sphere adds a strand of the algebra of a wall along every
piece of the wall between two punctures, or from a puncture back to it.  This is an idempotent, and
the states are the morphisms in its image.  All equators of `d` give the same states.  The invariant
states are those that every shell fixes (`DefectTQFT.RTDefect.PointLabel.isInvariant_iff_isShell`).

See more: kmrs-domain-walls-between p.18
See more: cmrss-reshetikhin-turaev-tqfts p.19
See more: crs-orbifolds-reshetikhin-turaev p.12 -/
structure PointLabel {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} (_ : IsEquator d left right back) where
  /-- The morphism. -/
  hom : (orderedTensor fun i => (d.strand false i).obj) ⟶
    orderedTensor fun i => (d.strand true i).obj
  /-- The morphism is in the image of the cylinder, the product of the maps `ps`, which add the
  strands along all pieces of the walls.  A piece leaves the puncture `i` of the row `b` as the wall
  `m` and comes to the puncture `j` of the row `c` as the wall `n`.  Its strand starts at the unit
  of the algebra of the wall, split in two. -/
  hom_mem_range : ∃ ps : List (Module.End k _), hom ∈ LinearMap.range ps.prod ∧
    ∀ p, p ∈ ps ↔ ∃ b c i j l, ∃ m n u t : ℕ, ∃ w s a a',
      (d.around b i)[m]? = some u ∧ (d.around c j)[n]? = some t ∧
      (d.strand b i).actions[m]? = some ⟨w, if b then -1 else 1, a⟩ ∧
      (d.strand c j).actions[n]? = some ⟨w, s, a'⟩ ∧
      IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks b)[i], u] <+: l ∧
      [(d.marks c)[j], t] <+: l.reverse ∧ ⇑p = alongWall (X := fun b i => (d.strand b i).obj)
        (regionProduct E d.regions).twist (η ≫ Δ[(wallFunctor P E _ w.2.1 w.2.2).obj
          w.1.surface.obj]) (back b i) m n b c i j a a'

variable (P E)

/-- The labels of all dimensions. -/
abbrev rtLabel : Fin 4 → Type (v + 1) :=
  rtLabels P E (Σ (d : SphereDrawing P E) (left right : ℕ)
    (back : {back // IsEquator d left right back}), PointLabel back.2)

end DefectTQFT.RTDefect

end
