/-
The parts of a network at the sites of a trivalent decomposition.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.DefectTQFT.FRS.Existence.SquareFaces
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue

/-!
# Pieces of networks of the prescription

A decomposition of a world sheet is drawn as a network piece by piece: in a disc at each vertex,
at one point of each edge and at each insertion lies a part with a slot on each ray of the disc,
and the rays run on as ribbons between the discs, moved off the boundary by the push of a collar.

## Main definitions

* `DefectTQFT.FRS.Piece c G U B q W θ`: the pieces.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace CouponKind

/-- The kind of a coupon on the shifted boundary. -/
def IsOnLine (K : CouponKind X) : Prop :=
  (∃ x, K = .boundaryVertex x) ∨ ∃ b, K = .boundaryField b

/-- The `i`-th ribbon going out of a coupon of this kind runs to an edge. -/
def RunsToEdge : CouponKind X → ℕ → Prop
  | .pair _, 0 => False
  | .boundaryVertex _, 1 => False
  | .boundaryField _, _ => False
  | _, _ => True

end CouponKind

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} (L : LocalPart X n pt vec out col)

/-- The inner ribbon `r` is the one of `U` (`above`) or of `V` of the bulk insertion `p`. -/
def IsVertical (p : X.Bulk) (above : Bool) (r : L.Inner) : Prop :=
  ∃ c, L.kind c = .bulkField p ∧
    (L.legs c false)[if above then 0 else 2]? = some (.inl r)

/-- The inner ribbon `r` carries the object of the boundary insertion `b`. -/
def IsLeg (b : X.Bdry) (r : L.Inner) : Prop :=
  ∃ c, L.kind c = .boundaryField b ∧ (L.legs c false)[1]? = some (.inl r)

/-- All coupons have the legs, the colours and the morphisms of their kinds. -/
def HasShapes : Prop :=
  ∀ c, (L.legs c false).map (Sum.elim L.colour col) = (L.kind c).bottom ∧
    (L.legs c true).map (Sum.elim L.colour col) = (L.kind c).top ∧
    L.morph c = (L.kind c).morphism

end LocalPart

/-- A piece at the point `q` of the set `G`, over the region `U`, with the disc `W` and the rays
`θ`, moved by the push of the collar `c`, with the bulk insertions `B`.

* One slot lies on each ray, at the radius `a`; the rays up to there are covered, and the piece
  meets the moved set nowhere else.
* The coupons have the shapes of their kinds; a ribbon going out runs to an edge exactly if it is
  inside the surface, save the first of a pair, which runs into the field of its insertion.
* Coupons beside those on the line of depth `1` are deeper; below that line are only these and
  the ribbons of the boundary fields, on their collar lines.
* The coupons fill: adding them keeps the faces plane. -/
structure Piece (c : BoundaryCollar X.carrier) (G U : Set X.carrier) (B : Set X.Bulk)
    (q : X.carrier) (W : Net.Disc X.carrier) {n : ℕ} (θ : Fin n → ℝ → ℝ) where
  /-- The radii of the slots. -/
  a : Fin n → ℝ
  /-- The places of the slots. -/
  pt : Fin n → X.carrier
  /-- Their directions. -/
  vec : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- The slots of ribbons going out. -/
  out : Fin n → Bool
  /-- The colours at the slots. -/
  col : Fin n → C
  /-- The part. -/
  part : LocalPart X n pt vec out col
  a_mem : ∀ j, a j ∈ Ioo 0 W.radius
  pt_eq : ∀ j, pt j = c.push (W.rayCurve θ j (a j))
  vec_eq : ∀ j, ∃ t > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ W.rayCurve θ j)
      (Icc 0 W.radius) (a j) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = t • vec j
  col_interior : ∀ j, W.rayCurve θ j (a j) ∉ (𝓡∂ 2).boundary X.carrier → col j = A
  col_boundary : ∀ j, ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
    y.1 = W.rayCurve θ j (a j) → col j = (X.segmentLabel y).X
  out_boundary : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier →
    ∀ v : TangentSpace (𝓡∂ 2) (pt j),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (pt j) v) < 0 →
      IsPositivePair X.orientation (pt j) v ((if out j then (1 : ℝ) else -1) • vec j)
  image_subset : part.image ⊆
    c.push '' U ∪ {x | c.depth x < 1 ∧ c.proj x ∈ U}
  meet : ∀ x ∈ G, c.push x ∈ part.image →
    x = q ∨ ∃ j, ∃ ρ ∈ Ioc 0 (a j), x = W.rayCurve θ j ρ
  covered : ∀ j, ∀ ρ ∈ Icc 0 (a j),
    (∃ d, c.push (W.rayCurve θ j ρ) ∈ part.plaque d '' unitSquare) ∨
      ∃ r, (∀ p above, ¬ part.IsVertical p above r) ∧
        c.push (W.rayCurve θ j ρ) ∈ part.core r '' Icc 0 1
  shapes : part.HasShapes
  top_slot : ∀ d i j, (part.legs d true)[i]? = some (Sum.inr j) →
    ((part.kind d).RunsToEdge i ↔ W.rayCurve θ j (a j) ∉ (𝓡∂ 2).boundary X.carrier) ∧
      ∀ b, ¬ (part.kind d = .pair b ∧ i = 0)
  top_inner : ∀ d i r, (part.legs d true)[i]? = some (Sum.inl r) → ∃ b, part.kind d = .pair b ∧
    i = 0 ∧ ∃ d', part.kind d' = .bulkField b ∧ (part.legs d' false)[1]? = some (Sum.inl r)
  bottom_slot : ∀ j, out j = false → ∃ d,
    (W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier →
      (part.kind d).IsOnLine ∧ (part.legs d false)[0]? = some (Sum.inr j)) ∧
    (W.rayCurve θ j (a j) ∉ (𝓡∂ 2).boundary X.carrier →
      part.kind d = .edge ∧ Sum.inr j ∈ part.legs d false)
  line_bottom : ∀ d, (part.kind d).IsOnLine → ∃ j, (part.legs d false)[0]? = some (Sum.inr j) ∧
    W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier
  free : ∀ r e, (∀ d, Sum.inl r ∉ part.legs d (!e)) ↔
    e = false ∧ ((∃ p above, part.IsVertical p above r) ∨ ∃ b, part.IsLeg b r)
  inner : ∀ r,
    (∃ p above, part.IsVertical p above r) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 1 < c.depth (part.core r s)) ∨
    (∃ b, part.IsLeg b r ∧ part.core r 0 = X.bdryPt b ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      c.depth (part.core r s) < 1 ∧ c.proj (part.core r s) = X.bdryPt b ∧
        (0 < s → part.core r s ∈ (𝓡∂ 2).interior X.carrier)) ∨
    ((∀ p above, ¬ part.IsVertical p above r) ∧ (∀ b, ¬ part.IsLeg b r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, part.core r s ∈ c.push '' G ∧ 1 < c.depth (part.core r s))
  crosses : ∀ d, (part.kind d).IsOnLine →
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt c.depth (part.plaque d) x₀ ∧
      ∀ y, part.kind d = .boundaryVertex y →
        ∃ t ∈ Icc (0 : ℝ) 1, c.proj (part.plaque d (x₀, t)) = y.1
  deeper : ∀ d, ¬ (part.kind d).IsOnLine → ∀ z ∈ unitSquare, 1 < c.depth (part.plaque d z)
  collar : ∀ b, X.bdryPt b = q → ∀ x ∈ collarLine c.depth c.proj (X.bdryPt b),
    (∃ r, part.IsLeg b r ∧ x ∈ part.core r '' Icc 0 1) ∨
      ∃ d, part.kind d = .boundaryField b ∧ x ∈ part.plaque d '' unitSquare
  bulk_at : ∀ b d, part.kind d = .bulkField b ∨ part.kind d = .pair b → b ∈ B
  bulkField : ∀ b ∈ B, ∃! d, part.kind d = .bulkField b
  pair : ∀ b ∈ B, ∃! d, part.kind d = .pair b
  boundaryField_at : ∀ b d, part.kind d = .boundaryField b → X.bdryPt b = q
  boundaryField : ∀ b, X.bdryPt b = q → ∃! d, part.kind d = .boundaryField b
  fills : ∀ d, Net.Fills G (c.push ⁻¹' (part.plaque d '' unitSquare))

end FRS

end DefectTQFT

end
