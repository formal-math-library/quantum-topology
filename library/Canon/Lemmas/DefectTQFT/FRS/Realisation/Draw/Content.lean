/-
The contents of the discs of a drawn network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Outer

/-!
# Contents of discs

In the disc at a vertex or edge of a divided net, and in the collar below it, lies a part of the
network, with a slot on each ray at a radius; outside these radii the rays are drawn.

## Main definitions

* `DefectTQFT.FRS.LocalPart.IsFanOrEdge`, `IsBoundaryFan`, `IsField`: the coupons of parts.
* `DefectTQFT.FRS.LocalPart.IsPlainRibbon`, `IsModuleRibbon`, `IsLegRibbon`: their ribbons.
* `DefectTQFT.FRS.Content`: the contents of a disc.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

namespace CouponKind

/-- The kind of a vertex on a boundary segment or of a boundary field. -/
def IsBoundary : CouponKind X → Prop
  | .boundaryVertex _ => True
  | .boundaryField _ => True
  | _ => False

end CouponKind

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} (L : LocalPart X n pt vec out col)

/-- The coupon is a vertex or an edge. -/
def IsFanOrEdge (c : L.Coupon) : Prop :=
  (∃ m, L.kind c = .vertex ∧ L.legs c false = [] ∧ (L.legs c true).length = m + 1 ∧
      L.morph c = Arrow.mk (FrobeniusNetwork.fan A m)) ∨
    ∃ a b, L.kind c = .edge ∧ L.legs c false = [a, b] ∧ L.legs c true = [] ∧
      L.morph c = Arrow.mk (FrobeniusNetwork.pairing A)

/-- The coupon is a vertex on a boundary segment. -/
def IsBoundaryFan (c : L.Coupon) : Prop :=
  ∃ y, L.kind c = .boundaryVertex y ∧ ∃ m m' top, L.legs c false = [m] ∧
    L.legs c true = top ++ [m'] ∧ Sum.elim L.colour col m = (X.segmentLabel y).X ∧
    Sum.elim L.colour col m' = (X.segmentLabel y).X ∧
    (∀ r ∈ top, Sum.elim L.colour col r = A) ∧
    L.morph c = Arrow.mk (boundaryFan A (X.segmentLabel y).X top.length)

/-- The coupon is the field of a boundary insertion. -/
def IsField (c : L.Coupon) : Prop :=
  ∃ b, L.kind c = .boundaryField b ∧ ∃ m u m', L.legs c false = [m, u] ∧ L.legs c true = [m'] ∧
    [Sum.elim L.colour col m, Sum.elim L.colour col u] = (CouponKind.boundaryField b).bottom ∧
    [Sum.elim L.colour col m'] = (CouponKind.boundaryField b).top ∧
    L.morph c = (CouponKind.boundaryField b).morphism

variable (P : Model D)

/-- An inner ribbon of `A` beyond the collar. -/
def IsPlainRibbon (r : L.Inner) : Prop :=
  L.colour r = A ∧ ∀ s ∈ Icc (0 : ℝ) 1, 1 < P.depth (L.core r s)

/-- A piece of the line of the module ribbons, run through forwards into a boundary coupon. -/
def IsModuleRibbon (r : L.Inner) : Prop :=
  (∃ c, (L.kind c).IsBoundary ∧ (L.legs c false)[0]? = some (.inl r)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, P.depth (L.core r s) = 1 ∧
      (∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
        P.proj (L.core r s) = y.1 → L.colour r = (X.segmentLabel y).X) ∧
      ∀ v : TangentSpace (𝓡∂ 2) (L.core r s),
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (L.core r s) v) < 0 →
        IsPositivePair X.orientation (L.core r s) v
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.core r) (Icc 0 1) s (1 : ℝ))

/-- The ribbon of the insertion `b`, from depth `1 / 2` up to the field. -/
def IsLegRibbon (b : X.Bdry) (r : L.Inner) : Prop :=
  (∃ c, L.kind c = .boundaryField b ∧ (L.legs c false)[1]? = some (.inl r)) ∧
    L.colour r = X.bdryColour b ∧ P.depth (L.core r 0) = 1 / 2 ∧
    StrictMonoOn (fun s => P.depth (L.core r s)) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, P.depth (L.core r s) < 1 ∧ P.proj (L.core r s) = X.bdryPt b

end LocalPart

/-- The enlarged fixed part outside the fixed part: the fringe with its outer frontier. -/
def Model.collarRing (P : Model D) (ε : ℝ) : Set X.carrier :=
  {x | x ∈ P.inside ε ∪ P.fringe ε ∧ 1 / 2 ≤ P.depth x ∧ x ∉ ⋃ b, (P.zone b).openPart}

/-- The content of the disc `W` at the point `q` of the divided net `G`, fitting to `K₁`; the
points `q` outside `E` are vertices.

* There is one slot on each ray, at the radius `a`; its ribbon goes out or comes in, of the colour
  of the ray.
* The part lies over the open disc, off the zones, meets the net only within these radii, covers
  with the rays outside them the pushed boundary in the disc, and is connected beyond the line of
  the module ribbons; its coupons are those of drawn networks.
* In the fringe it has the points of `K₁`, run through in the same way. -/
structure Content (P : Model D) (G E : Set X.carrier) (t : X.Bulk → ℝ → ℝ) (ε : ℝ)
    (K₁ : Network X) (q : X.carrier) (W : Net.Disc X.carrier) {n : ℕ}
    (θ : Fin n → ℝ → ℝ) where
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
  pt_eq : ∀ j, pt j = P.push (W.rayCurve θ j (a j))
  vec_eq : ∀ j, ∃ c > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.push ∘ W.rayCurve θ j)
      (Icc 0 W.radius) (a j) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = c • vec j
  out_interior : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).interior X.carrier →
    col j = A ∧ (out j = true ↔ q ∉ E)
  out_boundary : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier →
    (∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      y.1 = W.rayCurve θ j (a j) → col j = (X.segmentLabel y).X) ∧
    ∀ v : TangentSpace (𝓡∂ 2) (pt j),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (pt j) v) < 0 →
      IsPositivePair X.orientation (pt j) v ((if out j then (1 : ℝ) else -1) • vec j)
  image_subset : part.image ⊆ P.reach W.openPart \ ⋃ b, (P.zone b).openPart
  meet : ∀ x ∈ G, P.push x ∈ part.image →
    x = q ∨ ∃ j, ∃ ρ ∈ Ioc 0 (a j), x = W.rayCurve θ j ρ
  connected : IsPreconnected (part.image ∩ {x | 1 ≤ P.depth x})
  covered : ∀ y ∈ W.openPart, y ∈ (𝓡∂ 2).boundary X.carrier →
    P.push y ∈ part.image ∨ ∃ j, ∃ ρ ∈ Icc (a j) W.radius, y = W.rayCurve θ j ρ
  coupon : ∀ c, Disjoint (part.plaque c '' unitSquare) (closure (P.inside ε)) ∧
    ((part.IsFanOrEdge c ∧ ∀ z ∈ unitSquare, 1 < P.depth (part.plaque c z)) ∨
      ((part.IsBoundaryFan c ∨ part.IsField c) ∧
        ∃ x₀ ∈ Ioo (0 : ℝ) 1, CrossesAt P.depth (part.plaque c) x₀ ∧
          (∀ y, part.kind c = .boundaryVertex y →
            ∃ s ∈ Icc (0 : ℝ) 1, P.proj (part.plaque c (x₀, s)) = y.1) ∧
          ∀ z ∈ unitSquare, 1 / 2 < P.depth (part.plaque c z)))
  inner : ∀ r, part.IsPlainRibbon P r ∨ part.IsModuleRibbon P r ∨ ∃ b, part.IsLegRibbon P b r
  module_bottom : ∀ c x, (part.kind c).IsBoundary → (part.legs c false)[0]? = some x →
    Sum.elim (fun r => part.IsModuleRibbon P r)
      (fun j => W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier) x
  leg_bottom : ∀ c b x, part.kind c = .boundaryField b → (part.legs c false)[1]? = some x →
    ∃ r, x = .inl r ∧ part.IsLegRibbon P b r
  module_slot : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier → out j = false →
    ∃ c, (part.kind c).IsBoundary ∧ (part.legs c false)[0]? = some (.inr j)
  field : ∀ b, q = X.bdryPt b → ∃ c, P.push q ∈ part.plaque c '' unitSquare ∧
    part.kind c = .boundaryField b ∧ (∀ c', part.kind c' = .boundaryField b → c' = c) ∧
      ∃ r, part.IsLegRibbon P b r
  free : ∀ r e, (∃ c, .inl r ∈ part.legs c (!e)) ∨ part.core r (level e) ∈ P.inside ε
  inner_times : ∀ r, OrdConnected {s ∈ Icc (0 : ℝ) 1 | part.core r s ∉ P.inside ε} ∧
    {s ∈ Icc (0 : ℝ) 1 | part.core r s ∉ P.inside ε}.Nontrivial ∧
    part.core r 0 ∉ frontier (P.inside ε) ∧ part.core r 1 ∉ frontier (P.inside ε)
  fringe_eq : ∀ x ∈ P.collarRing ε, x ∈ P.reach W.carrier →
    (x ∈ part.image ↔ x ∈ K₁.trace)
  fringe_same : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, part.core r s ∈ P.fringe ε →
    ∃ r₁, ∃ s₁ ∈ Icc (0 : ℝ) 1, part.colour r = K₁.colouring.ribbon r₁ ∧
      SameAt (fun s => (part.core r s, (0 : ℝ))) (fun _ => (0, 1)) s (K₁.strand r₁)
        (K₁.framing r₁) s₁
  ring_lt : ∀ b, q = X.bulkPt b → ∀ j, (P.zone b).radius + 2 * ε < a j
  cut : ∀ b, q = X.bulkPt b → ∀ ρ ∈ Icc (P.zone b).radius W.radius,
    P.push (W.coord.symm (Net.polar W.centre ρ (t b ρ))) ∉ part.image

end DefectTQFT.FRS

end
