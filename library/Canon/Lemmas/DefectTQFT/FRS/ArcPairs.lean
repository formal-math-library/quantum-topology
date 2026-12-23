import Canon.DGGPR.CobordismOperations
import Canon.DefectTQFT.FRS.GluingCobordism

/-!
# Cylinders folded at pairs of hemispheres

A decorated surface is cut twice along circles, and the spheres in the middle are filled by balls
with one arc each.  Up to diffeomorphism, the cobordism back to the surface is the cylinder over what
is left, with its new hemispheres folded together in pairs on top.

## Main definitions

* `DefectTQFT.FRS.ArcPairs S`: pairs of hemispheres of `S` around marked points, with coupons.
* `DefectTQFT.FRS.IsFoldedCobordism P glue N`: `N` is the cylinder over `S` folded at the pairs `P`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Pairs of hemispheres of a decorated surface `S` that are to be joined by arcs: disjoint
orientation-preserving embeddings of the upper and of the lower hemisphere of the round sphere, each
with one marked point, at its pole, `positive = false` and framed by the image of `(0, 1, 0)`; and
for each pair a morphism, from the dual of the lower colour to the upper colour, for the coupon
between the two ribbons that end at the poles. -/
structure ArcPairs (S : DecoratedSurface C) where
  /-- The number of pairs. -/
  num : ℕ
  /-- The upper and lower cap of a pair, as maps of space; only the hemisphere matters. -/
  cap : Fin num → Bool → ℝ × ℝ × ℝ → S.surface.carrier
  /-- The colours at the poles. -/
  colour : Fin num → Bool → C
  /-- The morphism on the coupon between the two ribbons of a pair. -/
  coupon : ∀ i, (colour i false)ᘁ ⟶ colour i true
  /-- The caps are smooth near the hemispheres. -/
  contMDiffOn_cap : ∀ i b, ∃ O, IsOpen O ∧ hemisphere b ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (cap i b) O
  /-- The caps are injective and disjoint. -/
  cap_injective : ∀ i j b c p q, p ∈ hemisphere b → q ∈ hemisphere c →
    cap i b p = cap j c q → i = j ∧ b = c ∧ p = q
  /-- The caps preserve orientation. -/
  cap_positive : ∀ i b, ∀ p ∈ hemisphere b, ∀ v w : ℝ × ℝ × ℝ,
    p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
    p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0 → 0 < det3 p v w →
      IsPositiveFrame S.surface.orientation (cap i b p)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (cap i b) p v,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (cap i b) p w]
  /-- There is a marked point at each pole. -/
  mark : ∀ i b, ∃ (m : MarkedPoint C S.surface) (h : m.pt = cap i b (pole b)), m ∈ S.marks ∧
    m.positive = false ∧ m.colour = colour i b ∧ ∃ a > (0 : ℝ),
      (h ▸ m.vec : TangentSpace (𝓡 2) (cap i b (pole b))) =
        a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (cap i b) (pole b) (0, 1, 0)
  /-- The only marked point in a cap is its centre. -/
  mark_unique : ∀ i b, ∀ p ∈ hemisphere b, ∀ m ∈ S.marks, m.pt = cap i b p → p = pole b

namespace ArcPairs

variable {S : DecoratedSurface C} (P : ArcPairs S)

/-- The caps without their rims. -/
def openCaps : Set S.surface.carrier :=
  ⋃ i, ⋃ b, P.cap i b '' {p ∈ hemisphere b | p.2.2 ≠ 0}

/-- The rims of the caps. -/
def rims : Set S.surface.carrier :=
  ⋃ i, ⋃ b, P.cap i b '' {p ∈ hemisphere b | p.2.2 = 0}

/-- The centres of the caps. -/
def centres : Set S.surface.carrier :=
  range fun ib : Fin P.num × Bool => P.cap ib.1 ib.2 (pole ib.2)

/-- Two points are identified when they are mirror images in the two caps of one pair. -/
def Identified (x y : S.surface.carrier) : Prop :=
  ∃ i, ∃ p ∈ hemisphere true, (x = P.cap i true p ∧ y = P.cap i false (flipZ p)) ∨
    (y = P.cap i true p ∧ x = P.cap i false (flipZ p))

/-- The points over the rims on the top of the cylinder, where the glued cylinder has corners. -/
def seam : Set (Icc (0 : ℝ) 1 × S.surface.carrier) :=
  {a | (a.1 : ℝ) = 1} ∩ Prod.snd ⁻¹' P.rims

/-- Where the vertical ribbons run: everywhere, except above the height `3/4` over the centres,
where the coupons begin. -/
def ribbonRange : Set (Icc (0 : ℝ) 1 × S.surface.carrier) :=
  {a | (3 / 4 : ℝ) < a.1 → a.2 ∉ P.centres}

/-- The coupon of the pair `i` in a cylinder `q`, of width `δ`: its bottom half lies over the
meridian `y = 0` of the lower cap, from the height `3/4` up to the top, and its top half over that
of the upper cap, back down to the height `3/4`. -/
def couponSquare {X : Type} (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) (δ : ℝ) (i : Fin P.num)
    (a : unitSquare) : X :=
  let x := δ * ((a : ℝ × ℝ).1 - 1 / 2)
  if (a : ℝ × ℝ).2 ≤ 1 / 2 then
    q (projIcc (0 : ℝ) 1 zero_le_one (3 / 4 + (a : ℝ × ℝ).2 / 2),
      P.cap i false (x, 0, -Real.sqrt (1 - x ^ 2)))
  else
    q (projIcc (0 : ℝ) 1 zero_le_one (1 - ((a : ℝ × ℝ).2 - 1 / 2) / 2),
      P.cap i true (x, 0, Real.sqrt (1 - x ^ 2)))

end ArcPairs

/-- The cobordism `N`, from `S` to `T`, is the cylinder over `S` **folded** at the pairs of
hemispheres `P`: on top, the two hemispheres of each pair are identified by the reflection `z ↦ -z`,
and off them, without their rims, the map `glue` identifies the top with `T`.  The ribbons are
vertical over the marked points; the two over the poles of a pair are joined by a coupon, coloured
by the morphism of the pair, which lies across the identified discs.  The weight is `0`. -/
def IsFoldedCobordism {S T : DecoratedSurface C} (P : ArcPairs S)
    (glue : S.surface.carrier → T.surface.carrier) (N : DecoratedCobordism S T) : Prop :=
  N.weight = 0 ∧
  ∃ q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier,
    Continuous q ∧ Function.Surjective q ∧
    (∀ a b, q a = q b ↔ a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2)) ∧
    (∀ s, q (⟨0, left_mem_Icc.2 zero_le_one⟩, s) = N.toBordismB.inEnd s) ∧
    (∀ s ∉ P.openCaps,
      q (⟨1, right_mem_Icc.2 zero_le_one⟩, s) = N.toBordismB.outEnd (glue s)) ∧
    (∀ t, ∃ s ∉ P.openCaps, glue s = t) ∧
    (∀ a ∉ P.seam,
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q a ∧
        ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).PreservesAt
          N.toBordismB.orientation q a) ∧
    N.graph.figure.1 =
      {z ∈ (verticalFigure S fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)).1 |
        ∀ a, z.1 = q a → a ∈ P.ribbonRange} ∧
    ∃ δ ∈ Ioo (0 : ℝ) 1, N.graph.figure.2 =
      {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧
        IsSameCoupon (P.couponSquare q δ i) w.1}

end DefectTQFT.FRS

end
