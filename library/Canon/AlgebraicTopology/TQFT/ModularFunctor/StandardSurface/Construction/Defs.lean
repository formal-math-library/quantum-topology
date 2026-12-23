import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base

/-!
# Vocabulary for constructing the standard punctured spheres

For each `n ≥ 1`, `Construction/Base.lean` supplies a triangulated extended surface and a chart
from it to the plane model with `n` boundary circles. The definitions below serve the stage after
that: turning this surface into a `ModularFunctor.StandardSurface n`, equipping it with seams, a
rotation and the Dehn twist of the annulus, and recognising as a gluing the operation that closes
the last circle with a disc.

Each intermediate result is stated here as a proposition with a name. The files of `Construction/`
derive some of these propositions from others, and `Construction.lean` chains the implications
together.

## Main definitions

* `StdS n`: a standard surface, bundled with a triangulation realising it.
* `rotAbout`, `IsProfile`, `Conj`: self-maps of a standard surface which, seen in the chart, rotate
  each point about a centre by an angle depending on its distance from that centre.
* `AnnData`, `CapData`: the twist and the flip of an annulus; the capping of `Q (n + 1)` by `Q 0`.
-/

noncomputable section

open Set Topology Complex
open ComplexConjugate ExtendedSurface
open ModularFunctor ModularFunctor.LabelSet
open scoped Real unitInterval
open scoped Classical

namespace StandardSurfaceConstruction

/-! ### The plane model: collars and half cores -/

section Model

variable (n : ℕ) (j : Fin n)

/-- How wide the collars are: half of `modelRadius n`. -/
def dlt : ℝ := modelRadius n / 2

/-- The point about which the `j`-th circle of the model is drawn; for the outer circle this is
the origin. -/
def ctr : ℂ :=
  if (j : ℕ) = 0 then 0 else modelCentre n j

/-- The inner radius, measured from `ctr n j`, of the region where the `j`-th model twist is not
the identity. -/
def lo : ℝ :=
  if (j : ℕ) = 0 then 1 - modelRadius n else modelRadius n

/-- Coordinates on the `j`-th collar: `ang` is the angle in units of a quarter turn and `dep` is
the depth, with `dep = 0` on the boundary circle. Between the two edges of the collar the
coordinates are sheared by a quarter turn. -/
def Pol (ang dep : ℝ) : ℂ :=
  if (j : ℕ) = 0 then
    ((1 - dep * dlt n : ℝ) : ℂ) * (Circle.exp (π / 2 * (ang + dep)) : ℂ)
  else
    modelCentre n j +
      ((modelRadius n + dep * dlt n : ℝ) : ℂ) * conj (Circle.exp (π / 2 * (ang - dep)) : ℂ)

/-- The part of the model left after removing the open collars, restricted to the side of the real
axis that the sign `sg` selects. -/
def halfCore (sg : ℝ) : Set ℂ :=
  {w | 0 ≤ sg * w.im ∧ ‖w‖ ≤ 1 - dlt n ∧
    ∀ k : Fin n, (k : ℕ) ≠ 0 → modelRadius n + dlt n ≤ ‖w - modelCentre n k‖}

end Model

/-- The collars and the two half cores together make up the model. Distinct collars do not meet,
collar coordinates are determined up to full turns, collars touch half cores only at depth `1`,
and the half cores touch each other only along the real axis. -/
def ModelCover : Prop :=
  Raw.ModelCover

/-! ### Standard surfaces with a realisation -/

/-- A standard surface together with a realisation of the triangulation `Kn m`. The numbering of
the circles is that of the triangulation, `circ` identifies them with `Circle`, and the Lagrangian
is the whole space. The chart is given explicitly on the squares of the collars (`polar`) and on
the triangles that join consecutive circles along the axis (`axis`). -/
structure StdS (m : ℕ) where
  /-- The underlying standard surface. -/
  Q : StandardSurface m
  /-- The way it realises the triangulation. -/
  real : Rz (Kn m) Q.toExtendedSurface
  lag : Q.lagrangian = ⊤
  circle_eq : ∀ y, Q.circle y = circ y
  numbering_eq : ∀ k, Q.numbering k = real.idx k
  polar : ∀ (k : Fin m) (q : Fin 4) (s₀ s₁ s₂ s₃ : ℝ) (y : Q.carrier),
    0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ s₃ → s₀ + s₁ + s₂ + s₃ = 1 →
    (Q.pl.homeo.symm y : EuclideanSpace ℝ (Fin Q.pl.N)) =
      s₀ • real.vtx (vB k q) + s₁ • real.vtx (vB k (q + 1)) +
        s₂ • real.vtx (vI k q) + s₃ • real.vtx (vI k (q + 1)) →
    (Q.chart y : ℂ) = Pol m k ((q : ℕ) + s₁ + s₃) (s₂ + s₃)
  axis : ∀ (k : Fin m) (s₀ s₁ s₂ : ℝ) (y : Q.carrier),
    0 ≤ s₀ → 0 ≤ s₁ → 0 ≤ s₂ → s₀ + s₁ + s₂ = 1 →
    (Q.pl.homeo.symm y : EuclideanSpace ℝ (Fin Q.pl.N)) =
      s₀ • real.vtx (vI k 1) + s₁ • real.vtx (vS k) + s₂ • real.vtx (vI (finRotate m k) 3) →
    (Q.chart y : ℂ) =
      ((s₀ + s₁ / 2 : ℝ) : ℂ) * Pol m k 1 1 +
        ((s₂ + s₁ / 2 : ℝ) : ℂ) * Pol m (finRotate m k) 3 1

/-- For every positive number of circles, a realised standard surface exists. -/
def StdEx : Prop :=
  ∀ m, 0 < m → Nonempty (StdS m)

/-- The `i`-th seam as a set: a path of four edges leading from the circle `i` to its successor. -/
def seamSet {m : ℕ} (P : StdS m) (i : Fin m) : Set P.Q.carrier :=
  {y | ∃ (t : ℝ) (v w : Vx m), t ∈ Icc (0 : ℝ) 1 ∧
    ((v, w) = (vB i 1, vI i 1) ∨
      (v, w) = (vI i 1, vS i) ∨
      (v, w) = (vS i, vI (finRotate m i) 3) ∨
      (v, w) = (vI (finRotate m i) 3, vB (finRotate m i) 3)) ∧
    (P.Q.pl.homeo.symm y : EuclideanSpace ℝ (Fin P.Q.pl.N)) =
      (1 - t) • P.real.vtx v + t • P.real.vtx w}

/-- Every realised standard surface admits seams of angle `π / 2` whose images are the paths
`seamSet`. -/
def SeamsEx : Prop :=
  ∀ (m : ℕ) (S : StdS m), 0 < m →
    ∃ T : S.Q.Seams, T.angle = π / 2 ∧ ∀ k, range (T.seam k) = seamSet S k

/-- Homeomorphisms from a realised standard surface to itself. -/
abbrev Auto {m : ℕ} (P : StdS m) : Type :=
  Homeo P.Q.toExtendedSurface P.Q.toExtendedSurface

/-- The property of being the simplicial rotation: `r` acts on vertices through `rotV m`. It
therefore carries each circle, seam and system of collar coordinates to the one with the next
index, and repeating it `m` times gives the identity. -/
structure IsRot {m : ℕ} (P : StdS m) (r : Auto P) : Prop where
  isPt : ∀ y c, P.real.IsPt y c → P.real.IsPt (r.toHomeomorph y) (c ∘ (rotV m).symm)
  boundary : P.Q.PermutesBoundary (finRotate m) r
  seam : ∀ k, r.toHomeomorph '' seamSet P k = seamSet P (finRotate m k)
  iterate : ∀ y, (fun z => r.toHomeomorph z)^[m] y = y
  collar : ∀ (k : Fin m) (α t : ℝ) (y : P.Q.carrier), t ∈ Icc (0 : ℝ) 1 →
    ((P.Q.chart y : ℂ) = Pol m k α t ↔
      (P.Q.chart (r.toHomeomorph y) : ℂ) = Pol m (finRotate m k) α t)

/-- Every realised standard surface with at least one circle has a simplicial rotation. -/
def RotEx : Prop :=
  ∀ (m : ℕ) (S : StdS m), 0 < m → ∃ r, IsRot S r

/-! ### Profiles and the twists they define -/

/-- The map of the plane that rotates about `p`, by the angle `ang r` on the circle of
radius `r`. -/
def rotAbout (p : ℂ) (ang : ℝ → ℝ) (w : ℂ) : ℂ :=
  p + (w - p) * (Circle.exp (ang ‖w - p‖) : ℂ)

/-- There is space for a twist between the radii `r₀ < r₁` about `ctr m i`: the closed annulus
they bound is contained in the model, and one of its edges is the `i`-th circle. -/
structure Room (m : ℕ) (i : Fin m) (r₀ r₁ : ℝ) : Prop where
  pos : 0 < r₀
  lt : r₀ < r₁
  edge : if (i : ℕ) = 0 then r₁ = 1 else r₀ = modelRadius m
  mem_model : ∀ w : ℂ, ‖w - ctr m i‖ ∈ Icc r₀ r₁ → w ∈ modelSurface m

/-- `ang` is a continuous function of the radius, zero up to `r₀` and equal to `t` full turns from
`r₁` onwards. -/
structure IsProfile (r₀ r₁ : ℝ) (t : ℤ) (ang : ℝ → ℝ) : Prop where
  continuous : Continuous ang
  eq_zero : ∀ x ≤ r₀, ang x = 0
  eq_turns : ∀ x, r₁ ≤ x → ang x = 2 * π * t

/-- Read in the chart of `A`, the homeomorphism `f` is the plane map `G`. -/
def Conj {m : ℕ} (A : StandardSurface m)
    (f : Homeo A.toExtendedSurface A.toExtendedSurface) (G : ℂ → ℂ) : Prop :=
  ∀ y, (A.chart (f.toHomeomorph y) : ℂ) = G (A.chart y)

/-- The nearest point of the unit interval to a given real number. -/
def clamp (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- The profile that makes a single turn at constant rate across the entire support of the `i`-th
model twist. -/
def fullProfile (m : ℕ) (i : Fin m) (x : ℝ) : ℝ :=
  2 * π * clamp ((x - lo m i) / modelRadius m)

/-- The profile that makes a single turn at constant rate across the `i`-th collar alone. -/
def thinProfile (m : ℕ) (i : Fin m) (x : ℝ) : ℝ :=
  if (i : ℕ) = 0 then
    2 * π * clamp ((x - (1 - dlt m)) / dlt m)
  else
    2 * π * clamp ((x - modelRadius m) / dlt m)

/-- Whenever a profile has room, some homeomorphism realises it and is the identity on the
boundary. Two profiles with the same room and the same number of turns are realised by isotopic
homeomorphisms. -/
def ProfEx : Prop :=
  ∀ (m : ℕ) (Q : StandardSurface m) (i : Fin m) (a b : ℝ) (k : ℤ) (α : ℝ → ℝ),
    Room m i a b → IsProfile a b k α →
    (∃ f, Conj Q f (rotAbout (ctr m i) α) ∧
      ∀ l t, f.toHomeomorph (Q.param l t) = Q.param l t) ∧
    ∀ β f g, IsProfile a b k β →
      Conj Q f (rotAbout (ctr m i) α) →
      Conj Q g (rotAbout (ctr m i) β) → Isotopic f g

/-- Both standard profiles have room and make one turn. The rotation by `fullProfile` is
`modelTwist`; the one by `thinProfile` shears the `j`-th collar by one turn and leaves all other
points of the model where they are. -/
def ProfFacts : Prop :=
  ∀ (m : ℕ) (i : Fin m),
    Room m i (lo m i) (lo m i + modelRadius m) ∧
    IsProfile (lo m i) (lo m i + modelRadius m) 1 (fullProfile m i) ∧
    IsProfile (lo m i) (lo m i + modelRadius m) 1 (thinProfile m i) ∧
    (∀ w, rotAbout (ctr m i) (fullProfile m i) w = modelTwist m i w) ∧
    (∀ α t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      rotAbout (ctr m i) (thinProfile m i) (Pol m i α t) = Pol m i (α - 4 * t) t) ∧
    ∀ w ∈ modelSurface m, (∀ α t : ℝ, t ∈ Icc (0 : ℝ) 1 → w ≠ Pol m i α t) →
      rotAbout (ctr m i) (thinProfile m i) w = w

/-- Conjugating the thin twist at one circle by the rotation yields the thin twist at the circle
that follows. -/
def RotTwist : Prop :=
  ∀ (m : ℕ) (S : StdS m) (r f g : Auto S) (i : Fin m), IsRot S r →
    Conj S.Q f (rotAbout (ctr m i) (thinProfile m i)) →
    Conj S.Q g (rotAbout (ctr m (finRotate m i)) (thinProfile m (finRotate m i))) →
    ∀ y, r.toHomeomorph (f.toHomeomorph y) = g.toHomeomorph (r.toHomeomorph y)

/-- The identity of `Y`, as a mapping class. -/
abbrev idc (Y : ExtendedSurface) : MappingClass Y Y :=
  Quot.mk _ (Homeo.refl Y)

/-- Two mapping classes of an annulus with seams: a Dehn twist at the circle `0`, and a rotation
of the seams. -/
structure AnnData {B : StandardSurface 2} (T : B.Seams) where
  /-- The Dehn twist. -/
  twist : MappingClass B.toExtendedSurface B.toExtendedSurface
  isTwist : B.IsTwist 0 twist
  /-- The rotation, which swaps the two boundary circles. -/
  flip : MappingClass B.toExtendedSurface B.toExtendedSurface
  isFlip : T.IsRotation flip

/-- For a realised annulus one can choose the class of the simplicial rotation as the flip. This
flip squares to the identity and commutes with the twist. -/
def AnnRel2 : Prop :=
  ∀ (S : StdS 2) (T : S.Q.Seams), (∀ k, range (T.seam k) = seamSet S k) →
    ∃ D : AnnData T,
      D.flip.trans D.flip = idc _ ∧
      D.flip.trans D.twist = D.twist.trans D.flip ∧
      ∃ r : Auto S, IsRot S r ∧ D.flip = Quot.mk _ r

/-! ### Real homology in degree one -/

/-- Loops generate: the images of the maps induced by all loops in a space span its first real
homology. -/
def LoopSpan : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    ⨆ l : C(Circle, X), LinearMap.range (realH1Map l) = ⊤

/-- The map induced on first real homology depends only on the homotopy class. -/
def H1Htpy : Prop :=
  ∀ (V W : Type) [TopologicalSpace V] [TopologicalSpace W] (p q : C(V, W)),
    p.Homotopic q → realH1Map p = realH1Map q

/-- The first real homology of a disjoint sum is spanned by what comes from its two summands. -/
def H1Sum : Prop :=
  ∀ (V W : Type) [TopologicalSpace V] [TopologicalSpace W],
    LinearMap.range (realH1Map (⟨Sum.inl, continuous_inl⟩ : C(V, V ⊕ W))) ⊔
      LinearMap.range (realH1Map (⟨Sum.inr, continuous_inr⟩ : C(W, V ⊕ W))) = ⊤

/-- Given an embedded closed disc whose interior is open in the space, each loop is homotopic to
one that avoids this interior. -/
def PushOff : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (e : C(Metric.closedBall (0 : ℂ) 1, X)),
    Function.Injective e → IsOpen (e '' {w | ‖(w : ℂ)‖ < 1}) →
    ∀ l : C(Circle, X),
      ∃ l' : C(Circle, X), l.Homotopic l' ∧ ∀ t, l' t ∉ e '' {w | ‖(w : ℂ)‖ < 1}

/-! ### Disjoint unions and the capping of a circle -/

/-- Any two realised standard surfaces have a disjoint union which realises the sum of the two
triangulations. Its form vanishes, its Lagrangian is the whole space, and it is a disjoint union
of labelled surfaces whenever all circles carry one and the same label. -/
def DisjEx : Prop :=
  ∀ (p q : ℕ) (P : StdS p) (P' : StdS q), 0 < p → 0 < q →
    ∃ (U : ExtendedSurface) (R : Rz ((Kn p).sum (Kn q)) U)
      (f : U.carrier ≃ₜ P.Q.carrier ⊕ P'.Q.carrier),
      U.form = 0 ∧ U.lagrangian = ⊤ ∧
      (∀ k t, f (U.param (R.idx (Sum.inl k)) t) = Sum.inl (P.Q.param (P.Q.numbering k) t)) ∧
      (∀ k t, f (U.param (R.idx (Sum.inr k)) t) = Sum.inr (P'.Q.param (P'.Q.numbering k) t)) ∧
      (∀ b, U.IsPositiveSubchart b →
        (∃ b₁, P.Q.IsPositiveSubchart b₁ ∧ ∀ y, f (b y) = Sum.inl (b₁ y)) ∨
        ∃ b₂, P'.Q.IsPositiveSubchart b₂ ∧ ∀ y, f (b y) = Sum.inr (b₂ y)) ∧
      ∀ (L : Type) [ModularFunctor.LabelSet L] (l : L),
        LabeledExtendedSurface.IsDisjointUnionVia
          (P.Q.labeled fun _ => l) (P'.Q.labeled fun _ => l) ⟨U, fun _ => l⟩ f

/-- The union of the model with `k + 2` circles and the closed disc that fills its last hole. -/
abbrev filledModel (k : ℕ) : Set ℂ :=
  modelSurface (k + 2) ∪
    Metric.closedBall (modelCentre (k + 2) (Fin.last (k + 1))) (modelRadius (k + 2))

/-- The map `g` is described by `G` in the charts: directly on the first summand, and on the disc
after the unit disc has been scaled and translated onto the last hole. -/
def IsCapMap {k : ℕ} (P₂ : StdS (k + 2)) (P₁ : StdS (k + 1)) (E : StdS 1)
    (G : ℂ ≃ₜ ℂ) (g : C(P₂.Q.carrier ⊕ E.Q.carrier, P₁.Q.carrier)) : Prop :=
  (∀ p, (P₁.Q.chart (g (Sum.inl p)) : ℂ) = G (P₂.Q.chart p)) ∧
  ∀ q, (P₁.Q.chart (g (Sum.inr q)) : ℂ) =
    G (modelCentre (k + 2) (Fin.last (k + 1)) +
      (modelRadius (k + 2) : ℂ) * (E.Q.chart q : ℂ))

/-- Some homeomorphism of the plane maps the filled model onto the model that has one circle less.
It is the identity near the outer circle, and around every hole that remains it is a
similarity. -/
def CapPlane2 : Prop :=
  ∀ m : ℕ, ∃ G : ℂ ≃ₜ ℂ,
    (∀ w, 1 - dlt (m + 2) ≤ ‖w‖ → G w = w) ∧
    (∀ (i : Fin (m + 1)) (w : ℂ), (i : ℕ) ≠ 0 →
      ‖w - modelCentre (m + 2) i.castSucc‖ ≤ modelRadius (m + 2) + dlt (m + 2) →
      G w = modelCentre (m + 1) i +
        ((modelRadius (m + 1) / modelRadius (m + 2) : ℝ) : ℂ) *
          (w - modelCentre (m + 2) i.castSucc)) ∧
    G '' filledModel m = modelSurface (m + 1)

/-- Each of the two restrictions of a cap map, to the larger surface and to the disc, is compatible
with positive charts. -/
def CapClause2 : Prop :=
  ∀ (m : ℕ) (T : StdS (m + 2)) (B : StdS (m + 1)) (E : StdS 1) (H : ℂ ≃ₜ ℂ)
    (f : C(T.Q.carrier ⊕ E.Q.carrier, B.Q.carrier)),
    (∀ w, 1 - dlt (m + 2) ≤ ‖w‖ → H w = w) →
    H '' filledModel m = modelSurface (m + 1) →
    IsCapMap T B E H f →
      ChartClause T.Q.toExtendedSurface B.Q.toExtendedSurface
        (f.comp ⟨Sum.inl, continuous_inl⟩) ∧
      ChartClause E.Q.toExtendedSurface B.Q.toExtendedSurface
        (f.comp ⟨Sum.inr, continuous_inr⟩)

/-- The map induced by a cap map on first real homology is surjective. -/
def CapSurj : Prop :=
  ∀ (m : ℕ) (T : StdS (m + 2)) (B : StdS (m + 1)) (E : StdS 1) (H : ℂ ≃ₜ ℂ)
    (f : C(T.Q.carrier ⊕ E.Q.carrier, B.Q.carrier)),
    H '' filledModel m = modelSurface (m + 1) →
    IsCapMap T B E H f →
      LinearMap.range (realH1Map f) = ⊤

/-- A presentation of `A m` as a capped surface. One starts from a disjoint union `surface` of
`A (m + 1)` with the disc `A 0` and glues the circle `last`, which is the last circle of
`A (m + 1)`, to the circle `cap` bounding the disc. All other circles retain their numbers. -/
structure CapData
    (X : Type) [ModularFunctor.LabelSet X] (A : ∀ k, StandardSurface (k + 1)) (m : ℕ) where
  /-- The disjoint union, before any circles are glued. -/
  surface : ExtendedSurface
  /-- The homeomorphism separating `surface` into `A (m + 1)` and the disc. -/
  disjointUnion :
    surface.carrier ≃ₜ
      (A (m + 1)).carrier ⊕ (A 0).carrier
  isDisjointUnionVia :
    LabeledExtendedSurface.IsDisjointUnionVia ((A (m + 1)).labeled fun _ => (one : X))
      ((A 0).labeled fun _ => one) ⟨surface, fun _ => one⟩ disjointUnion
  /-- The circle over which the disc is placed. -/
  last : surface.boundaryIndex
  disjointUnion_last : ∀ u, disjointUnion (surface.param last u) =
    .inl ((A (m + 1)).param ((A (m + 1)).numbering (Fin.last (m + 1))) u)
  /-- The boundary circle of the capping disc. -/
  cap : surface.boundaryIndex
  disjointUnion_cap : ∀ u, disjointUnion (surface.param cap u) =
    .inr ((A 0).param ((A 0).numbering 0) u)
  /-- The homeomorphism from `A m` to the quotient of `surface` by the gluing. -/
  gluing :
    (A m).carrier ≃ₜ
      surface.GluedSpace (Equiv.swap last cap)
  isGluingVia :
    surface.IsGluingVia (Equiv.swap last cap)
      (A m).toExtendedSurface gluing
  gluing_param : ∀ j : Fin (m + 1), ∃ b,
    (∀ u, gluing ((A m).param ((A m).numbering j) u) =
      surface.gluingMap _ (surface.param b u)) ∧
    ∀ u, disjointUnion (surface.param b u) =
      .inl ((A (m + 1)).param ((A (m + 1)).numbering j.castSucc) u)

/-- Capping data exists for any sequence of realised standard surfaces, whatever the label set. -/
def CapEx : Prop :=
  ∀ (T : ∀ k, StdS (k + 1)) (L : Type) [ModularFunctor.LabelSet L] (m : ℕ),
    Nonempty (CapData L (fun k => (T k).Q) m)

/-- Nondegeneracy of capping data: `last` and `cap` are different circles, the gluing matches their
points through the reflection, and the image of every circle of `Q n` avoids them. The numbers of
boundary circles of the surfaces involved are recorded as well. -/
def CapSep : Prop :=
  ∀ (L : Type) [ModularFunctor.LabelSet L] (Q : ∀ k, StandardSurface (k + 1)) (m : ℕ)
    (K : CapData L Q m),
    K.last ≠ K.cap ∧
    Nat.card (Q m).boundaryIndex = m + 1 ∧
    Nat.card (Q (m + 1)).boundaryIndex = m + 2 ∧
    Nat.card K.surface.boundaryIndex = m + 3 ∧
    (∀ u, K.surface.param K.last u ≠ K.surface.param K.cap (stdPLCircle.reflect u) ∧
      K.surface.gluingMap (Equiv.swap K.last K.cap) (K.surface.param K.last u) =
        K.surface.gluingMap (Equiv.swap K.last K.cap)
          (K.surface.param K.cap (stdPLCircle.reflect u))) ∧
    ∀ b u v, K.gluing ((Q m).param b u) ≠
      K.surface.gluingMap (Equiv.swap K.last K.cap) (K.surface.param K.last v)

/-! ### Surfaces with one or two circles -/

/-- Realised standard surfaces with a single boundary circle are discs. -/
def DiskRow : Prop :=
  ∀ T : StdS 1, T.Q.toExtendedSurface.IsDisk

/-- Realised standard surfaces with exactly two boundary circles are annuli. -/
def AnnulusRow : Prop :=
  ∀ T : StdS 2, T.Q.toExtendedSurface.IsAnnulus

end StandardSurfaceConstruction

end
