import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalSections
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Affine charts with their rings of functions and idempotent objects

What the proof that an ample line bundle gives generators uses of a quasi-compact derived scheme
with affine diagonal: points with a ring `π₀` each, among them the classical ones, affine charts,
each a set of points restricting the functions of its initial point, and for every chart an
idempotent object of the category of sheaves, the pushforward of its structure sheaf, whose
sections are the functions.  Charts meet in charts, basic opens of charts are charts, and a sheaf
that vanishes on an open `b` has torsion sections on a chart `a` for a function cutting out the
part of `b` in `a`.  A point lying in a chart does so classically: maps of rings are realised by
classical points.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main definitions

* `DerivedGeometry.PerfectStacks.ChartSystem`: the points, rings and charts.
* `DerivedGeometry.PerfectStacks.ChartSystem.Sheaves`: the idempotent objects of the charts.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonObj

universe v u r w

namespace DerivedGeometry.PerfectStacks

-- The rings and the points live in unrelated universes.
set_option linter.checkUnivs false in
/-- Points with rings, classical points, and affine charts among the sets of points. -/
structure ChartSystem where
  /-- The points. -/
  Point : Type w
  /-- The ring of functions at a point. -/
  ring : Point → CommRingCat.{r}
  /-- The points over classical rings. -/
  classical : Set Point
  /-- The charts. -/
  Chart : Type w
  /-- The initial point of a chart. -/
  pt : Chart → Point
  /-- The points in a chart. -/
  points : Chart → Set Point
  /-- Restriction from the initial point of a chart to its points. -/
  res : ∀ a y, y ∈ points a → (ring (pt a) →+* ring y)
  pt_mem : ∀ a, pt a ∈ points a
  res_self : ∀ a, res a (pt a) (pt_mem a) = RingHom.id _
  /-- A chart with initial point in another lies in it, and restriction is transitive. -/
  res_trans : ∀ a b y (hb : pt b ∈ points a) (hy : y ∈ points b),
    ∃ hy' : y ∈ points a, (res b y hy).comp (res a (pt b) hb) = res a y hy'
  /-- Every map of rings out of a chart is realised by a classical point of it. -/
  exists_point : ∀ a (S : Type r) [CommRing S] (φ : ring (pt a) →+* S),
    ∃ (y : Point) (hy : y ∈ points a) (e : ring y ≃+* S),
      y ∈ classical ∧ e.toRingHom.comp (res a y hy) = φ
  /-- One chart meets another in an open of its spectrum. -/
  exists_open : ∀ a b, ∃ W : TopologicalSpace.Opens (PrimeSpectrum (ring (pt a))),
    ∀ y (hy : y ∈ points a), y ∈ points b ↔ Set.range (PrimeSpectrum.comap (res a y hy)) ⊆ W
  /-- Basic opens of charts are charts. -/
  exists_basic : ∀ a (f : ring (pt a)), ∃ b,
    ∀ y, y ∈ points b ↔ ∃ hy : y ∈ points a, IsUnit (res a y hy f)
  /-- Two charts meet in a chart. -/
  exists_inter : ∀ a b, ∃ w, points w = points a ∩ points b

namespace ChartSystem

variable (X : ChartSystem.{r, w})

/-- The classical points with values in fields. -/
def fieldPoints : Set X.Point :=
  {y | y ∈ X.classical ∧ IsField (X.ring y)}

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  [MonoidalPreadditive C] [SymmetricCategory C]

variable (C) in
/-- Idempotent objects of the charts whose sections are the functions. -/
structure Sheaves where
  /-- The structure sheaf of a chart. -/
  obj : X.Chart → C
  [mon : ∀ a, MonObj (obj a)]
  [comm : ∀ a, IsCommMonObj (obj a)]
  isIdempotent : ∀ a, IsIdempotentObject η[obj a]
  /-- The functions on a chart are the sections of its structure sheaf. -/
  sectionsEquiv : ∀ a, X.ring (X.pt a) ≃+* Sections (obj a)
  /-- A chart inside another is local for it. -/
  isIso_whiskerRight : ∀ a b, X.pt b ∈ X.points a → IsIso (η[obj a] ▷ obj b)
  /-- Restriction of sections is restriction of functions. -/
  sectionsEquiv_comp : ∀ a b (hb : X.pt b ∈ X.points a) (r : obj a ⟶ obj b),
    η[obj a] ≫ r = η[obj b] → ∀ g, (show 𝟙_ C ⟶ obj a from sectionsEquiv a g) ≫ r =
      (show 𝟙_ C ⟶ obj b from sectionsEquiv b (X.res a (X.pt b) hb g))
  /-- The product over two charts is local for their intersection. -/
  isIso_whiskerRight_inter : ∀ a b w, X.points w = X.points a ∩ X.points b →
    IsIso (η[obj w] ▷ (obj a ⊗ obj b))
  /-- Sections over `a` of a sheaf that vanishes on `b` are torsion for a function cutting out
  `b` in `a`. -/
  exists_torsion : ∀ a b (f : X.ring (X.pt a)),
    (∀ y ∈ X.fieldPoints, ∀ hy : y ∈ X.points a, y ∈ X.points b ↔ IsUnit (X.res a y hy f)) →
      ∀ F : C, IsZero (F ⊗ obj b) → ∀ x : 𝟙_ C ⟶ obj a ⊗ F, ∃ n : ℕ,
        x ≫ mulBy (show 𝟙_ C ⟶ obj a from sectionsEquiv a (f ^ n)) ▷ F = 0
  /-- Charts that cover detect zero sheaves. -/
  isZero_of_cover : ∀ s : Finset X.Chart, (∀ y ∈ X.fieldPoints, ∃ a ∈ s, y ∈ X.points a) →
    ∀ K : C, (∀ a ∈ s, IsZero (K ⊗ obj a)) → IsZero K
  /-- The unit detects zero sheaves on a chart. -/
  isZero_of_sections : ∀ a (M : C), (∀ (n : ℤ) (x : 𝟙_ C ⟶ obj a ⊗ M⟦n⟧), x = 0) →
    IsZero (obj a ⊗ M)

instance (S : X.Sheaves C) (a : X.Chart) : MonObj (S.obj a) := S.mon a

instance (S : X.Sheaves C) (a : X.Chart) : IsCommMonObj (S.obj a) := S.comm a

end ChartSystem

end DerivedGeometry.PerfectStacks
