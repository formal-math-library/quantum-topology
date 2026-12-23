/-
The combinatorial type of an embedded decorated cobordism.
-/
import Canon.Khovanov.Mutation
import Canon.Khovanov.Mutation.Embedded
import Canon.Surface.Basic

/-!
# What is left of an embedded decorated cobordism when the embedding is forgotten

Let `p i`, for `i` in `Fin k`, be points of the unit circle, numbered along it.  A curve in the
closed unit disc which meets the circle in these points is made of arcs, which pair them, and of
circles; the smoothing `X : BarNatan.Smoothing k` records the curve when it has the same pairing
and one loop for every circle.  A surface in the solid cylinder over the disc, with finitely many
dots on it, is made of components; the dotted cobordism `C : BarNatan.DottedCobordism X Y` records
it when it has the same components, known by the parts of the boundary that lie on them, with the
same genera and the same numbers of dots.  A functor from Wehrli's category of embedded decorated
cobordisms to his category of abstract ones forgets the embedding when it takes every curve and
every decorated cobordism to its record.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.RecordsCurve`: a smoothing records a curve.
* `ComparisonTheorems.WehrliEmbedded.Records`: a dotted cobordism records a surface with dots.
* `ComparisonTheorems.WehrliEmbedded.ForgetsEmbedding`: a functor forgets the embedding.
-/

open Set Metric CategoryTheory BarNatan KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {X Y : Smoothing k}

/-- The smoothing `X` records the set `T`, which is a curve properly embedded in the closed unit
disc and meets the unit circle in the points `p i`: the points `p i` and `p (X.pair i)` are the two
ends of an arc of `T`, and `γ` names the circles of `T`, each by one loop of `X`. -/
def RecordsCurve (p : Fin k → ℂ) (T : Set ℂ) (X : Smoothing k) (γ : X.Loop → Set ℂ) : Prop :=
  CylinderCobordism.IsSmoothing (range p) T ∧
    (∀ i, p (X.pair i) ∈ connectedComponentIn T (p i)) ∧
      BijOn γ univ {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1}

/-- The part of the boundary of a surface in the cylinder that a port stands for: the vertical line
over a boundary point, a circle of the curve at the bottom, or a circle of the curve at the top. -/
def portSet (p : Fin k → ℂ) (γ : X.Loop → Set ℂ) (γ' : Y.Loop → Set ℂ) : Port X Y → Set (ℂ × ℝ)
  | .inl i => {p i} ×ˢ Icc 0 1
  | .inr (.inl l) => γ l ×ˢ {0}
  | .inr (.inr l) => γ' l ×ˢ {1}

/-- The set `K` is a compact connected orientable surface of genus `g` and contains exactly `d` of
the dots in `D`. -/
def HasGenusAndDots (D K : Set (ℂ × ℝ)) (g d : ℕ) : Prop :=
  (∃ n, Surface.IsOfType K g n 0) ∧ (D ∩ K).encard = d

/-- The dotted cobordism `C` records the surface `S` in the cylinder with the dots `D`.  Every port
lies on a component of `S` that has the genus and the number of dots which `C` records for this
port and contains exactly the ports that are related to it; and the components of `S` without
boundary are those that `C` lists, by their genera and numbers of dots.  Here `γ` and `γ'` name the
circles at the bottom and at the top by the loops of `X` and of `Y`. -/
def Records (p : Fin k → ℂ) (γ : X.Loop → Set ℂ) (γ' : Y.Loop → Set ℂ) (S D : Set (ℂ × ℝ))
    (C : DottedCobordism X Y) : Prop :=
  (∀ x, ∃ K ∈ connectedComponentIn S '' S, HasGenusAndDots D K (C.genus x) (C.dots x) ∧
    ∀ y, C.rel.r x y ↔ portSet p γ γ' y ⊆ K) ∧
  ∀ g d, C.closed.count (g, d) = {K ∈ connectedComponentIn S '' S |
    K ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧ HasGenusAndDots D K g d}.encard

/-- The smoothing that an object of the category of abstract dotted cobordisms is. -/
def smoothing (X : CobEll k) : Smoothing k := Cob3Dot.smoothing X.as

/-- The functor `F` **forgets the embedding**: from Wehrli's category of decorated cobordisms
embedded in the cylinder over the disc to his category of abstract dotted cobordisms, it is additive
and takes every embedded cobordism to its un-embedded cobordism.  A curve goes to a smoothing with
the same arcs and the same circles, and a decorated cobordism to the abstract surface which has the
same boundary, the same components, with their genera, and the same number of dots on each of them;
so `F` is determined on sums of cobordisms too.  The boundary points `p i` are distinct points of
the unit circle, numbered along it; for other families nothing is meant.  The names `γ` say which
circle of a curve a loop of its smoothing stands for.

See more: bar-natan-tangles-cobordisms p.51
Convention: an abstract surface is known by its components, as in `BarNatan.DottedCobordism`; the loops of the smoothing of a curve are any names for its circles; only the step from embedded to un-embedded cobordisms is meant, with Wehrli's dots and relations over `𝔽₂`, not the remark that it loses nothing. -/
def ForgetsEmbedding (p : Fin k → ℂ) (F : EmbeddedCobEll (range p) ⥤ CobEll k) : Prop :=
  F.Additive ∧ ∃ γ : ∀ O, (smoothing (F.obj O)).Loop → Set ℂ,
    (∀ O, RecordsCurve p O.curve (smoothing (F.obj O)) (γ O)) ∧
    ∀ (O O' : EmbeddedCobEll (range p)) (S : DecoratedCobordism (range p) O.curve O'.curve),
      ∃ C, Records p (γ O) (γ O') S.surface S.dots C ∧
        F.map (EmbeddedCobEll.homMk S) = CobEll.homMk C

end ComparisonTheorems.WehrliEmbedded
