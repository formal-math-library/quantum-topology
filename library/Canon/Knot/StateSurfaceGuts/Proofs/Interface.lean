/-
The interface of the proof of the guts formula.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ProductDisc

/-!
# The interface of the guts proof

The parts of the proof share three things: the hypotheses on a pared manifold `(X, P)`, isotopies
that keep `P`, and normal position of an annulus or a square against a disc system.  The notions
of characteristic submanifold, spanning and least number of complex discs are unfolded here once.

## Main definitions

* `SkeinStructure.Guts.IsPared`: the hypotheses on `(X, P)`.
* `SkeinStructure.Guts.KeepsSet`: isotopies keeping a set.
* `SkeinStructure.Guts.IsNormalAnnulus`, `SkeinStructure.Guts.IsNormalSquare`: normal position
  against a disc system.

## Main results

* `SkeinStructure.Guts.KeepsSet.trans`: isotopies keeping a set compose.
* `SkeinStructure.Guts.isCharacteristicSubmanifold_iff`,
  `SkeinStructure.Guts.isLeastComplexDiscs_iff`: the notions unfolded.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- The part of the boundary outside `P`, closed. -/
def parabolic (P : Set X) : Set X :=
  closure (TopManifold.boundary 3 X \ P)

/-- A pared manifold: a compact connected irreducible 3-manifold with a closed incompressible part
`P` of its boundary, the rest of which is made of finitely many incompressible annuli with their
circles in `P`, such that no disc meets one of the annuli in a single arc across it. -/
structure IsPared (P : Set X) : Prop where
  t2Space : T2Space X
  compactSpace : CompactSpace X
  connectedSpace : ConnectedSpace X
  isManifold : TopManifold.IsTopologicalManifold 3 X
  isIrreducible : Manifold3.IsIrreducible X
  isClosed : IsClosed P
  subset_boundary : P ⊆ TopManifold.boundary 3 X
  isPi1Injective : Manifold3.IsPi1Injective P
  exists_annuli : ∃ (k : ℕ) (A : Fin k → C(Circle × I, X)), (∀ i, IsEmbedding (A i)) ∧
    Pairwise (fun i j => Disjoint (range (A i)) (range (A j))) ∧
    parabolic P = ⋃ i, range (A i) ∧ (∀ i p, A i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
    (∀ i, Manifold3.IsPi1Injective (range (A i))) ∧
    ∀ i, ¬ ∃ (d : C(closedBall (0 : ℂ) 1, X)) (z w : Circle),
      d '' {q | ‖(q : ℂ)‖ = 1 ∧ 0 ≤ (q : ℂ).im} ⊆ P ∧
      d '' {q | ‖(q : ℂ)‖ = 1 ∧ (q : ℂ).im ≤ 0} ⊆ range (A i) ∧
      (∃ q : closedBall (0 : ℂ) 1, (q : ℂ) = 1 ∧ d q = A i (z, 0)) ∧
      ∃ q : closedBall (0 : ℂ) 1, (q : ℂ) = -1 ∧ d q = A i (w, 1)

/-- An isotopy of `X` from the identity all whose stages carry `P` onto itself. -/
def KeepsSet (P : Set X) (h : I → X ≃ₜ X) : Prop :=
  Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧ ∀ t, h t '' P = P

/-- Two isotopies that keep a set compose, stage by stage. -/
theorem KeepsSet.trans {P : Set X} {h k : I → X ≃ₜ X} (hh : KeepsSet P h) (hk : KeepsSet P k) :
    KeepsSet P fun t => (h t).trans (k t) := by
  refine ⟨hk.1.comp (continuous_fst.prodMk hh.1), ?_, fun t => ?_⟩
  · show (h 0).trans (k 0) = Homeomorph.refl X
    rw [hh.2.1, hk.2.1]
    rfl
  · show (k t ∘ h t) '' P = P
    rw [image_comp, hh.2.2, hk.2.2]

/-- An isotopy that keeps a set moves a part into its image. -/
theorem KeepsSet.isIsotopicInto {P A B : Set X} {h : I → X ≃ₜ X} (hh : KeepsSet P h)
    (hB : h 1 '' A ⊆ B) : Manifold3.IsIsotopicInto P A B :=
  ⟨h, hh.1, hh.2.1, hh.2.2, hB⟩

/-- The band `c`, over the parameters `Z` with the shift `turn`, meets the discs in the arcs over
the set `T` of parameters only, each a straight crossing of one slab in a chord between two
different edges. -/
def CrossesIn {P : Set X} {m : ℕ} (D : DiscSystem P m) {Z : Type*} [TopologicalSpace Z]
    (turn : Z → ℝ → Z) (c : C(Z × I, X)) (T : Set Z) : Prop :=
  (∀ p, c p ∈ D.middle ↔ p.1 ∈ T) ∧
    ∀ z ∈ T, ∃ (i : Fin m) (q : C(I, closedBall (0 : ℂ) 1)) (sgn ε : ℝ), (sgn = 1 ∨ sgn = -1) ∧
      0 < ε ∧ q 1 ∉ connectedComponentIn (D.edges i) (q 0) ∧
      ∀ t : ℝ, |t| ≤ ε → ∀ s, c (turn z t, s) = D.slab i (q s, sgn * t)

/-- An annulus is normal against a disc system when it crosses it straight in finitely many
spanning arcs and the word of its lower circle read from any point off them has no
cancellation. -/
def IsNormalAnnulus [T2Space X] {P : Set X} {m : ℕ} (D : DiscSystem P m)
    (c : C(Circle × I, X)) : Prop :=
  ∃ T : Set Circle, T.Finite ∧ CrossesIn D (fun z t => z * Circle.exp t) c T ∧
    ∀ z ∉ T, ∀ (a : X) (δ : Path a a),
      (∀ t : I, δ t = c (z * Circle.exp (2 * Real.pi * (t : ℝ)), 0)) →
      (D.word δ).toWord.length = T.ncard

/-- A square whose two ends lie in the rest of the boundary is normal against a disc system when
it crosses it straight in finitely many spanning arcs and the word of its lower side has no
cancellation. -/
def IsNormalSquare [T2Space X] {P : Set X} {m : ℕ} (D : DiscSystem P m)
    (c : C(I × I, X)) : Prop :=
  ∃ T : Set I, T.Finite ∧ 0 ∉ T ∧ 1 ∉ T ∧
    CrossesIn D (fun z t => projIcc 0 1 zero_le_one ((z : ℝ) + t)) c T ∧
    ∀ (a b : X) (δ : Path a b), (∀ t, δ t = c (t, 0)) → (D.word δ).toWord.length = T.ncard

variable {P : Set X}

/-- Characteristic submanifolds, unfolded. -/
theorem isCharacteristicSubmanifold_iff {C : Set X} :
    Manifold3.IsCharacteristicSubmanifold P C ↔ Manifold3.IsIncompressiblePair P ∧
      Manifold3.IsFibredSubmanifold P C ∧ (Manifold3.IsIrredundant P C ∧ Manifold3.IsFull P C) ∧
      ∀ C', Manifold3.IsFibredSubmanifold P C' →
        ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ h 1 '' C' ⊆ C :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun _ _ =>
      ⟨fun ⟨h, h1, h2, h3, h4⟩ => ⟨h, ⟨h1, h2, h3⟩, h4⟩, fun ⟨_, hh, h4⟩ => hh.isIsotopicInto h4⟩

/-- The least number of complex discs, unfolded. -/
theorem isLeastComplexDiscs_iff {B : Set X} {L : Set (Set X)} {m : ℕ} :
    Manifold3.IsLeastComplexDiscs P B L m ↔
      (∃ E : Finset (Set X), Manifold3.Spans P B E ∧
        m = (Manifold3.complexDiscs P L (E : Set (Set X))).ncard) ∧
      ∀ E : Finset (Set X), Manifold3.Spans P B E →
        m ≤ (Manifold3.complexDiscs P L (E : Set (Set X))).ncard :=
  ⟨fun h => ⟨h.1, fun E hE => h.2 ⟨E, hE, rfl⟩⟩,
    fun h => ⟨h.1, fun _ ⟨E, hE, hk⟩ => hk ▸ h.2 E hE⟩⟩

end SkeinStructure.Guts

end
