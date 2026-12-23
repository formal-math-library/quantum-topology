/-
Marks and tracked pieces placed by the points of a link.
-/
import Canon.FoamCategories.Ball.Proofs.FlatColumns
import Canon.Lemmas.FloerLinks.Sweep.Proofs.ComparisonStep
import Canon.Lemmas.FloerLinks.Sweep.Proofs.FamilyChain
import Canon.Lemmas.FloerLinks.Sweep.Proofs.WindowChain
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Existence

/-!
# Carried steps between placed marks and tracks

A mark of a drawing is placed at a point of the link when its crossing lies over the projection of
that point, and a tracked piece is placed at one when its dot slides to a plain segment on the free
arc of that point.  An isotopy is carried between places when it is a carried step for all
drawings of its ends and all marks and pieces placed there, so the drawings need not be named.

## Main definitions

* `FloerLinks.Sweep.IsPiecePlace`: a piece at a point of the projection.
* `FloerLinks.Sweep.IsPlacedAt`: marks and pieces at points of the link.
* `FloerLinks.Sweep.IsCarriedBetween`: carried for all that is placed.

## Main results

* `FloerLinks.Sweep.IsPlacedAt.exists_change`: two drawings with the same places differ by a
  carried step.
-/

noncomputable section

open GlFoam FoamCat Knot Set CategoryTheory
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}
  {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The dot of the piece slides to a plain segment from which a free arc leads to the point. -/
def IsPiecePlace (a : SameLink.Drawing L) (m : α → Fin a.diagram.numCrossings)
    (q : a.diagram.Piece) (x : ℝ × ℝ) : Prop :=
  ∃ e, a.diagram.IsPlain e ∧ Relation.EqvGen (IsPassage m) q (.inl e) ∧
    ∃ z ∈ segment ℝ (a.diagram.tail e) (a.diagram.head e),
      JoinedIn (a.chart '' freeSupport a.diagram) (a.chart z) x

/-- The mark `x` lies over the point `M x` of the link and the piece `p` is placed at the point
`τ p`, each given by a component and a parameter. -/
def IsPlacedAt (a : SameLink.Drawing L) (m : α → Fin a.diagram.numCrossings)
    (π : P → a.diagram.Piece) (M : α → Fin n × ℝ) (τ : P → Fin n × ℝ) : Prop :=
  (∀ x q, Placement.IsCrossPoint a.diagram (m x) q →
      a.chart q = planeProj (L (M x).1 (M x).2)) ∧
    ∀ p, IsPiecePlace a m (π p) (planeProj (L (τ p).1 (τ p).2))

variable (N k) in
/-- The isotopy is a carried step for all that is placed at the points at its two ends. -/
def IsCarriedBetween (f : Link.Isotopy L L') (M M' : α → Fin n × ℝ) (τ τ' : P → Fin n × ℝ) :
    Prop :=
  ∀ ⦃a : SameLink.Drawing L⦄ ⦃b : SameLink.Drawing L'⦄ ⦃m : α → Fin a.diagram.numCrossings⦄
    ⦃m' : α → Fin b.diagram.numCrossings⦄ ⦃π : P → a.diagram.Piece⦄
    ⦃π' : P → b.diagram.Piece⦄,
    IsPlacedAt a m π M τ → IsPlacedAt b m' π' M' τ' →
      IsCarriedIsotopy N k a b m m' π π' f

variable {M M' M'' : α → Fin n × ℝ} {τ τ' τ'' : P → Fin n × ℝ}

/-- **Two drawings with the same places** differ by a carried step. -/
theorem IsPlacedAt.exists_change (hN : 2 ≤ N) {a b : SameLink.Drawing L}
    {m : α → Fin a.diagram.numCrossings} {m' : α → Fin b.diagram.numCrossings}
    {π : P → a.diagram.Piece} {π' : P → b.diagram.Piece} (ha : IsPlacedAt a m π M τ)
    (hb : IsPlacedAt b m' π' M τ) :
    IsCarriedIsotopy N k a b m m' π π' (Link.Isotopy.refl L) := by
  have hgen := (MovieUnique.placed a.toDrawnLink).drawing.generic
  choose e he hpe z hz hzx using ha.2
  choose e' he' hpe' z' hz' hzx' using hb.2
  obtain ⟨φ, hφ⟩ := (hasComparisons N).exists_comparison hgen (ofDrawnLink a.toDrawnLink)
    (ofDrawnLink b.toDrawnLink)
  obtain ⟨F, rfl, hp⟩ := hasComparisonPowers hN hgen hφ
  refine .of_comparison hφ ((isCarried_of_isComparison hφ
    (fun x p q hp hq => (ha.1 x p hp).trans (hb.1 x q hq).symm) fun p => ?_).move
      (fun p => slidesTo_of_passages a.uncoloured (hpe p))
      fun p => slidesTo_one_symm (slidesTo_of_passages b.uncoloured (hpe' p))) hp
  refine ⟨he p, he' p, z p, hz p, z' p, hz' p, (hzx p).trans ?_⟩
  show JoinedIn (a.chart '' freeSupport a.diagram) (planeProj (L (τ p).1 (τ p).2))
    (b.chart (z' p))
  rw [image_freeSupport_eq a.draws b.draws]
  exact (hzx' p).symm

/-- Places depend only on the points they name. -/
theorem IsPlacedAt.congr {a : SameLink.Drawing L} {m : α → Fin a.diagram.numCrossings}
    {π : P → a.diagram.Piece} (h : IsPlacedAt a m π M τ)
    (hM : ∀ x, L (M x).1 (M x).2 = L (M' x).1 (M' x).2)
    (hτ : ∀ p, L (τ p).1 (τ p).2 = L (τ' p).1 (τ' p).2) : IsPlacedAt a m π M' τ' :=
  ⟨fun x q hq => (h.1 x q hq).trans (congrArg planeProj (hM x)), fun p => hτ p ▸ h.2 p⟩

/-- So do steps between places. -/
theorem IsCarriedBetween.congr {f : Link.Isotopy L L'} {A A' : α → Fin n × ℝ}
    {σ σ' : P → Fin n × ℝ} (h : IsCarriedBetween N k f M M' τ τ')
    (hM : ∀ x, L (A x).1 (A x).2 = L (M x).1 (M x).2)
    (hM' : ∀ x, L' (A' x).1 (A' x).2 = L' (M' x).1 (M' x).2)
    (hτ : ∀ p, L (σ p).1 (σ p).2 = L (τ p).1 (τ p).2)
    (hτ' : ∀ p, L' (σ' p).1 (σ' p).2 = L' (τ' p).1 (τ' p).2) :
    IsCarriedBetween N k f A A' σ σ' :=
  fun _ _ _ _ _ _ ha hb => h (ha.congr hM hτ) (hb.congr hM' hτ')

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y z : V}

/-- **One drawing at each end of a piece of a family suffices.** -/
theorem IsCarriedBetween.of_drawings (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q)
    {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)}
    {m : α → Fin a.diagram.numCrossings} {m' : α → Fin b.diagram.numCrossings}
    {π : P → a.diagram.Piece} {π' : P → b.diagram.Piece} (ha : IsPlacedAt a m π M τ)
    (hb : IsPlacedAt b m' π' M' τ')
    (h : IsCarriedIsotopy N k a b m m' π π' (Link.Isotopy.alongTo hQ rfl rfl)) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      M M' τ τ' := by
  intro a' b' m₁ m₂ π₁ π₂ ha' hb'
  have h₁ := ha'.exists_change (k := k) hN ha
  have h₂ := hb.exists_change (k := k) hN hb'
  have hrefl : ∀ v, Link.Isotopy.alongTo hQ (rfl : Q v = Q v) (rfl : Q v = Q v) =
      Link.Isotopy.refl (Q v) := fun v => Link.Isotopy.along_self hQ v
  rw [← hrefl] at h₁ h₂
  exact (h₁.alongTo_trans hQ h).alongTo_trans hQ h₂

/-- **Two pieces of a family** compose between places. -/
theorem IsCarriedBetween.alongTo_trans (hQ : Link.IsLinkFamily Q) {hx : Q x = L} {hy : Q y = L'}
    {hz : Q z = L''} (h : IsCarriedBetween N k (Link.Isotopy.alongTo hQ hx hy) M M' τ τ')
    (h' : IsCarriedBetween N k (Link.Isotopy.alongTo hQ hy hz) M' M'' τ' τ'')
    (hex : ∃ (b : SameLink.Drawing L') (m : α → Fin b.diagram.numCrossings)
      (π : P → b.diagram.Piece), IsPlacedAt b m π M' τ') :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ hx hz) M M'' τ τ'' := by
  obtain ⟨b, m₁, π₁, hb⟩ := hex
  exact fun a c m m'' π π'' ha hc => (h ha hb).alongTo_trans hQ (h' hb hc)

end FloerLinks.Sweep
