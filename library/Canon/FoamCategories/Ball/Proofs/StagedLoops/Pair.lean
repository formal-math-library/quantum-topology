/-
Pairs of crossings made, moved and removed along a family of links, as steps between places.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Placed
import Canon.Lemmas.FloerLinks.Sweep.WindowSteps

/-!
# Pair blocks along a family

A family of links makes two crossings over a disc, carries them with the marks, and removes the
first of them together with a marked crossing over another disc.  The two ends have the maps of
tangle maps of power zero, so the whole piece of the family is carried between the places, the
second crossing taking the mark.

## Main results

* `FloerLinks.Sweep.isMovieMap_of_segments`: maps of pieces of a family compose to one of it.
* `FloerLinks.Sweep.isCarriedBetween_pairBlock`: **pair blocks are carried between places.**
-/

noncomputable section

open GlFoam FoamCat Knot Set
open FloerLinks.LocalMaps
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {α P : Type*}

set_option maxHeartbeats 800000 in
-- the homology of the three diagrams is compared through the instances of the coefficients
/-- **The maps of two consecutive pieces of a family** compose to one of the whole piece. -/
theorem isMovieMap_of_segments (hQ : Link.IsLinkFamily Q) {x y z : V}
    {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)} {c : SameLink.Drawing (Q z)}
    {d d' : ℤ} {F : GradedChainMap N a.diagram b.diagram d}
    {G : GradedChainMap N b.diagram c.diagram d'} (hFp : IsPowerNormal 0 F)
    (hGp : IsPowerNormal 0 G)
    (hF : ∀ S : LinkCobordism (Q x) (Q y),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (F.homologyMap k))
    (hG : ∀ S : LinkCobordism (Q y) (Q z),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q y = Q y) (rfl : Q z = Q z)) →
      IsMovieMap N k b.toDrawnLink c.toDrawnLink S (G.homologyMap k)) :
    IsPowerNormal 0 (FoamKom.compose F G) ∧
      ∀ S : LinkCobordism (Q x) (Q z),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q z = Q z)) →
        IsMovieMap N k a.toDrawnLink c.toDrawnLink S ((FoamKom.compose F G).homologyMap k) := by
  obtain ⟨hp, hS⟩ := compose_isMovieMap hFp hGp hF hG
  refine ⟨hp, fun S hS' => Ball.isMovieMap_of_isotopicB
    (hS _ (Link.Isotopy.isTrackOf_track _ (Equiv.refl _) fun _ _ => rfl)) ?_⟩
  exact (Ball.isotopicB_of_isIsotopic (Link.Isotopy.isIsotopic_along_trans hQ x y z)
    (Link.Isotopy.isTrackOf_track _ _ _) hS').symm

variable {x y z w : V} {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)}
  {e : SameLink.Drawing (Q z)} {e' : SameLink.Drawing (Q w)} {U U' : Set (ℝ × ℝ)} {j j' : ℕ}
  {f : GradedChainMap N a.diagram b.diagram 0} {h : GradedChainMap N e.diagram e'.diagram 0}
  {m : α → Fin a.diagram.numCrossings} {mb : α → Fin b.diagram.numCrossings}
  {me : α → Fin e.diagram.numCrossings} {m' : α → Fin e'.diagram.numCrossings}
  {p q : Fin b.diagram.numCrossings} {p' q' : Fin e.diagram.numCrossings}
  {π : P → a.diagram.Piece} {πb : P → b.diagram.Piece} {πe : P → e.diagram.Piece}
  {π' : P → e'.diagram.Piece} {M M' : α → Fin n × ℝ} {M₁ M₂ : α ⊕ Fin 2 → Fin n × ℝ}
  {τ τ₁ τ₂ τ' : P → Fin n × ℝ}

set_option maxHeartbeats 800000 in
-- as above
/-- **A pair block is carried between places**: over the disc `U` the family makes the crossings
`p` and `q` where there was none, it carries them and the marks to `p'`, `q'` and theirs, and over
the disc `U'` it removes `p'` and the mark `x₀`, leaving none, so that `q'` takes the mark. -/
theorem isCarriedBetween_pairBlock (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q)
    (hf : TangleMaps.IsTangleMap U j f) (hfp : IsPowerNormal 0 f)
    (hfS : ∀ S : LinkCobordism (Q x) (Q y),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) →
      IsMovieMap N k a.toDrawnLink b.toDrawnLink S (f.homologyMap k))
    (ha : a.diagram.numCrossings = j) (hpq : p ≠ q)
    (hb : ∀ c : Fin b.diagram.numCrossings, j ≤ (c : ℕ) ↔ c = p ∨ c = q)
    (hm : ∀ i, (m i : ℕ) = mb i)
    (hg : IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q y = Q y) (rfl : Q z = Q z))
      M₁ M₂ τ₁ τ₂)
    (hh : TangleMaps.IsTangleMap U' j' h) (hhp : IsPowerNormal 0 h)
    (hhS : ∀ S : LinkCobordism (Q z) (Q w),
      S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q z = Q z) (rfl : Q w = Q w)) →
      IsMovieMap N k e.toDrawnLink e'.toDrawnLink S (h.homologyMap k))
    (he' : e'.diagram.numCrossings = j') {x₀ : α} (hpc : me x₀ ≠ p')
    (hin : ∀ c : Fin e.diagram.numCrossings, j' ≤ (c : ℕ) ↔ c = me x₀ ∨ c = p')
    (hm' : ∀ i, i ≠ x₀ → (me i : ℕ) = m' i) (hq : (q' : ℕ) = m' x₀)
    (hπ : ∀ i, IsOuterPair a.diagram b.diagram U (π i) (πb i))
    (hπ' : ∀ i, IsOuterPair e.diagram e'.diagram U' (πe i) (π' i))
    (hpa : IsPlacedAt a m π M τ) (hpb : IsPlacedAt b (Sum.elim mb ![p, q]) πb M₁ τ₁)
    (hpe : IsPlacedAt e (Sum.elim me ![p', q']) πe M₂ τ₂) (hpa' : IsPlacedAt e' m' π' M' τ') :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q w = Q w))
      M M' τ τ' := by
  obtain ⟨G, hGc, hGp, hGS⟩ := hg hpb hpe
  obtain ⟨hp₁, hS₁⟩ := isMovieMap_of_segments hQ hfp hGp hfS hGS
  obtain ⟨hp₂, hS₂⟩ := isMovieMap_of_segments hQ hp₁ hhp hS₁ hhS
  exact .of_drawings hN hQ hpa hpa' <| .of_map (by simp)
    (isCarried_pairBlock hf ha hpq hb hm hGc hh he' hpc hin hm' hq hπ hπ') hp₂ hS₂

end FloerLinks.Sweep

end
