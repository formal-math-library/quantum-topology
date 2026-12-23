/-
The compressed preimage of a marked surface under a map by walks.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Retreat
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkPattern

/-!
# The compressed preimage

A map by walks of the complex of ordered tetrahedra pulls a marked surface back to a surface with
a split map.  That surface is compressed until the numbers that carry it have a property, and the
split map follows the tracking.  A dart on the boundary keeps at most the points its walk had.

## Main definitions

* `LowDimensionalTopology.Tower.preimagePoints`: the bound on the points of the preimage.
* `LowDimensionalTopology.Tower.preimageBound`: the bound on the split map.
* `LowDimensionalTopology.Tower.trackingBound`: the bound on a compressed surface and its tracking.

## Main results

* `LowDimensionalTopology.Tower.exists_compressedPreimage`: the compressed preimage.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The points of a preimage in `m` darts with walks of length `L + 1`. -/
def preimagePoints (m L : ℕ) : ℕ := m * (L + 1)

/-- The bound on the split map of a preimage. -/
def preimageBound (Φ : ℕ → ℕ) (m L A : ℕ) : ℕ :=
  (m + 2) * A * (Φ ((m + 2) * A) + 5 * ((m + 2) * A) + 6) + 2 * (m * (L + 1)) +
    12 * ((m + 2) * A) + 30 * (L + 2)

/-- The bound on the points and the tracking of the compressed surface. -/
def trackingBound (m T k L : ℕ) : ℕ :=
  let W := compressionBound m T k (2 * preimagePoints m L) (preimagePoints m L)
  (64 * (W + m + 1)) ^ ((2 * preimagePoints m L + 1) * ((2 * m + 7) * (W + 5)))

/-- The numeral grows with the complexity and the points. -/
theorem compressionBound_mono (m T k : ℕ) {c c' n n' : ℕ} (hc : c ≤ c') (hn : n ≤ n') :
    compressionBound m T k c n ≤ compressionBound m T k c' n' :=
  (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) hc))

/-- The bound on the points is under that on the tracking. -/
theorem compressionBound_le_trackingBound (m T k L : ℕ) :
    compressionBound m T k (2 * preimagePoints m L) (preimagePoints m L) ≤
      trackingBound m T k L := by
  unfold trackingBound
  simp only
  set W := compressionBound m T k (2 * preimagePoints m L) (preimagePoints m L)
  exact (show W ≤ 64 * (W + m + 1) by omega).trans
    (Nat.le_self_pow (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))).ne' _)

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} {h : IsStageData v}

/-- **The compressed preimage.** -/
theorem exists_compressedPreimage {V : Type*} {F : V → V → V → Prop} {X pos : V → V → Prop}
    {Φ : ℕ → ℕ} {L A T k : ℕ} {f : h.simplicialComplex.Vertex → V}
    {π : h.simplicialComplex.Vertex → h.simplicialComplex.Vertex → List V}
    (heq : ∀ t u, range (v t) = range (v u) → t = u) (hlink : IsEdgeLinked v)
    (R : (Fin n × Fin 10 → ℕ) → Prop)
    (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hrefl : ∀ a, F a a a)
    (hswap : ∀ a b, X a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide F X p q → (pos p.1 p.2 ↔ pos q.1 q.2)) (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {l r l' r' : List V}, SlideWalk F X p q k l r →
      SlideWalk F X p q k' l' r' → (∃ i, MovesWithin F i r r') →
      MovesWithin (offFaces F X) (Φ (k + k')) l l')
    (hπ : IsWalkMap h.simplicialComplex.CellFill F L A f π)
    (hrev : ∀ a b, π b a = (π a b).reverse)
    (hlake : ∀ e, h.simplicialComplex.kind e ≠ .glued →
      π (h.simplicialComplex.vertexOf e)
          (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)) =
        [f (h.simplicialComplex.vertexOf e),
          f (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))])
    (hcomp : ∀ (Q : h.simplicialComplex.Pattern) (t : Point Q.count → Bool),
      Q.IsCoorientation t → Q.complexity ≤ 2 * preimagePoints h.simplicialComplex.size L →
      (∀ d (i j : Fin (Q.count d)), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) →
      (∀ x, CarriesPattern x Q → R x) ∨
        ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool), Pattern.IsCompressor D t b ∧
          D.IsDisc ∧ ¬ Pattern.IsRimNull D ∧ Fintype.card (Point D.count) ≤
            (h.simplicialComplex.size + 3 * Fintype.card (Point Q.count)) *
              (2 * (T * (Fintype.card (Point Q.count) + 2) ^ k))) :
    let m := h.simplicialComplex.size
    let W := trackingBound m T k L
    ∃ (x : Fin n × Fin 10 → ℕ) (hx : IsLabelledNumbers v x)
      (t : Point (h.numbersPattern hx).count → Bool)
      (r : Point (h.numbersPattern hx).count → V × V)
      (τ : Point (h.numbersPattern hx).count → List V),
      (h.numbersPattern hx).IsCoorientation t ∧ R x ∧
      (∀ e, h.simplicialComplex.kind e ≠ .glued → (h.numbersPattern hx).count e ≤ 1) ∧
      Fintype.card (Point (h.numbersPattern hx).count) ≤ W ∧
      (h.numbersPattern hx).IsSplitMap F X pos f π
        (6 * (3 * preimageBound Φ m L A + 3) * (W + 2) + (W + 1) * A + L * (W + 1) + 6) t r τ := by
  intro m W
  obtain ⟨P, s, r, τ, hs, hcount, hmap⟩ := exists_pattern_of_walks hπ hX hedge hrev hmono hfill
    hswap hside fun d hd => absurd hd (h.kind_simplicialComplex_ne_cap d)
  have hlen : ∀ d, crossCount X π d ≤ L + 1 := fun d =>
    (length_cuts_le _).trans ((Nat.sub_le _ _).trans (dartWalk_spec hπ d).2.2.2)
  have hpts : Fintype.card (Point P.count) ≤ preimagePoints m L := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    refine (Finset.sum_le_sum fun d _ => (hcount d).le.trans (hlen d)).trans ?_
    simp [preimagePoints, m]
  have hcx : P.complexity ≤ 2 * preimagePoints m L := by
    refine (flagComplexity_le_two_mul_card _ _ _).trans (Nat.mul_le_mul_left 2 ?_)
    rwa [Nat.card_eq_fintype_card]
  obtain ⟨Q, t, x, ht, hC, hR, -, hle, -, hW, htr⟩ := exists_tracked_carrying heq hlink R P hs
    fun Q t ht hQ honce => hcomp Q t ht (hQ.trans hcx) honce
  have hbound := compressionBound_mono m T k hcx hpts
  set K := compressionBound m T k (2 * preimagePoints m L) (preimagePoints m L)
  obtain ⟨r', τ', htr'⟩ := htr.mono (show (64 * (compressionBound h.simplicialComplex.size T k
      P.complexity (Fintype.card (Point P.count)) + h.simplicialComplex.size + 1)) ^
      ((P.complexity + 1) * ((2 * h.simplicialComplex.size + 7) *
        (compressionBound h.simplicialComplex.size T k P.complexity
          (Fintype.card (Point P.count)) + 5))) ≤ W from
    (Nat.pow_le_pow_left (show _ ≤ 64 * (K + m + 1) from Nat.mul_le_mul_left 64
      (Nat.add_le_add_right (Nat.add_le_add_right hbound m) 1)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul
      (by omega) (Nat.mul_le_mul le_rfl (Nat.add_le_add_right hbound 5)))))
  have hcomp' := hmap.comp hX hedge hrefl hπ hrev htr'
  obtain ⟨hx, rfl⟩ : ∃ hx, Q = h.numbersPattern hx := ⟨hC.1, hC.eq_numbersPattern⟩
  refine ⟨x, hx, t, _, _, ht, hR, fun e he => (hle e he).trans ?_,
    hW.trans (hbound.trans (compressionBound_le_trackingBound m T k L)), hcomp'⟩
  rw [hcount]
  refine (length_cuts_le _).trans ?_
  simp [dartWalk, hlake e he]

end LowDimensionalTopology.Tower
