/-
Companions of blown grids with trivial Alexander polynomial and large top state.
-/
import Canon.Knot.ConnectedSum.Witnesses.AlexanderPolynomial
import Canon.Lemmas.Grid.Weight.CompanionSum
import Canon.Lemmas.GridConcordance.Kunneth.BlockSumPresentation
import Canon.Lemmas.Knot.SphereConnectedSum

/-!
# A family of companions

Block sums of a first diagram with copies of a block, the marks exchanged, are companions of blown
grids of framing zero, with Alexander polynomial one and top states as high as one likes, given
the two diagrams.

## Main results

* `Knot.exists_companions_of_blocks`: the family, from its two blocks.
-/

open scoped Manifold LaurentPolynomial
open Metric LaurentPolynomial Grid
open GridConcordance (swapMarks)

namespace Knot

/-- An exchanged diagram of a knot has one component. -/
private theorem comp_eq_of_presents {N : ℕ} {G : Diagram N}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hG : G.Presents K)
    (i j : Fin N) : (swapMarks G).comp i = (swapMarks G).comp j :=
  (GridConcordance.presents_swapMarks hG).comp_eq i j

/-- The reverse has the same Alexander polynomials. -/
private theorem isAlexanderPolynomial_reverse
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ : ℤ[T;T⁻¹]}
    (h : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    Alexander.IsAlexanderPolynomial ↥K.reverse.complement Δ := by
  have e : K.reverse.complement = K.complement :=
    TopologicalSpace.Opens.ext (congrArg compl K.carrier_reverse)
  rwa [e]

/-- **The companions from two blocks.**  Given a first diagram in the corner form and a block,
both of framing zero in the exchanged labelling, of knots with Alexander polynomial one, the block
of positive top value, for every bound there is a companion with top value above it. -/
theorem exists_companions_of_blocks {L k : ℕ} (hL : 2 ≤ L) (G₀ : Diagram (L + 1))
    (B : Diagram (k + 1)) (h₀ : G₀.IsBlockLeft) (hB : B.IsBlockRight) (hB' : B.IsBlockLeft)
    (hc₀ : G₀.O 0 = 0) (hc₁ : G₀.X 1 = 0) (hc₂ : G₀.X 0 < G₀.O 1)
    (hf₀ : (∑ i, if G₀.X i < G₀.O i then (1 : ℤ) else 0) -
      (∑ i, if G₀.next i < i then (1 : ℤ) else 0) + 1 =
        2 * (swapMarks G₀).totalAlexander (swapMarks G₀).topState)
    (hfB : (∑ i, if B.X i < B.O i then (1 : ℤ) else 0) -
      (∑ i, if B.next i < i then (1 : ℤ) else 0) + 1 =
        2 * (swapMarks B).totalAlexander (swapMarks B).topState)
    (hA : 1 ≤ (swapMarks B).totalAlexander (swapMarks B).topState)
    {K₀ J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK₀ : G₀.Presents K₀) (hJ : B.Presents J)
    (hΔ₀ : Alexander.IsAlexanderPolynomial ↥K₀.complement (1 : ℤ[T;T⁻¹]))
    (hΔJ : Alexander.IsAlexanderPolynomial ↥J.complement (1 : ℤ[T;T⁻¹])) (m : ℤ) :
    ∃ (L : ℕ) (cp rp : Equiv.Perm (Fin (L + 1))) (H : Diagram (L + 1))
      (K₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      2 ≤ L ∧ (∀ i, H.O (cp i) = rp (i - 1)) ∧ (∀ i, H.X (cp i) = rp i) ∧ cp 0 = 1 ∧
        cp (Fin.last L) = 0 ∧ rp (Fin.last L) = 0 ∧ rp (Fin.last L - 1) < rp 0 ∧
        blownFraming cp rp = 0 ∧ H.Presents K₀ ∧
        Alexander.IsAlexanderPolynomial ↥K₀.complement (1 : ℤ[T;T⁻¹]) ∧
        m ≤ H.totalAlexander H.topState := by
  -- the block sums with any number of copies, in a size not yet split
  have chain : ∀ s : ℕ, ∃ (N : ℕ) (G : Diagram N)
      (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      3 ≤ N ∧ (∀ i : Fin N, (i : ℕ) + 1 = N → (G.X i : ℕ) + 1 = N) ∧
        (∀ i : Fin N, (i : ℕ) = 0 → (G.O i : ℕ) = 0) ∧
        (∀ i : Fin N, (i : ℕ) = 1 → (G.X i : ℕ) = 0) ∧
        (∀ i j : Fin N, (i : ℕ) = 0 → (j : ℕ) = 1 → (G.X i : ℕ) < G.O j) ∧
        G.Presents K ∧ Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) ∧
        (∑ i, if G.X i < G.O i then (1 : ℤ) else 0) -
          (∑ i, if G.next i < i then (1 : ℤ) else 0) + 1 =
            2 * (swapMarks G).totalAlexander (swapMarks G).topState ∧
        (swapMarks G₀).totalAlexander (swapMarks G₀).topState + s ≤
          (swapMarks G).totalAlexander (swapMarks G).topState := by
    intro s
    induction s with
    | zero =>
      refine ⟨L + 1, G₀, K₀, by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
        fun i j hi hj => ?_, hK₀, hΔ₀, hf₀, by simp⟩
      · rw [show i = Fin.last L from Fin.ext (by simp; omega), h₀]
        simp
      · rw [show i = 0 from Fin.ext hi, hc₀]
        rfl
      · rw [show i = 1 from Fin.ext (by rw [hi, Fin.val_one', Nat.mod_eq_of_lt (by omega)]),
          hc₁]
        rfl
      · rw [show i = 0 from Fin.ext hi,
          show j = 1 from Fin.ext (by rw [hj, Fin.val_one', Nat.mod_eq_of_lt (by omega)])]
        exact hc₂
    | succ s ih =>
      obtain ⟨N, G, K, hN, hXt, hO0, hX1, hlt, hG, hΔ, hf, hs⟩ := ih
      obtain ⟨o, rfl⟩ : ∃ o, N = o + 1 := ⟨N - 1, by omega⟩
      have hb : G.IsBlockLeft := Fin.ext (by
        have := hXt (Fin.last o) (by simp)
        simp only [Fin.val_last] at this ⊢
        omega)
      obtain ⟨S, hS⟩ := exists_isSphereConnectedSum K J
      have hGS := GridConcordance.presents_blockSum_of_isSphereConnectedSum hb hB hG hJ hS
      have hA' := Diagram.two_mul_totalAlexander_topState_swapMarks_blockSum hb hB
        (comp_eq_of_presents hG) (comp_eq_of_presents hJ) (comp_eq_of_presents hGS)
      have hU := Diagram.card_X_lt_O_blockSum hb hB
      have hE := Diagram.card_next_lt_blockSum hb hB
      have hk := hB.k_ne_zero
      refine ⟨o + 1 + k, Diagram.blockSum G hB, S, by omega, fun i hi => ?_, fun i hi => ?_,
        fun i hi => ?_, fun i j hi hj => ?_, hGS, by simpa using hS.isAlexanderPolynomial_mul hΔ hΔJ,
        by linarith, ?_⟩
      · rw [show i = Fin.natAdd (o + 1) (⟨k - 1, by omega⟩ : Fin k) from Fin.ext (by simp; omega),
          Diagram.val_blockSum_X_natAdd, show (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k from
            Fin.ext (by simp; omega), hB']
        simp only [Fin.val_last]
        omega
      · rw [show i = Fin.castAdd k (0 : Fin (o + 1)) from Fin.ext hi,
          Diagram.val_blockSum_O_castAdd, if_neg (fun e => by
            have := congrArg Fin.val e
            simp at this
            omega)]
        exact hO0 0 rfl
      · rw [show i = Fin.castAdd k (⟨1, by omega⟩ : Fin (o + 1)) from Fin.ext hi,
          Diagram.val_blockSum_X_castAdd]
        exact hX1 _ rfl
      · rw [show i = Fin.castAdd k (0 : Fin (o + 1)) from Fin.ext hi,
          show j = Fin.castAdd k (⟨1, by omega⟩ : Fin (o + 1)) from Fin.ext hj,
          Diagram.val_blockSum_X_castAdd, Diagram.val_blockSum_O_castAdd, if_neg (fun e => by
            have := congrArg Fin.val e
            simp at this
            omega)]
        exact hlt _ _ rfl rfl
      · push_cast
        linarith
  obtain ⟨N, G, K, hN, -, hO0, hX1, hlt, hG, hΔ, hf, hs⟩ :=
    chain (m - (swapMarks G₀).totalAlexander (swapMarks G₀).topState).toNat
  obtain ⟨L', rfl⟩ : ∃ L', N = L' + 1 := ⟨N - 1, by omega⟩
  have h1 : ((1 : Fin (L' + 1)) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cp, rp, hO, hX, hcp0, hcpL, hrpL, hrp0, hrp1, hk⟩ :=
    exists_labelling_swapMarks G (comp_eq_of_presents hG) (Fin.ext (hO0 0 rfl))
      (Fin.ext (hX1 1 h1))
  refine ⟨L', cp, rp, swapMarks G, K.reverse, by omega, hO, hX, hcp0, hcpL, hrpL, ?_, ?_,
    GridConcordance.presents_swapMarks hG, isAlexanderPolynomial_reverse hΔ, ?_⟩
  · rw [hrp0, hrp1]
    exact hlt 0 1 rfl h1
  · linarith
  · have := Int.self_le_toNat (m - (swapMarks G₀).totalAlexander (swapMarks G₀).topState)
    linarith

end Knot
