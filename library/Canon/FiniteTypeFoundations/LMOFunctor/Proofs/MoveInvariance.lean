/-
Values of framed tangles along the moves between presentations.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwistFactor
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.MoveValues

/-!
# Values of framed tangles along the moves between presentations

Two framed tangles joined by isotopies, renumberings and reversals of closed components and twist
moves have the same values.

Route: an isotopy is run backwards with the reversed circles; a twist pair factors through the
turned cable with an encircling circle, which integrates away.

## Main results

* `FiniteTypeFoundations.admitsValue_iff_of_eqvGen`
-/

open Set
open FiniteTypeFoundations.RelativeKirby (TangleMove IsTwistPair)

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)} {tw bw : NonAssocWord Bool}
  {z : JacobiSeries ℚ (ArcIndex g f)}

namespace RelativeKirby

/-- Reversing the same components twice gives the framed tangle back. -/
theorem reverse_reverse {a c : ℕ} (T : FramedTangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).reverse s r = T :=
  FramedTangleB.ext_of (TangleB.reverse_reverse _ _ _)
    (fun i t => by
      show T.arcFrame i (TangleB.revParam (s i) (TangleB.revParam (s i) t)) = _
      rw [TangleB.revParam_revParam])
    fun j t => by
      show T.circleFrame j (TangleB.negParam (r j) (TangleB.negParam (r j) t)) = _
      rw [TangleB.negParam_negParam]

/-- A twist move keeps the end points of the arcs. -/
theorem IsTwistPair.endPoint_eq {a k : ℕ} {S : FramedTangleB a (k + 1)} {S' : FramedTangleB a k}
    (h : IsTwistPair S S') (d : Fin a × Bool) :
    S'.toTangleB.endPoint d = S.toTangleB.endPoint d := by
  obtain ⟨-, ε, c, W, -, -, -, -, hW, -, -, hc, -, -, -, -, -, -, harc, -⟩ := h
  obtain ⟨i, b⟩ := d
  have ht : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  refine (harc i _ ht).2.1.trans (chartTwist_of_notMem _ ?_)
  rintro ⟨x, hx, hxe⟩
  have hbox := hc (hW hx)
  rw [hxe] at hbox
  have hend : S.arc i (if b then (1 : ℝ) else 0) ∈ TangleB.endLines S.width S.height := by
    cases b
    · exact S.arc_zero_mem i
    · exact S.arc_one_mem i
  obtain ⟨-, -, -, -, h5, h6⟩ := hbox
  rcases hend.2.2.2 with e | e
  · exact (h5.trans_eq e).false
  · exact (h6.trans_eq' e).false

end RelativeKirby

open RelativeKirby in
/-- Reversing closed components of a framed tangle keeps its values. -/
theorem admitsValue_reverse_iff (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {k : ℕ}
    {S : FramedTangleB (g + f) k} (r : Fin k → Bool) :
    AdmitsValue Φ tw bw (S.reverse (fun _ => false) r) z ↔ AdmitsValue Φ tw bw S z := by
  refine ⟨fun h => h.of_fixedEndIsotopic hΦ hG r ?_, fun h => h.of_fixedEndIsotopic hΦ hG r ?_⟩
  · rw [RelativeKirby.reverse_reverse]
    exact FramedTangleB.FixedEndIsotopic.refl _
  · exact FramedTangleB.FixedEndIsotopic.refl _

open RelativeKirby in
/-- **The moves keep values.** -/
theorem admitsValue_iff_of_tangleMove (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε)
    {p q : Σ k, FramedTangleB (g + f) k} (h : TangleMove p q) :
    AdmitsValue Φ tw bw p.2 z ↔ AdmitsValue Φ tw bw q.2 z := by
  rcases h with ⟨r, hS⟩ | hS
  · refine ⟨fun h => h.of_fixedEndIsotopic hΦ hG r hS, fun h => ?_⟩
    obtain ⟨r', h'⟩ := exists_fixedEndIsotopic_reverse_circles hS r
    rw [RelativeKirby.reverse_reverse] at h'
    exact h.of_fixedEndIsotopic hΦ hG r' h'.symm
  · obtain ⟨r, ε, v, t, w, p, L, U, hε, h₁, h₀⟩ := hS.exists_factorisation
    refine (admitsValue_reverse_iff hΦ hG r).symm.trans ?_
    refine admitsValue_iff_of_factorisation hΦ hG hε (hB2 ε hε) ?_ (fun d => ?_) L U h₁ h₀
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hh, -⟩ := hS
      exact hh.symm
    · exact hS.endPoint_eq d

open RelativeKirby in
/-- **Tangles joined by moves have the same values.** -/
theorem admitsValue_iff_of_eqvGen (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε)
    {p q : Σ k, FramedTangleB (g + f) k} (h : Relation.EqvGen TangleMove p q) :
    AdmitsValue Φ tw bw p.2 z ↔ AdmitsValue Φ tw bw q.2 z := by
  induction h with
  | rel _ _ h => exact admitsValue_iff_of_tangleMove hΦ hG hB2 h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FiniteTypeFoundations

end
