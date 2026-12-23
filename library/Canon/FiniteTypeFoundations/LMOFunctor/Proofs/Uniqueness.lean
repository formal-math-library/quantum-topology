/-
The value of the LMO invariant does not depend on the presentation.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.MoveInvariance
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs
import Canon.Lemmas.FiniteTypeFoundations.QTangle.RescaledPresents

/-!
# Independence of the presentation

If the presentations of equivalent cobordisms are related, in one box, by the moves, then a class
of cobordisms has at most one value of the normalised invariant.

Route: values of framed tangles do not see the moves; a diagram has one matrix and one value.

## Main results

* `FiniteTypeFoundations.eq_of_eqvGen_presentations`
* `FiniteTypeFoundations.isLMOValue_unique`
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open RelativeKirby (TangleMove)

variable {g f k k' : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)} {tw bw : NonAssocWord Bool}
  {z z' : JacobiSeries ℚ (ArcIndex g f)}

/-- Rescaling the box keeps values. -/
theorem AdmitsValue.of_isRescaling {S S' : FramedTangleB (g + f) k}
    (h : AdmitsValue Φ tw bw S z) (hS : S.IsRescaling S') : AdmitsValue Φ tw bw S' z := by
  obtain ⟨D, e, hD, r⟩ := h
  exact ⟨D, e, hD.of_isRescaling hS, r⟩

/-- The matrix of a value is read on the diagram. -/
theorem IsSurgeryValue.matrix_eq (hG : IsGroupLike Φ) {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {Lk Lk' : Matrix (Fin k) (Fin k) ℤ} (h : IsSurgeryValue Φ D Lk z)
    (h' : IsSurgeryValue Φ D Lk' z') : Lk = Lk' := by
  obtain ⟨-, G, hG₁, hg, -⟩ := h
  obtain ⟨-, G', hG₂, hg', -⟩ := h'
  have hZ : (D.integralNu Φ Sum.isRight).1 0 = chordsToJacobi ℚ D.closed 1 := by
    rw [QTangleDecomposition.integralNu, completedChordsToJacobi_apply,
      LMOExamples.component_zero_withNu D Φ hG.component_zero]
  ext i j
  have e := (chordCount_eq_of_isGaussianAlong hG₁ hZ hg i j).symm.trans
    (chordCount_eq_of_isGaussianAlong hG₂ hZ hg' i j)
  have e' := mul_left_cancel₀ (by split_ifs <;> norm_num) e
  rw [Matrix.map_apply, Matrix.map_apply] at e'
  exact_mod_cast e'

/-- **Presentations related by moves give one value.** -/
theorem eq_of_eqvGen_presentations (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε)
    {T T' : BottomTopTangle g f} {S S₀ : FramedTangleB (g + f) k}
    {S' S₀' : FramedTangleB (g + f) k'} (hS : IsSurgeryOn S T)
    (hS' : IsSurgeryOn S' T') (h₀ : S.IsRescaling S₀) (h₀' : S'.IsRescaling S₀')
    (hmv : Relation.EqvGen TangleMove ⟨k, S₀⟩ ⟨k', S₀'⟩)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k')}
    (hD : D.Presents (presentationComponents g f k) S)
    (hD' : D'.Presents (presentationComponents g f k') S') (ht : D.top = tw) (hb : D.bottom = bw)
    (ht' : D'.top = tw) (hb' : D'.bottom = bw) {Lk : Matrix (Fin k) (Fin k) ℤ}
    {Lk' : Matrix (Fin k') (Fin k') ℤ} (hv : IsSurgeryValue Φ D Lk z)
    (hv' : IsSurgeryValue Φ D' Lk' z') : z = z' := by
  have h : AdmitsValue Φ tw bw S z :=
    ⟨D, _, hD, closed_of_presents hD, ht, hb,
      fun a => hS.hasStandardEnds.entryPlace_eq hD (x := Sum.inl a) rfl, Lk, hv⟩
  have h' : AdmitsValue Φ tw bw S' z :=
    ((admitsValue_iff_of_eqvGen hΦ hG hB2 hmv).mp (h.of_isRescaling h₀)).of_isRescaling h₀'.symm
  obtain ⟨L, hL⟩ := h'.of_presents hΦ hG hD' (closed_of_presents hD') ht' hb'
    fun a => hS'.hasStandardEnds.entryPlace_eq hD' (x := Sum.inl a) rfl
  obtain rfl := hL.matrix_eq hG hv'
  exact hL.eq (closed_of_presents hD') hv'

/-- **A class has at most one value**, if presentations of equivalent cobordisms are related by
the moves. -/
theorem isLMOValue_unique (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε)
    (hmoves : ∀ {g f k k' : ℕ} {M M' : Cobordism g f},
      Quot.mk Cobordism.Equivalent M = Quot.mk Cobordism.Equivalent M' →
      ∀ {T T' : BottomTopTangle g f}, T.toCobordism.IsHomologyCube →
      T'.toCobordism.IsHomologyCube → T.Presents M → T'.Presents M' →
      ∀ {S : FramedTangleB (g + f) k} {S' : FramedTangleB (g + f) k'},
      IsSurgeryOn S T → IsSurgeryOn S' T' →
      ∃ S₀ S₀', S.IsRescaling S₀ ∧ S'.IsRescaling S₀' ∧
        Relation.EqvGen TangleMove ⟨k, S₀⟩ ⟨k', S₀'⟩)
    {w v : NonAssocWord Unit} {c : CobordismClass g f} {y y' : TsA ℚ g f}
    (h : IsLMOValue Φ w v c y) (h' : IsLMOValue Φ w v c y') : y = y' := by
  obtain ⟨-, M, u, t, hM, ⟨T, hT, hc, k, S, Lk, D, hS, -, hD, htop, hbot, hv⟩, htg, rfl⟩ := h
  obtain ⟨-, M', u', t', hM', ⟨T', hT', hc', k', S', Lk', D', hS', -, hD', htop', hbot', hv'⟩, htg',
    rfl⟩ := h'
  obtain ⟨S₀, S₀', h₀, h₀', hmv⟩ := hmoves (hM.trans hM'.symm) hc hc' hT hT' hS.2 hS'.2
  obtain rfl : u = u' := Subtype.ext
    (eq_of_eqvGen_presentations hΦ hG hB2 hS.2 hS'.2 h₀ h₀' hmv hD hD' htop hbot htop' hbot' hv hv')
  obtain rfl : t = t' := Subtype.ext (htg.trans htg'.symm)
  rfl

end FiniteTypeFoundations

end
