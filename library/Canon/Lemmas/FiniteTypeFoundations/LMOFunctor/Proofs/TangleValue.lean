import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.Proofs.ValueUnique
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike

/-!
# The Kontsevich–LMO invariant of a tangle in a homology cube

For a group-like associator every bottom-top q-tangle in a homology cube has a value of the
Kontsevich–LMO invariant, after a change of the margins of its tubes that keeps what it presents.
A value is group-like, and its struts are half the linking matrix of the tangle. A Lagrangian
cobordism with words at its ends has exactly one unnormalised value.

## Main results

* `FiniteTypeFoundations.IsKontsevichLMOValue.isGroupLike`,
  `FiniteTypeFoundations.IsKontsevichLMOValue.sPart_eq`
* `FiniteTypeFoundations.BottomTopTangle.exists_isKontsevichLMOValue`
* `FiniteTypeFoundations.Cobordism.IsLagrangian.existsUnique_isUnnormalizedLMOValue`
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

section Values

variable {T : BottomTopTangle g f} {wt wb : NonAssocWord Bool} {z : JacobiSeries ℚ (ArcIndex g f)}

/-- **A value of the Kontsevich–LMO invariant is group-like.** -/
theorem IsKontsevichLMOValue.isGroupLike (hΦ : IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    (h : IsKontsevichLMOValue Φ T wt wb z) : JacobiSeries.IsGroupLike z := by
  obtain ⟨-, k, S, Lk, D, -, -, hD, -, -, hv⟩ := h
  exact isGroupLike_of_isSurgeryValue hΦ hG (closed_of_presents hD) hv

/-- **The struts of a value of the Kontsevich–LMO invariant** are half the linking matrix of the
tangle. -/
theorem IsKontsevichLMOValue.sPart_eq (hΦ : IsAssociator ℚ Φ) (hG : StrandChord.IsGroupLike Φ)
    (h : IsKontsevichLMOValue Φ T wt wb z) {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hL : T.IsLinkingMatrix L) :
    JacobiSeries.sPart ℚ _ z = JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (↑)) := by
  obtain ⟨hc, k, S, Lk, D, hS, hLk, hD, -, -, hv⟩ := h
  obtain ⟨U, C, hU, h1, hW⟩ := readsLinking hΦ hG T S Lk D hS.2 hLk hD
  have hsymm : Lk.IsSymm := by
    obtain ⟨-, G, -, hG, -⟩ := hv
    exact IsSymm.ext fun i j => by simpa using hG.1.apply i j
  have hdet : Lk.det ≠ 0 := fun h => hv.1 (by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl,
      ← RingHom.map_det, h, map_zero])
  refine sPart_of_isSurgeryValue hG (closed_of_presents hD) (hU.map _) hsymm (C := C.map (↑))
    (fun a b => (h1 a b).trans ?_) (hW L hc hdet hL).symm hv
  rcases a with a | a <;> rcases b with b | b <;> rfl

end Values

/-- **Every bottom-top q-tangle in a homology cube has a value of the Kontsevich–LMO invariant**,
after a change of the margins of its tubes that keeps what it presents. -/
theorem BottomTopTangle.exists_isKontsevichLMOValue (hΦ : IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ) (T : BottomTopTangle g f) (hT : T.toCobordism.IsHomologyCube)
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ z, IsKontsevichLMOValue Φ T' (bulletWord w) (bulletWord v) z := by
  obtain ⟨T', hc, hP, k, S, Lk, hS, hLk, hsymm, hdet⟩ := exists_straightPresentation T hT
  have hS := hS.isSurgeryPresentation
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hS w v hw hv
  obtain ⟨U, C, hU, h1, -⟩ := readsLinking hΦ hG T' S Lk D hS hLk hD
  have hZ := D.isComulSquare_withNu hG.component_zero hG.comul_component
    fun x => D.numMinima x + if Sum.isRight x then 1 else 0
  have hdet' : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0 := by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  refine ⟨T', hc, hP, _, hc ▸ hT, k, S, Lk, D, ⟨hc ▸ hT, hS⟩, hLk, hD, ht, hb, hdet', _,
    isSymmetrizedLift_canonicalLift _ _,
    isGaussianAlong_link hZ (hU.map ((↑) : ℤ → ℚ)) hsymm D.closed
      (C := C.map (↑)) (fun a b => (h1 a b).trans ?_), rfl⟩
  rcases a with a | a <;> rcases b with b | b <;> rfl

/-- **A Lagrangian cobordism with words at its ends has exactly one unnormalised value.** -/
theorem Cobordism.IsLagrangian.existsUnique_isUnnormalizedLMOValue (hΦ : IsAssociator ℚ Φ)
    (hG : StrandChord.IsGroupLike Φ) {M : Cobordism g f} (hM : M.IsLagrangian)
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f) :
    ∃! z, IsUnnormalizedLMOValue Φ w v M z := by
  obtain ⟨T, hc, hT⟩ := hM.exists_presents_isHomologyCube
  obtain ⟨T', -, hP, z, hz⟩ := T.exists_isKontsevichLMOValue hΦ hG hc hw hv
  exact ⟨z, ⟨T', hP M hT, hz⟩, fun _ h => h.unique hΦ hG ⟨T', hP M hT, hz⟩⟩

end FiniteTypeFoundations

end
