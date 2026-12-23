/-
Khovanov homology of quasi-alternating and of alternating links: proofs.
-/
import Canon.Khovanov.QuasiAlternating.Statements
import Canon.Knot.Determinant.Proofs
import Canon.Lemmas.Khovanov.ReducedEuler
import Canon.Lemmas.Khovanov.Thin.Diagonals
import Canon.Lemmas.Khovanov.Thin.QuasiAlternating
import Canon.Lemmas.Knot.Signature.Link
import Canon.Lemmas.Knot.SplitDiagram
import Canon.Lemmas.Lee.ThinKnot

/-!
# Khovanov homology of quasi-alternating and of alternating links: proofs

A quasi-alternating link and a non-split alternating link are thin: their diagrams have a nonzero
determinant and bracket homology on two diagonals given by the corner signature, over every
commutative ring.  When the determinant is not zero, the signature of every Seifert matrix is minus
half the sum of the corner signature and the writhe, and the statements follow.
-/

open scoped Manifold
open Diagram Goeritz

namespace KhovanovB

universe u

section

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The signature of a link with a diagram whose sum at minus one is not zero. -/
theorem two_mul_eq_of_isSignature (hn : 0 < n) {s : ℤ} (hs : Knot.IsSignature L s) {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOf o L) (h0 : oneCircleSum P ≠ 0) :
    2 * -s = cornerSig P + P.writhe o := by
  obtain ⟨⟨r, A, hA⟩, hs⟩ := hs
  obtain rfl := hs r A hA
  have hd := norm_oneCircleSum_eq_of_isDeterminant hn hP ⟨r, A, hA, rfl⟩
  have hdet : (A + A.transpose).det ≠ 0 := fun h => by
    rw [Knot.IsDeterminant.seifertMatrixDeterminant, h, Int.natAbs_zero, Nat.cast_zero,
      norm_eq_zero] at hd
    exact h0 hd
  have := hA.signature_eq_of_isDiagramOf hn hdet hP
  unfold Knot.IsSignature.seifertMatrixSignature
  omega

/-- A link with a diagram whose sum at minus one is not zero has a signature: all its Seifert
matrices give the number read off the diagram. -/
theorem exists_isSignature (hn : 0 < n) {Q : PD} {q : Q.Orientation} (hQ : Q.IsDiagramOf q L)
    (h0 : oneCircleSum Q ≠ 0) : ∃ s, Knot.IsSignature L s := by
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
  obtain ⟨⟨L', d, hL', r, A, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, -⟩, -⟩ :=
    LinkPoly.norm_eval_jones_neg_one_eq_determinant_proved hn L.toSphere P o
      ⟨L, Knot.Link.IsotopicB.refl _, hP⟩ (Units.mk0 Complex.I Complex.I_ne_zero) Complex.I_sq
  have hA : Knot.IsSeifertMatrix L A := Knot.exists_seifertSurface_of_isotopic
    (Knot.Link.isotopic_toSphere_iff.1 hL').symm hF hint hedge hν h1 ho hon
  refine ⟨Knot.IsSignature.seifertMatrixSignature A, ⟨r, A, hA⟩, fun r' A' hA' => ?_⟩
  have key : ∀ {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ}, Knot.IsSeifertMatrix L B →
      Knot.IsSignature.seifertMatrixSignature B * 2 = -(cornerSig Q + Q.writhe q) := by
    intro k B hB
    refine hB.signature_eq_of_isDiagramOf hn (fun h => h0 ?_) hQ
    have := norm_oneCircleSum_eq_of_isDeterminant hn hQ ⟨k, B, hB, rfl⟩
    rwa [Knot.IsDeterminant.seifertMatrixDeterminant, h, Int.natAbs_zero, Nat.cast_zero,
      norm_eq_zero] at this
  have := key hA
  have := key hA'
  omega

/-- Every diagram of a non-split alternating link is thin. -/
theorem thin_of_nonSplit_alternating (R : Type u) [CommRing R] (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (halt : L.IsAlternating) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    oneCircleSum P ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings + 2 →
          Subsingleton (bracketHomology R P i j) := by
  obtain ⟨Q, q, hQ, ha⟩ := halt
  exact thin_congr R hn hQ hP
    (thin_of_isAlternating R ha (hQ.isConnected_of_not_isSplitLink hn hs))

end

/-- **Reduced Khovanov homology of a quasi-alternating link is torsion-free**, proved.

Route: the theorem of Manolescu and Ozsváth, over every commutative ring, is
`KhovanovB.thin_of_isQuasiAlternating`, by their induction: unknots are thin
(`KhovanovB.thin_of_isotopicB_unknot`), the diagrams of one link are thin together
(`KhovanovB.thin_congr`), and the exact sequence of a crossing at which the determinant is additive
passes thinness on from the two smoothings (`KhovanovB.subsingleton_bracketHomology_of_resolve`,
with the shift of the corner signature `Goeritz.cornerSig_resolve_of_norm_add`, in place of their
lemma on signatures at a crossing).  Thinness over the fields of prime order gives free reduced
homology by universal coefficients: `KhovanovB.free_reducedHomology_int`. -/
theorem free_reducedHomology_of_isQuasiAlternating_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsQuasiAlternating)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) (p : D.Edge) (i j : ℤ) :
    Module.Free ℤ (reducedHomology ℤ D o p i j) ∧
      Module.Finite ℤ (reducedHomology ℤ D o p i j) :=
  free_reducedHomology_of_thin o p (fun R _ => thin_of_isQuasiAlternating R hL hD) i j

/-- **Quasi-alternating links are thin**, proved.

Route: the source quotes the theorem of Manolescu and Ozsváth, proved here by their induction:
all diagrams are thin (`KhovanovB.thin_of_isQuasiAlternating`), by the exact sequence of the two
smoothings of a crossing (`KhovanovB.subsingleton_bracketHomology_of_resolve`) and the sum of the
determinants (`KhovanovB.thin_of_resolve`).  This puts the reduced homology on the diagonal that is
half the sum of the corner signature and the writhe
(`KhovanovB.subsingleton_reducedHomology_of_thin`).  That this is minus the signature is the
formula of Gordon and Litherland, here
`Knot.IsSeifertMatrix.signature_eq_of_isDiagramOf`.  Departure: it is not proved with their form
on a non-orientable surface, but by crossing changes: along chains of Seifert surfaces that meet
in the knot only the signature is constant (`Knot.signature_eq_of_inter_eq_carrier`), a crossing
change adds a square of rank one
(`Knot.CrossingTwist.exists_isSeifertMatrix_add_vecMulVec`), the residue modulo `4` is read off
the Jones polynomial at `-1`, and links follow from knots by smoothing
(`Knot.IsSeifertMatrix.signature_eq_of_forall_knot`).  The existence of the signature is that of a
Seifert matrix (`LinkPoly.norm_eval_jones_neg_one_eq_determinant_proved`), and all Seifert matrices
give the number read off the diagram, as the determinant is not zero. -/
theorem sub_two_mul_eq_neg_signature_of_isQuasiAlternating_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsQuasiAlternating) :
    (∃ s, Knot.IsSignature L s) ∧
      ∀ s, Knot.IsSignature L s → ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
        ∀ (p : D.Edge) (i j : ℤ), Nontrivial (reducedHomology ℤ D o p i j) → j - 2 * i = -s := by
  have hn := pos_of_isQuasiAlternating hL
  obtain ⟨P, q, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
  refine ⟨exists_isSignature hn hP (thin_of_isQuasiAlternating ℤ hL hP).1,
    fun s hs D o hD p i j hne => by_contra fun hij => ?_⟩
  obtain ⟨h0, h⟩ := thin_of_isQuasiAlternating ℤ hL hD
  exact not_nontrivial_iff_subsingleton.2 (subsingleton_reducedHomology_of_thin o p h
    (two_mul_eq_of_isSignature hn hs hD h0) i j hij) hne

/-- **The Jones polynomial and the signature determine the reduced homology of quasi-alternating
links**, proved.

Route: by the theorem of Manolescu and Ozsváth (`KhovanovB.thin_of_isQuasiAlternating`) the
reduced homology is on the diagonal fixed by the signature, Lemma 9.1 of the source
(`KhovanovB.subsingleton_reducedHomology_of_thin` and
`Knot.IsSeifertMatrix.signature_eq_of_isDiagramOf`), and free by universal coefficients
(`KhovanovB.free_reducedHomology_int`).  Its graded Euler characteristic is the Jones polynomial
(`KhovanovB.finsum_negOnePow_finrank_reducedHomology_eq_jones`), so nothing cancels and the ranks
are the coefficients up to sign (`KhovanovB.nonempty_reducedHomology_linearEquiv_of_jones_eq`).
Departure: the source reads this off its spectrum, a wedge of Moore spaces; no spectrum is used. -/
theorem nonempty_reducedHomology_addEquiv_of_isQuasiAlternating_proved {n n' : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n')
    (hL : L.IsQuasiAlternating) (hL' : L'.IsQuasiAlternating)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (D' : Diagram.PD) (o' : D'.Orientation) (hD' : D'.IsDiagramOf o' L')
    (hV : LinkPoly.jones D o = LinkPoly.jones D' o')
    (s : ℤ) (hs : Knot.IsSignature L s) (hs' : Knot.IsSignature L' s)
    (p : D.Edge) (p' : D'.Edge) (i j : ℤ) :
    Nonempty (reducedHomology ℤ D o p i j ≃+ reducedHomology ℤ D' o' p' i j) := by
  obtain ⟨h0, h⟩ := thin_of_isQuasiAlternating ℤ hL hD
  obtain ⟨h0', h'⟩ := thin_of_isQuasiAlternating ℤ hL' hD'
  obtain ⟨e⟩ := nonempty_reducedHomology_linearEquiv_of_jones_eq (D := D) (p := p) p' D.isPlanar
    D'.isPlanar o o' hV
    (subsingleton_reducedHomology_of_thin o p h
      (two_mul_eq_of_isSignature (pos_of_isQuasiAlternating hL) hs hD h0))
    (subsingleton_reducedHomology_of_thin o' p' h'
      (two_mul_eq_of_isSignature (pos_of_isQuasiAlternating hL') hs' hD' h0'))
    (free_reducedHomology_of_thin o p fun R _ => thin_of_isQuasiAlternating R hL hD)
    (free_reducedHomology_of_thin o' p' fun R _ => thin_of_isQuasiAlternating R hL' hD') i j
  exact ⟨e.toAddEquiv⟩

/-- A diagram with a component has an arc. -/
theorem nonempty_edge_of_pos {D : PD} (h : 0 < D.numComponentsB) : Nonempty D.Edge := by
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · have hl : 0 < D.loops := Nat.pos_of_ne_zero fun hl => by
      have := D.numComponents_eq_zero_iff.2 ⟨h0, hl⟩
      omega
    exact ⟨Sum.inr ⟨0, hl⟩⟩
  · exact ⟨D.edgeOf (⟨0, h0⟩, 0)⟩

/-- **Lee's theorem on alternating links**, proved.

Route: every diagram of a non-split link is connected
(`Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`) and a connected alternating diagram is
thin, by Lee's induction on the crossings (`KhovanovB.thin_of_isAlternating`).  Her use of the
signature of an alternating diagram is `Knot.IsSeifertMatrix.signature_eq_of_isDiagramOf`, as for
quasi-alternating links.  Part (b) is her argument: the Jones polynomial gives one set of
differences of the dimensions on the two diagonals, the generators of her perturbed complex,
whose degrees are given by the linking numbers, give the other
(`KhovanovB.finrank_homology_congr_of_twoDiagonals`).  For a knot both generators have degree
`0`, which gives Bar-Natan's form, and a cycle changes by a boundary wherever Khovanov's homology
vanishes, which puts their gradings on the two diagonals and gives Rasmussen's invariant
(`KhovanovB.exists_poincare_of_twoDiagonals`, `KhovanovB.rasmussenS_eq_of_twoDiagonals`). -/
theorem lee_nonSplit_alternating_proved :
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), 0 < n → ¬L.IsSplitLink →
      L.IsAlternating →
        (∃ s, Knot.IsSignature L s) ∧
          ∀ s, Knot.IsSignature L s → ∀ (D : Diagram.PD) (o : D.Orientation),
            D.IsDiagramOf o L → ∀ i j : ℤ, Nontrivial (homology ℤ D o i j) →
              j - 2 * i = -s - 1 ∨ j - 2 * i = -s + 1) ∧
      (∀ (n n' : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'), 0 < n → 0 < n' →
        ¬L.IsSplitLink → ¬L'.IsSplitLink → L.IsAlternating → L'.IsAlternating →
          ∀ (D : Diagram.PD) (o : D.Orientation) (D' : Diagram.PD) (o' : D'.Orientation),
            D.IsDiagramOf o L → D'.IsDiagramOf o' L' →
            LinkPoly.jones D o = LinkPoly.jones D' o' →
            ∀ s, Knot.IsSignature L s → Knot.IsSignature L' s →
            (∀ c : ℤ, Nat.card {S : Finset (Fin n) // ∑ a ∈ S, ∑ b ∈ Sᶜ, L.linkingNumber a b = c} =
              Nat.card {S : Finset (Fin n') // ∑ a ∈ S, ∑ b ∈ Sᶜ, L'.linkingNumber a b = c}) →
            ∀ i j : ℤ, Module.finrank ℚ (homology ℚ D o i j) =
              Module.finrank ℚ (homology ℚ D' o' i j)) ∧
      ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), K.IsAlternating →
        ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K →
          ∀ s, Knot.IsSignature K s → rasmussenS D o = -s ∧
            ∃ Q : ℤ → ℤ → ℕ, ∀ i j : ℤ, Module.finrank ℚ (homology ℚ D o i j) =
              (if i = 0 ∧ (j = -s - 1 ∨ j = -s + 1) then 1 else 0) + Q i j + Q (i - 1) (j - 4) := by
  refine ⟨fun n L hn hns halt => ⟨?_, fun s hs D o hD i j hne => ?_⟩,
    fun n n' L L' hn hn' hns hns' halt halt' D o D' o' hD hD' hV s hs hs' hlk i j => ?_,
    fun K halt D o hD s hs => ?_⟩
  · obtain ⟨P, q, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
    exact exists_isSignature hn hP (thin_of_nonSplit_alternating ℤ hn hns halt hP).1
  · obtain ⟨h0, h⟩ := thin_of_nonSplit_alternating ℤ hn hns halt hD
    by_contra hij
    rw [not_or] at hij
    exact not_nontrivial_iff_subsingleton.2 (subsingleton_homology_of_thin o h
      (two_mul_eq_of_isSignature hn hs hD h0) i j hij.1 hij.2) hne
  · obtain ⟨h0, h⟩ := thin_of_nonSplit_alternating ℚ hn hns halt hD
    obtain ⟨h0', h'⟩ := thin_of_nonSplit_alternating ℚ hn' hns' halt' hD'
    obtain ⟨E, hE, -⟩ := id hD
    obtain ⟨E', hE', -⟩ := id hD'
    obtain ⟨p⟩ := nonempty_edge_of_pos (D := D) (by rwa [hE.numComponents_eq])
    obtain ⟨p'⟩ := nonempty_edge_of_pos (D := D') (by rwa [hE'.numComponents_eq])
    exact finrank_homology_congr_of_twoDiagonals p p' D.isPlanar D'.isPlanar hD hD' hlk hV
      (subsingleton_homology_of_thin o h (two_mul_eq_of_isSignature hn hs hD h0))
      (subsingleton_homology_of_thin o' h' (two_mul_eq_of_isSignature hn' hs' hD' h0')) i j
  · have hns : ¬K.IsSplitLink := by
      rintro ⟨_, _, _, S, -, ⟨a, ha⟩, ⟨b, hb⟩, -⟩
      exact hb (Subsingleton.elim a b ▸ ha)
    obtain ⟨h0, h⟩ := thin_of_nonSplit_alternating ℚ one_pos hns halt hD
    have hd := subsingleton_homology_of_thin o h (two_mul_eq_of_isSignature one_pos hs hD h0)
    obtain ⟨E, hE, -⟩ := id hD
    obtain ⟨p⟩ := nonempty_edge_of_pos (D := D) (by rw [hE.numComponents_eq]; exact one_pos)
    exact ⟨rasmussenS_eq_of_twoDiagonals D.isPlanar hD hE.numComponents_eq hd,
      exists_poincare_of_twoDiagonals p D.isPlanar hD hE.numComponents_eq hd⟩

end KhovanovB
