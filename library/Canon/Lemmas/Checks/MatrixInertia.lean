import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Kirby.LinkingMatrixInvariant

/-!
# Inertia of linking matrices and signature of symmetric forms

The numbers `σ₊` and `σ₋` of positive and of negative eigenvalues of the linking matrix serve to
normalise invariants of framed links, so that the quotient `I(L) / (I(U₊) ^ σ₊ * I(U₋) ^ σ₋)`
depends on the surgered manifold alone.  This file proves that the library's `Matrix.posInertia`
and `Matrix.negInertia` do this, and that `Matrix.signature` is the signature of a symmetric form.

* `inertia_of_isSplitUnknot`: a split unknot of framing `1` raises `σ₊` by one and keeps `σ₋`, a
  split unknot of framing `-1` raises `σ₋` by one and keeps `σ₊`.
* `div_eq_div_of_equivalent`: the normalised quotient is an invariant of Kirby equivalence.
* `signature_eq_card_sub_card`: over the real numbers a symmetric form becomes diagonal, and the
  signature is the difference of the numbers of positive and of negative diagonal entries.
-/

open scoped Manifold Matrix
open Metric

namespace Checks.MatrixInertia

section Kirby

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Let the framed link `L'` be the framed link `L` with one more component `k`, unknotted and
unlinked from the others.  If its framing is `1`, then the linking matrix of `L'` has one more
positive eigenvalue than that of `L` and as many negative ones; if its framing is `-1`, then it
has one more negative eigenvalue and as many positive ones. -/
theorem inertia_of_isSplitUnknot (k : Fin n) (ι : Fin m ↪ Fin n) (hι : Set.range ι = {k}ᶜ)
    (hL : L'.toLink.sublink ι = L.toLink) (hf : ∀ i, L'.framing (ι i) = L.framing i)
    (hk : Kirby.IsSplitUnknot L'.toLink k) :
    (L'.framing k = 1 →
      ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia =
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia + 1 ∧
        ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) ∧
    (L'.framing k = -1 →
      ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia =
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia ∧
        ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia + 1) := by
  obtain ⟨d, hd, -, -, hb, hmiss⟩ := hk
  obtain ⟨e, he⟩ := Knot.Link.exists_submatrix_linkingMatrix_eq_fromBlocks L.toLink L'.toLink
    L.framing L'.framing k ι hι hL hf fun j hj => by
      rw [Knot.Link.sphereLinkingNumber_symm]
      exact L'.toLink.sphereLinkingNumber_eq_zero_of_disc j k hd hb
        fun w hw ⟨t, ht⟩ => hmiss j hj t ⟨w, hw, ht.symm⟩
  have hB : ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).submatrix e e =
      Matrix.fromBlocks ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)) 0 0
        (Matrix.diagonal fun _ : Unit => ((L'.framing k : ℤ) : ℝ)) := by
    rw [Matrix.submatrix_map, he, Matrix.fromBlocks_map]
    congr 1
    · ext i j
      simp
    · ext i j
      simp
  have hp := Matrix.posInertia_submatrix_equiv e
    ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ))
  have hn := Matrix.negInertia_submatrix_equiv e
    ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ))
  rw [hB, Matrix.posInertia_fromBlocks_zero, Matrix.posInertia_diagonal] at hp
  rw [hB, Matrix.negInertia_fromBlocks_zero, Matrix.negInertia_diagonal] at hn
  rw [← hp, ← hn, Fintype.card_subtype, Fintype.card_subtype]
  constructor <;> intro h <;> rw [h] <;> simp

/-- Let `I` be an invariant of framed links in the 3-sphere with values in a field that does not
change under handle slides, and let a split unknot of framing `ε = ±1` multiply it by `u ε`, a
nonzero element.  Then the quotient `I(L) / (u 1 ^ σ₊ * u (-1) ^ σ₋)`, where `σ₊` and `σ₋` are the
numbers of positive and of negative eigenvalues of the linking matrix of `L`, is invariant under
Kirby moves. -/
theorem div_eq_div_of_equivalent {K : Type*} [Field K]
    (I : ∀ n, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → K)
    (u : ℤ → K) (hu : u 1 ≠ 0) (hu' : u (-1) ≠ 0)
    (hiso : ∀ (m n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      L.IsotopicB L' ∨ Kirby.IsHandleSlide L L' → I m L = I n L')
    (hsplit : ∀ (m n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (k : Fin n) (ι : Fin m ↪ Fin n), Set.range ι = {k}ᶜ → L'.toLink.sublink ι = L.toLink →
      (∀ i, L'.framing (ι i) = L.framing i) → L'.framing k = 1 ∨ L'.framing k = -1 →
      Kirby.IsSplitUnknot L'.toLink k → I n L' = I m L * u (L'.framing k))
    (h : Kirby.Equivalent L L') :
    I m L / (u 1 ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        u (-1) ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) =
      I n L' / (u 1 ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        u (-1) ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  have hblow : ∀ (m n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsBlowUp L L' →
      I m L / (u 1 ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
          u (-1) ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) =
        I n L' / (u 1 ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia *
          u (-1) ^
            ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
    rintro m n L L' ⟨k, ι, hι, hL, hf, hfr, hk⟩
    have h0 := hsplit m n L L' k ι hι hL hf hfr hk
    obtain ⟨hpos, hneg⟩ := inertia_of_isSplitUnknot k ι hι hL hf hk
    rcases hfr with hfr | hfr
    · obtain ⟨h1, h2⟩ := hpos hfr
      rw [h0, h1, h2, hfr, pow_succ]
      field_simp
    · obtain ⟨h1, h2⟩ := hneg hfr
      rw [h0, h1, h2, hfr, pow_succ]
      field_simp
  suffices key : ∀ a b : Σ k, Knot.IntFramedLink (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Relation.EqvGen (fun a b => a.2.IsotopicB b.2 ∨ Kirby.IsMove a.2 b.2) a b →
        I a.1 a.2 / (u 1 ^
            ((a.2.toLink.linkingMatrix a.2.framing).map (Int.cast : ℤ → ℝ)).posInertia *
          u (-1) ^ ((a.2.toLink.linkingMatrix a.2.framing).map (Int.cast : ℤ → ℝ)).negInertia) =
        I b.1 b.2 / (u 1 ^
            ((b.2.toLink.linkingMatrix b.2.framing).map (Int.cast : ℤ → ℝ)).posInertia *
          u (-1) ^ ((b.2.toLink.linkingMatrix b.2.framing).map (Int.cast : ℤ → ℝ)).negInertia)
    from key _ _ h
  intro a b hab
  induction hab with
  | rel a b hab =>
    rcases hab with h | (h | h) | h
    · rw [hiso _ _ a.2 b.2 (Or.inl h), h.posInertia_linkingMatrix_eq,
        h.negInertia_linkingMatrix_eq]
    · exact hblow _ _ _ _ h
    · exact (hblow _ _ _ _ h).symm
    · rw [hiso _ _ a.2 b.2 (Or.inr h), h.posInertia_linkingMatrix_eq,
        h.negInertia_linkingMatrix_eq]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end Kirby

section SymmetricForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sylvester's law of inertia for the signature.**  A symmetric real matrix becomes diagonal
over some real basis, and in every such basis its signature is obtained by subtracting the number
of negative diagonal entries from the number of positive ones. -/
theorem signature_eq_card_sub_card {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), IsUnit P.det ∧ Pᵀ * Q * P = Matrix.diagonal d) ∧
      ∀ (P : Matrix ι ι ℝ) (d : ι → ℝ), IsUnit P.det → Pᵀ * Q * P = Matrix.diagonal d →
        Q.signature = (Fintype.card {i // 0 < d i} : ℤ) - Fintype.card {i // d i < 0} := by
  have hH : Q.IsHermitian := by
    ext i j
    simp [hQ.apply]
  refine ⟨?_, fun P d hP h => ?_⟩
  · set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
    have hUU : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hs : Q = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rfl
    refine ⟨U, hH.eigenvalues, IsUnit.of_mul_eq_one (Uᵀ).det ?_, ?_⟩
    · rw [mul_comm, ← Matrix.det_mul, hUU, Matrix.det_one]
    · conv_lhs => rw [hs]
      simp only [← Matrix.mul_assoc]
      rw [hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  · rw [← hH.signature_congr P hP, h, Matrix.signature, Matrix.posInertia_diagonal,
      Matrix.negInertia_diagonal]

end SymmetricForm

end Checks.MatrixInertia
