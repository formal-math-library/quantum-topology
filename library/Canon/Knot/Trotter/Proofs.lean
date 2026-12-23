/-
Proofs for S-equivalence and Trotter's theorem.
-/
import Canon.Knot.Trotter.Statements
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertSurfaceChain
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.SEquivalence.BlanchfieldForm

/-!
# Trotter's theorem

The Seifert matrices of isotopic knots of the 3-sphere come from Seifert surfaces of two isotopic
knots of `ℝ³`, and the isotopy carries the second surface to a surface of the first knot; any two
surfaces of one knot are joined by a chain, see `Canon/Lemmas/Knot/SeifertSurfaceChain.lean`.

The forms of matrices related by a move are isometric, and an isometry makes admissible matrices
related by the moves; see `Canon/Lemmas/SEquivalence/Isometry.lean`.
-/

open scoped Manifold ContDiff
open LaurentPolynomial Metric

namespace Knot

/-- Proof of `sEquivalent_of_isSphereSeifertMatrix`.

Route: the page uses the fact without proof; in the standard proof two Seifert surfaces of a knot
become isotopic after surgeries along arcs, each of which enlarges the matrix. Here an isotopy
carries a Seifert surface of one knot to one of the other (`Knot.exists_seifertSurface_of_isotopic`,
`Knot.isSeifertMatrix_of_curves`), and any two surfaces of one knot have S-equivalent matrices
(`Knot.rel_of_isOrientedSurface`). Departure: no surgeries are used. The two surfaces are joined by
a chain of surfaces, neighbours of which meet in the knot only (`Knot.exists_surface_chain`), and
the matrices of such neighbours are S-equivalent (`Knot.rel_of_inter_eq_carrier`). -/
theorem sEquivalent_of_isSphereSeifertMatrix_proved
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : K.IsotopicB K')
    {n m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin m) (Fin m) ℤ)
    (hV : IsSphereSeifertMatrix K V) (hW : IsSphereSeifertMatrix K' W) : V.IsSEquivalent W := by
  obtain ⟨k, F, ν, hk, ⟨hF, hν, hν1, ho⟩, a, S₀, P, hsm, hb, hS₀, hP, rfl⟩ := hV
  obtain ⟨k', F', ν', hk', ⟨hF', hν', hν1', ho'⟩, a', S₀', P', hsm', hb', hS₀', hP', rfl⟩ := hW
  obtain ⟨G, μ, hG, hGS⟩ := isSeifertMatrix_of_curves hF hν hν1 ho hsm hb hS₀
  obtain ⟨G', μ', ⟨hT, hint, hedge, hμ', hμ1, hor⟩, hGS'⟩ :=
    isSeifertMatrix_of_curves hF' hν' hν1' ho' hsm' hb' hS₀'
  obtain ⟨G'', μ'', hG'', hGS''⟩ := exists_seifertSurface_of_isotopic
    (Link.isotopic_of_isotopic_toSphere_both (h.trans hk') hk) hT hint hedge hμ' hμ1 hor hGS'
  have key : S₀.IsSEquivalent S₀' := Matrix.IsSEquivalent.of_rel
    (rel_of_isOrientedSurface Matrix.isSEquivClosed_sEquivalent hG hG'' hGS hGS'')
  have hcongr : ∀ {l : ℕ} (A Q : Matrix (Fin l) (Fin l) ℤ), IsUnit Q.det →
      A.IsSEquivalent (Q.transpose * A * Q) := fun A Q hQ => Matrix.IsSEquivalent.of_rel
    (Matrix.isSEquivClosed_sEquivalent.congr A Q Q⁻¹ (Matrix.mul_nonsing_inv Q hQ)
      (Matrix.nonsing_inv_mul Q hQ))
  exact ((hcongr S₀ P hP).symm _ _).trans _ _ _ (key.trans _ _ _ (hcongr S₀' P' hP'))

end Knot

namespace Matrix

/-- Proof of `sEquivalent_iff_blanchfieldIsometric`.

Route: S-equivalent matrices have isometric forms (`Matrix.isSEquivClosed_seifertIsometry`), the
easy direction; the page deduces it from Blanchfield's formula for the pairing of a knot, which is
the definition of the form here and needs no proof. The converse, quoted there from Trotter and
Ranicki, is `Matrix.IsSEquivClosed.rel_of_hasSeifertIsometry`: the matrices are made nonsingular
(`Matrix.IsSEquivClosed.exists_det_ne_zero`), an isometry is then a rational congruence
(`Matrix.IsSEquivClosed.rel_of_hasSeifertIsometry_of_det_ne_zero`), and steps between lattices make
it integral (`Matrix.IsSEquivClosed.rel_of_rat_congruent`). Departure: this is shown for every
relation closed under congruences and enlargements (`Matrix.isSEquivClosed_sEquivalent`). -/
theorem sEquivalent_iff_blanchfieldIsometric_proved
    {n m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin m) (Fin m) ℤ)
    (hV : IsUnit (V - V.transpose).det) (hW : IsUnit (W - W.transpose).det) :
    Even n ∧
      IsUnit ((V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).map
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))).det ∧
      (∀ x x' y y' : Fin n → ℤ[T;T⁻¹],
        (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x' →
        (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y' →
          -V.blanchfieldValue x y = -V.blanchfieldValue x' y') ∧
      (V.IsSEquivalent W ↔ V.BlanchfieldIsometric W) := by
  refine ⟨?_, ?_, fun x x' y y' hx hy => ?_, ?_, ?_⟩
  · rcases Nat.even_or_odd n with h | h
    · exact h
    · refine absurd ?_ hV.ne_zero
      have h' : (V - V.transpose).det = -(V - V.transpose).det := by
        conv_lhs => rw [← det_transpose, transpose_sub, transpose_transpose, ← neg_sub, det_neg,
          Fintype.card_fin, h.neg_one_pow, neg_one_mul]
      omega
  · rw [map_form_eq_seifertForm]
    exact isUnit_det_seifertForm _ hV
  · exact congrArg Neg.neg <| (blanchfieldValue_eq_iff_sub_mem V V x y x' y').2
      (seifertFormValue_sub_mem hV ((Submodule.Quotient.eq _).1 hx)
        ((Submodule.Quotient.eq _).1 hy))
  · exact blanchfieldIsometric_of_sEquivalent hV
  · rintro ⟨φ, hφ⟩
    have h' := hasSeifertIsometry_of_linearEquiv (K := FractionRing ℤ[T;T⁻¹])
      (p := Submodule.mkQ (LinearMap.range (seifertRel V).mulVecLin))
      (q := Submodule.mkQ (LinearMap.range (seifertRel W).mulVecLin))
      (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) (Submodule.mkQ_surjective _)
      (Submodule.ker_mkQ _) (φ := φ)
      (fun x y x' y' hx hy =>
        (blanchfieldValue_eq_iff_sub_mem V W x y x' y').1 (hφ x y x' y' hx hy).symm)
    exact IsSEquivalent.of_rel
      (isSEquivClosed_sEquivalent.rel_of_hasSeifertIsometry hV hW h')

end Matrix
