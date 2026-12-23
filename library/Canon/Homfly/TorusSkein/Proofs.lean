/-
The torus skein algebra is a specialised elliptic Hall algebra: the proof.
-/
import Canon.Homfly.TorusSkein.Proofs.Equivariance
import Canon.Homfly.TorusSkein.Statements
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.ClosureMap
import Canon.Lemmas.SkeinStructure.Independence.CoreClosure
import Canon.Lemmas.SkeinStructure.Independence.FractionField
import Canon.Lemmas.SkeinStructure.Independence.SchurEmbedding
import Canon.Lemmas.SkeinStructure.Parameters
import Canon.Lemmas.SkeinStructure.Spanning.TorusGeneration
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations
import Canon.Lemmas.SkeinStructure.TorusSkein.DiagonalIso
import Canon.Lemmas.StatementNotions.TorusGrading

/-!
# The torus skein algebra is a specialised elliptic Hall algebra

The two results of Morton and Samuelson on the skein algebra of the thickened torus over `ℚ(s, v)`.

## Main results

* `Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved`: the isomorphism and the relations.
* `Homfly.TorusAlgebra.exists_algEquiv_slAction_proved`: its inverse commutes with `SL₂(ℤ)` and
  respects the gradings by `ℤ²`.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open SkeinStructure in
/-- The theorem of Morton and Samuelson on the skein algebra of the torus over `ℚ(s, v)`.

Route: the basic commutators of the `P_x` and their extension to all pairs are
`SkeinStructure.TorusLoops.exists_bracketFamily_torus`, which rests on
`SkeinStructure.commute_slopePowerSum`, `SkeinStructure.SlopeRelations.slope_bracket_neg_one`,
`SkeinStructure.SlopeRelations.slope_bracket_doubled` and
`SkeinStructure.SatisfiesBracket.of_basic`; only the case `k = 2` of `[P_(1,0), P_(0,k)]` is used,
and no orientation-reversing symmetry: Morton's formula for a decorated meridian passing a strand is
not needed, and Aiston's sum for `P_k`, the definition here, enters by
`SkeinStructure.SlopeRelations.smul_sum_map_closure_crossingWord`.  Przytycki's basis is not cited:
the `P_x` generate by `SkeinStructure.Spanning.adjoin_isSlopePowerSum_eq_top` (resolution of
diagrams), and their ordered products are independent by
`SkeinStructure.linearIndependent_slopePowerSum_of_closureMap` (action on the skein of the solid
torus).  The `w_x` of the specialised Hall algebra satisfy the same brackets by
`EllipticHall.DiagonalAlgebra.w_mul_w_sub`, an induction on the determinant without the action of
`SL₂(ℤ)` on the Hall algebra.  The comparison with that algebra, whose basis theorem is likewise not
cited, is `EllipticHall.DiagonalAlgebra.exists_algEquiv` (straightening), used through
`SkeinStructure.exists_algEquiv_diagonalAlgebra_of_family`. -/
theorem exists_algEquiv_diagonalAlgebra_proved {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃ Φ : TorusAlgebra v s ≃ₐ[K] EllipticHall.DiagonalAlgebra s,
      ∀ (x : ℤ × ℤ) (hx : x ≠ 0), (∃ P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P → Φ P = EllipticHall.DiagonalAlgebra.w s ⟨x, hx⟩) ∧
    ∀ (x y : ℤ × ℤ) (P Q : TorusAlgebra v s), IsSlopePowerSum v s x P →
      IsSlopePowerSum v s y Q →
        (x + y = 0 → P * Q = Q * P) ∧
        ∀ S : TorusAlgebra v s, IsSlopePowerSum v s (x + y) S →
          P * Q - Q * P =
            (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
              ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • S := by
  have := charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  obtain ⟨W, h0, hWP, huniq, hW⟩ := TorusLoops.exists_bracketFamily_torus (v := v) hs'
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨hst, k, hsk, hvk⟩ := exists_subfield_transcendental_parameters hs hv
  obtain ⟨L, hL⟩ := BandBridge.exists_annulusMap (v := v) (s := s) (sub_ne_zero.2 fun h => by
    refine hs' 2 two_ne_zero (Units.ext ?_)
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one, sq]
    nth_rw 1 [h]
    simp)
  obtain ⟨ι, hι, -, hschur⟩ := exists_schurEmbedding τ hτ htr hblock L hL hst hsk hvk
  have hgen : Algebra.adjoin K (Set.range W) = ⊤ :=
    top_unique ((Spanning.adjoin_isSlopePowerSum_eq_top v s τ hτ htr hblock
      (fun n h => by_contra fun hn => hs' n hn h)).ge.trans
        (Algebra.adjoin_mono fun P ⟨x, hP⟩ => ⟨x, (huniq x P hP).symm⟩))
  have : Std.Antisymm fun a b : ℤ × ℤ => toLex a ≤ toLex b :=
    ⟨fun a b h h' => toLex.injective (le_antisymm h h')⟩
  obtain ⟨⟨Φ, hΦ⟩, hbracket⟩ := exists_algEquiv_diagonalAlgebra_of_family hs' W h0 huniq hW hgen
    (linearIndependent_slopePowerSum_of_closureMap hs' τ hτ hι
      (map_complete_one_eq_core τ hτ hschur) hschur huniq hW _)
  exact ⟨⟨Φ, fun x hx => ⟨⟨W x, hWP x hx⟩, hΦ x hx⟩⟩, hbracket⟩

open Matrix in
/-- The isomorphism of Morton and Samuelson commutes with `SL₂(ℤ)` and respects the gradings.

Route: the isomorphism is `exists_algEquiv_diagonalAlgebra_proved`; as in the source the group
permutes the normalised generators, which is `SkeinStructure.exists_equivariant_algEquiv` with
`SkeinStructure.existsUnique_isSlopePowerSum` and `SkeinStructure.isSlopePowerSum_map`, the action
on the Hall algebra being `EllipticHall.DiagonalAlgebra.slAction`.  That it is graded is
`StatementNotions.TorusGrading.map_gradedPiece_eq`: `P_x` has the homology class `x`, and links of
different classes are independent. -/
theorem exists_algEquiv_slAction_proved {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    ∃ Φ : EllipticHall.DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), ∃ (c : K) (P : TorusAlgebra v s), c ≠ 0 ∧
        IsSlopePowerSum v s x P ∧ Φ (EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = c • P) ∧
      (∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (e : EllipticHall.DiagonalAlgebra s),
        Φ (EllipticHall.DiagonalAlgebra.slAction s γ e) = mappingClassMap _ _ _ γ (Φ e)) ∧
      ∀ n : ℤ × ℤ, (EllipticHall.DiagonalAlgebra.gradedPiece s n).map Φ.toLinearMap =
        gradedPiece v s n := by
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨Φ, hu, hγ⟩ := SkeinStructure.exists_equivariant_algEquiv v s hs' _
    (fun _ hd => SkeinStructure.normalisation_ne_zero hs hd)
    ((exists_algEquiv_diagonalAlgebra_proved s v hs hv).1.imp fun _ h x hx => (h x hx).2)
  have key : ∀ (x : ℤ × ℤ) (hx : x ≠ 0), ∃ (c : K) (P : TorusAlgebra v s), c ≠ 0 ∧
      IsSlopePowerSum v s x P ∧ Φ (EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = c • P := by
    intro x hx
    obtain ⟨c, hc, h⟩ := hu x hx
    obtain ⟨P, hP, -⟩ := SkeinStructure.existsUnique_isSlopePowerSum v s hx fun j hj _ =>
      SkeinStructure.pow_two_mul_ne_one hs' j hj
    exact ⟨c, P, hc, hP, h P hP⟩
  exact ⟨Φ, key, hγ, StatementNotions.TorusGrading.map_gradedPiece_eq Φ fun x hx =>
    (key x hx).imp fun _ ⟨P, _, h⟩ => ⟨P, h⟩⟩

end Homfly.TorusAlgebra
