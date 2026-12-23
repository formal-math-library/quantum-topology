import Canon.Lemmas.GeometricCanonicalBasis.FrameComparison
import Canon.Lemmas.GeometricCanonicalBasis.FrameExistence
import Canon.Lemmas.GeometricCanonicalBasis.LusztigPoint
import Canon.FurtherNotions.GeometricCanonicalBasis.Statements

/-!
# The two definitions of Lusztig's canonical basis: proof
-/

universe u v

open QuantumGroup LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

open Classical in
/-- **Lusztig's theorem on the canonical basis**, `geometricBasis_eq_canonicalBasis`.

Route: Lusztig's proof (1991, completed by Grojnowski and Lusztig in 1993) is replaced as follows. A
frame (`IsFrame`) is a family of complexes `M b`, one for each member `b` of the canonical basis of
`f` of weight `d`, of which the complexes `L_ν` are direct sums up to shifts, as the products of
divided powers are sums of the `b`. What the published proof cites:
* the decomposition theorem for the `L_ν`: departure, neither it nor weights are used. For a quiver
  without oriented cycles there are frames (`exists_isFrame_of_lt`) because the algebra of Khovanov,
  Lauda and Rouquier acts on the `L_ν` of complete flags (`exists_isQuiverAction_wordComplex`) and
  its indecomposable projective modules have the canonical basis as their classes
  (`FurtherTheorems.CanonicalBasis.exists_ringEquiv_of_quiver`, from the positivity theorem
  `KLRAlgebra.hasPositiveFrame_orientedDatum`);
* the Fourier–Deligne transform, for a change of the orientation: `exists_isFrame_piecewise`, with
  a transform that needs no character of the additive group;
* the laws of the induction: `inductionLaws`, and `nonempty_flagComplex_single_iso` for the divided
  powers; departure, the product of `K` is associative because that of `f` is
  (`basisEquiv_mul_of_isFrame`), and no restriction functor is used;
* the inner products of the classes of simple perverse sheaves: the morphisms between the `L_ν` are
  counted by cells (`finrank_hom_flagComplex`), which gives Lusztig's form and hence the morphisms
  between the `M b` (`hom_of_finrank_eq_natCard_flagCells`);
* the induction over the vertices that are sinks: `IsFrame.isStout_of_sink`; departure, that the
  `M b` are simple perverse sheaves is proved with stout complexes (`AdicComplex.IsStout`) and not
  with the perverse t-structure;
* the images of the canonical basis in `V(lam)`: these are `IntegrableModule.canonicalBasis` by
  definition. -/
theorem geometricBasis_eq_canonicalBasis_proved {I Ω : Type u} [Finite I] [Finite Ω]
    (out inn : Ω → I) (hloop : ∀ h, out h ≠ inn h) (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ (K : AlgCat.{u + 2} ℤ[T;T⁻¹]) (e : LusztigModule out inn k ℓ ≃ₗ[ℤ[T;T⁻¹]] K),
      (∀ (t w : I → ℕ) (A : AdicComplex ℓ (repSpace out inn k t))
        (B : AdicComplex ℓ (repSpace out inn k w)) (hA : lusztigCategory out inn k ℓ t A)
        (hB : lusztigCategory out inn k ℓ w B),
        (∃ C, A.IsInduced B C) ∧ ∀ C, A.IsInduced B C →
          ∃ hC : lusztigCategory out inn k ℓ (t + w) C,
            e (LusztigModule.of A hA) * e (LusztigModule.of B hB) = e (LusztigModule.of C hC)) ∧
      let C := graphCartanDatum out inn hloop
      let IsLusztigIso (Φ : LusztigAlgebraB.integralForm C ≃+* K) : Prop :=
        (∀ x y : LusztigAlgebraB.integralForm C, x.1 = (RatFunc.X : RatFunc ℚ) • y.1 →
          (T 1 : ℤ[T;T⁻¹]) • Φ x = Φ y) ∧
        ∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm C),
          x.1 = dividedPowerB (.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta C i) n →
              ∃ h, Φ x = e (LusztigModule.of (d := Pi.single i n) (AdicComplex.constant ℓ _) h)
      (∃! Φ, IsLusztigIso Φ) ∧ ∀ Φ, IsLusztigIso Φ →
        let B : Set (LusztigAlgebraB C) := (↑) '' (Φ ⁻¹' {x | ∃ (d : I → ℕ)
          (P : AdicComplex ℓ (repSpace out inn k d)) (hP : lusztigCategory out inn k ℓ d P),
            lusztigSheaves out inn k ℓ d P ∧ x = e (LusztigModule.of P hP)})
        B = LusztigAlgebraB.canonicalBasis C ∧
        ∀ (P : Type v) [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam),
          {x | x ≠ 0 ∧ ∃ b ∈ B, x = b • IntegrableModule.vector W lam hlam} =
            IntegrableModule.canonicalBasis W lam hlam := by
  choose M hM using fun d => exists_isFrame (k := k) hℓ hloop rfl d
  exact geometricBasis_eq_canonicalBasis_of_isFrame hloop hM
    (fun d b => ((hM d).isStout hℓ hloop rfl b).isSimplePerverse) (inductionLaws hℓ hloop)
    (nonempty_flagComplex_single_iso hloop)

end ComparisonTheorems.GeometricCanonicalBasis
