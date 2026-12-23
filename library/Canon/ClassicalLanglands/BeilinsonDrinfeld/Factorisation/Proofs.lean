import Canon.ClassicalLanglands.BeilinsonDrinfeld.Factorisation.Statements
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveChartFamily
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Factor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.IndProjective
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel

/-!
# Proof that Beilinson–Drinfeld Grassmannians factorise

The statement is in `Canon.ClassicalLanglands.BeilinsonDrinfeld.Factorisation.Statements`.  A curve
has finitely many affine pieces with coordinates whose charts cover its powers, and a reductive
group has a matrix model with an invariant integral.  So a trivialised torsor is an admissible
lattice in each chart, and the bounded ones are closed in relative Grassmannians.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.BeilinsonDrinfeld

set_option linter.auxLemma false in
/-- A proof of `indProjective_and_factorisation`.

Route: Zhu, Theorem 3.1.3 reduces to `GLₙ` by Propositions 1.2.5 and 1.2.6; here the matrix model
`HopfAlgebra.IsReductive.nonempty_matrixModel` makes torsors the admissible lattices of a frame
(`Chart.existsUnique_lattice_eq`) and its integral makes admissibility closed
(`Chart.exists_ideal_coords`).  The quotient description of Lemma 1.1.5 is
`Chart.finite_projective_quotient_coords`.  Departure: no Quot scheme is used; twist functions on
the pieces of `exists_curveChartFamily` put each bounded part in a Grassmannian over `X^I`
(`isIndProjectiveOnAlgebras_proj`).  Theorem 3.2.1 is `BeilinsonDrinfeldGrassmannian.isPullback_diagonal`,
`existsUnique_isFactorisation` and `isFactorisation_diagonal`, by gluing torsors as in
Proposition 3.1.13.

The surjectivity proof inside the type is written as the statement generates it, so that the two
types are the same term. -/
theorem indProjective_and_factorisation_proved
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [ConnectedSpace X.left]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) :
    let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
    (∀ (I : Type u) [Finite I] [Nonempty I],
      IsIndProjectiveOnAlgebras (proj X G I) ∧ unit X G I ≫ proj X G I = 𝟙 _) ∧
    (∀ (I J : Type u) [Finite I] [Nonempty I] [Finite J] (φ : J → I) (hφ : Function.Surjective φ),
      IsPullback (proj X G I) (diagonal X G I hφ)
          (Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X φ))
            uliftFunctor.{u + 1})
          (proj X G J) ∧
        unit X G I ≫ diagonal X G I hφ =
          Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X φ))
            uliftFunctor.{u + 1} ≫ unit X G J ∧
        (∃! c : separatedGrassmannian X G φ ≅ blockProduct X G φ, IsFactorisation c) ∧
        ∀ c : separatedGrassmannian X G φ ≅ blockProduct X G φ, IsFactorisation c →
          ∀ (R : CommAlgCat.{u} (CommRingCat.of k))
            (x : ((algSpec (CommRingCat.of k)).rightOp.obj R).unop ⟶ power X J)
            (hx : IsBlockSeparated φ x) (i : I),
            (c.hom.app R ⟨(unit X G J).app R ⟨x⟩, hx⟩).1 i =
              (unit X G {j // φ j = i}).app R ⟨x ≫ powerMap X Subtype.val⟩) ∧
    ∀ (I J K : Type u) [Finite I] [Nonempty I] [Finite J] [Finite K] (φ : J → I) (ψ : K → J)
      (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ),
      diagonal X G I hφ ≫ diagonal X G J hψ = diagonal X G I (hφ.comp hψ) ∧
        ∀ (c : separatedGrassmannian X G φ ≅ blockProduct X G φ)
          (c' : separatedGrassmannian X G (φ ∘ ψ) ≅ blockProduct X G (φ ∘ ψ)),
          IsFactorisation c → IsFactorisation c' →
          ∀ (R : CommAlgCat.{u} (CommRingCat.of k))
            (a : (separatedGrassmannian X G φ).obj R),
            ∃ h : IsBlockSeparated (φ ∘ ψ) ((diagonal X G J hψ).app R a.1).x,
            ∀ i : I, (c'.hom.app R ⟨(diagonal X G J hψ).app R a.1, h⟩).1 i =
              (diagonal X G {j // φ j = i}
                  (show Function.Surjective (Subtype.map ψ (fun _ hl => hl) :
                      {l // (φ ∘ ψ) l = i} → {j // φ j = i}) from
                    fun b => indProjective_and_factorisation.match_1 I J φ i
                      (fun b => ∃ a, (Subtype.map ψ (fun _ hl => hl) :
                        {l // (φ ∘ ψ) l = i} → {j // φ j = i}) a = b) b
                      fun j hj => by obtain ⟨l, rfl⟩ := hψ j; exact ⟨⟨l, hj⟩, rfl⟩)).app R
                ((c.hom.app R a).1 i) := by
  intro G
  have : IsAffine G.left := inferInstanceAs (IsAffine (Spec (.of H)))
  obtain ⟨𝔐⟩ := hG.nonempty_matrixModel
  refine ⟨fun I _ _ => ⟨?_, BeilinsonDrinfeldGrassmannian.unit_comp_proj X G⟩,
    fun I J _ _ _ φ h => ⟨BeilinsonDrinfeldGrassmannian.isPullback_diagonal X G h,
      BeilinsonDrinfeldGrassmannian.unit_comp_diagonal X G h,
      BeilinsonDrinfeldGrassmannian.existsUnique_isFactorisation X G φ,
      fun c hc R x hx i => BeilinsonDrinfeldGrassmannian.isFactorisation_unit X G hc R x hx i⟩,
    fun I J K _ _ _ _ φ ψ h₁ h₂ => ⟨BeilinsonDrinfeldGrassmannian.diagonal_comp_diagonal X G h₁ h₂,
      fun c c' hc hc' R a =>
        BeilinsonDrinfeldGrassmannian.isFactorisation_diagonal X G h₂ hc hc' R a⟩⟩
  obtain ⟨𝒲, htwist, h𝒲⟩ := exists_curveChartFamily (X := X) I
  exact isIndProjectiveOnAlgebras_proj h𝒲 𝔐 htwist

end AlgebraicGeometry.BeilinsonDrinfeld
