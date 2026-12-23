/-
Kerler–Lyubashenko functors of factorizable ribbon categories: boundary and signature.
-/
import Canon.Kirby.KerlerLyubashenko.Factorizable.Statements
import Canon.Kirby.KerlerLyubashenko.Proofs.Existence
import Canon.Kirby.KerlerLyubashenko.Proofs.Invariance
import Canon.Lemmas.Checks.KerlerLyubashenko.Proofs.TradeAxiom
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Functor
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence
import Canon.Lemmas.TensorCat.LyubashenkoEndFactorizing

/-!
# Kerler–Lyubashenko functors of factorizable categories: boundary and signature

The proof of `Kirby.kerlerLyubashenko_map_eq_of_boundary_of_signature`: the functor of a factorizing
pair sees the front boundary and the signature only, and that of any other pair up to powers of a
scalar.  The factorisations are in `Canon.Kirby.KerlerLyubashenko.Factorizable.Proofs.Signed`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Kirby

/-- For a factorizable category the functor of a factorizing pair, and of no other pair, sees the
front boundary and the signature only.

Route: the front boundary functor respects the standard braiding of relative cobordisms
(`StatementNotions.exists_equivalence_relativeCobordismCat`), and two 2-handlebodies have the same
front boundary just when their Kirby tangles are front boundary equivalent
(`Kirby.boundaryFunctor_map_eq_iff`).  The end exists in a finite category
(`CategoryTheory.RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian`).  With trivial Müger
centre its copairing is nondegenerate, so an integral has a multiple in a factorizing pair
(`CategoryTheory.RibbonCategory.LyubashenkoEnd.exists_isFactorizingPair`).  The functor exists by
contracting diagrams on the coend (`Kirby.exists_kerlerLyubashenko_of_isTwoSidedIntegral`).  Trades
and 2-deformations relate 2-handlebodies with the same front boundary and the same signature
(`Kirby.functor_map_rel_of_signedBoundary`), and a trade changes the values of the functor by the
square of the factor that takes the integral into a factorizing pair
(`Kirby.IsKerlerLyubashenko.exists_map_eq_zpow_smul`).  Invariance under one trade is axiom `(f)`
(`Checks.KerlerLyubashenko.isFactorizingPair_iff_boundary_signature`). -/
theorem kerlerLyubashenko_map_eq_of_boundary_of_signature_proved
    (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] (hC : IsUnimodularCategory k C)
    (hF : TensorCat.HasTrivialMugerCenter C) :
    (∃ (_ : BraidedCategory StatementNotions.RelativeCobordismCat)
      (Φ : CobordismCat ⥤ StatementNotions.RelativeCobordismCat) (_ : Φ.Braided),
      Φ.IsEquivalence ∧ StatementNotions.IsFrontBoundary (boundaryFunctor.toFunctor ⋙ Φ) ∧
        ∀ s t : ℕ, FurtherTheory.IsCobordismBraiding s t
          (β_ (StatementNotions.RelativeCobordismCat.of s)
            (StatementNotions.RelativeCobordismCat.of t)).hom) ∧
    Nonempty (RibbonCategory.LyubashenkoEnd C) ∧
    ∀ E : RibbonCategory.LyubashenkoEnd C,
      (∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          E.IsFactorizingPair l L) ∧
      (∀ l : E.obj ⟶ 𝟙_ C, E.IsTwoSidedIntegral l → l ≠ 0 →
        ∃ L : 𝟙_ C ⟶ E.obj, E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          ∃ a : k, a ≠ 0 ∧ E.IsFactorizingPair (a • l) (a⁻¹ • L)) ∧
      ∀ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l → E.IsTwoSidedCointegral L → L ≫ l = 𝟙 (𝟙_ C) →
          (∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L) ∧
          ∀ (J : HandlebodyCat ⥤ C) [J.Braided], IsKerlerLyubashenko J E l L →
            (∀ a : k, a ≠ 0 → E.IsFactorizingPair (a • l) (a⁻¹ • L) →
              ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
                boundaryFunctor.map W = boundaryFunctor.map W' →
                  HandlebodyCat.signature W = HandlebodyCat.signature W' →
                    ∃ n : ℤ, J.map W = (a ^ 2) ^ n • J.map W') ∧
            (E.IsFactorizingPair l L ↔ ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
              boundaryFunctor.map W = boundaryFunctor.map W' →
                HandlebodyCat.signature W = HandlebodyCat.signature W' → J.map W = J.map W') :=
  ⟨StatementNotions.exists_equivalence_relativeCobordismCat,
    RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian k C, fun E =>
    ⟨(E.exists_isFactorizingPair k hC hF).1, fun l hl hl0 => by
      obtain ⟨a, L, hL, hLl, hf⟩ := (E.exists_isFactorizingPair k hC hF).2 l hl hl0
      have ha : a ≠ 0 := fun h =>
        id_nonzero (𝟙_ C) (by rw [← hLl, h, zero_smul, Limits.comp_zero])
      refine ⟨a • L, ⟨?_, ?_⟩, by rw [Linear.smul_comp, ← Linear.comp_smul, hLl], a, ha,
        by rwa [inv_smul_smul₀ ha]⟩
      · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hL.1]
      · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hL.2],
    fun _ _ hl hL hLl => ⟨exists_kerlerLyubashenko_of_isTwoSidedIntegral k hl hL hLl,
      fun _ _ hJ => ⟨fun _ ha hf _ _ _ _ hb hs => hJ.exists_map_eq_zpow_smul ha hf hb hs,
        Checks.KerlerLyubashenko.isFactorizingPair_iff_boundary_signature k hJ⟩⟩⟩⟩

end Kirby
