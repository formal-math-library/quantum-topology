import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.GammaSpan
import Canon.Lemmas.HigherCat.AlgGammaUnique

/-!
# The Γ-object of composite algebras and the Morita diagram of the grids

For a good symmetric monoidal infinity-category every `Γ`-object of composite algebras and the
diagram of spaces of composite algebras in the grids of its rectification are joined by levelwise
weak equivalences.

## Main results

* `HigherBord.exists_toGammaSpace_moritaGamma_span`, `HigherBord.eqvGen_toGammaSpace_moritaGamma`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open HigherCat.Bridge (fromCanonGamma toGammaSpace)
open scoped SSet.modelCategoryQuillen

namespace HigherBord

open InfinityCat.Rectification

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The `Γ`-object of composite algebras of a good symmetric monoidal infinity-category is joined
to the Morita diagram of its rectification by a span of levelwise weak equivalences between
diagrams of Kan complexes. -/
theorem exists_toGammaSpace_moritaGamma_span (hq : IsGood q)
    {Y : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hY : HigherCat.IsAlgGamma q n Y) :
    ∃ (Z : Canon.GammaSpace.{u + 1} (n + 1)) (χ₁ : Z ⟶ toGammaSpace Y)
      (χ₂ : Z ⟶ (symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n),
      (∀ p, SSet.KanComplex (Z.obj p)) ∧ (∀ p, SSet.KanComplex ((toGammaSpace Y).obj p)) ∧
      (∀ p, SSet.KanComplex (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj p)) ∧
      Canon.IsLevelwiseWeakEquivalence χ₁ ∧ Canon.IsLevelwiseWeakEquivalence χ₂ := by
  obtain ⟨h, hmap, -, -, Z, χ₁, χ₂, kZ, kP, kM, w₁, w₂, -⟩ := exists_gammaSpan hq n
  obtain ⟨θ⟩ := hY.exists_natIso (HigherCat.Bridge.isAlgGamma_predFamily q h hmap)
  let e : toGammaSpace Y ≅ toGammaSpace _ :=
    Functor.uncurry.mapIso (Functor.isoWhiskerLeft fromCanonGamma θ)
  have kan : ∀ {X X' : SSet.{u + 1}} (_ : X ≅ X') (_ : SSet.KanComplex X'), SSet.KanComplex X :=
    fun {X X'} i hX' =>
      have : HomotopicalAlgebra.IsFibrant X' := hX'
      HomotopicalAlgebra.isFibrant_of_fibration i.hom
  exact ⟨Z, χ₁ ≫ e.inv, χ₂, kZ, fun p => kan (e.app p) (kP p), kM,
    fun p => (w₁ p).comp (Canon.IsWeakEquivalence.of_isIso (e.app p).inv), w₂⟩

/-- The `Γ`-object of composite algebras of a good symmetric monoidal infinity-category is linked
to the Morita diagram of its rectification. -/
theorem eqvGen_toGammaSpace_moritaGamma (hq : IsGood q)
    {Y : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hY : HigherCat.IsAlgGamma q n Y) :
    Relation.EqvGen (fun A A' : Canon.GammaSpace.{u + 1} (n + 1) =>
        (∀ p, SSet.KanComplex (A.obj p)) ∧ (∀ p, SSet.KanComplex (A'.obj p)) ∧
          ∃ f : A ⟶ A', Canon.IsLevelwiseWeakEquivalence f)
      (toGammaSpace Y) ((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n) := by
  obtain ⟨Z, χ₁, χ₂, kZ, kY, kM, w₁, w₂⟩ := exists_toGammaSpace_moritaGamma_span hq hY
  exact .trans _ Z _ (.symm _ _ (.rel _ _ ⟨kZ, kY, χ₁, w₁⟩)) (.rel _ _ ⟨kZ, kM, χ₂, w₂⟩)

end HigherBord
