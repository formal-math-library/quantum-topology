import Canon.Lemmas.ClassicalLanglands.TopForm.KaehlerIso

/-!
# Top forms and Kähler differentials

The comparison of the sections `ClassicalLanglands.TopForm X U` of the canonical bundle with the top
exterior power of the Kähler differentials, for all opens at once.

## Main results

* `ClassicalLanglands.exists_topForm_equiv_kaehler`: the comparison.
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

open CurveBridge Scheme.Modules

attribute [local instance] sectionsAlgebra

/-- **Top forms are the sections of the top exterior power of the Kähler differentials.**  On a
scheme over any ring, a top form over an open `U` is a family of sections of the `n`-th exterior
powers of the Kähler differentials over the parts of `U` of dimension `n`.  This correspondence
respects sums, products with functions and restriction, and over the part of dimension `n` the form
of `da₁ ∧ ⋯ ∧ daₙ` has the value `det (vⱼ aᵢ)` on the vector fields `v₁, …, vₙ`. -/
theorem exists_topForm_equiv_kaehler {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) :
    ∃ e : ∀ U, TopForm X U ≃+ ∀ n, Γ(X.hom.relativeDifferentialForms n, U ⊓ dimensionLocus X n),
      (∀ U (a : Γ(X.left, U)) (η : TopForm X U) n, e U (a • η) n =
        restrictSections X (inf_le_left : U ⊓ dimensionLocus X n ≤ U) a • e U η n) ∧
      (∀ U V (h : V ≤ U) η n,
        e V (TopForm.restrict h η) n = sectionRes _ (inf_le_inf_right _ h) (e U η n)) ∧
      ∀ U n, U ≤ dimensionLocus X n → ∀ (a : Fin n → Γ(X.left, U)) (η : TopForm X U),
        e U η n = sectionRes (X.hom.relativeDifferentialForms n) inf_le_left
          (wedge (exteriorPower.ιMulti Γ(X.left, U) n fun i =>
            X.hom.relativeDifferentialsSheafDerivation.d (a i))) →
        ∀ (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1),
          η.eval n W v = (Matrix.of fun i j =>
            vectorFieldApply (v j) (restrictSections X (W.2.trans inf_le_left) (a i))).det := by
  refine ⟨fun U => topFormEquivKaehler X U, fun U a η n => topFormEquivKaehler_smul a η n,
    fun U V h η n => topFormEquivKaehler_restrict h η n, fun U n hU a η h W v => ?_⟩
  have h₁ := (kaehlerEquivTopForm_topFormEquivKaehler η n).symm.trans
    ((congrArg _ h).trans (kaehlerEquivTopForm_restrict hU inf_le_left _))
  exact (congrArg (fun ξ => ξ.eval n ⟨W.1, le_inf W.2 (W.2.trans inf_le_right)⟩ v) h₁).trans
    (kaehlerEquivTopForm_wedge_eval hU a W v)

end ClassicalLanglands
