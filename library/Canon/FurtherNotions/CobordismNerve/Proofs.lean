import Canon.CobordismProgram.CobordismCategory.Proofs.NerveComparison
import Canon.FurtherNotions.CobordismNerve.Statements

/-!
# The two models of the nerve of the cobordism category

The nerve of the cobordism category that is formed from smooth families over extended simplices is
weakly equivalent to that of the topological category of embedded manifolds.
-/

open CategoryTheory CobordismProgram

namespace ComparisonTheorems.CobordismCategory

/-- **The nerve of the cobordism category, by smooth families and by embedded manifolds.** For a
Serre fibration `θ : B → BO(d)` the nerve that smooth families of cobordisms with bundle maps to
`θ^*γ_d` form is weakly equivalent, naturally in the degree, to that of the topological category
`C_θ`, and so are the classifying spaces.

Route: the source proves Proposition 2.9, on `𝒞_d`; this is its proof for `C_θ`.  That families of
strings of cobordisms over a space are maps from it to `N_k C_θ`, which the source reads off the
definitions, is `stringModel`, from `isMember_stringData` and
`exists_continuous_strings_of_isMember`.  Milnor's theorem on singular simplices, for smooth maps of
extended simplices, is `StringFamilies.StringModel.isWeakEquivalence_evaluate` with
`StringFamilies.isWeakEquivalence_stringClass`.  That weak equivalences in each degree give one of
the classifying spaces is `TopologicalCategory.areWeaklyEquivalent_classifyingSpace`, because the
identities are a summand of the morphisms (`hasFreeIdentities`).  Departure: the source compares
bundle maps with lifts through `θ` by the contractible space of bundle maps to `γ_d`; here
`StringFamilies.isWeakEquivalence_push_toFrames` lifts homotopies through `θ`. -/
theorem areWeaklyEquivalent_cobordismNerve_proved {d : ℕ} {B : Type} [TopologicalSpace B]
    (θ : C(B, TopCat.infiniteGrassmannian d)) (hθ : θ.IsSerreFibration) :
    AreWeaklyEquivalent (thetaNerve θ)
      ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙
        TopologicalCategory.nerve (arrowTopology θ) ⋙ TopCat.toSSet) ∧
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj ((realisation 1).obj (thetaNerve θ)))
      ((Functor.const (Discrete PUnit.{1})).obj
        (TopCat.toSSet.obj (TopologicalCategory.classifyingSpace (arrowTopology θ)))) :=
  have h := areWeaklyEquivalent_nerve hθ
  ⟨areWeaklyEquivalent_map ((Functor.whiskeringLeft _ _ _).obj (Pi.eval _ 0).op)
    (fun _ h _ ↦ h _) h, (areWeaklyEquivalent_diag h).trans _ _ _
      (TopologicalCategory.areWeaklyEquivalent_classifyingSpace (hasFreeIdentities θ))⟩

end ComparisonTheorems.CobordismCategory
