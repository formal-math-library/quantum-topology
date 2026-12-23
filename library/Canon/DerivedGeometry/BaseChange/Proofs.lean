import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectStacks
import Canon.DerivedGeometry.BaseChange.Statements
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.Proofs.PerfectFibres
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.Proofs.SpecFibres

/-!
# Proof of base change and the projection formula

Pushforward along a perfect morphism, or a map of perfect Artin stacks, preserves colimits,
satisfies the projection formula and commutes with pullback along every map of prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory in
/-- **Base change and projection formula**, proved.

Route: Proposition 3.10 of the source.  For a perfect morphism: (1) pushforward from the fibre
over an affine preserves colimits (`Prestack.exists_pushforward_fst_of_isStronglyInitial`), so it
satisfies the projection formula (Lemma 3.13:
`Prestack.satisfiesProjectionFormula_underlyingPullback_of_affine`) and is pointwise (Lemma 3.14:
`Prestack.hasPointwisePushforward_fst_of_isStronglyInitial`), an affine being given by any
strongly initial dg point (`StatementNotions.qcoh_perfect_fibres_of_spec`); (2) so pushforward along
the path replacement is pointwise, in place of the pushforward defined on affines in Corollary 3.15
and Lemma 3.16; pushforward along the morphism exists and preserves colimits
(`Prestack.exists_cocontinuous_pushforward_of_perfect_fibres`), and base change holds along every
map (`Prestack.isExchangeEquivalence_fibreProduct`), with no cover of the new base; (3) the
projection formula holds over each affine, hence on the base, as pullbacks to affines detect
isomorphisms (`StatementNotions.isIso_projectionMap_proj`,
`StatementNotions.satisfiesProjectionFormula_of_perfect_fibres`).
For maps of perfect Artin stacks, in place of the source's proof that they are perfect morphisms:
pullback keeps compact objects, so pushforward preserves colimits and the projection formula
follows from dualisable generators (`Prestack.exists_pushforward`), and base change from affine
maps to the base (`Prestack.isExchangeEquivalence_of_isPerfectArtinStack`,
`Prestack.exists_adjunction_fibreProduct`). -/
theorem base_change_and_projection_formula_proved (k : Type u) [Field k] [CharZero k]
    {X Y : Prestack k} (f : X ⟶ Y)
    (hf : FurtherTheory.IsPerfectMorphism f ∨ IsPerfectArtinStack X ∧ IsPerfectArtinStack Y) :
    ∃ (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1})) (hX₀ : Quasicategory (QCoh X : SSet.{u + 1}))
      (hCY : IsSymmetricMonoidal (qcohProj Y)) (hCX : IsSymmetricMonoidal (qcohProj X))
      (hF : IsSymmetricMonoidalFunctor ⟨_, qcohProj Y, hCY⟩ ⟨_, qcohProj X, hCX⟩ (pullback f)),
      let F : (⟨_, hY₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩ :=
        ObjectProperty.homMk (underlyingPullback f)
      (∃ G, Nonempty (InfinityCat.Adjunction F G)) ∧
      ∀ (G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩) (adj : InfinityCat.Adjunction F G),
        SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula hF adj ∧
        ∀ (Y' : Prestack k) (g : Y' ⟶ Y),
          ∃ (hY' : Quasicategory (QCoh Y' : SSet.{u + 1}))
            (hX' : Quasicategory (QCoh (Prestack.fibreProduct g f) : SSet.{u + 1})),
            let f' : (⟨_, hY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX'⟩ :=
              ObjectProperty.homMk (underlyingPullback (Prestack.fibreProduct.fst g f))
            (∃ G', Nonempty (InfinityCat.Adjunction f' G')) ∧
            ∀ G' (adj' : InfinityCat.Adjunction f' G'),
              IsExchangeEquivalence adj adj' (ObjectProperty.homMk (underlyingPullback g))
                (ObjectProperty.homMk (underlyingPullback (Prestack.fibreProduct.snd g f)))
                (Prestack.fibreProduct.pullbackTransformation g f) := by
  have := quasicategory_dgAlgebra k
  rcases hf with hf | ⟨hX, hY⟩
  · exact StatementNotions.exists_pushforward_baseChange_of_perfect_fibres f
      (StatementNotions.qcoh_perfect_fibres_of_spec f fun A u₀ => ⟨(hf A u₀).2.1, (hf A u₀).2.2.1⟩)
  · have hq := isCoCartesianFamily_moduleFamilyProj k
    obtain ⟨hY₀, hX₀, hCY, hCX, hF, hex, h⟩ := Prestack.exists_pushforward hq
      (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
      isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
      exists_adjunction_baseChange f hX hY
    exact ⟨hY₀, hX₀, hCY, hCX, hF, hex, fun G adj => ⟨(h G adj).1, (h G adj).2, fun Y' g =>
      ⟨(underlyingQCat (qcohMonoidal hq Y')).property,
        (underlyingQCat (qcohMonoidal hq (Prestack.fibreProduct g f))).property,
        Prestack.exists_adjunction_fibreProduct hq f hX hY g _ _, fun G' adj' =>
        Prestack.isExchangeEquivalence_of_isPerfectArtinStack hq f hX hY g adj adj'⟩⟩⟩

end DerivedGeometry
