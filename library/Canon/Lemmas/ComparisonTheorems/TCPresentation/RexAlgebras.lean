import Canon.TensorCat.TC.Presentation.TensorAlgebra

/-!
# Algebras in the monoidal infinity-category of finitely cocomplete categories

* `ComparisonTheorems.TCPresentation.exists_equiv_rexAlgebra`: an algebra is determined by the map to
  `Rex_k` under it.
-/

universe w

open CategoryTheory Limits InfinityCat Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- **The algebras of shape `J` in the monoidal infinity-category `Rex_k`** are the maps to `Rex_k`
under them. -/
theorem exists_equiv_rexAlgebra (k : Type w) [CommRing k] (J : Fin 1 → SimplexCategory) :
    ∃ e : {A : NDelta.over.{w + 2} J ⟶ pullback (rexBase.{w} k) (NDelta.cut 1) //
        IsDeltaAlg (NDelta.overProj J) (pullback.snd _ _) A} ≃ RexAlgebra.{w} k J,
      ∀ A, (e A).toHom = A.1 ≫ pullback.fst _ _ :=
  ⟨.ofBijective (fun A => ⟨A.1 ≫ pullback.fst _ _, A.1, rfl, A.2⟩)
    ⟨fun A B h => Subtype.ext (pullback.hom_ext (congrArg RexAlgebra.toHom h)
      (A.2.1.trans B.2.1.symm)), fun ⟨_, A, hA, h⟩ => by
        subst hA
        exact ⟨⟨A, h⟩, rfl⟩⟩, fun _ => rfl⟩

end ComparisonTheorems.TCPresentation
