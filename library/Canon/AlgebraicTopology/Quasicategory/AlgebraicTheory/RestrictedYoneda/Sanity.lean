import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory.RestrictedYoneda
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind.Sanity

universe u

noncomputable section

namespace RestrictedYonedaSanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SSet SSet.MonadicFunctor

/-- The identity monad on spaces: `Mod = S`, `U = F = 𝟙`. A monadic functor over the print's `S`,
so the type of monads is inhabited; `Y` and `t` stay variables. -/
def idMonad : MonadicFunctor kanComplexNerve.qcat.{u} where
  modules := kanComplexNerve.qcat
  forget := 𝟙 _
  free := 𝟙 _
  adj := Bicategory.Adjunction.id _
  conservative := ⟨fun {_ _} _ hf => by
    change IsIso ((hoFunctor.map (𝟙 kanComplexNerve.{u})).toFunctor.map _) at hf
    rwa [CategoryTheory.Functor.map_id] at hf⟩
  createsColimits X c hc := by
    have := kanComplexNerve.qcat.{u}.property
    exact ⟨c, hc.1, hc.2 _ (𝟙 _)⟩

/-- The monads over spaces form an inhabited type: the identity monad. -/
theorem nonempty_monadicFunctor_spaces : Nonempty (MonadicFunctor kanComplexNerve.qcat.{u}) :=
  ⟨idMonad⟩

/-- `R(x)(t) ≃ Map(t, x)` (our reading of the print's restriction of the Yoneda embedding)
for the identity monad on spaces: the value of the restricted Yoneda functor at a module `x`
and a finite free `t` is weakly equivalent to the mapping space `Map(t, x)` (contravariant in
`t`). Restricting along `Mod_M^ff ⟶ Mod_M` instead of its opposite, or evaluating at another
vertex, would not give this. -/
theorem restrictedYoneda_idMonad_value (Y : YonedaEmbedding.{u} idMonad.modules.obj)
    (t : (idMonad.theory kanComplexNerve.point) _⦋0⦌) (x : idMonad.modules.obj _⦋0⦌) :
    ∃ f : homSpace idMonad.modules.obj (opObjEquiv t).1 x ⟶ uliftFunctor.{u + 1, u}.obj
      ((((idMonad.restrictedYoneda Y ≫ evalAt kanComplexNerve.{u} t).app _ x).obj
        ⟨⟨0⟩⟩).obj), IsWeakEquivalence f := by
  rw [restrictedYoneda_evalAt]
  exact StableIndSanity.exists_isWeakEquivalence_value Y _ x

/-- The same for every monad on spaces: `R(x)(t) ≃ Map(t, x)`. -/
theorem restrictedYoneda_value (M : MonadicFunctor kanComplexNerve.qcat.{u})
    (Y : YonedaEmbedding.{u} M.modules.obj) (t : (M.theory kanComplexNerve.point) _⦋0⦌)
    (x : M.modules.obj _⦋0⦌) :
    ∃ f : homSpace M.modules.obj (opObjEquiv t).1 x ⟶ uliftFunctor.{u + 1, u}.obj
      ((((M.restrictedYoneda Y ≫ evalAt kanComplexNerve.{u} t).app _ x).obj ⟨⟨0⟩⟩).obj),
      IsWeakEquivalence f := by
  rw [restrictedYoneda_evalAt]
  exact StableIndSanity.exists_isWeakEquivalence_value Y _ x

/-- ⸢The⸣ canonical functor: at most one `R` into the models is the restricted Yoneda functor
for a given `Y`. -/
theorem isRestrictedYoneda_unique (M : MonadicFunctor kanComplexNerve.qcat.{u})
    (Y : YonedaEmbedding.{u} M.modules.obj)
    (R₁ R₂ : M.modules.obj ⟶ (models (M.theory kanComplexNerve.point) kanComplexNerve.{u} :
      SSet.{u + 1}))
    (h₁ : M.IsRestrictedYoneda Y R₁) (h₂ : M.IsRestrictedYoneda Y R₂) : R₁ = R₂ := by
  rw [← cancel_mono (models (M.theory kanComplexNerve.point) kanComplexNerve.{u}).ι]
  exact h₁.trans h₂.symm

/-- A functor `R` into the models that is the restricted Yoneda functor takes `x` to a model
whose value at a finite free `t` is `Map(t, x)` up to weak equivalence. -/
theorem IsRestrictedYoneda.value (M : MonadicFunctor kanComplexNerve.qcat.{u})
    (Y : YonedaEmbedding.{u} M.modules.obj)
    (R : M.modules.obj ⟶ (models (M.theory kanComplexNerve.point) kanComplexNerve.{u} :
      SSet.{u + 1}))
    (hR : M.IsRestrictedYoneda Y R) (t : (M.theory kanComplexNerve.point) _⦋0⦌)
    (x : M.modules.obj _⦋0⦌) :
    ∃ f : homSpace M.modules.obj (opObjEquiv t).1 x ⟶ uliftFunctor.{u + 1, u}.obj
      ((((R ≫ (models _ _).ι ≫ evalAt kanComplexNerve.{u} t).app _ x).obj ⟨⟨0⟩⟩).obj),
      IsWeakEquivalence f := by
  rw [← Category.assoc, hR]
  exact restrictedYoneda_value M Y t x

/-- The opposite of the ∞-category of spaces is a quasi-category. -/
theorem quasicategory_spaces_op : (kanComplexNerve.{u}).op.Quasicategory :=
  haveI := kanComplexNerve_isQuasicategory.{u}
  quasicategory_op _

/-- An inner horn `Λ[2, 1]` in `Sᵒᵖ` has a filler: the quasi-category structure of the opposite
is used, not only stated. -/
theorem exists_filler_spaces_op (σ₀ : (Λ[2, 1] : SSet.{u + 1}) ⟶ (kanComplexNerve.{u}).op) :
    ∃ σ : Δ[2] ⟶ (kanComplexNerve.{u}).op, σ₀ = Λ[2, 1].ι ≫ σ :=
  (quasicategory_spaces_op.{u}).hornFilling' (n := 0) σ₀ (by decide) (by decide)

/-- `T_M` for the identity monad on spaces (`pt` the point) is a quasi-category. -/
theorem theory_idMonad_quasicategory :
    (idMonad.{u}.theory kanComplexNerve.point).Quasicategory :=
  idMonad.theory_quasicategory _

/-- A model-valued functor is a map into all of `Fun(T_M, S)` whose values at vertices preserve
finite products: the comparison functor exists exactly when the restricted Yoneda embedding takes
every module to such a functor. -/
theorem nonempty_comparison_iff (M : MonadicFunctor kanComplexNerve.qcat.{u})
    (Y : YonedaEmbedding.{u} M.modules.obj) :
    Nonempty (M.Comparison Y) ↔ ∀ A : M.modules.obj _⦋0⦌,
      PreservesFiniteProducts (homOfVertex ((M.restrictedYoneda Y).app _ A)) := by
  constructor
  · rintro ⟨R⟩ A
    rw [← R.isRestrictedYoneda]
    have := (R.toFun.app _ A).2 (𝟙 _)
    simpa using this
  · intro h
    refine ⟨⟨Subcomplex.lift (M.restrictedYoneda Y) ?_, Subcomplex.lift_ι _ _⟩⟩
    rintro n _ ⟨x, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    exact h _

/-- There is one canonical comparison functor at most. -/
theorem comparison_subsingleton (M : MonadicFunctor kanComplexNerve.qcat.{u})
    (Y : YonedaEmbedding.{u} M.modules.obj) (R R' : M.Comparison Y) : R.toFun = R'.toFun :=
  isRestrictedYoneda_unique M Y _ _ R.isRestrictedYoneda R'.isRestrictedYoneda

/-- The comparison functor sends a module `A` to the functor `X ↦ Map(X, A)` on finite free
modules, up to weak equivalence; in particular it is weakly, not strictly, evaluation at the free
module on the point. -/
theorem comparison_value (M : MonadicFunctor kanComplexNerve.qcat.{u})
    (Y : YonedaEmbedding.{u} M.modules.obj) (R : M.Comparison Y)
    (t : (M.theory kanComplexNerve.point) _⦋0⦌) (A : M.modules.obj _⦋0⦌) :
    ∃ f : homSpace M.modules.obj (opObjEquiv t).1 A ⟶ uliftFunctor.{u + 1, u}.obj
      ((((R.toFun ≫ (models _ _).ι ≫ evalAt kanComplexNerve.{u} t).app _ A).obj ⟨⟨0⟩⟩).obj),
      IsWeakEquivalence f :=
  IsRestrictedYoneda.value M Y R.toFun R.isRestrictedYoneda t A

end RestrictedYonedaSanity
