import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct

/-!
# Families of multilinear maps of ∞-operads

A map from a simplicial set `K` to the simplicial set of multilinear maps from the ∞-operads `X i`
to the ∞-operad `Y` is the same as a map from the product of the `X i` with `K` to `Y`, over a
family of functors of pointed sets, that sends inert morphisms to inert morphisms along each edge of
`K`.

## Main definitions and results

* `ComplementaryLemmas.OperationSpace.value`: the values of a family.
* `ComplementaryLemmas.OperationSpace.isInertOver_value`, `ComplementaryLemmas.OperationSpace.exists_value_eq`,
  `ComplementaryLemmas.OperationSpace.ext_value`: the correspondence.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet
open SSet.InfinityOperad SSet.InfinityOperad.Aux

noncomputable section

namespace ComplementaryLemmas.OperationSpace

attribute [local instance 2000] Classical.decEq

variable {I : Type} {X : I → InfinityOperad.{u}} {Y : InfinityOperad.{u}} {K K' : SSet.{u}}

/-- The values of a family of multilinear maps. -/
def value (φ : K ⟶ (multimorphismSpace X Y : SSet.{u})) :
    (∏ᶜ fun i ↦ (X i).toSSet) ⊗ K ⟶ Y.toSSet :=
  uncurry (φ ≫ (multimorphismSpace X Y).ι ≫ pullback.fst _ _)

/-- The values of a restricted family. -/
theorem value_comp (f : K' ⟶ K) (φ : K ⟶ (multimorphismSpace X Y : SSet.{u})) :
    value (f ≫ φ) = _ ◁ f ≫ value φ := by
  rw [value, value, Category.assoc, uncurry_natural_left]

/-- The pointed sets of the values of a family of multilinear maps. -/
theorem value_comp_proj (φ : K ⟶ (multimorphismSpace X Y : SSet.{u})) :
    value φ ≫ Y.proj = _ ◁ (φ ≫ multimorphismSpace.proj X Y) ≫ multiEvaluation X := by
  apply curry_injective
  rw [curry_natural_right, value, curry_uncurry, curry_natural_left, multimorphismSpace.proj,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition]

/-- The values of one member of a family. -/
theorem uncurry_app {m : SimplexCategory}
    (ψ : K ⟶ pullback ((ihom (∏ᶜ fun i ↦ (X i).toSSet)).map Y.proj) (curry (multiEvaluation X)))
    (k : K.obj (op m)) : uncurry (yonedaEquiv.symm (ψ.app _ k) ≫ pullback.fst _ _) =
      _ ◁ yonedaEquiv.symm k ≫ uncurry (ψ ≫ pullback.fst _ _) := by
  rw [yonedaEquiv_symm_app_eq, Category.assoc, uncurry_natural_left]

/-- A family of multilinear maps sends inert morphisms to inert morphisms, along each edge of the
family. -/
theorem isInertOver_value (φ : K ⟶ (multimorphismSpace X Y : SSet.{u}))
    (e : (∏ᶜ fun i ↦ (X i).toSSet) _⦋1⦌) (α : K _⦋1⦌)
    (he : ∀ i, IsInertOver (X i).proj ((Pi.π (fun i ↦ (X i).toSSet) i).app _ e)) :
    IsInertOver Y.proj ((value φ).app _ (e, α)) := by
  have h := (mem_multimorphismSpace_iff X Y (φ.app _ α).1).1 (φ.app _ α).2 e
    (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) he
  have h' := congrArg (fun g : (∏ᶜ fun i ↦ (X i).toSSet) ⊗ Δ[1] ⟶ Y.toSSet ↦
    g.app _ (e, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
      (uncurry_app (φ ≫ (multimorphismSpace X Y).ι) α)
  rw [Category.assoc] at h'
  refine (congrArg (IsInertOver Y.proj) (h'.trans ?_)).mp h
  exact congrArg (fun a ↦ (value φ).app _ (e, a)) (yonedaEquiv_symm_app_id α)

/-- Values over a family of functors of pointed sets that send inert morphisms to inert morphisms
come from a family of multilinear maps. -/
theorem exists_value_eq (h : (∏ᶜ fun i ↦ (X i).toSSet) ⊗ K ⟶ Y.toSSet)
    (f : K ⟶ smashFunctorsNerve.{u} I) (w : h ≫ Y.proj = _ ◁ f ≫ multiEvaluation X)
    (hh : ∀ e (α : K _⦋1⦌),
      (∀ i, IsInertOver (X i).proj ((Pi.π (fun i ↦ (X i).toSSet) i).app _ e)) →
        IsInertOver Y.proj (h.app _ (e, α))) :
    ∃ φ : K ⟶ (multimorphismSpace X Y : SSet.{u}), value φ = h ∧
      φ ≫ multimorphismSpace.proj X Y = f := by
  let ψ : K ⟶ pullback ((ihom (∏ᶜ fun i ↦ (X i).toSSet)).map Y.proj)
      (curry (multiEvaluation X)) := pullback.lift (curry h) f (by
    rw [← curry_natural_right, w, curry_natural_left])
  have hψ : uncurry (ψ ≫ pullback.fst _ _) = h := by rw [pullback.lift_fst, uncurry_curry]
  refine ⟨Subcomplex.lift ψ ?_, ?_, ?_⟩
  · rintro ⟨m⟩ _ ⟨k, rfl⟩
    refine (mem_multimorphismSpace_iff X Y _).2 fun e α he ↦ ?_
    rw [uncurry_app, hψ]
    exact hh e _ he
  · rw [value, Subcomplex.lift_ι_assoc, hψ]
  · rw [multimorphismSpace.proj, Subcomplex.lift_ι_assoc, pullback.lift_snd]

/-- A family of multilinear maps is determined by its values and its functors of pointed sets. -/
theorem ext_value {φ ψ : K ⟶ (multimorphismSpace X Y : SSet.{u})} (h : value φ = value ψ)
    (h' : φ ≫ multimorphismSpace.proj X Y = ψ ≫ multimorphismSpace.proj X Y) : φ = ψ := by
  refine (cancel_mono (multimorphismSpace X Y).ι).1 (pullback.hom_ext ?_ ?_)
  · exact uncurry_injective h
  · exact h'

end ComplementaryLemmas.OperationSpace
