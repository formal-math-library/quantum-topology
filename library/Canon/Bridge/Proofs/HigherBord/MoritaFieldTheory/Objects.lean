import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Objects
import Canon.Other.Proofs.Lemmas.HigherCategory.ConstantSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal

/-!
# Objects of a model of the Morita category

Every object of a model of the Morita category of a symmetric monoidal quasicategory is the one
given by some algebra, because a completion is surjective on the components of objects, and two
objects given by one algebra are equivalent, because an underlying fold Segal space has the same
objects as the uple Segal space.

## Main results

* `Canon.MoritaCategory.exists_isObjectOf`
* `Canon.MoritaCategory.IsObjectOf.π₀_mk_eq`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- An underlying fold Segal space has the same objects as the uple Segal space. -/
theorem MultiSimplicialSpace.IsUnderlyingNFold.isWeakEquivalence_app_zero {n : ℕ}
    {U X : MultiSimplicialSpace.{u} n} {ι : U ⟶ X}
    (hι : MultiSimplicialSpace.IsUnderlyingNFold ι) :
    IsWeakEquivalence (ι.app (op fun _ ↦ ⦋0⦌)) := by
  let z : (MultiSimplex n)ᵒᵖ := op fun _ ↦ ⦋0⦌
  let W : MultiSimplicialSpace.{u} n := mapSpace.uliftCorep z
  have hz : ∀ k : (MultiSimplex n)ᵒᵖ, Unique (z ⟶ k) := fun k ↦
    { default := Quiver.Hom.op
        (show k.unop ⟶ z.unop from fun i ↦ SimplexCategory.const (k.unop i) ⦋0⦌ 0)
      uniq := fun f ↦ Quiver.Hom.unop_inj (funext fun _ ↦
        SimplexCategory.isTerminalZero.hom_ext _ _) }
  let e : (Functor.const _).obj (Δ[0] : SSet.{u}) ⟶ W :=
    { app := fun k ↦ SSet.const (⟨(hz k).default⟩ : (W.obj k) _⦋0⦌)
      naturality := fun k l f ↦ by
        apply SSet.hom_ext
        intro m
        ext x
        exact ULift.ext _ _ (@Subsingleton.elim _ (hz l).instSubsingleton _ _) }
  have he : ∀ k, IsIso (e.app k) := fun k ↦ by
    refine ⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
    apply SSet.hom_ext
    intro m
    ext x
    exact ULift.ext _ _ (@Subsingleton.elim _ (hz k).instSubsingleton _ _)
  have hiso : ∀ {a b} (f : a ⟶ b), IsIso (W.map f) := fun {a b} f ↦ by
    have := he a; have := he b
    have h : e.app a ≫ W.map f = e.app b := (e.naturality f).symm.trans (Category.id_comp _)
    have : IsIso (e.app a ≫ W.map f) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (e.app a) _
  have kW : ∀ k, SSet.KanComplex (W.obj k) := fun k ↦ by
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_point
    exact @kanComplex_of_iso _ _ (@asIso _ _ _ _ (e.app k) (he k)) this
  have hW : W.IsNFoldSegalSpace :=
    { isKan := kW
      isSegal := fun i k ↦ by
        refine (isCompleteSegalSpace_const _ kanComplex_point).toIsSegalSpace.of_levelwise
          (F := { app := fun a ↦ e.app _, naturality := fun a b f ↦ e.naturality _ })
          (fun a ↦ ?_) fun a ↦ kW _
        exact @IsWeakEquivalence.of_isIso _ _ _ (he _)
      essentiallyConstant := fun _ _ _ ↦ @IsWeakEquivalence.of_isIso _ _ _ (hiso _) }
  have h := (IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep z X).hom)).2 (hι.universal W hW)
  rw [mapSpace.postcomp_evalUliftCorep] at h
  exact (IsWeakEquivalence.comp_iff_right
    (IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep z U).hom)).1 h

namespace MoritaCategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ}

/-- Every object of a model of the Morita category is given by an algebra. -/
theorem exists_isObjectOf (M : MoritaCategory S n) (a : (M.category.level 1).Object) :
    ∃ A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)), M.IsObjectOf a A := by
  let i : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ := (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)
  obtain ⟨c, hc⟩ := (M.toCategory_equivalence i).bijective_mapπ₀.2 (SSet.π₀.mk a)
  obtain ⟨d, rfl⟩ := (M.toCompletion_universal.level 1).surjective_π₀ (fun _ ↦ ⦋0⦌) c
  obtain ⟨y, rfl⟩ := d.mk_surjective
  obtain ⟨b, hb⟩ := (M.toUple_equivalence i).bijective_mapπ₀.2
    (SSet.π₀.mk ((M.fromFold.app i).app (op ⦋0⦌) y))
  obtain ⟨x, rfl⟩ := b.mk_surjective
  exact ⟨EnAlgebra.ofObject (F := S.gridDiagram n) x, x, rfl, y, hb.symm, hc⟩

/-- Two objects given by one algebra are in one component. -/
theorem IsObjectOf.π₀_mk_eq {M : MoritaCategory S n} {a a' : (M.category.level 1).Object}
    {A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))} (h : M.IsObjectOf a A)
    (h' : M.IsObjectOf a' A) : SSet.π₀.mk a = SSet.π₀.mk a' := by
  obtain ⟨x, hx, y, hy, ha⟩ := h
  obtain ⟨x', hx', y', hy', ha'⟩ := h'
  obtain rfl : x = x' := EnAlgebra.ofObject_injective (hx.trans hx'.symm)
  refine ha.symm.trans (Eq.trans ?_ ha')
  simpa only [SSet.mapπ₀_mk] using congrArg
    (SSet.mapπ₀ ((M.toCompletion ≫ M.toCategory).app (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)))
    ((M.fromFold_universal.level 1).isWeakEquivalence_app_zero.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ y).trans ((hy.trans hy'.symm).trans (SSet.mapπ₀_mk _ y').symm)))

end MoritaCategory

end Canon
