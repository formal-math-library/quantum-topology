import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Basic
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# The slice under a diagram as the slim slice

An `n`-simplex of the slice `C_{p/}` under a diagram `p : K ⟶ C` is a natural family of simplices on
the joins of the simplices of `K` with `Δ[n]`, indexed by the augmented simplex category.  Its
component at the augmentation is the restriction to `Δ[n]`, and the others form an `n`-simplex of
the slim slice.  This is an isomorphism of `SSet.sliceUnder p` and `InfinityCat.slimSlice p` over
`C`.

## Main definitions and results

* `ComparisonTheorems.ColimitSlice.toSlim p`: the map from the slice to the slim slice.
* `ComparisonTheorems.ColimitSlice.isIso_toSlim`: it is an isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite
open AugmentedSimplexCategory (inclusion inl' inr' tensorHomOf inl_comp_tensorHom
  inr_comp_tensorHom)
open Canon.RelativeJoin (joinObj joinMap joinShift leftIncl rightIncl)
open InfinityCat

namespace ComparisonTheorems.ColimitSlice

section Operators

variable {a b : SimplexCategory} {m n : ℕ}

/-- The inclusion of the left part of a join is the inclusion of the first summand. -/
theorem leftIncl_eq (n : ℕ) (a : SimplexCategory) : leftIncl n a = inl' a ⦋n⦌ :=
  Canon.RelativeJoin.hom_ext fun i ↦
    Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval a ⦋n⦌ i)).symm

/-- The inclusion of the right part of a join is the inclusion of the second summand. -/
theorem rightIncl_eq (n : ℕ) (a : SimplexCategory) : rightIncl n a = inr' a ⦋n⦌ :=
  Canon.RelativeJoin.hom_ext fun i ↦
    Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval a ⦋n⦌ i)).symm

/-- Two maps out of a join agree if they do after the inclusions of both parts. -/
theorem joinObj_hom_ext' {f g : joinObj m a ⟶ b} (hl : leftIncl m a ≫ f = leftIncl m a ≫ g)
    (hr : rightIncl m a ≫ f = rightIncl m a ≫ g) : f = g :=
  joinObj_hom_ext (fun i ↦ congrArg (fun φ : a ⟶ b ↦ φ.toOrderHom i) hl)
    (fun i ↦ congrArg (fun φ : ⦋m⦌ ⟶ b ↦ φ.toOrderHom i) hr)

/-- The join of a map with the identity on the right is the sum of both. -/
theorem joinMap_eq (n : ℕ) (f : a ⟶ b) : joinMap n f = tensorHomOf f (𝟙 ⦋n⦌) := by
  have h₁ : inl' a ⦋n⦌ ≫ tensorHomOf f (𝟙 ⦋n⦌) = f ≫ inl' b ⦋n⦌ :=
    inl_comp_tensorHom (x₁ := WithInitial.of a) (y₁ := WithInitial.of b) f (𝟙 (WithInitial.of ⦋n⦌))
  have h₂ : inr' a ⦋n⦌ ≫ tensorHomOf f (𝟙 ⦋n⦌) = 𝟙 ⦋n⦌ ≫ inr' b ⦋n⦌ :=
    inr_comp_tensorHom (x₁ := WithInitial.of a) (y₁ := WithInitial.of b) f (𝟙 (WithInitial.of ⦋n⦌))
  refine joinObj_hom_ext' ?_ ?_
  · rw [Canon.RelativeJoin.leftIncl_comp, leftIncl_eq, leftIncl_eq, h₁]
  · rw [Canon.RelativeJoin.rightIncl_comp, rightIncl_eq, rightIncl_eq, h₂, Category.id_comp]

/-- The join of an identity on the left with a map is the sum of both. -/
theorem joinMapRight_eq (a : SimplexCategory) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    joinMapRight a θ = tensorHomOf (𝟙 a) θ := by
  have h₁ : inl' a ⦋m⦌ ≫ tensorHomOf (𝟙 a) θ = 𝟙 a ≫ inl' a ⦋n⦌ :=
    inl_comp_tensorHom (x₂ := WithInitial.of ⦋m⦌) (y₂ := WithInitial.of ⦋n⦌)
      (𝟙 (WithInitial.of a)) θ
  have h₂ : inr' a ⦋m⦌ ≫ tensorHomOf (𝟙 a) θ = θ ≫ inr' a ⦋n⦌ :=
    inr_comp_tensorHom (x₂ := WithInitial.of ⦋m⦌) (y₂ := WithInitial.of ⦋n⦌)
      (𝟙 (WithInitial.of a)) θ
  refine joinObj_hom_ext' ?_ ?_
  · rw [leftIncl_joinMapRight, leftIncl_eq, leftIncl_eq, h₁, Category.id_comp]
  · rw [rightIncl_joinMapRight, rightIncl_eq, rightIncl_eq, h₂]

end Operators

variable {K C : SSet.{u}} {p : K ⟶ C}

/-- The natural family of a simplex of the slice. -/
noncomputable def slimFamily {n : SimplexCategoryᵒᵖ} (η : (sliceUnder p).obj n) :
    K ⟶ joinShift n.unop.len C where
  app a := ↾fun κ ↦ η.1.app (op (WithInitial.of a.unop)) κ
  naturality a b g := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    refine (NatTrans.naturality_apply η.1 (inclusion.op.map g) κ).trans ?_
    exact congrArg (fun φ ↦ C.map φ (η.1.app (op (WithInitial.of a.unop)) κ))
      (congrArg Quiver.Hom.op (joinMap_eq n.unop.len g.unop).symm)

/-- A simplex of the slice is `p` on the left of its joins and its projection on the right. -/
theorem isSlimSimplex_slimFamily {n : SimplexCategoryᵒᵖ} (η : (sliceUnder p).obj n) :
    IsSlimSimplex p n.unop.len (slimFamily η, (sliceUnder.apexMap p).app n η) := fun a κ ↦ by
  constructor
  · rw [leftIncl_eq]
    exact η.2 (op (WithInitial.of a.unop)) κ
  · rw [rightIncl_eq]
    exact (NatTrans.naturality_apply η.1
      (WithInitial.starInitial.to (WithInitial.of a.unop)).op κ).symm.trans
        (congrArg (η.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _))

/-- The map from the slice to the slim slice. -/
noncomputable def toSlim (p : K ⟶ C) : sliceUnder p ⟶ slimSlice p where
  app n := ↾fun η ↦ ⟨(slimFamily η, (sliceUnder.apexMap p).app n η), isSlimSimplex_slimFamily η⟩
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun η ↦ Subtype.ext (Prod.ext
    (SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ by
      exact congrArg (fun φ ↦ C.map φ (η.1.app (op (WithInitial.of a.unop)) κ))
        (congrArg Quiver.Hom.op (joinMapRight_eq a.unop θ.unop).symm))
    (NatTrans.naturality_apply (sliceUnder.apexMap p) θ η))

/-- A simplex of the slice is determined by its natural family and its projection. -/
theorem toSlim_app_injective (p : K ⟶ C) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((toSlim p).app n) := fun η η' h ↦ by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_))
  obtain ⟨_ | _⟩ := b
  · exact congrArg (fun x : (slimSlice p).obj n ↦ x.1.1.app _ κ) h
  · have e := congrArg (fun x : (slimSlice p).obj n ↦ x.1.2) h
    refine (congrArg (η.1.app (op WithInitial.star)) ?_).trans
      (e.trans (congrArg (η'.1.app (op WithInitial.star)) ?_)) <;>
    exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

/-- Every simplex of the slim slice comes from the slice. -/
theorem toSlim_app_surjective (p : K ⟶ C) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((toSlim p).app n) := fun x ↦ by
  refine ⟨⟨{ app b := ↾fun κ ↦ (match b, κ with
                 | ⟨.of a⟩, κ => x.1.1.app (op a) κ
                 | ⟨.star⟩, _ => x.1.2)
             naturality := ?_ }, ?_⟩, ?_⟩
  · rintro ⟨a | a⟩ ⟨b | b⟩ f
    · refine ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
      refine (NatTrans.naturality_apply x.1.1 (WithInitial.down f.unop).op κ).trans ?_
      exact congrArg (fun φ ↦ C.map φ (x.1.1.app (op a) κ))
        (congrArg Quiver.Hom.op (joinMap_eq n.unop.len (WithInitial.down f.unop)))
    · refine ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
      refine (x.2 (op a) κ).2.symm.trans ?_
      refine congrArg (fun φ ↦ C.map φ (x.1.1.app (op a) κ)) (congrArg Quiver.Hom.op ?_)
      exact rightIncl_eq n.unop.len a
    · exact (show PEmpty from f.unop).elim
    · refine ConcreteCategory.hom_ext _ _ fun κ ↦ ?_
      exact (C.map_id_apply _ x.1.2).symm
  · rintro ⟨a | a⟩ κ
    · refine Eq.trans ?_ (x.2 (op a) κ).1
      exact congrArg (fun φ ↦ C.map φ (x.1.1.app (op a) κ))
        (congrArg Quiver.Hom.op (leftIncl_eq n.unop.len a).symm)
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
  · rfl

/-- **The slice under a diagram is isomorphic to the slim slice.** -/
theorem isIso_toSlim (p : K ⟶ C) : IsIso (toSlim p) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((toSlim p).app n) :=
    (isIso_iff_bijective _).2 ⟨toSlim_app_injective p n, toSlim_app_surjective p n⟩
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism of the slice with the slim slice lies over `C`. -/
theorem toSlim_comp_collapseMap_comp_forget (p : K ⟶ C) :
    toSlim p ≫ slimSlice.collapseMap p ≫ altSlice.forget p = sliceUnder.apexMap p :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.yonedaEquiv.apply_symm_apply _

end ComparisonTheorems.ColimitSlice
