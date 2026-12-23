import Canon.Lemmas.InfinityCat.TypeFamiliesColimits
import Canon.InfinityCat.Models.TypeProductsTensor
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveTypeColimit
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Colimits of sets with the cartesian product

The symmetric monoidal infinity-category of sets with the cartesian product, the nerve of the
category of finite families of types with the morphisms of the cartesian product over the
nerve of pointed finite sets, is compatible with colimits indexed by every simplicial set with
a small set of vertices: its underlying infinity-category, the nerve of the category of types,
has these colimits, and every tensor functor is the nerve of a functor `X ↦ W × X`, which
preserves all colimits of sets.  Sets with disjoint union are compatible with the colimits of
connected shapes only.

## Main results

* `InfinityCat.preservesColimitsOfShape_nerveMap_of_prod`: the nerve of a functor that is
  naturally the product with a fixed type preserves colimits of every shape.
* `InfinityCat.TypeProd.isCompatibleWithColimitsOfShape_proj`: compatibility with the colimits
  indexed by every simplicial set with a small set of vertices.
* `InfinityCat.TypeProd.exists_isTensorFunctor`: tensor functors exist, for every number of
  variables and all fixed objects.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The nerve of a functor `Γ` from types to types that is, naturally in `X`, the product of a
fixed type `W` and `X` preserves colimits indexed by every simplicial set: a function on
`W × a` is a family of functions on `a` indexed by `W`. -/
theorem preservesColimitsOfShape_nerveMap_of_prod (K : SSet.{u + 1})
    (Γ : Type u ⥤ Type u) {W : Type u} (e : ∀ X : Type u, Γ.obj X ≃ W × X)
    (he : ∀ {X Y : Type u} (f : X ⟶ Y) (z : Γ.obj X),
      e Y (Γ.map f z) = Prod.map id f (e X z)) :
    PreservesColimitsOfShape K (nerveMap Γ) := by
  refine preservesColimitsOfShape_nerveMap_of_legs.{u, u + 1} Γ fun p a α hα hu b β hβ ↦ ?_
  have he' : ∀ {X Y : Type u} (f : X ⟶ Y) (s : W × X),
      Γ.map f ((e X).symm s) = (e Y).symm (Prod.map id f s) := by
    intro X Y f s
    apply (e Y).injective
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let X : K _⦋0⦌ → Type u := fun k ↦ nerveEquiv (p.app _ k)
  have hw : ∀ w : W, ∃! f : a ⟶ b, ∀ k, α k ≫ f = ↾fun x ↦ β k ((e (X k)).symm (w, x)) :=
    fun w ↦ hu b (fun k ↦ ↾fun x ↦ β k ((e (X k)).symm (w, x))) (by
      intro k k' ε
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      have h1 := ConcreteCategory.congr_hom (hβ ε) ((e (X k)).symm (w, x))
      exact (congrArg (β k') (he' (nerve.homEquiv (ε.map p)) (w, x)).symm).trans h1)
  choose f hf hf' using hw
  refine ⟨↾fun z ↦ f (e a z).1 (e a z).2, fun k ↦ ?_, fun g hg ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change f (e a (Γ.map (α k) z)).1 (e a (Γ.map (α k) z)).2 = β k z
    rw [he]
    obtain ⟨⟨w, x⟩, rfl⟩ := (e (X k)).symm.surjective z
    rw [Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (hf w k) x
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨⟨w, y⟩, rfl⟩ := (e a).symm.surjective z
    change g ((e a).symm (w, y)) =
      f (e a ((e a).symm (w, y))).1 (e a ((e a).symm (w, y))).2
    rw [Equiv.apply_symm_apply]
    have h2 := hf' w (↾fun y ↦ g ((e a).symm (w, y))) (fun k ↦ ?_)
    · exact ConcreteCategory.congr_hom h2 y
    · refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      have h1 := ConcreteCategory.congr_hom (hg k) ((e (X k)).symm (w, x))
      exact (congrArg g (he' (α k) (w, x))).symm.trans h1

namespace TypeProd

/-- The nerve of a functor from types to types that is naturally isomorphic to the product
with a fixed type preserves colimits indexed by every simplicial set. -/
theorem preservesColimitsOfShape_nerveMap_of_iso_prodLeft (K : SSet.{1}) {W : Type}
    {Γ : Type ⥤ Type} (e : Γ ≅ prodLeft W) : PreservesColimitsOfShape K (nerveMap Γ) :=
  preservesColimitsOfShape_nerveMap_of_prod K Γ (fun X ↦ (e.app X).toEquiv)
    (fun f z ↦ ConcreteCategory.congr_hom (e.hom.naturality f) z)

/-- Sets with the cartesian product are compatible with colimits indexed by every simplicial
set whose set of vertices is small: the nerve of the category of types has these colimits and
the product with a fixed type preserves them. -/
theorem isCompatibleWithColimitsOfShape_proj (K : SSet.{1}) [Small.{0} (K _⦋0⦌)] :
    IsCompatibleWithColimitsOfShape K (𝟙 _) proj := by
  refine (isCompatibleWithColimitsOfShape_id_iff K proj).2
    ⟨(hasColimitsOfShape_nerve_type K).of_iso underlyingIso, fun n i V G hG ↦ ?_⟩
  obtain ⟨Γ, ⟨e⟩, rfl⟩ := exists_iso_prodLeft_of_isTensorFunctor n i V G hG
  exact (preservesColimitsOfShape_nerveMap_of_iso_prodLeft K e).iso_comp_iso underlyingIso.symm
    underlyingIso

/-- Tensor functors of sets with the cartesian product exist: for every `n`, every index `i`
and all objects `V j`, `j ≠ i`, the nerve of the functor that sends a type `X` to the product
of the `n`-tuple with `X` in the place `i` and the types of the `V j` in the other places is
an `n`-fold tensor product in the variable `i`. -/
theorem exists_isTensorFunctor (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying proj : SSet.{1}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor proj (NFin.rho n) (NFin.fold n) i V
      G := by
  let W : {j : Fin n // j ≠ i} → Type := fun j ↦ nerveEquiv (underlyingIso.inv.app _ (V j))
  let L : (underlying proj : SSet.{1}) ⟶ fibre proj (NFin.pt n) :=
    underlyingIso.inv ≫ nerveMap (TypeFam.insertFunctor i W) ≫ (fibreIso n).hom
  have key : ∀ j : Fin n, L ≫ (fibreIso n).inv ≫
      nerveMap (Pi.eval (fun _ : Fin n => Type) j) ≫ underlyingIso.hom =
      underlyingIso.inv ≫
        nerveMap (TypeFam.insertFunctor i W ⋙ Pi.eval (fun _ : Fin n => Type) j) ≫
          underlyingIso.hom := by
    intro j
    rw [nerveMap_comp']
    simp [L]
  refine ⟨_, fun j ↦ (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) j) ≫
    underlyingIso.hom, (fibreIso n).inv ≫ nerveMap (piFunctor n) ≫ underlyingIso.hom, L,
    fun j ↦ isAssociatedFunctor_rho n j, isAssociatedFunctor_fold n, rfl, ?_, fun j ↦ ?_⟩
  · have h : L ≫ (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫
        underlyingIso.hom = 𝟙 _ := by
      rw [key, TypeFam.insertFunctor_comp_eval_self]
      have h1 : nerveMap (𝟭 Type) = 𝟙 (nerve Type) := rfl
      rw [h1, Category.id_comp, Iso.inv_hom_id]
    rw [h]
    exact areNaturallyEquivalent_refl _
  · have h : L ≫ (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) j.1) ≫
        underlyingIso.hom = const (V j) := by
      rw [key, TypeFam.insertFunctor_comp_eval_of_ne, nerveMap_const]
      have h1 : nerveEquiv.symm (W j) = underlyingIso.inv.app _ (V j) :=
        Equiv.symm_apply_apply nerveEquiv _
      have h2 : underlyingIso.hom.app _ (underlyingIso.inv.app _ (V j)) = V j :=
        congrFun (congrArg (fun φ : (underlying proj : SSet.{1}) ⟶ underlying proj ↦
          (φ.app (op ⦋0⦌) : _ → _)) underlyingIso.inv_hom_id) (V j)
      exact (congrArg (underlyingIso.inv ≫ ·) (const_comp _ _)).trans
        ((comp_const _ _).trans (congrArg const ((congrArg _ h1).trans h2)))
    rw [h]
    exact areNaturallyEquivalent_refl _

end TypeProd

end InfinityCat
