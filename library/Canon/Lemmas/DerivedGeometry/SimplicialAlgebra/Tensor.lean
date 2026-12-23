import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.PowerLifting
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Powers
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Tensors of simplicial algebras with simplicial sets

In degree `n` the tensor of `A` with `K` is the coproduct of copies of `A n` over the `n`-simplices
of `K`; maps out of it are maps from `K` to the mapping object.  It is cofibrant when `A` is, so
the tensors with simplices are powers in the opposite of the cofibrant algebras.

## Main definitions

* `DerivedGeometry.SimplicialAlgebra.tensor A K`,
  `DerivedGeometry.SimplicialAlgebra.tensorHomEquiv`.
* `DerivedGeometry.SimplicialAlgebra.Cofibrant k`: the cofibrant algebras, with
  `DerivedGeometry.SimplicialAlgebra.copowers k`, the powers of the opposite.

Original citation: Quillen, Homotopical algebra.
See more: Goerss and Schemmerhorn, Model categories and simplicial methods, arXiv:math/0609537,
Section 4.2, equation (4.2); Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 6.2; Riehl, Verity, The theory and practice of Reedy categories,
arXiv:1304.6871.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory Limits CoherentNerve

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k]

/-- The copies of an algebra indexed by the simplices of a simplicial set. -/
def tensor (A : SimplicialObject (CommAlgCat.{u} k)) (K : SSet.{u}) :
    SimplicialObject (CommAlgCat.{u} k) where
  obj n := ∐ fun _ : K.obj n => A.obj n
  map {n n'} θ := Sigma.desc fun a => A.map θ ≫ Sigma.ι (fun _ : K.obj n' => A.obj n') (K.map θ a)
  map_id n := Sigma.hom_ext _ _ fun a => by
    rw [Sigma.ι_desc, A.map_id, Category.id_comp, Category.comp_id, Functor.map_id_apply]
  map_comp {n n' n''} θ θ' := Sigma.hom_ext _ _ fun a => by
    rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, A.map_comp,
      Category.assoc, Functor.map_comp_apply]

variable {A B B' : SimplicialObject (CommAlgCat.{u} k)} {K : SSet.{u}}

/-- The copy of the algebra at a simplex. -/
def tensorι {n : SimplexCategoryᵒᵖ} (a : K.obj n) : A.obj n ⟶ (tensor A K).obj n :=
  Sigma.ι (fun _ : K.obj n => A.obj n) a

/-- Maps out of a level of a tensor agree when they agree on the copies. -/
theorem tensor_hom_ext {n : SimplexCategoryᵒᵖ} {C : CommAlgCat.{u} k}
    {f g : (tensor A K).obj n ⟶ C} (h : ∀ a : K.obj n, tensorι a ≫ f = tensorι a ≫ g) : f = g :=
  Sigma.hom_ext (f := fun _ : K.obj n => A.obj n) f g h

/-- An operator takes the copy at a simplex to that at its image. -/
theorem tensorι_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (a : K.obj n) :
    tensorι a ≫ (tensor A K).map θ = A.map θ ≫ tensorι (K.map θ a) :=
  Sigma.ι_desc (f := fun _ : K.obj n => A.obj n) _ a

/-- A map out of a level of a tensor. -/
def tensorDesc {n : SimplexCategoryᵒᵖ} {C : CommAlgCat.{u} k} (f : K.obj n → (A.obj n ⟶ C)) :
    (tensor A K).obj n ⟶ C :=
  Sigma.desc f

theorem tensorι_desc {n : SimplexCategoryᵒᵖ} {C : CommAlgCat.{u} k}
    (f : K.obj n → (A.obj n ⟶ C)) (a : K.obj n) : tensorι a ≫ tensorDesc f = f a :=
  Sigma.ι_desc (f := fun _ : K.obj n => A.obj n) f a

/-- A map out of a tensor, as a map of `K` into the mapping object. -/
def tensorHomEquiv : (tensor A K ⟶ B) ≃ (K ⟶ sHom A B) where
  toFun f :=
    { app := fun m => ↾fun a =>
        { app := fun l θ => tensorι (K.map θ a) ≫ f.app l
          naturality := fun {l l'} ρ θ => by
            change A.map ρ ≫ tensorι (K.map (θ ≫ ρ) a) ≫ f.app l' =
              (tensorι (K.map θ a) ≫ f.app l) ≫ B.map ρ
            rw [Category.assoc, ← f.naturality ρ, ← Category.assoc (tensorι _), tensorι_map,
              Category.assoc, Functor.map_comp_apply] }
      naturality := fun m m' ρ => by
        ext a
        refine Functor.functorHom_ext fun l θ => ?_
        change tensorι (K.map θ (K.map ρ a)) ≫ f.app l = tensorι (K.map (ρ ≫ θ) a) ≫ f.app l
        rw [Functor.map_comp_apply] }
  invFun h :=
    { app := fun n => tensorDesc fun a => (h.app n a).app n (𝟙 n)
      naturality := fun n n' ρ => tensor_hom_ext fun a => by
        rw [← Category.assoc, tensorι_map, Category.assoc, tensorι_desc, ← Category.assoc,
          tensorι_desc]
        have hh : (h.app n' (K.map ρ a)).app n' (𝟙 n') = (h.app n a).app n' ρ :=
          (Functor.HomObj.congr_app (NatTrans.naturality_apply h ρ a) n' (𝟙 n')).trans
            (congrArg ((h.app n a).app n') (Category.comp_id ρ))
        rw [hh]
        exact (congrArg (fun t => A.map ρ ≫ (h.app n a).app n' t) (Category.id_comp ρ).symm).trans
          ((h.app n a).naturality ρ (𝟙 n)) }
  left_inv f := by
    refine NatTrans.ext (funext fun n => tensor_hom_ext fun a => ?_)
    refine (tensorι_desc _ a).trans ?_
    change tensorι (K.map (𝟙 n) a) ≫ f.app n = _
    rw [Functor.map_id_apply]
  right_inv h := by
    ext m a
    refine Functor.functorHom_ext fun l θ => ?_
    refine (tensorι_desc _ _).trans ?_
    exact (Functor.HomObj.congr_app (NatTrans.naturality_apply h θ a) l (𝟙 l)).trans
      (congrArg ((h.app m a).app l) (Category.comp_id θ))

theorem tensorHomEquiv_comp (f : tensor A K ⟶ B) (g : B ⟶ B') :
    tensorHomEquiv (f ≫ g) = tensorHomEquiv f ≫ eHomWhiskerLeft SSet A g := by
  ext m a
  exact Functor.functorHom_ext fun _ _ => (Category.assoc _ _ _).symm

/-- The tensor of a cofibrant algebra is cofibrant. -/
theorem isCofibrant_tensor (hA : isCofibrant k A) (K : SSet.{u}) :
    isCofibrant k (tensor A K) := by
  intro E B π hπ f
  obtain ⟨l, -, hl⟩ := exists_sHom_lift hA (⊥ : K.Subcomplex)
    (fun n => hπ _ (MorphismProperty.monomorphisms.infer_property _))
    (u := SSet.Subcomplex.isInitialBot.to _) (v := tensorHomEquiv f)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨tensorHomEquiv.symm l, tensorHomEquiv.injective (by
    rw [tensorHomEquiv_comp, Equiv.apply_symm_apply, hl])⟩

variable (k) in
/-- The cofibrant simplicial algebras. -/
abbrev Cofibrant : Type (u + 1) := (isCofibrant k).FullSubcategory

variable (k) in
/-- The mapping objects of cofibrant algebras are Kan complexes. -/
theorem kanComplex_sHom_cofibrant (X Y : Cofibrant k) : SSet.KanComplex (sHom X Y) :=
  kanComplex_sHom X.property Y.obj

/-- The tensor with a simplex, in the cofibrant algebras. -/
def simplexTensor (X : Cofibrant k) (m : SimplexCategory) : Cofibrant k :=
  ⟨tensor X.obj (SSet.stdSimplex.obj m), isCofibrant_tensor X.property _⟩

/-- The universal simplex of maps into the tensor with a simplex. -/
def simplexTensorIncl (X : Cofibrant k) (m : SimplexCategory) :
    (sHom X (simplexTensor X m)).obj (op m) :=
  SSet.yonedaEquiv (tensorHomEquiv (𝟙 (tensor X.obj (SSet.stdSimplex.obj m))))

/-- Maps out of a tensor with a simplex are simplices of the mapping object. -/
theorem sComp_simplexTensorIncl {X Z : Cofibrant k} {m : SimplexCategory}
    (f : simplexTensor X m ⟶ Z) :
    sComp (simplexTensorIncl X m) (constSimplex f (op m)) =
      SSet.yonedaEquiv (tensorHomEquiv f.hom) :=
  Functor.functorHom_ext fun l _ =>
    congrArg (· ≫ f.hom.app l) (Category.comp_id _)

/-- The composite of simplices in the opposite category is the composite the other way round. -/
theorem sComp_op {C : Type*} [Category C] [SimplicialCategory C] {X Y Z : Cᵒᵖ}
    {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) :
    sComp x y = sComp (C := C) (X := Z.unop) (Y := Y.unop) (Z := X.unop) y x :=
  rfl

variable (k) in
/-- **The tensors with simplices are powers in the opposite of the cofibrant algebras.** -/
def copowers : Powers (Cofibrant k)ᵒᵖ where
  pow Y m := op (simplexTensor Y.unop m)
  ev Y m := simplexTensorIncl Y.unop m
  bijective X Y m := by
    have : (fun f : X ⟶ op (simplexTensor Y.unop m) =>
        sComp (C := (Cofibrant k)ᵒᵖ) (X := X) (Y := op (simplexTensor Y.unop m)) (Z := Y)
          (constSimplex f (op m)) (simplexTensorIncl Y.unop m)) =
        fun f => SSet.yonedaEquiv (tensorHomEquiv f.unop.hom) :=
      funext fun f => sComp_simplexTensorIncl f.unop
    rw [this]
    exact ((SSet.yonedaEquiv.bijective.comp tensorHomEquiv.bijective).comp
      (isCofibrant k).fullyFaithfulι.homEquiv.bijective).comp Quiver.Hom.opEquiv.symm.bijective

end DerivedGeometry.SimplicialAlgebra
