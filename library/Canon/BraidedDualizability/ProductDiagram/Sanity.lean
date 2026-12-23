/-
Tests for diagrams of bimodule functors and bimodule transformations on products of bimodule
categories, and for their case of centered bimodule categories.
-/
import Canon.BraidedDualizability.ProductDiagram
import Canon.Lemmas.BraidedDualizability.CenteredForget
import Canon.Lemmas.BraidedDualizability.CenteredProductFunctor
import Canon.Lemmas.BraidedDualizability.FamilyIdentityProduct
import Canon.Lemmas.BraidedDualizability.PlaneNotProduct
import Canon.Lemmas.BraidedDualizability.VectIdentityProduct
import Canon.Lemmas.PrTensor.HCompositeScalar
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.PrTensor.ExternalProduct.Sanity
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Tests for product diagrams

* The functors of a product diagram are products of functors, and constant diagrams give
  products of functors back.
* A diagram with one arrow is a product exactly when its transformation is a product of
  transformations through some comparison isomorphisms.
* Products of all functors in two diagrams extend to a product of the diagrams. So the
  products of 3-morphisms extend to the monoidal product of 3- and 4-morphisms as one functor
  of two variables, and every product diagram is that functor evaluated on the two diagrams.
* The product of two diagrams is one isomorphism class of diagrams: products of the same pair
  are isomorphic and whatever is isomorphic to a product is a product.
* Product diagrams restrict along functors and send to identities what the factors send to
  identities.
* On centered bimodules the notion is the monoidal product of 3- and 4-morphisms: every product
  of two diagrams of centered bimodule functors is itself one of centered bimodule functors,
  and products of their functors extend to products of the diagrams.
* Tensoring with two morphisms has tensoring with their product as its product.
* On families of vector spaces a scalar in every degree is a 4-morphism; the product of two of
  them is `f s * g t` in degree `(s, t)`, the first factor in the first place.
* A scalar as the one arrow of a diagram is a product of identities exactly when it is not zero.
* On scalars the product is multiplication; on the identity centered bimodule of the vector
  spaces this is an equivalence, so scalars other than `1` are no products of identities.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

section General

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B} {M N : BimodCatB A₁ B₁} {M' N' : BimodCatB A₂ B₂}
  {Q R : BimodCatB A B} {E : BimodCatB.ExternalProduct M M' TA TB Q}
  {E' : BimodCatB.ExternalProduct N N' TA TB R}
  {J : Type*} [Category J] {Φ₁ : J ⥤ (M ⟶ N)} {Φ₂ : J ⥤ (M' ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ R)}

/-- Each functor of a product diagram is a product of those of the two diagrams. -/
theorem IsProductDiagram.isProductFunctor_obj (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃) (j : J) :
    BimodCatB.IsProductFunctor E E' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j) :=
  h.elim fun e he => ⟨e j, (he (𝟙 j)).1⟩

/-- The notion for single functors back: on a category with an object, constant diagrams
form a product diagram exactly when the functor is a product of the other two. -/
theorem isProductDiagram_const_iff (J : Type*) [Category J] [Nonempty J] (F : M ⟶ N)
    (G : M' ⟶ N') (H : Q ⟶ R) :
    IsProductDiagram E E' ((Functor.const J).obj F) ((Functor.const J).obj G)
        ((Functor.const J).obj H) ↔
      BimodCatB.IsProductFunctor E E' F G H :=
  ⟨fun h => h.isProductFunctor_obj (Classical.arbitrary J),
    fun ⟨e, he⟩ => ⟨fun _ => e, fun _ => BimodCatB.isProductTransformation_id he⟩⟩

/-- A diagram with one arrow is a product exactly when its transformation is a product of the
two transformations through some comparison isomorphisms at its source and at its target. -/
theorem isProductDiagram_mk₁_iff {F F' : M ⟶ N} {G G' : M' ⟶ N'} {H H' : Q ⟶ R}
    (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') :
    IsProductDiagram E E' (ComposableArrows.mk₁ α) (ComposableArrows.mk₁ β)
        (ComposableArrows.mk₁ γ) ↔
      ∃ e e', BimodCatB.IsProductTransformation E E' (F := F) (F' := F') (G := G) (G' := G')
        (H := H) (H' := H') e e' α β γ := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e 0, e 1, he (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩
  · rintro ⟨e, e', h⟩
    refine ⟨fun j => match j with
      | 0 => e
      | 1 => e', fun {i j} s => ?_⟩
    match i, j, s with
    | 0, 0, _ => exact BimodCatB.isProductTransformation_id h.1
    | 0, 1, _ => exact h
    | 1, 0, s => exact absurd (leOfHom s) (by decide)
    | 1, 1, _ => exact BimodCatB.isProductTransformation_id h.2.1

/-- The product of diagrams is functorial: products of all their functors are the functors of
exactly one product of the diagrams through given comparisons, so of some product. -/
theorem exists_isProductDiagram (Φ₁ : J ⥤ (M ⟶ N)) (Φ₂ : J ⥤ (M' ⟶ N')) (H : J → (Q ⟶ R))
    (h : ∀ j, BimodCatB.IsProductFunctor E E' (Φ₁.obj j) (Φ₂.obj j) (H j)) :
    ∃ Φ₃ : J ⥤ (Q ⟶ R), Φ₃.obj = H ∧ IsProductDiagram E E' Φ₁ Φ₂ Φ₃ := by
  choose e he using h
  choose γ hγ using fun {i j : J} (s : i ⟶ j) =>
    (he i).exists_isProductTransformation (he j) (Φ₁.map s) (Φ₂.map s)
  refine ⟨{ obj := H
            map := fun s => γ s
            map_id := fun j => (hγ (𝟙 j)).unique ?_
            map_comp := fun s t => (hγ (s ≫ t)).unique ?_ }, rfl, e, fun s => hγ s⟩
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact BimodCatB.isProductTransformation_id (he j)
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact (hγ s).comp (hγ t)

/-- The monoidal product of 3- and 4-morphisms: if every two bimodule functors have a product
then one functor of two variables is the product diagram of the two projections. -/
theorem exists_productFunctor_of_two_variables
    (h : ∀ (F : M ⟶ N) (G : M' ⟶ N'), ∃ H : Q ⟶ R, BimodCatB.IsProductFunctor E E' F G H) :
    ∃ P : (M ⟶ N) × (M' ⟶ N') ⥤ (Q ⟶ R),
      IsProductDiagram E E' (CategoryTheory.Prod.fst (M ⟶ N) (M' ⟶ N'))
        (CategoryTheory.Prod.snd (M ⟶ N) (M' ⟶ N')) P := by
  choose H hH using h
  obtain ⟨P, -, hP⟩ := exists_isProductDiagram (E := E) (E' := E')
    (CategoryTheory.Prod.fst (M ⟶ N) (M' ⟶ N')) (CategoryTheory.Prod.snd (M ⟶ N) (M' ⟶ N'))
    (fun p => H p.1 p.2) fun p => hH p.1 p.2
  exact ⟨P, hP⟩

/-- Product diagrams restrict along functors of the shapes. -/
theorem IsProductDiagram.comp_functor (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃) {J' : Type*}
    [Category J'] (K : J' ⥤ J) : IsProductDiagram E E' (K ⋙ Φ₁) (K ⋙ Φ₂) (K ⋙ Φ₃) :=
  h.elim fun e he => ⟨fun j => e (K.obj j), fun s => he (K.map s)⟩

/-- A product diagram takes to the identity every endomorphism that the two diagrams take
to identities: its source and its target are compared through one family. -/
theorem IsProductDiagram.map_eq_id (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃) {j : J} (s : j ⟶ j)
    (h₁ : Φ₁.map s = 𝟙 (Φ₁.obj j)) (h₂ : Φ₂.map s = 𝟙 (Φ₂.obj j)) :
    Φ₃.map s = 𝟙 (Φ₃.obj j) := by
  obtain ⟨e, he⟩ := h
  have w := he s
  rw [h₁, h₂] at w
  exact w.unique (BimodCatB.isProductTransformation_id w.1)

/-- The product of two diagrams is unique: two products of the same pair are isomorphic as
diagrams of bimodule functors and bimodule transformations. -/
theorem IsProductDiagram.nonempty_iso {Φ₃' : J ⥤ (Q ⟶ R)} (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃)
    (h' : IsProductDiagram E E' Φ₁ Φ₂ Φ₃') : Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  choose η hη using fun j => (he (𝟙 j)).1.exists_iso (he' (𝟙 j)).1
  refine ⟨NatIso.ofComponents η fun {i j} s => ?_⟩
  have := R.isLocallyPresentable
  refine Subtype.ext (E.isDeligneKellyProduct.natTrans_ext
    (BimodCatB.Hom.isCocontinuousLinear _) (BimodCatB.Hom.isCocontinuousLinear _) fun m n => ?_)
  have hnext := (he' s).2.2 m n
  rw [BimodCatB.Hom.comp_val_app, BimodCatB.Hom.comp_val_app, hη, hη, ← Category.assoc,
    (he s).2.2 m n]
  simp only [Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp]
  simp only [← Category.assoc]
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  exact hnext.symm

/-- A diagram that is isomorphic to a product of two diagrams is a product of them. -/
theorem IsProductDiagram.of_iso {Φ₃' : J ⥤ (Q ⟶ R)} (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃)
    (φ : Φ₃' ≅ Φ₃) : IsProductDiagram E E' Φ₁ Φ₂ Φ₃' := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun j m n => BimodCatB.Hom.appIso (φ.app j) ((E.functor.obj m).obj n) ≪≫ e j m n,
    fun {i j} s => ⟨(he s).1.appIso_trans (φ.app i), (he s).2.1.appIso_trans (φ.app j),
      fun m n => ?_⟩⟩
  have hs : (Φ₃'.map s).1.app ((E.functor.obj m).obj n) ≫
      (φ.hom.app j).1.app ((E.functor.obj m).obj n) =
      (φ.hom.app i).1.app ((E.functor.obj m).obj n) ≫
        (Φ₃.map s).1.app ((E.functor.obj m).obj n) := by
    rw [← BimodCatB.Hom.comp_val_app, ← BimodCatB.Hom.comp_val_app, φ.hom.naturality s]
  simp only [Iso.trans_hom, BimodCatB.Hom.appIso, Iso.app_hom]
  rw [← Category.assoc, hs, Category.assoc, (he s).2.2 m n, Category.assoc]

/-- The products of a pair of diagrams are one isomorphism class. -/
theorem IsProductDiagram.iff_nonempty_iso {Φ₃' : J ⥤ (Q ⟶ R)}
    (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃) :
    IsProductDiagram E E' Φ₁ Φ₂ Φ₃' ↔ Nonempty (Φ₃ ≅ Φ₃') :=
  ⟨h.nonempty_iso, fun ⟨φ⟩ => h.of_iso φ.symm⟩

/-- Every product diagram is, up to isomorphism, the product functor of two variables
evaluated on its two factors. -/
theorem IsProductDiagram.nonempty_iso_prod' {P : (M ⟶ N) × (M' ⟶ N') ⥤ (Q ⟶ R)}
    (hP : IsProductDiagram E E' (CategoryTheory.Prod.fst (M ⟶ N) (M' ⟶ N'))
      (CategoryTheory.Prod.snd (M ⟶ N) (M' ⟶ N')) P)
    (h : IsProductDiagram E E' Φ₁ Φ₂ Φ₃) : Nonempty (Φ₃ ≅ Φ₁.prod' Φ₂ ⋙ P) :=
  h.nonempty_iso (hP.comp_functor (Φ₁.prod' Φ₂))

/-- Scalars multiply: the scalars `f z` of `M` and `g z` of `M'` have as product the scalars
`f z * g z` of `Q`. -/
theorem isProductDiagram_scalarDiagram (E : BimodCatB.ExternalProduct M M' TA TB Q) {G : Type*}
    [Monoid G] (f g : G →* k) :
    IsProductDiagram E E (BimodCatB.scalarDiagram M f) (BimodCatB.scalarDiagram M' g)
      (BimodCatB.scalarDiagram Q (f * g)) :=
  ⟨fun _ _ _ => Iso.refl _,
    fun z => BimodCatB.isProductTransformation_scalar E (f z) (g z)⟩

/-- The value on scalars: scalars `h z` that are the product of the scalars `f z` and `g z`
have `h z = f z * g z`, as soon as some object `m ⊠ m'` is not zero. -/
theorem IsProductDiagram.eq_mul_of_scalarDiagram {G : Type*}
    [Monoid G] {f g h : G →* k}
    (H : IsProductDiagram E E (BimodCatB.scalarDiagram M f)
      (BimodCatB.scalarDiagram M' g) (BimodCatB.scalarDiagram Q h))
    (m : M.carrier) (m' : M'.carrier)
    (h0 : ¬ Limits.IsZero ((E.functor.obj m).obj m')) : h = f * g := by
  obtain ⟨e, he⟩ := H
  let x := (E.functor.obj m).obj m'
  ext z
  have hl : (E.functor.obj m).map (g z • 𝟙 m') = g z • 𝟙 x :=
    (((E.isDeligneKellyProduct.isCocontinuousBilinear.1 m).2.1).map_smul
      (𝟙 m') (g z)).trans (congrArg (g z • ·) ((E.functor.obj m).map_id m'))
  have hr : (E.functor.map (f z • 𝟙 m)).app m' = f z • 𝟙 x :=
    (((E.isDeligneKellyProduct.isCocontinuousBilinear.2 m').2.1).map_smul
      (𝟙 m) (f z)).trans
        (congrArg (f z • ·) ((E.functor.flip.obj m').map_id m))
  let t : x ≅ x := e PUnit.unit m m'
  have w : (h z • 𝟙 x) ≫ t.hom =
      t.hom ≫ (E.functor.map (f z • 𝟙 m)).app m' ≫ (E.functor.obj m).map (g z • 𝟙 m') :=
    (he (i := PUnit.unit) (j := PUnit.unit) z).2.2 m m'
  rw [hl, hr, Linear.smul_comp, Category.id_comp, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, smul_smul] at w
  by_contra hne
  have hz : (h z - f z * g z) • t.hom = 0 := by
    rw [sub_smul, w, mul_comm, sub_self]
  rcases smul_eq_zero.1 hz with h1 | h1
  · exact hne (sub_eq_zero.1 h1)
  · refine h0 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    rw [← t.hom_inv_id, h1, Limits.zero_comp]

/-- Example on non-identity functors: in a product `T` of braided tensor categories, tensoring
with `f` and tensoring with `g` have tensoring with `f ⊠ g` as their product diagram. -/
theorem isProductDiagram_mk₁_tensorRightHom {A₁ A₂ A : BrTensCat k}
    (T : BrTensCat.Product A₁ A₂ A) {v v' : A₁.carrier} {w w' : A₂.carrier} (f : v ⟶ v')
    (g : w ⟶ w') :
    IsProductDiagram (BimodCatB.ExternalProduct.ofProduct T.toTensCatProduct)
      (BimodCatB.ExternalProduct.ofProduct T.toTensCatProduct)
      (ComposableArrows.mk₁ (BimodCatB.tensorRightHomMap f))
      (ComposableArrows.mk₁ (BimodCatB.tensorRightHomMap g))
      (ComposableArrows.mk₁ (BimodCatB.tensorRightHomMap (T.functor.map (Prod.mkHom f g :
        ((v, w) : A₁.carrier × A₂.carrier) ⟶ (v', w'))))) :=
  (isProductDiagram_mk₁_iff _ _ _).2
    ⟨_, _, BimodCatB.isProductTransformation_tensorRightHomMap T f g⟩

end General

section Centered

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg X Y}
  {C' D' : CentralAlg X' Y'} {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {PC : CentralAlg.Product C C' PX PY CC}
  {PD : CentralAlg.Product D D' PX PY DD} {M N : CenteredBimod C D}
  {M' N' : CenteredBimod C' D'} {Q R : CenteredBimod CC DD}
  {E : CenteredBimod.Product M M' PC PD Q} {E' : CenteredBimod.Product N N' PC PD R}

/-- The case of the source: between products of centered bimodules, every product of two diagrams
of centered bimodule functors is itself a diagram of centered bimodule functors, so of 3- and
4-morphisms of the Morita theory of braided tensor categories. -/
theorem IsProductDiagram.exists_centered {J : Type*} [Category J] {Φ₁ : J ⥤ (M ⟶ N)}
    {Φ₂ : J ⥤ (M' ⟶ N')} {Φ₃ : J ⥤ (Q.toBimodCatB ⟶ R.toBimodCatB)}
    (h : IsProductDiagram E.toExternalProduct E'.toExternalProduct (Φ₁ ⋙ centeredForget M N)
      (Φ₂ ⋙ centeredForget M' N') Φ₃) :
    ∃ Ψ : J ⥤ (Q ⟶ R), Ψ ⋙ centeredForget Q R = Φ₃ := by
  choose K hK using fun j => exists_centeredHom_of_isProductFunctor E E' (Φ₁.obj j) (Φ₂.obj j)
    (Φ₃.obj j) (h.isProductFunctor_obj j)
  obtain ⟨o, g, hid, hcomp⟩ := Φ₃
  obtain rfl : o = fun j => (K j).toHom := funext fun j => (hK j).symm
  exact ⟨{ obj := K, map := fun s => g s, map_id := hid, map_comp := hcomp }, rfl⟩

/-- On products of centered bimodules, centered bimodule functors that are products of those of
two diagrams form a product diagram of 3- and 4-morphisms. -/
theorem exists_centered_isProductDiagram {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ N))
    (Φ₂ : J ⥤ (M' ⟶ N')) (H : J → (Q ⟶ R))
    (h : ∀ j, BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct
      (Φ₁.obj j).toHom (Φ₂.obj j).toHom (H j).toHom) :
    ∃ Φ₃ : J ⥤ (Q ⟶ R), Φ₃.obj = H ∧
      IsProductDiagram E.toExternalProduct E'.toExternalProduct (Φ₁ ⋙ centeredForget M N)
        (Φ₂ ⋙ centeredForget M' N') (Φ₃ ⋙ centeredForget Q R) := by
  obtain ⟨⟨o, g, hid, hcomp⟩, ho, e, he⟩ := exists_isProductDiagram
    (E := E.toExternalProduct) (E' := E'.toExternalProduct) (Φ₁ ⋙ centeredForget M N)
    (Φ₂ ⋙ centeredForget M' N') (fun j => (H j).toHom) h
  obtain rfl : o = fun j => (H j).toHom := ho
  exact ⟨{ obj := H, map := fun s => g s, map_id := hid, map_comp := hcomp }, rfl, e, he⟩

/-- For two 4-morphisms: products of their centered sources and targets carry a 4-morphism
that is their product. -/
theorem exists_isProductDiagram_mk₁ {F F' : M ⟶ N} {G G' : M' ⟶ N'} {H H' : Q ⟶ R}
    (h : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom G.toHom
      H.toHom)
    (h' : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F'.toHom G'.toHom
      H'.toHom)
    (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', IsProductDiagram E.toExternalProduct E'.toExternalProduct
      (ComposableArrows.mk₁ (X₀ := F.toHom) (X₁ := F'.toHom) α)
      (ComposableArrows.mk₁ (X₀ := G.toHom) (X₁ := G'.toHom) β)
      (ComposableArrows.mk₁ (X₀ := H.toHom) (X₁ := H'.toHom) γ) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨γ, hγ⟩ := he.exists_isProductTransformation he' α β
  exact ⟨γ, (isProductDiagram_mk₁_iff (F := F.toHom) (F' := F'.toHom) (G := G.toHom)
    (G' := G'.toHom) (H := H.toHom) (H' := H'.toHom) α β γ).2 ⟨e, e', hγ⟩⟩

end Centered

section Vect

open MonoidalCategory

variable (k : Type u) [Field k]

/-- Example and value: on the vector spaces the scalars `h z` are the product of the scalars
`f z` and `g z` exactly when `h z = f z * g z`. -/
theorem isProductDiagram_scalarDiagram_vect_iff {G : Type*} [Monoid G] (f g h : G →* k) :
    IsProductDiagram (vectIdentityProduct k).toExternalProduct
        (vectIdentityProduct k).toExternalProduct (BimodCatB.scalarDiagram _ f)
        (BimodCatB.scalarDiagram _ g) (BimodCatB.scalarDiagram _ h) ↔
      h = f * g :=
  ⟨fun H => H.eq_mul_of_scalarDiagram (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) fun hz =>
      PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
        (hz.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm),
    fun H => H ▸ isProductDiagram_scalarDiagram _ f g⟩

/-- Non-example: all scalars of the identity functor of the vector spaces are not the product
of constant diagrams, although each functor of the diagrams is a product. -/
theorem not_isProductDiagram_const_scalarDiagram_vect :
    ¬ IsProductDiagram (vectIdentityProduct k).toExternalProduct
      (vectIdentityProduct k).toExternalProduct
      ((Functor.const (SingleObj k)).obj (𝟙 _)) ((Functor.const (SingleObj k)).obj (𝟙 _))
      (BimodCatB.scalarDiagram _ (MonoidHom.id k)) := fun H =>
  zero_ne_one (CenteredBimod.scalar_injective
    (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
    (PrTensorLemmas.id_moduleCat_unit_ne_zero k)
    ((H.map_eq_id (j := PUnit.unit) (0 : k) rfl rfl).trans (CenteredBimod.scalar_one _).symm))

/-- One family of comparisons serves the whole diagram: an invertible scalar other than `1`
is not the product of two identity transformations through one comparison at its source and
target. -/
theorem not_isProductDiagram_const_scalarDiagram_units_vect {z : kˣ} (hz : z ≠ 1) :
    ¬ IsProductDiagram (vectIdentityProduct k).toExternalProduct
      (vectIdentityProduct k).toExternalProduct
      ((Functor.const (SingleObj kˣ)).obj (𝟙 _)) ((Functor.const (SingleObj kˣ)).obj (𝟙 _))
      (BimodCatB.scalarDiagram _ (Units.coeHom k)) := fun H =>
  hz (Units.ext (CenteredBimod.scalar_injective
    (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
    (PrTensorLemmas.id_moduleCat_unit_ne_zero k)
    ((H.map_eq_id (j := PUnit.unit) z rfl rfl).trans (CenteredBimod.scalar_one _).symm)))

/-- Non-example on functors: tensoring the vector spaces with the plane is no product of two
identity functors, in diagrams of any shape with an object. -/
theorem not_isProductDiagram_const_plane_vect (J : Type*) [Category J] [Nonempty J] :
    ¬ IsProductDiagram (vectIdentityProduct k).toExternalProduct
      (vectIdentityProduct k).toExternalProduct ((Functor.const J).obj (𝟙 _))
      ((Functor.const J).obj (𝟙 _))
      ((Functor.const J).obj
        (BimodCatB.tensorRightHom (BrTensCat.vect k) (ModuleCat.of k (k × k)))) := fun H =>
  vect_plane_not_isProductFunctor k ((isProductDiagram_const_iff J _ _ _).1 H)

/-- The arrows between different objects are compared: a scalar `c` from the identity functor to
itself, as a diagram with one arrow, is a product of two identity transformations exactly when it
is not zero.  An invertible one is absorbed by the comparisons at the two ends, zero is not. -/
theorem isProductDiagram_mk₁_scalar_vect_iff (c : k) :
    IsProductDiagram (vectIdentityProduct k).toExternalProduct
        (vectIdentityProduct k).toExternalProduct
        (ComposableArrows.mk₁ (X₀ := 𝟙 _) (X₁ := 𝟙 _) (𝟙 (𝟙 _)))
        (ComposableArrows.mk₁ (X₀ := 𝟙 _) (X₁ := 𝟙 _) (𝟙 (𝟙 _)))
        (ComposableArrows.mk₁ (X₀ := 𝟙 _) (X₁ := 𝟙 _) (BimodCatB.scalar _ c)) ↔
      c ≠ 0 := by
  let E := (vectIdentityProduct k).toExternalProduct
  rw [isProductDiagram_mk₁_iff]
  constructor
  · rintro ⟨e, e', he⟩ rfl
    obtain ⟨m, n, hmn⟩ : ∃ m n, ¬ Limits.IsZero ((E.functor.obj m).obj n) :=
      ⟨𝟙_ (ModuleCat.{u} k), 𝟙_ (ModuleCat.{u} k), fun hz =>
        PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
          (hz.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm)⟩
    let x := (E.functor.obj m).obj n
    let t : x ≅ x := e m n
    let t' : x ≅ x := e' m n
    have w : ((0 : k) • 𝟙 x) ≫ t'.hom =
        t.hom ≫ (E.functor.map (𝟙 m)).app n ≫ (E.functor.obj m).map (𝟙 n) := he.2.2 m n
    rw [zero_smul, Limits.zero_comp, CategoryTheory.Functor.map_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at w
    exact hmn ((Limits.IsZero.iff_id_eq_zero x).2 (by rw [← t.hom_inv_id, ← w, Limits.zero_comp]))
  · intro hc
    refine ⟨fun m n => PrTensorLemmas.unitSmulIso (Units.mk0 c hc) _, fun _ _ => Iso.refl _,
      isProductVia_unitSmul E (Units.mk0 c hc), isProductVia_refl E, fun m n => ?_⟩
    change (c • 𝟙 ((E.functor.obj m).obj n)) ≫ 𝟙 _ =
      (c • 𝟙 ((E.functor.obj m).obj n)) ≫ (E.functor.map (𝟙 _)).app _ ≫
        (E.functor.obj _).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]

end Vect

section Families

open MonoidalCategory FamilyDual

attribute [local instance] famPreadditive famLinear

variable {k : Type u} [Field k] {S T : Type u} {G : Type*} [Monoid G]

/-- Example and value: on the families indexed by `S` and by `T`, the product of the scalars
`f z s` and `g z t` is `f z s * g z t` in degree `(s, t)`, and nothing else. -/
theorem isProductDiagram_famScalarDiagram_iff (f : G →* (S → k)) (g : G →* (T → k))
    (h : G →* (S × T → k)) :
    IsProductDiagram (famIdentityProduct k S T).toExternalProduct
        (famIdentityProduct k S T).toExternalProduct (famScalarDiagram f ⋙ centeredForget _ _)
        (famScalarDiagram g ⋙ centeredForget _ _) (famScalarDiagram h ⋙ centeredForget _ _) ↔
      ∀ z r, h z r = f z r.1 * g z r.2 := by
  let E := (famIdentityProduct k S T).toExternalProduct
  constructor
  · rintro ⟨e, he⟩ z r
    let m : Fam k S := 𝟙_ _
    let n : Fam k T := 𝟙_ _
    let x : ModuleCat.{u} k := m r.1 ⊗ n r.2
    let t : x ≅ x :=
      ⟨(e PUnit.unit m n).hom r, (e PUnit.unit m n).inv r,
        congrFun (e PUnit.unit m n).hom_inv_id r, congrFun (e PUnit.unit m n).inv_hom_id r⟩
    have w : (h z r • 𝟙 x) ≫ t.hom =
        t.hom ≫ ((f z r.1 • 𝟙 (m r.1)) ⊗ₘ 𝟙 (n r.2)) ≫ (𝟙 (m r.1) ⊗ₘ (g z r.2 • 𝟙 (n r.2))) :=
      congrFun ((he (i := PUnit.unit) (j := PUnit.unit) z).2.2 m n) r
    have hfg : ((f z r.1 • 𝟙 (m r.1)) ⊗ₘ 𝟙 (n r.2)) ≫ (𝟙 (m r.1) ⊗ₘ (g z r.2 • 𝟙 (n r.2))) =
        (f z r.1 * g z r.2) • 𝟙 x := by
      simp [x, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, smul_smul,
        mul_comm]
    rw [hfg, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id] at w
    have hz : (h z r - f z r.1 * g z r.2) • t.hom = 0 := by rw [sub_smul, w, sub_self]
    rcases smul_eq_zero.1 hz with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd (((Limits.IsZero.iff_id_eq_zero x).2
        (by rw [← t.hom_inv_id, h1, Limits.zero_comp])).of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm)
        (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k)
  · intro hh
    refine ⟨fun _ _ _ => Iso.refl _, fun z => ⟨isProductVia_refl E, isProductVia_refl E,
      fun (m : Fam k S) (n : Fam k T) => funext fun r => ?_⟩⟩
    change (h z r • 𝟙 (m r.1 ⊗ n r.2)) ≫ 𝟙 _ =
      𝟙 _ ≫ ((f z r.1 • 𝟙 (m r.1)) ⊗ₘ 𝟙 (n r.2)) ≫ (𝟙 (m r.1) ⊗ₘ (g z r.2 • 𝟙 (n r.2)))
    simp [hh z r, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, smul_smul,
      mul_comm]

/-- Non-example on two points: scalars that follow the degree in the first factor are not the
product when they are read in the degree of the second. -/
theorem not_isProductDiagram_famScalarDiagram_snd (k : Type u) [Field k] :
    ¬ IsProductDiagram (famIdentityProduct k (ULift.{u} Bool) (ULift.{u} Bool)).toExternalProduct
      (famIdentityProduct k (ULift.{u} Bool) (ULift.{u} Bool)).toExternalProduct
      (famScalarDiagram (MonoidHom.pi fun s => if s.down then MonoidHom.id k else 1) ⋙
        centeredForget _ _)
      (famScalarDiagram 1 ⋙ centeredForget _ _)
      (famScalarDiagram (MonoidHom.pi fun r => if r.2.down then MonoidHom.id k else 1) ⋙
        centeredForget _ _) :=
  fun H => by
  have w := (isProductDiagram_famScalarDiagram_iff _ _ _).1 H 0 (⟨true⟩, ⟨false⟩)
  exact one_ne_zero (α := k) ((show (1 : k) = 0 * 1 from w).trans (mul_one 0))

end Families

end BraidedDualizability
