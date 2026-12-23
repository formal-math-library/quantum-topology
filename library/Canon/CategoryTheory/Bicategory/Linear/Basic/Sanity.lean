import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.ArrowConjunction
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Algebras
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.Bicategory.RingBicatAlgebra
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyLinear
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.DeligneMonoidal.ZeroCategory
import Canon.Lemmas.Semisimple.AdditiveExtension
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for linear bicategories and the bicategory of finite semisimple categories

* The finite-dimensional vector spaces have finite-dimensional spaces of morphisms, all vector
  spaces do not.
* The locally linear bicategories are the linear ones with finite-dimensional spaces of
  2-morphisms. The finite semisimple categories over a field form one, with zero 1-morphisms and a
  zero object. The one-object bicategory of a linear monoidal category is locally linear exactly if
  its spaces of morphisms are finite-dimensional.
* The objects of `FinSemisimpleLinCat k` are, up to linear equivalence, the categories of modules
  over semisimple algebras, its 1-morphisms the tensor products with bimodules. The 1-morphisms from
  the category of finite-dimensional vector spaces to itself form a category equivalent to it.
* All vector spaces, the modules over the dual numbers and a single object with scalar morphisms
  do not form an object; complex conjugation is no 1-morphism.
* A pseudofunctor is locally linear exactly if its functors between the categories of 1-morphisms
  are linear. Complex conjugation and the product of bits give pseudofunctors that are not.
-/

namespace CategoryTheory.Linear.HomFinite.Sanity

universe u

/-- The morphisms between two finite-dimensional vector spaces form a finite-dimensional one. -/
theorem homFinite_fgModuleCat (k : Type u) [Field k] : Linear.HomFinite k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance

/-- The morphisms from the line to the space of all polynomials form an infinite-dimensional
space. -/
theorem not_homFinite_moduleCat (k : Type u) [Field k] :
    ¬ Linear.HomFinite k (ModuleCat.{u} k) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (Polynomial k))
  have e : (ModuleCat.of k k ⟶ ModuleCat.of k (Polynomial k)) ≃ₗ[k] Polynomial k :=
    (ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k _)
  exact Polynomial.not_finite (R := k) (Module.Finite.equiv e)

end CategoryTheory.Linear.HomFinite.Sanity

namespace CategoryTheory.FinSemisimpleLinCat.Sanity

open Limits MonoidalCategory Bicategory

universe w v u u'

section Objects

variable (k : Type u) [Field k] {k' : Type w} [Field k']

/-- The finite-dimensional vector spaces over `k`, the distinguished object. -/
abbrev vect : FinSemisimpleLinCat.{u, u, u + 1} k where
  carrier := FGModuleCat.{u} k
  homFinite := ⟨fun _ _ => inferInstance⟩
  finiteSemisimple := isFiniteSemisimpleCategory_fgModuleCat k

/-- The right modules of finite dimension over a finite-dimensional semisimple algebra form an
object, and every object is linearly equivalent to one of these. -/
theorem exists_semisimpleAlgebra (C : FinSemisimpleLinCat.{u, u, u + 1} k) :
    ∃ (A : Morita.FinAlg k) (_ : IsSemisimpleRing A.toAlg2.carrier) (F : C ⟶ modules A),
      F.functor.IsEquivalence :=
  exists_equivalence_modules C

/-- Tensoring with a finite-dimensional bimodule gives, up to isomorphism, every 1-morphism
between the modules over two semisimple algebras. -/
theorem exists_bimodule {A B : Morita.FinAlg k} [IsSemisimpleRing A.toAlg2.carrier]
    [IsSemisimpleRing B.toAlg2.carrier] (F : modules A ⟶ modules B) :
    ∃ M : A ⟶ B, Nonempty (tensorBimodule M ≅ F) :=
  exists_iso_tensorBimodule F

/-- All vector spaces do not form an object, even up to linear equivalence. -/
theorem not_exists_equivalence_moduleCat :
    ¬ ∃ (C : FinSemisimpleLinCat.{u, v, w} k) (F : C ⥤ ModuleCat.{u} k) (_ : F.Additive),
      F.Linear k ∧ F.IsEquivalence := by
  rintro ⟨C, F, _, _, _⟩
  refine Linear.HomFinite.Sanity.not_homFinite_moduleCat k ⟨fun X Y => ?_⟩
  have := C.homFinite.finiteDimensional_hom (F.objPreimage X) (F.objPreimage Y)
  let e : (F.objPreimage X ⟶ F.objPreimage Y) ≃ₗ[k]
      (F.obj (F.objPreimage X) ⟶ F.obj (F.objPreimage Y)) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  have := Module.Finite.equiv e
  exact Module.Finite.equiv (Linear.homCongr k (F.objObjPreimageIso X) (F.objObjPreimageIso Y))

/-- Every object has finite biproducts, a zero object among them. -/
theorem hasFiniteBiproducts (C : FinSemisimpleLinCat.{w, v, u} k') : HasFiniteBiproducts C :=
  inferInstance

/-- Every monomorphism in a finite semisimple category splits. -/
theorem isSplitMono (C : FinSemisimpleLinCat.{w, v, u} k') {X Y : C} (f : X ⟶ Y) [Mono f] :
    IsSplitMono f := by
  obtain ⟨g, hg⟩ := Published3.exists_regular f
  exact ⟨⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg, Category.id_comp])⟩⟩

end Objects

section NonExamples

open TensorCat.FiniteModules

variable {k' : Type w} [Field k']

/-- The finitely generated modules over the dual numbers do not form an object, even up to
equivalence: multiplication by `ε` on the dual numbers has no quasi-inverse. -/
theorem not_exists_equivalence_dualNumber (k : Type u) [Field k] :
    ¬ ∃ (C : FinSemisimpleLinCat.{w, v, u'} k') (F : C ⥤ FGModuleCat.{u} (DualNumber k)),
      F.IsEquivalence := by
  rintro ⟨C, F, _⟩
  let A := FGModuleCat.of (DualNumber k) (DualNumber k)
  let e : A ⟶ A := FGModuleCat.ofHom (LinearMap.toSpanSingleton _ _ DualNumber.eps)
  let i := F.objObjPreimageIso A
  obtain ⟨g, hg⟩ := Published3.exists_regular (F.preimage (i.hom ≫ e ≫ i.inv))
  have h : e ≫ (i.inv ≫ F.map g ≫ i.hom) ≫ e = e := by
    have h1 := congrArg F.map hg
    simp only [F.map_comp, F.map_preimage, Category.assoc] at h1
    simpa using i.inv ≫= (h1 =≫ i.hom)
  have h1 := congrArg (fun f : A ⟶ A => f.hom.hom (1 : DualNumber k)) h
  have h2 : (i.inv ≫ F.map g ≫ i.hom).hom.hom (DualNumber.eps (R := k)) =
      DualNumber.eps (R := k) * (i.inv ≫ F.map g ≫ i.hom).hom.hom (1 : DualNumber k) := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h3 : (i.inv ≫ F.map g ≫ i.hom).hom.hom ((1 : DualNumber k) * DualNumber.eps (R := k)) *
      DualNumber.eps (R := k) = (1 : DualNumber k) * DualNumber.eps (R := k) := h1
  rw [one_mul, h2, mul_right_comm, DualNumber.eps_mul_eps, zero_mul] at h3
  exact one_ne_zero (α := k) (congrArg TrivSqZeroExt.snd h3).symm

/-- The category with one object and the rational numbers as its morphisms is not an object, even
up to equivalence: it has no zero object. -/
theorem not_exists_equivalence_singleObj :
    ¬ ∃ C : FinSemisimpleLinCat.{0, 0, 0} ℚ, Nonempty (C ≌ SingleObj ℚ) := by
  rintro ⟨C, ⟨e⟩⟩
  obtain ⟨Z, hZ⟩ := (inferInstance : HasZeroObject C)
  obtain ⟨f, hf⟩ := e.functor.map_surjective (X := Z) (Y := Z) (0 : ℚ)
  obtain ⟨g, hg⟩ := e.functor.map_surjective (X := Z) (Y := Z) (1 : ℚ)
  exact zero_ne_one (α := ℚ) (hf.symm.trans ((congrArg e.functor.map (hZ.eq_of_src f g)).trans hg))

/-- Complex conjugation of the scalars is an additive autoequivalence of the category of
finite-dimensional complex vector spaces, and no 1-morphism. -/
theorem not_exists_functor_eq_conj :
    ¬ ∃ F : vect ℂ ⟶ vect ℂ, F.functor = (restrictEquivalence (starRingAut (R := ℂ))).functor := by
  rintro ⟨F, hF⟩
  have hl := F.linear
  rw [hF] at hl
  have h := hl.map_smul (𝟙 (FGModuleCat.of ℂ ℂ)) Complex.I
  have h1 : Complex.I * 1 = (starRingEnd ℂ) Complex.I * 1 :=
    congrArg (fun f => f.hom.hom (1 : ℂ)) h
  have h2 : (1 : ℝ) = -(1 : ℝ) := by simpa using congrArg Complex.im h1
  norm_num at h2

/-- A 1-morphism of complex categories takes multiplication by `i` to multiplication by `i`. -/
theorem map_I_smul_id (C : FinSemisimpleLinCat.{0, 0, 1} ℂ) (F : C ⟶ C) (X : C) :
    F.functor.map (Complex.I • 𝟙 X) = Complex.I • 𝟙 (F.functor.obj X) := by
  rw [F.functor.map_smul, F.functor.map_id]

end NonExamples

section Endomorphisms

open Semisimple

variable (k : Type u) [Field k]

/-- A finite-dimensional vector space is a direct sum of lines. -/
theorem nonempty_decomposition (V : FGModuleCat.{u} k) :
    Nonempty (Decomposition (fun _ : Unit => FGModuleCat.of k k) V) := by
  let b := Module.finBasis k V
  have key (i j) : FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b i)) ≫
      FGModuleCat.ofHom (b.coord j) = if i = j then 𝟙 (FGModuleCat.of k k) else 0 := by
    ext
    change b.coord j ((1 : k) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    split_ifs with h
    · simp [h]
    · simp [Finsupp.single_eq_of_ne' h]
  refine ⟨{ n := Module.finrank k V, idx := fun _ => (),
            ι := fun j => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b j)),
            π := fun j => FGModuleCat.ofHom (b.coord j),
            ι_π := fun j => (key j j).trans (if_pos rfl),
            ι_π_ne := fun j j' h => (key j j').trans (if_neg h),
            total := ?_ }⟩
  ext v
  change ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map _).hom v = v
  rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  exact b.sum_repr v

variable {k} in
/-- A 2-morphism is determined by its components at objects of which all others are direct sums. -/
theorem ext_of_decomposition {C D : FinSemisimpleLinCat.{u, v, w} k} {I : Type} {X : I → C}
    (hX : ∀ Z, Nonempty (Decomposition X Z)) {F G : C ⟶ D} {α β : F ⟶ G}
    (h : ∀ i, NatTrans.app α (X i) = NatTrans.app β (X i)) : α = β :=
  natTrans_ext_of_additive (P := F.functor) (Q := G.functor) hX h

variable {k} in
/-- A morphism between the values of two 1-morphisms at an object with scalar endomorphisms, of
which all others are direct sums, is the component of a 2-morphism. -/
theorem exists_app_eq_of_scalar {C D : FinSemisimpleLinCat.{u, v, w} k} {X : C}
    (hX : ∀ Z, Nonempty (Decomposition (fun _ : Unit => X) Z))
    (hs : ∀ u : X ⟶ X, ∃ c : k, u = c • 𝟙 X) {F G : C ⟶ D}
    (f : F.functor.obj X ⟶ G.functor.obj X) : ∃ α : F ⟶ G, NatTrans.app α X = f := by
  obtain ⟨τ, hτ⟩ := exists_natTrans_of_additive hX F.functor G.functor (fun _ => f)
    fun {_ _} u => by
      obtain ⟨c, rfl⟩ := hs u
      simp [Functor.map_smul]
  exact ⟨τ, hτ ()⟩

/-- The value of a 1-morphism from `vect k` to itself at the line. -/
def evalLine : (vect k ⟶ vect k) ⥤ FGModuleCat.{u} k where
  obj F := F.functor.obj (FGModuleCat.of k k)
  map α := NatTrans.app α (FGModuleCat.of k k)

/-- The category of 1-morphisms from `vect k` to itself is equivalent to `vect k`: a linear functor
is the tensor product with its value at the line. -/
theorem isEquivalence_evalLine : (evalLine k).IsEquivalence where
  faithful := ⟨fun h => ext_of_decomposition (nonempty_decomposition k) fun _ => h⟩
  full := ⟨exists_app_eq_of_scalar (nonempty_decomposition k)
    fun (u : FGModuleCat.of k k ⟶ FGModuleCat.of k k) =>
    ⟨u.hom.hom (1 : k), by ext; exact (mul_one _).symm⟩⟩
  essSurj := ⟨fun V => ⟨{ functor := tensorLeft V }, ⟨ρ_ V⟩⟩⟩

end Endomorphisms

section Morphisms

variable {k : Type w} [Field k] {C D E : FinSemisimpleLinCat.{w, v, u} k}

/-- Every linear functor is a 1-morphism, and the composite of 1-morphisms is that of the
functors. -/
theorem exists_functor_eq (F : C ⥤ D) [F.Additive] [F.Linear k] (G : D ⟶ E) :
    ∃ H : C ⟶ D, H.functor = F ∧ (H ≫ G).functor = F ⋙ G.functor :=
  ⟨{ functor := F }, rfl, rfl⟩

/-- The identity 1-morphism is the identity functor. -/
theorem functor_id : (𝟙 C : C ⟶ C).functor = 𝟭 C :=
  rfl

/-- A 2-morphism is a natural transformation, and every family of morphisms that is natural is
one. -/
theorem exists_app_eq {F G : C ⟶ D} (t : ∀ X : C, F.functor.obj X ⟶ G.functor.obj X)
    (ht : ∀ {X Y : C} (f : X ⟶ Y), F.functor.map f ≫ t Y = t X ≫ G.functor.map f) :
    ∃! α : F ⟶ G, ∀ X, NatTrans.app α X = t X :=
  ⟨{ app := t, naturality := fun _ _ f => ht f }, fun _ => rfl,
    fun _ h => hom₂_ext fun X => h X⟩

/-- Composites and whiskerings of 2-morphisms have the components of those of natural
transformations. -/
theorem app_comp_whisker {F G H : C ⟶ D} (α : F ⟶ G) (β : G ⟶ H)
    {B : FinSemisimpleLinCat.{w, v, u} k} (K : B ⟶ C) (L : D ⟶ E) (X : C) (Y : B) :
    NatTrans.app (α ≫ β) X = NatTrans.app α X ≫ NatTrans.app β X ∧
      NatTrans.app (K ◁ α) Y = NatTrans.app α (K.functor.obj Y) ∧
      NatTrans.app (α ▷ L) X = L.functor.map (NatTrans.app α X) :=
  ⟨rfl, rfl, rfl⟩

/-- Two 1-morphisms are isomorphic exactly if their functors are. -/
theorem nonempty_iso_iff (F G : C ⟶ D) : Nonempty (F ≅ G) ↔ Nonempty (F.functor ≅ G.functor) :=
  ⟨fun ⟨e⟩ => ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩, fun ⟨e⟩ => ⟨Hom.isoMk e⟩⟩

/-- The isomorphism of 1-morphisms of a natural isomorphism has its components. -/
theorem app_isoMk {F G : C ⟶ D} (e : F.functor ≅ G.functor) (X : C) :
    NatTrans.app (Hom.isoMk e).hom X = e.hom.app X ∧
      NatTrans.app (Hom.isoMk e).inv X = e.inv.app X :=
  ⟨rfl, rfl⟩

/-- The isomorphism of 1-morphisms of the identity of a functor has identities as components. -/
theorem app_isoMk_refl (C : FinSemisimpleLinCat.{0, 0, 1} ℚ) (X : C) :
    NatTrans.app (Hom.isoMk (Iso.refl (𝟭 C)) : 𝟙 C ≅ 𝟙 C).hom X = 𝟙 X :=
  rfl

end Morphisms

end CategoryTheory.FinSemisimpleLinCat.Sanity

namespace CategoryTheory.Bicategory.LocallyLinear.Sanity

open Limits MonoidalCategory

universe w w' v u

/-- A bicategory is locally linear exactly if it is linear, that is, both compositions of its
2-morphisms are, and its spaces of 2-morphisms are finite-dimensional. -/
theorem locallyLinear_iff_bicategoryLinear (k : Type w) [Field k] (B : Type u)
    [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] :
    LocallyLinear k B ↔
      BicategoryLinear k B ∧ ∀ {a b : B} (f g : a ⟶ b), FiniteDimensional k (f ⟶ g) :=
  LocallyLinear.iff_bicategoryLinear.trans
    (and_congr_right fun _ => ⟨fun h => (h _ _).finiteDimensional_hom, fun h _ _ => ⟨h⟩⟩)

/-- In the words of the source: the 2-morphisms between two 1-morphisms form a vector space of
finite dimension, and their horizontal composition is linear in each of its two arguments. -/
theorem locallyLinear_iff_horizontal (k : Type w) [Field k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] :
    LocallyLinear k B ↔
      (∀ {a b : B} (f g : a ⟶ b), FiniteDimensional k (f ⟶ g)) ∧
        ∀ {a b c : B} (f g : a ⟶ b) (f' g' : b ⟶ c),
          (∀ θ : f' ⟶ g', IsLinearMap k fun η : f ⟶ g => η ▷ f' ≫ g ◁ θ) ∧
            ∀ η : f ⟶ g, IsLinearMap k fun θ : f' ⟶ g' => η ▷ f' ≫ g ◁ θ := by
  refine ⟨fun h => ⟨(h.homFinite _ _).finiteDimensional_hom, fun f g f' g' =>
      ⟨fun θ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩, fun η => ⟨fun _ _ => ?_, fun _ _ => ?_⟩⟩⟩,
    fun ⟨hfin, h⟩ => ⟨fun _ _ => ⟨hfin⟩, fun f _ _ => ?_, fun f _ _ => ?_, fun η θ f' => ?_,
      fun r η f' => ?_⟩⟩
  · rw [h.add_whiskerRight, Preadditive.add_comp]
  · rw [h.smul_whiskerRight, Linear.smul_comp]
  · rw [h.whiskerLeft_add, Preadditive.comp_add]
  · rw [h.whiskerLeft_smul, Linear.comp_smul]
  · simpa using ((h f f _ _).2 (𝟙 f)).map_add
  · simpa using ((h f f _ _).2 (𝟙 f)).map_smul
  · simpa using ((h _ _ f' f').1 (𝟙 f')).map_add η θ
  · simpa using ((h _ _ f' f').1 (𝟙 f')).map_smul r η

section Categories

variable (k : Type w) [Field k]

/-- Two natural transformations between linear functors of finite semisimple categories are equal if
they agree at one object of each isomorphism class of simple objects. -/
theorem ext_of_simple {C D : FinSemisimpleLinCat.{w, v, u} k} {F G : C ⟶ D} {α β : F ⟶ G}
    (h : ∀ x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out},
      NatTrans.app α x.1.out = NatTrans.app β x.1.out) : α = β := by
  refine FinSemisimpleLinCat.hom₂_ext fun X => ?_
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  have key (j : Fin n) : NatTrans.app α (S j) = NatTrans.app β (S j) := by
    let i : (⟦S j⟧ : Quotient (isIsomorphicSetoid C)).out ≅ S j :=
      (Quotient.mk_out (s := isIsomorphicSetoid C) (S j)).some
    have := hS j
    rw [← cancel_epi (F.functor.map i.hom), NatTrans.naturality α i.hom,
      NatTrans.naturality β i.hom, h ⟨⟦S j⟧, Simple.of_iso i⟩]
  have total : ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = 𝟙 X :=
    calc ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = e.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.hom := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 X := by rw [IsBilimit.total hb, Category.id_comp, e.inv_hom_id]
  rw [← Category.id_comp (NatTrans.app α X), ← Category.id_comp (NatTrans.app β X),
    ← F.functor.map_id, ← total, F.functor.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.functor.map_comp, Category.assoc, Category.assoc, NatTrans.naturality α,
    NatTrans.naturality β, key]

/-- The finite semisimple categories over any field, the linear functors between them and the
natural transformations form a locally linear bicategory. -/
theorem locallyLinear_finSemisimpleLinCat : LocallyLinear k (FinSemisimpleLinCat.{w, v, u} k) where
  homFinite C D := ⟨fun F G => by
    have := C.finiteSemisimple.finite_simpleClasses
    have (x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out}) :
        Module.Finite k (F.functor.obj x.1.out ⟶ G.functor.obj x.1.out) :=
      D.homFinite.finiteDimensional_hom _ _
    let φ : (F ⟶ G) →ₗ[k] ∀ x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out},
        F.functor.obj x.1.out ⟶ G.functor.obj x.1.out :=
      { toFun := fun α x => NatTrans.app α x.1.out
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective φ fun α β h => ext_of_simple k (congrFun h)⟩
  whiskerLeft_add _ _ _ _ _ := FinSemisimpleLinCat.hom₂_ext fun _ => rfl
  whiskerLeft_smul _ _ _ _ _ := FinSemisimpleLinCat.hom₂_ext fun _ => rfl
  add_whiskerRight _ _ h := FinSemisimpleLinCat.hom₂_ext fun _ => h.functor.map_add
  smul_whiskerRight _ _ h := FinSemisimpleLinCat.hom₂_ext fun _ => h.functor.map_smul _ _

end Categories

section Delooping

open MonoidalSingleObj

attribute [local instance] preadditiveHom linearHom

/-- The one-object bicategory of a linear monoidal category is locally linear exactly if the spaces
of morphisms are finite-dimensional. -/
theorem locallyLinear_monoidalSingleObj_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    LocallyLinear k (MonoidalSingleObj C) ↔ Linear.HomFinite k C :=
  ⟨fun h => h.homFinite (MonoidalSingleObj.star C) (MonoidalSingleObj.star C),
    fun h => MonoidalSingleObj.locallyLinear k C h.finiteDimensional_hom⟩

/-- The one-object bicategory of finite-dimensional vector spaces is locally linear, that of all
vector spaces is not. -/
theorem locallyLinear_vect (k : Type u) [Field k] :
    LocallyLinear k (MonoidalSingleObj (FGModuleCat.{u} k)) ∧
      ¬ LocallyLinear k (MonoidalSingleObj (ModuleCat.{u} k)) := by
  exact ⟨(locallyLinear_monoidalSingleObj_iff k _).2
      (Linear.HomFinite.Sanity.homFinite_fgModuleCat k), fun h =>
    Linear.HomFinite.Sanity.not_homFinite_moduleCat k
      ((locallyLinear_monoidalSingleObj_iff k _).1 h)⟩

end Delooping

section Algebras

/-- The 2-morphisms of the one-object bicategory of a commutative algebra are multiplied by scalars
as elements of the algebra. -/
@[instance_reducible]
def ringBicatHomLinear {k : Type w} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (x y : RingBicat R) : Linear k (x ⟶ y) where
  homModule _ _ := (Algebra.toModule : Module k R)
  smul_comp _ _ _ r f g := by
    have h₁ : ∀ a b : R, (r • a) * b = r • (a * b) := fun a b => smul_mul_assoc r a b
    have h₂ : ∀ a b : R, a * (r • b) = r • (a * b) := fun a b => mul_smul_comm r a b
    first
      | exact h₁ f g
      | exact h₂ g f
  comp_smul _ _ _ f r g := by
    have h₁ : ∀ a b : R, (r • a) * b = r • (a * b) := fun a b => smul_mul_assoc r a b
    have h₂ : ∀ a b : R, a * (r • b) = r • (a * b) := fun a b => mul_smul_comm r a b
    first
      | exact h₂ f g
      | exact h₁ g f

attribute [local instance] ringBicatHomLinear

/-- The one-object bicategory whose 2-morphisms are the elements of a commutative algebra is locally
linear exactly if the algebra is finite-dimensional. -/
theorem locallyLinear_ringBicat_iff (k : Type w) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    LocallyLinear k (RingBicat R) ↔ Module.Finite k R :=
  ⟨fun h => (h.homFinite (RingBicat.star R) (RingBicat.star R)).finiteDimensional_hom
      (RingBicat.one R) (RingBicat.one R),
    fun h => { homFinite := fun _ _ => ⟨fun _ _ => h⟩
               whiskerLeft_add := fun _ _ _ _ _ => rfl
               whiskerLeft_smul := fun _ _ _ _ _ => rfl
               add_whiskerRight := fun _ _ _ => rfl
               smul_whiskerRight := fun _ _ _ => rfl }⟩

/-- The polynomials with rational coefficients are an algebra of infinite dimension. -/
theorem not_locallyLinear_polynomial : ¬ LocallyLinear ℚ (RingBicat (Polynomial ℚ)) := fun h =>
  Polynomial.not_finite ((locallyLinear_ringBicat_iff ℚ (Polynomial ℚ)).1 h)

end Algebras

section NonExamples

/-- A bicategory with linear categories of 1-morphisms and finite spaces of 2-morphisms, in which
whiskering on the left does not preserve sums. -/
theorem not_locallyLinear_arrowConjunction : ¬ LocallyLinear (ZMod 2) ArrowConjunction := fun _ =>
  ArrowConjunction.arrow_whiskerLeft_add_ne (LocallyLinear.whiskerLeft_add (k := ZMod 2)
    ArrowConjunction.arrow (ArrowConjunction.cell (1, 0)) (ArrowConjunction.cell (0, 1)))

end NonExamples

end CategoryTheory.Bicategory.LocallyLinear.Sanity

namespace CategoryTheory.Bicategory.LocallyPointed.Sanity

universe w v u

/-- The linear functor that sends every object to zero is a zero 1-morphism. -/
theorem locallyPointed_finSemisimpleLinCat (k : Type w) [Field k] :
    LocallyPointed (FinSemisimpleLinCat.{w, v, u} k) where
  hasZeroObject C D := by
    obtain ⟨Z, hZ⟩ := (inferInstance : Limits.HasZeroObject D)
    let F : C ⟶ D :=
      { functor := (Functor.const C).obj Z
        additive := ⟨hZ.eq_of_src _ _⟩
        linear := ⟨fun _ _ => hZ.eq_of_src _ _⟩ }
    exact ⟨F, fun G => ⟨⟨⟨0⟩, fun α => FinSemisimpleLinCat.hom₂_ext fun _ => hZ.eq_of_src _ _⟩⟩,
      fun G => ⟨⟨⟨0⟩, fun α => FinSemisimpleLinCat.hom₂_ext fun _ => hZ.eq_of_tgt _ _⟩⟩⟩

/-- The one-object bicategory of a monoidal category is locally pointed exactly if the category has
a zero object. -/
theorem locallyPointed_monoidalSingleObj_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    LocallyPointed (MonoidalSingleObj C) ↔ Limits.HasZeroObject C :=
  ⟨fun h => h.hasZeroObject (MonoidalSingleObj.star C) (MonoidalSingleObj.star C),
    fun h => ⟨fun _ _ => h⟩⟩

/-- The only 1-morphism of the bicategory of the ring of integers is not zero, as `0 ≠ 1`. -/
theorem not_locallyPointed_ringBicat : ¬ LocallyPointed (RingBicat ℤ) := fun h => by
  obtain ⟨f, hf⟩ := h.hasZeroObject (RingBicat.star ℤ) (RingBicat.star ℤ)
  exact zero_ne_one (α := ℤ) (hf.eq_of_src (RingBicat.cell (0 : ℤ)) (RingBicat.cell (1 : ℤ)))

/-- A bicategory of which each object has a zero 1-morphism to itself, with no 1-morphism at all
from the second of its two objects to the first. -/
theorem not_locallyPointed_arrowBicat : ¬ LocallyPointed (ArrowBicat PUnit.{1}) := fun h => by
  obtain ⟨f, -⟩ := h.hasZeroObject (ArrowBicat.tgt PUnit) (ArrowBicat.src PUnit)
  exact isEmptyElim f

end CategoryTheory.Bicategory.LocallyPointed.Sanity

namespace CategoryTheory.Bicategory.HasZeroObject.Sanity

universe w w' v u

/-- An object of a linear 2-category is a zero object exactly if its identity is a zero
1-morphism. -/
theorem isZeroObject_iff (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] (z : B) :
    IsZeroObject z ↔ Limits.IsZero (𝟙 z) :=
  isZeroObject_iff_isZero_id k z

/-- The category all of whose objects are zero is a zero object among the finite semisimple
categories. -/
theorem hasZeroObject_finSemisimpleLinCat (k : Type w) [Field k] :
    HasZeroObject (FinSemisimpleLinCat.{w, v, u} k) where
  toLocallyPointed := LocallyPointed.Sanity.locallyPointed_finSemisimpleLinCat k
  exists_isZeroObject := by
    have := LocallyLinear.Sanity.locallyLinear_finSemisimpleLinCat.{w, v, u} k
    refine ⟨FinSemisimpleLinCat.zeroCategory k, (isZeroObject_iff k _).2 ?_⟩
    exact (Limits.IsZero.iff_id_eq_zero _).2 (FinSemisimpleLinCat.hom₂_ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _)

/-- The one-object bicategory of finite-dimensional rational vector spaces has zero 1-morphisms and
no zero object. -/
theorem not_hasZeroObject_vect : ¬ HasZeroObject (MonoidalSingleObj (FGModuleCat.{0} ℚ)) := by
  rintro ⟨z, ⟨e⟩⟩
  have h : (0 : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ) = 𝟙 _ :=
    e.functor.map_injective (Subsingleton.elim _ _)
  exact zero_ne_one (α := ℚ) (congrArg (fun f => f.hom.hom (1 : ℚ)) h)

end CategoryTheory.Bicategory.HasZeroObject.Sanity

namespace CategoryTheory.Pseudofunctor.LocallyLinear.Sanity

open Bicategory

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

section Functors

variable (k : Type w) [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
  [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- A pseudofunctor is locally linear exactly if its functors between the categories of 1-morphisms
are linear. -/
theorem locallyLinear_iff_mapFunctor (F : Pseudofunctor B C) :
    F.LocallyLinear k ↔
      ∀ a b : B, (F.mapFunctor a b).Additive ∧ (F.mapFunctor a b).Linear k :=
  ⟨fun h _ _ => ⟨⟨h.map₂_add _ _⟩, ⟨fun η r => h.map₂_smul r η⟩⟩,
    fun h => ⟨fun {a b _ _} η θ => (h a b).1.map_add (f := η) (g := θ),
      fun {a b _ _} r η => (h a b).2.map_smul η r⟩⟩

/-- The identity is locally linear. -/
theorem locallyLinear_id : (Pseudofunctor.id B).LocallyLinear k :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Composites of locally linear pseudofunctors are locally linear. -/
theorem locallyLinear_comp (F : Pseudofunctor B C) (G : Pseudofunctor C D) [hF : F.LocallyLinear k]
    [hG : G.LocallyLinear k] : (F.comp G).LocallyLinear k :=
  ⟨fun η θ => (congrArg G.map₂ (hF.map₂_add η θ)).trans (hG.map₂_add _ _),
    fun r η => (congrArg G.map₂ (hF.map₂_smul r η)).trans (hG.map₂_smul _ _)⟩

end Functors

section Algebras

attribute [local instance] CategoryTheory.Bicategory.LocallyLinear.Sanity.ringBicatHomLinear

/-- Complex conjugation of the 2-morphisms is additive and not linear over the complex numbers. -/
theorem not_locallyLinear_conj :
    ¬ (RingBicat.ofMonoidHom (starRingEnd ℂ : ℂ →* ℂ)).LocallyLinear ℂ := fun h => by
  have h1 := h.map₂_smul Complex.I (RingBicat.cell (1 : ℂ))
  have h2 : (starRingEnd ℂ) (Complex.I * 1) = Complex.I * (starRingEnd ℂ) 1 := h1
  have h3 : -(1 : ℝ) = 1 := by simpa using congrArg Complex.im h2
  norm_num at h3

/-- The product of two bits commutes with the scalars `0` and `1` and is not additive. -/
theorem not_locallyLinear_mul :
    ¬ (RingBicat.ofMonoidHom (mulMonoidHom (α := ZMod 2))).LocallyLinear (ZMod 2) := fun h => by
  have h1 := h.map₂_add (RingBicat.cell ((1, 0) : ZMod 2 × ZMod 2)) (RingBicat.cell (0, 1))
  have h2 : (1 : ZMod 2) = 0 := h1
  exact one_ne_zero h2

end Algebras

end CategoryTheory.Pseudofunctor.LocallyLinear.Sanity
