/-
Tests for Deligne products of braided categories and of monoidal bimodules, and for symmetric
monoidal functors between them.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Swap
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.Checks.TensorCat.NondegenerateIdentity
import Canon.Lemmas.DrinfeldCenter.RankTwoNotCenter
import Canon.Lemmas.FurtherTheory.BraidedDeligneUnique
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreFunctor
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductExistence
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.BraidedUnique
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductBimodule
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductUnique
import Canon.Lemmas.TensorCat.Dual.DenseMonoidalFunctor
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.FurtherTheorems.SymmetricCentre
import Canon.FurtherTheorems.SymmetricCentre.Witnesses.IdentityProduct
import Canon.TensorCat.CentralBimodule.Sanity
import Canon.TensorCat.CentralBimoduleProduct.Sanity
import Canon.TensorCat.Centralizer.Sanity
import Canon.TensorCat.TC.Product.Sanity
import Canon.TensorCat.Witt.Sanity

/-!
# Tests for symmetric monoidal functors from multifusion to braided fusion categories

Products of braided categories:

* `nonempty_braidedProduct_semion`: the vector spaces graded by `ℤ/2 × ℤ/2`, with the product
  braiding, are the product of two copies of the semion category.
* `isEmpty_braidedProduct_fermion`: the super vector spaces are not.
* `braidedProduct_doubleSemion`: the double semion category is as a tensor category, but not as a
  braided category.
* `isEmpty_braidedProduct_vect_semion`: the vector spaces are not their product with the semion
  category.
* `BraidedProduct.isBraidedEquivalent_of_vect`: the vector spaces are a unit.
* `BraidedProduct.nonempty_swap`, `BraidedProduct.braiding_self`: the order of the factors does not
  matter, and their self-braidings multiply.
* `nonempty_braidedProduct_iff_exists_product`: for finite tensor categories these are the products
  in the sense of `TensorCat.FinTensorCat.Product` whose functor is braided.
* `BraidedProduct.exists_equivalence`: products are unique up to braided equivalence.
* `nonempty_braidedProduct_iff`, `BraidedProduct.isBraidedEquivalent`: between fusion categories
  products are the braided completions under direct sums, and they are unique.
* `BraidedProduct.isBraidedEquivalent_of_isFiniteAbelian`: products of finite braided categories are
  unique, so the tensor product is determined by its values at the objects `a ⊠ a'`.
* `BraidedProduct.centralize`, `BraidedProduct.hasTrivialMugerCenter`: the two factors centralize
  each other, and the product of nondegenerate categories is nondegenerate.

Products of monoidal bimodules:

* `nonempty_bimoduleProduct_identity`: the product of two identity bimodules is the identity
  bimodule, and not the bimodule with zero carrier (`isEmpty_bimoduleProduct_zeroVect`).
* `exists_bimoduleProduct`, `BimoduleProduct.isEquivalent`: bimodules with multifusion carriers have
  products, and these are unique up to equivalence.
* `BimoduleProduct.exists_homEquiv`, `BimoduleProduct.nonempty_tensor_iso`: morphisms and tensor
  products are componentwise.
* `BimoduleProduct.nonempty_iso_tensorUnit`: the functor to the centre is trivial where the two
  factors are, half-braidings included.
* `BimoduleProduct.scalar_eq_one`: the comparison of the functors to the centres has no scalar
  freedom.

Symmetric monoidal functors:

* `nonempty_symmetricMonoidalFunctor_center`: the Drinfeld centre is one.
* `nonempty_symmetricMonoidalFunctor_vect`: the functor with the constant value `Vec` is one.
* `SymmetricMonoidalFunctor.isBraidedEquivalent_of_const`: no other constant value is possible, for
  instance not the semion category (`isEmpty_symmetricMonoidalFunctor_semion`).
* `SymmetricMonoidalFunctor.exists_relativeProduct_isEquivalent_identity`: inverse bimodule
  categories go to inverse bimodules.
* `SymmetricMonoidalFunctor.isRightUnitProduct`: compatibility with the right unit constraint.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat BraidedDualizability

open Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct

universe w v v' u' u

section BraidedProduct

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {A' : Type u} [Category.{v} A'] [Preadditive A'] [Linear k A'] [MonoidalCategory A']
  [BraidedCategory A']
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The tensor product of a braided Deligne product is componentwise. -/
theorem BraidedProduct.nonempty_tensor_iso (S : BraidedProduct k A A' B) (a b : A) (a' b' : A') :
    Nonempty (S.functor.obj (a, a') ⊗ S.functor.obj (b, b') ≅
      S.functor.obj (a ⊗ b, a' ⊗ b')) :=
  ⟨Functor.Monoidal.μIso S.functor (a, a') (b, b')⟩

/-- In a braided Deligne product the two factors centralize each other. -/
theorem BraidedProduct.centralize (S : BraidedProduct k A A' B) (a : A) (a' : A') :
    Centralize (S.functor.obj (a, 𝟙_ A')) (S.functor.obj (𝟙_ A, a')) :=
  S.isProdBraided.centralize_map S.functor (by simp [Centralize]) (by simp [Centralize])

/-- In a braided Deligne product the self-braidings of the factors multiply. -/
theorem BraidedProduct.braiding_self (S : BraidedProduct k A A' B) {a : A} {a' : A'} {s t : k}
    (ha : (β_ a a).hom = s • 𝟙 (a ⊗ a)) (ha' : (β_ a' a').hom = t • 𝟙 (a' ⊗ a')) :
    (β_ (S.functor.obj (a, a')) (S.functor.obj (a, a'))).hom =
      (s * t) • 𝟙 (S.functor.obj (a, a') ⊗ S.functor.obj (a, a')) := by
  have h := S.isProdBraided a a a' a'
  have h₁ : S.functor.map (Prod.mkHom (s • 𝟙 (a ⊗ a)) (𝟙 (a' ⊗ a'))) = s • 𝟙 _ := by
    have := (S.isDeligneTensorProduct.isRightExactBilinear.2 (a' ⊗ a')).2.1
    exact (((Functor.curry.obj S.functor).flip.obj (a' ⊗ a')).map_smul s (𝟙 (a ⊗ a))).trans
      (congrArg (s • ·) (CategoryTheory.Functor.map_id _ _))
  have h₂ : S.functor.map (Prod.mkHom (𝟙 (a ⊗ a)) (t • 𝟙 (a' ⊗ a'))) = t • 𝟙 _ := by
    have := (S.isDeligneTensorProduct.isRightExactBilinear.1 (a ⊗ a)).2.1
    exact (((Functor.curry.obj S.functor).obj (a ⊗ a)).map_smul t (𝟙 (a' ⊗ a'))).trans
      (congrArg (t • ·) (CategoryTheory.Functor.map_id _ _))
  have h₃ : S.functor.map (Prod.mkHom (s • 𝟙 (a ⊗ a)) (t • 𝟙 (a' ⊗ a'))) = (s * t) • 𝟙 _ := by
    have e : Prod.mkHom (s • 𝟙 (a ⊗ a)) (t • 𝟙 (a' ⊗ a')) =
        Prod.mkHom (s • 𝟙 (a ⊗ a)) (𝟙 (a' ⊗ a')) ≫ Prod.mkHom (𝟙 (a ⊗ a)) (t • 𝟙 (a' ⊗ a')) :=
      Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
    rw [e, Functor.map_comp, h₁, h₂, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
      smul_smul]
  rw [ha, ha', h₃] at h
  rw [← cancel_mono (μ S.functor (a, a') (a, a')), ← h]
  simp

/-- The order of the factors of a braided Deligne product does not matter. -/
theorem BraidedProduct.nonempty_swap (S : BraidedProduct k A A' B) :
    Nonempty (BraidedProduct k A' A B) := by
  let := monoidalProdSwap A' A
  refine ⟨⟨CategoryTheory.Prod.swap A' A ⋙ S.functor, fun a' b' a b => ?_,
    S.isDeligneTensorProduct.flip, S.tensor_bilinear⟩⟩
  have hμ (a b : A) (a' b' : A') : μ (CategoryTheory.Prod.swap A' A ⋙ S.functor) (a', a) (b', b) =
      μ S.functor (a, a') (b, b') :=
    (congrArg (μ S.functor (a, a') (b, b') ≫ ·) (S.functor.map_id _)).trans (Category.comp_id _)
  rw [hμ, hμ]
  exact S.isProdBraided a b a' b'

/-- For finite tensor categories with braidings a braided Deligne product is a Deligne product of
tensor categories whose functor is braided. -/
theorem nonempty_braidedProduct_iff_exists_product {C C' D : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] [BraidedCategory C'.carrier] [BraidedCategory D.carrier] :
    Nonempty (BraidedProduct k C.carrier C'.carrier D.carrier) ↔
      ∃ T : FinTensorCat.Product C C' D, IsProdBraided T.functor :=
  ⟨fun ⟨S⟩ => ⟨⟨S.functor, S.isDeligneTensorProduct⟩, S.isProdBraided⟩,
    fun ⟨T, hT⟩ => ⟨⟨T.functor, hT, T.isDeligneTensorProduct, D.tensor_bilinear⟩⟩⟩

variable [IsAlgClosed k] [IsFusion k A] [IsFusion k A'] [IsFusion k B]

/-- For fusion categories over an algebraically closed field, a braided Deligne product is the
same as a braided functor of two variables that is a completion under direct sums. -/
theorem nonempty_braidedProduct_iff : Nonempty (BraidedProduct k A A' B) ↔
    ∃ (T : A × A' ⥤ B) (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T :=
  ⟨fun ⟨S⟩ => ⟨S.functor, S.monoidal, S.isDeligneTensorProduct.isDeligneProduct, S.isProdBraided⟩,
    fun ⟨T, _, hT, hb⟩ => ⟨⟨T, hb, hT.isDeligneTensorProduct,
      CentreMonoidality.isRightExactBilinear_curriedTensor k B⟩⟩⟩

/-- The product of two nondegenerate braided fusion categories is nondegenerate. -/
theorem BraidedProduct.hasTrivialMugerCenter (S : BraidedProduct k A A' B)
    (hA : HasTrivialMugerCenter A) (hA' : HasTrivialMugerCenter A') : HasTrivialMugerCenter B := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A')
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A')
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := B)
  exact hasTrivialMugerCenter_of_isDeligneProduct S.isDeligneTensorProduct.isDeligneProduct
    S.isProdBraided hA hA'

/-- Between fusion categories over an algebraically closed field, a braided Deligne product is
unique up to braided equivalence. -/
theorem BraidedProduct.isBraidedEquivalent {B' : Type u} [Category.{v} B'] [Preadditive B']
    [Linear k B'] [MonoidalCategory B'] [BraidedCategory B'] [IsFusion k B']
    (S : BraidedProduct k A A' B) (S' : BraidedProduct k A A' B') : IsBraidedEquivalent k B B' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A')
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B')
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A')
  obtain ⟨F, hF, _, _, _, _⟩ := FurtherTheory.exists_braidedEquivalence_map_twist
    S.isDeligneTensorProduct.isDeligneProduct S.isProdBraided
    S'.isDeligneTensorProduct.isDeligneProduct S'.isProdBraided
  exact ⟨F, hF, ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, ‹_›⟩

end BraidedProduct

section Finite

variable {k : Type w} [Field k]
  {A : Type (v + 1)} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFiniteAbelian k A]
  {A' : Type (v + 1)} [Category.{v} A'] [Preadditive A'] [Linear k A'] [MonoidalCategory A']
  [BraidedCategory A'] [IsFiniteAbelian k A']
  {B : Type (v + 1)} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {B' : Type (v + 1)} [Category.{v} B'] [Preadditive B'] [Linear k B'] [MonoidalCategory B']
  [BraidedCategory B']

/-- Two products of the same finite braided categories are braided equivalent: the tensor product
and the braiding are determined by their values at the objects `a ⊠ a'`. -/
theorem BraidedProduct.isBraidedEquivalent_of_isFiniteAbelian (S : BraidedProduct k A A' B)
    (S' : BraidedProduct k A A' B') : IsBraidedEquivalent k B B' := by
  obtain ⟨e, he, ⟨φ⟩⟩ := S.isDeligneTensorProduct.exists_equivalence S'.isDeligneTensorProduct
  have hU : IsRexDense k S.functor := by
    have h := S.isDeligneTensorProduct.isRexDense
    rwa [Functor.uncurry_obj_curry_obj] at h
  let ι : S.functor ⋙ e.functor ≅ S'.functor := NatIso.ofComponents
    (fun p => (φ.app p.1).app p.2) fun {p q} f => by
      have h₁ : e.functor.map (S.functor.map (Prod.mkHom f.1 (𝟙 q.2))) ≫
          (φ.hom.app q.1).app q.2 = (φ.hom.app p.1).app q.2 ≫
            S'.functor.map (Prod.mkHom f.1 (𝟙 q.2)) :=
        congrArg (fun t => t.app q.2) (φ.hom.naturality f.1)
      have h₂ : e.functor.map (S.functor.map (Prod.mkHom (𝟙 p.1) f.2)) ≫
          (φ.hom.app p.1).app q.2 = (φ.hom.app p.1).app p.2 ≫
            S'.functor.map (Prod.mkHom (𝟙 p.1) f.2) := (φ.hom.app p.1).naturality f.2
      have hf : f = Prod.mkHom (𝟙 p.1) f.2 ≫ Prod.mkHom f.1 (𝟙 q.2) :=
        Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm
      rw [hf]
      change e.functor.map (S.functor.map (Prod.mkHom (𝟙 p.1) f.2 ≫ Prod.mkHom f.1 (𝟙 q.2))) ≫
        (φ.hom.app q.1).app q.2 = (φ.hom.app p.1).app p.2 ≫
          S'.functor.map (Prod.mkHom (𝟙 p.1) f.2 ≫ Prod.mkHom f.1 (𝟙 q.2))
      rw [S.functor.map_comp, S'.functor.map_comp, e.functor.map_comp, Category.assoc, h₁,
        reassoc_of% h₂]
  obtain ⟨c, hc, hc'⟩ := hU.exists_coreMonoidal S'.isDeligneTensorProduct.abelian S.tensor_bilinear
    S'.tensor_bilinear he ι
  let _ : e.functor.Monoidal := c.toMonoidal
  have hc : ∀ x y, μ e.functor (S.functor.obj x) (S.functor.obj y) ≫
      e.functor.map (μ S.functor x y) ≫ ι.hom.app (x ⊗ y) =
        (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ S'.functor x y := hc
  have hb : ∀ X Y : B, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
      (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫ μ e.functor Y X := fun X Y => by
    obtain ⟨x, π, hπ⟩ := hU.1 X
    obtain ⟨y, ρ, hρ⟩ := hU.1 Y
    have := he.preservesEpimorphisms
    have := (S'.tensor_bilinear.2 (e.functor.obj (S.functor.obj y))).preservesEpimorphisms
    have := (S'.tensor_bilinear.1 (e.functor.obj X)).preservesEpimorphisms
    have h₁ : Epi (e.functor.map π ▷ e.functor.obj (S.functor.obj y)) :=
      inferInstanceAs (Epi (((curriedTensor B').flip.obj _).map (e.functor.map π)))
    have h₂ : Epi (e.functor.obj X ◁ e.functor.map ρ) :=
      inferInstanceAs (Epi (((curriedTensor B').obj _).map (e.functor.map ρ)))
    have h₃ : Epi (e.functor.map π ⊗ₘ e.functor.map ρ) := by
      rw [MonoidalCategory.tensorHom_def]
      exact epi_comp' h₁ h₂
    have hxy : μ e.functor (S.functor.obj x) (S.functor.obj y) ≫
        e.functor.map (β_ (S.functor.obj x) (S.functor.obj y)).hom =
          (β_ (e.functor.obj (S.functor.obj x)) (e.functor.obj (S.functor.obj y))).hom ≫
            μ e.functor (S.functor.obj y) (S.functor.obj x) := by
      let σ : x ⊗ y ⟶ y ⊗ x := Prod.mkHom (β_ x.1 y.1).hom (β_ x.2 y.2).hom
      have hS : μ S.functor x y ≫ S.functor.map σ =
          (β_ (S.functor.obj x) (S.functor.obj y)).hom ≫ μ S.functor y x :=
        S.isProdBraided x.1 y.1 x.2 y.2
      have hS' : μ S'.functor x y ≫ S'.functor.map σ =
          (β_ (S'.functor.obj x) (S'.functor.obj y)).hom ≫ μ S'.functor y x :=
        S'.isProdBraided x.1 y.1 x.2 y.2
      have hι : e.functor.map (S.functor.map σ) ≫ ι.hom.app (y ⊗ x) =
          ι.hom.app (x ⊗ y) ≫ S'.functor.map σ := ι.hom.naturality σ
      rw [← cancel_mono (e.functor.map (μ S.functor y x)), ← cancel_mono (ι.hom.app (y ⊗ x))]
      simp only [Category.assoc]
      rw [hc, ← e.functor.map_comp_assoc, ← hS, e.functor.map_comp_assoc, hι, reassoc_of% hc, hS',
        BraidedCategory.braiding_naturality_assoc]
    rw [← cancel_epi (e.functor.map π ⊗ₘ e.functor.map ρ), μ_natural_assoc, ← e.functor.map_comp,
      BraidedCategory.braiding_naturality, BraidedCategory.braiding_naturality_assoc, μ_natural,
      e.functor.map_comp, reassoc_of% hxy]
  let _ : e.functor.Braided := { braided := hb }
  have := he.1
  have := he.2.1
  exact ⟨e.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end Finite

section Semion

open VecG groupCohomology

/-- The product of two categories of graded vector spaces with braidings: the vector spaces graded
by the product of the groups. -/
def BraidedProduct.graded {k : Type w} [Field k] {G H : Type v} [CommGroup G] [Finite G]
    [CommGroup H] [Finite H] (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ) :
    BraidedProduct k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      (VecG k (mulAbelianCocycles₃.toCocycle ζ'))
      (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))) where
  functor := external ζ ζ'
  isProdBraided := isProdBraided_external ζ ζ'
  isDeligneTensorProduct := (isDeligneProduct_external ζ ζ').isDeligneTensorProduct
  tensor_bilinear := CentreMonoidality.isRightExactBilinear_curriedTensor k _

/-- The product of the objects of degrees `g` and `h` is the object of degree `(g, h)`. -/
theorem BraidedProduct.nonempty_graded_single_iso {k : Type w} [Field k] {G H : Type v}
    [CommGroup G] [Finite G] [CommGroup H] [Finite H] (ζ : mulAbelianCocycles₃ G kˣ)
    (ζ' : mulAbelianCocycles₃ H kˣ) (g : G) (h : H) :
    Nonempty ((graded ζ ζ').functor.obj (single k _ g, single k _ h) ≅ single k _ (g, h)) :=
  ⟨extSingleIso ζ ζ' g h⟩

/-- The vector spaces graded by `ℤ/2 × ℤ/2`, with the product braiding, are the product of two
copies of the semion category. -/
theorem nonempty_braidedProduct_semion :
    Nonempty (BraidedProduct ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod semion semion)))) :=
  ⟨BraidedProduct.graded semion semion⟩

/-- The semion category is nondegenerate. -/
theorem hasTrivialMugerCenter_semion :
    HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) :=
  hasTrivialMugerCenter_iff.2 fun g hg => by
    rcases eq_one_or_eq_genTwo g with rfl | rfl
    · rfl
    · have h := congrArg Units.val (hg genTwo)
      rw [semion_braid, if_pos ⟨rfl, rfl⟩] at h
      simp [imagUnit] at h
      norm_num at h

/-- The super vector spaces are not the product of two copies of the semion category, as they are
degenerate. -/
theorem isEmpty_braidedProduct_fermion :
    IsEmpty (BraidedProduct ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle fermion))) :=
  ⟨fun S => one_ne_genTwo (hasTrivialMugerCenter_iff.1 (S.hasTrivialMugerCenter
    hasTrivialMugerCenter_semion hasTrivialMugerCenter_semion) genTwo
      fun g => fermion_pairing genTwo g).symm⟩

/-- The double semion category, the product of the semion category and its reverse, is the product
of two copies of the semion category as a tensor category, but not as a braided category. -/
theorem braidedProduct_doubleSemion :
    (∃ (T : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) ×
          VecG ℂ (mulAbelianCocycles₃.toCocycle semion) ⥤
          VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod semion semion⁻¹)))
        (_ : T.Monoidal), IsDeligneTensorProduct ℂ (Functor.curry.obj T)) ∧
      IsEmpty (BraidedProduct ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
        (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod semion semion⁻¹)))) := by
  constructor
  · have e : mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod semion semion⁻¹) =
        mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod semion semion) := by
      refine Subtype.ext (funext fun a => funext fun b => funext fun d =>
        congrArg (semion.1.1 a.1 b.1 d.1 * ·) ?_)
      change (if _ then (-1 : ℂˣ) else 1)⁻¹ = if _ then -1 else 1
      split_ifs <;> simp
    rw [e]
    exact ⟨external semion semion, inferInstance,
      (isDeligneProduct_external semion semion).isDeligneTensorProduct⟩
  · refine ⟨fun S => ?_⟩
    let s : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := single ℂ _ genTwo
    have h := S.braiding_self (braiding_hom_single_self semion genTwo)
      (braiding_hom_single_self semion genTwo)
    have h₀ : 𝟙 (S.functor.obj (s, s)) ≠ 0 :=
      S.isDeligneTensorProduct.isDeligneProduct.id_ne_zero (id_nonzero s) (id_nonzero s)
    obtain ⟨i⟩ : Nonempty (S.functor.obj (s, s)).ι :=
      not_isEmpty_iff.1 fun _ => h₀ (hom_ext fun i => isEmptyElim i)
    have h₁ := congrArg (fun f => mat f (i, i) (i, i)) h
    simp only [mat_braiding_hom_swap, mat_smul_apply, mat_id_apply_self, mul_one] at h₁
    have h₂ (x y : Multiplicative (ZMod 2)) : ((semion.1.2 x x * (semion.1.2 y y)⁻¹ : ℂˣ) : ℂ) ≠
        semion.1.2 genTwo genTwo * semion.1.2 genTwo genTwo := by
      simp only [semion_braid]
      rcases eq_one_or_eq_genTwo x with rfl | rfl <;>
        rcases eq_one_or_eq_genTwo y with rfl | rfl <;>
          norm_num [one_ne_genTwo, imagUnit, Complex.ext_iff]
    exact h₂ _ _ h₁

/-- The vector spaces are not their product with the semion category, although the first projection
is a braided functor. -/
theorem isEmpty_braidedProduct_vect_semion :
    IsEmpty (BraidedProduct ℂ (FGModuleCat.{0} ℂ) (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (FGModuleCat.{0} ℂ)) := by
  refine ⟨fun S => ?_⟩
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  let I := 𝟙_ (FGModuleCat.{0} ℂ)
  let s : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) := single ℂ _ genTwo
  have hI : (β_ I I).hom = (1 : ℂ) • 𝟙 (I ⊗ I) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, one_smul]
  have h := S.braiding_self hI (braiding_hom_single_self semion genTwo)
  have h₀ : 𝟙 (S.functor.obj (I ⊗ I, s ⊗ s)) ≠ 0 :=
    S.isDeligneTensorProduct.isDeligneProduct.id_ne_zero
      (fun h => fgModuleCat_id_unit_ne_zero ℂ (by
        rw [← (λ_ I).inv_hom_id, ← Category.id_comp (λ_ I).hom, h, zero_comp, comp_zero]))
      (id_single_tensor_single_ne_zero genTwo genTwo)
  have h₁ := SymmetricCategory.symmetry (S.functor.obj (I, s)) (S.functor.obj (I, s))
  have hc : (1 * semion.1.2 genTwo genTwo * (1 * semion.1.2 genTwo genTwo) : ℂ) = -1 := by
    simp [semion_braid, imagUnit]
  rw [h, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, hc, neg_one_smul,
    neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h₁
  let e := Functor.Monoidal.μIso S.functor (I, s) (I, s)
  have h₂ : e.hom = 0 := by
    rw [← Category.id_comp e.hom, (smul_eq_zero.1 h₁).resolve_left two_ne_zero, zero_comp]
  exact h₀ (e.inv_hom_id.symm.trans (by rw [h₂, comp_zero]))

end Semion

section BimoduleProduct

variable {k : Type w} [Field k]
  {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  [BraidedCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  [BraidedCategory A₂]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [BraidedCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {S : BraidedProduct k A₁ A₂ A} {T : BraidedProduct k B₁ B₂ B}
  {P : CentralBimodule.{w, v, u} k A₁ B₁} {P' : CentralBimodule.{w, v, u} k A₂ B₂}
  {Q : CentralBimodule.{w, v, u} k A B}

/-- The tensor product of a product of monoidal bimodules is componentwise. -/
theorem BimoduleProduct.nonempty_tensor_iso (h : BimoduleProduct S T P P' Q) (x y : P.carrier)
    (x' y' : P'.carrier) :
    Nonempty (h.functor.obj (x, x') ⊗ h.functor.obj (y, y') ≅ h.functor.obj (x ⊗ y, x' ⊗ y')) :=
  let := h.monoidal
  ⟨Functor.Monoidal.μIso h.functor (x, x') (y, y')⟩

/-- For semisimple carriers over an algebraically closed field the morphisms of a product of
monoidal bimodules are the tensors of morphisms of the factors. -/
theorem BimoduleProduct.exists_homEquiv [IsAlgClosed k] [IsLocallyFinite k P.carrier]
    [IsSemisimple P.carrier] [IsLocallyFinite k P'.carrier] [IsSemisimple P'.carrier]
    (h : BimoduleProduct S T P P' Q) (x y : P.carrier) (x' y' : P'.carrier) :
    ∃ e : ((x ⟶ y) ⊗[k] (x' ⟶ y')) ≃ₗ[k] (h.functor.obj (x, x') ⟶ h.functor.obj (y, y')),
      ∀ (f : x ⟶ y) (g : x' ⟶ y'), e (f ⊗ₜ[k] g) = h.functor.map (Prod.mkHom f g) :=
  (CentreMonoidality.isDeligneProduct_of_isDeligneTensorProduct
    h.isDeligneTensorProduct).exists_homEquiv x y x' y'

/-- If `φ_P (a, b)` and `φ_P' (a', b')` are trivial in the two centres, then so is
`φ_Q (a ⊠ a', b ⊠ b')`, half-braiding included, when the carrier of `Q` is semisimple. -/
theorem BimoduleProduct.nonempty_iso_tensorUnit [IsLocallyFinite k Q.carrier]
    [IsSemisimple Q.carrier] (h : BimoduleProduct S T P P' Q) {a : A₁} {b : B₁} {a' : A₂} {b' : B₂}
    (e₁ : P.functor.obj (a, b) ≅ 𝟙_ (DrinfeldCenter P.carrier))
    (e₂ : P'.functor.obj (a', b') ≅ 𝟙_ (DrinfeldCenter P'.carrier)) :
    Nonempty (Q.functor.obj (S.functor.obj (a, a'), T.functor.obj (b, b')) ≅
      𝟙_ (DrinfeldCenter Q.carrier)) := by
  let := h.monoidal
  let U := h.functor
  let X := Q.functor.obj (S.functor.obj (a, a'), T.functor.obj (b, b'))
  let i₁ := (DrinfeldCenter.forget P.carrier).mapIso e₁
  let i₂ := (DrinfeldCenter.forget P'.carrier).mapIso e₂
  let c := h.centralIso.app ((a, b), (a', b'))
  let i : (DrinfeldCenter.forget Q.carrier).obj X ≅ 𝟙_ Q.carrier :=
    c.symm ≪≫ U.mapIso (Iso.prod i₁ i₂) ≪≫ (Functor.Monoidal.εIso U).symm
  have hQ : ∀ (F : Q.carrier ⥤ Q.carrier) [F.Additive] [F.Linear k], IsRightExactLinear k F :=
    fun F _ _ =>
      have : (CategoryTheory.Equivalence.refl (C := Q.carrier)).functor.Additive :=
        inferInstanceAs (𝟭 Q.carrier).Additive
      isRightExactLinear_of_equivalence_isSemisimple CategoryTheory.Equivalence.refl
        h.isDeligneTensorProduct.abelian F
  let α : tensorLeft ((DrinfeldCenter.forget Q.carrier).obj X) ⟶ tensorRight (𝟙_ Q.carrier) :=
    { app := fun z => (DrinfeldCenter.halfBraiding X z).hom ≫ z ◁ i.hom
      naturality := fun z z' g => by
        dsimp
        erw [reassoc_of% DrinfeldCenter.halfBraiding_naturality X g]
        rw [Category.assoc, whisker_exchange] }
  let β : tensorLeft ((DrinfeldCenter.forget Q.carrier).obj X) ⟶ tensorRight (𝟙_ Q.carrier) :=
    { app := fun z => i.hom ▷ z ≫ (λ_ z).hom ≫ (ρ_ z).inv
      naturality := fun z z' g => by
        dsimp
        rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, Category.assoc, Category.assoc,
          rightUnitor_inv_naturality] }
  have hkey : α = β := h.isDeligneTensorProduct.natTrans_ext h.isDeligneTensorProduct.abelian
      (hQ _) (hQ _) fun x y => by
    let q : P.carrier × P'.carrier := ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj (a, b)),
      (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj (a', b')))
    let σ : q ⊗ (x, y) ⟶ (x, y) ⊗ q :=
      Prod.mkHom (DrinfeldCenter.halfBraiding (P.functor.obj (a, b)) x).hom
        (DrinfeldCenter.halfBraiding (P'.functor.obj (a', b')) y).hom
    let e : q ⟶ 𝟙_ (P.carrier × P'.carrier) := Prod.mkHom i₁.hom i₂.hom
    have hσ : σ ≫ (x, y) ◁ e = e ▷ (x, y) ≫ (λ_ (x, y)).hom ≫ (ρ_ (x, y)).inv :=
      Prod.ext (DrinfeldCenter.halfBraiding_comm e₁.hom x).symm
        (DrinfeldCenter.halfBraiding_comm e₂.hom y).symm
    have hlaw : c.hom ▷ U.obj (x, y) ≫ (DrinfeldCenter.halfBraiding X (U.obj (x, y))).hom =
      μ U q (x, y) ≫ U.map σ ≫ δ U (x, y) q ≫ U.obj (x, y) ◁ c.hom :=
        h.centralIso_halfBraiding (a, b) (a', b') x y
    change (DrinfeldCenter.halfBraiding X (U.obj (x, y))).hom ≫ U.obj (x, y) ◁ i.hom =
      i.hom ▷ U.obj (x, y) ≫ (λ_ (U.obj (x, y))).hom ≫ (ρ_ (U.obj (x, y))).inv
    rw [← cancel_epi (c.hom ▷ U.obj (x, y)), reassoc_of% hlaw]
    have hi : c.hom ≫ i.hom = U.map e ≫ η U := c.hom_inv_id_assoc _
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, hi,
      MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc, ← Functor.map_comp_assoc, hσ,
      Functor.map_comp_assoc, ← μ_natural_left_assoc, comp_whiskerRight_assoc,
      Functor.map_comp_assoc, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv]
    simp
  let f : X ⟶ 𝟙_ (DrinfeldCenter Q.carrier) :=
    DrinfeldCenter.homMk i.hom fun z => (congrArg (fun t => t.app z) hkey).symm
  have : IsIso ((DrinfeldCenter.forget Q.carrier).map f) := inferInstanceAs (IsIso i.hom)
  have := isIso_of_reflects_iso f (DrinfeldCenter.forget Q.carrier)
  exact ⟨asIso f⟩

attribute [local instance] prodFstMonoidal prodSndMonoidal

/-- The isomorphism `φ_P (a, b) ⊠ φ_P' (a', b') ≅ φ_Q (a ⊠ a', b ⊠ b')` has no scalar freedom: if
two presentations share the functor of two variables and its monoidal structure and the isomorphism
of the second is `t` times that of the first, then `t = 1` as soon as the unit of `Q` is nonzero. -/
theorem BimoduleProduct.scalar_eq_one (h h' : BimoduleProduct S T P P' Q)
    (hf : h'.functor = h.functor) (hm : HEq h'.monoidal h.monoidal) (t : k)
    (ht : ∀ p : (A₁ × B₁) × (A₂ × B₂),
      HEq (h'.centralIso.hom.app p) (t • h.centralIso.hom.app p))
    (hne : 𝟙 (𝟙_ Q.carrier) ≠ 0) : t = 1 := by
  obtain ⟨U, hu, c, hc, hb⟩ := h
  obtain ⟨U', hu', c', hc', hb'⟩ := h'
  subst hf
  cases hm
  have ht' := eq_of_heq (ht (𝟙_ _))
  have e := hc.unit
  have e' := hc'.unit
  dsimp only at ht'
  rw [ht', Linear.comp_smul, e] at e'
  by_contra hne'
  let G := ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙
    S.functor).prod' ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙
      T.functor) ⋙ Q.functor ⋙ DrinfeldCenter.forget Q.carrier
  have h0 : (t - 1) • ε G = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact e'
  have hε := (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne')
  exact hne (by rw [← Functor.Monoidal.ε_η G, hε, Limits.zero_comp])

/-- Two monoidal bimodules between braided fusion categories have a product when their carriers are
multifusion categories. -/
theorem exists_bimoduleProduct [IsAlgClosed k] [IsFusion k A₁] [IsFusion k A₂] [IsFusion k A]
    [IsFusion k B₁] [IsFusion k B₂] [IsFusion k B] (S : BraidedProduct k A₁ A₂ A)
    (T : BraidedProduct k B₁ B₂ B) (P : CentralBimodule.{w, v, u} k A₁ B₁)
    (P' : CentralBimodule.{w, v, u} k A₂ B₂) [hP : IsMultifusion k P.carrier]
    [hP' : IsMultifusion k P'.carrier] :
    ∃ Q : CentralBimodule.{w, v, u} k A B, Nonempty (BimoduleProduct S T P P' Q) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := B)
  have : IsSemisimple A := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple B := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple P.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple P'.carrier := IsMultifusion.toIsSemisimple (k := k)
  let C := FinTensorCat.ofIsMultitensor P.carrier hP.toIsMultitensor inferInstance
  let C' := FinTensorCat.ofIsMultitensor P'.carrier hP'.toIsMultitensor inferInstance
  have : IsMultifusion k C.carrier := hP
  have : IsMultifusion k C'.carrier := hP'
  obtain ⟨E, ⟨U⟩⟩ := CentreMonoidality.exists_product C C'
  have : IsSemisimple C.carrier := ‹IsSemisimple P.carrier›
  have : IsSemisimple C'.carrier := ‹IsSemisimple P'.carrier›
  have hU := CentreMonoidality.isDeligneProduct_of_isDeligneTensorProduct U.isDeligneTensorProduct
  obtain ⟨_, _⟩ := CentreMonoidality.isLocallyFinite_and_isSemisimple hU
  have := E.isMultitensor
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.carrier)
  let E' : LinearMonoidalCat.{w, v, u} k := { carrier := E.carrier }
  obtain ⟨Q, V, m, hV, θ, hθ, h⟩ := exists_productBimodule
    S.isDeligneTensorProduct.isDeligneProduct S.isProdBraided
    T.isDeligneTensorProduct.isDeligneProduct T.isProdBraided P P' (E := E') (m := U.monoidal) hU
  obtain ⟨_, _⟩ := CentreMonoidality.isLocallyFinite_and_isSemisimple hV
  exact ⟨Q, ⟨⟨V, hV.isDeligneTensorProduct, θ, hθ, h⟩⟩⟩

/-- Two products of bimodules with multifusion carriers are equivalent. -/
theorem BimoduleProduct.isEquivalent [IsAlgClosed k] [IsFusion k A₁] [IsFusion k A₂]
    [IsFusion k A] [IsFusion k B₁] [IsFusion k B₂] [IsFusion k B] {S : BraidedProduct k A₁ A₂ A}
    {T : BraidedProduct k B₁ B₂ B} {P : CentralBimodule.{w, v, u} k A₁ B₁}
    {P' : CentralBimodule.{w, v, u} k A₂ B₂} [hP : IsMultifusion k P.carrier]
    [hP' : IsMultifusion k P'.carrier] {Q Q' : CentralBimodule.{w, v, u} k A B}
    (h : BimoduleProduct S T P P' Q) (h' : BimoduleProduct S T P P' Q') : Q.IsEquivalent Q' := by
  have : IsSemisimple P.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple P'.carrier := IsMultifusion.toIsSemisimple (k := k)
  let _ := h.monoidal
  let _ := h'.monoidal
  have hU := CentreMonoidality.isDeligneProduct_of_isDeligneTensorProduct h.isDeligneTensorProduct
  have hU' := CentreMonoidality.isDeligneProduct_of_isDeligneTensorProduct h'.isDeligneTensorProduct
  have := h.centralIso_isMonoidal
  have := h'.centralIso_isMonoidal
  have := isMonoidal_centralIsoCentre hU h.centralIso h.centralIso_halfBraiding
  have := isMonoidal_centralIsoCentre hU' h'.centralIso h'.centralIso_halfBraiding
  exact isEquivalent_of_pairCentral_iso S.isDeligneTensorProduct.isDeligneProduct
    T.isDeligneTensorProduct.isDeligneProduct hU hU'
    (centralIsoCentre hU h.centralIso h.centralIso_halfBraiding)
    (centralIsoCentre hU' h'.centralIso h'.centralIso_halfBraiding)

end BimoduleProduct

section IdentityBimodule

variable {k : Type w} [Field k] {A A' B : LinearMonoidalCat.{w, v, u} k} [BraidedCategory A]
  [∀ X : A, PreservesFiniteColimits (tensorLeft X)] [BraidedCategory A']
  [∀ X : A', PreservesFiniteColimits (tensorLeft X)] [BraidedCategory B]
  [∀ X : B, PreservesFiniteColimits (tensorLeft X)]

/-- The product of the identity bimodules of `A` and `A'` is the identity bimodule of `A ⊠ A'`. -/
theorem nonempty_bimoduleProduct_identity (S : BraidedProduct k A A' B) :
    Nonempty (BimoduleProduct S S (CentralBimodule.identity A) (CentralBimodule.identity A')
      (CentralBimodule.identity B)) :=
  ⟨BimoduleProduct.identity S⟩

end IdentityBimodule

section Vect

variable (k : Type w) [Field k]

/-- The tensor product of vector spaces presents `Vec` as `Vec ⊠ Vec`. -/
def BraidedProduct.vect : BraidedProduct k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
    (FGModuleCat.{w} k) where
  functor := tensor (FGModuleCat.{w} k)
  isProdBraided := tensor_braiding_iff.2 SymmetricCategory.symmetry
  isDeligneTensorProduct := DeligneTensorSanity.isDeligneTensorProduct_tensor_fgModuleCat k
  tensor_bilinear :=
    have := fgModuleCat_isFusion (k := k)
    CentreMonoidality.isRightExactBilinear_curriedTensor k _

/-- The vector spaces are a unit for the product: a product of `Vec` and the semisimple category
`A` is braided equivalent to `A`. -/
theorem BraidedProduct.isBraidedEquivalent_of_vect {k : Type w} [Field k] [IsAlgClosed k]
    {A : Type (w + 1)} [Category.{w} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A] [IsLocallyFinite k A] [IsSemisimple A]
    {B : Type (w + 1)} [Category.{w} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] (S : BraidedProduct k (FGModuleCat.{w} k) A B) :
    IsBraidedEquivalent k A B := by
  have := fgModuleCat_isSemisimple (k := k)
  have := fgModuleCat_isLocallyFinite (k := k)
  have hS := CentreMonoidality.isDeligneProduct_of_isDeligneTensorProduct S.isDeligneTensorProduct
  have : Fact (IsProdBraided S.functor) := ⟨S.isProdBraided⟩
  have := hS.additive_sndFunctor
  have := hS.linear_sndFunctor
  have : HasFiniteBiproducts A := IsLocallyFinite.hasFiniteBiproducts k A
  have hs (f : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k)) : ∃ a : k, f = a • 𝟙 _ :=
    let ⟨a, ha⟩ := fgModuleCat_unit_end.2 f
    ⟨a, ha.symm⟩
  have : (sndFunctor S.functor).Full := ⟨fun q =>
    let ⟨g, hg⟩ := hS.exists_eq_map_of_forall_eq_smul_left (𝟙 _) hs q
    ⟨g, hg.symm⟩⟩
  have : (sndFunctor S.functor).Faithful :=
    ⟨fun h => hS.eq_of_map_eq_left (fgModuleCat_id_unit_ne_zero k) h⟩
  have : (sndFunctor S.functor).EssSurj := ⟨fun Z => hS.exists_iso_map_unit_fgModuleCat Z⟩
  have : (sndFunctor S.functor).IsEquivalence := { }
  exact ⟨sndFunctor S.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, this⟩

attribute [local instance] monoidalProdSwap

/-- In a symmetric category the braiding is a monoidal isomorphism between `(x, y) ↦ y ⊗ x` and
`(x, y) ↦ x ⊗ y`. -/
theorem exists_isMonoidal_swap_comp_tensor (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    ∃ e : CategoryTheory.Prod.swap C C ⋙ tensor C ≅ tensor C, NatTrans.IsMonoidal e.hom := by
  refine ⟨NatIso.ofComponents (fun p => β_ p.2 p.1) fun f =>
    BraidedCategory.braiding_naturality f.2 f.1, ⟨?_, fun p q => ?_⟩⟩
  · change ((λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = (λ_ (𝟙_ C)).inv
    rw [id_tensorHom_id, Category.comp_id, braiding_tensorUnit_left, ← unitors_inv_equal]
    simp
  · change (tensorμ p.2 p.1 q.2 q.1 ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (β_ (p.2 ⊗ q.2) (p.1 ⊗ q.1)).hom = _
    rw [id_tensorHom_id, Category.comp_id]
    exact tensorμ_braiding_of_centralize _ _ _ _ (SymmetricCategory.symmetry _ _)

/-- The functor with the constant value `Vec`, and the identity bimodule of `Vec` at every
bimodule category, is symmetric monoidal. -/
theorem nonempty_symmetricMonoidalFunctor_vect [IsAlgClosed k] [CharZero k] :
    Nonempty (SymmetricMonoidalFunctor.{w, v, w, w + 1} k
      (fun _ : FinTensorCat.{w, v, v} k => CentralBimodule.vect k)
      fun _ => CentralBimodule.identity (CentralBimodule.vect k)) := by
  have hV : IsFusion k (CentralBimodule.vect k).carrier := fgModuleCat_isFusion (k := k)
  have hM : HasTrivialMugerCenter (CentralBimodule.vect k).carrier :=
    CentralizerSanity.vec_hasTrivialMugerCenter k
  exact ⟨{
    isNondegenerate := fun _ => ⟨hV, hM⟩
    isClosed := fun _ => ⟨hV.toIsMultifusion,
      (Checks.isClosed_identity_iff_hasTrivialMugerCenter.{w, w, w + 1} _).2 hM⟩
    map_congr := fun _ _ => CentralBimoduleSanity.isEquivalent_refl _
    map_id := fun _ => CentralBimoduleSanity.isEquivalent_refl _
    map_comp := fun _ _ _ => CentralBimodule.nonempty_relativeProduct_identity_vect k
    μIso := fun _ _ _ => BraidedProduct.vect k
    μIso_natural := fun _ _ _ _ _ => ⟨BimoduleProduct.identity _⟩
    associativity := fun _ _ _ _ _ _ _ _ _ _ => isAssociatedProduct_tensor _
    unit := fun _ => IsBraidedEquivalent.refl _ _
    left_unitality := fun _ _ _ _ _ => isLeftUnitProduct_tensor _
    braided := fun _ _ _ =>
      exists_isMonoidal_swap_comp_tensor (FGModuleCat.{w} k) }⟩

/-- The bimodule with zero carrier is not the product of two identity bimodules of `Vec`. -/
theorem isEmpty_bimoduleProduct_zeroVect
    (S : BraidedProduct k (CentralBimodule.vect k) (CentralBimodule.vect k)
      (CentralBimodule.vect k)) :
    IsEmpty (BimoduleProduct S S (CentralBimodule.identity (CentralBimodule.vect k))
      (CentralBimodule.identity (CentralBimodule.vect k)) (CentralBimodule.zeroVect k)) := by
  refine ⟨fun h => ?_⟩
  have : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  refine DeligneTensorSanity.not_isZero_obj h.isDeligneTensorProduct
    (L := FGModuleCat.{w} k) (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
    (fgModuleCat_isRightExactBilinear_curry_tensor k) (m := 𝟙_ (FGModuleCat.{w} k))
    (n := 𝟙_ (FGModuleCat.{w} k)) (fun h0 => ?_) (ZeroCat.isZero _)
  exact Simple.not_isZero (FGModuleCat.of k k) (h0.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)

/-- There is a small finite tensor category that is tensor equivalent to `Vec`. -/
theorem exists_isTensorEquivalent_vect :
    ∃ V : FinTensorCat.{w, w, w} k, IsTensorEquivalent k V.carrier (FGModuleCat.{w} k) := by
  have : IsFusion k (FGModuleCat.{w} k) := fgModuleCat_isFusion
  obtain ⟨D, _, _, _, _, hD, h⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, w, w} k (FGModuleCat.{w} k)
  have hr := IsMultitensor.rigid (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  exact ⟨{ carrier := D
           isFiniteAbelian := inferInstance
           tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k D hr
           rigid := hr }, h⟩

end Vect

section Constant

/-- A symmetric monoidal functor with constant values at the objects has the value `Vec`. -/
theorem SymmetricMonoidalFunctor.isBraidedEquivalent_of_const {k : Type w} [Field k]
    {B : LinearMonoidalCat.{w, v', max u' v'} k} [BraidedCategory B]
    [∀ X : B, PreservesFiniteColimits (tensorLeft X)]
    {F : ∀ {C D : FinTensorCat.{w, w, w} k}, FinBimodCat k C D →
      CentralBimodule.{w, v', max u' v'} k B B}
    (S : SymmetricMonoidalFunctor k (fun _ => B) F) :
    IsBraidedEquivalent k B (FGModuleCat.{w} k) :=
  (exists_isTensorEquivalent_vect k).elim fun _ hV => S.unit hV

open VecG groupCohomology

/-- No symmetric monoidal functor has the semion category as its constant value. -/
theorem isEmpty_symmetricMonoidalFunctor_semion
    [∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle semion), PreservesFiniteColimits (tensorLeft X)]
    (F : ∀ {C D : FinTensorCat.{0, 0, 0} ℂ}, FinBimodCat ℂ C D →
      CentralBimodule.{0, 0, 1} ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
        (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))) :
    IsEmpty (SymmetricMonoidalFunctor.{0, 0, 0, 1} ℂ
      (fun _ => { carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) }) F) :=
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  ⟨fun S => not_isBraidedEquivalent_drinfeldCenter_semion (FGModuleCat.{0} ℂ)
    ((isBraidedEquivalent_center_fgModuleCat ℂ).trans S.isBraidedEquivalent_of_const.symm)⟩

end Constant

section Centre

/-- The Drinfeld centre is a symmetric monoidal functor. -/
theorem nonempty_symmetricMonoidalFunctor_center (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] : Nonempty (SymmetricMonoidalFunctor k
      (fun C : FinTensorCat.{w, v, v} k => DrinfeldCenter.linearMonoidalCat k C.carrier)
      fun M => M.endBimodule) :=
  ⟨CentreMonoidality.centreFunctor⟩

end Centre

section Functor

variable {k : Type w} [Field k]
  {Z : FinTensorCat.{w, v, v} k → LinearMonoidalCat.{w, v', max u' v'} k}
  [∀ C, BraidedCategory (Z C)] [∀ C (X : Z C), PreservesFiniteColimits (tensorLeft X)]
  {F : ∀ {C D : FinTensorCat.{w, v, v} k}, FinBimodCat k C D →
    CentralBimodule.{w, v', max u' v'} k (Z C) (Z D)}

/-- A symmetric monoidal functor sends inverse bimodule categories to inverse bimodules. -/
theorem SymmetricMonoidalFunctor.exists_relativeProduct_isEquivalent_identity
    (S : SymmetricMonoidalFunctor k Z F) {C D : FinTensorCat.{w, v, v} k} {M : FinBimodCat k C D}
    {N : FinBimodCat k D C} (hM : IsSourceMorphism M) (hN : IsSourceMorphism N)
    (h : FinBimodCat.Composite M N (FinBimodCat.regular C)) :
    ∃ R : CentralBimodule.{w, v', max u' v'} k (Z C) (Z C),
      Nonempty (CentralBimodule.RelativeProduct (F M) (F N) R) ∧
        R.IsEquivalent (CentralBimodule.identity (Z C)) :=
  ⟨F (FinBimodCat.regular C), S.map_comp hM hN h, S.map_id hM.1⟩

attribute [local instance] monoidalProdSwap

/-- Compatibility with the right unit constraint follows from the one on the left and the
symmetry. -/
theorem SymmetricMonoidalFunctor.isRightUnitProduct (S : SymmetricMonoidalFunctor k Z F)
    {C V : FinTensorCat.{w, v, v} k} (hC : IsIndecomposableMultifusion k C.carrier)
    (hV : IsIndecomposableMultifusion k V.carrier)
    (hV' : IsTensorEquivalent k V.carrier (FGModuleCat.{w} k)) {T : FinTensorCat.Product C V C}
    (h : IsRightUnitProduct T.functor) : IsRightUnitProduct (S.μIso hC hV T).functor := by
  have hl : IsLeftUnitProduct T.swap.functor := by
    obtain ⟨ψ, h₁, h₂, h₃⟩ := h
    exact ⟨ψ, h₁, fun c c' => (congrArg (fun a => a ≫ _) (T.swap_μ c c' _ _)).trans (h₂ c c'),
      (congrArg (fun a => a ≫ _) T.swap_ε).trans h₃⟩
  obtain ⟨ψ, h₁, h₂, h₃⟩ := S.left_unitality hV hC hV' hl
  obtain ⟨e, he⟩ := S.braided hC hV T
  let R := (S.μIso hC hV T).functor
  let L := (S.μIso hV hC T.swap).functor
  let i : ∀ (v : Z V) (c : Z C), R.obj (c, v) ≅ L.obj (v, c) := fun v c => e.app (v, c)
  have hi : ∀ {v v' : Z V} {c c' : Z C} (g : v ⟶ v') (f : c ⟶ c'),
      R.map (Prod.mkHom f g) ≫ (i v' c').hom = (i v c).hom ≫ L.map (Prod.mkHom g f) :=
    fun g f => e.hom.naturality (Prod.mkHom g f)
  have ht : ∀ (v v' : Z V) (c c' : Z C), μ R (c, v) (c', v') ≫ (i (v ⊗ v') (c ⊗ c')).hom =
      ((i v c).hom ⊗ₘ (i v' c').hom) ≫ μ L (v, c) (v', c') := fun v v' c c' =>
    (congrArg (fun t => t ≫ _) ((congrArg (fun t => μ R _ _ ≫ t) (R.map_id _)).trans
      (Category.comp_id _))).symm.trans (he.tensor (v, c) (v', c'))
  have hu : ε R ≫ (i (𝟙_ (Z V)) (𝟙_ (Z C))).hom = ε L :=
    (congrArg (fun t => t ≫ _) ((congrArg (fun t => ε R ≫ t) (R.map_id _)).trans
      (Category.comp_id _))).symm.trans he.unit
  refine ⟨fun c => i (𝟙_ (Z V)) c ≪≫ ψ c, fun {c c'} f => ?_, fun c c' => ?_, ?_⟩
  · change R.map _ ≫ (i _ _).hom ≫ (ψ c').hom = ((i _ _).hom ≫ (ψ c).hom) ≫ f
    rw [reassoc_of% hi, h₁, Category.assoc]
  · change μ R _ _ ≫ R.map _ ≫ (i _ _).hom ≫ (ψ (c ⊗ c')).hom =
      ((i _ _).hom ≫ (ψ c).hom) ⊗ₘ ((i _ _).hom ≫ (ψ c').hom)
    rw [reassoc_of% hi, reassoc_of% ht, h₂, tensorHom_comp_tensorHom]
  · change ε R ≫ (i _ _).hom ≫ (ψ (𝟙_ (Z C))).hom = 𝟙 _
    rw [reassoc_of% hu, h₃]

end Functor

end FurtherTheorems.SymmetricCentre

end
