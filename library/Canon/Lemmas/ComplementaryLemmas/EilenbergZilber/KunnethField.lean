import Canon.Algebra.Homology.Kunneth
import Canon.Lemmas.Homology.HomotopyOverField
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The Künneth map for complexes of vector spaces of any shape

For complexes of vector spaces the cross product of classes is a natural isomorphism from the
tensor product of the graded homologies to the homology of the tensor product.  A complex is
replaced by its homology with zero differentials, to which it is homotopy equivalent.

## Main results

* `ComplementaryLemmas.EilenbergZilber.kunnethMap_naturality`: the cross product is natural.
* `ComplementaryLemmas.EilenbergZilber.bijective_kunnethMap`: it is bijective over a field.
-/

universe u

open CategoryTheory Limits HomologicalComplex
open MonoidalCategory hiding tensorObj tensorHom

noncomputable section

namespace ComplementaryLemmas.EilenbergZilber

/-- The tensor product of the projections to homology is an epimorphism. -/
theorem epi_homologyπ_tensor {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
    (X Y : HomologicalComplex (ModuleCat.{u} R) c) (p q : ι) :
    Epi (X.homologyπ p ⊗ₘ Y.homologyπ q) :=
  (ModuleCat.epi_iff_surjective _).2 (TensorProduct.map_surjective
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
      ((ModuleCat.epi_iff_surjective _).1 inferInstance))

/-- The complex with given objects and zero differentials. -/
def zeroComplex {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)
    (A : ι → C) : HomologicalComplex C c where
  X := A
  d _ _ := 0

/-- A complex of vector spaces is homotopy equivalent to one with zero differentials. -/
theorem exists_homotopyEquiv_zeroComplex {k : Type u} [Field k] {ι : Type*} {c : ComplexShape ι}
    (X : HomologicalComplex (ModuleCat.{u} k) c) :
    ∃ A : ι → ModuleCat.{u} k, Nonempty (HomotopyEquiv (zeroComplex c A) X) := by
  have hs (p : ι) : ∃ s : X.homology p ⟶ X.cycles p, s ≫ X.homologyπ p = 𝟙 _ := by
    obtain ⟨s, hs⟩ := (X.homologyπ p).hom.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 inferInstance))
    exact ⟨ModuleCat.ofHom s, ModuleCat.hom_ext hs⟩
  choose s hs using hs
  let H := zeroComplex c fun p => X.homology p
  let φ : H ⟶ X :=
    { f p := s p ≫ X.iCycles p
      comm' i j _ := by simp [H, zeroComplex] }
  have hiso (p : ι) : IsIso (homologyMap φ p) := by
    have hi : IsIso (H.iCycles p) := H.isIso_iCycles p _ rfl rfl
    have : IsIso (H.homologyπ p) := H.isIso_homologyπ _ p rfl rfl
    have h : cyclesMap φ p = H.iCycles p ≫ s p := by
      rw [← cancel_mono (X.iCycles p), cyclesMap_i]
      rfl
    have h' : H.homologyπ p ≫ homologyMap φ p = H.iCycles p := by
      rw [homologyπ_naturality, h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (H.iCycles p ≫ ·) (hs p)).trans (Category.comp_id _))
    have : IsIso (H.homologyπ p ≫ homologyMap φ p) := h' ▸ hi
    exact IsIso.of_isIso_comp_left (H.homologyπ p) _
  have : QuasiIso φ := ⟨fun p => (quasiIsoAt_iff_isIso_homologyMap φ p).2 (hiso p)⟩
  obtain ⟨e, -⟩ := nonempty_homotopyEquiv_of_quasiIso φ
  exact ⟨_, ⟨e⟩⟩

variable {ι : Type} [AddCommMonoid ι] [DecidableEq ι] {c : ComplexShape ι} [c.TensorSigns]

section Ring

variable {R : Type u} [CommRing R]
  [∀ X Y : HomologicalComplex (ModuleCat.{u} R) c, HasTensor X Y]

/-- On cycles the cross product is the tensor product of cycles. -/
theorem kunnethPair_fac (X Y : HomologicalComplex (ModuleCat.{u} R) c) (p q n : ι)
    (h : p + q = n) : (X.homologyπ p ⊗ₘ Y.homologyπ q) ≫ kunnethPair X Y p q n h =
      cyclesTensorCycles X Y p q n h ≫ (tensorObj X Y).homologyπ n := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  exact (congrArg (X.cycles p ◁ Y.homologyπ q ≫ ·) (Cofork.IsColimit.π_desc' _ _ _)).trans
    (Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit (tensorLeft (X.cycles p)) _
      (Y.homologyIsCokernel (c.prev q) q rfl)) _ _)

variable {X Y X' Y' : HomologicalComplex (ModuleCat.{u} R) c} (f : X ⟶ X') (g : Y ⟶ Y')

/-- The cross product of classes is natural. -/
theorem kunnethPair_naturality (p q n : ι) (h : p + q = n) :
    (homologyMap f p ⊗ₘ homologyMap g q) ≫ kunnethPair X' Y' p q n h =
      kunnethPair X Y p q n h ≫ homologyMap (tensorHom f g) n := by
  have hc : (cyclesMap f p ⊗ₘ cyclesMap g q) ≫ cyclesTensorCycles X' Y' p q n h =
      cyclesTensorCycles X Y p q n h ≫ cyclesMap (tensorHom f g) n := by
    rw [← cancel_mono ((tensorObj X' Y').iCycles n)]
    simp only [cyclesTensorCycles, Category.assoc, liftCycles_i, cyclesMap_i, liftCycles_i_assoc]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, cyclesMap_i, cyclesMap_i,
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    congr 1
    refine Eq.trans ?_ (ι_mapBifunctorMap f g (curriedTensor _) _ p q n h).symm
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    rfl
  have := epi_homologyπ_tensor X Y p q
  rw [← cancel_epi (X.homologyπ p ⊗ₘ Y.homologyπ q),
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, homologyπ_naturality, homologyπ_naturality,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, kunnethPair_fac,
    reassoc_of% kunnethPair_fac X Y p q n h, ← Category.assoc, hc, Category.assoc,
    homologyπ_naturality]

/-- The Künneth map on a summand. -/
theorem kunnethMap_lof (X Y : HomologicalComplex (ModuleCat.{u} R) c) (n : ι)
    (pq : {ij : ι × ι // ij.1 + ij.2 = n})
    (z : TensorProduct R (X.homology pq.1.1) (Y.homology pq.1.2)) :
    kunnethMap X Y n (DirectSum.lof R _ _ pq z) =
      (kunnethPair X Y pq.1.1 pq.1.2 n pq.2).hom z :=
  DirectSum.toModule_lof ..

/-- The Künneth map is natural. -/
theorem kunnethMap_naturality (n : ι) :
    kunnethMap X' Y' n ∘ₗ DirectSum.lmap (fun pq : {ij : ι × ι // ij.1 + ij.2 = n} =>
        TensorProduct.map (homologyMap f pq.1.1).hom (homologyMap g pq.1.2).hom) =
      (homologyMap (tensorHom f g) n).hom ∘ₗ kunnethMap X Y n := by
  refine DirectSum.linearMap_ext R fun pq => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, kunnethMap_lof]
  exact congrArg (fun φ => φ.hom z) (kunnethPair_naturality f g _ _ n pq.2)

/-- The tensor product of homotopy equivalences is invertible on homology. -/
theorem isIso_homologyMap_tensorHom (e : HomotopyEquiv X X') (e' : HomotopyEquiv Y Y') (n : ι) :
    IsIso (homologyMap (tensorHom e.hom e'.hom) n) := by
  have hcomp {A B A' B' A'' B'' : HomologicalComplex (ModuleCat.{u} R) c} (a : A ⟶ A')
      (b : B ⟶ B') (a' : A' ⟶ A'') (b' : B' ⟶ B'') :
      tensorHom a b ≫ tensorHom a' b' = tensorHom (a ≫ a') (b ≫ b') := by
    refine HomologicalComplex.hom_ext _ _ fun j => mapBifunctor.hom_ext fun i₁ i₂ h => ?_
    rw [comp_f, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap, ι_mapBifunctorMap]
    change (a.f i₁ ▷ _) ≫ (_ ◁ b.f i₂) ≫ (a'.f i₁ ▷ _) ≫ (_ ◁ b'.f i₂) ≫ _ =
      ((a.f i₁ ≫ a'.f i₁) ▷ _) ≫ (_ ◁ (b.f i₂ ≫ b'.f i₂)) ≫ _
    rw [← MonoidalCategory.tensorHom_def_assoc, ← MonoidalCategory.tensorHom_def_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc]
  have hid (A B : HomologicalComplex (ModuleCat.{u} R) c) : tensorHom (𝟙 A) (𝟙 B) = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun j => mapBifunctor.hom_ext fun i₁ i₂ h => by simp
  have hinv {A B A' B' : HomologicalComplex (ModuleCat.{u} R) c} (a : HomotopyEquiv A A')
      (b : HomotopyEquiv B B') :
      homologyMap (tensorHom a.hom b.hom) n ≫ homologyMap (tensorHom a.inv b.inv) n = 𝟙 _ := by
    rw [← homologyMap_comp, hcomp,
      (mapBifunctorMapHomotopy₁ a.homotopyHomInvId (b.hom ≫ b.inv) (curriedTensor _)
        c).homologyMap_eq,
      (mapBifunctorMapHomotopy₂ (𝟙 A) b.homotopyHomInvId (curriedTensor _) c).homologyMap_eq]
    exact (congrArg (homologyMap · n) (hid A B)).trans (homologyMap_id _ _)
  exact ⟨homologyMap (tensorHom e.inv e'.inv) n, hinv e e', hinv e.symm e'.symm⟩

end Ring

variable {k : Type u} [Field k]
  [∀ X Y : HomologicalComplex (ModuleCat.{u} k) c, HasTensor X Y]

/-- The Künneth map of complexes with zero differentials is bijective. -/
theorem bijective_kunnethMap_zeroComplex (A B : ι → ModuleCat.{u} k) (n : ι) :
    Function.Bijective (kunnethMap (zeroComplex c A) (zeroComplex c B) n) := by
  set X := zeroComplex c A
  set Y := zeroComplex c B
  have hd (i j : ι) : (tensorObj X Y).d i j = 0 := mapBifunctor.hom_ext fun p q h => by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, comp_zero]
    have h₁ : mapBifunctor.d₁ X Y (curriedTensor _) c p q j = 0 := by
      by_cases hp : c.Rel p (c.next p)
      · rw [mapBifunctor.d₁_eq' X Y _ _ hp, show X.d p _ = 0 from rfl]
        simp
      · exact mapBifunctor.d₁_eq_zero X Y _ _ _ _ _ hp
    have h₂ : mapBifunctor.d₂ X Y (curriedTensor _) c p q j = 0 := by
      by_cases hq : c.Rel q (c.next q)
      · rw [mapBifunctor.d₂_eq' X Y _ _ _ hq, show Y.d q _ = 0 from rfl]
        simp
      · exact mapBifunctor.d₂_eq_zero X Y _ _ _ _ _ hq
    rw [h₁, h₂, add_zero]
  have := (tensorObj X Y).isIso_iCycles n _ rfl (hd _ _)
  have := (tensorObj X Y).isIso_homologyπ _ n rfl (hd _ _)
  have (p : ι) : IsIso (X.iCycles p) := X.isIso_iCycles p _ rfl rfl
  have (p : ι) : IsIso (X.homologyπ p) := X.isIso_homologyπ _ p rfl rfl
  have (q : ι) : IsIso (Y.iCycles q) := Y.isIso_iCycles q _ rfl rfl
  have (q : ι) : IsIso (Y.homologyπ q) := Y.isIso_homologyπ _ q rfl rfl
  let E : (tensorObj X Y).homology n ⟶ (tensorObj X Y).X n :=
    inv ((tensorObj X Y).homologyπ n) ≫ (tensorObj X Y).iCycles n
  let lof (p q : ι) (h : p + q = n) : X.homology p ⊗ Y.homology q ⟶ ModuleCat.of k
      (GradedModule.Tensor k (fun p => X.homology p) (fun q => Y.homology q) n) :=
    ModuleCat.ofHom (DirectSum.lof k {ij : ι × ι // ij.1 + ij.2 = n}
      (fun pq => TensorProduct k (X.homology pq.1.1) (Y.homology pq.1.2)) ⟨(p, q), h⟩)
  let G : (tensorObj X Y).X n ⟶
      ModuleCat.of k (GradedModule.Tensor k (fun p => X.homology p) (fun q => Y.homology q) n) :=
    mapBifunctorDesc fun p q h => ((inv (X.iCycles p) ≫ X.homologyπ p) ⊗ₘ
      (inv (Y.iCycles q) ≫ Y.homologyπ q)) ≫ lof p q h
  let K : ModuleCat.of k (GradedModule.Tensor k (fun p => X.homology p) (fun q => Y.homology q) n) ⟶
      (tensorObj X Y).homology n := ModuleCat.ofHom (kunnethMap X Y n)
  have hK (p q : ι) (h : p + q = n) : lof p q h ≫ K ≫ E =
      ((inv (X.homologyπ _) ≫ X.iCycles _) ⊗ₘ (inv (Y.homologyπ _) ≫ Y.iCycles _)) ≫
        ιTensorObj X Y _ _ n h := by
    have h' : lof p q h ≫ K = kunnethPair X Y p q n h :=
      ModuleCat.hom_ext (LinearMap.ext fun z => kunnethMap_lof X Y n ⟨(p, q), h⟩ z)
    rw [reassoc_of% h']
    have := epi_homologyπ_tensor X Y p q
    rw [← cancel_epi (X.homologyπ p ⊗ₘ Y.homologyπ q), reassoc_of% kunnethPair_fac X Y p q n h]
    simp only [E, IsIso.hom_inv_id_assoc, cyclesTensorCycles, liftCycles_i]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc]
  have h₁ : G ≫ K ≫ E = 𝟙 _ := mapBifunctor.hom_ext fun p q h => by
    simp only [G, ι_mapBifunctorDesc_assoc, Category.assoc, Category.comp_id, hK]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp
  have h₂ : (K ≫ E) ≫ G = 𝟙 _ := by
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun pq => ?_)
    have e := congrArg (· ≫ G) (hK pq.1.1 pq.1.2 pq.2)
    simp only [G, Category.assoc, ι_mapBifunctorDesc] at e
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc] at e
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at e
    exact congrArg ModuleCat.Hom.hom e
  have hKE : IsIso (K ≫ E) := ⟨G, h₂, h₁⟩
  have : IsIso K := IsIso.of_isIso_comp_right K E
  exact ConcreteCategory.bijective_of_isIso K

/-- **The Künneth theorem over a field.**  The cross product is bijective in every degree. -/
theorem bijective_kunnethMap (X Y : HomologicalComplex (ModuleCat.{u} k) c) (n : ι) :
    Function.Bijective (kunnethMap X Y n) := by
  obtain ⟨A, ⟨e⟩⟩ := exists_homotopyEquiv_zeroComplex X
  obtain ⟨B, ⟨e'⟩⟩ := exists_homotopyEquiv_zeroComplex Y
  have := isIso_homologyMap_tensorHom e e' n
  have h := (ConcreteCategory.bijective_of_isIso (homologyMap (tensorHom e.hom e'.hom) n)).comp
    (bijective_kunnethMap_zeroComplex A B n)
  rw [← LinearMap.coe_comp, ← kunnethMap_naturality, LinearMap.coe_comp] at h
  let L (pq : {ij : ι × ι // ij.1 + ij.2 = n}) : _ ≃ₗ[k] _ :=
    TensorProduct.congr (e.toHomologyIso pq.1.1).toLinearEquiv
      (e'.toHomologyIso pq.1.2).toLinearEquiv
  exact (Function.Bijective.of_comp_iff _ (DFinsupp.mapRange.linearEquiv L).bijective).1 h

end ComplementaryLemmas.EilenbergZilber
