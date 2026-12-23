import Canon.AlgebraicGeometry.Perverse.Purity.EllipticFamily
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-! # Functoriality of cohomology in the coefficients

For a fixed scheme the maps `FrobeniusCohomologyWithCompactSupport.cohomologyMap` make `H^i(Y, K)` a
functor of `K`, and the maps given by a morphism of schemes are natural in the coefficients. -/

universe v₁ u₁ u v

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas

variable {k : Type u} [Field k] [Fintype k] {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
  (H : FrobeniusCohomologyWithCompactSupport.{v₁, u₁} k E) (L : Type u) [Field L] [Fintype L]
  [Algebra k L] {Y Z : Scheme.{u}} (s : Y ⟶ Spec (CommRingCat.of L))
  (t : Z ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType s] [QuasiCompact s]
  [LocallyOfFiniteType t] [QuasiCompact t]

/-- The isomorphism `(𝟙 Y)^*K ≅ K`. -/
def idIso {Y : Scheme.{u}} (K : H.formalism.Fiber Y) :
    (H.formalism.inverseImage (𝟙 Y)).obj K ≅ K :=
  (Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op Y⟩)).app K

/-- The map `H^i(Y, K) → H^i(Y, K')` given by `θ : K → K'`. -/
noncomputable def coefficientMap {K K' : H.formalism.Fiber Y} (θ : K ⟶ K') (i : ℤ) :
    (H.cohomology L s K i).Hom (H.cohomology L s K' i) :=
  H.cohomologyMap L s s (𝟙 Y) (Category.id_comp s) ((idIso H K).hom ≫ θ) i

variable {s t}

/-- `cohomologyMap_comp` for a morphism equal to the composite. -/
theorem cohomologyMap_comp' {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType r] [QuasiCompact r] (g : X ⟶ Y) (hg : g ≫ s = r) (f : Y ⟶ Z)
    (hf : f ≫ t = s) (e : X ⟶ Z) (he : g ≫ f = e) (het : e ≫ t = r) {M : H.formalism.Fiber Z}
    {K : H.formalism.Fiber Y} {N : H.formalism.Fiber X}
    (φ : (H.formalism.inverseImage f).obj M ⟶ K) (ψ : (H.formalism.inverseImage g).obj K ⟶ N)
    (i : ℤ) :
    (H.cohomologyMap L r t e het ((H.formalism.sheaves.mapComp' f.op.toLoc g.op.toLoc e.op.toLoc
        (by rw [← he]; rfl)).hom.toNatTrans.app M ≫
        (H.formalism.inverseImage g).map φ ≫ ψ) i).toLinearMap =
      (H.cohomologyMap L r s g hg ψ i).toLinearMap ∘ₗ
        (H.cohomologyMap L s t f hf φ i).toLinearMap := by
  subst he
  refine (congrArg (fun e ↦ (H.cohomologyMap L r t (g ≫ f) het (e.hom.toNatTrans.app M ≫
    (H.formalism.inverseImage g).map φ ≫ ψ) i).toLinearMap)
      (H.formalism.sheaves.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc)).trans
        (H.cohomologyMap_comp L r s t g hg f hf het φ ψ i)

/-- A diagram chase: `φ` is the conjugate of `w` by `m'` and `m`. -/
theorem comp_eq_of_comm {C : Type*} [Category C] {A A' B B' D : C} {u : A ⟶ A'} {w : A' ⟶ B'}
    {m : B' ⟶ B} {m' : A' ⟶ A} {φ : A ⟶ B} (h : w ≫ m = m' ≫ φ) (hu : u ≫ m' = 𝟙 A) (θ : B ⟶ D) :
    φ ≫ θ = u ≫ w ≫ m ≫ θ := by
  rw [reassoc_of% h, reassoc_of% hu]

/-- A diagram chase: a functor `F` respects `θ = (θ ∘ b) ∘ a` for `b ∘ a = 1`. -/
theorem map_comp_eq_of_comm {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A A' B : C} {X : D}
    {a : A ⟶ A'} {b : A' ⟶ A} {u : F.obj A ⟶ F.obj A'} (hu : u = F.map a) (hab : a ≫ b = 𝟙 A)
    (θ : A ⟶ B) (φ : F.obj B ⟶ X) : F.map θ ≫ φ = u ≫ F.map (b ≫ θ) ≫ φ := by
  rw [hu, ← Category.assoc, ← F.map_comp, reassoc_of% hab]

/-- Following the map given by `f` and `φ : f^*M → K` by the one given by `θ : K → K'` is the map
given by `f` and `θ ∘ φ`. -/
theorem cohomologyMap_comp_coefficientMap (f : Y ⟶ Z) (hf : f ≫ t = s) {M : H.formalism.Fiber Z}
    {K K' : H.formalism.Fiber Y} (φ : (H.formalism.inverseImage f).obj M ⟶ K) (θ : K ⟶ K') (i : ℤ) :
    (H.cohomologyMap L s t f hf (φ ≫ θ) i).toLinearMap =
      (coefficientMap H L s θ i).toLinearMap ∘ₗ (H.cohomologyMap L s t f hf φ i).toLinearMap := by
  refine Eq.trans ?_ (cohomologyMap_comp' H L s (𝟙 Y) (Category.id_comp s) f hf f
    (Category.id_comp f) hf φ _ i)
  congr 2
  exact comp_eq_of_comm ((H.formalism.sheaves.mapId ⟨Opposite.op Y⟩).hom.toNatTrans.naturality φ)
    ((congrArg (· ≫ _) (H.formalism.sheaves.mapComp'_comp_id_hom_app f.op.toLoc M)).trans
      ((Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op Y⟩)).inv_hom_id_app _)) θ

/-- Preceding the map given by `f` and `φ : f^*M → K` by the one given by `θ : M' → M` is the map
given by `f` and `φ ∘ f^*θ`. -/
theorem coefficientMap_comp_cohomologyMap (f : Y ⟶ Z) (hf : f ≫ t = s) {M M' : H.formalism.Fiber Z}
    {K : H.formalism.Fiber Y} (φ : (H.formalism.inverseImage f).obj M ⟶ K) (θ : M' ⟶ M) (i : ℤ) :
    (H.cohomologyMap L s t f hf ((H.formalism.inverseImage f).map θ ≫ φ) i).toLinearMap =
      (H.cohomologyMap L s t f hf φ i).toLinearMap ∘ₗ (coefficientMap H L t θ i).toLinearMap := by
  refine Eq.trans ?_ (cohomologyMap_comp' H L s f hf (𝟙 Z) (Category.id_comp t) f
    (Category.comp_id f) hf _ φ i)
  congr 2
  exact map_comp_eq_of_comm (H.formalism.inverseImage f)
    (H.formalism.sheaves.mapComp'_id_comp_hom_app f.op.toLoc M')
    ((Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op Z⟩)).inv_hom_id_app M') θ φ

variable (s)

/-- The identity of `K` gives the identity of `H^i(Y, K)`. -/
theorem coefficientMap_id (K : H.formalism.Fiber Y) (i : ℤ) :
    (coefficientMap H L s (𝟙 K) i).toLinearMap = LinearMap.id := by
  rw [coefficientMap, Category.comp_id]
  exact H.cohomologyMap_id L s K i

/-- `H^i(Y, K)` respects the composition of maps of coefficients. -/
theorem coefficientMap_comp {K K' K'' : H.formalism.Fiber Y} (θ : K ⟶ K') (θ' : K' ⟶ K'') (i : ℤ) :
    (coefficientMap H L s (θ ≫ θ') i).toLinearMap =
      (coefficientMap H L s θ' i).toLinearMap ∘ₗ (coefficientMap H L s θ i).toLinearMap := by
  rw [coefficientMap, ← Category.assoc]
  exact cohomologyMap_comp_coefficientMap H L (𝟙 Y) (Category.id_comp s) _ θ' i

/-- The isomorphism `H^i(Y, K) ≅ H^i(Y, K')` given by `e : K ≅ K'`. -/
noncomputable def coefficientIso {K K' : H.formalism.Fiber Y} (e : K ≅ K') (i : ℤ) :
    (H.cohomology L s K i).Iso (H.cohomology L s K' i) where
  degree_eq := (coefficientMap H L s e.hom i).degree_eq
  toLinearEquiv := LinearEquiv.ofLinearMap (coefficientMap H L s e.hom i).toLinearMap
    (coefficientMap H L s e.inv i).toLinearMap
    (by rw [← coefficientMap_comp, e.inv_hom_id, coefficientMap_id])
    (by rw [← coefficientMap_comp, e.hom_inv_id, coefficientMap_id])
  map_frobenius := (coefficientMap H L s e.hom i).map_frobenius

/-- The map given by the identity of `Y` and an isomorphism `(𝟙 Y)^*M ≅ K` is bijective. -/
theorem bijective_cohomologyMap_id {M K : H.formalism.Fiber Y}
    (φ : (H.formalism.inverseImage (𝟙 Y)).obj M ⟶ K) [IsIso φ] (i : ℤ) :
    Function.Bijective (H.cohomologyMap L s s (𝟙 Y) (Category.id_comp s) φ i).toLinearMap := by
  rw [← (idIso H M).hom_inv_id_assoc φ]
  exact (coefficientIso H L s ((idIso H M).symm ≪≫ asIso φ) i).toLinearEquiv.bijective

/-- Forgetting supports is natural in the coefficients: for `θ : K → K'` the maps
`H^i_c(Y, K) → H^i(Y, K) → H^i(Y, K')` and `H^i_c(Y, K) → H^i_c(Y, K') → H^i(Y, K')` agree. -/
theorem forgetSupports_naturality (j : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j]
    (t : Z ⟶ Spec (CommRingCat.of L)) [IsProper t] {K K' : H.formalism.Fiber Y} (θ : K ⟶ K')
    (i : ℤ) :
    (H.forgetSupports L j t K' i).toLinearMap ∘ₗ
        (coefficientMap H L t ((H.extensionByZero j).map θ) i).toLinearMap =
      (coefficientMap H L (j ≫ t) θ i).toLinearMap ∘ₗ
        (H.forgetSupports L j t K i).toLinearMap := by
  refine (coefficientMap_comp_cohomologyMap H L j rfl _ _ i).symm.trans
    (Eq.trans ?_ (cohomologyMap_comp_coefficientMap H L j rfl _ θ i))
  congr 2
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact ((H.extensionByZeroAdjunction j).unit.naturality θ).symm

end ComplementaryLemmas
