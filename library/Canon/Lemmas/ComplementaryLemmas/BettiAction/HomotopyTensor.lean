import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The tensor product of a complex with a vector space

Up to homotopy the maps from `K ⊗ M`, for a complex `K` and a projective module `M`, are the linear
families, indexed by `M`, of maps from `K`. So over a field the functor `M ↦ K ⊗ M` to the homotopy
category is a left adjoint.

## Main results

* `ComplementaryLemmas.HomotopyTensor.bijective_toHom`: the maps from `K ⊗ M`.
* `ComplementaryLemmas.HomotopyTensor.tensorAdjunction`: the adjunction over a field.
-/

universe u

open CategoryTheory MonoidalCategory CochainComplex.HomComplex

noncomputable section

namespace ComplementaryLemmas.HomotopyTensor

variable {k : Type u} [CommRing k] (M : ModuleCat.{u} k)

/-- The complex `K ⊗ M`. -/
abbrev tensor (K : CochainComplex (ModuleCat.{u} k) ℤ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  ((tensorRight M).mapHomologicalComplex _).obj K

/-- The map `x ↦ x ⊗ m` from `K` to `K ⊗ M`, linear in `m`. -/
def insert (K : CochainComplex (ModuleCat.{u} k) ℤ) : M →ₗ[k] (K ⟶ tensor M K) where
  toFun m :=
    { f := fun i => ModuleCat.ofHom ((TensorProduct.mk k (K.X i) M).flip m)
      comm' := fun i j _ => by
        ext x
        rfl }
  map_add' m n := by
    ext i x
    exact TensorProduct.tmul_add x m n
  map_smul' r m := by
    ext i x
    exact TensorProduct.tmul_smul r x m

variable {M} {K L : CochainComplex (ModuleCat.{u} k) ℤ}

/-- Two maps on a tensor product agree if they do on the elements `x ⊗ m`. -/
theorem hom_ext {N P : ModuleCat.{u} k} {f g : N ⊗ M ⟶ P}
    (h : ∀ m : M, ModuleCat.ofHom ((TensorProduct.mk k N M).flip m) ≫ f =
      ModuleCat.ofHom ((TensorProduct.mk k N M).flip m) ≫ g) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext' fun x m =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h m)) x)

/-- A linear family of chain maps from `K` comes from a chain map from `K ⊗ M`. -/
theorem exists_insert_comp (g : M →ₗ[k] (K ⟶ L)) :
    ∃ h : tensor M K ⟶ L, ∀ m, insert M K m ≫ h = g m := by
  let φ : ∀ i, M →ₗ[k] K.X i →ₗ[k] L.X i := fun i =>
    { toFun := fun m => ((g m).f i).hom
      map_add' := fun m n => by rw [map_add]; rfl
      map_smul' := fun r m => by rw [map_smul]; rfl }
  refine ⟨{ f := fun i => ModuleCat.ofHom (TensorProduct.lift (φ i).flip)
            comm' := fun i j _ => ?_ }, fun m => ?_⟩
  · refine hom_ext fun m => ?_
    ext x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((g m).comm i j)) x
  · ext i x
    rfl

/-- A chain map from `K ⊗ M` that is homotopic to zero on every `x ↦ x ⊗ m` is homotopic to zero,
for projective modules `M`. -/
theorem homotopy_zero [Module.Projective k M] (h : tensor M K ⟶ L)
    (hh : ∀ m, Nonempty (Homotopy (insert M K m ≫ h) 0)) : Nonempty (Homotopy h 0) := by
  let φ : M →ₗ[k] Cochain K L 0 :=
    { toFun := fun m => Cochain.ofHom (insert M K m ≫ h)
      map_add' := fun m n => by rw [map_add, Preadditive.add_comp, Cochain.ofHom_add]
      map_smul' := fun r m => by
        rw [map_smul, Linear.smul_comp]
        ext p : 1
        simp }
  let δ₀ : Cochain K L (-1) →ₗ[k] Cochain K L 0 := δ_hom k K L (-1) 0
  have hφ : ∀ m, φ m ∈ LinearMap.range δ₀ := fun m => by
    obtain ⟨H⟩ := hh m
    obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ H
    refine ⟨z, ?_⟩
    rw [Cochain.ofHom_zero, add_zero] at hz
    exact hz.symm
  obtain ⟨z, hz⟩ := Module.projective_lifting_property δ₀.rangeRestrict
    (φ.codRestrict _ hφ) δ₀.surjective_rangeRestrict
  have hz' : ∀ m, δ (-1) 0 (z m) = Cochain.ofHom (insert M K m ≫ h) := fun m =>
    congrArg Subtype.val (LinearMap.congr_fun hz m)
  let ψ : ∀ p q (hpq : p + (-1) = q), M →ₗ[k] K.X p →ₗ[k] L.X q := fun p q hpq =>
    { toFun := fun m => ((z m).v p q hpq).hom
      map_add' := fun m n => by rw [map_add]; rfl
      map_smul' := fun r m => by rw [map_smul]; rfl }
  let Z : Cochain (tensor M K) L (-1) :=
    Cochain.mk fun p q hpq => ModuleCat.ofHom (TensorProduct.lift (ψ p q hpq).flip)
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨Z, ?_⟩⟩
  rw [Cochain.ofHom_zero, add_zero]
  ext p : 1
  refine hom_ext fun m => ?_
  have h1 := Cochain.congr_v (hz' m) p p (add_zero p)
  rw [δ_v (-1) 0 (by simp) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl] at h1
  rw [δ_v (-1) 0 (by simp) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl]
  ext x
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x).symm

open HomotopyCategory

variable (K)

/-- The functor `M ↦ K ⊗ M` to the homotopy category. -/
def tensorFunctor : ModuleCat.{u} k ⥤ HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ) where
  obj M := (quotient _ _).obj (tensor M K)
  map φ := (quotient _ _).map ((NatTrans.mapHomologicalComplex ((tensoringRight _).map φ) _).app K)
  map_id M := by
    rw [(tensoringRight (ModuleCat.{u} k)).map_id]
    exact congrArg (quotient _ _).map
      (congrArg (fun t => NatTrans.app t K) (NatTrans.mapHomologicalComplex_id _ _))
  map_comp φ ψ := by
    rw [(tensoringRight (ModuleCat.{u} k)).map_comp]
    exact (congrArg (quotient _ _).map
      (congrArg (fun t => NatTrans.app t K) (NatTrans.mapHomologicalComplex_comp _ _ _))).trans
        ((quotient _ _).map_comp _ _)

/-- A map out of `K ⊗ M` gives a map out of `K` for every element of `M`. -/
def toHom (M : ModuleCat.{u} k) (L : HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ))
    (f : (quotient _ _).obj (tensor M K) ⟶ L) : M →ₗ[k] ((quotient _ _).obj K ⟶ L) where
  toFun m := (quotient _ _).map (insert M K m) ≫ f
  map_add' m n := by rw [map_add, Functor.map_add, Preadditive.add_comp]
  map_smul' r m := by
    rw [map_smul, Functor.map_smul, Linear.smul_comp]
    rfl

/-- For projective modules these maps determine each other. -/
theorem bijective_toHom (M : ModuleCat.{u} k) [Module.Projective k M]
    (L : HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) :
    Function.Bijective (toHom K M L) := by
  obtain ⟨L, rfl⟩ := quotient_obj_surjective L
  constructor
  · intro f g hfg
    obtain ⟨f, rfl⟩ := (quotient _ _).map_surjective f
    obtain ⟨g, rfl⟩ := (quotient _ _).map_surjective g
    refine sub_eq_zero.1 ?_
    rw [← Functor.map_sub]
    refine (quotient_map_eq_zero_iff _).2 (homotopy_zero _ fun m =>
      (quotient_map_eq_zero_iff _).1 ?_)
    rw [Preadditive.comp_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp, sub_eq_zero]
    exact LinearMap.congr_fun hfg m
  · intro g
    obtain ⟨g', hg'⟩ := Module.projective_lifting_property
      ((quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).mapLinearMap k (X := K) (Y := L)) g
      (quotient _ _).map_surjective
    obtain ⟨h, hh⟩ := exists_insert_comp g'
    refine ⟨(quotient _ _).map h, LinearMap.ext fun m => ?_⟩
    refine ((quotient _ _).map_comp _ _).symm.trans ?_
    rw [hh]
    exact LinearMap.congr_fun hg' m

section Field

variable (k : Type u) [Field k] (K : CochainComplex (ModuleCat.{u} k) ℤ)

/-- Maps out of `K ⊗ M` are linear maps from `M` to the maps out of `K`. -/
def homEquiv (M : ModuleCat.{u} k) (L : HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) :
    ((tensorFunctor K).obj M ⟶ L) ≃ (M ⟶ ModuleCat.of k ((quotient _ _).obj K ⟶ L)) :=
  (Equiv.ofBijective _ (bijective_toHom K M L)).trans
    ⟨ModuleCat.ofHom, ModuleCat.Hom.hom, fun _ => rfl, fun _ => rfl⟩

/-- The maps out of `K ⊗ M` are natural in `M`. -/
theorem homEquiv_map_comp {M N : ModuleCat.{u} k}
    {L : HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)} (f : M ⟶ N)
    (g : (tensorFunctor K).obj N ⟶ L) :
    homEquiv k K M L ((tensorFunctor K).map f ≫ g) = f ≫ homEquiv k K N L g := by
  ext m
  have h : insert M K m ≫ (NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app K =
      insert N K (f.hom m) := by
    ext i x
    rfl
  have h' := ((quotient _ _).map_comp _ _).symm.trans (congrArg (quotient _ _).map h)
  exact (Category.assoc _ _ g).symm.trans (congrArg (· ≫ g) h')

/-- **Over a field the functor `M ↦ K ⊗ M` preserves colimits**: it is left adjoint to the functor
of the maps from `K`. -/
def tensorAdjunction :
    tensorFunctor K ⊣ (linearCoyoneda k _).obj (.op ((quotient _ _).obj K)) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv k K
      homEquiv_naturality_left_symm := fun f g => (Equiv.symm_apply_eq _).2
        ((congrArg (f ≫ ·) ((homEquiv k K _ _).apply_symm_apply g).symm).trans
          (homEquiv_map_comp k K f _).symm)
      homEquiv_naturality_right := fun f g => by
        ext m
        exact (Category.assoc ((quotient _ _).map (insert _ K m)) f g).symm }

end Field

end ComplementaryLemmas.HomotopyTensor
