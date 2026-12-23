import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pointed generators for an exact faithful functor to vector spaces

Let `F` be an exact faithful functor from an abelian category to finite-dimensional vector spaces.
A vector `p` of `F P` is *minimal* if no proper subobject of `P` contains it, and it *covers* an
object `Y` if every vector of `F Y` is the image of `p` under a morphism `P ⟶ Y`, which is then
unique. Every object is covered by some minimal vector that covers its own object
(`exists_isMinimal_covers`), and the subspaces of `F Y` stable under the morphisms out of such a
`P` are the subobjects of `Y` (`exists_range_eq_of_stable`). These replace the projective
generators in the proof that a category with a fibre functor is a category of comodules.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  (F : C ⥤ ModuleCat.{w} k)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- No proper subobject of `P` has the vector `p` in its image. -/
def IsMinimal {P : C} (p : F.obj P) : Prop :=
  ∀ ⦃W : C⦄ (i : W ⟶ P) [Mono i], p ∈ LinearMap.range (F.map i).hom → IsIso i

/-- Every vector of `F Y` is the image of `p`. -/
def Covers {P : C} (p : F.obj P) (Y : C) : Prop :=
  ∀ y : F.obj Y, ∃ f : P ⟶ Y, (F.map f).hom p = y

variable [F.Additive] [PreservesFiniteLimits F]

/-- The image of the kernel of a morphism is the kernel of its image. -/
theorem range_map_kernel_ι {X Y : C} (f : X ⟶ Y) :
    LinearMap.range (F.map (kernel.ι f)).hom = LinearMap.ker (F.map f).hom := by
  have h : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map F |>.Exact :=
    (ShortComplex.exact_kernel f).map_of_mono_of_preservesKernel F inferInstance inferInstance
  exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h

variable {F} {P : C} {p : F.obj P}

/-- A morphism that kills a minimal vector is zero. -/
theorem IsMinimal.eq_zero (hp : IsMinimal F p) {Y : C} {f : P ⟶ Y} (hf : (F.map f).hom p = 0) :
    f = 0 := by
  have : IsIso (kernel.ι f) := hp (kernel.ι f) (by rw [range_map_kernel_ι]; exact hf)
  rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]

/-- Two morphisms that agree on a minimal vector are equal. -/
theorem IsMinimal.hom_ext (hp : IsMinimal F p) {Y : C} {f g : P ⟶ Y}
    (h : (F.map f).hom p = (F.map g).hom p) : f = g := by
  refine sub_eq_zero.1 (hp.eq_zero ?_)
  rw [F.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply, h, sub_self]

omit [F.Additive] [PreservesFiniteLimits F] [Abelian C] in
/-- Covering passes along a morphism with surjective image. -/
theorem Covers.of_surjective {Y Z : C} (h : Covers F p Y) (g : Y ⟶ Z)
    (hg : Function.Surjective (F.map g).hom) : Covers F p Z := fun z => by
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨f, rfl⟩ := h y
  exact ⟨f ≫ g, by rw [F.map_comp]; rfl⟩

/-- A minimal vector that covers an object covers its subobjects. -/
theorem Covers.of_mono {Y Z : C} (h : Covers F p Z) (hp : IsMinimal F p) (i : Y ⟶ Z) [Mono i] :
    Covers F p Y := fun y => by
  obtain ⟨f, hf⟩ := h ((F.map i).hom y)
  have h₀ : f ≫ cokernel.π i = 0 := hp.eq_zero (by
    rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hf, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, ← F.map_comp, cokernel.condition, F.map_zero]
    rfl)
  refine ⟨Abelian.monoLift i f h₀, (ModuleCat.mono_iff_injective (F.map i)).1 inferInstance ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Abelian.monoLift_comp, hf]

omit [PreservesFiniteLimits F] in
/-- A vector of the image of a finite direct sum is the sum of its components. -/
theorem sum_map_biproduct_ι_π {I : Type} [Fintype I] (Y : I → C) (z : F.obj (⨁ Y)) :
    ∑ i, (F.map (biproduct.ι Y i)).hom ((F.map (biproduct.π Y i)).hom z) = z := by
  have h := congrArg (fun f => (F.map f).hom z) (biproduct.total (f := Y))
  simp only [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, F.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, F.map_id, ModuleCat.hom_id, LinearMap.id_coe, id_eq] at h
  exact h

omit [PreservesFiniteLimits F] in
/-- A vector that covers finitely many objects covers their direct sum. -/
theorem Covers.biproduct {I : Type} [Fintype I] {Y : I → C} (h : ∀ i, Covers F p (Y i)) :
    Covers F p (⨁ Y) := fun z => by
  choose f hf using fun i => h i ((F.map (biproduct.π Y i)).hom z)
  refine ⟨∑ i, f i ≫ biproduct.ι Y i, ?_⟩
  simp only [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, F.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, hf]
  exact sum_map_biproduct_ι_π Y z

variable (F) [∀ X, Module.Finite k (F.obj X)] [F.Faithful] [Linear k C] [F.Linear k]

/-- Every object is covered by a minimal vector that also covers the object carrying it. -/
theorem exists_isMinimal_covers (X : C) :
    ∃ (P : C) (p : F.obj P), IsMinimal F p ∧ Covers F p X ∧ Covers F p P := by
  classical
  let e := Module.finBasis k (F.obj X)
  let XS : Fin (Module.finrank k (F.obj X)) → C := fun _ => X
  let q : F.obj (⨁ XS) := ∑ i, (F.map (biproduct.ι XS i)).hom (e i)
  have hq : ∀ i, (F.map (biproduct.π XS i)).hom q = e i := by
    intro i
    have h : ∀ j, (F.map (biproduct.π XS i)).hom ((F.map (biproduct.ι XS j)).hom (e j)) =
        if j = i then e j else 0 := by
      intro j
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp]
      by_cases hji : j = i
      · subst hji
        rw [biproduct.ι_π_self, F.map_id, if_pos rfl]
        rfl
      · rw [biproduct.ι_π_ne _ hji, F.map_zero, if_neg hji]
        rfl
    simp only [q, map_sum, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let S : Set ℕ := {n | ∃ (W : C) (i : W ⟶ ⨁ XS), Mono i ∧
    q ∈ LinearMap.range (F.map i).hom ∧ Module.finrank k (F.obj W) = n}
  have hS : S.Nonempty := ⟨_, ⨁ XS, 𝟙 _, inferInstance, by simp, rfl⟩
  obtain ⟨P, i, hi, ⟨p, hp⟩, hP⟩ := Nat.sInf_mem hS
  have hmin : IsMinimal F p := by
    intro W j hj hpj
    have hle : Module.finrank k (F.obj P) ≤ Module.finrank k (F.obj W) := by
      rw [hP]
      refine Nat.sInf_le ⟨W, j ≫ i, inferInstance, ?_, rfl⟩
      obtain ⟨x, hx⟩ := hpj
      exact ⟨x, by rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hx, hp]⟩
    have hinj : Function.Injective (F.map j).hom :=
      (ModuleCat.mono_iff_injective (F.map j)).1 inferInstance
    have hsurj : Function.Surjective (F.map j).hom :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hle)).1 hinj
    have : IsIso (F.map j) := (ConcreteCategory.isIso_iff_bijective (F.map j)).2 ⟨hinj, hsurj⟩
    exact isIso_of_reflects_iso j F
  have hX : Covers F p X := fun y => by
    refine ⟨i ≫ ∑ l, e.repr y l • biproduct.π XS l, ?_⟩
    simp only [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hp, F.map_sum,
      ModuleCat.hom_sum, LinearMap.sum_apply, F.map_smul, ModuleCat.hom_smul,
      LinearMap.smul_apply, hq]
    exact e.sum_repr y
  exact ⟨P, p, hmin, hX, (Covers.biproduct fun _ => hX).of_mono hmin i⟩

variable {F} [PreservesFiniteColimits F]

omit [PreservesFiniteLimits F] [F.Faithful] [Linear k C] [F.Linear k] in
/-- A subspace that contains the whole image of every morphism sending `p` into it comes from a
subobject. -/
theorem exists_range_eq_of_stable {Y : C} (hY : Covers F p Y) (Γ : Submodule k (F.obj Y))
    (hΓ : ∀ f : P ⟶ Y, (F.map f).hom p ∈ Γ → ∀ a, (F.map f).hom a ∈ Γ) :
    ∃ (W : C) (i : W ⟶ Y), Mono i ∧ LinearMap.range (F.map i).hom = Γ := by
  classical
  let e := Module.finBasis k Γ
  choose f hf using fun l => hY (e l : F.obj Y)
  let g : (⨁ fun _ : Fin (Module.finrank k Γ) => P) ⟶ Y := biproduct.desc f
  refine ⟨Abelian.image g, Abelian.image.ι g, inferInstance, le_antisymm ?_ ?_⟩
  · have hsurj : Function.Surjective (F.map (Abelian.factorThruImage g)).hom :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hsurj x
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Abelian.image.fac,
      ← sum_map_biproduct_ι_π (fun _ => P) z, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, biproduct.ι_desc]
    exact hΓ (f l) (by rw [hf]; exact (e l).2) _
  · intro y hy
    have h := congrArg Subtype.val (e.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      ⟨(F.map (Abelian.factorThruImage g)).hom
        ((F.map (biproduct.ι (fun _ => P) l)).hom p), ?_⟩
    simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Category.assoc,
      Abelian.image.fac, g, biproduct.ι_desc, hf]

end CategoryTheory.FibreFunctor
