import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear symmetric monoidal categories as differential graded ones in degree zero

A symmetric monoidal category `C` whose morphisms form modules over a commutative ring `R`, with a
bilinear tensor product of morphisms, is a differential graded symmetric monoidal category: every
morphism has degree zero and the differential vanishes. For vector spaces this is the full
subcategory of the complexes concentrated in degree zero. The structure is put on the synonym
`DegreeZeroDG R C` of `C`.

In such a category every morphism is closed of degree zero, two morphisms are homologous only
when they are equal, and a morphism is a quasi-isomorphism exactly when it is invertible.

The last section records the multiplication and the unit of a commutative algebra as morphisms
of modules, with the associativity, commutativity and unit laws in the monoidal category of
modules: the data of a lax symmetric monoidal functor from the unit category.
-/

universe w v u

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory MonoidalCategory

/-- A category `C` that is linear over `R`, to be read as a differential graded category whose
morphisms all have degree zero and whose differential vanishes. -/
def DegreeZeroDG (_R : Type w) (C : Type u) : Type u := C

namespace DegreeZeroDG

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]

/-- The category structure of `C`. -/
instance : Category.{v} (DegreeZeroDG R C) := inferInstanceAs (Category.{v} C)

/-- The preadditive structure of `C`. -/
instance [Preadditive C] : Preadditive (DegreeZeroDG R C) := inferInstanceAs (Preadditive C)

/-- The linear structure of `C`. -/
instance [Preadditive C] [Linear R C] : Linear R (DegreeZeroDG R C) :=
  inferInstanceAs (Linear R C)

variable [Preadditive C] [Linear R C]

variable (R) in
/-- The part of degree `n` of the morphisms from `X` to `Y`: everything when `n = 0`, and zero
otherwise. -/
def homDeg (X Y : C) (n : ℤ) : Submodule R (X ⟶ Y) := if n = 0 then ⊤ else ⊥

/-- Every morphism has degree zero. -/
theorem mem_homDeg_zero {X Y : C} (f : X ⟶ Y) : f ∈ homDeg R X Y 0 := by
  rw [homDeg, if_pos rfl]
  exact Submodule.mem_top

/-- Only the zero morphism has a degree other than zero. -/
theorem eq_zero_of_mem_homDeg {X Y : C} {n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg R X Y n)
    (hn : n ≠ 0) : f = 0 := by
  rw [homDeg, if_neg hn] at hf
  exact (Submodule.mem_bot R).1 hf

/-- A morphism has degree `n` exactly when `n = 0` or the morphism is zero. -/
theorem mem_homDeg_iff {X Y : C} {n : ℤ} {f : X ⟶ Y} :
    f ∈ homDeg R X Y n ↔ (n ≠ 0 → f = 0) := by
  constructor
  · exact fun hf hn => eq_zero_of_mem_homDeg hf hn
  · intro h
    by_cases hn : n = 0
    · subst hn
      exact mem_homDeg_zero f
    · rw [h hn]
      exact zero_mem _

/-- Composition adds degrees. -/
theorem comp_mem_homDeg {X Y Z : C} {p q : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ homDeg R X Y p) (hg : g ∈ homDeg R Y Z q) : f ≫ g ∈ homDeg R X Z (p + q) := by
  rw [mem_homDeg_iff] at hf hg ⊢
  intro h
  by_cases hp : p = 0
  · rw [hg (by omega), Limits.comp_zero]
  · rw [hf hp, Limits.zero_comp]

variable (R) in
/-- A morphism, as an element of the part of degree zero. -/
def toDegZero (X Y : C) : (X ⟶ Y) →ₗ[R] homDeg R X Y 0 :=
  LinearMap.codRestrict (homDeg R X Y 0) LinearMap.id mem_homDeg_zero

variable (R) in
/-- The morphisms are the direct sum of their homogeneous parts. -/
@[instance_reducible]
def decomposition (X Y : C) : DirectSum.Decomposition (homDeg R X Y) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun n => ↥(homDeg R X Y n)) 0).comp (toDegZero R X Y).toAddMonoidHom)
    (AddMonoidHom.ext fun f => by
      simp [toDegZero])
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      by_cases hi : i = 0
      · subst hi
        simp [toDegZero]
        rfl
      · obtain rfl := eq_zero_of_mem_homDeg hy hi
        simp
        exact (map_zero (DirectSum.of (fun n => ↥(homDeg R X Y n)) i)).symm)

/-- A linear category as a differential graded category: all morphisms in degree zero, with zero
differential. -/
instance : ChainDGCategory R (DegreeZeroDG R C) where
  homDeg := homDeg R (C := C)
  decomposition := decomposition R (C := C)
  d _ _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  id_mem _ := mem_homDeg_zero _
  comp_mem hf hg := comp_mem_homDeg (C := C) hf hg
  d_comp f hg := by simp

/-- Every morphism is closed of degree zero. -/
theorem closedDegZero_all {X Y : DegreeZeroDG R C} (f : X ⟶ Y) :
    closedDegZero (DegreeZeroDG R C) f :=
  ⟨mem_homDeg_zero (C := C) f, rfl⟩

/-- Two morphisms are homologous only when they are equal: there are no boundaries. -/
theorem zeroBoundaryRel_iff {X Y : ZeroCycleCategory (DegreeZeroDG R C)} (f g : X ⟶ Y) :
    zeroBoundaryRel (DegreeZeroDG R C) f g ↔ f = g := by
  constructor
  · rintro ⟨h, -, e⟩
    refine WideSubcategory.hom_ext _ ?_
    have e' : (0 : X.obj ⟶ Y.obj) = f.hom - g.hom := e
    exact (sub_eq_zero.1 e'.symm)
  · rintro rfl
    exact ⟨0, zero_mem _, (sub_self _).symm⟩

/-- A morphism is a quasi-isomorphism exactly when it is invertible: the homology category in
degree zero is the category itself. -/
theorem quasiIso_iff_isIso {X Y : ZeroCycleCategory (DegreeZeroDG R C)} (f : X ⟶ Y) :
    quasiIso (DegreeZeroDG R C) f ↔ IsIso f.hom := by
  constructor
  · intro h
    have hi : IsIso ((Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map f) := h
    obtain ⟨g, hg⟩ := (Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map_surjective
      (inv ((Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map f))
    have e : (Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map (f ≫ g) =
        (Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map (𝟙 _) := by
      rw [Functor.map_comp, hg, IsIso.hom_inv_id, Functor.map_id]
    have e' : (Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map (g ≫ f) =
        (Quotient.functor (zeroBoundaryRel (DegreeZeroDG R C))).map (𝟙 _) := by
      rw [Functor.map_comp, hg, IsIso.inv_hom_id, Functor.map_id]
    have k := (zeroBoundaryRel_iff _ _).1 ((Quotient.functor_map_eq_iff _ _ _).1 e)
    have k' := (zeroBoundaryRel_iff _ _).1 ((Quotient.functor_map_eq_iff _ _ _).1 e')
    exact ⟨⟨g.hom, congrArg (fun m => m.hom) k, congrArg (fun m => m.hom) k'⟩⟩
  · intro h
    have : IsIso f := ⟨⟨⟨inv f.hom, closedDegZero_all _⟩,
      WideSubcategory.hom_ext _ (IsIso.hom_inv_id f.hom),
      WideSubcategory.hom_ext _ (IsIso.inv_hom_id f.hom)⟩⟩
    exact Functor.map_isIso _ _

/-- Scalar multiples of the identity compose by multiplying the scalars. -/
theorem smul_id_comp (X : C) (r s : R) : (r * s) • 𝟙 X = (r • 𝟙 X) ≫ (s • 𝟙 X) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

/-- Scalar multiples of the identity are multiplied by multiplying the scalars. -/
theorem mul_smul_id (X : C) (r s : R) : (r * s) • 𝟙 X = r • s • 𝟙 X := mul_smul r s (𝟙 X)

/-- The scalar `1` acts as the identity. -/
theorem one_smul_id (X : C) : (1 : R) • 𝟙 X = 𝟙 X := one_smul R (𝟙 X)

/-- Scalar multiples of the identity are added by adding the scalars. -/
theorem add_smul_id (X : C) (r s : R) : (r + s) • 𝟙 X = r • 𝟙 X + s • 𝟙 X := add_smul r s (𝟙 X)

/-- The scalar `0 * r` acts as zero. -/
theorem zero_mul_smul_id (X : C) (r : R) : ((0 : R) * r) • 𝟙 X = 0 := by
  rw [zero_mul, zero_smul]

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

variable (R) in
/-- The tensor product of morphisms, as a bilinear map. -/
def tensorHomBilin (X X' Y Y' : C) : (X ⟶ X') →ₗ[R] (Y ⟶ Y') →ₗ[R] (X ⊗ Y ⟶ X' ⊗ Y') :=
  LinearMap.mk₂ R (fun f g => f ⊗ₘ g)
    (fun f f' g => MonoidalPreadditive.add_tensor f f' g)
    (fun r f g => by
      rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp])
    (fun f g g' => MonoidalPreadditive.tensor_add f g g')
    (fun r f g => by
      rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])

/-- The bilinear tensor product of morphisms is the tensor product of morphisms. -/
@[simp] theorem tensorHomBilin_apply {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHomBilin R X X' Y Y' f g = f ⊗ₘ g := rfl

/-- The tensor product of morphisms adds degrees. -/
theorem tensorHomBilin_mem {X X' Y Y' : C} {p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ homDeg R X X' p) (hg : g ∈ homDeg R Y Y' q) :
    tensorHomBilin R X X' Y Y' f g ∈ homDeg R (X ⊗ Y) (X' ⊗ Y') (p + q) := by
  rw [mem_homDeg_iff] at hf hg ⊢
  intro h
  by_cases hp : p = 0
  · rw [hg (by omega), map_zero]
  · rw [hf hp, map_zero, LinearMap.zero_apply]

/-- The interchange law; its sign is trivial, a morphism of degree other than zero being zero. -/
theorem tensorHomBilin_comp {X X' X'' Y Y' Y'' : C} {p : ℤ} (q : ℤ) {f : X ⟶ X'}
    (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (hf : f ∈ homDeg R X X' p) :
    tensorHomBilin R X X' Y Y' f g ≫ tensorHomBilin R X' X'' Y' Y'' f' g' =
      (p * q).negOnePow • tensorHomBilin R X X'' Y Y'' (f ≫ f') (g ≫ g') := by
  by_cases hp : p = 0
  · subst hp
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact tensorHom_comp_tensorHom f g f' g'
  · obtain rfl := eq_zero_of_mem_homDeg hf hp
    simp

/-- Naturality of the symmetry; its sign is trivial, a morphism of degree other than zero being
zero. -/
theorem braiding_naturality_sign [SymmetricCategory C] {X X' Y Y' : C} {p : ℤ} (q : ℤ)
    {f : X ⟶ X'} (g : Y ⟶ Y') (hf : f ∈ homDeg R X X' p) :
    tensorHomBilin R X X' Y Y' f g ≫ (β_ X' Y').hom =
      (p * q).negOnePow • ((β_ X Y).hom ≫ tensorHomBilin R Y Y' X X' g f) := by
  by_cases hp : p = 0
  · subst hp
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact BraidedCategory.braiding_naturality f g
  · obtain rfl := eq_zero_of_mem_homDeg hf hp
    simp

/-- The Leibniz rule for the zero differential. -/
theorem tensorHomBilin_zero {X X' Y Y' : C} (p : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') :
    (0 : X ⊗ Y ⟶ X' ⊗ Y') = tensorHomBilin R X X' Y Y' 0 g +
      p.negOnePow • tensorHomBilin R X X' Y Y' f 0 := by
  rw [map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- Naturality of the associator. -/
theorem associator_naturality_bilin {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    tensorHomBilin R _ _ _ _ (tensorHomBilin R _ _ _ _ f g) h ≫ (α_ X' Y' Z').hom =
      (α_ X Y Z).hom ≫ tensorHomBilin R _ _ _ _ f (tensorHomBilin R _ _ _ _ g h) :=
  MonoidalCategory.associator_naturality f g h

/-- The pentagon identity. -/
theorem pentagon_bilin (W X Y Z : C) :
    tensorHomBilin R _ _ _ _ (α_ W X Y).hom (𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫
      tensorHomBilin R _ _ _ _ (𝟙 W) (α_ X Y Z).hom =
    (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  simpa only [tensorHomBilin_apply, tensorHom_id, id_tensorHom] using
    MonoidalCategory.pentagon W X Y Z

/-- The hexagon identity. -/
theorem hexagon_bilin [SymmetricCategory C] (X Y Z : C) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      tensorHomBilin R _ _ _ _ (β_ X Y).hom (𝟙 Z) ≫ (α_ Y X Z).hom ≫
        tensorHomBilin R _ _ _ _ (𝟙 Y) (β_ X Z).hom := by
  simpa only [tensorHomBilin_apply, tensorHom_id, id_tensorHom] using
    BraidedCategory.hexagon_forward X Y Z

variable [SymmetricCategory C]

/-- A linear symmetric monoidal category as a differential graded symmetric monoidal category in
degree zero: the tensor product, the associator and the symmetry are those of `C`. -/
instance : DGSymmetricMonoidalCategory R (DegreeZeroDG R C) where
  tensorObj X Y := MonoidalCategory.tensorObj (C := C) X Y
  tensorHom {X X' Y Y'} := tensorHomBilin R (C := C) X X' Y Y'
  tensorHom_mem hf hg := tensorHomBilin_mem (C := C) hf hg
  d_tensorHom {_ _ _ _ p f} g _ := tensorHomBilin_zero (C := C) p f g
  tensorHom_id X Y := id_tensorHom_id (C := C) X Y
  tensorHom_comp {_ _ _ _ _ _ _ q _} f' g {g'} hf _ :=
    tensorHomBilin_comp (C := C) q f' g g' hf
  associator X Y Z := MonoidalCategory.associator (C := C) X Y Z
  associator_mem _ _ _ := ⟨mem_homDeg_zero _, rfl⟩
  associator_naturality f g h := associator_naturality_bilin (C := C) f g h
  braiding X Y := BraidedCategory.braiding (C := C) X Y
  braiding_mem _ _ := ⟨mem_homDeg_zero _, rfl⟩
  braiding_naturality {_ _ _ _ _ q _ g} hf _ := braiding_naturality_sign (C := C) q g hf
  pentagon W X Y Z := pentagon_bilin (C := C) W X Y Z
  hexagon X Y Z := hexagon_bilin (C := C) X Y Z
  symmetry X Y := SymmetricCategory.symmetry (C := C) X Y

end Monoidal

section Functor

universe v' u'

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] (F : C ⥤ D)

/-- A functor that preserves zero morphisms keeps degrees. -/
theorem map_mem_homDeg [F.PreservesZeroMorphisms] {X Y : C} {n : ℤ} {f : X ⟶ Y}
    (hf : f ∈ homDeg R X Y n) : F.map f ∈ homDeg R (F.obj X) (F.obj Y) n :=
  mem_homDeg_iff.2 fun hn => by rw [eq_zero_of_mem_homDeg hf hn, F.map_zero]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear R D] [F.LaxMonoidal]

/-- Naturality of the structure morphisms of a lax monoidal functor, with the tensor product of
morphisms as a bilinear map. -/
theorem μ_natural_bilin {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHomBilin R _ _ _ _ (F.map f) (F.map g) ≫ Functor.LaxMonoidal.μ F X' Y' =
      Functor.LaxMonoidal.μ F X Y ≫ F.map (tensorHomBilin R _ _ _ _ f g) :=
  Functor.LaxMonoidal.μ_natural F f g

omit [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Associativity of the structure morphisms of a lax monoidal functor, with the tensor product
of morphisms as a bilinear map. -/
theorem associativity_bilin (X Y Z : C) :
    tensorHomBilin R _ _ _ _ (Functor.LaxMonoidal.μ F X Y) (𝟙 (F.obj Z)) ≫
        Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        tensorHomBilin R _ _ _ _ (𝟙 (F.obj X)) (Functor.LaxMonoidal.μ F Y Z) ≫
          Functor.LaxMonoidal.μ F X (Y ⊗ Z) := by
  rw [tensorHomBilin_apply, tensorHomBilin_apply, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom]
  exact Functor.LaxMonoidal.associativity F X Y Z

end Functor

section Algebra

open TensorProduct

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- The multiplication `a ⊗ b ↦ ab` of a commutative algebra, as a morphism `A ⊗ A ⟶ A` of
modules. -/
noncomputable def algebraMul : ModuleCat.of R A ⊗ ModuleCat.of R A ⟶ ModuleCat.of R A :=
  ModuleCat.ofHom (LinearMap.mul' R A)

/-- The unit `r ↦ r • 1` of an algebra, as a morphism of modules from the unit object. -/
noncomputable def algebraUnit : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R A :=
  ModuleCat.ofHom (Algebra.linearMap R A)

/-- The multiplication of a commutative algebra is associative. -/
theorem algebraMul_assoc :
    algebraMul R A ▷ ModuleCat.of R A ≫ algebraMul R A =
      (α_ _ _ _).hom ≫ ModuleCat.of R A ◁ algebraMul R A ≫ algebraMul R A := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c => ?_
  show LinearMap.mul' R A (LinearMap.mul' R A (a ⊗ₜ b) ⊗ₜ c) =
    LinearMap.mul' R A (a ⊗ₜ LinearMap.mul' R A (b ⊗ₜ c))
  simp only [LinearMap.mul'_apply, mul_assoc]

/-- The multiplication of a commutative algebra is commutative. -/
theorem algebraMul_comm : (β_ _ _).hom ≫ algebraMul R A = algebraMul R A := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
  show LinearMap.mul' R A (b ⊗ₜ a) = LinearMap.mul' R A (a ⊗ₜ b)
  rw [LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]

/-- The left unit law of an algebra. -/
theorem algebraUnit_mul : algebraUnit R A ▷ ModuleCat.of R A ≫ algebraMul R A = (λ_ _).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun r a => ?_
  show LinearMap.mul' R A (algebraMap R A r ⊗ₜ a) = r • a
  rw [LinearMap.mul'_apply]
  exact (Algebra.smul_def r a).symm

/-- The right unit law of an algebra. -/
theorem algebraMul_unit : ModuleCat.of R A ◁ algebraUnit R A ≫ algebraMul R A = (ρ_ _).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a r => ?_
  show LinearMap.mul' R A (a ⊗ₜ algebraMap R A r) = r • a
  rw [LinearMap.mul'_apply, mul_comm]
  exact (Algebra.smul_def r a).symm

/-- The multiplication commutes with scalars: `(r ⊗ s) ≫ μ = μ ≫ rs`. -/
theorem algebraMul_natural (r s : R) :
    tensorHomBilin R _ _ _ _ (r • 𝟙 (ModuleCat.of R A)) (s • 𝟙 (ModuleCat.of R A)) ≫
        algebraMul R A = algebraMul R A ≫ ((r * s) • 𝟙 (ModuleCat.of R A)) := by
  simp only [map_smul, LinearMap.smul_apply, tensorHomBilin_apply, id_tensorHom_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    mul_comm s r]

/-- Associativity of the multiplication, in the form of the associativity law of a monoidal
functor from a strict one-object category, whose associator is sent to the scalar `1`. -/
theorem algebraMul_assoc_bilin :
    tensorHomBilin R _ _ _ _ (algebraMul R A) (𝟙 (ModuleCat.of R A)) ≫ algebraMul R A ≫
        ((1 : R) • 𝟙 (ModuleCat.of R A)) =
      (α_ _ _ _).hom ≫ tensorHomBilin R _ _ _ _ (𝟙 (ModuleCat.of R A)) (algebraMul R A) ≫
        algebraMul R A := by
  rw [one_smul, Category.comp_id, tensorHomBilin_apply, tensorHomBilin_apply,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  exact algebraMul_assoc R A

/-- Commutativity of the multiplication, in the form of the symmetry law of a monoidal functor
from a one-object category whose symmetry is sent to the scalar `1`. -/
theorem algebraMul_comm_bilin :
    (β_ _ _).hom ≫ algebraMul R A = algebraMul R A ≫ ((1 : R) • 𝟙 (ModuleCat.of R A)) := by
  rw [one_smul, Category.comp_id]
  exact algebraMul_comm R A

/-- The left unit law, with the tensor product of morphisms as a bilinear map. -/
theorem algebraUnit_mul_bilin :
    tensorHomBilin R _ _ _ _ (algebraUnit R A) (𝟙 (ModuleCat.of R A)) ≫ algebraMul R A ≫
        𝟙 (ModuleCat.of R A) = (λ_ (ModuleCat.of R A)).hom := by
  rw [Category.comp_id, tensorHomBilin_apply, MonoidalCategory.tensorHom_id]
  exact algebraUnit_mul R A

/-- The right unit law, with the tensor product of morphisms as a bilinear map. -/
theorem algebraMul_unit_bilin :
    tensorHomBilin R _ _ _ _ (𝟙 (ModuleCat.of R A)) (algebraUnit R A) ≫ algebraMul R A ≫
        𝟙 (ModuleCat.of R A) = (ρ_ (ModuleCat.of R A)).hom := by
  rw [Category.comp_id, tensorHomBilin_apply, MonoidalCategory.id_tensorHom]
  exact algebraMul_unit R A

/-- The multiplication is an isomorphism of modules exactly when it is bijective. -/
theorem isIso_algebraMul_iff :
    IsIso (algebraMul R A) ↔ Function.Bijective (LinearMap.mul' R A) :=
  ConcreteCategory.isIso_iff_bijective (algebraMul R A)

end Algebra

end DegreeZeroDG

end CategoryTheory
