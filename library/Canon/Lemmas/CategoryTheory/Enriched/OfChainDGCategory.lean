import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.Lemmas.CategoryTheory.Enriched.DGHomotopy

/-!
# Graded differential categories as categories enriched in chain complexes

A `ChainDGCategory` is a linear category whose morphism modules carry a grading and a differential
of degree `-1`. Its morphism modules, cut into their graded pieces, are chain complexes, and this
makes it a differential graded category in the sense of `EnrichedDGCategory`. The two
constructions of `Z⁰` and `H⁰` agree. The tensor product of morphisms of a
`DGSymmetricMonoidalCategory` and its associativity and symmetry isomorphisms are cut into graded
pieces in the same way.
-/

universe w v u

namespace CategoryTheory

namespace ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The differential of a `ChainDGCategory` from the morphisms of degree `i` to those of degree
`j`, which is zero unless `j + 1 = i`. -/
def homDif (X Y : C) (i j : ℤ) : homDeg X Y i →ₗ[R] homDeg X Y j :=
  (if j + 1 = i then d X Y else 0).restrict (q := homDeg X Y j) fun f hf ↦ by
    split_ifs with h
    · subst h
      simpa only [add_sub_cancel_right] using d_mem hf
    · exact zero_mem _

/-- Between consecutive degrees, `homDif` is the differential. -/
theorem homDif_apply {X Y : C} {i j : ℤ} (h : j + 1 = i) (f : homDeg X Y i) :
    (homDif X Y i j f : X ⟶ Y) = d X Y f := by
  simp [homDif, h]

/-- Between degrees that are not consecutive, `homDif` is zero. -/
theorem homDif_eq_zero {X Y : C} {i j : ℤ} (h : ¬ j + 1 = i) : homDif X Y i j = 0 := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  simp [homDif, h]

/-- The morphisms `X ⟶ Y` of a `ChainDGCategory`, as a chain complex. -/
noncomputable def homComplex (X Y : C) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (homDeg X Y n)
  d i j := ModuleCat.ofHom (homDif X Y i j)
  shape i j h := by rw [homDif_eq_zero h]; rfl
  d_comp_d' i j l hij hjl := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext ?_)
    exact (homDif_apply hjl _).trans ((congrArg (d X Y) (homDif_apply hij f)).trans (d_d _))

/-- The composition `(g, f) ↦ f ≫ g` of a `ChainDGCategory` on morphisms of degrees `p` and
`q`. -/
def homComp {X Y Z : C} {p q n : ℤ} (h : p + q = n) :
    homDeg Y Z p →ₗ[R] homDeg X Y q →ₗ[R] homDeg X Z n :=
  LinearMap.mk₂ R
    (fun g f ↦ ⟨(f : X ⟶ Y) ≫ (g : Y ⟶ Z), by rw [← h, add_comm]; exact comp_mem f.2 g.2⟩)
    (fun _ _ _ ↦ Subtype.ext (Preadditive.comp_add _ _ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Linear.comp_smul _ _ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Preadditive.add_comp _ _ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Linear.smul_comp _ _ _ _ _ _))

/-- The Leibniz rule of a `ChainDGCategory` on the graded pieces. -/
theorem homDif_comp {X Y Z : C} {p q n p' q' n' : ℤ} (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) (g : homDeg Y Z p) (f : homDeg X Y q) :
    homDif X Z n n' (homComp h g f) =
      homComp (by omega) (homDif Y Z p p' g) f +
        p.negOnePow • homComp (by omega) g (homDif X Y q q' f) := by
  refine Subtype.ext ?_
  have key := d_comp (f : X ⟶ Y) g.2
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R] at key ⊢
  exact ((homDif_apply hn _).trans key).trans (congrArg₂ (· + ·)
    (congrArg ((f : X ⟶ Y) ≫ ·) (homDif_apply hp g).symm)
    (congrArg (fun z ↦ ((p.negOnePow : ℤ) : R) • (z ≫ (g : Y ⟶ Z))) (homDif_apply hq f).symm))

variable (C) in
/-- The objects of a `ChainDGCategory`, to carry its structure of a category enriched in chain
complexes. -/
def Enriched : Type u := C

/-- A `ChainDGCategory` as a differential graded category: the morphism complexes are the
graded pieces of the morphism modules. -/
noncomputable instance : EnrichedDGCategory.{v} R (Enriched C) where
  hom (X Y : C) := homComplex X Y
  comp _ _ _ h := homComp h
  id (X : C) := ⟨𝟙 X, id_mem X⟩
  leibniz _ _ _ _ _ _ h hp hq hn g f := homDif_comp h hp hq hn g f
  id_comp _ _ := Subtype.ext (Category.comp_id _)
  comp_id _ _ := Subtype.ext (Category.id_comp _)
  assoc _ _ _ _ _ _ _ _ _ _ _ _ _ := Subtype.ext (Category.assoc _ _ _).symm

variable (C) in
/-- The comparison of the two constructions of `Z⁰`: a closed morphism of degree `0` of a
`ChainDGCategory` is a cycle of degree `0` of its morphism complex. -/
noncomputable def toUnderlying :
    ZeroCycleCategory C ⥤ EnrichedDGCategory.ZeroCycles R (Enriched C) where
  obj X := (EnrichedDGCategory.ZeroCycles.mk X.obj)
  map {X Y} f := ⟨⟨f.hom, f.property.1⟩,
    LinearMap.mem_ker.2 (Subtype.ext ((homDif_apply (by norm_num) _).trans f.property.2))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The morphism underlying the image of `f` under the comparison functor is `f`. -/
theorem toUnderlying_map_val {X Y : ZeroCycleCategory C} (f : X ⟶ Y) :
    ((Subtype.val ((toUnderlying C).map f) : homDeg X.obj Y.obj 0) : X.obj ⟶ Y.obj) = f.hom :=
  rfl

/-- The comparison functor is bijective on morphisms. -/
theorem toUnderlying_map_bijective (X Y : ZeroCycleCategory C) :
    Function.Bijective ((toUnderlying C).map : (X ⟶ Y) → _) := by
  refine ⟨fun f g h ↦ WideSubcategory.hom_ext _ ?_, fun g ↦ ?_⟩
  · exact congrArg (fun e : (toUnderlying C).obj X ⟶ (toUnderlying C).obj Y ↦
      ((Subtype.val e : homDeg X.obj Y.obj 0) : X.obj ⟶ Y.obj)) h
  · have hg := congrArg (fun e : homDeg X.obj Y.obj (-1) ↦ (e : X.obj ⟶ Y.obj))
      (EnrichedDGCategory.ZeroCycles.d_val g)
    exact ⟨⟨((Subtype.val g : homDeg X.obj Y.obj 0) : X.obj ⟶ Y.obj),
      (Subtype.val g : homDeg X.obj Y.obj 0).2, (homDif_apply (by norm_num) _).symm.trans hg⟩, rfl⟩

/-- Two closed morphisms of degree `0` differ by a boundary in the morphism complex exactly when
they are related by `zeroBoundaryRel`. -/
theorem homotopyRel_toUnderlying_map_iff {X Y : ZeroCycleCategory C} (f g : X ⟶ Y) :
    EnrichedDGCategory.homotopyRel R (Enriched C) ((toUnderlying C).map f)
        ((toUnderlying C).map g) ↔ zeroBoundaryRel C f g := by
  constructor
  · rintro ⟨(z : homDeg X.obj Y.obj 1), hz⟩
    exact ⟨z, z.2, (homDif_apply (by norm_num) z).symm.trans (congrArg Subtype.val hz)⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨(⟨h, hh⟩ : homDeg X.obj Y.obj 1), Subtype.ext ((homDif_apply (by norm_num) _).trans e)⟩

/-- The class of a closed morphism of degree `0` is invertible in `H⁰` of the morphism complexes
exactly when it is invertible in `ZeroHomologyCategory`. -/
theorem isIso_map_toUnderlying_map_iff {X Y : ZeroCycleCategory C} (f : X ⟶ Y) :
    IsIso ((Quotient.functor (EnrichedDGCategory.homotopyRel R (Enriched C))).map
        ((toUnderlying C).map f)) ↔ IsIso ((Quotient.functor (zeroBoundaryRel C)).map f) := by
  rw [Quotient.isIso_functor_map_iff, Quotient.isIso_functor_map_iff]
  constructor
  · rintro ⟨g, h₁, h₂⟩
    obtain ⟨g, rfl⟩ := (toUnderlying_map_bijective Y X).2 g
    rw [← Functor.map_comp, ← Functor.map_id, homotopyRel_toUnderlying_map_iff] at h₁ h₂
    exact ⟨g, h₁, h₂⟩
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨(toUnderlying C).map g, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_id, homotopyRel_toUnderlying_map_iff]
      exact h₁
    · rw [← Functor.map_comp, ← Functor.map_id, homotopyRel_toUnderlying_map_iff]
      exact h₂

/-- Composition with a morphism of degree `0` commutes with taking the component of degree
`n`. -/
theorem decompose_comp_of_mem_zero {X Y Z : C} {a : Y ⟶ Z} (ha : a ∈ homDeg Y Z 0) (f : X ⟶ Y)
    (n : ℤ) :
    ((DirectSum.decompose (homDeg X Z) (f ≫ a) n : homDeg X Z n) : X ⟶ Z) =
      (DirectSum.decompose (homDeg X Y) f n : X ⟶ Y) ≫ a := by
  refine DirectSum.Decomposition.inductionOn (homDeg X Y) ?_ (fun {m} g ↦ ?_)
    (fun g g' hg hg' ↦ ?_) f
  · simp
  · have hga : (g : X ⟶ Y) ≫ a ∈ homDeg X Z m := by simpa using comp_mem g.2 ha
    by_cases hmn : m = n
    · subst hmn
      rw [DirectSum.decompose_of_mem_same _ hga, DirectSum.decompose_of_mem_same _ g.2]
    · rw [DirectSum.decompose_of_mem_ne _ hga hmn, DirectSum.decompose_of_mem_ne _ g.2 hmn,
        Limits.zero_comp]
  · rw [Preadditive.add_comp, DirectSum.decompose_add, DirectSum.decompose_add,
      DirectSum.add_apply, DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hg, hg',
      Preadditive.add_comp]

/-- The inverse of an isomorphism of degree `0` of a `ChainDGCategory` has degree `0`. -/
theorem inv_mem_homDeg_zero {X Y : C} (a : X ≅ Y) (ha : a.hom ∈ homDeg X Y 0) :
    a.inv ∈ homDeg Y X 0 := by
  have key : ∀ n : ℤ, n ≠ 0 → (DirectSum.decompose (homDeg Y X) a.inv n : Y ⟶ X) = 0 :=
    fun n hn ↦ by
      have h := decompose_comp_of_mem_zero ha a.inv n
      rw [a.inv_hom_id, DirectSum.decompose_of_mem_ne _ (id_mem Y) (Ne.symm hn)] at h
      calc (DirectSum.decompose (homDeg Y X) a.inv n : Y ⟶ X)
          = ((DirectSum.decompose (homDeg Y X) a.inv n : Y ⟶ X) ≫ a.hom) ≫ a.inv := by
            rw [Category.assoc, a.hom_inv_id, Category.comp_id]
        _ = 0 := by rw [← h, Limits.zero_comp]
  classical
  rw [← DirectSum.sum_support_decompose (homDeg Y X) a.inv]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  by_cases hn : n = 0
  · subst hn
    exact (DirectSum.decompose (homDeg Y X) a.inv 0).2
  · rw [key n hn]
    exact zero_mem _

/-- The component of degree `n` of `d f` is the differential of the component of degree `n + 1`
of `f`. -/
theorem decompose_d {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    ((DirectSum.decompose (homDeg X Y) (d X Y f) n : homDeg X Y n) : X ⟶ Y) =
      d X Y (DirectSum.decompose (homDeg X Y) f (n + 1) : X ⟶ Y) := by
  refine DirectSum.Decomposition.inductionOn (homDeg X Y) ?_ (fun {m} g ↦ ?_)
    (fun g g' hg hg' ↦ ?_) f
  · simp
  · have hdg : d X Y (g : X ⟶ Y) ∈ homDeg X Y (m - 1) := d_mem g.2
    by_cases hmn : m = n + 1
    · subst hmn
      rw [DirectSum.decompose_of_mem_same _ g.2,
        DirectSum.decompose_of_mem_same _ (by simpa using hdg)]
    · rw [DirectSum.decompose_of_mem_ne _ hdg (by omega),
        DirectSum.decompose_of_mem_ne _ g.2 hmn, map_zero]
  · rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hg, hg', map_add]

/-- A morphism of degree `n` that is a boundary is the boundary of a morphism of degree
`n + 1`. -/
theorem exists_mem_homDeg_d_eq {X Y : C} {n : ℤ} {x : X ⟶ Y} (hx : x ∈ homDeg X Y n)
    {h : X ⟶ Y} (hh : d X Y h = x) : ∃ z ∈ homDeg X Y (n + 1), d X Y z = x :=
  ⟨_, (DirectSum.decompose (homDeg X Y) h (n + 1)).2, by
    rw [← decompose_d, hh, DirectSum.decompose_of_mem_same _ hx]⟩

/-- A closed morphism of degree `0` is killed by the differentials of the graded pieces. -/
theorem homDif_eq_zero_of_closedDegZero {X Y : C} {a : X ⟶ Y} (ha : closedDegZero C a) (n : ℤ) :
    homDif X Y 0 n ⟨a, ha.1⟩ = 0 := by
  by_cases h : n + 1 = 0
  · exact Subtype.ext ((homDif_apply h _).trans ha.2)
  · rw [homDif_eq_zero h, LinearMap.zero_apply]

section Tensor

open DGSymmetricMonoidalCategory

variable [DGSymmetricMonoidalCategory R C]

/-- The tensor product of morphisms of a `DGSymmetricMonoidalCategory` on the morphisms of
degrees `p` and `q`. -/
def homTensor {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n) :
    homDeg X X' p →ₗ[R] homDeg Y Y' q →ₗ[R] homDeg (tensorObj X Y) (tensorObj X' Y') n :=
  LinearMap.mk₂ R
    (fun f g ↦ ⟨tensorHom (f : X ⟶ X') (g : Y ⟶ Y'), h ▸ tensorHom_mem f.2 g.2⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (map_smul _ _ _))

/-- The associativity isomorphism of a `DGSymmetricMonoidalCategory`, a morphism of degree
`0`. -/
def homAssociator (X Y Z : C) :
    homDeg (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z)) 0 :=
  ⟨(associator X Y Z).hom, (associator_mem X Y Z).1⟩

/-- The inverse of the associativity isomorphism of a `DGSymmetricMonoidalCategory`, a morphism
of degree `0`. -/
def homAssociatorInv (X Y Z : C) :
    homDeg (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z) 0 :=
  ⟨(associator X Y Z).inv, inv_mem_homDeg_zero _ (associator_mem X Y Z).1⟩

/-- The symmetry isomorphism of a `DGSymmetricMonoidalCategory`, a morphism of degree `0`. -/
def homBraiding (X Y : C) : homDeg (tensorObj X Y) (tensorObj Y X) 0 :=
  ⟨(braiding X Y).hom, (braiding_mem X Y).1⟩

/-- The tensor product of morphisms on the graded pieces is a chain map. -/
theorem homDif_homTensor {X X' Y Y' : C} {p q n p' q' n' : ℤ} (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) (f : homDeg X X' p) (g : homDeg Y Y' q) :
    homDif _ _ n n' (homTensor h f g) =
      homTensor (by omega) (homDif X X' p p' f) g +
        p.negOnePow • homTensor (by omega) f (homDif Y Y' q q' g) := by
  refine Subtype.ext ?_
  have key := d_tensorHom (g : Y ⟶ Y') f.2
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R] at key ⊢
  exact ((homDif_apply hn _).trans key).trans (congrArg₂ (· + ·)
    (congrArg (fun z ↦ tensorHom z (g : Y ⟶ Y')) (homDif_apply hp f).symm)
    (congrArg (fun z ↦ ((p.negOnePow : ℤ) : R) • tensorHom (f : X ⟶ X') z)
      (homDif_apply hq g).symm))

/-- The interchange law on the graded pieces. -/
theorem homComp_homTensor {X X' X'' Y Y' Y'' : C} {p q p' q' m m' n₁ n₂ n : ℤ} (hm : p + p' = m)
    (hm' : q + q' = m') (h₁ : p + q = n₁) (h₂ : p' + q' = n₂) (h : n₁ + n₂ = n) (h' : m + m' = n)
    (f : homDeg X' X'' p) (g : homDeg Y' Y'' q) (f' : homDeg X X' p') (g' : homDeg Y Y' q') :
    homComp h (homTensor h₁ f g) (homTensor h₂ f' g') =
      (q * p').negOnePow • homTensor h' (homComp hm f f') (homComp hm' g g') := by
  refine Subtype.ext ?_
  have key := tensorHom_comp (f : X' ⟶ X'') (g' : Y ⟶ Y') f'.2 g.2
  rw [mul_comm p' q] at key
  exact key

/-- The naturality of the associativity isomorphisms on the graded pieces. -/
theorem homComp_homAssociator {X X' Y Y' Z Z' : C} {p q r m m' n : ℤ} (hm : p + q = m)
    (hm' : q + r = m') (h : m + r = n) (h' : p + m' = n) (f : homDeg X X' p) (g : homDeg Y Y' q)
    (e : homDeg Z Z' r) :
    homComp (zero_add n) (homAssociator X' Y' Z') (homTensor h (homTensor hm f g) e) =
      homComp (add_zero n) (homTensor h' f (homTensor hm' g e)) (homAssociator X Y Z) :=
  Subtype.ext (associator_naturality (f : X ⟶ X') (g : Y ⟶ Y') (e : Z ⟶ Z'))

/-- The naturality of the symmetry isomorphisms, up to the Koszul sign, on the graded pieces. -/
theorem homComp_homBraiding {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n) (h' : q + p = n)
    (f : homDeg X X' p) (g : homDeg Y Y' q) :
    homComp (zero_add n) (homBraiding X' Y') (homTensor h f g) =
      (p * q).negOnePow • homComp (add_zero n) (homTensor h' g f) (homBraiding X Y) :=
  Subtype.ext (braiding_naturality f.2 g.2)

end Tensor

end ChainDGCategory

end CategoryTheory
