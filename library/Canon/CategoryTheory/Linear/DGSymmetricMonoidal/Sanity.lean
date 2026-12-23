import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.Lemmas.CategoryTheory.Enriched.DGHomotopy
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.Tactic.LinearCombination

/-!
Tests of differential graded categories, of their closed morphisms of degree zero and
quasi-isomorphisms, and of differential graded symmetric monoidal categories.

* General properties: identities are closed, homogeneous parts of different degrees meet in zero
  and span, the closed morphisms of degree zero form submodules that contain the boundaries, a
  quasi-isomorphism is a closed morphism of degree zero with an inverse up to boundaries, and on
  closed morphisms of degree zero the tensor product is a functor, associative and commutative up
  to natural isomorphisms.
* The Koszul category of an element `c` of a commutative ring `R`: one object with endomorphisms
  the dual numbers `R[ε]`, `ε` of degree one and `d ε = c`. Its homology in degree zero is
  `R ⧸ (c)`, so it tells quasi-isomorphisms from isomorphisms.
* The graded lines `ℚ[n]` with `ℚ[m] ⊗ ℚ[n] = ℚ[m + n]` and the symmetry `(-1) ^ (m n)`: the
  Koszul signs are forced.
* The rational numbers with one object: the pentagon and the hexagon force the associator and the
  symmetry to be `1`.
-/

namespace CategoryTheory.LinearDGSanity

universe w v u

open ChainDGCategory DGSymmetricMonoidalCategory TrivSqZeroExt

section Enriched

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The differential between two graded pieces, zero unless the degree drops by one. -/
def pieceDif (X Y : C) (i j : ℤ) : homDeg X Y i →ₗ[R] homDeg X Y j :=
  (if j + 1 = i then d X Y else 0).restrict (q := homDeg X Y j) fun f hf => by
    split_ifs with h
    · subst h
      simpa only [add_sub_cancel_right] using d_mem hf
    · exact zero_mem _

theorem pieceDif_apply {X Y : C} {i j : ℤ} (h : j + 1 = i) (f : homDeg X Y i) :
    (pieceDif X Y i j f : X ⟶ Y) = d X Y f := by
  simp [pieceDif, h]

/-- The complex of graded pieces of the morphisms from `X` to `Y`. -/
noncomputable def pieceComplex (X Y : C) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (homDeg X Y n)
  d i j := ModuleCat.ofHom (pieceDif X Y i j)
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (by
    have h' : ¬ j + 1 = i := h
    simp [pieceDif, h']))
  d_comp_d' i j l hij hjl := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext
    ((pieceDif_apply hjl _).trans ((congrArg (d X Y) (pieceDif_apply hij f)).trans (d_d _))))

/-- Composition on graded pieces, `(g, f) ↦ f ≫ g`. -/
def pieceComp {X Y Z : C} {p q n : ℤ} (h : p + q = n) :
    homDeg Y Z p →ₗ[R] homDeg X Y q →ₗ[R] homDeg X Z n :=
  LinearMap.mk₂ R
    (fun g f => ⟨(f : X ⟶ Y) ≫ (g : Y ⟶ Z), by rw [← h, add_comm]; exact comp_mem f.2 g.2⟩)
    (fun _ _ _ => Subtype.ext (Preadditive.comp_add _ _ _ _ _ _))
    (fun _ _ _ => Subtype.ext (Linear.comp_smul _ _ _ _ _ _))
    (fun _ _ _ => Subtype.ext (Preadditive.add_comp _ _ _ _ _ _))
    (fun _ _ _ => Subtype.ext (Linear.smul_comp _ _ _ _ _ _))

theorem pieceDif_comp {X Y Z : C} {p q n p' q' n' : ℤ} (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) (g : homDeg Y Z p) (f : homDeg X Y q) :
    pieceDif X Z n n' (pieceComp h g f) =
      pieceComp (by omega) (pieceDif Y Z p p' g) f +
        p.negOnePow • pieceComp (by omega) g (pieceDif X Y q q' f) := by
  refine Subtype.ext ?_
  have key := d_comp (f : X ⟶ Y) g.2
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R] at key ⊢
  exact ((pieceDif_apply hn _).trans key).trans (congrArg₂ (· + ·)
    (congrArg ((f : X ⟶ Y) ≫ ·) (pieceDif_apply hp g).symm)
    (congrArg (fun z => ((p.negOnePow : ℤ) : R) • (z ≫ (g : Y ⟶ Z))) (pieceDif_apply hq f).symm))

/-- A `ChainDGCategory` read in its graded pieces, with the restricted differential and the
composition `(g, f) ↦ f ≫ g`, is a category enriched in chain complexes. -/
@[reducible] noncomputable def pieceEnriched : EnrichedDGCategory.{v} R C where
  hom X Y := pieceComplex X Y
  comp _ _ _ h := pieceComp h
  id X := ⟨𝟙 X, id_mem X⟩
  leibniz _ _ _ _ _ _ h hp hq hn g f := pieceDif_comp h hp hq hn g f
  id_comp _ _ := Subtype.ext (Category.comp_id _)
  comp_id _ _ := Subtype.ext (Category.id_comp _)
  assoc _ _ _ _ _ _ _ _ _ _ _ _ _ := Subtype.ext (Category.assoc _ _ _).symm

/-- The graded pieces of the morphisms of a `ChainDGCategory`, with the restricted differential
and composition, form a category enriched in chain complexes (`EnrichedDGCategory`): composing
`g` after `f` there is `f ≫ g`, the differential is `d`, and the identities are the same. -/
theorem exists_enrichedDGCategory :
    ∃ S : EnrichedDGCategory.{v} R C,
      ∃ e : ∀ (X Y : C) (n : ℤ), (S.hom X Y).X n ≃ₗ[R] homDeg X Y n,
        (∀ (X Y : C) (m n : ℤ) (_ : n + 1 = m) (f : (S.hom X Y).X m),
          (e X Y n (((S.hom X Y).d m n).hom f) : X ⟶ Y) = d X Y (e X Y m f : X ⟶ Y)) ∧
        (∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (S.hom Y Z).X p) (f : (S.hom X Y).X q),
          (e X Z n (S.comp p q n h g f) : X ⟶ Z) = (e X Y q f : X ⟶ Y) ≫ (e Y Z p g : Y ⟶ Z)) ∧
        ∀ X : C, (e X X 0 (S.id X) : X ⟶ X) = 𝟙 X :=
  ⟨pieceEnriched, fun X Y n => LinearEquiv.refl R (homDeg X Y n),
    fun _ _ _ _ h f => pieceDif_apply h f, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ => rfl⟩

end Enriched

section General

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- Identity morphisms are closed. -/
theorem d_id (X : C) : d X X (𝟙 X) = 0 :=
  (closed C).id_mem X

/-- A morphism that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_homDeg_of_mem_homDeg {X Y : C} {p q : ℤ} (hpq : p ≠ q) {f : X ⟶ Y}
    (hp : f ∈ homDeg X Y p) (hq : f ∈ homDeg X Y q) : f = 0 := by
  rw [← DirectSum.decompose_of_mem_same (homDeg X Y) hp]
  exact DirectSum.decompose_of_mem_ne (homDeg X Y) hq (Ne.symm hpq)

/-- The homogeneous morphisms span all morphisms. -/
theorem iSup_homDeg (X Y : C) : ⨆ n, homDeg X Y n = ⊤ :=
  (DirectSum.Decomposition.isInternal (homDeg X Y)).submodule_iSup_eq_top

/-- The differential of a composite whose first morphism is closed: no sign occurs, whatever the
second morphism is. -/
theorem d_comp_of_closed {X Y Z : C} {f : X ⟶ Y} (hf : d X Y f = 0) (g : Y ⟶ Z) :
    d X Z (f ≫ g) = f ≫ d Y Z g := by
  refine DirectSum.Decomposition.inductionOn (homDeg Y Z) ?_ (fun m => ?_) (fun a b ha hb => ?_) g
  · simp only [Limits.comp_zero, map_zero]
  · rw [d_comp f m.2, hf, Limits.zero_comp, smul_zero, add_zero]
  · rw [Preadditive.comp_add, map_add, ha, hb, map_add, Preadditive.comp_add]

/-- The differential of a composite whose second morphism is closed of degree zero. -/
theorem d_comp_of_closedDegZero {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : closedDegZero C g) :
    d X Z (f ≫ g) = d X Y f ≫ g := by
  rw [d_comp f hg.1, hg.2, Limits.comp_zero, zero_add, Int.negOnePow_zero, one_smul]

/-- The zero morphism is closed of degree zero. -/
theorem closedDegZero_zero (X Y : C) : closedDegZero C (0 : X ⟶ Y) :=
  ⟨zero_mem _, map_zero _⟩

/-- The closed morphisms of degree zero are closed under addition. -/
theorem closedDegZero_add {X Y : C} {f g : X ⟶ Y} (hf : closedDegZero C f)
    (hg : closedDegZero C g) : closedDegZero C (f + g) :=
  ⟨add_mem hf.1 hg.1, by rw [map_add, hf.2, hg.2, add_zero]⟩

/-- The closed morphisms of degree zero are closed under multiplication by scalars. -/
theorem closedDegZero_smul (r : R) {X Y : C} {f : X ⟶ Y} (hf : closedDegZero C f) :
    closedDegZero C (r • f) :=
  ⟨Submodule.smul_mem _ r hf.1, by rw [map_smul, hf.2, smul_zero]⟩

/-- The boundary of a morphism of degree one is a closed morphism of degree zero. -/
theorem closedDegZero_d {X Y : C} {h : X ⟶ Y} (hh : h ∈ homDeg X Y 1) :
    closedDegZero C (d X Y h) :=
  ⟨by simpa only [sub_self] using d_mem hh, d_d h⟩

/-- A closed morphism of degree zero that is homogeneous of another degree is zero. -/
theorem eq_zero_of_closedDegZero_of_mem_homDeg {X Y : C} {n : ℤ} (hn : n ≠ 0) {f : X ⟶ Y}
    (hf : closedDegZero C f) (h : f ∈ homDeg X Y n) : f = 0 :=
  eq_zero_of_mem_homDeg_of_mem_homDeg hn h hf.1

/-- The category `Z⁰` has the objects of the category. -/
theorem zeroCycle_obj_bijective :
    Function.Bijective (fun X : ZeroCycleCategory C => X.obj) :=
  ⟨fun _ _ h => WideSubcategory.ext h, fun X => ⟨⟨X⟩, rfl⟩⟩

/-- The morphisms of `Z⁰` are the closed morphisms of degree zero. -/
theorem zeroCycle_hom_bijective (X Y : ZeroCycleCategory C) :
    Function.Bijective
      (fun f : X ⟶ Y => (⟨f.hom, f.property⟩ : {f : X.obj ⟶ Y.obj // closedDegZero C f})) :=
  ⟨fun _ _ h => WideSubcategory.hom_ext _ (congrArg Subtype.val h), fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩

/-- The identities and the composition of `Z⁰` are those of the category. -/
theorem zeroCycle_id_comp {X Y Z : ZeroCycleCategory C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj ∧ (f ≫ g).hom = f.hom ≫ g.hom :=
  ⟨rfl, rfl⟩

/-- A quasi-isomorphism is a closed morphism of degree zero that has an inverse up to boundaries
of morphisms of degree one. -/
theorem quasiIso_iff_exists {X Y : ZeroCycleCategory C} (f : X ⟶ Y) :
    quasiIso C f ↔ ∃ g : Y ⟶ X,
      (∃ h ∈ homDeg X.obj X.obj 1, d X.obj X.obj h = f.hom ≫ g.hom - 𝟙 X.obj) ∧
        ∃ h ∈ homDeg Y.obj Y.obj 1, d Y.obj Y.obj h = g.hom ≫ f.hom - 𝟙 Y.obj :=
  Quotient.isIso_functor_map_iff (zeroBoundaryRel C) f

/-- An isomorphism of `Z⁰` is a quasi-isomorphism. -/
theorem quasiIso_of_isIso {X Y : ZeroCycleCategory C} (f : X ⟶ Y) [IsIso f] : quasiIso C f :=
  Functor.map_isIso (Quotient.functor (zeroBoundaryRel C)) f

/-- A composite of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_comp {X Y Z : ZeroCycleCategory C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : quasiIso C f) (hg : quasiIso C g) : quasiIso C (f ≫ g) := by
  have hf' : IsIso ((Quotient.functor (zeroBoundaryRel C)).map f) := hf
  have hg' : IsIso ((Quotient.functor (zeroBoundaryRel C)).map g) := hg
  change IsIso ((Quotient.functor (zeroBoundaryRel C)).map (f ≫ g))
  rw [Functor.map_comp]
  infer_instance

/-- Two closed morphisms of degree zero that differ by a boundary are quasi-isomorphisms
together. -/
theorem quasiIso_iff_of_boundary {X Y : ZeroCycleCategory C} {f g : X ⟶ Y} {h : X.obj ⟶ Y.obj}
    (hh : h ∈ homDeg X.obj Y.obj 1) (e : d X.obj Y.obj h = f.hom - g.hom) :
    quasiIso C f ↔ quasiIso C g := by
  change IsIso ((Quotient.functor (zeroBoundaryRel C)).map f) ↔
    IsIso ((Quotient.functor (zeroBoundaryRel C)).map g)
  rw [Quotient.sound (zeroBoundaryRel C) (⟨h, hh, e⟩ : zeroBoundaryRel C f g)]

/-- Composition with a morphism of degree zero takes homogeneous parts to homogeneous parts. -/
theorem decompose_comp {X Y Z : C} {f : X ⟶ Y} (hf : f ∈ homDeg X Y 0) (g : Y ⟶ Z) (n : ℤ) :
    (DirectSum.decompose (homDeg X Z) (f ≫ g) n : X ⟶ Z) =
      f ≫ (DirectSum.decompose (homDeg Y Z) g n : Y ⟶ Z) := by
  refine DirectSum.Decomposition.inductionOn (homDeg Y Z) (by simp) (fun {i} m => ?_)
    (fun a b ha hb => ?_) g
  · have h : f ≫ (m : Y ⟶ Z) ∈ homDeg X Z i := by simpa using comp_mem hf m.2
    by_cases hi : i = n
    · subst hi
      rw [DirectSum.decompose_of_mem_same _ h, DirectSum.decompose_of_mem_same _ m.2]
    · rw [DirectSum.decompose_of_mem_ne _ h hi, DirectSum.decompose_of_mem_ne _ m.2 hi,
        Limits.comp_zero]
  · simp only [Preadditive.comp_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, ha, hb]

/-- The inverse of a closed morphism of degree zero is closed of degree zero. -/
theorem closedDegZero_inv {X Y : C} (e : X ≅ Y) (he : closedDegZero C e.hom) :
    closedDegZero C e.inv := by
  have h := decompose_comp he.1 e.inv 0
  rw [e.hom_inv_id, DirectSum.decompose_of_mem_same _ (id_mem X)] at h
  refine ⟨?_, (cancel_epi e.hom).1 ?_⟩
  · rw [← Category.comp_id e.inv, (Iso.inv_comp_eq e).2 h]
    exact SetLike.coe_mem _
  · rw [← d_comp_of_closed he.2, e.hom_inv_id, d_id, Limits.comp_zero]

variable [DGSymmetricMonoidalCategory R C]

/-- The tensor product of two closed morphisms of degree zero is closed of degree zero. -/
theorem closedDegZero_tensorHom {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : closedDegZero C f) (hg : closedDegZero C g) : closedDegZero C (tensorHom f g) := by
  refine ⟨by simpa only [add_zero] using tensorHom_mem hf.1 hg.1, ?_⟩
  rw [d_tensorHom g hf.1, hf.2, hg.2, map_zero, LinearMap.zero_apply, map_zero, smul_zero,
    add_zero]

/-- On closed morphisms of degree zero the tensor product is a functor: the interchange law
holds without a sign. -/
theorem tensorHom_comp_of_closedDegZero {X X' X'' Y Y' Y'' : C} {f : X ⟶ X'} (f' : X' ⟶ X'')
    (g : Y ⟶ Y') {g' : Y' ⟶ Y''} (hf : closedDegZero C f) (hg' : closedDegZero C g') :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
  rw [tensorHom_comp f' g hf.1 hg'.1, mul_zero, Int.negOnePow_zero, one_smul]

/-- On closed morphisms of degree zero the symmetry is natural without a sign. -/
theorem braiding_naturality_of_closedDegZero {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : closedDegZero C f) (hg : closedDegZero C g) :
    tensorHom f g ≫ (braiding X' Y').hom = (braiding X Y).hom ≫ tensorHom g f := by
  rw [braiding_naturality hf.1 hg.1, mul_zero, Int.negOnePow_zero, one_smul]

/-- The inverse of the symmetry is the symmetry of the two objects in the other order. -/
theorem braiding_inv (X Y : C) : (braiding X Y).inv = (braiding Y X).hom :=
  Iso.inv_ext (symmetry X Y)

/-- The tensor product of two isomorphisms of `Z⁰` has an inverse, the tensor product of the
inverses. -/
theorem isIso_tensorHom {X X' Y Y' : ZeroCycleCategory C} (f : X ≅ X') (g : Y ≅ Y') :
    IsIso (tensorHom f.hom.hom g.hom.hom) := by
  refine ⟨tensorHom f.inv.hom g.inv.hom, ?_, ?_⟩
  · rw [tensorHom_comp_of_closedDegZero _ _ f.hom.property g.inv.property, ← tensorHom_id]
    exact congrArg₂ (fun a b => tensorHom a.hom b.hom) f.hom_inv_id g.hom_inv_id
  · rw [tensorHom_comp_of_closedDegZero _ _ f.inv.property g.hom.property, ← tensorHom_id]
    exact congrArg₂ (fun a b => tensorHom a.hom b.hom) f.inv_hom_id g.inv_hom_id

variable (C) in
/-- The tensor product of closed morphisms of degree zero, as a functor of two variables on
`Z⁰`. -/
def zeroTensor : ZeroCycleCategory C × ZeroCycleCategory C ⥤ ZeroCycleCategory C where
  obj p := ⟨tensorObj p.1.obj p.2.obj⟩
  map f := ⟨tensorHom f.1.hom f.2.hom, closedDegZero_tensorHom f.1.property f.2.property⟩
  map_id _ := WideSubcategory.hom_ext _ (tensorHom_id _ _)
  map_comp f g := WideSubcategory.hom_ext _
    (tensorHom_comp_of_closedDegZero g.1.hom f.2.hom f.1.property g.2.property).symm

/-- The tensor product of two isomorphisms of `Z⁰` is an isomorphism. -/
theorem isIso_zeroTensor_map {X Y : ZeroCycleCategory C × ZeroCycleCategory C} (f : X ⟶ Y)
    (h₁ : IsIso f.1) (h₂ : IsIso f.2) : IsIso ((zeroTensor C).map f) :=
  have := (isIso_prod_iff _ _).2 ⟨h₁, h₂⟩
  inferInstance

variable (C) in
/-- On `Z⁰` the tensor product is associative: the associativity isomorphisms are the components
of a natural transformation between the two functors of three variables. -/
theorem exists_zeroTensor_associator :
    ∃ α : (zeroTensor C).prod (𝟭 (ZeroCycleCategory C)) ⋙ zeroTensor C ⟶
        prod.associator _ _ _ ⋙ (𝟭 (ZeroCycleCategory C)).prod (zeroTensor C) ⋙ zeroTensor C,
      ∀ X Y Z, (α.app ((X, Y), Z)).hom = (associator X.obj Y.obj Z.obj).hom :=
  ⟨{ app p := ⟨(associator p.1.1.obj p.1.2.obj p.2.obj).hom, associator_mem _ _ _⟩
     naturality _ _ _ := WideSubcategory.hom_ext _ (associator_naturality _ _ _) },
    fun _ _ _ => rfl⟩

variable (C) in
/-- On `Z⁰` the tensor product is commutative up to a natural isomorphism, the symmetry. -/
theorem exists_zeroTensor_braiding :
    ∃ β : zeroTensor C ≅ Prod.swap _ _ ⋙ zeroTensor C,
      ∀ X Y, (β.hom.app (X, Y)).hom = (braiding X.obj Y.obj).hom :=
  ⟨NatIso.ofComponents
    (fun p => ⟨⟨(braiding p.1.obj p.2.obj).hom, braiding_mem _ _⟩,
      ⟨(braiding p.2.obj p.1.obj).hom, braiding_mem _ _⟩,
      WideSubcategory.hom_ext _ (symmetry _ _), WideSubcategory.hom_ext _ (symmetry _ _)⟩)
    fun f => WideSubcategory.hom_ext _
      (braiding_naturality_of_closedDegZero f.1.property f.2.property), fun _ _ => rfl⟩

/-- The tensor product of two closed morphisms, the first homogeneous, is closed. -/
theorem d_tensorHom_of_closed {X X' Y Y' : C} {p : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ homDeg X X' p) (hdf : d X X' f = 0) (hdg : d Y Y' g = 0) :
    d _ _ (tensorHom f g) = 0 := by
  rw [d_tensorHom g hf, hdf, hdg, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- Tensoring with an object preserves composites of morphisms of all degrees, closed or not. -/
theorem comp_tensorHom_id {X X' X'' : C} (f : X ⟶ X') (f' : X' ⟶ X'') (Y : C) :
    tensorHom (f ≫ f') (𝟙 Y) = tensorHom f (𝟙 Y) ≫ tensorHom f' (𝟙 Y) := by
  refine DirectSum.Decomposition.inductionOn (homDeg X X') ?_ (fun a => ?_) (fun a b ha hb => ?_) f
  · simp only [Limits.zero_comp, map_zero, LinearMap.zero_apply]
  · rw [tensorHom_comp f' (𝟙 Y) a.2 (id_mem Y), mul_zero, Int.negOnePow_zero, one_smul,
      Category.comp_id]
  · simp only [Preadditive.add_comp, map_add, LinearMap.add_apply, ha, hb]

/-- Tensoring with an object commutes with the differential. -/
theorem d_tensorHom_id {X X' : C} (f : X ⟶ X') (Y : C) :
    d _ _ (tensorHom f (𝟙 Y)) = tensorHom (d X X' f) (𝟙 Y) := by
  refine DirectSum.Decomposition.inductionOn (homDeg X X') ?_ (fun a => ?_) (fun a b ha hb => ?_) f
  · simp only [map_zero, LinearMap.zero_apply]
  · rw [d_tensorHom (𝟙 Y) a.2, d_id, map_zero, smul_zero, add_zero]
  · simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Tensoring a morphism of any degree with `Y` and then with `Z` is tensoring it with `Y ⊗ Z`, up
to the associativity isomorphisms. -/
theorem tensorHom_tensorHom_id {X X' : C} (f : X ⟶ X') (Y Z : C) :
    tensorHom (tensorHom f (𝟙 Y)) (𝟙 Z) =
      (associator X Y Z).hom ≫ tensorHom f (𝟙 (tensorObj Y Z)) ≫ (associator X' Y Z).inv := by
  rw [← tensorHom_id, ← Category.assoc, ← associator_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Tensoring with an object on the left is an endofunctor of `Z⁰`. -/
def tensorLeft (X : C) : ZeroCycleCategory C ⥤ ZeroCycleCategory C where
  obj Y := ⟨tensorObj X Y.obj⟩
  map f := ⟨tensorHom (𝟙 X) f.hom,
    closedDegZero_tensorHom ((closedDegZero C).id_mem X) f.property⟩
  map_id Y := WideSubcategory.hom_ext _ (tensorHom_id X Y.obj)
  map_comp f g := WideSubcategory.hom_ext _ ((congrArg (tensorHom · (f.hom ≫ g.hom))
    (Category.comp_id (𝟙 X))).symm.trans (tensorHom_comp_of_closedDegZero (𝟙 X) f.hom
      ((closedDegZero C).id_mem X) g.property).symm)

/-- Tensoring with `X ⊗ Y` is tensoring with `Y` and then with `X`, up to an isomorphism of
functors on `Z⁰`. -/
theorem nonempty_tensorLeft_tensorObj_iso (X Y : C) :
    Nonempty (tensorLeft (tensorObj X Y) ≅ tensorLeft Y ⋙ tensorLeft X) :=
  ⟨NatIso.ofComponents
    (fun Z => ⟨⟨(associator X Y Z.obj).hom, associator_mem X Y Z.obj⟩,
      ⟨(associator X Y Z.obj).inv, closedDegZero_inv _ (associator_mem X Y Z.obj)⟩,
      WideSubcategory.hom_ext _ (associator X Y Z.obj).hom_inv_id,
      WideSubcategory.hom_ext _ (associator X Y Z.obj).inv_hom_id⟩)
    fun {Z Z'} f => WideSubcategory.hom_ext _ (by
      have h := associator_naturality (𝟙 X) (𝟙 Y) f.hom
      rw [tensorHom_id] at h
      exact h)⟩

/-- The tensor products of two objects in either order are isomorphic in `Z⁰`. -/
theorem nonempty_tensorObj_comm_iso (X Y : C) :
    Nonempty ((⟨tensorObj X Y⟩ : ZeroCycleCategory C) ≅ ⟨tensorObj Y X⟩) :=
  ⟨⟨⟨(braiding X Y).hom, braiding_mem X Y⟩, ⟨(braiding Y X).hom, braiding_mem Y X⟩,
    WideSubcategory.hom_ext _ (symmetry X Y), WideSubcategory.hom_ext _ (symmetry Y X)⟩⟩

end General

section Koszul

variable {R : Type u} [CommRing R]

/-- The part of degree `n` of the dual numbers `R[ε]`: the scalars in degree `0`, the multiples of
`ε` in degree `1`, and zero in every other degree. -/
def dualDeg (R : Type u) [CommRing R] (n : ℤ) : Submodule R (DualNumber R) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ (n ≠ 1 → x.snd = 0)}
  add_mem' := by
    rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    exact ⟨fun h => by rw [fst_add, hx0 h, hy0 h, add_zero],
      fun h => by rw [snd_add, hx1 h, hy1 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r x ⟨hx0, hx1⟩
    exact ⟨fun h => by rw [fst_smul, hx0 h, smul_zero],
      fun h => by rw [snd_smul, hx1 h, smul_zero]⟩

/-- The scalar part of a dual number, in degree `0`. -/
def dualZero (R : Type u) [CommRing R] : DualNumber R →ₗ[R] dualDeg R 0 :=
  LinearMap.codRestrict (dualDeg R 0)
    (Algebra.linearMap R (DualNumber R) ∘ₗ (fstHom R R R).toLinearMap)
    fun x => ⟨fun h => absurd rfl h, fun _ => by simp [algebraMap_eq_inl]⟩

/-- The `ε` part of a dual number, in degree `1`. -/
def dualOne (R : Type u) [CommRing R] : DualNumber R →ₗ[R] dualDeg R 1 :=
  LinearMap.codRestrict (dualDeg R 1) (inrHom R R ∘ₗ sndHom R R)
    fun x => ⟨fun _ => by simp, fun h => absurd rfl h⟩

/-- The scalar part of a dual number, read as a dual number. -/
theorem coe_dualZero (x : DualNumber R) : (dualZero R x : DualNumber R) = inl x.fst :=
  congrFun (algebraMap_eq_inl R R) x.fst

/-- The `ε` part of a dual number, read as a dual number. -/
theorem coe_dualOne (x : DualNumber R) : (dualOne R x : DualNumber R) = inr x.snd :=
  rfl

/-- The dual numbers are the direct sum of their parts of degree `0` and `1`. -/
instance dualDecomposition (R : Type u) [CommRing R] : DirectSum.Decomposition (dualDeg R) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof R ℤ (fun n => dualDeg R n) 0 ∘ₗ dualZero R +
      DirectSum.lof R ℤ (fun n => dualDeg R n) 1 ∘ₗ dualOne R)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        coe_dualZero, coe_dualOne, LinearMap.id_apply]
      exact inl_fst_add_inr_snd_eq x)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => by
      obtain ⟨y, hy0, hy1⟩ := y
      by_cases h0 : n = 0
      · subst h0
        have e0 : dualZero R y = ⟨y, hy0, hy1⟩ := Subtype.ext (by
          rw [coe_dualZero]
          exact TrivSqZeroExt.ext (fst_inl R _) ((snd_inl R _).trans (hy1 (by decide)).symm))
        have e1 : dualOne R y = 0 := Subtype.ext (by
          rw [coe_dualOne, hy1 (by decide), inr_zero]
          rfl)
        simp [e0, e1]
      · by_cases h1 : n = 1
        · subst h1
          have e0 : dualZero R y = 0 := Subtype.ext (by
            rw [coe_dualZero, hy0 (by decide), inl_zero]
            rfl)
          have e1 : dualOne R y = ⟨y, hy0, hy1⟩ := Subtype.ext (by
            rw [coe_dualOne]
            exact TrivSqZeroExt.ext ((fst_inr R _).trans (hy0 (by decide)).symm) (snd_inr R _))
          simp [e0, e1]
        · have e : (⟨y, hy0, hy1⟩ : dualDeg R n) = 0 :=
            Subtype.ext (TrivSqZeroExt.ext (hy0 h0) (hy1 h1))
          rw [e]
          simp)

/-- A homogeneous dual number is a scalar of degree `0`, a multiple of `ε` of degree `1`, or
zero. -/
theorem dualDeg_cases {n : ℤ} {x : DualNumber R} (hx : x ∈ dualDeg R n) :
    n = 0 ∧ x.snd = 0 ∨ n = 1 ∧ x.fst = 0 ∨ x = 0 := by
  by_cases h0 : n = 0
  · exact Or.inl ⟨h0, hx.2 (by omega)⟩
  · by_cases h1 : n = 1
    · exact Or.inr (Or.inl ⟨h1, hx.1 h0⟩)
    · exact Or.inr (Or.inr (TrivSqZeroExt.ext (hx.1 h0) (hx.2 h1)))

/-- The product of two homogeneous dual numbers is homogeneous, of the sum of the two degrees. -/
theorem dualDeg_mul {p q : ℤ} {x y : DualNumber R} (hx : x ∈ dualDeg R p) (hy : y ∈ dualDeg R q) :
    x * y ∈ dualDeg R (p + q) := by
  rcases dualDeg_cases hx with ⟨rfl, hx1⟩ | ⟨rfl, hx0⟩ | rfl
  · rcases dualDeg_cases hy with ⟨rfl, hy1⟩ | ⟨rfl, hy0⟩ | rfl
    · exact ⟨fun h => absurd rfl h, fun _ => by rw [DualNumber.snd_mul, hx1, hy1]; ring⟩
    · exact ⟨fun _ => by rw [fst_mul, hy0, mul_zero], fun h => absurd rfl h⟩
    · rw [mul_zero]; exact zero_mem _
  · rcases dualDeg_cases hy with ⟨rfl, hy1⟩ | ⟨rfl, hy0⟩ | rfl
    · exact ⟨fun _ => by rw [fst_mul, hx0, zero_mul], fun h => absurd rfl h⟩
    · exact ⟨fun _ => by rw [fst_mul, hx0, zero_mul],
        fun _ => by rw [DualNumber.snd_mul, hx0, hy0]; ring⟩
    · rw [mul_zero]; exact zero_mem _
  · rw [zero_mul]; exact zero_mem _

/-- The Koszul sign is invisible on the dual numbers: two elements of odd degree have product
zero. -/
theorem dualDeg_sign_mul {p q : ℤ} {x y : DualNumber R} (hx : x ∈ dualDeg R p)
    (hy : y ∈ dualDeg R q) : (p * q).negOnePow • (x * y) = x * y := by
  rcases dualDeg_cases hx with ⟨rfl, -⟩ | ⟨rfl, hx0⟩ | rfl
  · rw [zero_mul, Int.negOnePow_zero, one_smul]
  · rcases dualDeg_cases hy with ⟨rfl, -⟩ | ⟨rfl, hy0⟩ | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
    · have e : x * y = 0 := TrivSqZeroExt.ext (by rw [fst_mul, hx0, zero_mul]; rfl)
        (by rw [DualNumber.snd_mul, hx0, hy0, zero_mul, mul_zero, add_zero]; rfl)
      rw [e, smul_zero]
    · rw [mul_zero, smul_zero]
  · rw [zero_mul, smul_zero]

/-- The Koszul differential of `c` on the dual numbers: `a + b ε ↦ c b`. -/
def koszulDiff (c : R) : DualNumber R →ₗ[R] DualNumber R :=
  (c • Algebra.linearMap R (DualNumber R)) ∘ₗ sndHom R R

/-- The Koszul differential of `c` sends `a + b ε` to the scalar `c b`. -/
theorem koszulDiff_apply (c : R) (x : DualNumber R) : koszulDiff c x = inl (c * x.snd) := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [koszulDiff, algebraMap_eq_inl]

/-- The Koszul differential is a derivation, with the sign of the degree of the second factor. -/
theorem koszulDiff_mul (c : R) {q : ℤ} (x : DualNumber R) {y : DualNumber R}
    (hy : y ∈ dualDeg R q) :
    koszulDiff c (x * y) = x * koszulDiff c y + q.negOnePow • (koszulDiff c x * y) := by
  rcases dualDeg_cases hy with ⟨rfl, hy1⟩ | ⟨rfl, hy0⟩ | rfl
  · rw [Int.negOnePow_zero, one_smul]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [koszulDiff_apply, hy1]
    ring
  · rw [Int.negOnePow_one, Units.neg_smul, one_smul]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [koszulDiff_apply, hy0] <;> ring
  · simp

/-- The one object of the Koszul category of `c`. -/
def Koszul (_c : R) : Type := PUnit

variable (c : R)

/-- The Koszul category of `c`: one object, whose endomorphisms are the dual numbers `R[ε]`,
composed by their product. -/
instance : Category.{u} (Koszul c) where
  Hom _ _ := DualNumber R
  id _ := (1 : DualNumber R)
  comp f g := (f : DualNumber R) * g
  id_comp f := one_mul (f : DualNumber R)
  comp_id f := mul_one (f : DualNumber R)
  assoc f g h := mul_assoc (f : DualNumber R) g h

/-- The morphisms of the Koszul category are added as dual numbers. -/
instance : Preadditive (Koszul c) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (DualNumber R))
  add_comp _ _ _ f f' g := add_mul (R := DualNumber R) f f' g
  comp_add _ _ _ f g g' := mul_add (R := DualNumber R) f g g'

/-- The morphisms of the Koszul category are multiplied by scalars as dual numbers. -/
instance : Linear R (Koszul c) where
  homModule _ _ := inferInstanceAs (Module R (DualNumber R))
  smul_comp _ _ _ r f g := smul_mul_assoc (β := DualNumber R) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (β := DualNumber R) r f g

variable {c} in
/-- A dual number as a morphism of the Koszul category. -/
def Koszul.hom {X Y : Koszul c} (x : DualNumber R) : X ⟶ Y := x

variable {c} in
/-- The dual number of a morphism of the Koszul category. -/
def Koszul.val {X Y : Koszul c} (f : X ⟶ Y) : DualNumber R := f

/-- The object of the Koszul category. -/
def Koszul.pt : Koszul c := PUnit.unit

/-- The Koszul category of `c` as a differential graded category: scalars in degree `0`, multiples
of `ε` in degree `1`, and `d ε = c`. -/
instance : ChainDGCategory R (Koszul c) where
  homDeg _ _ := dualDeg R
  decomposition _ _ := dualDecomposition R
  d _ _ := koszulDiff c
  d_mem {_ _ n f} hf := by
    rw [koszulDiff_apply]
    exact ⟨fun h => by rw [fst_inl, hf.2 (by omega), mul_zero], fun _ => snd_inl R _⟩
  d_d f := by rw [koszulDiff_apply, koszulDiff_apply, snd_inl, mul_zero, inl_zero]
  id_mem _ := ⟨fun h => absurd rfl h, fun _ => rfl⟩
  comp_mem hf hg := dualDeg_mul hf hg
  d_comp f _ hg := koszulDiff_mul c f hg

/-- The Koszul differential is a derivation, with the sign of the degree of the first factor. -/
theorem koszulDiff_mul_left (c : R) {p : ℤ} {x : DualNumber R} (y : DualNumber R)
    (hx : x ∈ dualDeg R p) :
    koszulDiff c (x * y) = koszulDiff c x * y + p.negOnePow • (x * koszulDiff c y) := by
  rw [mul_comm x y, koszulDiff_mul c y hx, mul_comm y, mul_comm _ x]

/-- The interchange law of the product of dual numbers, with its Koszul sign. -/
theorem dual_interchange {p q : ℤ} {x : DualNumber R} (x' y : DualNumber R) {y' : DualNumber R}
    (hx : x ∈ dualDeg R p) (hy' : y' ∈ dualDeg R q) :
    x * y * (x' * y') = (p * q).negOnePow • (x * x' * (y * y')) := by
  have e : x * x' * (y * y') = x * y' * (x' * y) := by ring
  rw [e, ← smul_mul_assoc, dualDeg_sign_mul hx hy']
  ring

/-- The product of dual numbers commutes: the Koszul sign of two homogeneous factors is
invisible. -/
theorem dual_comm_sign {p q : ℤ} {x y : DualNumber R} (hx : x ∈ dualDeg R p)
    (hy : y ∈ dualDeg R q) : x * y * 1 = (p * q).negOnePow • (1 * (y * x)) := by
  rw [mul_one, one_mul, mul_comm y x, dualDeg_sign_mul hx hy]

/-- The product of dual numbers is associative, in the shape of the naturality of an identity
associativity isomorphism. -/
theorem dual_assoc (x y z : DualNumber R) : x * y * z * 1 = 1 * (x * (y * z)) := by ring

/-- The Koszul category of `c` as a differential graded symmetric monoidal category: the tensor
product of morphisms is the product of the dual numbers, and the associativity and symmetry
isomorphisms are identities. -/
instance : DGSymmetricMonoidalCategory R (Koszul c) where
  tensorObj _ _ := PUnit.unit
  tensorHom := LinearMap.mul R (DualNumber R)
  tensorHom_mem hf hg := dualDeg_mul hf hg
  d_tensorHom g hf := koszulDiff_mul_left c g hf
  tensorHom_id _ _ := mul_one (1 : DualNumber R)
  tensorHom_comp f' g := fun hf hg' => dual_interchange f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (Koszul c)).id_mem _
  associator_naturality f g h := dual_assoc f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (Koszul c)).id_mem _
  braiding_naturality hf hg := dual_comm_sign hf hg
  pentagon _ _ _ _ := by
    change (1 : DualNumber R) * 1 * (1 * (1 * 1)) = 1 * 1
    ring
  hexagon _ _ _ := by
    change (1 : DualNumber R) * (1 * 1) = 1 * 1 * (1 * (1 * 1))
    ring
  symmetry _ _ := mul_one (1 : DualNumber R)

/-- The Koszul category of `c` is a differential graded category with the scalars in degree
`0`, the multiples of `ε` in degree `1` and the differential `a + b ε ↦ c b`. -/
theorem exists_chainDG_koszul :
    ∃ S : ChainDGCategory R (Koszul c),
      (∀ (X Y : Koszul c) (n : ℤ), S.homDeg X Y n = dualDeg R n) ∧
        ∀ (X Y : Koszul c) (x : DualNumber R),
          S.d X Y (Koszul.hom x) = Koszul.hom (inl (c * x.snd)) :=
  ⟨{  homDeg _ _ := dualDeg R
      decomposition _ _ := dualDecomposition R
      d _ _ := koszulDiff c
      d_mem {_ _ n f} hf := by
        rw [koszulDiff_apply]
        exact ⟨fun h => by rw [fst_inl, hf.2 (by omega), mul_zero], fun _ => snd_inl R _⟩
      d_d f := by rw [koszulDiff_apply, koszulDiff_apply, snd_inl, mul_zero, inl_zero]
      id_mem _ := ⟨fun h => absurd rfl h, fun _ => rfl⟩
      comp_mem hf hg := dualDeg_mul hf hg
      d_comp f _ hg := koszulDiff_mul c f hg },
    fun _ _ _ => rfl, fun _ _ x => koszulDiff_apply c x⟩

/-- In the Koszul category `ε` has degree one and `d ε = c`. -/
theorem koszul_d_eps (X Y : Koszul c) :
    (Koszul.hom DualNumber.eps : X ⟶ Y) ∈ homDeg X Y 1 ∧
      d X Y (Koszul.hom DualNumber.eps) = Koszul.hom (inl c) :=
  ⟨⟨fun _ => DualNumber.fst_eps, fun h => absurd rfl h⟩, by
    change koszulDiff c DualNumber.eps = inl c
    rw [koszulDiff_apply, DualNumber.snd_eps, mul_one]⟩

/-- In the Koszul category the square of `ε` is zero, and there is no nonzero morphism of degree
two. -/
theorem koszul_eps_comp_eps (X Y Z : Koszul c) :
    (Koszul.hom DualNumber.eps : X ⟶ Y) ≫ (Koszul.hom DualNumber.eps : Y ⟶ Z) = 0 ∧
      homDeg X Y 2 = ⊥ :=
  ⟨DualNumber.eps_mul_eps, (Submodule.eq_bot_iff _).2 fun x hx =>
    TrivSqZeroExt.ext (hx.1 (by decide)) (hx.2 (by decide))⟩

/-- The closed morphisms of degree zero of the Koszul category are the scalars. -/
theorem koszul_closedDegZero_iff {X Y : Koszul c} (f : X ⟶ Y) :
    closedDegZero (Koszul c) f ↔ (Koszul.val f).snd = 0 := by
  constructor
  · rintro ⟨h, -⟩
    exact h.2 (by decide)
  · intro h
    refine ⟨⟨fun h0 => absurd rfl h0, fun _ => h⟩, ?_⟩
    change koszulDiff c (Koszul.val f) = 0
    rw [koszulDiff_apply, h, mul_zero, inl_zero]

/-- When `c = 0` the morphism `ε` of the Koszul category is closed, but it is not a closed
morphism of degree zero, and neither is the closed morphism `1 + ε`. -/
theorem koszul_zero_closed_eps (X Y : Koszul (0 : ℚ)) :
    closed (Koszul (0 : ℚ)) (Koszul.hom DualNumber.eps : X ⟶ Y) ∧
      closed (Koszul (0 : ℚ)) (Koszul.hom (1 + DualNumber.eps) : X ⟶ Y) ∧
        ¬ closedDegZero (Koszul (0 : ℚ)) (Koszul.hom DualNumber.eps : X ⟶ Y) ∧
          ¬ closedDegZero (Koszul (0 : ℚ)) (Koszul.hom (1 + DualNumber.eps) : X ⟶ Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change koszulDiff (0 : ℚ) DualNumber.eps = 0
    rw [koszulDiff_apply, zero_mul, inl_zero]
  · change koszulDiff (0 : ℚ) (1 + DualNumber.eps) = 0
    rw [koszulDiff_apply, zero_mul, inl_zero]
  · rw [koszul_closedDegZero_iff]
    change ¬ (DualNumber.eps : DualNumber ℚ).snd = 0
    rw [DualNumber.snd_eps]
    exact one_ne_zero
  · rw [koszul_closedDegZero_iff]
    change ¬ (1 + DualNumber.eps : DualNumber ℚ).snd = 0
    rw [snd_add, snd_one, DualNumber.snd_eps, zero_add]
    exact one_ne_zero

/-- No differential graded structure on the Koszul category of `1` over `ℚ` puts `ε` in degree
zero with `d ε = 1`: the differential lowers the degree by one, and `1` has degree zero. -/
theorem not_exists_chainDG_koszul_eps_degree_zero :
    ¬ ∃ S : ChainDGCategory ℚ (Koszul (1 : ℚ)), ∀ X Y : Koszul (1 : ℚ),
      (Koszul.hom DualNumber.eps : X ⟶ Y) ∈ S.homDeg X Y 0 ∧
        S.d X Y (Koszul.hom DualNumber.eps) = Koszul.hom 1 := by
  rintro ⟨S, hS⟩
  obtain ⟨h0, h1⟩ := hS (Koszul.pt 1) (Koszul.pt 1)
  have hd : (Koszul.hom 1 : Koszul.pt (1 : ℚ) ⟶ Koszul.pt 1) ∈
      S.homDeg (Koszul.pt 1) (Koszul.pt 1) (0 - 1) := h1 ▸ S.d_mem h0
  have h := eq_zero_of_mem_homDeg_of_mem_homDeg (by decide) (S.id_mem (Koszul.pt 1)) hd
  exact one_ne_zero (congrArg (fun x : DualNumber ℚ => x.fst) h)

/-- No differential graded structure on the Koszul category of `1` over `ℚ` puts `ε` in degree
`-1` with `d ε = 1`: the differential has degree `-1` and not `+1`. -/
theorem not_exists_chainDG_koszul_eps_degree_neg_one :
    ¬ ∃ S : ChainDGCategory ℚ (Koszul (1 : ℚ)), ∀ X Y : Koszul (1 : ℚ),
      (Koszul.hom DualNumber.eps : X ⟶ Y) ∈ S.homDeg X Y (-1) ∧
        S.d X Y (Koszul.hom DualNumber.eps) = Koszul.hom 1 := by
  rintro ⟨S, hS⟩
  obtain ⟨h0, h1⟩ := hS (Koszul.pt 1) (Koszul.pt 1)
  have hd : (Koszul.hom 1 : Koszul.pt (1 : ℚ) ⟶ Koszul.pt 1) ∈
      S.homDeg (Koszul.pt 1) (Koszul.pt 1) (-1 - 1) := h1 ▸ S.d_mem h0
  have h := eq_zero_of_mem_homDeg_of_mem_homDeg (by decide) (S.id_mem (Koszul.pt 1)) hd
  exact one_ne_zero (congrArg (fun x : DualNumber ℚ => x.fst) h)

/-- A closed morphism of degree zero of the Koszul category of `c`, the scalar `a`, is a
quasi-isomorphism exactly when `a` is invertible modulo `c`. -/
theorem koszul_quasiIso_iff {X Y : ZeroCycleCategory (Koszul c)} (f : X ⟶ Y) :
    quasiIso (Koszul c) f ↔ ∃ a b : R, (Koszul.val f.hom).fst * a = 1 + c * b := by
  have hf : (Koszul.val f.hom).snd = 0 := (koszul_closedDegZero_iff c f.hom).1 f.property
  rw [quasiIso_iff_exists]
  constructor
  · rintro ⟨g, ⟨h, -, e⟩, -⟩
    refine ⟨(Koszul.val g.hom).fst, (Koszul.val h).snd, ?_⟩
    have e' : koszulDiff c (Koszul.val h) = Koszul.val f.hom * Koszul.val g.hom - 1 := e
    have e'' := congrArg (fun x : DualNumber R => x.fst) e'
    simp only [koszulDiff_apply, fst_inl, fst_sub, fst_mul, fst_one] at e''
    rw [e'']
    ring
  · rintro ⟨a, b, hab⟩
    have key : koszulDiff c (inr b) = Koszul.val f.hom * inl a - 1 := by
      rw [koszulDiff_apply]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp only [fst_inl, snd_inr, fst_sub, fst_mul, fst_one, hab]
        ring
      · simp only [snd_inl, snd_sub, DualNumber.snd_mul, snd_one, hf]
        ring
    refine ⟨⟨Koszul.hom (inl a), (koszul_closedDegZero_iff c _).2 (snd_inl R a)⟩,
      ⟨Koszul.hom (inr b), ⟨fun _ => fst_inr R b, fun h => absurd rfl h⟩, key⟩,
      ⟨Koszul.hom (inr b), ⟨fun _ => fst_inr R b, fun h => absurd rfl h⟩, ?_⟩⟩
    exact key.trans (congrArg (· - (1 : DualNumber R)) (mul_comm (Koszul.val f.hom) (inl a)))

/-- The pentagon of the identity associativity isomorphisms of the dual numbers. -/
theorem dual_pentagon : (1 : DualNumber R) * 1 * (1 * (1 * 1)) = 1 * 1 := by ring

/-- The hexagon of the identity associativity and symmetry isomorphisms of the dual numbers. -/
theorem dual_hexagon : (1 : DualNumber R) * (1 * 1) = 1 * 1 * (1 * (1 * 1)) := by ring

/-- The Koszul category of `c` is a differential graded symmetric monoidal category in which the
tensor product of two morphisms is their product as dual numbers. -/
theorem exists_dgsm_koszul :
    ∃ S : DGSymmetricMonoidalCategory R (Koszul c),
      ∀ {X X' Y Y' : Koszul c} (f : X ⟶ X') (g : Y ⟶ Y'),
        Koszul.val (S.tensorHom f g) = Koszul.val f * Koszul.val g :=
  ⟨{  tensorObj _ _ := Koszul.pt c
      tensorHom := LinearMap.mul R (DualNumber R)
      tensorHom_mem hf hg := dualDeg_mul hf hg
      d_tensorHom g hf := koszulDiff_mul_left c g hf
      tensorHom_id _ _ := mul_one (1 : DualNumber R)
      tensorHom_comp f' g := fun hf hg' => dual_interchange f' g hf hg'
      associator _ _ _ := Iso.refl _
      associator_mem _ _ _ := (closedDegZero (Koszul c)).id_mem _
      associator_naturality f g h := dual_assoc f g h
      braiding _ _ := Iso.refl _
      braiding_mem _ _ := (closedDegZero (Koszul c)).id_mem _
      braiding_naturality hf hg := dual_comm_sign hf hg
      pentagon _ _ _ _ := dual_pentagon
      hexagon _ _ _ := dual_hexagon
      symmetry _ _ := mul_one (1 : DualNumber R) },
    fun _ _ => rfl⟩

/-- In the Koszul category `ε ⊗ ε = 0`, while `d ε ⊗ ε` and `ε ⊗ d ε` are both `c ε`: the two
terms of the Leibniz rule for `d (ε ⊗ ε)` cancel through the sign of the odd morphism `ε`. -/
theorem koszul_d_tensorHom_eps (X X' Y Y' : Koszul c) :
    Koszul.val (tensorHom (Koszul.hom DualNumber.eps : X ⟶ X')
        (Koszul.hom DualNumber.eps : Y ⟶ Y')) = 0 ∧
      Koszul.val (tensorHom (d X X' (Koszul.hom DualNumber.eps))
          (Koszul.hom DualNumber.eps : Y ⟶ Y')) = c • DualNumber.eps ∧
        Koszul.val (tensorHom (Koszul.hom DualNumber.eps : X ⟶ X')
          (d Y Y' (Koszul.hom DualNumber.eps))) = c • DualNumber.eps := by
  refine ⟨DualNumber.eps_mul_eps, ?_, ?_⟩
  · change koszulDiff c DualNumber.eps * DualNumber.eps = c • DualNumber.eps
    rw [koszulDiff_apply, DualNumber.snd_eps, mul_one, inl_mul_eq_smul]
  · change DualNumber.eps * koszulDiff c DualNumber.eps = c • DualNumber.eps
    rw [koszulDiff_apply, DualNumber.snd_eps, mul_one, mul_comm, inl_mul_eq_smul]

/-- The scalar `a`, as a morphism of `Z⁰` of the Koszul category of `c`. -/
def koszulScalar (a : R) (X Y : ZeroCycleCategory (Koszul c)) : X ⟶ Y :=
  ⟨Koszul.hom (inl a), (koszul_closedDegZero_iff c _).2 (snd_inl R a)⟩

/-- The scalar `a` is a quasi-isomorphism of the Koszul category of `c` exactly when it is
invertible modulo `c`. -/
theorem koszul_quasiIso_scalar_iff (a : R) (X Y : ZeroCycleCategory (Koszul c)) :
    quasiIso (Koszul c) (koszulScalar c a X Y) ↔ ∃ b e : R, a * b = 1 + c * e :=
  koszul_quasiIso_iff c (koszulScalar c a X Y)

/-- The scalar `a` is an isomorphism of `Z⁰` of the Koszul category exactly when it is
invertible. -/
theorem koszul_isIso_scalar_iff (a : R) (X Y : ZeroCycleCategory (Koszul c)) :
    IsIso (koszulScalar c a X Y) ↔ ∃ b : R, a * b = 1 := by
  constructor
  · intro h
    refine ⟨(Koszul.val (inv (koszulScalar c a X Y)).hom).fst, ?_⟩
    have e := congrArg (fun m : X ⟶ X => (Koszul.val m.hom).fst)
      (IsIso.hom_inv_id (koszulScalar c a X Y))
    exact e
  · rintro ⟨b, hb⟩
    have e : (inl a : DualNumber R) * inl b = 1 := by rw [← inl_mul, hb, inl_one]
    exact ⟨koszulScalar c b Y X, WideSubcategory.hom_ext _ e,
      WideSubcategory.hom_ext _ ((mul_comm _ _).trans e)⟩

/-- When `c = 1` the Koszul category over `ℚ` is acyclic: the zero morphism is a
quasi-isomorphism, and it is not an isomorphism of `Z⁰`. -/
theorem koszul_one_quasiIso_zero (X Y : ZeroCycleCategory (Koszul (1 : ℚ))) :
    quasiIso (Koszul (1 : ℚ)) (koszulScalar 1 0 X Y) ∧ ¬ IsIso (koszulScalar 1 0 X Y) := by
  rw [koszul_quasiIso_scalar_iff, koszul_isIso_scalar_iff]
  exact ⟨⟨0, -1, by norm_num⟩, fun ⟨b, hb⟩ => by norm_num at hb⟩

/-- When `c = 0` the differential of the Koszul category over `ℚ` vanishes, and the zero morphism
is not a quasi-isomorphism. -/
theorem koszul_zero_not_quasiIso_zero (X Y : ZeroCycleCategory (Koszul (0 : ℚ))) :
    ¬ quasiIso (Koszul (0 : ℚ)) (koszulScalar 0 0 X Y) := by
  rw [koszul_quasiIso_scalar_iff]
  rintro ⟨b, e, h⟩
  norm_num at h

/-- In the Koszul category of `3` over the integers the scalar `2` is a quasi-isomorphism, its
class in the homology `ℤ ⧸ 3` being invertible, and it is not an isomorphism of `Z⁰`. -/
theorem koszul_three_quasiIso_two (X Y : ZeroCycleCategory (Koszul (3 : ℤ))) :
    quasiIso (Koszul (3 : ℤ)) (koszulScalar 3 2 X Y) ∧ ¬ IsIso (koszulScalar 3 2 X Y) := by
  rw [koszul_quasiIso_scalar_iff, koszul_isIso_scalar_iff]
  exact ⟨⟨2, 1, by norm_num⟩, fun ⟨b, hb⟩ => by omega⟩

end Koszul

section GradedLine

/-- The sign `(-1) ^ k`, as a rational number. -/
def koszulSign (k : ℤ) : ℚ := ((k.negOnePow : ℤ) : ℚ)

/-- The sign of a sum is the product of the signs. -/
theorem koszulSign_add (a b : ℤ) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  simp only [koszulSign, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- The sign of zero is one. -/
theorem koszulSign_zero : koszulSign 0 = 1 := by simp [koszulSign]

/-- The sign of one is minus one. -/
theorem koszulSign_one : koszulSign 1 = -1 := by simp [koszulSign]

/-- The sign of an even number is one. -/
theorem koszulSign_two_mul (c : ℤ) : koszulSign (2 * c) = 1 := by
  rw [koszulSign, Int.negOnePow_even _ ⟨c, two_mul c⟩]
  rfl

/-- Two integers that differ by an even number have the same sign. -/
theorem koszulSign_congr {a b : ℤ} (c : ℤ) (h : a = b + 2 * c) : koszulSign a = koszulSign b := by
  rw [h, koszulSign_add, koszulSign_two_mul, mul_one]

/-- The sign of an integer that is zero is one. -/
theorem koszulSign_of_eq_zero {k : ℤ} (h : k = 0) : koszulSign k = 1 := by
  rw [h, koszulSign_zero]

/-- The square of a sign is one. -/
theorem koszulSign_mul_self (k : ℤ) : koszulSign k * koszulSign k = 1 := by
  rw [← koszulSign_add, ← two_mul, koszulSign_two_mul]

/-- The graded line `ℚ[n]`: the rational numbers placed in degree `n`. -/
structure Line : Type where
  /-- The degree in which the line sits. -/
  deg : ℤ

/-- The category of the graded lines: a morphism `ℚ[m] ⟶ ℚ[n]` is a rational number, the map
that sends the generator of degree `m` to that multiple of the generator of degree `n`. -/
instance : Category Line where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f : ℚ) * g
  id_comp f := one_mul (f : ℚ)
  comp_id f := mul_one (f : ℚ)
  assoc f g h := mul_assoc (f : ℚ) g h

/-- The scalar of a morphism of graded lines. -/
def Line.scalar {X Y : Line} (f : X ⟶ Y) : ℚ := f

/-- The morphism of graded lines with a given scalar. -/
def Line.hom {X Y : Line} (x : ℚ) : X ⟶ Y := x

/-- Two morphisms of graded lines with the same scalar are equal. -/
theorem Line.scalar_injective {X Y : Line} {f g : X ⟶ Y} (h : Line.scalar f = Line.scalar g) :
    f = g := h

/-- The scalar of the morphism with a given scalar. -/
theorem Line.scalar_hom {X Y : Line} (x : ℚ) : Line.scalar (Line.hom x : X ⟶ Y) = x := rfl

/-- The scalar of a composite is the product of the scalars. -/
theorem Line.scalar_comp {X Y Z : Line} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Line.scalar (f ≫ g) = Line.scalar f * Line.scalar g := rfl

/-- The scalar of an identity is one. -/
theorem Line.scalar_id (X : Line) : Line.scalar (𝟙 X) = 1 := rfl

/-- The morphisms of graded lines are added as rational numbers. -/
instance : Preadditive Line where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ f f' g := add_mul (Line.scalar f) (Line.scalar f') (Line.scalar g)
  comp_add _ _ _ f g g' := mul_add (Line.scalar f) (Line.scalar g) (Line.scalar g')

/-- The morphisms of graded lines are multiplied by rational numbers. -/
instance : Linear ℚ Line where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := smul_mul_assoc r (Line.scalar f) (Line.scalar g)
  comp_smul _ _ _ f r g := mul_smul_comm r (Line.scalar f) (Line.scalar g)

/-- The scalar of the zero morphism is zero. -/
theorem Line.scalar_zero {X Y : Line} : Line.scalar (0 : X ⟶ Y) = 0 := rfl

/-- The scalar of a sum is the sum of the scalars. -/
theorem Line.scalar_add {X Y : Line} (f g : X ⟶ Y) :
    Line.scalar (f + g) = Line.scalar f + Line.scalar g := rfl

/-- The scalar of a morphism multiplied by the sign `(-1) ^ k`. -/
theorem Line.scalar_units_smul {X Y : Line} (k : ℤ) (f : X ⟶ Y) :
    Line.scalar (k.negOnePow • f) = koszulSign k * Line.scalar f := by
  rw [Units.smul_def]
  exact zsmul_eq_mul (Line.scalar f) (k.negOnePow : ℤ)

/-- The morphisms `ℚ[m] ⟶ ℚ[n]` of degree `k`: all of them when `k = n - m`, and only zero
otherwise. -/
def lineDeg (X Y : Line) (k : ℤ) : Submodule ℚ (X ⟶ Y) where
  carrier := {f | k ≠ Y.deg - X.deg → Line.scalar f = 0}
  add_mem' {a b} ha hb h := by
    change Line.scalar a + Line.scalar b = 0
    rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' r a ha h := by
    change r * Line.scalar a = 0
    rw [ha h, mul_zero]

/-- A morphism `ℚ[m] ⟶ ℚ[n]` of degree `k` is zero unless `k = n - m`. -/
theorem lineDeg_cases {X Y : Line} {k : ℤ} {f : X ⟶ Y} (h : f ∈ lineDeg X Y k) :
    k = Y.deg - X.deg ∨ Line.scalar f = 0 := by
  by_cases hk : k = Y.deg - X.deg
  · exact Or.inl hk
  · exact Or.inr (h hk)

/-- Every morphism `ℚ[m] ⟶ ℚ[n]` has degree `n - m`. -/
theorem mem_lineDeg_self {X Y : Line} (f : X ⟶ Y) : f ∈ lineDeg X Y (Y.deg - X.deg) :=
  fun h => absurd rfl h

/-- A morphism of graded lines, in its own degree. -/
def lineTop (X Y : Line) : (X ⟶ Y) →+ lineDeg X Y (Y.deg - X.deg) where
  toFun f := ⟨f, mem_lineDeg_self f⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The morphisms `ℚ[m] ⟶ ℚ[n]` are the direct sum of their parts of each degree: all of them sit in
degree `n - m`. -/
instance lineDecomposition (X Y : Line) : DirectSum.Decomposition (lineDeg X Y) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun k => ↥(lineDeg X Y k)) (Y.deg - X.deg)).comp (lineTop X Y))
    (AddMonoidHom.ext fun x => by simp [lineTop])
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      by_cases h : i = Y.deg - X.deg
      · subst h
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
          AddMonoidHom.id_apply]
        rfl
      · have e : (⟨y, hy⟩ : lineDeg X Y i) = 0 := Subtype.ext (hy h)
        rw [e, map_zero, map_zero]
        rfl)

/-- The identity of a graded line has degree zero. -/
theorem lineDeg_id (X : Line) : 𝟙 X ∈ lineDeg X X 0 :=
  fun h => absurd (sub_self X.deg).symm h

/-- The composite of two homogeneous morphisms of graded lines is homogeneous, of the sum of the two
degrees. -/
theorem lineDeg_comp {X Y Z : Line} {p q : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ lineDeg X Y p)
    (hg : g ∈ lineDeg Y Z q) : f ≫ g ∈ lineDeg X Z (p + q) := by
  intro h
  rw [Line.scalar_comp]
  rcases lineDeg_cases hf with rfl | hf0
  · rcases lineDeg_cases hg with rfl | hg0
    · exact absurd (by ring) h
    · rw [hg0, mul_zero]
  · rw [hf0, zero_mul]

/-- The zero differential obeys the Leibniz rule, whatever the sign. -/
theorem line_zero_comp {X Y Z : Line} (q : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (0 : (X ⟶ Z) →ₗ[ℚ] (X ⟶ Z)) (f ≫ g) =
      f ≫ (0 : (Y ⟶ Z) →ₗ[ℚ] (Y ⟶ Z)) g +
        q.negOnePow • ((0 : (X ⟶ Y) →ₗ[ℚ] (X ⟶ Y)) f ≫ g) := by
  refine Line.scalar_injective ?_
  simp only [LinearMap.zero_apply, Line.scalar_add, Line.scalar_comp, Line.scalar_units_smul,
    Line.scalar_zero]
  ring

/-- The graded lines as a differential graded category: a morphism `ℚ[m] ⟶ ℚ[n]` has degree
`n - m`, and the differential is zero. -/
instance : ChainDGCategory ℚ Line where
  homDeg := lineDeg
  decomposition := lineDecomposition
  d _ _ := 0
  d_mem _ := Submodule.zero_mem _
  d_d _ := rfl
  id_mem := lineDeg_id
  comp_mem := lineDeg_comp
  d_comp {_ _ _ q} f g _ := line_zero_comp q f g

/-- The differential of the graded lines is zero. -/
theorem line_d_eq (X Y : Line) (f : X ⟶ Y) : d X Y f = 0 := rfl

/-- The tensor product of two morphisms of graded lines: `f ⊗ g` sends `x ⊗ y` to
`(-1) ^ (|g| |x|) f x ⊗ g y`. -/
def lineTensorHom (X X' Y Y' : Line) :
    (X ⟶ X') →ₗ[ℚ] (Y ⟶ Y') →ₗ[ℚ] ((⟨X.deg + Y.deg⟩ : Line) ⟶ ⟨X'.deg + Y'.deg⟩) :=
  koszulSign ((Y'.deg - Y.deg) * X.deg) • LinearMap.mul ℚ ℚ

/-- The scalar of the tensor product of two morphisms of graded lines. -/
theorem scalar_lineTensorHom {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y') :
    Line.scalar (lineTensorHom X X' Y Y' f g) =
      koszulSign ((Y'.deg - Y.deg) * X.deg) * (Line.scalar f * Line.scalar g) := rfl

/-- The symmetry of two graded lines: the sign `(-1) ^ (m n)`. -/
def lineBraiding (X Y : Line) : (⟨X.deg + Y.deg⟩ : Line) ≅ ⟨Y.deg + X.deg⟩ where
  hom := Line.hom (koszulSign (X.deg * Y.deg))
  inv := Line.hom (koszulSign (X.deg * Y.deg))
  hom_inv_id := koszulSign_mul_self _
  inv_hom_id := koszulSign_mul_self _

/-- The associativity isomorphism of three graded lines: the scalar one. -/
def lineAssociator (X Y Z : Line) :
    (⟨(X.deg + Y.deg) + Z.deg⟩ : Line) ≅ ⟨X.deg + (Y.deg + Z.deg)⟩ where
  hom := Line.hom 1
  inv := Line.hom 1
  hom_inv_id := mul_one (1 : ℚ)
  inv_hom_id := mul_one (1 : ℚ)

/-- A morphism between graded lines of the same degree has degree zero. -/
theorem mem_lineDeg_zero {X Y : Line} (f : X ⟶ Y) (h : Y.deg = X.deg) : f ∈ lineDeg X Y 0 :=
  fun h' => absurd (by rw [h, sub_self]) h'

/-- The tensor product of two homogeneous morphisms of graded lines is homogeneous, of the sum of
the two degrees. -/
theorem lineTensorHom_mem {X X' Y Y' : Line} {p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ lineDeg X X' p) (hg : g ∈ lineDeg Y Y' q) :
    lineTensorHom X X' Y Y' f g ∈ lineDeg ⟨X.deg + Y.deg⟩ ⟨X'.deg + Y'.deg⟩ (p + q) := by
  intro h
  rw [scalar_lineTensorHom]
  rcases lineDeg_cases hf with rfl | hf0
  · rcases lineDeg_cases hg with rfl | hg0
    · exact absurd (by ring) h
    · rw [hg0, mul_zero, mul_zero]
  · rw [hf0, zero_mul, mul_zero]

/-- The zero differential of the graded lines obeys the Leibniz rule for tensor products. -/
theorem line_d_tensorHom {X X' Y Y' : Line} (p : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') :
    d _ _ (lineTensorHom X X' Y Y' f g) =
      lineTensorHom X X' Y Y' (d X X' f) g +
        p.negOnePow • lineTensorHom X X' Y Y' f (d Y Y' g) := by
  refine Line.scalar_injective ?_
  simp only [line_d_eq, map_zero, LinearMap.zero_apply, Line.scalar_add, Line.scalar_units_smul,
    Line.scalar_zero]
  ring

/-- The tensor product of two identities of graded lines is the identity. -/
theorem lineTensorHom_id (X Y : Line) :
    lineTensorHom X X Y Y (𝟙 X) (𝟙 Y) = 𝟙 (⟨X.deg + Y.deg⟩ : Line) := by
  refine Line.scalar_injective ?_
  rw [scalar_lineTensorHom, Line.scalar_id, Line.scalar_id, Line.scalar_id,
    koszulSign_of_eq_zero (by ring)]
  norm_num

/-- The interchange law of the graded lines, with the Koszul sign of the two middle morphisms. -/
theorem lineTensorHom_comp {X X' X'' Y Y' Y'' : Line} {p q : ℤ} {f : X ⟶ X'} (f' : X' ⟶ X'')
    (g : Y ⟶ Y') {g' : Y' ⟶ Y''} (hf : f ∈ lineDeg X X' p) (hg' : g' ∈ lineDeg Y' Y'' q) :
    lineTensorHom X X' Y Y' f g ≫ lineTensorHom X' X'' Y' Y'' f' g' =
      (p * q).negOnePow • lineTensorHom X X'' Y Y'' (f ≫ f') (g ≫ g') := by
  refine Line.scalar_injective ?_
  rw [Line.scalar_comp, scalar_lineTensorHom, scalar_lineTensorHom, Line.scalar_units_smul,
    scalar_lineTensorHom, Line.scalar_comp, Line.scalar_comp]
  rcases lineDeg_cases hf with rfl | hf0
  · rcases lineDeg_cases hg' with rfl | hg0
    · have e : koszulSign ((Y'.deg - Y.deg) * X.deg) * koszulSign ((Y''.deg - Y'.deg) * X'.deg) =
          koszulSign ((X'.deg - X.deg) * (Y''.deg - Y'.deg)) *
            koszulSign ((Y''.deg - Y.deg) * X.deg) := by
        rw [← koszulSign_add, ← koszulSign_add]
        congr 1
        ring
      linear_combination (Line.scalar f * Line.scalar g * Line.scalar f' * Line.scalar g') * e
    · rw [hg0]; ring
  · rw [hf0]; ring

/-- The associativity isomorphisms of the graded lines are natural. -/
theorem lineAssociator_naturality {X X' Y Y' Z Z' : Line} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    lineTensorHom ⟨X.deg + Y.deg⟩ ⟨X'.deg + Y'.deg⟩ Z Z' (lineTensorHom X X' Y Y' f g) h ≫
        (lineAssociator X' Y' Z').hom =
      (lineAssociator X Y Z).hom ≫
        lineTensorHom X X' ⟨Y.deg + Z.deg⟩ ⟨Y'.deg + Z'.deg⟩ f (lineTensorHom Y Y' Z Z' g h) := by
  refine Line.scalar_injective ?_
  rw [Line.scalar_comp, Line.scalar_comp, scalar_lineTensorHom, scalar_lineTensorHom,
    scalar_lineTensorHom, scalar_lineTensorHom]
  change _ * 1 = 1 * _
  have e : koszulSign ((Z'.deg - Z.deg) * (X.deg + Y.deg)) *
      koszulSign ((Y'.deg - Y.deg) * X.deg) =
      koszulSign ((Y'.deg + Z'.deg - (Y.deg + Z.deg)) * X.deg) *
        koszulSign ((Z'.deg - Z.deg) * Y.deg) := by
    rw [← koszulSign_add, ← koszulSign_add]
    congr 1
    ring
  linear_combination (Line.scalar f * Line.scalar g * Line.scalar h) * e

/-- The symmetry of the graded lines is natural, with the Koszul sign of the two morphisms. -/
theorem lineBraiding_naturality {X X' Y Y' : Line} {p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ lineDeg X X' p) (hg : g ∈ lineDeg Y Y' q) :
    lineTensorHom X X' Y Y' f g ≫ (lineBraiding X' Y').hom =
      (p * q).negOnePow • ((lineBraiding X Y).hom ≫ lineTensorHom Y Y' X X' g f) := by
  refine Line.scalar_injective ?_
  rw [Line.scalar_comp, Line.scalar_units_smul, Line.scalar_comp, scalar_lineTensorHom,
    scalar_lineTensorHom]
  change _ * koszulSign (X'.deg * Y'.deg) = _ * (koszulSign (X.deg * Y.deg) * _)
  rcases lineDeg_cases hf with rfl | hf0
  · rcases lineDeg_cases hg with rfl | hg0
    · have e : koszulSign ((Y'.deg - Y.deg) * X.deg) * koszulSign (X'.deg * Y'.deg) =
          koszulSign ((X'.deg - X.deg) * (Y'.deg - Y.deg)) *
            (koszulSign (X.deg * Y.deg) * koszulSign ((X'.deg - X.deg) * Y.deg)) := by
        rw [← koszulSign_add, ← koszulSign_add, ← koszulSign_add]
        exact koszulSign_congr (X.deg * (Y'.deg - Y.deg)) (by ring)
      linear_combination (Line.scalar f * Line.scalar g) * e
    · rw [hg0]; ring
  · rw [hf0]; ring

/-- The pentagon of the associativity isomorphisms of the graded lines. -/
theorem line_pentagon (W X Y Z : Line) :
    lineTensorHom ⟨W.deg + X.deg + Y.deg⟩ ⟨W.deg + (X.deg + Y.deg)⟩ Z Z
          (lineAssociator W X Y).hom (𝟙 Z) ≫
        (lineAssociator W ⟨X.deg + Y.deg⟩ Z).hom ≫
          lineTensorHom W W ⟨X.deg + Y.deg + Z.deg⟩ ⟨X.deg + (Y.deg + Z.deg)⟩ (𝟙 W)
            (lineAssociator X Y Z).hom =
      (lineAssociator ⟨W.deg + X.deg⟩ Y Z).hom ≫ (lineAssociator W X ⟨Y.deg + Z.deg⟩).hom := by
  refine Line.scalar_injective ?_
  rw [Line.scalar_comp, Line.scalar_comp, Line.scalar_comp, scalar_lineTensorHom,
    scalar_lineTensorHom, koszulSign_of_eq_zero (by ring), koszulSign_of_eq_zero (by ring)]
  change 1 * ((1 : ℚ) * 1) * (1 * (1 * (1 * 1))) = 1 * 1
  norm_num

/-- The hexagon of the associativity isomorphisms and the symmetry of the graded lines. -/
theorem line_hexagon (X Y Z : Line) :
    (lineAssociator X Y Z).hom ≫ (lineBraiding X ⟨Y.deg + Z.deg⟩).hom ≫
        (lineAssociator Y Z X).hom =
      lineTensorHom ⟨X.deg + Y.deg⟩ ⟨Y.deg + X.deg⟩ Z Z (lineBraiding X Y).hom (𝟙 Z) ≫
        (lineAssociator Y X Z).hom ≫
          lineTensorHom Y Y ⟨X.deg + Z.deg⟩ ⟨Z.deg + X.deg⟩ (𝟙 Y) (lineBraiding X Z).hom := by
  refine Line.scalar_injective ?_
  rw [Line.scalar_comp, Line.scalar_comp, Line.scalar_comp, Line.scalar_comp,
    scalar_lineTensorHom, scalar_lineTensorHom, koszulSign_of_eq_zero (by ring),
    koszulSign_of_eq_zero (k := (Z.deg + X.deg - (X.deg + Z.deg)) * Y.deg) (by ring)]
  change 1 * (koszulSign (X.deg * (Y.deg + Z.deg)) * 1) =
    1 * (koszulSign (X.deg * Y.deg) * 1) * (1 * (1 * (1 * koszulSign (X.deg * Z.deg))))
  have e : koszulSign (X.deg * (Y.deg + Z.deg)) =
      koszulSign (X.deg * Y.deg) * koszulSign (X.deg * Z.deg) := by
    rw [← koszulSign_add]
    congr 1
    ring
  rw [e]
  ring

/-- The symmetry of the graded lines is an involution. -/
theorem line_symmetry (X Y : Line) :
    (lineBraiding X Y).hom ≫ (lineBraiding Y X).hom = 𝟙 (⟨X.deg + Y.deg⟩ : Line) := by
  refine Line.scalar_injective ?_
  change koszulSign (X.deg * Y.deg) * koszulSign (Y.deg * X.deg) = 1
  rw [mul_comm Y.deg, koszulSign_mul_self]

/-- The graded lines as a differential graded symmetric monoidal category: `ℚ[m] ⊗ ℚ[n]` is
`ℚ[m + n]`, the associativity isomorphisms are the scalar one, and the symmetry of `ℚ[m]` and
`ℚ[n]` is the sign `(-1) ^ (m n)`. -/
instance : DGSymmetricMonoidalCategory ℚ Line where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  tensorHom {X X' Y Y'} := lineTensorHom X X' Y Y'
  tensorHom_mem := lineTensorHom_mem
  d_tensorHom {_ _ _ _ p f} g _ := line_d_tensorHom p f g
  tensorHom_id := lineTensorHom_id
  tensorHom_comp := lineTensorHom_comp
  associator := lineAssociator
  associator_mem _ _ _ := ⟨mem_lineDeg_zero _ (by ring), rfl⟩
  associator_naturality := lineAssociator_naturality
  braiding := lineBraiding
  braiding_mem _ _ := ⟨mem_lineDeg_zero _ (by ring), rfl⟩
  braiding_naturality := lineBraiding_naturality
  pentagon := line_pentagon
  hexagon := line_hexagon
  symmetry := line_symmetry

/-- The graded lines form a differential graded category in which a morphism `ℚ[m] ⟶ ℚ[n]` has
degree `n - m` and the differential is zero. -/
theorem exists_chainDG_line :
    ∃ S : ChainDGCategory ℚ Line,
      (∀ (X Y : Line) (k : ℤ) (f : X ⟶ Y),
        f ∈ S.homDeg X Y k ↔ k = Y.deg - X.deg ∨ f = 0) ∧
        ∀ (X Y : Line) (f : X ⟶ Y), S.d X Y f = 0 :=
  ⟨{  homDeg := lineDeg
      decomposition := lineDecomposition
      d _ _ := 0
      d_mem _ := Submodule.zero_mem _
      d_d _ := rfl
      id_mem := lineDeg_id
      comp_mem := lineDeg_comp
      d_comp {_ _ _ q} f g _ := line_zero_comp q f g },
    fun _ _ _ f => ⟨lineDeg_cases, fun h => h.elim (fun hk => hk ▸ mem_lineDeg_self f)
      fun hf => hf ▸ Submodule.zero_mem _⟩,
    fun _ _ _ => rfl⟩

/-- The graded lines form a differential graded symmetric monoidal category with
`ℚ[m] ⊗ ℚ[n] = ℚ[m + n]`, the tensor product `(f ⊗ g) (x ⊗ y) = (-1) ^ (|g| |x|) f x ⊗ g y` of
morphisms, the associativity isomorphisms one and the symmetry `(-1) ^ (m n)`. -/
theorem exists_dgsm_line :
    ∃ S : DGSymmetricMonoidalCategory ℚ Line,
      (∀ X Y : Line, (S.tensorObj X Y).deg = X.deg + Y.deg) ∧
        (∀ {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y'), Line.scalar (S.tensorHom f g) =
          koszulSign ((Y'.deg - Y.deg) * X.deg) * (Line.scalar f * Line.scalar g)) ∧
          (∀ X Y Z : Line, Line.scalar (S.associator X Y Z).hom = 1) ∧
            ∀ X Y : Line, Line.scalar (S.braiding X Y).hom = koszulSign (X.deg * Y.deg) :=
  ⟨{  tensorObj X Y := ⟨X.deg + Y.deg⟩
      tensorHom {X X' Y Y'} := lineTensorHom X X' Y Y'
      tensorHom_mem := lineTensorHom_mem
      d_tensorHom {_ _ _ _ p f} g _ := line_d_tensorHom p f g
      tensorHom_id := lineTensorHom_id
      tensorHom_comp := lineTensorHom_comp
      associator := lineAssociator
      associator_mem _ _ _ := ⟨mem_lineDeg_zero _ (by ring), rfl⟩
      associator_naturality := lineAssociator_naturality
      braiding := lineBraiding
      braiding_mem _ _ := ⟨mem_lineDeg_zero _ (by ring), rfl⟩
      braiding_naturality := lineBraiding_naturality
      pentagon := line_pentagon
      hexagon := line_hexagon
      symmetry := line_symmetry },
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A morphism `ℚ[m] ⟶ ℚ[n]` of graded lines is closed of degree zero exactly when `m = n` or it
is zero. -/
theorem line_closedDegZero_iff {X Y : Line} (f : X ⟶ Y) :
    closedDegZero Line f ↔ X.deg = Y.deg ∨ f = 0 := by
  constructor
  · rintro ⟨h, -⟩
    rcases lineDeg_cases h with h0 | h0
    · exact Or.inl (by omega)
    · exact Or.inr h0
  · rintro (h | rfl)
    · exact ⟨mem_lineDeg_zero f h.symm, rfl⟩
    · exact closedDegZero_zero X Y

/-- Any two graded lines are isomorphic in the category of all morphisms, by a morphism of
degree `n - m`. -/
theorem line_nonempty_iso (X Y : Line) : Nonempty (X ≅ Y) :=
  ⟨⟨Line.hom 1, Line.hom 1, mul_one (1 : ℚ), mul_one (1 : ℚ)⟩⟩

/-- In `Z⁰` two graded lines are isomorphic only when they sit in the same degree. -/
theorem line_zeroCycle_nonempty_iso_iff (X Y : ZeroCycleCategory Line) :
    Nonempty (X ≅ Y) ↔ X.obj.deg = Y.obj.deg := by
  constructor
  · rintro ⟨e⟩
    rcases (line_closedDegZero_iff e.hom.hom).1 e.hom.property with h | h
    · exact h
    · have h1 : Line.scalar e.hom.hom * Line.scalar e.inv.hom = 1 :=
        congrArg (fun m : X ⟶ X => Line.scalar m.hom) e.hom_inv_id
      have h0 : Line.scalar e.hom.hom = 0 := h
      rw [h0, zero_mul] at h1
      exact absurd h1 zero_ne_one
  · intro h
    exact ⟨⟨⟨Line.hom 1, (line_closedDegZero_iff _).2 (Or.inl h)⟩,
      ⟨Line.hom 1, (line_closedDegZero_iff _).2 (Or.inl h.symm)⟩,
      WideSubcategory.hom_ext _ (mul_one (1 : ℚ)), WideSubcategory.hom_ext _ (mul_one (1 : ℚ))⟩⟩

/-- The differential of the graded lines is zero, so a closed morphism of degree zero is a
quasi-isomorphism exactly when it is not zero. -/
theorem line_quasiIso_iff {X Y : ZeroCycleCategory Line} (f : X ⟶ Y) :
    quasiIso Line f ↔ Line.scalar f.hom ≠ 0 := by
  rw [quasiIso_iff_exists]
  constructor
  · rintro ⟨g, ⟨h, -, e⟩, -⟩ h0
    have e' : (0 : ℚ) = Line.scalar f.hom * Line.scalar g.hom - 1 := e
    rw [h0, zero_mul] at e'
    norm_num at e'
  · intro h0
    have hdeg : X.obj.deg = Y.obj.deg :=
      ((line_closedDegZero_iff f.hom).1 f.property).resolve_right h0
    refine ⟨⟨Line.hom (Line.scalar f.hom)⁻¹, (line_closedDegZero_iff _).2 (Or.inl hdeg.symm)⟩,
      ⟨0, Submodule.zero_mem _, ?_⟩, ⟨0, Submodule.zero_mem _, ?_⟩⟩
    · change (0 : ℚ) = Line.scalar f.hom * (Line.scalar f.hom)⁻¹ - 1
      rw [mul_inv_cancel₀ h0, sub_self]
    · change (0 : ℚ) = (Line.scalar f.hom)⁻¹ * Line.scalar f.hom - 1
      rw [inv_mul_cancel₀ h0, sub_self]

/-- The differential of the graded lines is zero, so their quasi-isomorphisms are the
isomorphisms of `Z⁰`. -/
theorem line_quasiIso_iff_isIso {X Y : ZeroCycleCategory Line} (f : X ⟶ Y) :
    quasiIso Line f ↔ IsIso f := by
  constructor
  · intro hq
    have h0 := (line_quasiIso_iff f).1 hq
    have hdeg : X.obj.deg = Y.obj.deg :=
      ((line_closedDegZero_iff f.hom).1 f.property).resolve_right h0
    exact ⟨⟨Line.hom (Line.scalar f.hom)⁻¹, (line_closedDegZero_iff _).2 (Or.inl hdeg.symm)⟩,
      WideSubcategory.hom_ext _ (mul_inv_cancel₀ h0),
      WideSubcategory.hom_ext _ (inv_mul_cancel₀ h0)⟩
  · intro h
    exact quasiIso_of_isIso f

/-- The tensor product of the graded lines `ℚ[m]` and `ℚ[n]` is `ℚ[m + n]`. -/
theorem line_tensorObj_deg (X Y : Line) : (tensorObj X Y).deg = X.deg + Y.deg :=
  rfl

/-- The tensor product of two morphisms of graded lines carries the Koszul sign
`(-1) ^ (|g| |x|)`. -/
theorem line_scalar_tensorHom {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y') :
    Line.scalar (tensorHom f g) =
      koszulSign ((Y'.deg - Y.deg) * X.deg) * (Line.scalar f * Line.scalar g) :=
  rfl

/-- The graded line `ℚ[0]` is a unit of the tensor product of the graded lines: tensoring with it
on either side changes neither a line nor the scalar of a morphism. -/
theorem line_tensor_unit {X Y : Line} (f : X ⟶ Y) :
    (tensorObj (⟨0⟩ : Line) X = X ∧ tensorObj X (⟨0⟩ : Line) = X) ∧
      Line.scalar (tensorHom (𝟙 (⟨0⟩ : Line)) f) = Line.scalar f ∧
        Line.scalar (tensorHom f (𝟙 (⟨0⟩ : Line))) = Line.scalar f := by
  refine ⟨⟨congrArg Line.mk (zero_add X.deg), congrArg Line.mk (add_zero X.deg)⟩, ?_, ?_⟩
  · rw [line_scalar_tensorHom, Line.scalar_id, one_mul, koszulSign_of_eq_zero (mul_zero _), one_mul]
  · rw [line_scalar_tensorHom, Line.scalar_id, mul_one, koszulSign_of_eq_zero (by norm_num),
      one_mul]

/-- The symmetry of the graded lines `ℚ[m]` and `ℚ[n]` is the sign `(-1) ^ (m n)`; on two lines
of degree one it is `-1`, and it is `1` when one of the two degrees is zero. -/
theorem line_scalar_braiding (X Y : Line) :
    Line.scalar (braiding X Y).hom = koszulSign (X.deg * Y.deg) ∧
      Line.scalar (braiding (⟨1⟩ : Line) ⟨1⟩).hom = -1 ∧
        Line.scalar (braiding (⟨0⟩ : Line) Y).hom = 1 :=
  ⟨rfl, (congrArg koszulSign (mul_one (1 : ℤ))).trans koszulSign_one,
    koszulSign_of_eq_zero (zero_mul Y.deg)⟩

/-- The interchange law with its sign: for the morphisms `f, g' : ℚ[0] ⟶ ℚ[1]` of degree one
with scalar one, `(f ⊗ 1) ≫ (1 ⊗ g') = -(f ≫ 1) ⊗ (1 ≫ g')`, and both sides are not zero. -/
theorem line_tensorHom_comp_odd :
    Line.scalar (tensorHom (Line.hom 1 : (⟨0⟩ : Line) ⟶ ⟨1⟩) (𝟙 (⟨0⟩ : Line)) ≫
        tensorHom (𝟙 (⟨1⟩ : Line)) (Line.hom 1 : (⟨0⟩ : Line) ⟶ ⟨1⟩)) = -1 ∧
      Line.scalar (tensorHom ((Line.hom 1 : (⟨0⟩ : Line) ⟶ ⟨1⟩) ≫ 𝟙 (⟨1⟩ : Line))
        (𝟙 (⟨0⟩ : Line) ≫ (Line.hom 1 : (⟨0⟩ : Line) ⟶ ⟨1⟩))) = 1 := by
  constructor
  · rw [Line.scalar_comp, line_scalar_tensorHom, line_scalar_tensorHom, Line.scalar_id,
      Line.scalar_id, Line.scalar_hom, koszulSign_of_eq_zero (by norm_num),
      koszulSign_congr 0 (show ((1 : ℤ) - 0) * 1 = 1 + 2 * 0 by norm_num), koszulSign_one]
    norm_num
  · rw [line_scalar_tensorHom, Line.scalar_comp, Line.scalar_comp, Line.scalar_id,
      Line.scalar_id, Line.scalar_hom, koszulSign_of_eq_zero (by norm_num)]
    norm_num

/-- No differential graded symmetric monoidal structure on the graded lines has the unsigned
product of scalars as its tensor product of morphisms: the interchange law of two morphisms of
degree one asks for the sign `-1`. -/
theorem not_exists_dgsm_line_unsigned :
    ¬ ∃ S : DGSymmetricMonoidalCategory ℚ Line, ∀ {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y'),
      Line.scalar (S.tensorHom f g) = Line.scalar f * Line.scalar g := by
  rintro ⟨S, hS⟩
  have hf : (Line.hom 1 : (⟨0⟩ : Line) ⟶ ⟨1⟩) ∈ homDeg (⟨0⟩ : Line) ⟨1⟩ 1 :=
    fun h => absurd (by norm_num) h
  have key := congrArg Line.scalar (S.tensorHom_comp (𝟙 (⟨1⟩ : Line)) (𝟙 (⟨0⟩ : Line)) hf hf)
  rw [Line.scalar_comp, Line.scalar_units_smul, hS, hS, hS, Line.scalar_comp, Line.scalar_comp,
    Line.scalar_id, Line.scalar_id, Line.scalar_hom] at key
  simp only [mul_one, koszulSign_one] at key
  norm_num at key

/-- No differential graded symmetric monoidal structure on the graded lines with the signed
tensor product of morphisms has the unsigned symmetry: naturality for two morphisms of degree one
asks for the sign `-1`. -/
theorem not_exists_dgsm_line_braiding_one :
    ¬ ∃ S : DGSymmetricMonoidalCategory ℚ Line,
      (∀ {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y'), Line.scalar (S.tensorHom f g) =
        koszulSign ((Y'.deg - Y.deg) * X.deg) * (Line.scalar f * Line.scalar g)) ∧
        ∀ X Y : Line, Line.scalar (S.braiding X Y).hom = 1 := by
  rintro ⟨S, hT, hB⟩
  have hf : (Line.hom 1 : (⟨0⟩ : Line) ⟶ ⟨1⟩) ∈ homDeg (⟨0⟩ : Line) ⟨1⟩ 1 :=
    fun h => absurd (by norm_num) h
  have key := congrArg Line.scalar (S.braiding_naturality hf hf)
  rw [Line.scalar_comp, Line.scalar_units_smul, Line.scalar_comp, hT, hB, hB,
    Line.scalar_hom] at key
  simp only [mul_one, mul_zero, koszulSign_zero, koszulSign_one] at key
  norm_num at key

/-- No differential graded symmetric monoidal structure on the graded lines with the signed
tensor product of morphisms has the scalar `-1` as each of its associativity isomorphisms: the
pentagon asks for `(-1) ^ 3 = (-1) ^ 2`. -/
theorem not_exists_dgsm_line_associator_neg_one :
    ¬ ∃ S : DGSymmetricMonoidalCategory ℚ Line,
      (∀ {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y'), Line.scalar (S.tensorHom f g) =
        koszulSign ((Y'.deg - Y.deg) * X.deg) * (Line.scalar f * Line.scalar g)) ∧
        ∀ X Y Z : Line, Line.scalar (S.associator X Y Z).hom = -1 := by
  rintro ⟨S, hT, hA⟩
  have key := congrArg Line.scalar (S.pentagon ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩)
  simp only [Line.scalar_comp, hT, hA, Line.scalar_id, sub_self, zero_mul, mul_zero,
    koszulSign_zero] at key
  norm_num at key

/-- No differential graded symmetric monoidal structure on the graded lines with the signed
tensor product of morphisms and the associativity isomorphisms one has the symmetry
`-(-1) ^ (m n)`: by the hexagon the symmetry of `X` with `Y ⊗ Z` is the product of those of `X`
with `Y` and with `Z`. -/
theorem not_exists_dgsm_line_braiding_neg :
    ¬ ∃ S : DGSymmetricMonoidalCategory ℚ Line,
      (∀ {X X' Y Y' : Line} (f : X ⟶ X') (g : Y ⟶ Y'), Line.scalar (S.tensorHom f g) =
        koszulSign ((Y'.deg - Y.deg) * X.deg) * (Line.scalar f * Line.scalar g)) ∧
        (∀ X Y Z : Line, Line.scalar (S.associator X Y Z).hom = 1) ∧
          ∀ X Y : Line, Line.scalar (S.braiding X Y).hom = -koszulSign (X.deg * Y.deg) := by
  rintro ⟨S, hT, hA, hB⟩
  have key := congrArg Line.scalar (S.hexagon ⟨0⟩ ⟨0⟩ ⟨0⟩)
  simp only [Line.scalar_comp, hT, hA, hB, Line.scalar_id, sub_self, zero_mul, mul_zero,
    koszulSign_zero] at key
  norm_num at key

end GradedLine

section Scalars

/-- The scalar of a morphism of the category with one object and endomorphisms `ℚ`. -/
def scalarVal {X Y : SingleObj ℚ} (f : X ⟶ Y) : ℚ := f

/-- The rational numbers as a linear category with one object. -/
local instance : Linear ℚ (SingleObj ℚ) where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := mul_smul_comm r (scalarVal g) (scalarVal f)
  comp_smul _ _ _ f r g := smul_mul_assoc r (scalarVal g) (scalarVal f)

/-- The rational numbers, all of degree zero. -/
def scalarDeg (n : ℤ) : Submodule ℚ ℚ where
  carrier := {x | n ≠ 0 → x = 0}
  add_mem' hx hy h := by rw [hx h, hy h, add_zero]
  zero_mem' _ := rfl
  smul_mem' r _ hx h := by rw [hx h, smul_zero]

/-- The rational numbers are the direct sum of their parts. -/
@[instance_reducible]
def scalarDecomposition : DirectSum.Decomposition scalarDeg :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun n => ↥(scalarDeg n)) 0).comp
      (AddMonoidHom.mk' (fun x => ⟨x, fun h => absurd rfl h⟩) fun _ _ => rfl))
    (AddMonoidHom.ext fun x => by simp)
    (DirectSum.addHom_ext fun n y => by
      obtain ⟨y, hy⟩ := y
      rcases eq_or_ne n 0 with rfl | h
      · simp
      · have e : (⟨y, hy⟩ : scalarDeg n) = 0 := Subtype.ext (hy h)
        rw [e, map_zero, map_zero]
        rfl)

/-- The product of two scalars of degrees `p` and `q` has degree `p + q`. -/
theorem scalarDeg_mul {p q : ℤ} {x y : ℚ} (hx : x ∈ scalarDeg p) (hy : y ∈ scalarDeg q) :
    y * x ∈ scalarDeg (p + q) := fun h => by
  by_cases hp : p = 0
  · rw [hy (by omega), zero_mul]
  · rw [hx hp, mul_zero]

/-- The rational numbers in degree zero, as a differential graded category with one object. -/
instance : ChainDGCategory ℚ (SingleObj ℚ) where
  homDeg _ _ := scalarDeg
  decomposition _ _ := scalarDecomposition
  d _ _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  id_mem _ := fun h => absurd rfl h
  comp_mem hf hg := scalarDeg_mul hf hg
  d_comp {_ _ _ q} f g _ := by
    change (0 : ℚ) = 0 * scalarVal f + q.negOnePow • (scalarVal g * 0)
    rw [zero_mul, mul_zero, smul_zero, add_zero]

/-- The pentagon and the hexagon leave no choice on the rational numbers: if the tensor product of
morphisms is the product of scalars, then the associator and the symmetry are `1`. -/
theorem associator_braiding_eq_one (S : DGSymmetricMonoidalCategory ℚ (SingleObj ℚ))
    (hS : ∀ {X X' Y Y' : SingleObj ℚ} (f : X ⟶ X') (g : Y ⟶ Y'),
      scalarVal (S.tensorHom f g) = scalarVal f * scalarVal g) (X Y Z : SingleObj ℚ) :
    scalarVal (S.associator X Y Z).hom = 1 ∧ scalarVal (S.braiding X Y).hom = 1 := by
  have ha : scalarVal (S.associator X Y Z).inv * scalarVal (S.associator X Y Z).hom = 1 :=
    (S.associator X Y Z).hom_inv_id
  have hb : scalarVal (S.braiding X Y).inv * scalarVal (S.braiding X Y).hom = 1 :=
    (S.braiding X Y).hom_inv_id
  have hp : scalarVal (S.tensorHom (𝟙 X) (S.associator X Y Z).hom) *
      scalarVal (S.associator X Y Z).hom * scalarVal (S.tensorHom (S.associator X Y Z).hom (𝟙 X)) =
        scalarVal (S.associator X Y Z).hom * scalarVal (S.associator X Y Z).hom :=
    S.pentagon X Y Z X
  have hh : scalarVal (S.associator X Y Z).hom * scalarVal (S.braiding X Y).hom *
      scalarVal (S.associator X Y Z).hom = scalarVal (S.tensorHom (𝟙 X) (S.braiding X Y).hom) *
        scalarVal (S.associator X Y Z).hom * scalarVal (S.tensorHom (S.braiding X Y).hom (𝟙 X)) :=
    S.hexagon X Y Z
  rw [hS, hS, show scalarVal (𝟙 X) = 1 from rfl, one_mul, mul_one] at hp hh
  have h1 : scalarVal (S.associator X Y Z).hom = 1 :=
    mul_left_cancel₀ (mul_ne_zero (right_ne_zero_of_mul_eq_one ha) (right_ne_zero_of_mul_eq_one ha))
      (hp.trans (mul_one _).symm)
  rw [h1, one_mul, mul_one] at hh
  exact ⟨h1, mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hb) (hh.symm.trans (mul_one _).symm)⟩

end Scalars

end CategoryTheory.LinearDGSanity
