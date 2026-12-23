/-
Differential graded algebras as monoids in cochain complexes.
-/
import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Differential graded algebras and monoids in cochain complexes

With the grading reversed, the complex of a dg algebra is a monoid in Mathlib's monoidal category of
cochain complexes of modules, and this gives an equivalence of categories.

## Main definitions

* `DGAlgCat.CochainMonoid.toMon`: the functor from dg algebras to monoids in cochain complexes.
* `DGAlgCat.CochainMonoid.ofMon`: the dg algebra of a monoid in cochain complexes.

## Main results

* `DGAlgCat.exists_equivalence_mon`: dg algebras are the monoids in cochain complexes.
* `DGAlgCat.exists_equiv_monHom`: their morphisms are the maps of the monoids.
-/

open CategoryTheory Limits MonoidalCategory DirectSum
open scoped TensorProduct

universe u

noncomputable section

namespace DGAlgCat.CochainMonoid

variable {R : Type u} [CommRing R]

section Complexes

variable {X Y : CochainComplex (ModuleCat.{u} R) ℤ}

/-- The product of two homogeneous elements under a chain map out of the tensor square. -/
def degreeMul (μ : X ⊗ X ⟶ Y) {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q) : Y.X n :=
  (μ.f n).hom ((HomologicalComplex.ιTensorObj X X p q n h).hom (x ⊗ₜ y))

/-- Chain maps out of the tensor square are equal if their products are. -/
theorem hom_ext_degreeMul {f g : X ⊗ X ⟶ Y}
    (H : ∀ {p q n : ℤ} (h : p + q = n) x y, degreeMul f h x y = degreeMul g h x y) : f = g := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  exact fun x y => H h x y

/-- Products after a tensor square of chain maps. -/
theorem degreeMul_tensorHom {X' : CochainComplex (ModuleCat.{u} R) ℤ} (a : X' ⟶ X) (μ : X ⊗ X ⟶ Y)
    {p q n : ℤ} (h : p + q = n) (x : X'.X p) (y : X'.X q) :
    degreeMul ((a ⊗ₘ a) ≫ μ) h x y = degreeMul μ h (a.f p x) (a.f q y) :=
  congr((μ.f n).hom (ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorMap a a
    (curriedTensor (ModuleCat.{u} R)) (.up ℤ) p q n h) (x ⊗ₜ y)))

/-- The differential of the tensor square on one summand. -/
theorem ι_tensor_d {p q n : ℤ} (h : p + q = n) :
    HomologicalComplex.ιTensorObj X X p q n h ≫ (X ⊗ X).d n (n + 1) =
      (X.d p (p + 1) ▷ X.X q) ≫
          HomologicalComplex.ιTensorObj X X (p + 1) q (n + 1) (by omega) +
        (p.negOnePow : ℤ) • (X.X p ◁ X.d q (q + 1)) ≫
          HomologicalComplex.ιTensorObj X X p (q + 1) (n + 1) (by omega) := by
  refine (congrArg (_ ≫ ·) (HomologicalComplex.mapBifunctor.d_eq X X (curriedTensor _)
    (.up ℤ) n (n + 1))).trans ?_
  rw [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
      _ _ (show p + 1 + q = n + 1 by omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _
      (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ (show p + (q + 1) = n + 1 by omega)]
  congr 1
  exact one_smul _ _

/-- A chain map out of the tensor square satisfies the Leibniz rule. -/
theorem degreeMul_leibniz (μ : X ⊗ X ⟶ X) {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q) :
    (X.d n (n + 1)).hom (degreeMul μ h x y) =
      degreeMul μ (show p + 1 + q = n + 1 by omega) ((X.d p (p + 1)).hom x) y +
        (p.negOnePow : ℤ) •
          degreeMul μ (show p + (q + 1) = n + 1 by omega) x ((X.d q (q + 1)).hom y) := by
  have e := congr(ModuleCat.Hom.hom ($(μ.comm n (n + 1)))
    ((HomologicalComplex.ιTensorObj X X p q n h).hom (x ⊗ₜ y)))
  refine e.trans ?_
  have e2 := congr((μ.f (n + 1)).hom (ModuleCat.Hom.hom $(ι_tensor_d (X := X) h) (x ⊗ₜ y)))
  refine e2.trans ?_
  rw [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_zsmul]
  rfl

/-- The chain map of bilinear products that satisfy the Leibniz rule. -/
def mulHom (φ : ∀ {p q n : ℤ}, p + q = n → X.X p →ₗ[R] X.X q →ₗ[R] X.X n)
    (hφ : ∀ {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q),
      (X.d n (n + 1)).hom (φ h x y) =
        φ (show p + 1 + q = n + 1 by omega) ((X.d p (p + 1)).hom x) y +
          (p.negOnePow : ℤ) •
            φ (show p + (q + 1) = n + 1 by omega) x ((X.d q (q + 1)).hom y)) : X ⊗ X ⟶ X where
  f n := HomologicalComplex.mapBifunctorDesc fun p q (h : p + q = n) =>
    ModuleCat.ofHom (TensorProduct.lift (φ h))
  comm' n m hnm := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    obtain rfl : n + 1 = m := hnm
    rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [show HomologicalComplex.ιMapBifunctor X X (curriedTensor _) (.up ℤ) p q n h ≫
      (X ⊗ X).d n (n + 1) = _ from ι_tensor_d (X := X) h]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    refine (hφ h x y).trans ?_
    have key : ∀ {p q m : ℤ} (h : p + q = m) (x : X.X p) (y : X.X q),
        (HomologicalComplex.mapBifunctorDesc (A := X.X m) fun p q (h : p + q = m) =>
            ModuleCat.ofHom (TensorProduct.lift (φ h))).hom
          ((HomologicalComplex.ιTensorObj X X p q m h).hom (x ⊗ₜ y)) = φ h x y := fun h x y => by
      exact congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc
        (K₁ := X) (K₂ := X) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ)
        (fun p q h => ModuleCat.ofHom (TensorProduct.lift (φ h)))
        _ _ h) (x ⊗ₜ[R] y))
    simp only [Preadditive.add_comp, Preadditive.zsmul_comp, ModuleCat.hom_add,
      ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
    congr 1
    · exact (key _ _ _).symm
    · congr 1
      exact (key _ _ _).symm

/-- The products of the chain map of bilinear products. -/
theorem degreeMul_mulHom (φ : ∀ {p q n : ℤ}, p + q = n → X.X p →ₗ[R] X.X q →ₗ[R] X.X n) (hφ)
    {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q) :
    degreeMul (mulHom φ hφ) h x y = φ h x y :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc (K₁ := X) (K₂ := X)
    (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ)
    (fun _ _ h => ModuleCat.ofHom (TensorProduct.lift (φ h))) _ _ h) (x ⊗ₜ[R] y))

/-- Associativity on homogeneous elements. -/
theorem mul_assoc_iff (μ : X ⊗ X ⟶ X) :
    (μ ▷ X) ≫ μ = (α_ X X X).hom ≫ (X ◁ μ) ≫ μ ↔
      ∀ {p q r n : ℤ} (h : p + q + r = n) (h' : p + (q + r) = n) (x : X.X p) (y : X.X q)
        (z : X.X r), degreeMul μ h (degreeMul μ rfl x y) z =
          degreeMul μ h' x (degreeMul μ rfl y z) := by
  have hl : ∀ {p q r n : ℤ} (h : p + q + r = n),
      HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
          (curriedTensor (ModuleCat R)) X X X (.up ℤ) (.up ℤ) p q r n h ≫ (μ ▷ X).f n =
        ((HomologicalComplex.ιTensorObj X X p q (p + q) rfl ≫ μ.f (p + q)) ▷ X.X r) ≫
          HomologicalComplex.ιTensorObj X X (p + q) r n h := fun {p q r n} h => by
    rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h,
      Category.assoc, MonoidalCategory.comp_whiskerRight, Category.assoc]
    congr 1
    refine (HomologicalComplex.ι_mapBifunctorMap μ (𝟙 X) (curriedTensor _) (.up ℤ)
      (p + q) r n h).trans ?_
    simp
  have hr : ∀ {p q r n : ℤ} (h : (ComplexShape.up ℤ).r (.up ℤ) (.up ℤ)
      (.up ℤ) (.up ℤ) (p, q, r) = n) (h' : p + (q + r) = n),
      HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
          (curriedTensor (ModuleCat R)) X X X (.up ℤ) (.up ℤ) p q r n h ≫
            (α_ X X X).hom.f n ≫ (X ◁ μ).f n =
        (α_ (X.X p) (X.X q) (X.X r)).hom ≫
          (X.X p ◁ (HomologicalComplex.ιTensorObj X X q r (q + r) rfl ≫ μ.f (q + r))) ≫
            HomologicalComplex.ιTensorObj X X p (q + r) n h' := fun {p q r n} h h' => by
    rw [show (α_ X X X).hom.f n = (HomologicalComplex.mapBifunctorAssociatorX
      (curriedAssociatorNatIso (ModuleCat.{u} R)) X X X (.up ℤ) (.up ℤ) (.up ℤ) n).hom from rfl,
      HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
    congr 1
    rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ (ComplexShape.up ℤ) _ _ p q r (q + r) n
      rfl h', MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    congr 1
    refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) μ (curriedTensor _) (.up ℤ)
      p (q + r) n h').trans ?_
    simp
  constructor
  · intro e p q r n h h' x y z
    have e' := congrArg (fun φ => HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
      (curriedTensor (ModuleCat R)) X X X (.up ℤ) (.up ℤ) p q r n h ≫
        HomologicalComplex.Hom.f φ n) e
    simp only [HomologicalComplex.comp_f] at e'
    rw [← Category.assoc, hl h, ← Category.assoc ((α_ X X X).hom.f n),
      ← Category.assoc _ ((α_ X X X).hom.f n ≫ (X ◁ μ).f n), hr h h'] at e'
    exact congr(ModuleCat.Hom.hom $e' ((x ⊗ₜ y) ⊗ₜ z))
  · intro H
    ext n : 1
    apply HomologicalComplex.mapBifunctor₁₂.hom_ext
    intro p q r h
    have hqr : p + (q + r) = n := (add_assoc p q r).symm.trans h
    simp only [HomologicalComplex.comp_f]
    conv_rhs => rw [← Category.assoc ((α_ X X X).hom.f n), ← Category.assoc]
    rw [← Category.assoc, hl h, hr h hqr]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply TensorProduct.ext
    ext x y z
    exact H h hqr x y z

variable (R) in
/-- The ring of scalars as the degree zero of the unit complex. -/
abbrev unitIso : ((𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).X 0) ≅ 𝟙_ (ModuleCat.{u} R) :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} R))

/-- The element that a chain map out of the unit complex takes `1` to. -/
def unitElement (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ X) : X.X 0 :=
  (η.f 0).hom ((unitIso R).inv.hom (1 : R))

/-- Chain maps out of the unit complex are equal if their elements are. -/
theorem hom_ext_unitElement {f g : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ X}
    (h : unitElement f = unitElement g) : f = g := by
  apply HomologicalComplex.from_single_hom_ext
  rw [← cancel_epi (unitIso R).inv]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact h

/-- The chain map out of the unit complex that takes `1` to a cocycle of degree zero. -/
def unitHom (e : X.X 0) (he : (X.d 0 1).hom e = 0) : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ X :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R (X.X 0) e)) fun j hj => by
      obtain rfl : 0 + 1 = j := hj
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      simpa using he

/-- The element of this chain map. -/
theorem unitElement_unitHom (e : X.X 0) (he : (X.d 0 1).hom e = 0) :
    unitElement (unitHom e he) = e := by
  simp [unitElement, unitHom]
  erw [LinearMap.toSpanSingleton_apply_one]

/-- The left unit law on homogeneous elements. -/
theorem one_mul_iff (μ : X ⊗ X ⟶ X) (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ X) :
    η ▷ X ≫ μ = (λ_ X).hom ↔
      ∀ {n : ℤ} (x : X.X n), degreeMul μ (zero_add n) (unitElement η) x = x := by
  have key : ∀ n : ℤ, ((λ_ X).inv ≫ η ▷ X ≫ μ).f n =
      ((λ_ (X.X n)).inv ≫ ((unitIso R).inv ≫ η.f 0) ▷ X.X n) ≫
        HomologicalComplex.ιTensorObj X X 0 n n (zero_add n) ≫ μ.f n := fun n => by
    have h0 : (λ_ X).inv.f n = (HomologicalComplex.leftUnitor' X).inv n := rfl
    have h1 : HomologicalComplex.ιTensorObj
        (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.up ℤ)) X 0 n n (zero_add n) ≫
          (η ▷ X).f n =
        (η.f 0 ▷ X.X n) ≫ HomologicalComplex.ιTensorObj X X 0 n n (zero_add n) := by
      refine (HomologicalComplex.ι_mapBifunctorMap η (𝟙 X) (curriedTensor _) (.up ℤ)
        0 n n (zero_add n)).trans ?_
      simp
    rw [HomologicalComplex.comp_f, h0, HomologicalComplex.leftUnitor'_inv,
      HomologicalComplex.comp_f]
    simp only [Category.assoc]
    rw [reassoc_of% h1, comp_whiskerRight_assoc]
  rw [← cancel_epi (λ_ X).inv, Iso.inv_hom_id]
  constructor
  · intro h n x
    exact congr(ModuleCat.Hom.hom $((key n).symm.trans
      (congrArg (HomologicalComplex.Hom.f · n) h)) x)
  · intro h
    ext n : 1
    rw [key]
    ext x
    exact h x

/-- The right unit law on homogeneous elements. -/
theorem mul_one_iff (μ : X ⊗ X ⟶ X) (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ X) :
    X ◁ η ≫ μ = (ρ_ X).hom ↔
      ∀ {n : ℤ} (x : X.X n), degreeMul μ (add_zero n) x (unitElement η) = x := by
  have key : ∀ n : ℤ, ((ρ_ X).inv ≫ X ◁ η ≫ μ).f n =
      ((ρ_ (X.X n)).inv ≫ X.X n ◁ ((unitIso R).inv ≫ η.f 0)) ≫
        HomologicalComplex.ιTensorObj X X n 0 n (add_zero n) ≫ μ.f n := fun n => by
    have h0 : (ρ_ X).inv.f n = (HomologicalComplex.rightUnitor' X).inv n := rfl
    have h1 : HomologicalComplex.ιTensorObj X
        (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.up ℤ)) n 0 n (add_zero n) ≫
          (X ◁ η).f n =
        (X.X n ◁ η.f 0) ≫ HomologicalComplex.ιTensorObj X X n 0 n (add_zero n) := by
      refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) η (curriedTensor _) (.up ℤ)
        n 0 n (add_zero n)).trans ?_
      simp
    rw [HomologicalComplex.comp_f, h0, HomologicalComplex.rightUnitor'_inv,
      HomologicalComplex.comp_f]
    simp only [Category.assoc]
    rw [reassoc_of% h1, whiskerLeft_comp_assoc]
  rw [← cancel_epi (ρ_ X).inv, Iso.inv_hom_id]
  constructor
  · intro h n x
    exact congr(ModuleCat.Hom.hom $((key n).symm.trans
      (congrArg (HomologicalComplex.Hom.f · n) h)) x)
  · intro h
    ext n : 1
    rw [key]
    ext x
    exact h x

end Complexes

/-- The cochain complex of a dg algebra: its complex, with the grading reversed. -/
def cochains (A : DGAlgCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R (A.deg (-n))
  d i j := if h : i + 1 = j then ModuleCat.ofHom (A.d.restrict fun x hx => by
    rw [← h, neg_add']
    exact A.d_mem hx) else 0
  shape _ _ h := dif_neg h
  d_comp_d' i j k hij hjk := by
    obtain rfl : i + 1 = j := hij
    obtain rfl : i + 1 + 1 = k := hjk
    rw [dif_pos rfl, dif_pos rfl]
    ext x
    exact A.d_d x

/-- The cochains of one degree, as elements of the algebra. -/
def incl (A : DGAlgCat.{u} R) (n : ℤ) : (cochains A).X n →ₗ[R] A.carrier :=
  (A.deg (-n)).subtype

/-- Cochains are determined by their elements. -/
theorem incl_injective (A : DGAlgCat.{u} R) (n : ℤ) : Function.Injective (incl A n) :=
  Subtype.val_injective

/-- The element of a cochain of degree `n` has degree `-n`. -/
theorem incl_mem (A : DGAlgCat.{u} R) (n : ℤ) (x) : incl A n x ∈ A.deg (-n) := Subtype.prop _

/-- The differential on elements. -/
theorem incl_d (A : DGAlgCat.{u} R) (n : ℤ) (x : (cochains A).X n) :
    incl A (n + 1) (((cochains A).d n (n + 1)).hom x) = A.d (incl A n x) := by
  rw [show (cochains A).d n (n + 1) = _ from dif_pos rfl]
  rfl

/-- The product of two homogeneous elements, of the reversed degrees. -/
def product (A : DGAlgCat.{u} R) {p q n : ℤ} (h : p + q = n) :
    (cochains A).X p →ₗ[R] (cochains A).X q →ₗ[R] (cochains A).X n :=
  LinearMap.mk₂ R (M := A.deg (-p)) (Nₗ := A.deg (-q)) (Pₗ := A.deg (-n)) (fun x y => ⟨x * y, by
      rw [← h, neg_add]
      exact SetLike.GradedMul.mul_mem x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _)

/-- The product on elements. -/
theorem incl_product (A : DGAlgCat.{u} R) {p q n : ℤ} (h : p + q = n) (x : (cochains A).X p)
    (y : (cochains A).X q) : incl A n (product A h x y) = incl A p x * incl A q y := rfl

/-- The multiplication of a dg algebra, as a map of complexes. -/
def mulCochains (A : DGAlgCat.{u} R) : cochains A ⊗ cochains A ⟶ cochains A :=
  mulHom (X := cochains A) (product A) fun {p q n} h x y => incl_injective A _ <| by
    rw [incl_d, incl_product, A.d_mul _ (incl_mem A p x), Int.negOnePow_neg, map_add, map_zsmul,
      incl_product, incl_product, incl_d, incl_d]

/-- The multiplication of cochains on elements. -/
theorem incl_mulCochains (A : DGAlgCat.{u} R) {p q n : ℤ} (h : p + q = n) (x : (cochains A).X p)
    (y : (cochains A).X q) :
    incl A n (degreeMul (mulCochains A) h x y) = incl A p x * incl A q y := by
  rw [mulCochains, degreeMul_mulHom, incl_product]

/-- The unit of a dg algebra, as a cochain. -/
def oneCochain (A : DGAlgCat.{u} R) : (cochains A).X 0 :=
  Subtype.mk (p := (· ∈ A.deg (-0))) 1 (neg_zero (G := ℤ).symm ▸ SetLike.GradedOne.one_mem)

/-- The unit on elements. -/
theorem incl_oneCochain (A : DGAlgCat.{u} R) : incl A 0 (oneCochain A) = 1 := rfl

/-- The unit is a cocycle. -/
theorem d_oneCochain (A : DGAlgCat.{u} R) : ((cochains A).d 0 1).hom (oneCochain A) = 0 := by
  refine incl_injective A (0 + 1) ((incl_d A 0 _).trans ((?_ : A.d 1 = 0).trans (map_zero _).symm))
  simpa using A.d_mul (1 : A.carrier) SetLike.GradedOne.one_mem

/-- The monoid in cochain complexes of a dg algebra. -/
def toMonObj (A : DGAlgCat.{u} R) : Mon (CochainComplex (ModuleCat.{u} R) ℤ) :=
  @Mon.mk _ _ _ (cochains A)
    { one := unitHom (oneCochain A) (d_oneCochain A)
      mul := mulCochains A
      one_mul := (one_mul_iff _ _).2 fun {n} x => incl_injective A n <| by
        rw [incl_mulCochains, unitElement_unitHom, incl_oneCochain, one_mul]
      mul_one := (mul_one_iff _ _).2 fun {n} x => incl_injective A n <| by
        rw [incl_mulCochains, unitElement_unitHom, incl_oneCochain, mul_one]
      mul_assoc := (mul_assoc_iff _).2 fun {p q r n} h h' x y z => incl_injective A n <| by
        rw [incl_mulCochains, incl_mulCochains, incl_mulCochains, incl_mulCochains, mul_assoc] }

/-- A map of dg algebras, on cochains. -/
def mapCochains {A B : DGAlgCat.{u} R} (f : A ⟶ B) : cochains A ⟶ cochains B where
  f n := ModuleCat.ofHom (f.toAlgHom.toLinearMap.restrict fun _ h => f.map_mem h)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext x
    refine incl_injective B _ ((incl_d B i _).trans (Eq.trans ?_
      (congrArg f.toAlgHom (incl_d A i x).symm)))
    exact (f.map_d _).symm

/-- The unit of the monoid on elements. -/
theorem incl_unitElement_one (A : DGAlgCat.{u} R) :
    incl A 0 (unitElement (X := cochains A) (toMonObj A).mon.one) = 1 :=
  congrArg (incl A 0) (unitElement_unitHom (oneCochain A) (d_oneCochain A))

/-- The functor from dg algebras to monoids in cochain complexes. -/
def toMon (R : Type u) [CommRing R] :
    DGAlgCat.{u} R ⥤ Mon (CochainComplex (ModuleCat.{u} R) ℤ) where
  obj := toMonObj
  map {A B} f := @Mon.Hom.mk _ _ _ (toMonObj A) (toMonObj B) (mapCochains f)
    { one_hom := hom_ext_unitElement <| incl_injective B 0 <|
        (congrArg f.toAlgHom (incl_unitElement_one A)).trans
          ((map_one _).trans (incl_unitElement_one B).symm)
      mul_hom := hom_ext_degreeMul fun {p q n} h x y => incl_injective B n <| by
        refine (congrArg f.toAlgHom (incl_mulCochains A h x y)).trans ((map_mul _ _ _).trans ?_)
        exact ((congrArg (incl B n)
          (degreeMul_tensorHom (mapCochains f) (mulCochains B) h x y)).trans
            (incl_mulCochains B h _ _)).symm }

/-- An additive property of the elements of a dg algebra needs a check on cochains only. -/
theorem induction_incl (A : DGAlgCat.{u} R) {P : A.carrier → Prop}
    (h : ∀ n x, P (incl A n x)) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (a : A.carrier) :
    P a := by
  refine Submodule.iSup_induction A.deg (motive := P)
    ((DirectSum.Decomposition.isInternal A.deg).submodule_iSup_eq_top ▸ Submodule.mem_top (x := a))
    (fun n a ha => ?_) zero add
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, (neg_neg n).symm⟩
  exact h m ⟨a, ha⟩

instance : (toMon R).Faithful where
  map_injective {A B} f g h := Hom.ext <| AlgHom.ext <|
    induction_incl A (fun n x => congr(incl B n (($(congrArg Mon.Hom.hom h)).f n x))) (by simp)
      fun a b ha hb => by simp [ha, hb]

/-- The linear map with given values on cochains. -/
theorem exists_linearMap {A B : DGAlgCat.{u} R} (φ : cochains A ⟶ cochains B) :
    ∃ L : A.carrier →ₗ[R] B.carrier, ∀ n x, L (incl A n x) = incl B n (φ.f n x) := by
  refine ⟨DirectSum.toModule R ℤ _ (fun n => incl B (-n) ∘ₗ (φ.f (-n)).hom ∘ₗ
    Submodule.inclusion (le_of_eq (congrArg A.deg (neg_neg n).symm))) ∘ₗ
      (DirectSum.decomposeLinearEquiv A.deg).toLinearMap, fun n x => ?_⟩
  have key : ∀ {m : ℤ} (_ : m = n) (y : (cochains A).X m), incl A m y = incl A n x →
      incl B m (φ.f m y) = incl B n (φ.f n x) := by
    rintro m rfl y h
    rw [incl_injective A m h]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem A.deg (incl_mem A n x)]
  refine (DirectSum.toModule_lof R (-n) _).trans (key (neg_neg n) _ rfl)

instance : (toMon R).Full where
  map_surjective {A B} φ := by
    obtain ⟨L, hL⟩ := exists_linearMap (A := A) (B := B) φ.hom
    have hone : L 1 = 1 := by
      rw [← incl_unitElement_one A, hL]
      refine Eq.trans ?_ (incl_unitElement_one B)
      exact congr(incl B 0 (unitElement (X := cochains B) $(φ.isMonHom_hom.one_hom)))
    have hmul : ∀ a b, L (a * b) = L a * L b := by
      refine induction_incl A (fun p x => induction_incl A (fun q y => ?_) (by simp)
          fun b b' h h' => by rw [mul_add, map_add, h, h', map_add, mul_add]) (by simp)
        fun a a' h h' b => by rw [add_mul, map_add, h, h', map_add, add_mul]
      rw [← incl_mulCochains A rfl, hL, hL, hL, ← incl_mulCochains B rfl]
      refine congrArg (incl B _) ?_
      exact (congrArg (fun f => degreeMul (X := cochains A) f rfl x y) φ.isMonHom_hom.mul_hom).trans
        (degreeMul_tensorHom φ.hom (mulCochains B) rfl x y)
    refine ⟨⟨AlgHom.ofLinearMap L hone hmul, fun {n x} h => ?_, fun x => ?_⟩, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, (neg_neg n).symm⟩
      exact (hL m ⟨x, h⟩) ▸ incl_mem B m _
    · refine induction_incl A (P := fun x => L (A.d x) = B.d (L x)) (fun n x => ?_) (by simp)
        (fun a b h h' => by simp [h, h']) x
      rw [← incl_d, hL, hL, ← incl_d]
      exact congr(incl B (n + 1) (ModuleCat.Hom.hom $((φ.hom.comm n (n + 1)).symm) x))
    · apply Mon.Hom.ext
      ext n x
      exact incl_injective B n (hL n x)

section Total

variable (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))

/-- The sum of all cochains of a monoid in cochain complexes. -/
abbrev Total : Type u := ⨁ n : ℤ, M.X.X n

/-- A cochain in the sum. -/
abbrev cochain (n : ℤ) : M.X.X n →ₗ[R] Total M := lof R ℤ (fun n => M.X.X n) n

/-- The bilinear product on the sum. -/
def totalMul : Total M →ₗ[R] Total M →ₗ[R] Total M :=
  toModule R ℤ _ fun p => LinearMap.flip (toModule R ℤ _ fun q => LinearMap.flip
    (((TensorProduct.mk R (M.X.X p) (M.X.X q)).compr₂ ((M.mon.mul.f (p + q)).hom ∘ₗ
      (HomologicalComplex.ιTensorObj M.X M.X p q (p + q) rfl).hom)).compr₂ (cochain M (p + q))))

/-- The product of two cochains in the sum. -/
theorem totalMul_cochain {p q n : ℤ} (h : p + q = n) (x : M.X.X p) (y : M.X.X q) :
    totalMul M (cochain M p x) (cochain M q y) = cochain M n (degreeMul M.mon.mul h x y) := by
  subst h
  simp [totalMul, toModule_lof, degreeMul]

/-- The differential on the sum. -/
def totalD : Total M →ₗ[R] Total M :=
  toModule R ℤ _ fun n => cochain M (n + 1) ∘ₗ (M.X.d n (n + 1)).hom

/-- The differential of a cochain in the sum. -/
theorem totalD_cochain (n : ℤ) (x : M.X.X n) :
    totalD M (cochain M n x) = cochain M (n + 1) ((M.X.d n (n + 1)).hom x) := by
  simp [totalD, toModule_lof]

/-- The ring structure on the sum. -/
abbrev totalRing : Ring (Total M) :=
  { (inferInstance : AddCommGroup (Total M)) with
    mul := fun a b => totalMul M a b
    one := cochain M 0 (unitElement M.mon.one)
    left_distrib := fun a b c => map_add _ _ _
    right_distrib := fun a b c => LinearMap.map_add₂ _ _ _ _
    zero_mul := fun a => LinearMap.map_zero₂ _ _
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => by
      change totalMul M (totalMul M a b) c = totalMul M a (totalMul M b c)
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a a' h h' => simp [h, h']
      | of p x =>
        induction b using DirectSum.induction_on with
        | zero => simp
        | add b b' h h' => simp [h, h']
        | of q y =>
          induction c using DirectSum.induction_on with
          | zero => simp
          | add c c' h h' => simp [h, h']
          | of r z =>
            change totalMul M (totalMul M (cochain M p x) (cochain M q y)) (cochain M r z) =
              totalMul M (cochain M p x) (totalMul M (cochain M q y) (cochain M r z))
            rw [totalMul_cochain M rfl, totalMul_cochain M rfl, totalMul_cochain M rfl,
              totalMul_cochain M (add_assoc p q r).symm]
            exact congrArg _ ((mul_assoc_iff _).1 M.mon.mul_assoc rfl _ x y z)
    one_mul := fun a => by
      change totalMul M (cochain M 0 (unitElement M.mon.one)) a = a
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a a' h h' => rw [map_add, h, h']
      | of n x =>
        refine (totalMul_cochain M (zero_add n) _ x).trans ?_
        exact congrArg _ ((one_mul_iff _ _).1 M.mon.one_mul x)
    mul_one := fun a => by
      change totalMul M a (cochain M 0 (unitElement M.mon.one)) = a
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a a' h h' => rw [map_add, LinearMap.add_apply, h, h']
      | of n x =>
        refine (totalMul_cochain M (add_zero n) x _).trans ?_
        exact congrArg _ ((mul_one_iff _ _).1 M.mon.mul_one x) }

attribute [local instance] totalRing

/-- The product of two cochains in the ring. -/
theorem cochain_mul_cochain {p q n : ℤ} (h : p + q = n) (x : M.X.X p) (y : M.X.X q) :
    cochain M p x * cochain M q y = cochain M n (degreeMul M.mon.mul h x y) :=
  totalMul_cochain M h x y

/-- The algebra structure on the sum. -/
abbrev totalAlgebra : Algebra R (Total M) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (totalMul M) r a b)
    fun r a b => map_smul (totalMul M a) r b

attribute [local instance] totalAlgebra

/-- The grading of the sum: in degree `n` the cochains of degree `-n`. -/
def totalDeg (n : ℤ) : Submodule R (Total M) := LinearMap.range (cochain M (-n))

/-- The degree of a cochain in the sum. -/
theorem cochain_mem {m n : ℤ} (h : m = -n) (x : M.X.X m) : cochain M m x ∈ totalDeg M n := by
  subst h
  exact ⟨x, rfl⟩

instance : SetLike.GradedMonoid (totalDeg M) where
  one_mem := cochain_mem M neg_zero.symm _
  mul_mem := by
    rintro m n _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [cochain_mul_cochain M (neg_add m n).symm]
    exact cochain_mem M rfl _

/-- The sum, split into the cochains of each degree. -/
def totalDecompose : Total M →ₗ[R] ⨁ n, totalDeg M n :=
  toModule R ℤ _ fun m => lof R ℤ (fun n => totalDeg M n) (-m) ∘ₗ
    (cochain M m).codRestrict (totalDeg M (-m)) fun x => cochain_mem M (neg_neg m).symm x

/-- A cochain has one component. -/
theorem totalDecompose_cochain {m n : ℤ} (h : m = -n) (x : M.X.X m) :
    totalDecompose M (cochain M m x) =
      lof R ℤ (fun n => totalDeg M n) n ⟨cochain M m x, cochain_mem M h x⟩ := by
  obtain rfl : n = -m := by omega
  simp only [totalDecompose, toModule_lof]
  rfl

instance : GradedAlgebra (totalDeg M) where
  toDecomposition := .ofAddHom _ (totalDecompose M).toAddMonoidHom
    (DirectSum.addHom_ext fun m x => by
      refine (congrArg (DirectSum.coeAddMonoidHom (totalDeg M))
        (totalDecompose_cochain M (neg_neg m).symm x)).trans ?_
      exact DirectSum.coeAddMonoidHom_of _ _ _)
    (DirectSum.addHom_ext fun n x => by
      obtain ⟨_, y, rfl⟩ := x
      refine (congrArg (totalDecompose M) (DirectSum.coeAddMonoidHom_of (totalDeg M) _ _)).trans ?_
      exact totalDecompose_cochain M rfl y)

/-- The dg algebra of a monoid in cochain complexes. -/
def ofMon : DGAlgCat.{u} R where
  carrier := Total M
  deg := totalDeg M
  d := totalD M
  d_mem := by
    rintro n _ ⟨x, rfl⟩
    rw [totalD_cochain]
    exact cochain_mem M (by omega) _
  d_d a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a a' h h' => simp [h, h']
    | of n x =>
      refine (congrArg (totalD M) (totalD_cochain M n x)).trans ((totalD_cochain M _ _).trans ?_)
      exact (congrArg (cochain M _) congr(ModuleCat.Hom.hom $(M.X.d_comp_d n (n + 1) _) x)).trans
        (map_zero _)
  d_mul := by
    rintro m _ b ⟨x, rfl⟩
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' h h' => rw [mul_add, map_add, h, h', map_add, mul_add, mul_add, smul_add]; abel
    | of n y =>
      change totalD M (cochain M (-m) x * cochain M n y) =
        totalD M (cochain M (-m) x) * cochain M n y +
          (m.negOnePow : ℤ) • (cochain M (-m) x * totalD M (cochain M n y))
      rw [cochain_mul_cochain M rfl, totalD_cochain, totalD_cochain, totalD_cochain,
        cochain_mul_cochain M (show -m + 1 + n = -m + n + 1 by omega),
        cochain_mul_cochain M (show -m + (n + 1) = -m + n + 1 by omega), degreeMul_leibniz,
        map_add, map_zsmul, Int.negOnePow_neg]

/-- The cochains of the dg algebra of a monoid. -/
def cochainEquiv (n : ℤ) : M.X.X n ≃ₗ[R] (cochains (ofMon M)).X n :=
  LinearEquiv.ofBijective (M₂ := totalDeg M (-n))
    ((cochain M n).codRestrict (totalDeg M (-n)) fun x => cochain_mem M (neg_neg n).symm x)
    ⟨fun x y h => DirectSum.of_injective n (congrArg Subtype.val h), by
      have key : ∀ {m : ℤ} (_ : m = n) (x : M.X.X m), ∃ y, cochain M n y = cochain M m x := by
        rintro _ rfl x
        exact ⟨x, rfl⟩
      rintro ⟨_, x, rfl⟩
      exact (key (neg_neg n) x).imp fun _ h => Subtype.ext h⟩

end Total

instance : (toMon R).EssSurj where
  mem_essImage M := by
    refine ⟨ofMon M, ⟨(Mon.mkIso (HomologicalComplex.Hom.isoOfComponents
      (fun n => (cochainEquiv M n).toModuleIso) ?_) ?_ ?_).symm⟩⟩
    · rintro n _ rfl
      ext x
      refine incl_injective (ofMon M) _ ((incl_d (ofMon M) n _).trans ?_)
      exact totalD_cochain M n x
    · refine hom_ext_unitElement (incl_injective (ofMon M) 0 ?_)
      exact (incl_unitElement_one (ofMon M)).symm
    · refine hom_ext_degreeMul fun {p q n} h x y => incl_injective (ofMon M) n ?_
      refine (cochain_mul_cochain M h x y).symm.trans (Eq.symm ?_)
      exact (congrArg (incl (ofMon M) n)
        (degreeMul_tensorHom _ (mulCochains (ofMon M)) h x y)).trans
          (incl_mulCochains (ofMon M) h _ _)

instance : (toMon R).IsEquivalence where

end DGAlgCat.CochainMonoid

namespace DGAlgCat

/-- **Dg algebras are the monoids** in Mathlib's monoidal category of cochain complexes of modules,
with the grading reversed: there is an equivalence of categories under which the cochains of degree
`n` are the elements of degree `-n`, with the same differential and the same products. -/
theorem exists_equivalence_mon (R : Type u) [CommRing R] :
    ∃ (e : DGAlgCat.{u} R ≌ Mon (CochainComplex (ModuleCat.{u} R) ℤ))
      (i : ∀ (A : DGAlgCat.{u} R) (n : ℤ), (e.functor.obj A).X.X n →ₗ[R] A.carrier),
      ∀ A : DGAlgCat.{u} R,
        (∀ n, Function.Injective (i A n) ∧ LinearMap.range (i A n) = A.deg (-n)) ∧
        (∀ n x, i A (n + 1) ((e.functor.obj A).X.d n (n + 1) x) = A.d (i A n x)) ∧
        ∀ p q x y, i A (p + q) ((e.functor.obj A).mon.mul.f (p + q)
          (HomologicalComplex.ιTensorObj (e.functor.obj A).X (e.functor.obj A).X p q (p + q) rfl
            (x ⊗ₜ[R] y))) = i A p x * i A q y :=
  ⟨(CochainMonoid.toMon R).asEquivalence, CochainMonoid.incl, fun A =>
    ⟨fun n => ⟨CochainMonoid.incl_injective A n, Submodule.range_subtype _⟩, CochainMonoid.incl_d A,
      fun _ _ => CochainMonoid.incl_mulCochains A rfl⟩⟩

/-- **The morphisms of dg algebras are the maps of their monoids** in cochain complexes: a morphism
restricts to a map of the monoids, and each map of the monoids is the restriction of one. -/
theorem exists_equiv_monHom {R : Type u} [CommRing R] (A B : DGAlgCat.{u} R) :
    ∃ e : Hom A B ≃ ((CochainMonoid.toMon R).obj A ⟶ (CochainMonoid.toMon R).obj B),
      ∀ f n x, CochainMonoid.incl B n ((e f).hom.f n x) =
        f.toAlgHom (CochainMonoid.incl A n x) :=
  ⟨(Functor.FullyFaithful.ofFullyFaithful (CochainMonoid.toMon R)).homEquiv, fun _ _ _ => rfl⟩

end DGAlgCat
