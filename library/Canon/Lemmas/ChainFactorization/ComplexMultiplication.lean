/-
Associativity and unit laws of a multiplication on a chain complex, read on elements.
-/
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Multiplications on chain complexes, on elements

A chain map `μ : X ⊗ X ⟶ X` is associative once it is associative on homogeneous elements, and a
degree-zero element is a unit once it is one on homogeneous elements.

## Main results

* `ChainFactorization.mul_assoc_of_apply`: associativity from homogeneous elements.
* `ChainFactorization.one_mul_of_apply`, `ChainFactorization.mul_one_of_apply`: the unit laws.
-/

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace ChainFactorization

variable {R : Type u} [CommRing R] {X : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The associator of chain complexes, in one degree. -/
theorem associator_hom_f (X Y Z : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (α_ X Y Z).hom.f n = (HomologicalComplex.mapBifunctorAssociatorX
      (curriedAssociatorNatIso (ModuleCat.{u} R)) X Y Z (.down ℕ) (.down ℕ) (.down ℕ) n).hom :=
  rfl

variable (μ : X ⊗ X ⟶ X)

/-- The product of two homogeneous elements under a multiplication. -/
def degreeMul {p q n : ℕ} (h : p + q = n) (x : X.X p) (y : X.X q) : X.X n :=
  (μ.f n).hom ((HomologicalComplex.ιTensorObj X X p q n h).hom (x ⊗ₜ y))

/-- The inclusion of a triple summand, multiplied on the left pair. -/
theorem ι_whiskerRight {p q r n : ℕ} (h : p + q + r = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
        (curriedTensor (ModuleCat R)) X X X (.down ℕ) (.down ℕ) p q r n h ≫ (μ ▷ X).f n =
      ((HomologicalComplex.ιTensorObj X X p q (p + q) rfl ≫ μ.f (p + q)) ▷ X.X r) ≫
        HomologicalComplex.ιTensorObj X X (p + q) r n h := by
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h,
    Category.assoc, MonoidalCategory.comp_whiskerRight, Category.assoc]
  congr 1
  refine (HomologicalComplex.ι_mapBifunctorMap μ (𝟙 X) (curriedTensor _) (.down ℕ)
    (p + q) r n h).trans ?_
  simp

/-- The inclusion of a triple summand, reassociated and multiplied on the right pair. -/
theorem ι_associator_whiskerLeft {p q r n : ℕ} (h : (ComplexShape.down ℕ).r (.down ℕ) (.down ℕ)
      (.down ℕ) (.down ℕ) (p, q, r) = n) (h' : p + (q + r) = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
        (curriedTensor (ModuleCat R)) X X X (.down ℕ) (.down ℕ) p q r n h ≫
          (α_ X X X).hom.f n ≫ (X ◁ μ).f n =
      (α_ (X.X p) (X.X q) (X.X r)).hom ≫
        (X.X p ◁ (HomologicalComplex.ιTensorObj X X q r (q + r) rfl ≫ μ.f (q + r))) ≫
          HomologicalComplex.ιTensorObj X X p (q + r) n h' := by
  rw [associator_hom_f, HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
  congr 1
  rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ (ComplexShape.down ℕ) _ _ p q r (q + r) n
    rfl h', MonoidalCategory.whiskerLeft_comp]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  congr 1
  refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) μ (curriedTensor _) (.down ℕ)
    p (q + r) n h').trans ?_
  simp

/-- A multiplication that is associative on homogeneous elements is associative. -/
theorem mul_assoc_of_apply
    (H : ∀ {p q r n : ℕ} (h : p + q + r = n) (h' : p + (q + r) = n) (x : X.X p) (y : X.X q)
      (z : X.X r), degreeMul μ h (degreeMul μ rfl x y) z =
        degreeMul μ h' x (degreeMul μ rfl y z)) :
    (μ ▷ X) ≫ μ = (α_ X X X).hom ≫ (X ◁ μ) ≫ μ := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  have hqr : p + (q + r) = n := (add_assoc p q r).symm.trans h
  simp only [HomologicalComplex.comp_f]
  conv_rhs => rw [← Category.assoc ((α_ X X X).hom.f n), ← Category.assoc]
  rw [← Category.assoc, ι_whiskerRight μ h, ι_associator_whiskerLeft μ h hqr]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply TensorProduct.ext
  ext x y z
  exact H h hqr x y z

/-- An associative multiplication is associative on homogeneous elements. -/
theorem degreeMul_assoc (hμ : (μ ▷ X) ≫ μ = (α_ X X X).hom ≫ (X ◁ μ) ≫ μ) {p q r n : ℕ}
    (h : p + q + r = n) (h' : p + (q + r) = n) (x : X.X p) (y : X.X q) (z : X.X r) :
    degreeMul μ h (degreeMul μ rfl x y) z = degreeMul μ h' x (degreeMul μ rfl y z) := by
  have e := congrArg (fun φ => HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
    (curriedTensor (ModuleCat R)) X X X (.down ℕ) (.down ℕ) p q r n h ≫
      HomologicalComplex.Hom.f φ n) hμ
  simp only [HomologicalComplex.comp_f] at e
  rw [← Category.assoc, ι_whiskerRight μ h, ← Category.assoc ((α_ X X X).hom.f n),
    ← Category.assoc _ ((α_ X X X).hom.f n ≫ (X ◁ μ).f n), ι_associator_whiskerLeft μ h h'] at e
  exact congr(ModuleCat.Hom.hom $e ((x ⊗ₜ y) ⊗ₜ z))

/-- A chain map out of a tensor square satisfies the Leibniz rule. -/
theorem degreeMul_leibniz {p q n m : ℕ} (h : p + q = n) (hm : m + 1 = n) (x : X.X p) (y : X.X q) :
    (X.d n m).hom (degreeMul μ h x y) =
      (if hp : p - 1 + q = m then degreeMul μ hp ((X.d p (p - 1)).hom x) y else 0) +
        (-1 : R) ^ p •
          (if hq : p + (q - 1) = m then degreeMul μ hq x ((X.d q (q - 1)).hom y) else 0) := by
  have e := congr(ModuleCat.Hom.hom ($(HomologicalComplex.Hom.comm μ n m))
    ((HomologicalComplex.ιTensorObj X X p q n h).hom (x ⊗ₜ y)))
  refine e.trans ?_
  have key : HomologicalComplex.ιTensorObj X X p q n h ≫ (X ⊗ X).d n m =
      (if hp : p - 1 + q = m then
        (X.d p (p - 1) ▷ X.X q) ≫ HomologicalComplex.ιTensorObj X X (p - 1) q m hp else 0) +
      ((-1 : ℤ) ^ p) • (if hq : p + (q - 1) = m then
        (X.X p ◁ X.d q (q - 1)) ≫ HomologicalComplex.ιTensorObj X X p (q - 1) m hq else 0) := by
    refine (congrArg (_ ≫ ·) (HomologicalComplex.mapBifunctor.d_eq X X (curriedTensor _)
      (.down ℕ) n m)).trans ?_
    rw [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂]
    congr 1
    · rcases p with _ | p
      · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp),
          dif_neg (by omega)]
      · rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
          (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl) _ _
            (show p + q = m by omega), dif_pos (show p + 1 - 1 + q = m by omega)]
        exact one_smul _ _
    · rcases q with _ | q
      · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp),
          dif_neg (by omega), smul_zero]
      · rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _
          (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) _
            (show p + q = m by omega), dif_pos (show p + (q + 1 - 1) = m by omega)]
        show ((-1 : ℤˣ) ^ p) • _ = _
        rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        rfl
  have e2 := congr((μ.f m).hom (ModuleCat.Hom.hom $key (x ⊗ₜ y)))
  refine e2.trans ?_
  rw [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_zsmul]
  congr 1
  · split_ifs
    · rfl
    · simp
  · rw [← Int.cast_smul_eq_zsmul R]
    congr 1
    · push_cast; rfl
    · split_ifs
      · rfl
      · simp

/-- The unit of a degree-zero element: the chain map out of the unit complex that takes `1` to
it. -/
def unitHom (e : X.X 0) : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ X :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R (X.X 0) e)) fun j hj => by
      simp [ComplexShape.down] at hj

/-- A degree-zero element that is a left unit on homogeneous elements is a left unit. -/
theorem one_mul_of_apply (e : X.X 0)
    (H : ∀ {n : ℕ} (h : 0 + n = n) (x : X.X n), degreeMul μ h e x = x) :
    unitHom e ▷ X ≫ μ = (λ_ X).hom := by
  rw [← cancel_epi (λ_ X).inv, Iso.inv_hom_id]
  ext n : 1
  have h0 : (λ_ X).inv.f n = (HomologicalComplex.leftUnitor' X).inv n := rfl
  have h1 : HomologicalComplex.ιTensorObj
      (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.down ℕ))
      X 0 n n (zero_add n) ≫ (unitHom e ▷ X).f n =
      ((unitHom e).f 0 ▷ X.X n) ≫ HomologicalComplex.ιTensorObj X X 0 n n (zero_add n) := by
    refine (HomologicalComplex.ι_mapBifunctorMap (unitHom e) (𝟙 X) (curriedTensor _) (.down ℕ)
      0 n n (zero_add n)).trans ?_
    simp
  rw [HomologicalComplex.comp_f, h0, HomologicalComplex.leftUnitor'_inv, HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← comp_whiskerRight_assoc]
  apply ModuleCat.hom_ext
  ext x
  refine Eq.trans ?_ (H (zero_add n) x)
  simp [degreeMul, unitHom]
  erw [LinearMap.toSpanSingleton_apply_one]

/-- A degree-zero element that is a right unit on homogeneous elements is a right unit. -/
theorem mul_one_of_apply (e : X.X 0)
    (H : ∀ {n : ℕ} (h : n + 0 = n) (x : X.X n), degreeMul μ h x e = x) :
    X ◁ unitHom e ≫ μ = (ρ_ X).hom := by
  rw [← cancel_epi (ρ_ X).inv, Iso.inv_hom_id]
  ext n : 1
  have h0 : (ρ_ X).inv.f n = (HomologicalComplex.rightUnitor' X).inv n := rfl
  have h1 : HomologicalComplex.ιTensorObj X
      (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.down ℕ))
      n 0 n (add_zero n) ≫ (X ◁ unitHom e).f n =
      (X.X n ◁ (unitHom e).f 0) ≫ HomologicalComplex.ιTensorObj X X n 0 n (add_zero n) := by
    refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) (unitHom e) (curriedTensor _) (.down ℕ)
      n 0 n (add_zero n)).trans ?_
    simp
  rw [HomologicalComplex.comp_f, h0, HomologicalComplex.rightUnitor'_inv, HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← whiskerLeft_comp_assoc]
  apply ModuleCat.hom_ext
  ext x
  refine Eq.trans ?_ (H (add_zero n) x)
  simp [degreeMul, unitHom]
  erw [LinearMap.toSpanSingleton_apply_one]

end ChainFactorization
