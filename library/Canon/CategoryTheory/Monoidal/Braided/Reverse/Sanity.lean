import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.CategoryTheory.Monoidal.Spherical.Basic.Sanity
import Canon.TensorCat.Functor
import Mathlib.Data.Fintype.BigOperators

noncomputable section

open CategoryTheory MonoidalCategory PivotalCategory Limits unitInterval

namespace CategoryTheory.BraidedReverseSanity

/-- The objects of `Tw k G χ`. -/
structure Tw (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ) : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure. -/
instance : Category (Tw k G χ) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Tw k G χ} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Tw k G χ} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Tw k G χ} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Tw k G χ} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Tw k G χ) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl
@[simp] lemma v_eqToHom {X Y : Tw k G χ} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance twMonoidalStruct : MonoidalCategoryStruct (Tw k G χ) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Tw k G χ) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma unit_as : (𝟙_ (Tw k G χ)).as = 1 := rfl
@[simp] lemma v_whiskerLeft (X : Tw k G χ) {Y Z : Tw k G χ} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Tw k G χ} (f : X ⟶ Y) (Z : Tw k G χ) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Tw k G χ} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Tw k G χ) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Tw k G χ) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Tw k G χ) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Tw k G χ) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Tw k G χ) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Tw k G χ) : v (ρ_ X).inv = 1 := by simp [v]; rfl

/-- The monoidal category `Tw k G χ`. -/
instance : MonoidalCategory (Tw k G χ) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `ᘁg = g⁻¹`, with unit and counit `1`. -/
instance : LeftRigidCategory (Tw k G χ) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (inv_mul_cancel X.as).symm) 1
          evaluation' := ofEq (by exact mul_inv_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma leftDual_as (X : Tw k G χ) : (ᘁX).as = X.as⁻¹ := rfl
@[simp] lemma v_coevaluation (X : Tw k G χ) : v (η_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_evaluation (X : Tw k G χ) : v (ε_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_coevaluation' (X : Tw k G χ) :
    v (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = 1 := rfl
@[simp] lemma v_evaluation' (X : Tw k G χ) : v (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = 1 :=
  rfl

/-- The pivotal structure `i_g = χ(g)`. -/
instance : PivotalCategory (Tw k G χ) where
  pivot X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)
  pivot_naturality {X Y} f := by
    apply hom_ext
    simp only [leftAdjointMate, v_comp, v_isoOfEq_hom, v_whiskerLeft, v_whiskerRight,
      v_leftUnitor_inv, v_rightUnitor_hom, v_associator_hom, v_coevaluation, v_evaluation]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  pivot_tensor X Y := by
    apply hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]

@[simp] lemma v_pivot_hom (X : Tw k G χ) : v (pivot X).hom = χ X.as := rfl
@[simp] lemma v_pivot_inv (X : Tw k G χ) : v (pivot X).inv = ↑(χ X.as)⁻¹ := rfl

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Tw k G χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `R`-linear structure for any `k`-algebra `R`. -/
instance (R : Type) [CommSemiring R] [Algebra R k] : Linear R (Tw k G χ) where
  homModule X Y := inferInstanceAs (Module R ↥(diag k X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive (Tw k G χ) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance (R : Type) [CommSemiring R] [Algebra R k] : MonoidalLinear R (Tw k G χ) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

@[simp] lemma v_smul (R : Type) [CommSemiring R] [Algebra R k] {X Y : Tw k G χ} (r : R)
    (f : X ⟶ Y) : v (r • f) = r • v f := rfl
@[simp] lemma v_zero {X Y : Tw k G χ} : v (0 : X ⟶ Y) = 0 := rfl

lemma v_leftTrace {X : Tw k G χ} (f : X ⟶ X) : v (leftTrace f) = v f * χ X.as := by
  simp [leftTrace]

lemma v_rightTrace {X : Tw k G χ} (f : X ⟶ X) : v (rightTrace f) = ↑(χ X.as)⁻¹ * v f := by
  simp [rightTrace]

/-- `C` with the reverse braiding `c̄_{X,Y} = c_{Y,X}⁻¹` (Mathlib's `reverseBraiding`), as a
copy of the type `C`. -/
def Rev (C : Type*) : Type _ := C

instance {C : Type*} [Category C] : Category (Rev C) := inferInstanceAs (Category C)

instance {C : Type*} [Category C] [MonoidalCategory C] : MonoidalCategory (Rev C) :=
  inferInstanceAs (MonoidalCategory C)

instance {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (Rev C) :=
  reverseBraiding C

/-- The identity functor of `C`, seen as a functor from `C` to `C` with the reverse braiding. -/
def toRev (C : Type*) [Category C] : C ⥤ Rev C := 𝟭 C

/-- The reverse of the reverse of a braided category is the category itself. -/
theorem reverseBraiding_reverseBraiding (C : Type*) [Category C] [MonoidalCategory C]
    [h : BraidedCategory C] : @reverseBraiding C _ _ (reverseBraiding C) = h := rfl

/-- A symmetric category is its own reverse, `C^rev = C`. -/
theorem reverseBraiding_eq_of_symmetric (C : Type*) [Category C] [MonoidalCategory C]
    [i : SymmetricCategory C] : reverseBraiding C = i.toBraidedCategory :=
  SymmetricCategory.reverseBraiding_eq C

/-- A symmetric category is braided equivalent to its reverse through the identity functor. -/
theorem nonempty_braidedEquivalence_reverse (C : Type*) [Category C] [MonoidalCategory C]
    [SymmetricCategory C] : Nonempty (BraidedEquivalence C (Rev C)) :=
  ⟨@BraidedEquivalence.mk C _ _ _ C _ _ (reverseBraiding C) (𝟭 C)
    (SymmetricCategory.equivReverseBraiding C) inferInstance⟩

section Equivalence

variable {C D : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Category D]
  [MonoidalCategory D] [BraidedCategory D]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A braided monoidal equivalence has an underlying equivalence of categories. -/
theorem BraidedEquivalence.nonempty_equivalence (e : BraidedEquivalence C D) : Nonempty (C ≌ D) :=
  ⟨e.functor.asEquivalence⟩

/-- A braided monoidal equivalence carries the braiding of `C` to the braiding of `D`. -/
theorem BraidedEquivalence.map_braiding (e : BraidedEquivalence C D) (X Y : C) :
    e.functor.map (β_ X Y).hom = δ e.functor X Y ≫ (β_ _ _).hom ≫ μ e.functor Y X :=
  Functor.map_braiding _ X Y

/-- Characterisation: the quasi-inverse of a braided equivalence `C ≃ D` is a braided equivalence
`D ≃ C`. -/
theorem BraidedEquivalence.nonempty_symm (e : BraidedEquivalence C D) :
    Nonempty (BraidedEquivalence D C) := by
  let E := e.functor.asEquivalence
  let _ : E.functor.Braided := e.braided
  let _ := E.inverseMonoidal
  have hμ : ∀ X Y : D, μ E.inverse X Y = E.unit.app _ ≫
      E.inverse.map (δ E.functor _ _ ≫ (E.counit.app X ⊗ₘ E.counit.app Y)) := fun X Y => by
    rfl
  refine ⟨⟨E.inverse, { braided := fun X Y => ?_ }, inferInstance⟩⟩
  rw [hμ, hμ, Category.assoc, ← E.inverse.map_comp]
  have hn := E.unit.naturality (β_ (E.inverse.obj X) (E.inverse.obj Y)).hom
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [reassoc_of% hn, ← E.inverse.map_comp]
  congr 2
  have hb := Functor.map_braiding E.functor (E.inverse.obj X) (E.inverse.obj Y)
  simp only [E] at hb ⊢
  rw [hb]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 1
  exact BraidedCategory.braiding_naturality _ _

end Equivalence

section SuperVect

open GradedObject.Monoidal

variable {K : Type} [Field K]

/-- The Koszul braiding is symmetric: `c_{Y,X} ∘ c_{X,Y} = id`. -/
theorem koszulBraiding_trans_koszulBraiding (X Y : GradedObject (ZMod 2) (ModuleCat K))
    [GradedObject.HasTensor X Y] [GradedObject.HasTensor Y X] :
    SuperVect.koszulBraiding K X Y ≪≫ SuperVect.koszulBraiding K Y X = Iso.refl _ := by
  apply Iso.ext
  ext n : 1
  refine tensorObj_ext _ _ fun i j h => ?_
  simp only [Iso.trans_hom, Iso.refl_hom, GradedObject.categoryOfGradedObjects_comp,
    GradedObject.categoryOfGradedObjects_id, SuperVect.koszulBraiding, ι_tensorObjDesc_assoc,
    Linear.smul_comp, Category.assoc, ι_tensorObjDesc, Linear.comp_smul,
    SymmetricCategory.symmetry_assoc, smul_smul, Category.comp_id]
  rw [mul_comm j.val i.val, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]

/-- Swapping two odd vectors costs a sign: on `X 1 ⊗ Y 1` the braiding is `-` the flip. -/
theorem koszulBraiding_odd_odd (X Y : GradedObject (ZMod 2) (ModuleCat K))
    [GradedObject.HasTensor X Y] [GradedObject.HasTensor Y X] :
    ιTensorObj X Y 1 1 0 (by decide) ≫ (SuperVect.koszulBraiding K X Y).hom 0 =
      -((β_ (X 1) (Y 1)).hom ≫ ιTensorObj Y X 1 1 0 (by decide)) := by
  have h11 : (1 : ZMod 2).val * (1 : ZMod 2).val = 1 := rfl
  simp only [SuperVect.koszulBraiding, ι_tensorObjDesc, h11, pow_one,
    neg_smul, one_smul]

/-- An even vector and an odd one are swapped without sign. -/
theorem koszulBraiding_even_odd (X Y : GradedObject (ZMod 2) (ModuleCat K))
    [GradedObject.HasTensor X Y] [GradedObject.HasTensor Y X] :
    ιTensorObj X Y 0 1 1 (by decide) ≫ (SuperVect.koszulBraiding K X Y).hom 1 =
      (β_ (X 0) (Y 1)).hom ≫ ιTensorObj Y X 1 0 1 (by decide) := by
  have h01 : (0 : ZMod 2).val * (1 : ZMod 2).val = 0 := rfl
  simp only [SuperVect.koszulBraiding, ι_tensorObjDesc, h01, pow_zero,
    one_smul]

/-- Through the braided structure of `sVec` (`β_`): swapping two odd vectors costs a sign. -/
theorem braiding_odd_odd (X Y : SuperVect K) :
    ιTensorObj (C := ModuleCat K) X Y 1 1 0 (by decide) ≫ (β_ X Y).hom 0 =
      -((β_ ((X : GradedObject (ZMod 2) (ModuleCat K)) 1)
          ((Y : GradedObject (ZMod 2) (ModuleCat K)) 1)).hom ≫
        ιTensorObj (C := ModuleCat K) Y X 1 1 0 (by decide)) :=
  koszulBraiding_odd_odd X Y

/-- Through the symmetric structure of `sVec` (`β_`): `c_{Y,X} ∘ c_{X,Y} = id`. -/
theorem braiding_hom_braiding_hom (X Y : SuperVect K) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  SymmetricCategory.symmetry X Y

end SuperVect

/-- In `c_{m,n}` the first `m` strands pass over (in front of, smaller `y`) the last `n`. -/
theorem overCrossing_over (m n : ℕ) (j k : Fin (m + n)) (hj : (j : ℕ) < m) (hk : m ≤ (k : ℕ))
    (t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ((GeometricBraid.overCrossing m n).strand j t).2 <
      ((GeometricBraid.overCrossing m n).strand k t).2 := by
  change (GeometricBraid.overCrossingStrand m n j t).2 <
    (GeometricBraid.overCrossingStrand m n k t).2
  rw [GeometricBraid.overCrossingStrand_apply, GeometricBraid.overCrossingStrand_apply,
    if_pos hj, if_neg (not_lt.2 hk)]
  have := mul_pos ht0 (sub_pos.2 ht1)
  linarith

/-- In `c_{m,n}` the strand starting at position `j < m` ends at position `j + n`. -/
theorem overCrossing_perm_of_lt (m n : ℕ) (j : Fin (m + n)) (hj : (j : ℕ) < m) :
    ((GeometricBraid.overCrossing m n).perm j : ℕ) = j + n := by
  obtain ⟨j, hj'⟩ := j
  change ((finAddFlip (⟨j, hj'⟩ : Fin (m + n)) : Fin (n + m)) : ℕ) = j + n
  rw [finAddFlip_apply_mk_left (show j < m from hj)]
  exact Nat.add_comm n j

/-- `c_{0,n}` does not permute the strands. -/
theorem overCrossing_zero_perm (n : ℕ) (j : Fin (0 + n)) :
    ((GeometricBraid.overCrossing 0 n).perm j : ℕ) = j := by
  obtain ⟨j, hj'⟩ := j
  change ((finAddFlip (⟨j, hj'⟩ : Fin (0 + n)) : Fin (n + 0)) : ℕ) = j
  rw [finAddFlip_apply_mk_right (Nat.zero_le j) hj']
  exact Nat.sub_zero j

section QuantumTrace

variable {K : Type} [Field K]

/-- `dim_q V_i = Tr_q(id) = [i + 1]_q` for `V_i = K^{i+1}` with `K` acting by
`diag(q^i, q^{i-2}, …, q^{-i})`. -/
theorem quantumTrace_id_eq_balancedInt (q : Kˣ) (i : ℕ) :
    LinearMap.quantumTrace K (Matrix.toLin' (Matrix.diagonal fun j : Fin (i + 1) =>
        ((q ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K)))
      (LinearMap.id : (Fin (i + 1) → K) →ₗ[Module.End K (Fin (i + 1) → K)] (Fin (i + 1) → K)) =
      balancedInt q ((i + 1 : ℕ) : ℤ) := by
  have hs : ((i + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have hn : ((i + 1 : ℕ) : ℤ).natAbs = i + 1 := Int.natAbs_natCast (i + 1)
  set M := Matrix.toLin' (Matrix.diagonal fun j : Fin (i + 1) =>
    ((q ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K)) with hM
  have hK : (LinearMap.id : (Fin (i + 1) → K) →ₗ[Module.End K (Fin (i + 1) → K)]
      (Fin (i + 1) → K)).restrictScalars K ∘ₗ DistribSMul.toLinearMap K (Fin (i + 1) → K) M =
      M := LinearMap.ext fun _ => rfl
  rw [LinearMap.quantumTrace, hK, hM, Matrix.trace_toLin'_eq, Matrix.trace_diagonal, balancedInt,
    hs, hn, Int.cast_one, one_mul]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ((q ^ (((i + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K)) (i + 1)

/-- For `K = 1` the quantum trace is the ordinary trace. -/
theorem quantumTrace_one {A V : Type} [Ring A] [Algebra K A] [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] (f : V →ₗ[A] V) :
    LinearMap.quantumTrace K (1 : A) f = LinearMap.trace K V (f.restrictScalars K) := by
  rw [LinearMap.quantumTrace]
  congr 1
  ext v
  simp

end QuantumTrace

/-- A zero morphism is negligible. -/
theorem isNegligible_zero {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]
    [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {X Y : C} :
    IsNegligible (0 : X ⟶ Y) := by
  intro g
  simp [rightTrace]

/-- In `Tw k G χ` (all objects simple) every non-isomorphism is negligible. -/
theorem isNegligible_of_not_isIso {X Y : Tw k G χ} (f : X ⟶ Y) (hf : ¬ IsIso f) :
    IsNegligible f := by
  intro g
  have hv : v f = 0 := by
    by_contra h
    apply hf
    by_cases hXY : X.as = Y.as
    · exact ⟨⟨ofEq hXY.symm (v f)⁻¹, hom_ext (by simp [h]), hom_ext (by simp [h])⟩⟩
    · exact (h (v_eq_zero f hXY)).elim
  apply hom_ext
  rw [v_rightTrace, v_comp, hv]
  simp

/-- In `Tw k G χ` an identity is not negligible (its trace is the unit `χ(g)⁻¹`). -/
theorem not_isNegligible_id (X : Tw k G χ) : ¬ IsNegligible (𝟙 X) := by
  intro h
  have := congrArg v (h (𝟙 X))
  rw [v_rightTrace, v_zero] at this
  simp at this

section Negligible

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]
  [Preadditive C]

/-- Agreement: in a spherical category, the setting of the source, a morphism `f` is negligible
exactly when the left trace of `f ≫ g` vanishes for every `g` back: there the two traces agree,
and the notion does not depend on the side that closes the loop. -/
theorem isNegligible_iff_leftTrace [PivotalCategory.IsSpherical C] {X Y : C} (f : X ⟶ Y) :
    IsNegligible f ↔ ∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0 :=
  forall_congr' fun g => by rw [PivotalCategory.IsSpherical.leftTrace_eq_rightTrace]

/-- Characterisation: the order of the two morphisms under the trace does not matter, the trace
being cyclic: `f` is negligible exactly when the trace of `g ≫ f` vanishes for every `g`. -/
theorem isNegligible_iff_rightTrace_comp {X Y : C} (f : X ⟶ Y) :
    IsNegligible f ↔ ∀ g : Y ⟶ X, rightTrace (g ≫ f) = 0 :=
  forall_congr' fun g => by rw [SphericalSanity.rightTrace_comp_comm]

/-- Characterisation: the negligible morphisms are an ideal. A negligible morphism followed by
any morphism is negligible. -/
theorem IsNegligible.comp_right {X Y Z : C} {f : X ⟶ Y} (hf : IsNegligible f) (h : Y ⟶ Z) :
    IsNegligible (f ≫ h) := fun g => by
  rw [Category.assoc]
  exact hf (h ≫ g)

/-- Characterisation: the negligible morphisms are an ideal. A negligible morphism preceded by
any morphism is negligible. -/
theorem IsNegligible.comp_left {W X Y : C} {f : X ⟶ Y} (hf : IsNegligible f) (h : W ⟶ X) :
    IsNegligible (h ≫ f) := fun g => by
  rw [Category.assoc, SphericalSanity.rightTrace_comp_comm, Category.assoc]
  exact hf (g ≫ h)

/-- Characterisation: the sum of two negligible morphisms is negligible. -/
theorem IsNegligible.add [MonoidalPreadditive C] {X Y : C} {f f' : X ⟶ Y} (hf : IsNegligible f)
    (hf' : IsNegligible f') : IsNegligible (f + f') := fun g => by
  have h1 := hf g
  have h2 := hf' g
  simp only [rightTrace, Preadditive.add_comp, Preadditive.comp_add,
    MonoidalPreadditive.add_whiskerRight] at h1 h2 ⊢
  rw [h1, h2, add_zero]

/-- Characterisation: a negligible endomorphism has trace zero. -/
theorem IsNegligible.rightTrace_eq_zero {X : C} {f : X ⟶ X} (hf : IsNegligible f) :
    rightTrace f = 0 := by
  have := hf (𝟙 X)
  rwa [Category.comp_id] at this

/-- Characterisation: an isomorphism from an object of nonzero dimension is not negligible. -/
theorem not_isNegligible_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] (hX : rightDim X ≠ 0) :
    ¬ IsNegligible f := fun hf => hX (by
  have := hf (inv f)
  rwa [IsIso.hom_inv_id] at this)

end Negligible

section NegligibleArrows

open SphericalSanity

variable {V : Type} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]

/-- Example: negligible morphisms that are not zero. In the lines of integer degree with a space
`V` of arrows from each degree to the next, a spherical category in which the endomorphisms of
each object are the scalars, a morphism is negligible exactly when its scalar part vanishes: the
negligible morphisms are the arrows, non-isomorphisms between indecomposable objects, for no
morphism leads back from a degree to the one before. -/
theorem isNegligible_ar_iff {X Y : Ar k V} (f : X ⟶ Y) :
    IsNegligible f ↔ (Ar.v f).fst = 0 := by
  constructor
  · intro hf
    by_cases h : Y.as - X.as = 0
    · have := congrArg (fun u => (Ar.v u).fst) (hf (Ar.ofEq (sub_eq_zero.1 h) 1))
      have h0 : (Ar.v (0 : 𝟙_ (Ar k V) ⟶ 𝟙_ (Ar k V))).fst = 0 := rfl
      simpa [Ar.v_rightTrace, h0] using this
    · exact f.2.1 h
  · intro hf g
    refine Ar.hom_ext (TrivSqZeroExt.ext ?_ ?_)
    · rw [Ar.v_rightTrace, Ar.v_comp, TrivSqZeroExt.fst_mul, hf, zero_mul]
      rfl
    · rw [Ar.v_rightTrace]
      exact (f ≫ g).2.2 (by simp)

/-- Example: the arrow `x` from degree `0` to degree `1` is negligible, and it is zero only for
`x = 0`. -/
theorem isNegligible_arrow (x : V) :
    IsNegligible (Ar.arrowₗ k V x) ∧ (Ar.arrowₗ k V x = 0 ↔ x = 0) :=
  ⟨(isNegligible_ar_iff _).2 rfl, fun h => TrivSqZeroExt.inr_injective (congrArg Ar.v h),
    fun h => by rw [h, map_zero]⟩

open scoped Canon.Models.KMatVec in
/-- Non-example: among the rational vector spaces `ℚ^I`, with matrices for morphisms, a
semisimple spherical category, only the zero morphism is negligible. -/
theorem isNegligible_matVec_iff {A B : Canon.Models.KMatVec.Obj ℚ} (f : A ⟶ B) :
    IsNegligible f ↔ f = 0 := by
  have : PivotalCategory.IsSpherical (Canon.Models.KMatVec.Obj ℚ) :=
    isSpherical_matVec_of_leftDim.2.2
  exact ⟨fun hf => negligible_eq_zero_matVec f ((isNegligible_iff_leftTrace f).1 hf),
    fun hf => hf ▸ isNegligible_zero⟩

end NegligibleArrows

/-- `sVec_ℚ` is braided equivalent to its reverse through the identity functor (`sVec` is
symmetric, so the reverse braiding is the Koszul braiding itself). EGNO, Tensor categories,
Definition 8.1.4 and §8.1 after Definition 8.1.7, pdf p. 213. -/
theorem nonempty_braidedEquivalence_superVect_reverse :
    Nonempty (BraidedEquivalence (SuperVect ℚ) (Rev (SuperVect ℚ))) :=
  nonempty_braidedEquivalence_reverse (SuperVect ℚ)

/-- The braided monoidal equivalence `sVec_ℚ ≃ sVec_ℚ^rev`: the identity functor of the super
vector spaces of this module, braided because the Koszul braiding is symmetric
(`c_{Y,X} ∘ c_{X,Y} = 1`), so it agrees with the reverse braiding `c̄_{X,Y} = c_{Y,X}⁻¹`.
EGNO, Tensor categories, §8.1.
Catalogue: qt-def-braided-monoidal-equivalence. -/
def sRev_prepWitness : BraidedEquivalence (SuperVect ℚ) (Rev (SuperVect ℚ)) :=
  @BraidedEquivalence.mk (SuperVect ℚ) _ _ _ (SuperVect ℚ) _ _ (reverseBraiding (SuperVect ℚ))
    (𝟭 (SuperVect ℚ)) (SymmetricCategory.equivReverseBraiding (SuperVect ℚ)) inferInstance

/-- Agreement (EGNO (8.3)): Mathlib's `reverseBraiding C` is the braiding
`c̄_{X,Y} := c_{Y,X}⁻¹` on the same monoidal category, with hom `c_{Y,X}⁻¹` and inverse `c_{Y,X}`.
Catalogue: qt-def-reverse-braided-category. -/
theorem reverseBraiding_agreement (C : Type*) [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) :
    @BraidedCategory.braiding C _ _ (reverseBraiding C) X Y = (β_ Y X).symm ∧
      (@BraidedCategory.braiding C _ _ (reverseBraiding C) X Y).hom = (β_ Y X).inv ∧
      (@BraidedCategory.braiding C _ _ (reverseBraiding C) X Y).inv = (β_ Y X).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Agreement (EGNO (8.40)): `rightTrace f` is
`Tr(f) = ev_{X*} ∘ (f ⊗ id_{X*}) ∘ coev_X`, where `X* = ᘁX` is made a right dual of `X` through
the pivotal structure `ψ` (so `X** = X`): `coev_X = η_{ᘁᘁX, ᘁX} ≫ (ψ_X⁻¹ ▷ ᘁX)` and
`ev_{X*} = ε_{ᘁX, X}`.
Catalogue: qt-def-categorical-trace. -/
theorem rightTrace_agreement {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] {X : C} (f : X ⟶ X) :
    rightTrace f = (η_ (ᘁ(ᘁX)) (ᘁX) ≫ (pivot X).inv ▷ (ᘁX)) ≫ (f ⊗ₘ 𝟙 (ᘁX)) ≫ ε_ (ᘁX) X := by
  simp only [rightTrace, tensorHom_id, comp_whiskerRight, Category.assoc]

namespace SwapRev

/-- The grading group `ℤˣ × ℤˣ` (the Klein four-group). -/
abbrev K4 : Type := ℤˣ × ℤˣ

/-- `K4`-graded lines over `ℚ` (trivial pivotal structure, unused here). -/
abbrev VecK4 : Type := Tw ℚ K4 (1 : K4 →* ℚˣ)

/-- The bicharacter `b((a₁,a₂),(c₁,c₂)) = a₁^{[c₂ = -1]}`, with values in `ℤˣ`. -/
def bZ (a c : K4) : ℤˣ := if c.2 = -1 then a.1 else 1

/-- The bicharacter `b`, with values in `ℚˣ`. -/
def bQ (a c : K4) : ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom (bZ a c)

lemma bQ_mul_left (a a' c : K4) : (bQ (a * a') c : ℚ) = bQ a c * bQ a' c := by
  have h : bZ (a * a') c = bZ a c * bZ a' c := by unfold bZ; split_ifs <;> simp
  simp only [bQ, h, map_mul, Units.val_mul]

lemma bQ_mul_right (a c c' : K4) : (bQ a (c * c') : ℚ) = bQ a c * bQ a c' := by
  have hne : (1 : ℤˣ) ≠ -1 := fun h => by simpa using congrArg Units.val h
  have h : bZ a (c * c') = bZ a c * bZ a c' := by
    unfold bZ
    rcases Int.units_eq_one_or c.2 with h | h <;> rcases Int.units_eq_one_or c'.2 with h' | h' <;>
      simp [Prod.snd_mul, h, h', hne, hne.symm, Int.units_mul_self]
  simp only [bQ, h, map_mul, Units.val_mul]

lemma bQ_swap (a c : K4) : bQ a c = (bQ c.swap a.swap)⁻¹ := by
  have hne : (1 : ℤˣ) ≠ -1 := fun h => by simpa using congrArg Units.val h
  have hinv : ∀ u : ℤˣ, u⁻¹ = u := fun u => by rw [inv_eq_iff_mul_eq_one, Int.units_mul_self]
  have h : bZ a c = (bZ c.swap a.swap)⁻¹ := by
    unfold bZ
    rcases Int.units_eq_one_or a.1 with h | h <;> rcases Int.units_eq_one_or c.2 with h' | h' <;>
      simp [h, h', hne, hne.symm, hinv]
  unfold bQ
  rw [h, map_inv]

/-- The swap `(a₁, a₂) ↦ (a₂, a₁)` of the grading, the identity on scalars. -/
def swapFunctor : VecK4 ⥤ VecK4 where
  obj X := ⟨X.as.swap⟩
  map {X Y} f := ⟨f.1, fun h => f.2 fun e => h (congrArg _root_.Prod.swap e)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma v_swapFunctor_map {X Y : VecK4} (f : X ⟶ Y) : v (swapFunctor.map f) = v f := rfl

end SwapRev

namespace SwapRev

/-- The non-symmetric braiding `c_{X,Y} = b(X, Y)` of `VecK4`. -/
instance : BraidedCategory VecK4 where
  braiding X Y := isoOfEq (by exact mul_comm X.as Y.as) (bQ X.as Y.as)
  braiding_naturality_right X {Y Z} f := by
    apply hom_ext
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_isoOfEq_hom]
    by_cases h : Y.as = Z.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  braiding_naturality_left {X Y} f Z := by
    apply hom_ext
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_isoOfEq_hom]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  hexagon_forward X Y Z := by
    apply hom_ext
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_isoOfEq_hom, v_associator_hom,
      tensor_as, bQ_mul_right]
    ring
  hexagon_reverse X Y Z := by
    apply hom_ext
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_isoOfEq_hom, v_associator_inv,
      tensor_as, bQ_mul_left]
    ring

/-- The monoidal structure of the swap, with identity unit and tensorator. -/
def swapCore : swapFunctor.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f _ := hom_ext (by show v f * 1 = 1 * v f; ring)
  μIso_hom_natural_right _ f := hom_ext (by show v f * 1 = 1 * v f; ring)
  associativity _ _ _ := hom_ext (by show (1 : ℚ) * (1 * 1) = 1 * (1 * 1); rfl)
  left_unitality _ := hom_ext (by show (1 : ℚ) = 1 * (1 * 1); ring)
  right_unitality _ := hom_ext (by show (1 : ℚ) = 1 * (1 * 1); ring)

/-- The swap as a monoidal functor. -/
instance swapMonoidal : swapFunctor.Monoidal := swapCore.toMonoidal

instance : swapFunctor.Faithful where
  map_injective := by
    intro X Y f g h
    exact hom_ext (by simpa using congrArg v h)

instance : swapFunctor.Full where
  map_surjective := by
    intro X Y g
    exact ⟨⟨g.1, fun h => g.2 fun (e : X.as.swap = Y.as.swap) =>
      h (_root_.Prod.swap_injective e)⟩, rfl⟩

instance : swapFunctor.EssSurj where
  mem_essImage Y := ⟨⟨Y.as.swap⟩, ⟨isoOfEq (by exact _root_.Prod.swap_swap Y.as) 1⟩⟩

instance : swapFunctor.IsEquivalence where

end SwapRev

open SwapRev in
/-- A braided monoidal equivalence `VecK4 ≃ VecK4^rev` that is not the identity, on a braided
category that is not symmetric: `VecK4` is `ℤˣ × ℤˣ`-graded lines over `ℚ` with the braiding
`b((a₁,a₂),(c₁,c₂)) = a₁^{[c₂ = -1]}`, the functor swaps the two factors of the grading, and it is
braided from `c` to `c̄_{X,Y} = c_{Y,X}⁻¹` because `b(a, c) = b(swap c, swap a)⁻¹`.
EGNO, Tensor categories, §8.1 after Definition 8.1.7.
Catalogue: qt-def-braided-monoidal-equivalence. -/
def vecK4SwapRev : BraidedEquivalence VecK4 (Rev VecK4) :=
  @BraidedEquivalence.mk VecK4 _ _ _ VecK4 _ _ (reverseBraiding VecK4) swapFunctor
    (@Functor.Braided.mk VecK4 _ _ _ VecK4 _ _ (reverseBraiding VecK4) swapFunctor swapMonoidal
      fun X Y => by
        apply hom_ext
        show (1 : ℚ) * bQ X.as Y.as = (((bQ Y.as.swap X.as.swap)⁻¹ : ℚˣ) : ℚ) * 1
        rw [bQ_swap X.as Y.as, mul_one, one_mul])
    inferInstance

open SwapRev in
/-- The braiding of `VecK4` is not its reverse: `c_{X,Y} ≠ c̄_{X,Y} = c_{Y,X}⁻¹` for the degrees
`X = (-1, 1)`, `Y = (1, -1)` (scalars `-1` and `1`), so `vecK4SwapRev` relates two different
braidings. Catalogue: qt-def-braided-monoidal-equivalence. -/
theorem vecK4_braiding_ne_reverse :
    (β_ (⟨(-1, 1)⟩ : VecK4) ⟨(1, -1)⟩).hom ≠
      (@BraidedCategory.braiding VecK4 _ _ (reverseBraiding VecK4) ⟨(-1, 1)⟩ ⟨(1, -1)⟩).hom := by
  have hne : (1 : ℤˣ) ≠ -1 := fun h => by simpa using congrArg Units.val h
  intro h
  have h' := congrArg v h
  change (bQ (-1, 1) (1, -1) : ℚ) = ((bQ (1, -1) (-1, 1))⁻¹ : ℚˣ) at h'
  norm_num [bQ, bZ, hne] at h'

end CategoryTheory.BraidedReverseSanity

namespace CategoryTheory.BraidedReverseSanity

universe u

section SuperVectCase

variable (K : Type u) [Field K]

/-- Super vector spaces are the case `A = ZMod 2` of the vector spaces graded by a type of
degrees written additively, by unfolding.
Catalogue: qt-def-category-of-super-vector-spaces. -/
theorem superVect_eq_addMonoidGradedVect : SuperVect K = AddMonoidGradedVect K (ZMod 2) :=
  rfl

/-- The tensor product of super vector spaces is the graded tensor product on that case.
Catalogue: qt-def-category-of-super-vector-spaces. -/
theorem superVect_monoidalCategory_eq :
    (inferInstance : MonoidalCategory (SuperVect K)) =
      (GradedObject.monoidalCategory : MonoidalCategory (AddMonoidGradedVect K (ZMod 2))) :=
  rfl

/-- A degree of a super vector space is written as a numeral. -/
example (X : SuperVect K) : ModuleCat K := X 1

/-- In a field of characteristic `2` the sign `(-1)^{ij}` is `1`, so the Koszul braiding is the
plain exchange of factors in all degrees.
Catalogue: qt-def-category-of-super-vector-spaces. -/
theorem koszulBraiding_eq_exchange_of_two_eq_zero (h : (2 : K) = 0)
    (X Y : GradedObject (ZMod 2) (ModuleCat.{u} K))
    [GradedObject.HasTensor X Y] [GradedObject.HasTensor Y X] (i j n : ZMod 2) (hn : i + j = n) :
    GradedObject.Monoidal.ιTensorObj X Y i j n hn ≫ (SuperVect.koszulBraiding K X Y).hom n =
      (β_ (X i) (Y j)).hom ≫
        GradedObject.Monoidal.ιTensorObj Y X j i n (by rw [add_comm]; exact hn) := by
  have h1 : (-1 : K) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two]
    exact h
  simp only [SuperVect.koszulBraiding, GradedObject.Monoidal.ι_tensorObjDesc, h1, one_pow,
    one_smul]

end SuperVectCase

end CategoryTheory.BraidedReverseSanity


namespace CategoryTheory.BraidedReverseSanity

section QuantumTraceFreeK

/-- The definition accepts `K = 0`, which is no unit and so no pivot: on `ℚ²`, acted on by its
endomorphisms, the twisted trace of the identity at `K = 0` is `0`, while `0` is not a unit of
`End(ℚ²)` and the ordinary trace of the identity, the dimension, is `2`. A trace that drops `K`
(the ordinary trace) gives `2`, not `0`.
Catalogue: qt-def-quantum-trace-2. -/
theorem quantumTrace_zero_ne_dim :
    LinearMap.quantumTrace ℚ (0 : Module.End ℚ (Fin 2 → ℚ))
        (LinearMap.id : (Fin 2 → ℚ) →ₗ[Module.End ℚ (Fin 2 → ℚ)] (Fin 2 → ℚ)) = 0 ∧
      ¬ IsUnit (0 : Module.End ℚ (Fin 2 → ℚ)) ∧
      LinearMap.trace ℚ (Fin 2 → ℚ) LinearMap.id = 2 := by
  refine ⟨?_, not_isUnit_zero, ?_⟩
  · have h0 : (LinearMap.id : (Fin 2 → ℚ) →ₗ[Module.End ℚ (Fin 2 → ℚ)] (Fin 2 → ℚ)).restrictScalars
        ℚ ∘ₗ DistribSMul.toLinearMap ℚ (Fin 2 → ℚ) (0 : Module.End ℚ (Fin 2 → ℚ)) = 0 :=
      LinearMap.ext fun _ => rfl
    rw [LinearMap.quantumTrace, h0, map_zero]
  · rw [LinearMap.trace_id, Module.finrank_fin_fun]
    norm_num

end QuantumTraceFreeK

end CategoryTheory.BraidedReverseSanity

namespace CategoryTheory.BraidedReverseSanity

universe v u₁

section NegligibleTrace

/-- The right trace of `h : A ⟶ A` is EGNO's left trace (4.8) at the object
`V = ᘁᘁA`:
`coev_V = η_{ᘁᘁA, ᘁA}`, then `a ⊗ id_{V*}` with `a = ᘁᘁh ≫ ψ_A⁻¹ : V → V** = A`, then
`ev_{V*} = ε_{ᘁA, A}`. The double dual of `h` is moved past the pivotal isomorphism by its
naturality.
Catalogue: qt-def-negligible-morphism. -/
theorem PivotalCategory.rightTrace_eq_trL {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] {A : C} (h : A ⟶ A) :
    rightTrace h = η_ (ᘁ(ᘁA)) (ᘁA) ≫
      (leftAdjointMate (leftAdjointMate h) ≫ (pivot A).inv) ▷ (ᘁA) ≫ ε_ (ᘁA) A := by
  have e : (pivot A).inv ≫ h = leftAdjointMate (leftAdjointMate h) ≫ (pivot A).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pivot_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [rightTrace, e]

/-- The right trace is cyclic: `Tr(f ≫ g) = Tr(g ≫ f)` for `f : X ⟶ Y` and `g : Y ⟶ X`, in
every pivotal category (no sphericity is used). So negligibility may be tested with `g ≫ f` in
place of `f ≫ g`.
Catalogue: qt-def-negligible-morphism. -/
theorem PivotalCategory.rightTrace_comm {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  have e : (pivot X).inv ≫ f = leftAdjointMate (leftAdjointMate f) ≫ (pivot Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pivot_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [rightTrace]
  rw [← Category.assoc (pivot X).inv, e, Category.assoc, comp_whiskerRight, Category.assoc,
    coevaluation_comp_leftAdjointMate_assoc, whisker_exchange_assoc,
    leftAdjointMate_comp_evaluation]
  simp only [comp_whiskerRight, Category.assoc]

end NegligibleTrace

end CategoryTheory.BraidedReverseSanity

namespace CategoryTheory.BraidedReverseSanity

open MonoidalCategory BraidedCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u₁ u₂ u₃

section BraidedEquivalenceTests

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- The identity functor from a braided category `C` to `C` with the opposite tensor product
`X ⊗ᵒᵖ Y = Y ⊗ X` (Mathlib's `Cᴹᵒᵖ`, braided by `c`), with the braiding as tensorator
(EGNO, Exercise 8.1.9). -/
def mopBraidedEquivalence (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : BraidedEquivalence C Cᴹᵒᵖ :=
  ⟨mopFunctor C, inferInstance, (mopEquiv C).isEquivalence_functor⟩

/-- The functor of `mopBraidedEquivalence` is the identity on objects and on morphisms. -/
theorem mopBraidedEquivalence_functor (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    (∀ X : C, ((mopBraidedEquivalence C).functor.obj X).unmop = X) ∧
      ∀ {X Y : C} (f : X ⟶ Y), ((mopBraidedEquivalence C).functor.map f).unmop = f :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The tensorator of `mopBraidedEquivalence` at `X`, `Y` is the braiding `c_{Y,X}`, and the
braiding of the target at the images of `X`, `Y` is `c_{Y,X}` as well. -/
theorem mopBraidedEquivalence_tensorator (X Y : C) :
    (μ (mopBraidedEquivalence C).functor X Y).unmop = (β_ Y X).hom ∧
      (β_ ((mopBraidedEquivalence C).functor.obj X)
        ((mopBraidedEquivalence C).functor.obj Y)).hom.unmop = (β_ Y X).hom :=
  ⟨rfl, rfl⟩

/-- The identity functor, with identity tensorator, is a braided equivalence of `C` with
itself. -/
theorem exists_braidedEquivalence_refl (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    ∃ e : BraidedEquivalence C C, e.functor = 𝟭 C ∧
      ∀ X Y : C, HEq (μ e.functor X Y) (𝟙 (X ⊗ Y)) :=
  ⟨⟨𝟭 C, inferInstance, inferInstance⟩, rfl, fun _ _ => HEq.rfl⟩

/-- Braided equivalences compose. -/
theorem BraidedEquivalence.exists_trans {E : Type u₃} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] (e : BraidedEquivalence C D) (e' : BraidedEquivalence D E) :
    ∃ e'' : BraidedEquivalence C E, e''.functor = e.functor ⋙ e'.functor :=
  ⟨⟨e.functor ⋙ e'.functor, inferInstance, inferInstance⟩, rfl⟩

/-- A braided equivalence carries the double braiding of `C` to the double braiding of `D`. -/
theorem BraidedEquivalence.map_doubleBraiding (e : BraidedEquivalence C D) (X Y : C) :
    e.functor.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      δ e.functor X Y ≫ ((β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫
        (β_ (e.functor.obj Y) (e.functor.obj X)).hom) ≫ μ e.functor X Y := by
  rw [Functor.map_comp, Functor.map_braiding, Functor.map_braiding]
  simp

/-- Braided equivalent categories are symmetric together: the double braiding of `C` is trivial
if and only if that of `D` is. -/
theorem BraidedEquivalence.symmetry_iff (e : BraidedEquivalence C D) :
    (∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ↔
      ∀ X Y : D, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro hC X' Y'
    have key : ∀ X Y : C, (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫
        (β_ (e.functor.obj Y) (e.functor.obj X)).hom = 𝟙 _ := fun X Y => by
      have h := BraidedEquivalence.map_doubleBraiding e X Y
      rw [hC, Functor.map_id] at h
      have h2 := congrArg (fun g => μ e.functor X Y ≫ g ≫ δ e.functor X Y) h
      simpa using h2.symm
    let iX := e.functor.objObjPreimageIso X'
    let iY := e.functor.objObjPreimageIso Y'
    have hn : (β_ X' Y').hom ≫ (β_ Y' X').hom =
        (iX.inv ⊗ₘ iY.inv) ≫ ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ (iX.hom ⊗ₘ iY.hom) := by
      simp
    rw [hn, key]
    simp
  · intro hD X Y
    apply e.functor.map_injective
    rw [BraidedEquivalence.map_doubleBraiding, hD]
    simp

/-- The identity functor with identity tensorator is a braided equivalence from `C` to `C` with
the reverse braiding exactly when `C` is symmetric. -/
theorem exists_braidedEquivalence_rev_id_iff (C : Type u₁) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] :
    (∃ e : BraidedEquivalence C (Rev C), e.functor = toRev C ∧
        ∀ X Y : C, HEq (μ e.functor X Y) (𝟙 (X ⊗ Y))) ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · rintro ⟨⟨F, B, E⟩, h, hμ⟩ X Y
    dsimp only at h hμ
    subst h
    have h1 : μ (toRev C) X Y ≫ (β_ X Y).hom = (β_ Y X).inv ≫ μ (toRev C) Y X :=
      Functor.Braided.braided (F := toRev C) X Y
    have hXY : μ (toRev C) X Y = 𝟙 (X ⊗ Y) := eq_of_heq (hμ X Y)
    have hYX : μ (toRev C) Y X = 𝟙 (Y ⊗ X) := eq_of_heq (hμ Y X)
    rw [hXY, hYX] at h1
    have h2 : (β_ X Y).hom = (β_ Y X).inv := (Category.id_comp _).symm.trans
      (h1.trans (Category.comp_id _))
    rw [h2, Iso.inv_hom_id]
  · intro hC
    have h2 : ∀ X Y : C, (β_ X Y).hom = (β_ Y X).inv := fun X Y => by
      rw [← cancel_mono (β_ Y X).hom, hC, Iso.inv_hom_id]
    refine ⟨⟨toRev C, @Functor.Braided.mk C _ _ _ (Rev C) _ _ _ (toRev C)
      (inferInstanceAs (𝟭 C).Monoidal) fun X Y => ?_, inferInstanceAs (𝟭 C).IsEquivalence⟩,
      rfl, fun _ _ => HEq.rfl⟩
    exact (Category.id_comp _).trans ((h2 X Y).trans (Category.comp_id _).symm)

end BraidedEquivalenceTests

open SwapRev in
/-- The identity functor with identity tensorator is not a braided equivalence from `VecK4` to
its reverse: the double braiding of the degrees `(-1, 1)` and `(1, -1)` is `-1`. -/
theorem not_exists_braidedEquivalence_vecK4_rev_id :
    ¬ ∃ e : BraidedEquivalence VecK4 (Rev VecK4),
      e.functor = toRev VecK4 ∧ ∀ X Y : VecK4, HEq (μ e.functor X Y) (𝟙 (X ⊗ Y)) := by
  rw [exists_braidedEquivalence_rev_id_iff]
  intro h
  have hne : (1 : ℤˣ) ≠ -1 := fun h => by simpa using congrArg Units.val h
  have h' := congrArg v (h ⟨(-1, 1)⟩ ⟨(1, -1)⟩)
  change (bQ (-1, 1) (1, -1) : ℚ) * (bQ (1, -1) (-1, 1) : ℚ) = 1 at h'
  norm_num [bQ, bZ, hne] at h'

open SwapRev in
/-- `VecK4` is braided equivalent to no symmetric category, whatever the functor and its
tensorator. -/
theorem isEmpty_braidedEquivalence_vecK4_of_symmetric (D : Type u₂) [Category.{0} D]
    [MonoidalCategory D] [SymmetricCategory D] : IsEmpty (BraidedEquivalence VecK4 D) := by
  refine ⟨fun e => ?_⟩
  have h := (BraidedEquivalence.symmetry_iff e).2 (fun X Y => SymmetricCategory.symmetry X Y)
  have hne : (1 : ℤˣ) ≠ -1 := fun h => by simpa using congrArg Units.val h
  have h' := congrArg v (h ⟨(-1, 1)⟩ ⟨(1, -1)⟩)
  change (bQ (-1, 1) (1, -1) : ℚ) * (bQ (1, -1) (-1, 1) : ℚ) = 1 at h'
  norm_num [bQ, bZ, hne] at h'


open SwapRev in
/-- `VecK4` is nevertheless braided equivalent to its reverse, through the swap of the two
factors of the grading: the notion depends on the functor and its tensorator, not only on the
two categories. -/
theorem exists_braidedEquivalence_vecK4_rev_swap :
    ∃ e : BraidedEquivalence VecK4 (Rev VecK4), ∀ a c : ℤˣ,
      e.functor.obj (⟨(a, c)⟩ : VecK4) = (⟨(c, a)⟩ : VecK4) :=
  ⟨vecK4SwapRev, fun _ _ => rfl⟩

open SwapRev in
/-- The scalars behind the last two tests, at the degrees `X = (-1, 1)` and `Y = (1, -1)`: the
braiding `c_{X,Y}` of `VecK4` is `-1`, the reverse braiding `c̄_{X,Y}` is `1` (so the identity
functor with identity tensorator does not carry one to the other), and the reverse braiding of
the swapped degrees is `-1` (as the swap, with identity tensorator, requires). -/
theorem vecK4_rev_braiding_values :
    v (β_ (⟨(-1, 1)⟩ : VecK4) ⟨(1, -1)⟩).hom = -1 ∧
      v (β_ ((toRev VecK4).obj ⟨(-1, 1)⟩) ((toRev VecK4).obj ⟨(1, -1)⟩)).hom = 1 ∧
      v (β_ (vecK4SwapRev.functor.obj ⟨(-1, 1)⟩) (vecK4SwapRev.functor.obj ⟨(1, -1)⟩)).hom = -1 := by
  have hne : (1 : ℤˣ) ≠ -1 := fun h => by simpa using congrArg Units.val h
  refine ⟨?_, ?_, ?_⟩
  · change (bQ (-1, 1) (1, -1) : ℚ) = -1
    norm_num [bQ, bZ]
  · change (((bQ (1, -1) (-1, 1))⁻¹ : ℚˣ) : ℚ) = 1
    norm_num [bQ, bZ, hne]
  · change (((bQ (-1, 1) (1, -1))⁻¹ : ℚˣ) : ℚ) = -1
    norm_num [bQ, bZ]

section Linear

variable (k : Type) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] (D : Type u₂) [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- Link with the `k`-linear relation `TensorCat.IsBraidedEquivalent` of the tensor category
files: two braided `k`-linear monoidal categories are related by it exactly when some braided
monoidal equivalence between them is a tensor functor. -/
theorem isBraidedEquivalent_iff_exists_braidedEquivalence :
    TensorCat.IsBraidedEquivalent k C D ↔
      ∃ e : BraidedEquivalence C D, TensorCat.IsTensorFunctor k e.functor :=
  ⟨fun ⟨F, hB, hT, hE⟩ => ⟨⟨F, hB, hE⟩, hT⟩,
    fun ⟨e, hT⟩ => ⟨e.functor, e.braided, hT, e.isEquivalence⟩⟩

end Linear

end CategoryTheory.BraidedReverseSanity
