import Canon.Lemmas.DerivedGeometry.EtaleLift.HomotopyTest
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The split extension of a dg algebra by a module over an augmentation

For a commutative dg algebra `B` with an augmentation `ε : B → T` that is zero outside degree zero
and on boundaries, and a `T`-module `N`, the algebra `B ⊕ N[j]` is a split square-zero extension
of `B`.  A test `D` of degree `j` is a section `x ↦ (x, D x)` of its projection, which agrees with
the zero section on the source of the test, and the map to `T ⊕ N[j]` carries it to the map of the
test.

## Main definitions

* `DerivedGeometry.augmentedShift hε₀ hεd N j`: the extension, with `augmentedShiftBase` its zero
  section, `augmentedShiftFst` its projection and `augmentedShiftMap` the map to `T ⊕ N[j]`.
* `DerivedGeometry.testSection`: the section of a test.

## Main results

* `DerivedGeometry.testSection_map`: it goes to the map of the test.
* `DerivedGeometry.augmentedShiftBase_map_apply`: the zero section goes to the augmentation.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B : CommDGAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T]

/-- A `T`-module, on which `B` acts through an augmentation from both sides. -/
def AugmentedModule (_ : B.obj.carrier →ₐ[k] T) (N : Type u) : Type u :=
  N

namespace AugmentedModule

variable {ε : B.obj.carrier →ₐ[k] T} {N : Type u} [AddCommGroup N] [Module k N] [Module T N]

instance : AddCommGroup (AugmentedModule ε N) := inferInstanceAs (AddCommGroup N)

instance : Module k (AugmentedModule ε N) := inferInstanceAs (Module k N)

instance : Module T (AugmentedModule ε N) := inferInstanceAs (Module T N)

instance : Module B.obj.carrier (AugmentedModule ε N) :=
  Module.compHom _ ε.toRingHom

instance : Module B.obj.carrierᵐᵒᵖ (AugmentedModule ε N) :=
  Module.compHom _ (ε.toRingHom.fromOpposite fun _ _ => mul_comm _ _)

omit [Module k N] in
theorem smul_def (b : B.obj.carrier) (n : AugmentedModule ε N) : b • n = ε b • n :=
  rfl

omit [Module k N] in
theorem op_smul_def (b : B.obj.carrier) (n : AugmentedModule ε N) :
    MulOpposite.op b • n = ε b • n :=
  rfl

instance : SMulCommClass B.obj.carrier B.obj.carrierᵐᵒᵖ (AugmentedModule ε N) where
  smul_comm a b n := smul_comm (ε a) (ε b.unop) n

variable (ε) in
/-- An element of the module. -/
def of : N →ₗ[k] AugmentedModule ε N :=
  LinearMap.id

variable [IsScalarTower k T N]

instance : IsScalarTower k T (AugmentedModule ε N) := inferInstanceAs (IsScalarTower k T N)

instance : IsScalarTower k B.obj.carrier (AugmentedModule ε N) where
  smul_assoc c b n := by
    rw [smul_def, smul_def, map_smul, smul_assoc]

instance : IsScalarTower k B.obj.carrierᵐᵒᵖ (AugmentedModule ε N) where
  smul_assoc c b n := by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    rw [← MulOpposite.op_smul, op_smul_def, op_smul_def, map_smul, smul_assoc]

end AugmentedModule

variable (ε : B.obj.carrier →ₐ[k] T) (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
  [IsScalarTower k T N] (j : ℤ)

/-- The elements of degree `n`. -/
def augmentedDeg (n : ℤ) : Submodule k (TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)) where
  carrier := {x | x.fst ∈ B.obj.deg n ∧ (n ≠ j → x.snd = 0)}
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' {x y} hx hy :=
    ⟨by rw [fst_add]; exact add_mem hx.1 hy.1, fun h => by simp [hx.2 h, hy.2 h]⟩
  smul_mem' c x hx :=
    ⟨by rw [fst_smul]; exact Submodule.smul_mem _ c hx.1, fun h => by simp [hx.2 h]⟩

/-- The part of degree `n`. -/
noncomputable def augmentedComponent (n : ℤ) :
    TrivSqZeroExt B.obj.carrier (AugmentedModule ε N) →ₗ[k]
      TrivSqZeroExt B.obj.carrier (AugmentedModule ε N) where
  toFun x := inl (decompose B.obj.deg x.fst n : B.obj.carrier) + inr (if n = j then x.snd else 0)
  map_add' x y := by ext <;> split_ifs <;> simp [*]
  map_smul' c x := by
    ext
    · simp [decompose_smul, DirectSum.smul_apply]
    · split_ifs <;> simp [*]

variable {ε N j}

omit [Module T N] [IsScalarTower k T N] in
theorem augmentedComponent_of_mem {n m : ℤ} {x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)}
    (hx : x ∈ augmentedDeg ε N j m) :
    augmentedComponent ε N j n x = if m = n then x else 0 := by
  ext
  · by_cases h : m = n
    · subst h
      simp [augmentedComponent, decompose_of_mem_same _ hx.1]
    · simp [augmentedComponent, h, decompose_of_mem_ne _ hx.1 h]
  · by_cases h : m = n
    · subst h
      by_cases h0 : m = j <;> simp [augmentedComponent, h0]
      exact (hx.2 h0).symm
    · by_cases h0 : n = j
      · subst h0
        simp [augmentedComponent, h, hx.2 h]
      · simp [augmentedComponent, h, h0]

omit [Module T N] [IsScalarTower k T N] in
theorem isInternal_augmentedDeg : DirectSum.IsInternal (augmentedDeg ε N j) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (m) (_ : m ≠ n), augmentedDeg ε N j m) ≤
        LinearMap.ker (augmentedComponent ε N j n) :=
      iSup₂_le fun m hm y hy => by
        rw [LinearMap.mem_ker, augmentedComponent_of_mem hy, if_neg hm]
    have h := LinearMap.mem_ker.1 (hle hx')
    rwa [augmentedComponent_of_mem hx, if_pos rfl] at h
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [← inl_fst_add_inr_snd_eq x]
    refine add_mem ?_ (Submodule.mem_iSup_of_mem j ⟨by simp, fun h => absurd rfl h⟩)
    induction x.fst using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => rw [inl_zero]; exact zero_mem _
    | add a b ha hb => rw [inl_add]; exact add_mem ha hb
    | @homogeneous n a => exact Submodule.mem_iSup_of_mem n ⟨by simp, fun _ => snd_inl _ _⟩

variable (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)

variable (N j) in
omit [IsScalarTower k T N] in
include hε₀ in
theorem augmentedDeg_gradedMonoid : SetLike.GradedMonoid (augmentedDeg ε N j) where
  one_mem := ⟨by simpa using SetLike.one_mem_graded B.obj.deg, fun _ => rfl⟩
  mul_mem m n x y hx hy := by
    refine ⟨by rw [fst_mul]; exact SetLike.mul_mem_graded hx.1 hy.1, fun h => ?_⟩
    rw [snd_mul, AugmentedModule.smul_def, AugmentedModule.op_smul_def]
    have e₁ : ε x.fst • y.snd = 0 := by
      by_cases hm : m = 0
      · rw [hy.2 (by omega), smul_zero]
      · rw [hε₀ m hm _ hx.1, zero_smul]
    have e₂ : ε y.fst • x.snd = 0 := by
      by_cases hn : n = 0
      · rw [hx.2 (by omega), smul_zero]
      · rw [hε₀ n hn _ hy.1, zero_smul]
    rw [e₁, e₂, add_zero]

variable (N j) in
/-- The grading. -/
@[reducible]
noncomputable def augmentedGradedAlgebra : GradedAlgebra (augmentedDeg ε N j) :=
  { augmentedDeg_gradedMonoid N j hε₀ with
    toDecomposition := isInternal_augmentedDeg.chooseDecomposition }

variable (N j) in
/-- The algebra `B ⊕ N[j]`. -/
noncomputable def augmentedShift : CommDGAlgCat.{u} k where
  obj :=
    { carrier := TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)
      deg := augmentedDeg ε N j
      gradedAlgebra := augmentedGradedAlgebra N j hε₀
      d :=
        { toFun := fun x => inl (B.obj.d x.fst)
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      d_mem := fun hx => ⟨by simpa using B.obj.d_mem hx.1, fun _ => snd_inl _ _⟩
      d_d := fun x => by simp [B.obj.d_d]
      d_mul := fun {m x} y hx => by
        ext
        · simpa using B.obj.d_mul y.fst hx.1
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, snd_add, snd_smul, snd_mul, snd_inl, fst_inl,
            AugmentedModule.smul_def, AugmentedModule.op_smul_def, hεd, zero_smul, smul_zero,
            add_zero] }
  property := fun {m n} x y hx hy => by
    ext
    · simpa using B.property hx.1 hy.1
    · simp only [snd_smul, snd_mul, AugmentedModule.smul_def, AugmentedModule.op_smul_def]
      by_cases hm : m = 0
      · simp [hm, add_comm]
      by_cases hn : n = 0
      · simp [hn, add_comm]
      · simp [hε₀ m hm _ hx.1, hε₀ n hn _ hy.1]

/-- The zero section. -/
noncomputable def augmentedShiftBase : B ⟶ augmentedShift N j hε₀ hεd :=
  ObjectProperty.homMk
    { toAlgHom := inlAlgHom k B.obj.carrier (AugmentedModule ε N)
      map_mem := fun {n x} hx => ⟨(fst_inl (AugmentedModule ε N) x).symm ▸ hx, fun _ => snd_inl _ _⟩
      map_d := fun x => by
        show (inl (B.obj.d x) : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)) =
          inl (B.obj.d (inl x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)).fst)
        rw [fst_inl] }

/-- The projection. -/
noncomputable def augmentedShiftFst : augmentedShift N j hε₀ hεd ⟶ B :=
  ObjectProperty.homMk
    { toAlgHom := fstHom k B.obj.carrier (AugmentedModule ε N)
      map_mem := fun hx => hx.1
      map_d := fun x => fst_inl (AugmentedModule ε N)
        (B.obj.d (x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)).fst) }

theorem augmentedShiftBase_fst :
    augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd ≫ augmentedShiftFst hε₀ hεd = 𝟙 B :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    show (inl x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)).fst = x from fst_inl _ x))

/-- The kernel of the projection squares to zero. -/
theorem augmentedShiftFst_mul_eq_zero (x y : (augmentedShift N j hε₀ hεd).obj.carrier)
    (hx : (augmentedShiftFst hε₀ hεd).hom.toAlgHom x = 0)
    (hy : (augmentedShiftFst hε₀ hεd).hom.toAlgHom y = 0) : x * y = 0 := by
  have key : ∀ a b : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N),
      a.fst = 0 → b.fst = 0 → a * b = 0 := fun a b ha hb => by
    ext
    · simp [ha]
    · simp [ha, hb]
  exact key x y hx hy

variable {R : CommDGAlgCat.{u} k} {φ : R ⟶ B} {D : B.obj.carrier →ₗ[k] N}
  (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0)

omit [IsScalarTower k T N] in
include hD in
theorem test_map_one : D 1 = 0 := by
  have h₁ := hD.leibniz 1 1
  rw [one_mul, map_one ε, one_smul] at h₁
  exact left_eq_add.1 h₁

/-- The map `x ↦ (x, D x)`. -/
noncomputable def testSectionAlgHom :
    B.obj.carrier →ₐ[k] TrivSqZeroExt B.obj.carrier (AugmentedModule ε N) :=
  AlgHom.ofLinearMap
    { toFun := fun x => inl x + inr (AugmentedModule.of ε (D x))
      map_add' := fun x y => by
        ext <;> simp
      map_smul' := fun c x => by
        ext <;> simp }
    (by
      ext
      · simp
      · simp [test_map_one hD])
    (fun x y => by
      ext
      · simp
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, snd_add, snd_mul, snd_inl, snd_inr, fst_add,
          fst_inl, fst_inr, add_zero, zero_add, AugmentedModule.smul_def,
          AugmentedModule.op_smul_def]
        exact hD.leibniz x y)

theorem testSectionAlgHom_apply (x : B.obj.carrier) :
    testSectionAlgHom hD x = inl x + inr (AugmentedModule.of ε (D x)) :=
  rfl

theorem fst_testSectionAlgHom (x : B.obj.carrier) : (testSectionAlgHom hD x).fst = x := by
  rw [testSectionAlgHom_apply, fst_add, fst_inl, fst_inr, add_zero]

theorem snd_testSectionAlgHom (x : B.obj.carrier) :
    (testSectionAlgHom hD x).snd = AugmentedModule.of ε (D x) := by
  rw [testSectionAlgHom_apply, snd_add, snd_inl, snd_inr, zero_add]

/-- The section of a test. -/
noncomputable def testSection : B ⟶ augmentedShift N j hε₀ hεd :=
  ObjectProperty.homMk
    { toAlgHom := testSectionAlgHom hD
      map_mem := fun {n x} hx =>
        ⟨(fst_testSectionAlgHom hD x).symm ▸ hx, fun h => (snd_testSectionAlgHom hD x).trans
          ((congrArg (AugmentedModule.of ε) (hD.eq_zero_of_ne n h x hx)).trans (map_zero _))⟩
      map_d := fun x => by
        show testSectionAlgHom hD (B.obj.d x) =
          inl (B.obj.d (testSectionAlgHom hD x).fst)
        rw [testSectionAlgHom_apply, testSectionAlgHom_apply, hDd, map_zero, inr_zero, add_zero,
          fst_add, fst_inl, fst_inr, add_zero] }

theorem testSection_fst :
    testSection hε₀ hεd hD hDd ≫ augmentedShiftFst hε₀ hεd = 𝟙 B :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => by
    show (testSectionAlgHom hD x).fst = x
    rw [testSectionAlgHom_apply, fst_add, fst_inl, fst_inr, add_zero]))

/-- On the source of the test its section is the zero section. -/
theorem comp_testSection :
    φ ≫ testSection hε₀ hεd hD hDd = φ ≫ augmentedShiftBase hε₀ hεd :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => by
    show testSectionAlgHom hD (φ.hom.toAlgHom r) =
      (inl (φ.hom.toAlgHom r) : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N))
    rw [testSectionAlgHom_apply, hD.map_image, map_zero, inr_zero, add_zero]))

variable [Module Tᵐᵒᵖ N] [IsCentralScalar T N]

/-- The inclusion of the module in `T ⊕ N`. -/
noncomputable def augmentedInr : AugmentedModule ε N →ₗ[k] TrivSqZeroExt T N where
  toFun x := inr (show N from x)
  map_add' x y := inr_add T (show N from x) (show N from y)
  map_smul' c x := inr_smul T c (show N from x)

omit [IsScalarTower k T N] [IsCentralScalar T N] in
theorem augmentedInr_mul_augmentedInr (x y : AugmentedModule ε N) :
    augmentedInr x * augmentedInr y = 0 :=
  inr_mul_inr T (show N from x) (show N from y)

theorem augmentedInr_smul (b : B.obj.carrier) (x : AugmentedModule ε N) :
    augmentedInr (b • x) = ((inlAlgHom k T N).comp ε) b * augmentedInr x :=
  (inl_mul_inr (ε b) (show N from x)).symm

theorem augmentedInr_op_smul (b : B.obj.carrier) (x : AugmentedModule ε N) :
    augmentedInr (MulOpposite.op b • x) = augmentedInr x * ((inlAlgHom k T N).comp ε) b :=
  (congrArg inr (op_smul_eq_smul (ε b) (show N from x)).symm).trans
    (inr_mul_inl (ε b) (show N from x)).symm

/-- The algebra map to `T ⊕ N`. -/
noncomputable def augmentedAlgHom :
    TrivSqZeroExt B.obj.carrier (AugmentedModule ε N) →ₐ[k] TrivSqZeroExt T N :=
  TrivSqZeroExt.lift ((inlAlgHom k T N).comp ε) augmentedInr
    augmentedInr_mul_augmentedInr augmentedInr_smul augmentedInr_op_smul

theorem augmentedAlgHom_inl_add_inr (b : B.obj.carrier) (x : AugmentedModule ε N) :
    augmentedAlgHom (inl b + inr x) = inl (ε b) + inr (show N from x) := by
  rw [map_add, augmentedAlgHom, TrivSqZeroExt.lift_apply_inl, TrivSqZeroExt.lift_apply_inr]
  rfl

theorem augmentedAlgHom_apply (x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)) :
    augmentedAlgHom x = inl (ε x.fst) + inr (show N from x.snd) := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  exact augmentedAlgHom_inl_add_inr _ _

theorem fst_augmentedAlgHom (x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)) :
    (augmentedAlgHom x).fst = ε x.fst := by
  rw [augmentedAlgHom_apply, fst_add, fst_inl, fst_inr, add_zero]

theorem snd_augmentedAlgHom (x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)) :
    (augmentedAlgHom x).snd = (show N from x.snd) := by
  rw [augmentedAlgHom_apply, snd_add, snd_inl, snd_inr, zero_add]

variable (N j) in
/-- The map to `T ⊕ N[j]`. -/
noncomputable def augmentedShiftMap : augmentedShift N j hε₀ hεd ⟶ squareZeroShift k T N j :=
  ObjectProperty.homMk
    { toAlgHom := augmentedAlgHom
      map_mem := fun {n x} hx => ⟨fun h => (fst_augmentedAlgHom x).trans (hε₀ n h _ hx.1),
        fun h => (snd_augmentedAlgHom x).trans (hx.2 h)⟩
      map_d := fun x => by
        show augmentedAlgHom
          (inl (B.obj.d (x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)).fst)) = 0
        rw [augmentedAlgHom, TrivSqZeroExt.lift_apply_inl, AlgHom.comp_apply, hεd, map_zero] }

/-- The section of a test goes to the map of the test. -/
theorem testSection_map :
    testSection hε₀ hεd hD hDd ≫ augmentedShiftMap N j hε₀ hεd = testHom hε₀ hεd hD hDd :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => by
    refine Eq.trans ?_ (testHom_apply hε₀ hεd hD hDd x).symm
    exact (congrArg augmentedAlgHom (testSectionAlgHom_apply hD x)).trans
      (augmentedAlgHom_inl_add_inr _ _)))

/-- The zero section goes to the augmentation. -/
theorem augmentedShiftBase_map_apply (x : B.obj.carrier) :
    (augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd ≫
        augmentedShiftMap N j hε₀ hεd).hom.toAlgHom x = (inl (ε x) : TrivSqZeroExt T N) := by
  show augmentedAlgHom (inl x : TrivSqZeroExt B.obj.carrier (AugmentedModule ε N)) = inl (ε x)
  rw [augmentedAlgHom, TrivSqZeroExt.lift_apply_inl]
  rfl

end DerivedGeometry
