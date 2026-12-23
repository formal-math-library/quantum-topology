import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

namespace CategoryTheory.Triangulated.TStructure.Sanity

open Limits ZeroObject Pretriangulated Pretriangulated.Opposite

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- Translating by `1`: `X` is `≤ 0` for `t.shift 1` iff `X⟦1⟧` is `≤ 0` for `t`. -/
theorem shift_one_isLE_zero_iff (X : C) :
    (t.shift 1).IsLE X 0 ↔ t.IsLE (X⟦(1 : ℤ)⟧) 0 := by
  rw [t.isLE_shift_iff X 1 1 0 (by omega)]
  have e : (t.shift 1).le 0 = t.le 1 := by
    show t.le (0 + 1) = t.le 1
    rw [zero_add]
  exact ⟨fun h => ⟨by rw [← e]; exact h.le⟩, fun h => ⟨by rw [e]; exact h.le⟩⟩

/-- In the derived category, the complex `X[-n]` concentrated in degree `n` lies in the heart of
the standard t-structure translated by `n`. -/
theorem derived_single_mem_heart_shift {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (n : ℤ) (X : A) :
    ((DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).shift n).heart
      ((DerivedCategory.singleFunctor A n).obj X) := by
  refine ((TStructure.shift _ n).mem_heart_iff _).2 ⟨⟨?_⟩, ⟨?_⟩⟩
  · show DerivedCategory.TStructure.t.le (0 + n) _
    rw [zero_add]
    exact DerivedCategory.TStructure.t.le_of_isLE _ n
  · show DerivedCategory.TStructure.t.ge (0 + n) _
    rw [zero_add]
    exact DerivedCategory.TStructure.t.ge_of_isGE _ n

/-- The heart of the dual t-structure is the opposite of the heart. -/
theorem op_heart_op_iff (X : C) : t.op.heart (Opposite.op X) ↔ t.heart X := by
  show t.ge (-0) X ∧ t.le (-0) X ↔ t.le 0 X ∧ t.ge 0 X
  rw [neg_zero]
  exact And.comm

/-- `(op X)⟦1⟧ = op (X⟦-1⟧)` is `≤ 0` for the dual t-structure iff `X` is `≥ -1` for `t`. -/
theorem op_isLE_shift_one_iff (X : C) :
    t.op.IsLE ((Opposite.op X)⟦(1 : ℤ)⟧) 0 ↔ t.IsGE X (-1) := by
  rw [t.op.isLE_shift_iff _ 1 1 0 (by omega)]
  exact ⟨fun h => ⟨h.le⟩, fun h => ⟨h.ge⟩⟩

/-- There is no nonzero morphism from `P^{≤a}` to `P^{>a}`. -/
theorem hom_eq_zero_of_le_of_gt (a : ℤ) {X Y : C} (f : X ⟶ Y) (hX : t.le a X)
    (hY : t.gt a Y) : f = 0 :=
  t.zero_of_isLE_of_isGE f a (a + 1) (by omega) ⟨hX⟩ ⟨hY⟩

/-- There is no nonzero morphism from `P^{<a}` to `P^{≥a}`. -/
theorem hom_eq_zero_of_lt_of_ge (a : ℤ) {X Y : C} (f : X ⟶ Y) (hX : t.lt a X)
    (hY : t.ge a Y) : f = 0 :=
  t.zero_of_isLE_of_isGE f (a - 1) a (by omega) ⟨hX⟩ ⟨hY⟩

/-- Mathlib's `τ<a` lands in `P^{<a}`. -/
theorem truncLT_obj_mem_lt (a : ℤ) (X : C) : t.lt a ((t.truncLT a).obj X) :=
  t.le_of_isLE _ _

/-- Mathlib's `τ>a` lands in `P^{>a}`. -/
theorem truncGT_obj_mem_gt (a : ℤ) (X : C) : t.gt a ((t.truncGT a).obj X) :=
  t.ge_of_isGE _ _

/-- The t-structure in which every object is `≤ 0` (and only zero objects are `≥ 1`). -/
noncomputable def tTop : TStructure C where
  le _ := ⊤
  ge _ := fun X => IsZero X
  le_isClosedUnderIsomorphisms _ := ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun e h => h.of_iso e.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ a _ _ _ hX := (shiftFunctor C a).map_isZero hX
  zero' _ _ _ _ hY := hY.eq_of_tgt _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one A :=
    ⟨A, 0, trivial, isZero_zero C, 𝟙 A, 0, 0, contractible_distinguished A⟩

/-- The t-structure in which every object is `≥ 0` (and only zero objects are `≤ 0`). -/
noncomputable def tBot : TStructure C where
  le _ := fun X => IsZero X
  ge _ := ⊤
  le_isClosedUnderIsomorphisms _ := ⟨fun e h => h.of_iso e.symm⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun _ _ => trivial⟩
  le_shift _ a _ _ _ hX := (shiftFunctor C a).map_isZero hX
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ _ hX _ := hX.eq_of_src _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one A :=
    ⟨0, A, isZero_zero C, trivial, 0, 𝟙 A, 0, contractible_distinguished₁ A⟩

/-- The standard t-structure on the derived category of an abelian category is
non-degenerate. -/
theorem derived_isNonDegenerate {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).IsNonDegenerate where
  isZero_of_forall_le X hX := by
    have h0 : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor A i).obj X) := fun i =>
      (DerivedCategory.isLE_iff X (i - 1)).1 ⟨hX (i - 1)⟩ i (by omega)
    have : X.IsGE 0 := (DerivedCategory.isGE_iff X 0).2 fun i _ => h0 i
    have : X.IsLE (-1) := (DerivedCategory.isLE_iff X (-1)).2 fun i _ => h0 i
    exact DerivedCategory.TStructure.t.isZero X (-1) 0
  isZero_of_forall_ge X hX := by
    have h0 : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor A i).obj X) := fun i =>
      (DerivedCategory.isGE_iff X (i + 1)).1 ⟨hX (i + 1)⟩ i (by omega)
    have : X.IsGE 0 := (DerivedCategory.isGE_iff X 0).2 fun i _ => h0 i
    have : X.IsLE (-1) := (DerivedCategory.isLE_iff X (-1)).2 fun i _ => h0 i
    exact DerivedCategory.TStructure.t.isZero X (-1) 0

/-- Non-instance: if `C` has a nonzero object, the t-structure with `⋂ P^{≤n} = C` is degenerate. -/
theorem not_isNonDegenerate_tTop (X : C) (hX : ¬ IsZero X) :
    ¬ (tTop : TStructure C).IsNonDegenerate := fun _ =>
  hX (IsNonDegenerate.isZero_of_forall_le (t := tTop) X fun _ => trivial)

/-- Non-instance: if `C` has a nonzero object, the t-structure with `⋂ P^{≥n} = C` is degenerate. -/
theorem not_isNonDegenerate_tBot (X : C) (hX : ¬ IsZero X) :
    ¬ (tBot : TStructure C).IsNonDegenerate := fun _ =>
  hX (IsNonDegenerate.isZero_of_forall_ge (t := tBot) X fun _ => trivial)

/-- `A[1]` lies in `P_b^{≤0}`. -/
theorem shift_one_mem_shiftsExtensionClosure_Iic (A : ObjectProperty C) (X : C) (hX : A X) :
    A.shiftsExtensionClosure (Set.Iic 0) (X⟦(1 : ℤ)⟧) := fun Q _ _ hgen => by
  simpa only [neg_neg] using hgen (-1) (Set.mem_Iic.2 (by omega)) X hX

/-- `P_b^I` is stable under extensions. -/
theorem shiftsExtensionClosure_ext (A : ObjectProperty C) (I : Set ℤ) (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : A.shiftsExtensionClosure I T.obj₁)
    (h₃ : A.shiftsExtensionClosure I T.obj₃) : A.shiftsExtensionClosure I T.obj₂ :=
  fun Q _ _ hgen => Q.ext_of_isTriangulatedClosed₂ T hT (h₁ Q ‹_› ‹_› hgen) (h₃ Q ‹_› ‹_› hgen)

/-- For the heart of a t-structure, `P_b^{≤0}` is contained in `P^{≤0}`. -/
theorem shiftsExtensionClosure_heart_Iic_le :
    t.heart.shiftsExtensionClosure (Set.Iic 0) ≤ t.le 0 := fun X hX => by
  refine hX (t.le 0) inferInstance (ObjectProperty.IsTriangulatedClosed₂.mk' (P := t.le 0)
    fun T hT h₁ h₃ => (t.isLE₂ T hT 0 ⟨h₁⟩ ⟨h₃⟩).le) ?_
  intro i hi Y hY
  have : t.IsLE Y 0 := ((t.mem_heart_iff Y).1 hY).1
  have : t.IsLE (Y⟦-i⟧) i := t.isLE_shift Y 0 (-i) i (by omega)
  exact (t.isLE_of_le (Y⟦-i⟧) i 0 (Set.mem_Iic.1 hi)).le

section Homology

variable [IsTriangulated C]

/-- For `X` in the heart, `H^n(X[-n]) ≅ X`. -/
theorem homology_shift_neg_iso_of_heart (n : ℤ) (X : C) (hX : t.heart X) :
    Nonempty (((t.homology n).obj (X⟦-n⟧)).obj ≅ X) := by
  have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
  have : t.IsGE X 0 := ((t.mem_heart_iff X).1 hX).2
  exact ⟨(t.truncGELE 0 0).mapIso ((shiftFunctorCompIsoId C (-n) n (by omega)).app X) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X)) ≪≫ (asIso ((t.truncGEπ 0).app X)).symm⟩

/-- For `X` in the heart, `H^1 X = 0`. -/
theorem isZero_homology_one_of_heart (X : C) (hX : t.heart X) :
    IsZero ((t.homology 1).obj X).obj := by
  have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
  have : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
  exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by omega) ((t.truncLE 0).obj (X⟦(1 : ℤ)⟧))

end Homology

/-- Non-instance: `⟦1⟧` is not left t-exact as soon as the heart has a nonzero object. -/
theorem not_isLeftTExactMulti_shift_one (X : C) (hX : t.heart X) (h0 : ¬ IsZero X) :
    ¬ IsLeftTExactMulti (fun _ : Unit => t) t
      (Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (1 : ℤ)) := fun h => by
  have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
  have : t.IsGE (X⟦(1 : ℤ)⟧) 0 := ⟨h (fun _ => X) fun _ => ((t.mem_heart_iff X).1 hX).2.ge⟩
  have : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
  exact h0 (((shiftFunctor C (-1 : ℤ)).map_isZero (t.isZero (X⟦(1 : ℤ)⟧) (-1) 0)).of_iso
    ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app X).symm)

/-- Non-instance: `⟦-1⟧` is not right t-exact as soon as the heart has a nonzero object. -/
theorem not_isRightTExactMulti_shift_neg_one (X : C) (hX : t.heart X) (h0 : ¬ IsZero X) :
    ¬ IsRightTExactMulti (fun _ : Unit => t) t
      (Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (-1 : ℤ)) := fun h => by
  have : t.IsGE X 0 := ((t.mem_heart_iff X).1 hX).2
  have : t.IsLE (X⟦(-1 : ℤ)⟧) 0 := ⟨h (fun _ => X) fun _ => ((t.mem_heart_iff X).1 hX).1.le⟩
  have : t.IsGE (X⟦(-1 : ℤ)⟧) 1 := t.isGE_shift X 0 (-1) 1
  exact h0 (((shiftFunctor C (1 : ℤ)).map_isZero (t.isZero (X⟦(-1 : ℤ)⟧) 0 1)).of_iso
    ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app X).symm)

section Comparison

/-- No comparison datum (1.3.20.1) exists for `⟦1⟧`, which is not left t-exact (whatever its shift
datum). -/
theorem isEmpty_leftTExactComparison_shift_one (X : C) (hX : t.heart X) (h0 : ¬ IsZero X)
    (K : Unit → C) [(Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (1 : ℤ)).CommShiftMultiInt] :
    IsEmpty (LeftTExactComparison (fun _ : Unit => t) t
      (Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (1 : ℤ)) K) :=
  ⟨fun c => not_isLeftTExactMulti_shift_one t X hX h0 c.isLeftTExact⟩

/-- No comparison datum (1.3.20.4) exists for `⟦-1⟧`, which is not right t-exact (whatever its
shift datum). -/
theorem isEmpty_rightTExactComparison_shift_neg_one (X : C) (hX : t.heart X)
    (h0 : ¬ IsZero X) (K : Unit → C)
    [(Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (-1 : ℤ)).CommShiftMultiInt] :
    IsEmpty (RightTExactComparison (fun _ : Unit => t) t
      (Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (-1 : ℤ)) K) :=
  ⟨fun c => not_isRightTExactMulti_shift_neg_one t X hX h0 c.isRightTExact⟩

/-- The constant multifunctor with value `0` is exact in each variable, for any shift
datum. -/
theorem const_zero_isTriangulatedInEachVariable
    [((Functor.const (Unit → C)).obj (0 : C)).CommShiftMultiInt] :
    ((Functor.const (Unit → C)).obj (0 : C)).IsTriangulatedInEachVariable :=
  fun _ _ _ _ _ _ _ _ _ => (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2
    (inferInstanceAs (IsIso (𝟙 (0 : C))))

/-- Non-instance: the constant multifunctor at a nonzero object `X` is not exact in its variable,
whatever its shift datum (it sends the distinguished triangle `0 → 0 → 0 → 0⟦1⟧` to
`X → X → X → X⟦1⟧` with identity maps, whose composite `𝟙 X ≫ 𝟙 X` is not zero). -/
theorem not_const_isTriangulatedInEachVariable (X : C) (hX : ¬ IsZero X)
    [((Functor.const (Unit → C)).obj X).CommShiftMultiInt] :
    ¬ ((Functor.const (Unit → C)).obj X).IsTriangulatedInEachVariable := by
  intro h
  have hT := h () (X := fun _ => (0 : C)) (Y := fun _ => (0 : C)) (Z := fun _ => (0 : C))
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (isomorphic_distinguished _ (contractible_distinguished (0 : C)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
        ((isZero_zero C).eq_of_src _ _))) (fun j hj => absurd rfl hj)
  have h2 : 𝟙 X ≫ 𝟙 X = 0 := comp_distTriang_mor_zero₁₂ _ hT
  exact hX ((IsZero.iff_id_eq_zero X).2 ((Category.id_comp (𝟙 X)).symm.trans h2))

/-- The constant multifunctor with value `0` is left t-exact and has a comparison datum. -/
theorem nonempty_leftTExactComparison_const_zero (K : Unit → C)
    [((Functor.const (Unit → C)).obj (0 : C)).CommShiftMultiInt] :
    Nonempty (LeftTExactComparison (fun _ : Unit => t) t
      ((Functor.const (Unit → C)).obj (0 : C)) K) :=
  ⟨{ isTriangulatedInEachVariable := const_zero_isTriangulatedInEachVariable
     isLeftTExact := fun _ _ => t.ge_of_isGE (0 : C) 0
     hom := 0
     fac := ((t.truncGELE 0 0).map_isZero (isZero_zero C)).eq_of_tgt _ _ }⟩

/-- The constant multifunctor with value `0` is right t-exact and has a comparison datum. -/
theorem nonempty_rightTExactComparison_const_zero (K : Unit → C)
    [((Functor.const (Unit → C)).obj (0 : C)).CommShiftMultiInt] :
    Nonempty (RightTExactComparison (fun _ : Unit => t) t
      ((Functor.const (Unit → C)).obj (0 : C)) K) :=
  ⟨{ isTriangulatedInEachVariable := const_zero_isTriangulatedInEachVariable
     isRightTExact := fun _ _ => t.le_of_isLE (0 : C) 0
     hom := 0
     fac := ((t.truncGELE 0 0).map_isZero (isZero_zero C)).eq_of_tgt _ _ }⟩

omit [HasZeroObject C] [Pretriangulated C] in
/-- For `ι = Fin 2` the Koszul signs of the shift datum are those of Mathlib's
`CommShift₂Setup.int`: `(-1) ^ (m_0 n_1)`, the Koszul exponent `Σ_{i < j} m_i n_j` being
`m_0 n_1`. -/
theorem multiShiftTwistData_fin_two_z (m n : Fin 2 → ℤ) :
    ((multiShiftTwistData C (Fin 2)).z m n).val =
      ((CommShift₂Setup.int (D := C)).z (m 0, m 1) (n 0, n 1)).val := by
  rw [CommShift₂Setup.int_z]
  change (((-1) ^ koszulExponent (Fin 2) m n : (CatCenter C)ˣ)).val = _
  simp only [koszulExponent, Fin.sum_univ_two, lt_self_iff_false, ↓reduceIte, Fin.zero_lt_one,
    Fin.not_lt_zero, zero_add, add_zero]
  rfl

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The components of `shiftFunctorZero` for the componentwise shift. -/
lemma pi_shiftFunctorZero_hom_app_apply (K : Unit → C) :
    (shiftFunctorZero (Unit → C) (Unit → ℤ)).hom.app K () =
      (shiftFunctorZero C ℤ).hom.app (K ()) := rfl

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The components of `shiftFunctorAdd` for the componentwise shift. -/
lemma pi_shiftFunctorAdd_hom_app_apply (m n : Unit → ℤ) (K : Unit → C) :
    (shiftFunctorAdd (Unit → C) m n).hom.app K () =
      (shiftFunctorAdd C (m ()) (n ())).hom.app (K ()) := rfl

/-- A sum over `Unit`. -/
lemma sum_unit (n : Unit → ℤ) : ∑ i, n i = n () := by
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]

/-- The shift datum of the identity multifunctor in one variable,
`T(K⟦n⟧) = K⟦n⟧ ≅ K⟦Σ n⟧`. -/
@[simps!]
noncomputable def evalUnitIso (n : Unit → ℤ) :
    shiftFunctor (Unit → C) n ⋙ (Pi.eval (fun _ : Unit => C) ()).toMultiShift ≅
      (Pi.eval (fun _ : Unit => C) ()).toMultiShift ⋙
        shiftFunctor (multiShiftTwistData C Unit).Category n :=
  NatIso.ofComponents (fun K => ((multiShiftTwistData C Unit).shiftIso n ≪≫
      pullbackShiftIso C (multiShiftSum Unit) n (n ()) (sum_unit n).symm).symm.app (K ()))
    (fun f => ((multiShiftTwistData C Unit).shiftIso n ≪≫
        pullbackShiftIso C (multiShiftSum Unit) n (n ()) (sum_unit n).symm).inv.naturality (f ()))

set_option backward.isDefEq.respectTransparency false in
/-- The identity multifunctor in one variable has a shift datum. -/
noncomputable instance : (Pi.eval (fun _ : Unit => C) ()).CommShiftMultiInt where
  commShiftIso := evalUnitIso
  commShiftIso_zero := by
    ext K
    rw [Functor.CommShift.isoZero_hom_app, TwistShiftData.shiftFunctorZero_inv_app]
    erw [pullbackShiftFunctorZero_inv_app (C := C) (multiShiftSum Unit) (K ())]
    rw [evalUnitIso_hom_app]
    simp only [Functor.toMultiShift, Functor.comp_obj, Pi.zero_apply, TwistShiftData.shiftIso,
      pullbackShiftIso, eqToIso_refl, Iso.trans_refl, Iso.refl_symm, Iso.app_hom, Iso.refl_hom,
      NatTrans.id_app, Pi.eval_map, pi_shiftFunctorZero_hom_app_apply, Functor.id_obj,
      Iso.refl_inv, Category.assoc, Iso.hom_inv_id_app_assoc]
    exact (Category.comp_id _).symm
  commShiftIso_add m n := by
    ext K
    rw [Functor.CommShift.isoAdd_hom_app,
      ← shiftFunctorAdd'_eq_shiftFunctorAdd (C := (multiShiftTwistData C Unit).Category),
      TwistShiftData.shiftFunctorAdd'_inv_app]
    erw [pullbackShiftFunctorAdd'_inv_app (C := C) (multiShiftSum Unit) (K ()) m n (m + n) rfl
      (m ()) (n ()) (m () + n ()) (sum_unit m).symm (sum_unit n).symm
      (by simp only [multiShiftSum, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply])]
    rw [evalUnitIso_hom_app, evalUnitIso_hom_app, evalUnitIso_hom_app]
    have hz : (multiShiftTwistData C Unit).z m n = 1 := by
      simp only [multiShiftTwistData, koszulExponent, Finset.univ_unique, PUnit.default_eq_unit,
        lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, zpow_ofNat, pow_zero]
    rw [hz]
    simp only [Functor.toMultiShift, Functor.comp_obj, Pi.add_apply, TwistShiftData.shiftIso,
      pullbackShiftIso, Iso.refl_trans, Iso.app_hom, Iso.symm_hom, eqToIso.inv, eqToHom_app,
      Pi.eval_map, pi_shiftFunctorAdd_hom_app_apply, inv_one, Units.val_one, End.one_def,
      Iso.refl_hom, NatTrans.id_app, Functor.map_id, eqToIso.hom,
      shiftFunctorAdd'_eq_shiftFunctorAdd, Iso.refl_inv, Category.assoc, Category.id_comp,
      CatCenter.smul_eq, Functor.id_obj, Category.comp_id]
    erw [eqToHom_map, eqToHom_map]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app_assoc]
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The identity multifunctor in one variable is exact in its variable. -/
theorem eval_isTriangulatedInEachVariable :
    (Pi.eval (fun _ : Unit => C) ()).IsTriangulatedInEachVariable := by
  rintro ⟨⟩ X Y Z f g h hT -
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [eqToHom_refl, Triangle.mk_mor₁, Pi.eval_map, Iso.refl_hom,
        Category.comp_id, Category.id_comp])
      (by simp only [eqToHom_refl, Triangle.mk_mor₂, Pi.eval_map, Iso.refl_hom,
        Category.comp_id, Category.id_comp]) ?_)
  have e : (Pi.eval (fun _ : Unit => C) ()).toMultiShift.commShiftIso (Pi.single () 1) =
      evalUnitIso (Pi.single () 1) := rfl
  simp only [Functor.commShiftMultiIso, TwistShiftData.shiftIso, pullbackShiftIso, eqToIso_refl,
    Functor.isoWhiskerLeft_trans, Functor.isoWhiskerLeft_refl, Iso.trans_hom, Iso.refl_hom,
    NatTrans.comp_app, Functor.comp_obj, NatTrans.id_app, eqToHom_refl, Triangle.mk_mor₃,
    Pi.eval_map, e, evalUnitIso_hom_app, Iso.trans_refl, Iso.refl_symm, Iso.app_hom,
    Category.comp_id, Functor.map_id, Category.id_comp]
  exact Category.comp_id _

section Identity

variable [IsTriangulated C]

omit [IsTriangulated C] in
/-- `H^0 = τ≥0 τ≤0` inverts a morphism which `τ≤0 τ≥0` inverts. -/
lemma isIso_truncGELE_map_of_isIso_truncLEGE_map [IsTriangulated C] {X Y : C} (φ : X ⟶ Y)
    (h : IsIso ((t.truncLE 0).map ((t.truncGE 0).map φ))) :
    IsIso ((t.truncGELE 0 0).map φ) :=
  (NatIso.isIso_map_iff (t.truncGELEIsoLEGE 0 0) φ).2 h

/-- `H^0(H^0 K → τ≥0 K)` is an isomorphism. -/
lemma isIso_truncGELE_map_truncGE_map_truncLEι (K : C) :
    IsIso ((t.truncGELE 0 0).map ((t.truncGE 0).map ((t.truncLEι 0).app K))) := by
  have : IsIso ((t.truncGELE 0 0).map ((t.truncLEι 0).app K)) :=
    inferInstanceAs (IsIso ((t.truncGE 0).map ((t.truncLE 0).map ((t.truncLEι 0).app K))))
  have : IsIso ((t.truncLEGE 0 0).map ((t.truncLEι 0).app K)) :=
    (NatIso.isIso_map_iff (t.truncGELEIsoLEGE 0 0) ((t.truncLEι 0).app K)).1 this
  exact inferInstanceAs (IsIso ((t.truncGE 0).map ((t.truncLEGE 0 0).map ((t.truncLEι 0).app K))))

/-- `H^0(K → τ≥0 K)` is an isomorphism. -/
lemma isIso_truncGELE_map_truncGEπ (K : C) :
    IsIso ((t.truncGELE 0 0).map ((t.truncGEπ 0).app K)) :=
  isIso_truncGELE_map_of_isIso_truncLEGE_map t _
    (inferInstanceAs (IsIso ((t.truncLE 0).map ((t.truncGE 0).map ((t.truncGEπ 0).app K)))))

/-- `H^0(τ≤0 K → K)` is an isomorphism. -/
lemma isIso_truncGELE_map_truncLEι (K : C) :
    IsIso ((t.truncGELE 0 0).map ((t.truncLEι 0).app K)) :=
  inferInstanceAs (IsIso ((t.truncGE 0).map ((t.truncLE 0).map ((t.truncLEι 0).app K))))

/-- `H^0(H^0 K → τ≥0 K)` as an isomorphism. -/
noncomputable def truncGELEMapTruncGEMapTruncLEιIso (K : C) :
    (t.truncGELE 0 0).obj ((t.truncGE 0).obj ((t.truncLE 0).obj K)) ≅
      (t.truncGELE 0 0).obj ((t.truncGE 0).obj K) :=
  @asIso _ _ _ _ _ (isIso_truncGELE_map_truncGE_map_truncLEι t K)

/-- `H^0(K → τ≥0 K)` as an isomorphism. -/
noncomputable def truncGELEMapTruncGEπIso (K : C) :
    (t.truncGELE 0 0).obj K ≅ (t.truncGELE 0 0).obj ((t.truncGE 0).obj K) :=
  @asIso _ _ _ _ _ (isIso_truncGELE_map_truncGEπ t K)

/-- `H^0(τ≤0 K → K)` as an isomorphism. -/
noncomputable def truncGELEMapTruncLEιIso (K : C) :
    (t.truncGELE 0 0).obj ((t.truncLE 0).obj K) ≅ (t.truncGELE 0 0).obj K :=
  @asIso _ _ _ _ _ (isIso_truncGELE_map_truncLEι t K)

/-- For the identity multifunctor, the comparison (1.3.20.1) exists: `H^0 K → H^0 H^0 K`. -/
theorem nonempty_leftTExactComparison_eval (K : Unit → C) :
    Nonempty (LeftTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) :=
  ⟨{ isTriangulatedInEachVariable := eval_isTriangulatedInEachVariable
     isLeftTExact := fun _ hK => hK ()
     hom := (truncGELEMapTruncGEπIso t (K ())).hom ≫
       (truncGELEMapTruncGEMapTruncLEιIso t (K ())).inv
     fac := (Category.assoc _ _ _).trans (((truncGELEMapTruncGEπIso t (K ())).hom ≫=
       (truncGELEMapTruncGEMapTruncLEιIso t (K ())).inv_hom_id).trans (Category.comp_id _)) }⟩

/-- For the identity multifunctor, `fac` determines the comparison (1.3.20.1). -/
theorem subsingleton_leftTExactComparison_eval (K : Unit → C) :
    Subsingleton
      (LeftTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨_, _, hc, fc⟩ := c
  obtain ⟨_, _, hd, fd⟩ := d
  obtain rfl : hc = hd :=
    (cancel_mono (truncGELEMapTruncGEMapTruncLEιIso t (K ())).hom).1 (fc.trans fd.symm)
  rfl

/-- For the identity multifunctor, the comparison (1.3.20.1) `H^0 K → H^0 H^0 K` is the
isomorphism `H^0(K → τ≥0 K)` followed by the inverse of `H^0(H^0 K → τ≥0 K)`. -/
theorem leftTExactComparison_eval_hom (K : Unit → C)
    (c : LeftTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) :
    c.hom = (truncGELEMapTruncGEπIso t (K ()) ≪≫
      (truncGELEMapTruncGEMapTruncLEιIso t (K ())).symm).hom :=
  (Iso.eq_comp_inv _).2 c.fac

/-- For the identity multifunctor, the comparison (1.3.20.1) `H^0 K → H^0 H^0 K` is an
isomorphism. -/
theorem isIso_leftTExactComparison_eval_hom (K : Unit → C)
    (c : LeftTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) :
    IsIso c.hom := by
  rw [leftTExactComparison_eval_hom t K c]
  exact Iso.isIso_hom _

/-- For the identity multifunctor, the comparison (1.3.20.4), `n = 0`, exists:
`H^0 H^0 K → H^0 K`. -/
theorem nonempty_rightTExactComparison_eval (K : Unit → C) :
    Nonempty (RightTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) :=
  ⟨{ isTriangulatedInEachVariable := eval_isTriangulatedInEachVariable
     isRightTExact := fun _ hK => hK ()
     hom := (truncGELEMapTruncGEπIso t ((t.truncLE 0).obj (K ()))).inv ≫
       (truncGELEMapTruncLEιIso t (K ())).hom
     fac := Iso.hom_inv_id_assoc (truncGELEMapTruncGEπIso t ((t.truncLE 0).obj (K ()))) _ }⟩

/-- For the identity multifunctor, `fac` determines the comparison (1.3.20.4), `n = 0`. -/
theorem subsingleton_rightTExactComparison_eval (K : Unit → C) :
    Subsingleton
      (RightTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨_, _, hc, fc⟩ := c
  obtain ⟨_, _, hd, fd⟩ := d
  obtain rfl : hc = hd :=
    (cancel_epi (truncGELEMapTruncGEπIso t ((t.truncLE 0).obj (K ()))).hom).1 (fc.trans fd.symm)
  rfl

/-- For the identity multifunctor, the comparison (1.3.20.4), `n = 0`, `H^0 H^0 K → H^0 K` is the
inverse of `H^0(τ≤0 K → H^0 K)` followed by the isomorphism `H^0(τ≤0 K → K)`. -/
theorem rightTExactComparison_eval_hom (K : Unit → C)
    (c : RightTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) :
    c.hom = ((truncGELEMapTruncGEπIso t ((t.truncLE 0).obj (K ()))).symm ≪≫
      truncGELEMapTruncLEιIso t (K ())).hom :=
  (Iso.eq_inv_comp _).2 c.fac

/-- For the identity multifunctor, the comparison (1.3.20.4), `n = 0`, `H^0 H^0 K → H^0 K` is an
isomorphism. -/
theorem isIso_rightTExactComparison_eval_hom (K : Unit → C)
    (c : RightTExactComparison (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) K) :
    IsIso c.hom := by
  rw [rightTExactComparison_eval_hom t K c]
  exact Iso.isIso_hom _

end Identity

end Comparison

end CategoryTheory.Triangulated.TStructure.Sanity
