import Canon.CategoryTheory.Monoidal.Fusion.Examples.GroupoidGraded
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.RingTheory.ZPlusRing.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Free

/-!
# The Grothendieck ring of the category of graded vector spaces of a finite group

For a finite group `H`, the graded dimension identifies the Grothendieck ring of the category
`Vec_H` of `H`-graded finite-dimensional rational vector spaces with the group ring `ℤH`, and
matches the classes of the simple objects with the group elements.

* `CategoryTheory.VecGroupRing.groupRingBasedRing`: the based ring `ℤH`.
* `CategoryTheory.VecGroupRing.grothendieckRingEquivVecG`: `ℤH ≅ Gr(Vec_H)`.
* `CategoryTheory.VecGroupRing.simpleClassOf_bijective`: the simple classes of `Vec_H`.
* `CategoryTheory.VecGroupRing.twistRingEquiv`: the automorphism `g ↦ χ(g) g` of `ℤH`.
-/

namespace CategoryTheory.VecGroupRing

open MonoidalCategory Limits

section SingleObjFinite

variable (H : Type) [Group H] [Finite H]

/-- The one-object groupoid has finitely many objects. -/
instance finite_singleObj : Finite (SingleObj H) := inferInstanceAs (Finite Unit)

/-- The hom-set of the one-object groupoid is `H`, finite. -/
instance finite_singleObj_hom (x y : SingleObj H) : Finite (x ⟶ y) := inferInstanceAs (Finite H)

end SingleObjFinite

section VecG

open scoped TensorProduct

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `Hom(𝟙, W) ≃ W` in `Vec_ℚ`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{0} ℚ) : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ W) ≃ₗ[ℚ] W where
  toFun f := f.hom.hom (1 : ℚ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℚ _))
  right_inv w := one_smul ℚ w

/-- Dimension is additive on short exact sequences of `Vec_ℚ`. -/
theorem finrank_shortExact {S : ShortComplex (FGModuleCat.{0} ℚ)} (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  have h := hS.map_of_exact (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have : Module.Finite ℚ (S.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))).X₁ :=
    inferInstanceAs (Module.Finite ℚ S.X₁)
  have : Module.Finite ℚ (S.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))).X₃ :=
    inferInstanceAs (Module.Finite ℚ S.X₃)
  exact ModuleCat.free_shortExact_finrank_add h rfl rfl

/-- Isomorphic objects of `Vec_ℚ` have the same dimension. -/
theorem finrank_eq_of_iso {X Y : FGModuleCat.{0} ℚ} (e : X ≅ Y) :
    Module.finrank ℚ X = Module.finrank ℚ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

/-- A zero object of `Vec_ℚ` has dimension `0`. -/
theorem finrank_of_isZero {X : FGModuleCat.{0} ℚ} (h : IsZero X) : Module.finrank ℚ X = 0 := by
  have h0 : ∀ x : X, x = 0 := fun x =>
    congrArg (fun f : X ⟶ X => f.hom.hom x) ((IsZero.iff_id_eq_zero X).1 h)
  have : Subsingleton X := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- A space of dimension `0` is a zero object of `Vec_ℚ`. -/
theorem isZero_of_finrank_eq_zero {X : FGModuleCat.{0} ℚ} (h : Module.finrank ℚ X = 0) :
    IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  exact (IsZero.iff_id_eq_zero X).2 (by ext x; exact Subsingleton.elim _ _)

/-- `dim ⨁ⱼ Sⱼ = Σⱼ dim Sⱼ` in `Vec_ℚ`, for a finite index. -/
theorem finrank_coproduct {J : Type} [Fintype J] (S : J → FGModuleCat.{0} ℚ) [HasCoproduct S] :
    Module.finrank ℚ (∐ S : FGModuleCat.{0} ℚ) = ∑ j, Module.finrank ℚ (S j) := by
  let e : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ ⨁ S) ≃ₗ[ℚ] ((j : J) → (𝟙_ (FGModuleCat.{0} ℚ) ⟶ S j)) :=
    { toFun := fun g j => g ≫ biproduct.π S j
      map_add' := fun f g => by funext j; exact Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c f => by funext j; exact Linear.smul_comp _ _ _ _ _ _
      invFun := fun h => biproduct.lift h
      left_inv := fun g => biproduct.hom_ext _ _ fun j => by simp only [biproduct.lift_π]
      right_inv := fun h => by funext j; simp only [biproduct.lift_π] }
  rw [← finrank_eq_of_iso (biproduct.isoCoproduct S), ← (homUnitEquiv _).finrank_eq,
    e.finrank_eq, (LinearEquiv.piCongrRight fun j => homUnitEquiv (S j)).finrank_eq,
    Module.finrank_pi_fintype]

open Classical

variable (H : Type) [Group H] [Fintype H]

/-- `Vec_H` over `ℚ`: `H`-graded finite-dimensional `ℚ`-vector spaces with the convolution
tensor product, the multi-fusion category of the one-object groupoid of `H`. -/
abbrev VecG : Type 1 := Groupoid.GradedVec ℚ (SingleObj H)

variable {H}

/-- The arrow of the one-object groupoid of `H` for the element `h`: the degree `h` of `Vec_H`. -/
def deg (h : H) : Groupoid.Arrows (SingleObj H) := ⟨SingleObj.star H, SingleObj.star H, h⟩

/-- The functor `V ↦ V_a` of `Vec_H` to `Vec_ℚ`. -/
noncomputable def evalDeg (a : Groupoid.Arrows (SingleObj H)) : VecG H ⥤ FGModuleCat.{0} ℚ :=
  (piEquivalenceFunctorDiscrete _ _).functor ⋙ (evaluation _ _).obj ⟨a⟩

instance (a : Groupoid.Arrows (SingleObj H)) : (evalDeg a).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

instance (a : Groupoid.Arrows (SingleObj H)) : PreservesFiniteLimits (evalDeg a) := by
  unfold evalDeg; infer_instance

instance (a : Groupoid.Arrows (SingleObj H)) : PreservesFiniteColimits (evalDeg a) := by
  unfold evalDeg; infer_instance

omit [Fintype H] in
/-- Dimension is additive on short exact sequences of `Vec_H`, degree by degree. -/
theorem finrank_apply_shortExact {S : ShortComplex (VecG H)} (hS : S.ShortExact)
    (a : Groupoid.Arrows (SingleObj H)) :
    Module.finrank ℚ (S.X₂ a) = Module.finrank ℚ (S.X₁ a) + Module.finrank ℚ (S.X₃ a) :=
  finrank_shortExact (hS.map_of_exact (evalDeg a))

/-- The graded dimension `Σ_h dim(V_h) h ∈ ℤH` of `V ∈ Vec_H`. -/
noncomputable def gdim (V : VecG H) : MonoidAlgebra ℤ H :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun h => (Module.finrank ℚ (V (deg h)) : ℤ))

theorem coeff_gdim (V : VecG H) (h : H) :
    (gdim V).coeff h = Module.finrank ℚ (V (deg h)) := rfl

theorem gdim_eq_of_iso {V W : VecG H} (e : V ≅ W) : gdim V = gdim W := by
  ext h
  rw [coeff_gdim, coeff_gdim]
  exact congrArg Nat.cast (finrank_eq_of_iso ((evalDeg (deg h)).mapIso e))

theorem gdim_shortExact {S : ShortComplex (VecG H)} (hS : S.ShortExact) :
    gdim S.X₂ = gdim S.X₁ + gdim S.X₃ := by
  ext h
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_gdim, coeff_gdim, coeff_gdim,
    finrank_apply_shortExact hS, Nat.cast_add]

theorem gdim_tensorUnit : gdim (𝟙_ (VecG H)) = 1 := by
  ext h
  rw [coeff_gdim, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Groupoid.tensorUnit_def]
  unfold Groupoid.convolutionUnit
  by_cases hh : h = 1
  · subst hh
    rw [if_pos ⟨SingleObj.star H, rfl⟩, if_pos rfl]
    exact_mod_cast Module.finrank_self ℚ
  · rw [if_neg, if_neg (Ne.symm hh), finrank_of_isZero initialIsInitial.isZero, Nat.cast_zero]
    rintro ⟨x, hx⟩
    exact hh (congrArg (fun a : Groupoid.Arrows (SingleObj H) => a.2.2) hx).symm

theorem gdim_tensor (V W : VecG H) : gdim (V ⊗ W) = gdim V * gdim W := by
  ext g
  rw [MonoidAlgebra.coeff_mul_antidiag (gdim V) (gdim W) g
    (Finset.univ.filter fun p : H × H => p.1 * p.2 = g)
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, implies_true]), coeff_gdim,
    Groupoid.tensorObj_def]
  change ((Module.finrank ℚ (∐ _ : FGModuleCat.{0} ℚ) : ℕ) : ℤ) = _
  classical
  rw [finrank_coproduct, Nat.cast_sum,
    Finset.sum_subtype (F := inferInstance) _ (fun p => Finset.mem_filter_univ p)]
  let e : {p : Σ y : SingleObj H, (SingleObj.star H ⟶ y) × (y ⟶ SingleObj.star H) //
      p.2.1 ≫ p.2.2 = g} ≃ {p : H × H // p.1 * p.2 = g} :=
    { toFun := fun x => ⟨(x.1.2.2, x.1.2.1), by
        have := x.2
        rwa [SingleObj.comp_as_mul] at this⟩
      invFun := fun a => ⟨⟨SingleObj.star H, (a.1.2, a.1.1)⟩, by
        rw [SingleObj.comp_as_mul]
        exact a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [coeff_gdim, coeff_gdim, ← Nat.cast_mul]
  change ((Module.finrank ℚ (V (deg x.1.2.2) ⊗[ℚ] W (deg x.1.2.1)) : ℕ) : ℤ) = _
  rw [Module.finrank_tensorProduct]
  rfl

/-- The graded dimension, as a monoid homomorphism on isomorphism classes. -/
noncomputable def gdimSkeleton : Skeleton (VecG H) →* MonoidAlgebra ℤ H where
  toFun := _root_.Quotient.lift (fun X : VecG H => gdim X) fun _ _ ⟨e⟩ => gdim_eq_of_iso e
  map_one' := by
    rw [Skeleton.one_eq]
    exact gdim_tensorUnit
  map_mul' x y := by
    induction x using _root_.Quotient.inductionOn
    induction y using _root_.Quotient.inductionOn
    rename_i X Y
    rw [← Skeleton.toSkeleton_tensorObj]
    exact gdim_tensor X Y

theorem gdimSkeleton_toSkeleton (X : VecG H) : gdimSkeleton (toSkeleton X) = gdim X := rfl

/-- The graded dimension `K₀(Vec_H) → ℤH`. -/
noncomputable def gdimK0 : GrothendieckRing (VecG H) →+* MonoidAlgebra ℤ H :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ H) (Skeleton (VecG H))
    gdimSkeleton).toRingHom, by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of,
      gdimSkeleton_toSkeleton, gdim_shortExact hS]⟩

theorem gdimK0_cls (X : VecG H) : gdimK0 (GrothendieckRing.cls X) = gdim X := by
  simp only [gdimK0, GrothendieckRing.cls, RingQuot.lift_mkRingHom_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MonoidAlgebra.lift_of, gdimSkeleton_toSkeleton]

/-- `[X₂] = [X₁] + [X₃]` in `K₀(Vec_H)` for a short exact sequence. -/
theorem cls_shortExact_vecG {S : ShortComplex (VecG H)} (hS : S.ShortExact) :
    GrothendieckRing.cls S.X₂ = GrothendieckRing.cls S.X₁ + GrothendieckRing.cls S.X₃ := by
  have := RingQuot.mkRingHom_rel (r := grothendieckRel (VecG H))
    (x := MonoidAlgebra.of ℤ _ (toSkeleton S.X₂))
    (y := MonoidAlgebra.of ℤ _ (toSkeleton S.X₁) + MonoidAlgebra.of ℤ _ (toSkeleton S.X₃))
    ⟨S, hS, rfl, rfl⟩
  rw [map_add] at this
  exact this

/-- A zero object of `Vec_H` has class `0`. -/
theorem cls_of_isZero_vecG {Z : VecG H} (hZ : IsZero Z) : GrothendieckRing.cls Z = 0 := by
  let S : ShortComplex (VecG H) := ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ (S := S) hZ
      mono_f := ⟨fun g h _ => hZ.eq_of_tgt g h⟩
      epi_g := ⟨fun g h _ => hZ.eq_of_src g h⟩ }
  have h := cls_shortExact_vecG hS
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

omit [Fintype H] in
theorem deg_injective : Function.Injective (deg (H := H)) := fun _ _ h =>
  congrArg (fun a : Groupoid.Arrows (SingleObj H) => a.2.2) h

theorem gdim_simple (h : H) : gdim (Groupoid.simple ℚ (deg h)) = MonoidAlgebra.single h 1 := by
  ext h'
  rw [coeff_gdim, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hh : h = h'
  · subst hh
    have e1 : Module.finrank ℚ (Groupoid.simple ℚ (deg h) (deg h)) = 1 := by
      convert (finrank_eq_of_iso (GradedObject.singleObjApplyIso (deg h)
        (𝟙_ (FGModuleCat.{0} ℚ)))).trans (Module.finrank_self ℚ)
    rw [if_pos rfl, e1, Nat.cast_one]
  · have e0 : Module.finrank ℚ (Groupoid.simple ℚ (deg h) (deg h')) = 0 := by
      convert finrank_of_isZero (GradedObject.isInitialSingleObjApply (deg h)
        (𝟙_ (FGModuleCat.{0} ℚ)) (deg h') fun e => hh (deg_injective e).symm).isZero
    rw [if_neg hh, e0, Nat.cast_zero]

/-- The classes of the simple objects, extended additively: `ℤH → K₀(Vec_H)`. -/
noncomputable def clsOfCoeff : MonoidAlgebra ℤ H →+ GrothendieckRing (VecG H) where
  toFun x := ∑ h, x.coeff h • GrothendieckRing.cls (Groupoid.simple ℚ (deg h))
  map_zero' := by
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, zsmul_eq_mul,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => add_smul _ _ _

theorem clsOfCoeff_single (h : H) :
    clsOfCoeff (MonoidAlgebra.single h 1) = GrothendieckRing.cls (Groupoid.simple ℚ (deg h)) := by
  change ∑ h', _ = _
  rw [Finset.sum_eq_single h (fun h' _ hh' => by
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hh'.symm]
      exact zero_smul ℤ _)
    (fun hh => absurd (Finset.mem_univ h) hh), MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  exact one_smul ℤ _

theorem gdimK0_clsOfCoeff (x : MonoidAlgebra ℤ H) : gdimK0 (clsOfCoeff x) = x := by
  change gdimK0 (∑ h, _) = _
  rw [map_sum]
  simp only [map_zsmul, gdimK0_cls, gdim_simple]
  ext h
  simp only [MonoidAlgebra.smul_single, Int.zsmul_eq_mul, mul_one, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.univ_sum_single]

open Groupoid in
omit [Fintype H] in
/-- The map `δ_a → X` of a nonzero `v ∈ X_a` is nonzero. -/
theorem singleDesc_vecHom_ne_zero {X : VecG H} {a : Arrows (SingleObj H)} {v : X a} (hv : v ≠ 0) :
    singleDesc (vecHom v) ≠ (0 : simple ℚ a ⟶ X) := fun h0 => hv (by
  have h1 : (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{0} ℚ))).hom ≫ vecHom v =
      (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{0} ℚ))).hom ≫ 0 := by
    rw [← singleDesc_self, comp_zero]
    exact congrFun h0 a
  have h2 : (1 : ℚ) • v = 0 := congrArg (fun g => g.hom.hom (1 : ℚ)) ((cancel_epi _).1 h1)
  rwa [one_smul] at h2)

open Groupoid in
/-- Every class in `K₀(Vec_H)` is the combination of simple classes given by the graded
dimension, by induction on the total dimension (split off a simple `δ_h ↪ X`). -/
theorem cls_eq_clsOfCoeff_gdim (n : ℕ) :
    ∀ X : VecG H, ∑ h, Module.finrank ℚ (X (deg h)) = n →
      GrothendieckRing.cls X = clsOfCoeff (gdim X) := by
  induction n with
  | zero =>
    intro X hX
    have h0 : ∀ h, Module.finrank ℚ (X (deg h)) = 0 := fun h =>
      (Finset.sum_eq_zero_iff.1 hX) h (Finset.mem_univ h)
    have hZ : IsZero X := (IsZero.iff_id_eq_zero X).2 (GradedObject.hom_ext _ _ fun a =>
      (isZero_of_finrank_eq_zero (h0 a.2.2)).eq_of_src _ _)
    have hg : gdim X = 0 := by
      ext h
      rw [coeff_gdim, h0 h]
      rfl
    rw [cls_of_isZero_vecG hZ, hg, map_zero]
  | succ n ih =>
    intro X hX
    obtain ⟨h, hh⟩ : ∃ h, 0 < Module.finrank ℚ (X (deg h)) := by
      by_contra! hc
      rw [Finset.sum_eq_zero fun h _ => Nat.le_zero.1 (hc h)] at hX
      exact absurd hX (Nat.succ_ne_zero n).symm
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hh
    let f : simple ℚ (deg h) ⟶ X := singleDesc (vecHom v)
    have hf : f ≠ 0 := singleDesc_vecHom_ne_zero hv
    have := mono_of_nonzero_from_simple hf
    have hS : (ShortComplex.cokernelSequence f).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) ‹_› inferInstance
    have hd : ∀ h', Module.finrank ℚ (X (deg h')) = Module.finrank ℚ (simple ℚ (deg h) (deg h'))
        + Module.finrank ℚ ((cokernel f : VecG H) (deg h')) := fun h' =>
      finrank_apply_shortExact hS (deg h')
    have hδ : ∑ h', Module.finrank ℚ (simple ℚ (deg h) (deg h') : FGModuleCat.{0} ℚ) = 1 := by
      have := congrArg (fun x : MonoidAlgebra ℤ H => ∑ h', x.coeff h') (gdim_simple (H := H) h)
      simp only [coeff_gdim, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      exact_mod_cast this
    have hc : ∑ h', Module.finrank ℚ ((cokernel f : VecG H) (deg h')) = n := by
      simp only [hd, Finset.sum_add_distrib, hδ] at hX
      omega
    change GrothendieckRing.cls (ShortComplex.cokernelSequence f).X₂ =
      clsOfCoeff (gdim (ShortComplex.cokernelSequence f).X₂)
    rw [cls_shortExact_vecG hS, gdim_shortExact hS, map_add]
    change GrothendieckRing.cls (simple ℚ (deg h)) + GrothendieckRing.cls (cokernel f : VecG H) =
      clsOfCoeff (gdim (simple ℚ (deg h))) + clsOfCoeff (gdim (cokernel f : VecG H))
    rw [ih _ hc, gdim_simple, clsOfCoeff_single]

theorem clsOfCoeff_gdimK0 (z : GrothendieckRing (VecG H)) : clsOfCoeff (gdimK0 z) = z := by
  obtain ⟨a, rfl⟩ := RingQuot.mkRingHom_surjective (grothendieckRel (VecG H)) z
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨X, rfl⟩ := _root_.Quotient.exists_rep x
    change clsOfCoeff (gdimK0 (GrothendieckRing.cls X)) = GrothendieckRing.cls X
    rw [gdimK0_cls, cls_eq_clsOfCoeff_gdim _ X rfl]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]

/-- The simple class `[δ_h]` of `Vec_H`. -/
noncomputable def simpleClassOf (h : H) : SimpleClass (VecG H) :=
  ⟨⟦Groupoid.simple ℚ (deg h)⟧, Simple.of_iso (Classical.choice (_root_.Quotient.mk_out
    (s := isIsomorphicSetoid (VecG H)) (Groupoid.simple ℚ (deg h))))⟩

open Groupoid in
/-- The simple classes of `Vec_H` are the `[δ_h]`, `h ∈ H`, each once. -/
theorem simpleClassOf_bijective : Function.Bijective (simpleClassOf (H := H)) := by
  refine ⟨fun g h e => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨i⟩ := _root_.Quotient.exact (congrArg Subtype.val e)
    have := gdim_eq_of_iso i
    rw [gdim_simple, gdim_simple] at this
    exact (MonoidAlgebra.single_left_inj one_ne_zero).1 this
  · have : Simple x.out := hx
    obtain ⟨a, ha⟩ : ∃ a, ¬ IsZero (x.out a) := by
      by_contra! h
      exact Simple.not_isZero x.out ((IsZero.iff_id_eq_zero _).2
        (GradedObject.hom_ext _ _ fun a => (h a).eq_of_src _ _))
    obtain ⟨v, hv⟩ : ∃ v : x.out a, v ≠ 0 := by
      by_contra! h
      exact ha ((IsZero.iff_id_eq_zero _).2 (by ext y; exact h y))
    have hφ := singleDesc_vecHom_ne_zero hv
    have := mono_of_nonzero_from_simple hφ
    have := isIso_of_mono_of_nonzero hφ
    refine ⟨a.2.2, Subtype.ext ?_⟩
    change ⟦simple ℚ (deg a.2.2)⟧ = x
    rw [← _root_.Quotient.out_eq x]
    have i : Nonempty (simple ℚ a ≅ x.out) := ⟨asIso (singleDesc (vecHom v))⟩
    exact _root_.Quotient.sound i

/-- `τ(bᵢ) = 1` for `i ∈ I₀` and `0` otherwise. -/
theorem zPlusRing_tau_basis {ι A : Type*} [Ring A] (R : ZPlusRing ι A) (i : ι) :
    R.tau (R.basis i) = R.unitIndices.indicator 1 i := by
  rw [ZPlusRing.tau, Module.Basis.constr_basis]

/-- `(bᵢ)* = b_{i*}`. -/
theorem zPlusRing_dualMap_basis {ι A : Type*} [Ring A] (R : ZPlusRing ι A) (d : ι → ι) (i : ι) :
    R.dualMap d (R.basis i) = R.basis (d i) := by
  rw [ZPlusRing.dualMap, Module.Basis.constr_basis]
  rfl

/-- A `ℤ`-linear map reversing products of basis elements reverses all products. -/
theorem antiMul_of_basis {ι A : Type*} [Ring A] (b : Module.Basis ι ℤ A) (f : A →ₗ[ℤ] A)
    (h : ∀ i j, f (b i * b j) = f (b j) * f (b i)) (x y : A) : f (x * y) = f y * f x := by
  have key : (LinearMap.mul ℤ A).compr₂ f = (LinearMap.mul ℤ A).flip.compl₁₂ f f :=
    LinearMap.ext_basis b b fun i j => by simpa using h i j
  simpa using LinearMap.congr_fun₂ key x y

variable (H) in
/-- The Z₊-ring `ℤH` with the basis of group elements. -/
noncomputable def groupRingZPlusRing : ZPlusRing H (MonoidAlgebra ℤ H) where
  basis := MonoidAlgebra.basis H ℤ
  isZPlusBasis g h k := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single,
      mul_one, ← MonoidAlgebra.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  repr_one_nonneg g := by
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs <;> norm_num

omit [Fintype H] in
theorem groupRingZPlusRing_basis (h : H) :
    (groupRingZPlusRing H).basis h = MonoidAlgebra.single h 1 := rfl

omit [Fintype H] in
theorem groupRingZPlusRing_basis_mul (g h : H) :
    (groupRingZPlusRing H).basis g * (groupRingZPlusRing H).basis h =
      (groupRingZPlusRing H).basis (g * h) := by
  rw [groupRingZPlusRing_basis, groupRingZPlusRing_basis, groupRingZPlusRing_basis,
    MonoidAlgebra.single_mul_single, mul_one]

omit [Fintype H] in
theorem groupRingZPlusRing_unitIndices : (groupRingZPlusRing H).unitIndices = {1} := by
  ext g
  change (groupRingZPlusRing H).basis.repr 1 g ≠ 0 ↔ g = 1
  rw [MonoidAlgebra.one_def, ← groupRingZPlusRing_basis, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs with hg
  · subst hg; simp only [ne_eq, one_ne_zero, not_false_eq_true]
  · simp only [ne_eq, not_true_eq_false, Ne.symm hg]

variable (H) in
/-- The based ring `ℤH`: the group ring with basis `H` and involution `h* = h⁻¹`. -/
noncomputable def groupRingBasedRing : BasedRing H (MonoidAlgebra ℤ H) where
  toZPlusRing := groupRingZPlusRing H
  dual g := g⁻¹
  dual_involutive := inv_involutive
  dualMap_mul := antiMul_of_basis (groupRingZPlusRing H).basis _ fun g h => by
    rw [groupRingZPlusRing_basis_mul, zPlusRing_dualMap_basis, zPlusRing_dualMap_basis,
      zPlusRing_dualMap_basis, groupRingZPlusRing_basis_mul, mul_inv_rev]
  tau_mul_dual g := by
    rw [groupRingZPlusRing_basis_mul, mul_inv_cancel, zPlusRing_tau_basis,
      groupRingZPlusRing_unitIndices]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
  tau_mul_of_ne g h hgh := by
    rw [groupRingZPlusRing_basis_mul, zPlusRing_tau_basis, groupRingZPlusRing_unitIndices]
    simp only [Set.mem_singleton_iff, mul_eq_one_iff_eq_inv, hgh, not_false_eq_true,
      Set.indicator_of_notMem]

/-- `K₀(Vec_H) ≅ ℤH` by the graded dimension. -/
noncomputable def grothendieckRingEquivVecG : MonoidAlgebra ℤ H ≃+* GrothendieckRing (VecG H) :=
  (RingEquiv.ofBijective gdimK0 ⟨fun z z' hz => by
    rw [← clsOfCoeff_gdimK0 z, hz, clsOfCoeff_gdimK0],
    fun x => ⟨clsOfCoeff x, gdimK0_clsOfCoeff x⟩⟩).symm

/-- Isomorphism classes of objects of `Vec_H` are told apart by the graded dimension. -/
theorem nonempty_iso_of_gdim_eq {V W : VecG H} (h : gdim V = gdim W) : Nonempty (V ≅ W) :=
  ⟨GradedObject.isoMk _ _ fun a => (LinearEquiv.ofFinrankEq (V a) (W a) (by
    have h1 := congrArg (fun x : MonoidAlgebra ℤ H => x.coeff a.2.2) h
    simp only [coeff_gdim] at h1
    exact_mod_cast h1)).toFGModuleCatIso⟩

/-- The graded dimension of the dual: `dim (Vᘁ)_h = dim V_{h⁻¹}`. -/
theorem coeff_gdim_rightDual (V : VecG H) (h : H) :
    (gdim (Vᘁ)).coeff h = (gdim V).coeff h⁻¹ := by
  rw [coeff_gdim, coeff_gdim]
  refine congrArg Nat.cast ?_
  change Module.finrank ℚ (Module.Dual ℚ (V ⟨SingleObj.star H, SingleObj.star H,
    CategoryTheory.inv (deg h).2.2⟩)) = _
  rw [Subspace.dual_finrank_eq, ← SingleObj.inv_as_inv]
  rfl

/-- The graded dimension of the chosen representative of the simple class `[δ_h]`. -/
theorem gdim_out_simpleClassOf (h : H) :
    gdim (simpleClassOf h).1.out = MonoidAlgebra.single h 1 :=
  (gdim_eq_of_iso (Classical.choice (_root_.Quotient.mk_out
    (s := isIsomorphicSetoid (VecG H)) (Groupoid.simple ℚ (deg h))))).trans (gdim_simple h)

/-- The simple class of degree `g⁻¹` is that of the dual of the simple object of degree `g`. -/
theorem nonempty_iso_rightDual_simpleClassOf (g : H) :
    Nonempty ((simpleClassOf g⁻¹).1.out ≅ ((simpleClassOf g).1.out)ᘁ) := by
  refine nonempty_iso_of_gdim_eq ((gdim_out_simpleClassOf g⁻¹).trans ?_)
  ext h
  rw [coeff_gdim_rightDual, gdim_out_simpleClassOf, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr inv_eq_iff_eq_inv rfl rfl

/-- The graded dimension inverts the isomorphism `ℤH ≅ K₀(Vec_H)`. -/
theorem gdimK0_grothendieckRingEquivVecG (x : MonoidAlgebra ℤ H) :
    gdimK0 (grothendieckRingEquivVecG x) = x :=
  (grothendieckRingEquivVecG (H := H)).symm_apply_apply x

/-- The twist `g ↦ χ(g) g` of the group ring `ℤG` by a character `χ` with values `±1`. -/
noncomputable def twistHom {G : Type} [Group G] (χ : G →* ℤˣ) :
    MonoidAlgebra ℤ G →ₐ[ℤ] MonoidAlgebra ℤ G :=
  MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ G) G
    { toFun := fun g => MonoidAlgebra.single g ((χ g : ℤˣ) : ℤ)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [MonoidAlgebra.single_mul_single, map_mul, Units.val_mul] }

theorem twistHom_single {G : Type} [Group G] (χ : G →* ℤˣ) (g : G) (n : ℤ) :
    twistHom χ (MonoidAlgebra.single g n) = MonoidAlgebra.single g (n * ((χ g : ℤˣ) : ℤ)) := by
  rw [twistHom, MonoidAlgebra.lift_single]
  change n • MonoidAlgebra.single g ((χ g : ℤˣ) : ℤ) = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

theorem twistHom_twistHom {G : Type} [Group G] (χ : G →* ℤˣ) (x : MonoidAlgebra ℤ G) :
    twistHom χ (twistHom χ x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g n =>
    rw [twistHom_single, twistHom_single, mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one]

/-- The ring automorphism `g ↦ χ(g) g` of `ℤG`; it is its own inverse. -/
noncomputable def twistRingEquiv {G : Type} [Group G] (χ : G →* ℤˣ) :
    MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G :=
  { (twistHom χ).toRingHom with
    invFun := twistHom χ
    left_inv := twistHom_twistHom χ
    right_inv := twistHom_twistHom χ }

/-- The sign character of `ℤ/2`. -/
def signChar : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

end VecG

end CategoryTheory.VecGroupRing
