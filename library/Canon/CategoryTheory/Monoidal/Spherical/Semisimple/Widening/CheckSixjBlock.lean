import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Mathlib.Algebra.BigOperators.Finprod


noncomputable section

namespace CategoryTheory

open MonoidalCategory

universe w v u

namespace PivotalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

open scoped Classical in
theorem compSum_component_comp {J : Set C} (hJ : IsSimpleRepresentatives k J) {X : C}
    (t : DirectSum J (fun b => TensorProduct k (X ⟶ b.1) (b.1 ⟶ X)))
    (ht : compSum k J X X t = 𝟙 X) (b : J) (δ' : X ⟶ b.1) :
    TensorProduct.lift (Linear.comp X b.1 b.1)
      (TensorProduct.map LinearMap.id ((Linear.comp b.1 X b.1).flip δ') (t b)) = δ' := by
  have hlof : ∀ {Y Z : C} (b : J) (p : Y ⟶ b.1) (q : b.1 ⟶ Z),
      compSum k J Y Z (DirectSum.lof k J (fun b : J => TensorProduct k (Y ⟶ b.1) (b.1 ⟶ Z)) b
        (TensorProduct.tmul k p q)) = p ≫ q := by
    intro Y Z b p q
    rw [compSum, DirectSum.toModule_lof, TensorProduct.lift.tmul, Linear.comp_apply]
    rfl
  let ρ := DFinsupp.mapRange.linearMap (R := k)
    (β₁ := fun b : J => TensorProduct k (X ⟶ b.1) (b.1 ⟶ X))
    (β₂ := fun b' : J => TensorProduct k (X ⟶ b'.1) (b'.1 ⟶ b.1))
    fun b' => TensorProduct.map LinearMap.id ((Linear.comp b'.1 X b.1).flip δ')
  have hρ : ∀ (b' : J) (z : TensorProduct k (X ⟶ b'.1) (b'.1 ⟶ X)),
      ρ (DirectSum.lof k J _ b' z) = DirectSum.lof k J _ b'
        (TensorProduct.map LinearMap.id ((Linear.comp b'.1 X b.1).flip δ') z) := by
    intro b' z
    exact DFinsupp.mapRange_single (hf := fun i => map_zero _)
  have hcomm : compSum k J X b.1 ∘ₗ ρ = (Linear.comp X X b.1).flip δ' ∘ₗ compSum k J X X := by
    refine DirectSum.linearMap_ext k fun b' => TensorProduct.ext' fun p q => ?_
    simp only [LinearMap.comp_apply, hρ, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.flip_apply, Linear.comp_apply, Linear.leftComp_apply, hlof, Category.assoc]
  have h1 : compSum k J X b.1 (ρ t) =
      compSum k J X b.1 (DirectSum.lof k J _ b (TensorProduct.tmul k δ' (𝟙 b.1))) := by
    rw [hlof, Category.comp_id, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, ht,
      LinearMap.flip_apply, Linear.comp_apply, Linear.leftComp_apply, Category.id_comp]
  have h2 := congrArg (fun s => s b) ((hJ.2.2 X b.1).1 h1)
  simp only [DirectSum.lof_apply] at h2
  have h3 : ρ t b = TensorProduct.map LinearMap.id ((Linear.comp b.1 X b.1).flip δ') (t b) := rfl
  rw [← h3, h2, TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply,
    Category.comp_id]

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

section Nondegenerate

variable [IsNondegenerateSpherical C k]

theorem smul_sixjMinus_eq_map {a b c d e f : C} (hb : IsScalarSimple k b) (α : e ⟶ d ⊗ c)
    (γ : f ⟶ e ⊗ a) (u : TensorProduct k (c ⊗ a ⟶ b) (b ⟶ c ⊗ a))
    (hE : ∀ δ' : c ⊗ a ⟶ b, TensorProduct.lift (Linear.comp (c ⊗ a) b b)
      (TensorProduct.map LinearMap.id ((Linear.comp b (c ⊗ a) b).flip δ') u) = δ') :
    unitScalar C k (leftDim b) • sixjMinus k a b c d e f (TensorProduct.tmul k α γ) =
      TensorProduct.map (Linear.comp f (d ⊗ (c ⊗ a)) (d ⊗ b) (γ ≫ α ▷ a ≫ (α_ d c a).hom) ∘ₗ
        (tensorLeft d).mapLinearMap k) LinearMap.id u := by
  have := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k)
  set x := γ ≫ α ▷ a ≫ (α_ d c a).hom with hxdef
  have hcyc : ∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A), leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
    intro A B f g
    simp only [leftTrace]
    rw [Category.assoc, pivot_naturality g]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [leftAdjointMate_comp_evaluation, ← coevaluation_comp_leftAdjointMate_assoc f,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_leftAdjointMate,
      coevaluation_comp_leftAdjointMate_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  have hadd : ∀ {A : C} (f g : A ⟶ A), leftTrace (f + g) = leftTrace f + leftTrace g := by
    intro A f g
    simp only [leftTrace, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.whiskerLeft_add]
  have hsmul : ∀ {A : C} (s : k) (f : A ⟶ A), leftTrace (s • f) = s • leftTrace f := by
    intro A s f
    simp only [leftTrace, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
  have hzero : ∀ {A : C}, leftTrace (0 : A ⟶ A) = 0 := by
    intro A
    simp only [leftTrace, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero]
  have hdual : ∀ (A B : C) (g : B ⟶ A) (h : A ⟶ B),
      homDualEquiv k A B g h = unitScalar C k (leftTrace (h ≫ g)) := by
    intro A B g h
    simp [homDualEquiv, tracePairing]
  have hpair : ∀ (β : d ⊗ b ⟶ f) (δ : c ⊗ a ⟶ b),
      TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ b) f).toLinearMap
        (homDualEquiv k (c ⊗ a) b).toLinearMap
          (sixjMinus k a b c d e f (TensorProduct.tmul k α γ))) (TensorProduct.tmul k β δ) =
        unitScalar C k (leftTrace (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β)) := by
    intro β δ
    have hd : ∀ z, TensorProduct.dualDistrib k (d ⊗ b ⟶ f) (c ⊗ a ⟶ b) z =
        TensorProduct.dualDistribEquiv k (d ⊗ b ⟶ f) (c ⊗ a ⟶ b) z := fun _ => rfl
    simp only [sixjMinus, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_map, LinearEquiv.comp_symm, TensorProduct.map_id, LinearMap.id_apply]
    rw [hd, LinearEquiv.apply_symm_apply]
    simp
  have hinj : ∀ v w : TensorProduct k (f ⟶ d ⊗ b) (b ⟶ c ⊗ a),
      (∀ (β : d ⊗ b ⟶ f) (δ : c ⊗ a ⟶ b),
        TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ b) f).toLinearMap
          (homDualEquiv k (c ⊗ a) b).toLinearMap v) (TensorProduct.tmul k β δ) =
        TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ b) f).toLinearMap
          (homDualEquiv k (c ⊗ a) b).toLinearMap w) (TensorProduct.tmul k β δ)) → v = w := by
    intro v w h
    apply (TensorProduct.congr (homDualEquiv k (d ⊗ b) f) (homDualEquiv k (c ⊗ a) b)).injective
    apply (TensorProduct.dualDistribEquiv k (d ⊗ b ⟶ f) (c ⊗ a ⟶ b)).injective
    exact TensorProduct.ext' h
  refine hinj _ _ fun β' δ' => ?_
  have key : ∀ u' : TensorProduct k (c ⊗ a ⟶ b) (b ⟶ c ⊗ a),
      TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ b) f).toLinearMap
        (homDualEquiv k (c ⊗ a) b).toLinearMap
          (TensorProduct.map (Linear.comp f (d ⊗ (c ⊗ a)) (d ⊗ b) x ∘ₗ
            (tensorLeft d).mapLinearMap k) LinearMap.id u')) (TensorProduct.tmul k β' δ') =
        unitScalar C k (leftDim b) * unitScalar C k (leftTrace (β' ≫ x ≫ d ◁
          TensorProduct.lift (Linear.comp (c ⊗ a) b b)
            (TensorProduct.map LinearMap.id ((Linear.comp b (c ⊗ a) b).flip δ') u'))) := by
    intro u'
    induction u' using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero, hzero, mul_zero]
    | tmul p q =>
      obtain ⟨s, hs⟩ := hb.2 (q ≫ δ')
      have hs' : q ≫ δ' = s • 𝟙 b := hs.symm
      have htl : (Functor.mapLinearMap k (tensorLeft d)) p = d ◁ p := rfl
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, htl, LinearMap.id_apply,
        TensorProduct.dualDistrib_apply, LinearEquiv.coe_coe, hdual, LinearMap.flip_apply,
        Linear.comp_apply, Linear.leftComp_apply, TensorProduct.lift.tmul]
      rw [hcyc δ' q, hs', hsmul, Linear.comp_smul, Category.comp_id,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, hsmul, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, leftDim]
      ring
    | add u v hu hv =>
      simp only [map_add, LinearMap.add_apply, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.comp_add, hadd, hu, hv, mul_add]
  rw [key u, hE δ']
  simp only [map_smul, LinearMap.smul_apply, hpair, smul_eq_mul]
  congr 2
  rw [hcyc β' (x ≫ d ◁ δ')]
  simp only [hxdef, Category.assoc]

end Nondegenerate

open scoped Classical in
theorem comp_associator_eq_finsum_sixjMinus [IsSemisimpleSpherical C k] {J : Set C}
    (hJ : IsSimpleRepresentatives k J) {a c d e f : C} (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) :
    γ ≫ α ▷ a ≫ (α_ d c a).hom =
      ∑ᶠ b ∈ J, unitScalar C k (leftDim b) •
        TensorProduct.lift ((Linear.comp f (d ⊗ b) (d ⊗ (c ⊗ a))).compl₂
          ((tensorLeft d).mapLinearMap k))
          (sixjMinus k a b c d e f (TensorProduct.tmul k α γ)) := by
  have := IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k)
  obtain ⟨t, ht⟩ := (hJ.2.2 (c ⊗ a) (c ⊗ a)).2 (𝟙 (c ⊗ a))
  set x := γ ≫ α ▷ a ≫ (α_ d c a).hom with hxdef
  have hlof : ∀ {Y Z : C} (b : J) (p : Y ⟶ b.1) (q : b.1 ⟶ Z),
      compSum k J Y Z (DirectSum.lof k J (fun b : J => TensorProduct k (Y ⟶ b.1) (b.1 ⟶ Z)) b
        (TensorProduct.tmul k p q)) = p ≫ q := by
    intro Y Z b p q
    rw [compSum, DirectSum.toModule_lof, TensorProduct.lift.tmul, Linear.comp_apply]
    rfl
  have hsimple : ∀ b ∈ J, IsScalarSimple k b := by
    intro b hb
    have hne : 𝟙 b ≠ 0 := fun h => hJ.1 b hb ((Limits.IsZero.iff_id_eq_zero b).2 h)
    let g := compSum k J b b ∘ₗ
      DirectSum.lof k J (fun b' : J => TensorProduct k (b ⟶ b'.1) (b'.1 ⟶ b)) ⟨b, hb⟩
    have hg : Function.Injective g := by
      rw [LinearMap.coe_comp]
      refine (hJ.2.2 b b).1.comp fun y z h => ?_
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h
      exact DirectSum.of_injective (β := fun b' : J => TensorProduct k (b ⟶ b'.1) (b'.1 ⟶ b)) _ h
    have hle := LinearMap.finrank_le_finrank_of_injective hg
    rw [Module.finrank_tensorProduct] at hle
    have hpos : 0 < Module.finrank k (b ⟶ b) :=
      (Module.finrank_pos_iff_of_free k (b ⟶ b)).2 (nontrivial_of_ne _ _ hne)
    have h1 : Module.finrank k (b ⟶ b) = 1 := by nlinarith
    refine ⟨fun s s' h => ?_, (finrank_eq_one_iff_of_nonzero' (𝟙 b) hne).1 h1⟩
    have h' : (s - s') • 𝟙 b = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h
    by_contra hss
    have key : 𝟙 b = (s - s')⁻¹ • ((s - s') • 𝟙 b) := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hss), one_smul]
    exact hne (by rw [key, h', smul_zero])
  let F : C → (f ⟶ d ⊗ (c ⊗ a)) := fun b => unitScalar C k (leftDim b) •
    TensorProduct.lift ((Linear.comp f (d ⊗ b) (d ⊗ (c ⊗ a))).compl₂
      ((tensorLeft d).mapLinearMap k)) (sixjMinus k a b c d e f (TensorProduct.tmul k α γ))
  have hF : ∀ b : J, F b.1 = TensorProduct.lift ((Linear.comp f (d ⊗ b.1) (d ⊗ (c ⊗ a))).compl₂
      ((tensorLeft d).mapLinearMap k)) (TensorProduct.map (Linear.comp f (d ⊗ (c ⊗ a)) (d ⊗ b.1)
        x ∘ₗ (tensorLeft d).mapLinearMap k) LinearMap.id (t b)) := by
    intro b
    simp only [F]
    rw [← LinearMap.map_smul, smul_sixjMinus_eq_map k (hsimple b.1 b.2) α γ (t b)
      (compSum_component_comp k hJ t ht b)]
  have hz : ∀ (b : J) (z : TensorProduct k (c ⊗ a ⟶ b.1) (b.1 ⟶ c ⊗ a)),
      x ≫ d ◁ compSum k J (c ⊗ a) (c ⊗ a)
        (DirectSum.of (fun b : J => TensorProduct k (c ⊗ a ⟶ b.1) (b.1 ⟶ c ⊗ a)) b z) =
      TensorProduct.lift ((Linear.comp f (d ⊗ b.1) (d ⊗ (c ⊗ a))).compl₂
        ((tensorLeft d).mapLinearMap k)) (TensorProduct.map (Linear.comp f (d ⊗ (c ⊗ a))
          (d ⊗ b.1) x ∘ₗ (tensorLeft d).mapLinearMap k) LinearMap.id z) := by
    intro b z
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    | tmul p q =>
      rw [← DirectSum.lof_eq_of k, hlof]
      have htp : (Functor.mapLinearMap k (tensorLeft d)) p = d ◁ p := rfl
      have htq : (Functor.mapLinearMap k (tensorLeft d)) q = d ◁ q := rfl
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, htp, LinearMap.id_apply,
        TensorProduct.lift.tmul, LinearMap.compl₂_apply, htq, Linear.comp_apply,
        Linear.leftComp_apply, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    | add y z hy hz =>
      simp only [map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, hy, hz]
  have hsupp : Function.support (fun b : J => F b.1) ⊆ ↑t.support := by
    intro b hb
    by_contra hnot
    apply hb
    have h0 : t b = 0 := DFinsupp.notMem_support_iff.1 hnot
    show F b.1 = 0
    rw [hF, h0, map_zero, map_zero]
  calc x = x ≫ d ◁ compSum k J (c ⊗ a) (c ⊗ a) t := by
        rw [ht, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = ∑ b ∈ t.support, x ≫ d ◁ compSum k J (c ⊗ a) (c ⊗ a)
          (DirectSum.of (fun b : J => TensorProduct k (c ⊗ a ⟶ b.1) (b.1 ⟶ c ⊗ a)) b (t b)) := by
        conv_lhs => rw [← DirectSum.sum_support_of t]
        rw [map_sum, whiskerLeft_sum, Preadditive.comp_sum]
    _ = ∑ b ∈ t.support, F b.1 := Finset.sum_congr rfl fun b _ => by rw [hz, hF]
    _ = ∑ᶠ b ∈ J, F b := by
        rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_support_subset _ hsupp]

end PivotalCategory

end CategoryTheory
