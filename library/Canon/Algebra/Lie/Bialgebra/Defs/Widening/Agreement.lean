import Canon.Algebra.Lie.Bialgebra.Defs


noncomputable section

universe u v

open TensorProduct

namespace LieBialgebra.Agreement

section Ring

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

theorem comm_comp_eq_neg (δ : L →ₗ[R] L ⊗[R] L)
    (hδ : ∀ x, δ x ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) :
    (TensorProduct.comm R L L).toLinearMap ∘ₗ δ = -δ := by
  have key : ∀ t ∈ Submodule.span R {t : L ⊗[R] L | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
      TensorProduct.comm R L L t = -t := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨a, b, rfl⟩ := h
      simp only [map_sub, TensorProduct.comm_tmul, neg_sub]
    | zero => simp only [map_zero, neg_zero]
    | add s t _ _ hs ht => rw [map_add, hs, ht, neg_add]
    | smul c t _ ht => rw [map_smul, ht, smul_neg]
  ext x
  exact key _ (hδ x)

theorem lTensor_comp_comm (δ : L →ₗ[R] L ⊗[R] L) :
    δ.lTensor L ∘ₗ (TensorProduct.comm R L L).toLinearMap =
      (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap ∘ₗ δ.rTensor L := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

theorem rTensor_comm_cyclic (m : (L ⊗[R] L) ⊗[R] L) :
    (TensorProduct.comm R L L).toLinearMap.rTensor L
        ((TensorProduct.assoc R L L L).symm
          (TensorProduct.comm R (L ⊗[R] L) L
            ((TensorProduct.comm R L L).toLinearMap.rTensor L m))) =
      (TensorProduct.assoc R L L L).symm
        (TensorProduct.comm R (L ⊗[R] L) L
          ((TensorProduct.assoc R L L L).symm (TensorProduct.comm R (L ⊗[R] L) L m))) := by
  have h : (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
        (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
          (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap ∘ₗ
            (TensorProduct.comm R L L).toLinearMap.rTensor L =
      (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
        (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap ∘ₗ
          (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
            (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul]
  exact LinearMap.congr_fun h m

theorem coJacobi_iff_cyclic (δ : L →ₗ[R] L ⊗[R] L)
    (hδ : ∀ x, δ x ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) :
    δ.lTensor L ∘ₗ δ =
        (TensorProduct.assoc R L L L).toLinearMap ∘ₗ δ.rTensor L ∘ₗ δ +
          (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
            (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
              (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ δ ↔
      (1 + ((TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
              (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap) +
          ((TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
              (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap) ^ 2 :
          Module.End R ((L ⊗[R] L) ⊗[R] L)) ∘ₗ (δ.rTensor L ∘ₗ δ) = 0 := by
  have hanti := comm_comp_eq_neg δ hδ
  have hB : ∀ x, δ.lTensor L (δ x) =
      -(TensorProduct.comm R (L ⊗[R] L) L (δ.rTensor L (δ x))) := by
    intro x
    have h1 : δ x = -(TensorProduct.comm R L L (δ x)) := by
      have h0 := LinearMap.congr_fun hanti x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearMap.neg_apply] at h0
      rw [h0, neg_neg]
    have h2 := LinearMap.congr_fun (lTensor_comp_comm δ) (δ x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h2
    conv_lhs => rw [h1]
    rw [map_neg, h2]
  have hA : ∀ x, (TensorProduct.comm R L L).toLinearMap.rTensor L (δ.rTensor L (δ x)) =
      -(δ.rTensor L (δ x)) := by
    intro x
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hanti, LinearMap.rTensor_neg,
      LinearMap.neg_apply]
  rw [LinearMap.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun x => ?_
  set a := δ.rTensor L (δ x) with ha
  have hsig : (TensorProduct.comm R L L).toLinearMap.rTensor L
      ((TensorProduct.assoc R L L L).symm (TensorProduct.comm R (L ⊗[R] L) L a)) =
      -((TensorProduct.assoc R L L L).symm
        (TensorProduct.comm R (L ⊗[R] L) L
          ((TensorProduct.assoc R L L L).symm (TensorProduct.comm R (L ⊗[R] L) L a)))) := by
    rw [← rTensor_comm_cyclic, ha, hA x, map_neg, map_neg, map_neg, neg_neg]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
    Module.End.one_apply, sq, Module.End.mul_apply, LinearMap.zero_apply]
  rw [hB x, ← ha, ← (TensorProduct.assoc R L L L).symm.injective.eq_iff]
  simp only [map_add, map_neg, LinearEquiv.symm_apply_apply]
  rw [hsig]
  have e : ∀ p q r : (L ⊗[R] L) ⊗[R] L, -q - (p + - -r) = -(p + q + r) := fun p q r => by
    abel
  rw [← sub_eq_zero, e, neg_eq_zero]

theorem cyclic_of_lieBialgebra {L : Type v} [LieRing L] [LieAlgebra R L]
    (B : LieBialgebra R L) :
    (1 + ((TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
            (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap) +
        ((TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
            (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap) ^ 2 :
        Module.End R ((L ⊗[R] L) ⊗[R] L)) ∘ₗ (B.cobracket.rTensor L ∘ₗ B.cobracket) = 0 :=
  (coJacobi_iff_cyclic B.cobracket B.cobracket_mem_span).1 B.coJacobi

end Ring

section Dual

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

theorem repr_tensorProduct_eq_dualDistrib {M N ι κ : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (b : Module.Basis ι R M) (c : Module.Basis κ R N)
    (t : M ⊗[R] N) (i : ι) (j : κ) :
    (b.tensorProduct c).repr t (i, j) =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ c.coord j) t := by
  have h : Finsupp.lapply (i, j) ∘ₗ (b.tensorProduct c).repr.toLinearMap =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ c.coord j) := by
    apply TensorProduct.ext'
    intro m n
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      TensorProduct.dualDistrib_apply, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  exact LinearMap.congr_fun h t

theorem dualBracket_apply (δ : L →ₗ[R] L ⊗[R] L) (f g : Module.Dual R L) (x : L) :
    (δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L) (f ⊗ₜ g) x =
      TensorProduct.dualDistrib R L L (f ⊗ₜ g) (δ x) :=
  rfl

theorem dualDistrib_lTensor (δ : L →ₗ[R] L ⊗[R] L) (f g h : Module.Dual R L) (x : L) :
    TensorProduct.dualDistrib R L (L ⊗[R] L)
        (f ⊗ₜ TensorProduct.dualDistrib R L L (g ⊗ₜ h)) (δ.lTensor L (δ x)) =
      (δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L)
        (f ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L) (g ⊗ₜ h)) x := by
  have e : TensorProduct.dualDistrib R L (L ⊗[R] L)
        (f ⊗ₜ TensorProduct.dualDistrib R L L (g ⊗ₜ h)) ∘ₗ δ.lTensor L =
      TensorProduct.dualDistrib R L L
        (f ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L) (g ⊗ₜ h)) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      TensorProduct.dualDistrib_apply, LinearMap.dualMap_apply]
  rw [dualBracket_apply, ← e, LinearMap.comp_apply]

theorem dualDistrib_assoc_rTensor (δ : L →ₗ[R] L ⊗[R] L) (f g h : Module.Dual R L) (x : L) :
    TensorProduct.dualDistrib R L (L ⊗[R] L)
        (f ⊗ₜ TensorProduct.dualDistrib R L L (g ⊗ₜ h))
        (TensorProduct.assoc R L L L (δ.rTensor L (δ x))) =
      (δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L)
        ((δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L) (f ⊗ₜ g) ⊗ₜ h) x := by
  have e1 : TensorProduct.dualDistrib R L (L ⊗[R] L)
        (f ⊗ₜ TensorProduct.dualDistrib R L L (g ⊗ₜ h)) ∘ₗ
          (TensorProduct.assoc R L L L).toLinearMap =
      TensorProduct.dualDistrib R (L ⊗[R] L) L
        (TensorProduct.dualDistrib R L L (f ⊗ₜ g) ⊗ₜ h) := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, TensorProduct.dualDistrib_apply, mul_assoc]
  have e2 : TensorProduct.dualDistrib R (L ⊗[R] L) L
        (TensorProduct.dualDistrib R L L (f ⊗ₜ g) ⊗ₜ h) ∘ₗ δ.rTensor L =
      TensorProduct.dualDistrib R L L
        ((δ.dualMap ∘ₗ TensorProduct.dualDistrib R L L) (f ⊗ₜ g) ⊗ₜ h) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
      TensorProduct.dualDistrib_apply, LinearMap.dualMap_apply]
  rw [dualBracket_apply, ← e2, ← e1]
  rfl

theorem dualDistrib_assoc_rTensor_comm (f g h : Module.Dual R L) (y : L ⊗[R] (L ⊗[R] L)) :
    TensorProduct.dualDistrib R L (L ⊗[R] L)
        (f ⊗ₜ TensorProduct.dualDistrib R L L (g ⊗ₜ h))
        (TensorProduct.assoc R L L L ((TensorProduct.comm R L L).toLinearMap.rTensor L
          ((TensorProduct.assoc R L L L).symm y))) =
      TensorProduct.dualDistrib R L (L ⊗[R] L)
        (g ⊗ₜ TensorProduct.dualDistrib R L L (f ⊗ₜ h)) y := by
  have e : TensorProduct.dualDistrib R L (L ⊗[R] L)
        (f ⊗ₜ TensorProduct.dualDistrib R L L (g ⊗ₜ h)) ∘ₗ
          (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
            (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
              (TensorProduct.assoc R L L L).symm.toLinearMap =
      TensorProduct.dualDistrib R L (L ⊗[R] L)
        (g ⊗ₜ TensorProduct.dualDistrib R L L (f ⊗ₜ h)) := by
    apply TensorProduct.ext_threefold'
    intro a b c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.assoc_tmul, TensorProduct.dualDistrib_apply, mul_left_comm]
  exact LinearMap.congr_fun e y

theorem sub_comm_mem_span (u : L ⊗[R] L) :
    u - TensorProduct.comm R L L u ∈
      Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a} := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_zero, Submodule.zero_mem]
  | tmul a b =>
    rw [TensorProduct.comm_tmul]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  | add u v hu hv =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv

end Dual

section Field

variable {K : Type u} {L : Type v} [Field K] [AddCommGroup L] [Module K L]

theorem eq_zero_of_dualDistrib_three (t : L ⊗[K] (L ⊗[K] L))
    (ht : ∀ f g h : Module.Dual K L, TensorProduct.dualDistrib K L (L ⊗[K] L)
      (f ⊗ₜ TensorProduct.dualDistrib K L L (g ⊗ₜ h)) t = 0) : t = 0 := by
  let b := Module.Free.chooseBasis K L
  refine ((b.tensorProduct (b.tensorProduct b)).ext_elem_iff).2 ?_
  rintro ⟨i, j, k⟩
  have hc : (b.tensorProduct b).coord (j, k) =
      TensorProduct.dualDistrib K L L (b.coord j ⊗ₜ b.coord k) := by
    refine LinearMap.ext fun y => ?_
    rw [Module.Basis.coord_apply, repr_tensorProduct_eq_dualDistrib]
  rw [repr_tensorProduct_eq_dualDistrib, hc, ht, map_zero, Finsupp.zero_apply]

theorem mem_span_iff_dualDistrib_self (t : L ⊗[K] L) :
    t ∈ Submodule.span K {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a} ↔
      ∀ f : Module.Dual K L, TensorProduct.dualDistrib K L L (f ⊗ₜ f) t = 0 := by
  constructor
  · intro ht f
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨a, b, rfl⟩ := h
      rw [map_sub, TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply, mul_comm,
        sub_self]
    | zero => rw [map_zero]
    | add s t _ _ hs ht => rw [map_add, hs, ht, add_zero]
    | smul c t _ ht => rw [map_smul, ht, smul_zero]
  · intro hf
    classical
    let b := Module.Free.chooseBasis K L
    let _ : LinearOrder (Module.Free.ChooseBasisIndex K L) :=
      IsWellOrder.linearOrder WellOrderingRel
    let bb := b.tensorProduct b
    have hT : ∀ i j, bb.repr t (i, j) =
        TensorProduct.dualDistrib K L L (b.coord i ⊗ₜ b.coord j) t :=
      fun i j => repr_tensorProduct_eq_dualDistrib b b t i j
    have hdiag : ∀ i, bb.repr t (i, i) = 0 := fun i => by rw [hT, hf]
    have hskew : ∀ i j, bb.repr t (i, j) = -bb.repr t (j, i) := by
      intro i j
      have h := hf (b.coord i + b.coord j)
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add,
        map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        ← hT, ← hT, ← hT, ← hT, hdiag, hdiag, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have hcomm : ∀ (v : L ⊗[K] L) i j, bb.repr (TensorProduct.comm K L L v) (i, j) =
        bb.repr v (j, i) := by
      intro v i j
      have e : Finsupp.lapply (i, j) ∘ₗ bb.repr.toLinearMap ∘ₗ
            (TensorProduct.comm K L L).toLinearMap =
          Finsupp.lapply (j, i) ∘ₗ bb.repr.toLinearMap := by
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, Finsupp.lapply_apply, bb,
          Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
      exact LinearMap.congr_fun e v
    let u := bb.repr.symm ((bb.repr t).filter fun p => p.1 < p.2)
    have hu : t = u - TensorProduct.comm K L L u := by
      refine (bb.ext_elem_iff).2 ?_
      rintro ⟨i, j⟩
      rw [map_sub, Finsupp.sub_apply, hcomm]
      simp only [u, LinearEquiv.apply_symm_apply, Finsupp.filter_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [if_pos hij, if_neg (lt_asymm hij), sub_zero]
      · rw [if_neg (lt_irrefl i), sub_zero, hdiag]
      · rw [if_neg (lt_asymm hij), if_pos hij, zero_sub, ← hskew]
    rw [hu]
    exact sub_comm_mem_span u

theorem coJacobi_iff_dual_leibniz (δ : L →ₗ[K] L ⊗[K] L) :
    δ.lTensor L ∘ₗ δ =
        (TensorProduct.assoc K L L L).toLinearMap ∘ₗ δ.rTensor L ∘ₗ δ +
          (TensorProduct.assoc K L L L).toLinearMap ∘ₗ
            (TensorProduct.comm K L L).toLinearMap.rTensor L ∘ₗ
              (TensorProduct.assoc K L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ δ ↔
      ∀ f g h : Module.Dual K L,
        (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
            (f ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (g ⊗ₜ h)) =
          (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              ((δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g) ⊗ₜ h) +
            (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              (g ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ h)) := by
  rw [LinearMap.ext_iff]
  constructor
  · intro hc f g h
    refine LinearMap.ext fun x => ?_
    have e := congrArg (TensorProduct.dualDistrib K L (L ⊗[K] L)
      (f ⊗ₜ TensorProduct.dualDistrib K L L (g ⊗ₜ h))) (hc x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.add_apply, map_add] at e
    rw [dualDistrib_lTensor, dualDistrib_assoc_rTensor, dualDistrib_assoc_rTensor_comm,
      dualDistrib_lTensor] at e
    rw [LinearMap.add_apply]
    exact e
  · intro hl x
    rw [← sub_eq_zero]
    apply eq_zero_of_dualDistrib_three
    intro f g h
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.add_apply, map_add, map_sub]
    rw [dualDistrib_lTensor, dualDistrib_assoc_rTensor, dualDistrib_assoc_rTensor_comm,
      dualDistrib_lTensor, hl, LinearMap.add_apply, sub_self]

theorem mem_span_iff_dual_alternating (δ : L →ₗ[K] L ⊗[K] L) :
    (∀ x, δ x ∈ Submodule.span K {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) ↔
      ∀ f : Module.Dual K L,
        (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ f) = 0 := by
  simp only [mem_span_iff_dualDistrib_self]
  constructor
  · intro h f
    exact LinearMap.ext fun x => h x f
  · intro h x f
    exact LinearMap.congr_fun (h f) x

theorem dual_skew (δ : L →ₗ[K] L ⊗[K] L)
    (ha : ∀ f : Module.Dual K L,
      (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ f) = 0)
    (f g : Module.Dual K L) :
    (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (g ⊗ₜ f) =
      -(δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g) := by
  have h := ha (f + g)
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add,
    map_add, ha, ha, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem dual_skew_inner (δ : L →ₗ[K] L ⊗[K] L)
    (ha : ∀ f : Module.Dual K L,
      (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ f) = 0)
    (f g h : Module.Dual K L) :
    (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
        (g ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (h ⊗ₜ f)) =
      -(δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
        (g ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ h)) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, ← TensorProduct.tmul_add, dual_skew δ ha f h,
    neg_add_cancel, TensorProduct.tmul_zero, map_zero]

theorem memSpan_and_coJacobi_iff_dual_alternating_and_jacobi (δ : L →ₗ[K] L ⊗[K] L) :
    ((∀ x, δ x ∈ Submodule.span K {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) ∧
      δ.lTensor L ∘ₗ δ =
        (TensorProduct.assoc K L L L).toLinearMap ∘ₗ δ.rTensor L ∘ₗ δ +
          (TensorProduct.assoc K L L L).toLinearMap ∘ₗ
            (TensorProduct.comm K L L).toLinearMap.rTensor L ∘ₗ
              (TensorProduct.assoc K L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ δ) ↔
      (∀ f : Module.Dual K L,
          (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ f) = 0) ∧
        ∀ f g h : Module.Dual K L,
          (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              (f ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (g ⊗ₜ h)) +
            (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              (g ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (h ⊗ₜ f)) +
            (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              (h ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g)) = 0 := by
  rw [mem_span_iff_dual_alternating, coJacobi_iff_dual_leibniz]
  have fw : ∀ X Y Z : Module.Dual K L, X = Z + Y → X + -Y + -Z = 0 := by
    intro X Y Z h
    rw [h]
    abel
  have bw : ∀ X Y Z : Module.Dual K L, X + -Y + -Z = 0 → X = Z + Y := by
    intro X Y Z h
    rw [← sub_eq_zero, ← h]
    abel
  constructor
  · rintro ⟨ha, hl⟩
    refine ⟨ha, fun f g h => ?_⟩
    rw [dual_skew_inner δ ha f g h,
      dual_skew δ ha ((δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g)) h]
    exact fw _ _ _ (hl f g h)
  · rintro ⟨ha, hj⟩
    refine ⟨ha, fun f g h => ?_⟩
    have e := hj f g h
    rw [dual_skew_inner δ ha f g h,
      dual_skew δ ha ((δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g)) h] at e
    exact bw _ _ _ e

theorem coJacobi_iff_dual_isLieBracket (δ : L →ₗ[K] L ⊗[K] L)
    (hδ : ∀ x, δ x ∈ Submodule.span K {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) :
    δ.lTensor L ∘ₗ δ =
        (TensorProduct.assoc K L L L).toLinearMap ∘ₗ δ.rTensor L ∘ₗ δ +
          (TensorProduct.assoc K L L L).toLinearMap ∘ₗ
            (TensorProduct.comm K L L).toLinearMap.rTensor L ∘ₗ
              (TensorProduct.assoc K L L L).symm.toLinearMap ∘ₗ δ.lTensor L ∘ₗ δ ↔
      (∀ f : Module.Dual K L,
          (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ f) = 0) ∧
        ∀ f g h : Module.Dual K L,
          (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              (f ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (g ⊗ₜ h)) =
            (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
                ((δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g) ⊗ₜ h) +
              (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
                (g ⊗ₜ (δ.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ h)) := by
  rw [coJacobi_iff_dual_leibniz]
  exact ⟨fun h => ⟨(mem_span_iff_dual_alternating δ).1 hδ, h⟩, fun h => h.2⟩

theorem dual_isLieBracket_of_lieBialgebra {L : Type v} [LieRing L] [LieAlgebra K L]
    (B : LieBialgebra K L) :
    (∀ f : Module.Dual K L,
        (B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ f) = 0) ∧
      ∀ f g h : Module.Dual K L,
        (B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
            (f ⊗ₜ (B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (g ⊗ₜ h)) =
          (B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              ((B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ g) ⊗ₜ h) +
            (B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L)
              (g ⊗ₜ (B.cobracket.dualMap ∘ₗ TensorProduct.dualDistrib K L L) (f ⊗ₜ h)) :=
  (coJacobi_iff_dual_isLieBracket B.cobracket B.cobracket_mem_span).1 B.coJacobi

end Field

end LieBialgebra.Agreement
