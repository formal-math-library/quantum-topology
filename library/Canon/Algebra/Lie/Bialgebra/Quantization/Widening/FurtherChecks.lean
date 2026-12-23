import Canon.Algebra.Lie.Bialgebra.Quantization.Widening.Agreement


noncomputable section

namespace QuantizationFurtherChecks

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open QuantizationAgreement

section Maps

variable {k : Type*} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

def tensor (F : SeriesHom k V W) (G : SeriesHom k V' W') : SeriesHom k (V ⊗[k] V') (W ⊗[k] W') :=
  seriesEquiv (seriesTensor (seriesEquiv.symm F) (seriesEquiv.symm G))

theorem tensor_tmul (F : SeriesHom k V W) (G : SeriesHom k V' W') (v : ℕ → V) (v' : ℕ → V') :
    (tensor F G).toFun (seriesTmul v v') = seriesTmul (F.toFun v) (G.toFun v') := by
  have h := (seriesEquiv_seriesTensor_iff (seriesEquiv.symm F) (seriesEquiv.symm G)
    (tensor F G)).2 rfl v v'
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

theorem eq_tensor_iff (F : SeriesHom k V W) (G : SeriesHom k V' W')
    (Φ : SeriesHom k (V ⊗[k] V') (W ⊗[k] W')) :
    (∀ v v', Φ.toFun (seriesTmul v v') = seriesTmul (F.toFun v) (G.toFun v')) ↔
      Φ = tensor F G := by
  have h := seriesEquiv_seriesTensor_iff (seriesEquiv.symm F) (seriesEquiv.symm G) Φ
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

def const (f : V →ₗ[k] W) : SeriesHom k V W := seriesEquiv (seriesConst f)

theorem const_toFun (f : V →ₗ[k] W) (v : ℕ → V) : (const f).toFun v = fun n => f (v n) :=
  seriesEquiv_seriesConst f v

def reduce (F : SeriesHom k V W) : V →ₗ[k] W := seriesEquiv.symm F 0

theorem reduce_apply (F : SeriesHom k V W) (x : V) : reduce F x = F.toFun (Pi.single 0 x) 0 :=
  rfl

theorem reduce_seriesEquiv (f : ℕ → V →ₗ[k] W) : reduce (seriesEquiv f) = f 0 := by
  rw [reduce, Equiv.symm_apply_apply]

theorem reduce_comp (F : SeriesHom k W X) (G : SeriesHom k V W) :
    reduce (F.comp G) = reduce F ∘ₗ reduce G := by
  obtain ⟨f, rfl⟩ := seriesEquiv.surjective F
  obtain ⟨g, rfl⟩ := seriesEquiv.surjective G
  rw [← seriesEquiv_seriesComp, reduce_seriesEquiv, reduce_seriesEquiv, reduce_seriesEquiv]
  simp [seriesComp]

theorem reduce_id : reduce (SeriesHom.id : SeriesHom k V V) = LinearMap.id := by
  rw [← seriesEquiv_seriesConst_id, reduce_seriesEquiv]
  simp [seriesConst]

theorem trivialisations_differ (Ψ₁ Ψ₂ : SeriesHom k V W) (Ψ₁' : SeriesHom k W V)
    (h₁ : Ψ₁.comp Ψ₁' = SeriesHom.id) (h : reduce Ψ₁ = reduce Ψ₂) :
    seriesEquiv.symm (Ψ₂.comp Ψ₁') 0 = LinearMap.id := by
  change reduce (Ψ₂.comp Ψ₁') = LinearMap.id
  rw [reduce_comp, ← h, ← reduce_comp, h₁, reduce_id]

theorem trivialisations_differ_inv (Ψ₁ Ψ₂ : SeriesHom k V W) (Ψ₁' Ψ₂' : SeriesHom k W V)
    (h₁ : Ψ₁'.comp Ψ₁ = SeriesHom.id) (h₂ : Ψ₂.comp Ψ₂' = SeriesHom.id) :
    (Ψ₂.comp Ψ₁').comp (Ψ₁.comp Ψ₂') = SeriesHom.id := by
  apply SeriesHom.ext
  funext v
  have e₁ := congrArg SeriesHom.toFun h₁
  have e₂ := congrArg SeriesHom.toFun h₂
  change Ψ₂.toFun (Ψ₁'.toFun (Ψ₁.toFun (Ψ₂'.toFun v))) = v
  have a₁ := congrFun e₁ (Ψ₂'.toFun v)
  have a₂ := congrFun e₂ v
  change Ψ₁'.toFun (Ψ₁.toFun (Ψ₂'.toFun v)) = Ψ₂'.toFun v at a₁
  change Ψ₂.toFun (Ψ₂'.toFun v) = v at a₂
  rw [a₁, a₂]

theorem id_eq : (SeriesHom.id : SeriesHom k V V) = seriesEquiv (seriesConst LinearMap.id) :=
  seriesEquiv_seriesConst_id.symm

theorem comp_eq (f : ℕ → W →ₗ[k] X) (g : ℕ → V →ₗ[k] W) :
    (seriesEquiv f).comp (seriesEquiv g) = seriesEquiv (seriesComp f g) :=
  (seriesEquiv_seriesComp f g).symm

theorem tensor_eq (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') :
    tensor (seriesEquiv f) (seriesEquiv g) = seriesEquiv (seriesTensor f g) := by
  rw [tensor, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem const_eq (f : V →ₗ[k] W) : const f = seriesEquiv (seriesConst f) := rfl

end Maps

section QUE

open TensorProduct (assoc lid rid)

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

theorem exists_queAlgebra_iff
    (M : SeriesHom k (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g))
    (E : SeriesHom k k (UniversalEnvelopingAlgebra k g))
    (D : SeriesHom k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))
    (C : SeriesHom k (UniversalEnvelopingAlgebra k g) k)
    (S : SeriesHom k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)) :
    (∃ A : QUEAlgebra k g, seriesEquiv A.mul = M ∧ seriesEquiv A.unit = E ∧
      seriesEquiv A.comul = D ∧ seriesEquiv A.counit = C ∧ seriesEquiv A.antipode = S) ↔
    (reduce M = LinearMap.mul' k (UniversalEnvelopingAlgebra k g) ∧
      reduce E = Algebra.linearMap k (UniversalEnvelopingAlgebra k g) ∧
      reduce D = Coalgebra.comul ∧ reduce C = Coalgebra.counit ∧
      M.comp (tensor M SeriesHom.id) = M.comp ((tensor SeriesHom.id M).comp
        (const (assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g)).toLinearMap)) ∧
      M.comp (tensor E SeriesHom.id) =
        const (lid k (UniversalEnvelopingAlgebra k g)).toLinearMap ∧
      M.comp (tensor SeriesHom.id E) =
        const (rid k (UniversalEnvelopingAlgebra k g)).toLinearMap ∧
      D.comp M = (tensor M M).comp ((const (TensorProduct.tensorTensorTensorComm k
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap).comp
        (tensor D D)) ∧
      D.comp E = (tensor E E).comp (const (lid k k).symm.toLinearMap) ∧
      C.comp M = (const (lid k k).toLinearMap).comp (tensor C C) ∧
      C.comp E = SeriesHom.id ∧
      (tensor C SeriesHom.id).comp D =
        const (lid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap ∧
      (tensor SeriesHom.id C).comp D =
        const (rid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap ∧
      (const (assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)).toLinearMap).comp ((tensor D SeriesHom.id).comp D) =
        (tensor SeriesHom.id D).comp D ∧
      M.comp ((tensor S SeriesHom.id).comp D) = E.comp C ∧
      M.comp ((tensor SeriesHom.id S).comp D) = E.comp C) := by
  constructor
  · rintro ⟨A, rfl, rfl, rfl, rfl, rfl⟩
    simp only [reduce_seriesEquiv, id_eq, const_eq, comp_eq, tensor_eq, Equiv.apply_eq_iff_eq]
    exact ⟨A.mul_zero, A.unit_zero, A.comul_zero, A.counit_zero, A.mul_assoc, A.unit_mul,
      A.mul_unit, A.comul_mul, A.comul_unit, A.counit_mul, A.counit_unit, A.counit_comul,
      A.comul_counit, A.coassoc, A.antipode_left, A.antipode_right⟩
  · obtain ⟨m, rfl⟩ := seriesEquiv.surjective M
    obtain ⟨e, rfl⟩ := seriesEquiv.surjective E
    obtain ⟨d, rfl⟩ := seriesEquiv.surjective D
    obtain ⟨c, rfl⟩ := seriesEquiv.surjective C
    obtain ⟨s, rfl⟩ := seriesEquiv.surjective S
    simp only [reduce_seriesEquiv, id_eq, const_eq, comp_eq, tensor_eq, Equiv.apply_eq_iff_eq]
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨QUEAlgebra.mk m e d c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 s h14 h15 h16,
      rfl, rfl, rfl, rfl, rfl⟩

end QUE

section QuasiHopf

open TensorProduct (assoc lid rid tensorTensorTensorComm)

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

theorem shuffle_mul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (f : B ⊗[k] B →ₗ[k] B) (hf : ∀ x y, f (x ⊗ₜ y) = x * y) (X Y : A ⊗[k] B) :
    TensorProduct.map (LinearMap.mul' k A) f (tensorTensorTensorComm k A B A B (X ⊗ₜ Y)) =
      X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_mul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd, mul_add]
    | tmul c d => simp [hf, Algebra.TensorProduct.tmul_mul_tmul]

theorem m₃_tmul (x y : UniversalEnvelopingAlgebra k g ⊗[k]
    (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
        (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g)).toLinearMap)
      (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) (x ⊗ₜ y)) =
      x * y :=
  shuffle_mul _ (fun a b => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact shuffle_mul _ (fun _ _ => LinearMap.mul'_apply) a b) x y

def ComulComulLaw (mul : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g
      →ₗ[k] UniversalEnvelopingAlgebra k g)
    (comul : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k]
      UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (Φ : ℕ → k →ₗ[k] UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) : Prop :=
  let m₃ := seriesComp (seriesTensor mul (seriesComp (seriesTensor mul mul)
      (seriesConst (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)).toLinearMap)))
    (seriesConst (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).toLinearMap)
  seriesComp m₃ (seriesComp (seriesTensor (seriesComp (seriesTensor
      (seriesConst LinearMap.id) comul) comul) Φ)
      (seriesConst (rid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap)) =
    seriesComp m₃ (seriesComp (seriesTensor Φ (seriesComp (seriesConst
      (assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)).toLinearMap)
      (seriesComp (seriesTensor comul (seriesConst LinearMap.id)) comul)))
      (seriesConst (lid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap))

theorem comulComulLaw_of_quasiHopfQUE (A : QuasiHopfQUEAlgebra k g) :
    ComulComulLaw A.mul A.comul A.assoc :=
  A.comul_comul

theorem comulComulLaw_const_iff
    (Δ : UniversalEnvelopingAlgebra k g →ₗ[k]
      UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (Φ : UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    ComulComulLaw (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (seriesConst Δ) (seriesConst (LinearMap.toSpanSingleton k _ Φ)) ↔
      ∀ a, TensorProduct.map LinearMap.id Δ (Δ a) * Φ =
        Φ * assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (TensorProduct.map Δ LinearMap.id (Δ a)) := by
  simp only [ComulComulLaw, seriesComp_const, seriesTensor_const]
  constructor
  · intro h a
    have h' := LinearMap.congr_fun (congrFun h 0) a
    simp only [seriesConst, Pi.single_eq_same, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, TensorProduct.lid_symm_apply, TensorProduct.map_tmul,
      LinearMap.toSpanSingleton_apply, one_smul] at h'
    rwa [m₃_tmul, m₃_tmul] at h'
  · intro h
    funext n
    rcases n with _ | n
    · refine LinearMap.ext fun a => ?_
      simp only [seriesConst, Pi.single_eq_same, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_symm_apply, TensorProduct.lid_symm_apply, TensorProduct.map_tmul,
        LinearMap.toSpanSingleton_apply, one_smul]
      rw [m₃_tmul, m₃_tmul]
      exact h a
    · simp [seriesConst]

theorem comulComulLaw_const_iff_conj
    (Δ : UniversalEnvelopingAlgebra k g →ₗ[k]
      UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (Φ : (UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) :
    ComulComulLaw (seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
        (seriesConst Δ) (seriesConst (LinearMap.toSpanSingleton k _ Φ.val)) ↔
      ∀ a, TensorProduct.map LinearMap.id Δ (Δ a) =
        Φ.val * assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (TensorProduct.map Δ LinearMap.id (Δ a)) *
          Φ⁻¹.val := by
  rw [comulComulLaw_const_iff]
  exact forall_congr' fun a => (Units.eq_mul_inv_iff_mul_eq Φ).symm

end QuasiHopf

section Pentagon

open TensorProduct (assoc lid rid tensorTensorTensorComm congr)

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

local notation "U" => UniversalEnvelopingAlgebra k g

theorem m₄_tmul (x y : U ⊗[k] (U ⊗[k] (U ⊗[k] U))) :
    TensorProduct.map (LinearMap.mul' k U)
      (TensorProduct.map (LinearMap.mul' k U)
        (TensorProduct.map (LinearMap.mul' k U) (LinearMap.mul' k U) ∘ₗ
          (tensorTensorTensorComm k U U U U).toLinearMap) ∘ₗ
        (tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)).toLinearMap)
      (tensorTensorTensorComm k U (U ⊗[k] (U ⊗[k] U)) U (U ⊗[k] (U ⊗[k] U)) (x ⊗ₜ y)) =
      x * y :=
  shuffle_mul _ (fun a b => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact m₃_tmul a b) x y

def PentagonLaw (mul : ℕ → U ⊗[k] U →ₗ[k] U) (unit : ℕ → k →ₗ[k] U)
    (comul : ℕ → U →ₗ[k] U ⊗[k] U) (Φ : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)) : Prop :=
  let m₃ := seriesComp (seriesTensor mul (seriesComp (seriesTensor mul mul)
      (seriesConst (tensorTensorTensorComm k U U U U).toLinearMap)))
    (seriesConst (tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)).toLinearMap)
  let m₄ := seriesComp (seriesTensor mul m₃)
    (seriesConst (tensorTensorTensorComm k U (U ⊗[k] (U ⊗[k] U)) U
      (U ⊗[k] (U ⊗[k] U))).toLinearMap)
  let pr : (ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] (U ⊗[k] U))) →
      (ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] (U ⊗[k] U))) → ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] (U ⊗[k] U)) :=
    fun x y => seriesComp m₄ (seriesComp (seriesTensor x y)
      (seriesConst (lid k k).symm.toLinearMap))
  pr (seriesComp (seriesTensor (seriesConst LinearMap.id)
      (seriesTensor (seriesConst LinearMap.id) comul)) Φ)
      (seriesComp (seriesConst (assoc k U U (U ⊗[k] U)).toLinearMap)
        (seriesComp (seriesTensor comul (seriesConst LinearMap.id)) Φ)) =
    pr (pr (seriesComp (seriesTensor unit Φ) (seriesConst (lid k k).symm.toLinearMap))
      (seriesComp (seriesConst (congr (LinearEquiv.refl k U) (assoc k U U U)).toLinearMap)
        (seriesComp (seriesTensor (seriesConst LinearMap.id)
          (seriesTensor comul (seriesConst LinearMap.id))) Φ)))
      (seriesComp (seriesConst ((assoc k U (U ⊗[k] U) U).trans
          (congr (LinearEquiv.refl k U) (assoc k U U U))).toLinearMap)
        (seriesComp (seriesTensor Φ unit) (seriesConst (lid k k).symm.toLinearMap)))

theorem pentagonLaw_of_quasiHopfQUE (A : QuasiHopfQUEAlgebra k g) :
    PentagonLaw A.mul A.unit A.comul A.assoc :=
  A.pentagon

theorem pentagonLaw_const_iff (Δ : U →ₗ[k] U ⊗[k] U) (Φ : U ⊗[k] (U ⊗[k] U)) :
    PentagonLaw (seriesConst (LinearMap.mul' k U)) (seriesConst (Algebra.linearMap k U))
        (seriesConst Δ) (seriesConst (LinearMap.toSpanSingleton k _ Φ)) ↔
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Δ) Φ *
          assoc k U U (U ⊗[k] U) (TensorProduct.map Δ LinearMap.id Φ) =
        ((1 : U) ⊗ₜ[k] Φ) *
          congr (LinearEquiv.refl k U) (assoc k U U U)
            (TensorProduct.map LinearMap.id (TensorProduct.map Δ LinearMap.id) Φ) *
          ((assoc k U (U ⊗[k] U) U).trans (congr (LinearEquiv.refl k U) (assoc k U U U)))
            (Φ ⊗ₜ[k] (1 : U)) := by
  simp only [PentagonLaw, seriesComp_const, seriesTensor_const]
  constructor
  · intro h
    have h' := LinearMap.congr_fun (congrFun h 0) 1
    simp only [seriesConst, Pi.single_eq_same, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply,
      one_smul, Algebra.linearMap_apply, map_one, m₄_tmul] at h'
    exact h'
  · intro h
    funext n
    rcases n with _ | n
    · refine LinearMap.ext_ring ?_
      simp only [seriesConst, Pi.single_eq_same, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.toSpanSingleton_apply,
        one_smul, Algebra.linearMap_apply, map_one, m₄_tmul]
      exact h
    · simp [seriesConst]

end Pentagon

section Transport

open TensorProduct (assoc lid rid tensorTensorTensorComm congr)

variable {k : Type*} [CommRing k] {P Q R P' Q' R' V W : Type*} [AddCommMonoid P] [Module k P]
  [AddCommMonoid Q] [Module k Q] [AddCommMonoid R] [Module k R] [AddCommMonoid P'] [Module k P']
  [AddCommMonoid Q'] [Module k Q'] [AddCommMonoid R'] [Module k R'] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

def transport (a : Q ≃ₗ[k] Q') (b : P ≃ₗ[k] P') (f : ℕ → P →ₗ[k] Q) : ℕ → P' →ₗ[k] Q' :=
  seriesComp (seriesConst a.toLinearMap) (seriesComp f (seriesConst b.symm.toLinearMap))

theorem transport_comp (a : R ≃ₗ[k] R') (b : Q ≃ₗ[k] Q') (c : P ≃ₗ[k] P')
    (f : ℕ → Q →ₗ[k] R) (f' : ℕ → P →ₗ[k] Q) :
    seriesComp (transport a b f) (transport b c f') = transport a c (seriesComp f f') := by
  have hb : b.symm.toLinearMap ∘ₗ b.toLinearMap = LinearMap.id := by ext x; simp
  simp only [transport, seriesComp_assoc]
  rw [← seriesComp_assoc (seriesConst b.symm.toLinearMap), seriesComp_const, hb,
    seriesComp_id_left]

theorem transport_tensor (a : Q ≃ₗ[k] Q') (b : P ≃ₗ[k] P') (a' : R ≃ₗ[k] R')
    (b' : V ≃ₗ[k] W) (f : ℕ → P →ₗ[k] Q) (f' : ℕ → V →ₗ[k] R) :
    seriesTensor (transport a b f) (transport a' b' f') =
      transport (congr a a') (congr b b') (seriesTensor f f') := by
  simp only [transport]
  rw [seriesTensor_seriesComp, seriesTensor_seriesComp, seriesTensor_const, seriesTensor_const]
  rfl

theorem transport_const (a : Q ≃ₗ[k] Q') (b : P ≃ₗ[k] P') (f : P →ₗ[k] Q) :
    transport a b (seriesConst f) =
      seriesConst (a.toLinearMap ∘ₗ f ∘ₗ b.symm.toLinearMap) := by
  rw [transport, seriesComp_const, seriesComp_const]

theorem transport_zero (a : Q ≃ₗ[k] Q') (b : P ≃ₗ[k] P') (f : ℕ → P →ₗ[k] Q) :
    transport a b f 0 = a.toLinearMap ∘ₗ f 0 ∘ₗ b.symm.toLinearMap := by
  simp [transport, seriesComp, seriesConst]

theorem transport_comp_const (a : Q ≃ₗ[k] Q') (b : P ≃ₗ[k] P') (f : ℕ → P →ₗ[k] Q) :
    seriesComp (transport a b f) (seriesConst b.toLinearMap) =
      seriesComp (seriesConst a.toLinearMap) f := by
  have hb : b.symm.toLinearMap ∘ₗ b.toLinearMap = LinearMap.id := by ext x; simp
  simp only [transport, seriesComp_assoc]
  rw [seriesComp_const, hb, seriesComp_id_right]

theorem transport_id (e : V ≃ₗ[k] W) :
    transport e e (seriesConst LinearMap.id) = seriesConst LinearMap.id := by
  rw [transport_const]
  congr 1
  ext x
  simp

theorem transport_assoc (e : V ≃ₗ[k] W) :
    transport (congr e (congr e e)) (congr (congr e e) e)
      (seriesConst (assoc k V V V).toLinearMap) = seriesConst (assoc k W W W).toLinearMap := by
  rw [transport_const]
  congr 1
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp

theorem transport_tensorTensorTensorComm (e : V ≃ₗ[k] W) :
    transport (congr (congr e e) (congr e e)) (congr (congr e e) (congr e e))
      (seriesConst (tensorTensorTensorComm k V V V V).toLinearMap) =
      seriesConst (tensorTensorTensorComm k W W W W).toLinearMap := by
  rw [transport_const]
  congr 1
  refine TensorProduct.ext_fourfold' fun w x y z => ?_
  simp

theorem transport_lid (e : V ≃ₗ[k] W) :
    transport e (congr (LinearEquiv.refl k k) e) (seriesConst (lid k V).toLinearMap) =
      seriesConst (lid k W).toLinearMap := by
  rw [transport_const]
  congr 1
  refine TensorProduct.ext' fun r x => ?_
  simp

theorem transport_rid (e : V ≃ₗ[k] W) :
    transport e (congr e (LinearEquiv.refl k k)) (seriesConst (rid k V).toLinearMap) =
      seriesConst (rid k W).toLinearMap := by
  rw [transport_const]
  congr 1
  refine TensorProduct.ext' fun x r => ?_
  simp

theorem transport_lid_symm (e : V ≃ₗ[k] W) :
    transport (congr (LinearEquiv.refl k k) e) e (seriesConst (lid k V).symm.toLinearMap) =
      seriesConst (lid k W).symm.toLinearMap := by
  rw [transport_const]
  congr 1
  ext x
  simp

theorem transport_rid_symm (e : V ≃ₗ[k] W) :
    transport (congr e (LinearEquiv.refl k k)) e (seriesConst (rid k V).symm.toLinearMap) =
      seriesConst (rid k W).symm.toLinearMap := by
  rw [transport_const]
  congr 1
  ext x
  simp

theorem transport_lid_k :
    transport (LinearEquiv.refl k k) (congr (LinearEquiv.refl k k) (LinearEquiv.refl k k))
      (seriesConst (lid k k).toLinearMap) = seriesConst (lid k k).toLinearMap := by
  rw [transport_const]
  congr 1
  refine TensorProduct.ext' fun r s => ?_
  simp

theorem transport_lid_k_symm :
    transport (congr (LinearEquiv.refl k k) (LinearEquiv.refl k k)) (LinearEquiv.refl k k)
      (seriesConst (lid k k).symm.toLinearMap) = seriesConst (lid k k).symm.toLinearMap := by
  rw [transport_const]
  congr 1

end Transport

section Trivialisation

open TensorProduct (assoc lid rid tensorTensorTensorComm congr)

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

theorem exists_queAlgebra_iso {V : Type*} [AddCommMonoid V] [Module k V]
    (e : V ≃ₗ[k] UniversalEnvelopingAlgebra k g)
    (mV : ℕ → V ⊗[k] V →ₗ[k] V) (eV : ℕ → k →ₗ[k] V) (dV : ℕ → V →ₗ[k] V ⊗[k] V)
    (cV : ℕ → V →ₗ[k] k) (sV : ℕ → V →ₗ[k] V)
    (h_mul_assoc : seriesComp mV (seriesTensor mV (seriesConst LinearMap.id)) =
      seriesComp mV (seriesComp (seriesTensor (seriesConst LinearMap.id) mV)
        (seriesConst (assoc k V V V).toLinearMap)))
    (h_unit_mul : seriesComp mV (seriesTensor eV (seriesConst LinearMap.id)) =
      seriesConst (lid k V).toLinearMap)
    (h_mul_unit : seriesComp mV (seriesTensor (seriesConst LinearMap.id) eV) =
      seriesConst (rid k V).toLinearMap)
    (h_comul_mul : seriesComp dV mV = seriesComp (seriesTensor mV mV)
      (seriesComp (seriesConst (tensorTensorTensorComm k V V V V).toLinearMap)
        (seriesTensor dV dV)))
    (h_comul_unit : seriesComp dV eV =
      seriesComp (seriesTensor eV eV) (seriesConst (lid k k).symm.toLinearMap))
    (h_counit_mul : seriesComp cV mV =
      seriesComp (seriesConst (lid k k).toLinearMap) (seriesTensor cV cV))
    (h_counit_unit : seriesComp cV eV = seriesConst LinearMap.id)
    (h_counit_comul : seriesComp (seriesTensor cV (seriesConst LinearMap.id)) dV =
      seriesConst (lid k V).symm.toLinearMap)
    (h_comul_counit : seriesComp (seriesTensor (seriesConst LinearMap.id) cV) dV =
      seriesConst (rid k V).symm.toLinearMap)
    (h_coassoc : seriesComp (seriesConst (assoc k V V V).toLinearMap)
      (seriesComp (seriesTensor dV (seriesConst LinearMap.id)) dV) =
        seriesComp (seriesTensor (seriesConst LinearMap.id) dV) dV)
    (h_antipode_left : seriesComp mV (seriesComp (seriesTensor sV (seriesConst LinearMap.id)) dV) =
      seriesComp eV cV)
    (h_antipode_right : seriesComp mV (seriesComp (seriesTensor (seriesConst LinearMap.id) sV) dV) =
      seriesComp eV cV)
    (hm : e.toLinearMap ∘ₗ mV 0 =
      LinearMap.mul' k (UniversalEnvelopingAlgebra k g) ∘ₗ
        TensorProduct.map e.toLinearMap e.toLinearMap)
    (hu : e.toLinearMap ∘ₗ eV 0 = Algebra.linearMap k (UniversalEnvelopingAlgebra k g))
    (hd : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ dV 0 =
      Coalgebra.comul ∘ₗ e.toLinearMap)
    (hc : cV 0 = Coalgebra.counit ∘ₗ e.toLinearMap) :
    ∃ A : QUEAlgebra k g,
      seriesComp A.mul (seriesTensor (seriesConst e.toLinearMap) (seriesConst e.toLinearMap)) =
        seriesComp (seriesConst e.toLinearMap) mV ∧
      A.unit = seriesComp (seriesConst e.toLinearMap) eV ∧
      seriesComp A.comul (seriesConst e.toLinearMap) =
        seriesComp (seriesTensor (seriesConst e.toLinearMap) (seriesConst e.toLinearMap)) dV ∧
      seriesComp A.counit (seriesConst e.toLinearMap) = cV ∧
      seriesComp A.antipode (seriesConst e.toLinearMap) =
        seriesComp (seriesConst e.toLinearMap) sV := by
  have hEE : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ (congr e e).symm.toLinearMap =
      LinearMap.id := TensorProduct.ext' fun x y => by simp
  refine ⟨⟨transport e (congr e e) mV, transport e (LinearEquiv.refl k k) eV,
    transport (congr e e) e dV, transport (LinearEquiv.refl k k) e cV, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, transport e e sV, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transport_zero, ← LinearMap.comp_assoc, hm, LinearMap.comp_assoc, hEE,
      LinearMap.comp_id]
  · rw [transport_zero, ← LinearMap.comp_assoc, hu, LinearEquiv.refl_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  · refine LinearMap.ext fun x => ?_
    rw [transport_zero]
    have h := LinearMap.congr_fun hd (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
    exact h
  · refine LinearMap.ext fun x => ?_
    rw [transport_zero, hc]
    simp
    rfl
  · rw [← transport_id e, ← transport_assoc e]
    simp only [transport_tensor, transport_comp]
    rw [h_mul_assoc]
  · rw [← transport_id e, ← transport_lid e]
    simp only [transport_tensor, transport_comp]
    rw [h_unit_mul]
  · rw [← transport_id e, ← transport_rid e]
    simp only [transport_tensor, transport_comp]
    rw [h_mul_unit]
  · rw [← transport_tensorTensorTensorComm e]
    simp only [transport_tensor, transport_comp]
    rw [h_comul_mul]
  · rw [← transport_lid_k_symm]
    simp only [transport_tensor, transport_comp]
    rw [h_comul_unit]
  · rw [← transport_lid_k]
    simp only [transport_tensor, transport_comp]
    rw [h_counit_mul]
  · rw [← transport_id (LinearEquiv.refl k k)]
    simp only [transport_comp]
    rw [h_counit_unit]
  · rw [← transport_id e, ← transport_lid_symm e]
    simp only [transport_tensor, transport_comp]
    rw [h_counit_comul]
  · rw [← transport_id e, ← transport_rid_symm e]
    simp only [transport_tensor, transport_comp]
    rw [h_comul_counit]
  · rw [← transport_id e, ← transport_assoc e]
    simp only [transport_tensor, transport_comp]
    rw [h_coassoc]
  · rw [← transport_id e]
    simp only [transport_tensor, transport_comp]
    rw [h_antipode_left]
  · rw [← transport_id e]
    simp only [transport_tensor, transport_comp]
    rw [h_antipode_right]
  · dsimp only
    rw [seriesTensor_const, ← TensorProduct.toLinearMap_congr, transport_comp_const]
  · dsimp only
    rw [transport, LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, seriesComp_id_right]
  · dsimp only
    rw [seriesTensor_const, ← TensorProduct.toLinearMap_congr, transport_comp_const]
  · dsimp only
    rw [transport_comp_const, LinearEquiv.refl_toLinearMap, seriesComp_id_left]
  · dsimp only
    rw [transport_comp_const]

end Trivialisation

end QuantizationFurtherChecks
