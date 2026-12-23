/-
Twisting equivariant maps of affine torsors by points of the group.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Derivation
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.InvariantTheory.Comodule.Functoriality

/-!
# Twists of equivariant maps

Two equivariant maps out of a torsor over the same base differ by exactly one point of the group,
and this point is covariant for conjugation.  When they agree modulo a square-zero ideal the point
is `1 + δ` for an adjoint form `δ`, a pointed derivation with values in the ideal that transforms
by the adjoint action.

## Main definitions

* `RightComodule.IsAlgebraCoaction.IsCovariant`: the covariant points.
* `RightComodule.adjointForms`: the adjoint forms with values in an ideal.
* `RightComodule.formPoint`: the point `1 + δ`.

## Main results

* `RightComodule.IsAlgebraCoaction.IsTorsor.isEquivariant_act_iff`.
* `RightComodule.IsAlgebraCoaction.IsTorsor.existsUnique_adjointForm`.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra WithConv

universe u

namespace RightComodule

variable {k H A C : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
  {P : RightComodule k H A} {Q : RightComodule k H C}

/-- `φ ⊗ id` as a linear map. -/
theorem map_id_apply_eq_rTensor (φ : A →ₐ[k] C) (z : A ⊗[k] H) :
    Algebra.TensorProduct.map φ (AlgHom.id k H) z = φ.toLinearMap.rTensor H z := by
  induction z with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

namespace IsAlgebraCoaction

/-- A point `γ` of the group with values in a comodule algebra is covariant when
`γ (p g) = g⁻¹ γ (p) g`. -/
def IsCovariant (hQ : Q.IsAlgebraCoaction) (γ : WithConv (H →ₐ[k] C)) : Prop :=
  toConv Algebra.TensorProduct.includeRight * toConv (hQ.algHom.comp γ.ofConv) =
    toConv ((Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] H).comp γ.ofConv) *
      toConv Algebra.TensorProduct.includeRight

/-- The coordinates of a covariant point transform by conjugation. -/
theorem isCovariant_iff (hQ : Q.IsAlgebraCoaction) (γ : WithConv (H →ₐ[k] C)) :
    hQ.IsCovariant γ ↔ hQ.algHom.comp γ.ofConv =
      (Algebra.TensorProduct.map γ.ofConv (AlgHom.id k H)).comp inverseConjugation := by
  set ρ : WithConv (H →ₐ[k] C ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  set χ := (Algebra.TensorProduct.map γ.ofConv (AlgHom.id k H)).comp
    (inverseConjugation (k := k) (H := H))
  have h : ρ * toConv χ =
      toConv ((Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] H).comp γ.ofConv) * ρ := by
    refine WithConv.ofConv_injective (AlgHom.ext fun f ↦ ?_)
    have := congrArg (Algebra.TensorProduct.map γ.ofConv (AlgHom.id k H))
      (lift_includeRight_inverseConjugation (k := k) f)
    simp only [AlgHom.convMul_apply, ρ]
    refine Eq.trans ?_ (this.trans ?_)
    · induction comul (R := k) f with
      | zero => simp
      | tmul a b => simp [χ]
      | add x y hx hy => simp only [map_add, hx, hy]
    · induction comul (R := k) f with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun hγ ↦ ?_, fun he ↦ by rw [IsCovariant, he]; exact h⟩
  refine congrArg ofConv (a₁ := toConv (hQ.algHom.comp γ.ofConv)) (a₂ := toConv χ) ?_
  calc toConv (hQ.algHom.comp γ.ofConv)
      = toConv (ρ.ofConv.comp (antipodeAlgHom k H)) * ρ * toConv (hQ.algHom.comp γ.ofConv) := by
        rw [comp_antipode_mul, one_mul]
    _ = toConv (ρ.ofConv.comp (antipodeAlgHom k H)) * ρ * toConv χ := by
        rw [mul_assoc, hγ, ← h, ← mul_assoc]
    _ = toConv χ := by rw [comp_antipode_mul, one_mul]

namespace IsTorsor

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
  {hP : P.IsAlgebraCoaction}

/-- A twist of an equivariant map is equivariant exactly when the point is covariant. -/
theorem isEquivariant_act_iff (h : hP.IsTorsor R) (hQ : Q.IsAlgebraCoaction) (x : A →ₐ[k] C)
    (hx : P.IsEquivariant Q x.toLinearMap) (γ : WithConv (H →ₐ[k] C)) :
    P.IsEquivariant Q (hP.act x γ).toLinearMap ↔ hQ.IsCovariant γ := by
  set L : C →ₐ[k] C ⊗[k] H := Algebra.TensorProduct.includeLeft
  set ρ : WithConv (H →ₐ[k] C ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  have key : ∀ y : A →ₐ[k] C, (Algebra.TensorProduct.map y (AlgHom.id k H)).comp hP.algHom =
      hP.act (L.comp y) ρ := fun y ↦ by
    rw [hP.algHom_eq_act, hP.comp_act]
    congr 1
    exact WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp [ρ])
  have h₂ : hQ.algHom.comp (hP.act x γ) =
      hP.act (L.comp x) (ρ * toConv (hQ.algHom.comp γ.ofConv)) := by
    rw [← act_act, ← key, hP.comp_act,
      show hQ.algHom.comp x = (Algebra.TensorProduct.map x (AlgHom.id k H)).comp hP.algHom from
        ((isEquivariant_iff_algHom hP hQ).1 hx).symm]
  rw [isEquivariant_iff_algHom hP hQ, key, h₂, hP.comp_act, act_act]
  refine ⟨fun he ↦ ?_, fun hγ ↦ by rw [hγ]⟩
  exact ((h.existsUnique_act_eq (L.comp x) _
    fun r ↦ (hP.act_algebraMap h.isInvariantOver _ _ r).symm).unique he rfl).symm

end IsTorsor

end IsAlgebraCoaction

/-- The adjoint forms with values in an ideal `I`: pointed derivations `δ : H → I` with
`δ (p g) = Ad (g⁻¹) δ (p)`. -/
def adjointForms (Q : RightComodule k H C) (I : Ideal C) : Submodule k (H →ₗ[k] C) where
  carrier := {δ | IsAlgebraCoaction.IsPointedDerivation δ ∧ (∀ h, δ h ∈ I) ∧
    ∀ f, Q.coact (δ f) = δ.rTensor H (inverseConjugation f)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ ↦ I.zero_mem, fun _ ↦ by simp⟩
  add_mem' := fun {δ δ'} hδ hδ' ↦ ⟨fun x y ↦ by
      simp only [LinearMap.add_apply, hδ.1 x y, hδ'.1 x y, smul_add]; abel,
    fun h ↦ I.add_mem (hδ.2.1 h) (hδ'.2.1 h),
    fun f ↦ by simp [hδ.2.2 f, hδ'.2.2 f, LinearMap.rTensor_add]⟩
  smul_mem' := fun c δ hδ ↦ ⟨fun x y ↦ by
      simp only [LinearMap.smul_apply, hδ.1 x y, smul_add, smul_comm c],
    fun h ↦ I.smul_of_tower_mem c (hδ.2.1 h),
    fun f ↦ by simp [hδ.2.2 f, LinearMap.rTensor_smul]⟩

/-- An adjoint form remains one along an equivariant algebra map. -/
theorem comp_mem_adjointForms {C' : Type u} [CommRing C'] [Algebra k C']
    {Q' : RightComodule k H C'} {I : Ideal C} {J : Ideal C'} {φ : C →ₐ[k] C'}
    (hφ : Q.IsEquivariant Q' φ.toLinearMap) (hI : ∀ c ∈ I, φ c ∈ J) {δ : H →ₗ[k] C}
    (hδ : δ ∈ adjointForms Q I) : φ.toLinearMap ∘ₗ δ ∈ adjointForms Q' J := by
  refine ⟨fun x y ↦ ?_, fun h ↦ hI _ (hδ.2.1 h), fun f ↦ ?_⟩
  · simp [hδ.1 x y]
  · rw [LinearMap.comp_apply, ← hφ.apply, hδ.2.2 f, LinearMap.rTensor_comp_apply]

variable {I : Ideal C} (hI : I ^ 2 = ⊥)

include hI in
/-- Elements of a square-zero ideal multiply to zero. -/
theorem mul_eq_zero_of_sq_eq_bot {a b : C} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have : a * b ∈ I ^ 2 := pow_two I ▸ Ideal.mul_mem_mul ha hb
  rwa [hI, Ideal.mem_bot] at this

/-- The point `f ↦ f(1) + δ f` of a form with values in a square-zero ideal. -/
def formPoint (δ : adjointForms Q I) : WithConv (H →ₐ[k] C) :=
  toConv <| AlgHom.ofLinearMap (Algebra.linearMap k C ∘ₗ counit + δ.1)
    (by simp [IsAlgebraCoaction.IsPointedDerivation.map_one δ.2.1])
    fun a b ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        Bialgebra.counit_mul, map_mul, δ.2.1 a b, Algebra.smul_def]
      linear_combination -(mul_eq_zero_of_sq_eq_bot hI (δ.2.2.1 a) (δ.2.2.1 b))

/-- The values of the point of a form. -/
theorem formPoint_apply (δ : adjointForms Q I) (f : H) :
    (formPoint hI δ).ofConv f = algebraMap k C (counit f) + δ.1 f :=
  rfl

/-- Forms are determined by their points. -/
theorem formPoint_injective : Function.Injective (formPoint (Q := Q) hI) := fun δ δ' h ↦ by
  refine Subtype.ext (LinearMap.ext fun f ↦ add_left_cancel (a := algebraMap k C (counit f)) ?_)
  exact congrArg (fun g : WithConv (H →ₐ[k] C) ↦ g.ofConv f) h

/-- The point of a sum of forms is the product of the points. -/
theorem formPoint_add (δ δ' : adjointForms Q I) :
    formPoint hI (δ + δ') = formPoint hI δ * formPoint hI δ' := by
  refine WithConv.ofConv_injective (AlgHom.ext fun f ↦ ?_)
  rw [formPoint_apply, AlgHom.convMul_apply]
  let L₁ : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ (counit (R := k)).lTensor H
  let L₂ : H ⊗[k] H →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ (counit (R := k)).rTensor H
  have key : ∀ z : H ⊗[k] H, Algebra.TensorProduct.lift (formPoint hI δ).ofConv
      (formPoint hI δ').ofConv (fun _ _ ↦ Commute.all _ _) z =
        algebraMap k C (counit (L₂ z)) + δ.1 (L₁ z) + δ'.1 (L₂ z) := by
    intro z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul a b =>
      have hL₁ : L₁ (a ⊗ₜ b) = counit (R := k) b • a := by simp [L₁]
      have hL₂ : L₂ (a ⊗ₜ b) = counit (R := k) a • b := by simp [L₂]
      rw [Algebra.TensorProduct.lift_tmul, formPoint_apply, formPoint_apply, hL₁, hL₂]
      simp only [map_smul, smul_eq_mul, map_mul]
      simp only [Algebra.smul_def]
      linear_combination mul_eq_zero_of_sq_eq_bot hI (δ.2.2.1 a) (δ'.2.2.1 b)
  rw [key, show L₁ (comul f) = f by simp [L₁], show L₂ (comul f) = f by simp [L₂]]
  simp [add_assoc]

/-- The point of zero is the unit. -/
theorem formPoint_zero : formPoint (Q := Q) hI 0 = 1 :=
  WithConv.ofConv_injective (AlgHom.ext fun f ↦ by simp [formPoint_apply])

include hI in
/-- A point congruent to one modulo `I` is covariant exactly when it is the point of a form. -/
theorem exists_formPoint_eq_iff (hQ : Q.IsAlgebraCoaction) (γ : WithConv (H →ₐ[k] C)) :
    (∃ δ, formPoint (Q := Q) hI δ = γ) ↔
      hQ.IsCovariant γ ∧ ∀ f, γ.ofConv f - algebraMap k C (counit f) ∈ I := by
  have hE : ∀ f, (counit (R := k) (A := H)).rTensor H (inverseConjugation f) = counit f ⊗ₜ[k] 1 := by
    intro f
    have h := counitLeft_conjugationAlgHom (k := k) f
    have hl : ∀ z : H ⊗[k] H, TensorProduct.lid k H ((counit (R := k)).rTensor H
        (Algebra.TensorProduct.map (AlgHom.id k H) (antipodeAlgHom k H) z)) =
        antipode k (Algebra.TensorProduct.lid k H
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H) z)) := fun z ↦ by
      induction z with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    apply (TensorProduct.lid k H).injective
    refine (hl _).trans ((congrArg (antipode k) h).trans ?_)
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.lid_tmul]
  have hU : ∀ (δ : H →ₗ[k] C) (f : H),
      (Algebra.linearMap k C ∘ₗ counit + δ).rTensor H (inverseConjugation f) =
        algebraMap k C (counit f) ⊗ₜ 1 + δ.rTensor H (inverseConjugation f) := fun δ f ↦ by
    rw [LinearMap.rTensor_add, LinearMap.add_apply, LinearMap.rTensor_comp_apply, hE]
    simp
  have he : ∀ c, Q.coact (algebraMap k C c) = algebraMap k C c ⊗ₜ 1 := fun c ↦ by
    rw [← hQ.algHom_apply, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  constructor
  · rintro ⟨δ, rfl⟩
    refine ⟨(hQ.isCovariant_iff _).2 (AlgHom.ext fun f ↦ ?_), fun f ↦ by
      simpa [formPoint_apply] using δ.2.2.1 f⟩
    have hlin : (formPoint hI δ).ofConv.toLinearMap = Algebra.linearMap k C ∘ₗ counit + δ.1 :=
      LinearMap.ext fun g ↦ formPoint_apply hI δ g
    rw [AlgHom.comp_apply, AlgHom.comp_apply, map_id_apply_eq_rTensor, hlin, hU,
      hQ.algHom_apply, formPoint_apply, map_add, δ.2.2.2, he]
  · rintro ⟨hγ, hmem⟩
    let δ : H →ₗ[k] C := γ.ofConv.toLinearMap - Algebra.linearMap k C ∘ₗ counit
    have hγδ : Algebra.linearMap k C ∘ₗ counit + δ = γ.ofConv.toLinearMap := by simp [δ]
    have hval : ∀ f, γ.ofConv f = algebraMap k C (counit f) + δ f := fun f ↦ by simp [δ]
    have hm : ∀ f, δ f ∈ I := fun f ↦ by simpa [hval] using hmem f
    refine ⟨⟨δ, fun x y ↦ ?_, hm, fun f ↦ ?_⟩, WithConv.ofConv_injective
      (AlgHom.ext fun f ↦ (hval f).symm)⟩
    · have h := map_mul γ.ofConv x y
      rw [hval, hval, hval, Bialgebra.counit_mul, map_mul] at h
      rw [Algebra.smul_def, Algebra.smul_def]
      linear_combination h + mul_eq_zero_of_sq_eq_bot hI (hm x) (hm y)
    · have h := DFunLike.congr_fun ((hQ.isCovariant_iff γ).1 hγ) f
      rw [AlgHom.comp_apply, AlgHom.comp_apply, map_id_apply_eq_rTensor, hQ.algHom_apply, hval,
        map_add, he, ← hγδ, hU] at h
      exact add_left_cancel h

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
  {hP : P.IsAlgebraCoaction}

include hI in
/-- Twisting by the point of a form moves values by elements of the ideal. -/
theorem act_formPoint_sub_mem (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] C) (δ : adjointForms Q I)
    (a : A) : hP.act x (formPoint hI δ) a - x a ∈ I := by
  have key : ∀ z : A ⊗[k] H, Algebra.TensorProduct.lift x (formPoint hI δ).ofConv
      (fun _ _ ↦ Commute.all _ _) z -
        x (TensorProduct.rid k A ((counit (R := k)).lTensor A z)) ∈ I := by
    intro z
    induction z with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, add_sub_add_comm]; exact I.add_mem hy hy'
    | tmul b f =>
      have e : x b * (algebraMap k C (counit f) + δ.1 f) - x (counit (R := k) f • b) =
          x b * δ.1 f := by
        rw [map_smul, Algebra.smul_def]; ring
      simp only [Algebra.TensorProduct.lift_tmul, formPoint_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
      rw [e]
      exact I.mul_mem_left _ (δ.2.2.1 f)
  simpa [IsAlgebraCoaction.act_apply, P.rid_lTensor_counit_coact] using key (P.coact a)

include hI in
/-- Two equivariant maps out of a torsor that lie over the same map of bases and agree modulo a
square-zero ideal differ by exactly one adjoint form. -/
theorem IsAlgebraCoaction.IsTorsor.existsUnique_adjointForm (h : hP.IsTorsor R)
    (hQ : Q.IsAlgebraCoaction) (x y : A →ₐ[k] C) (hx : P.IsEquivariant Q x.toLinearMap)
    (hy : P.IsEquivariant Q y.toLinearMap)
    (hxy : ∀ r, x (algebraMap R A r) = y (algebraMap R A r)) (hmem : ∀ a, y a - x a ∈ I) :
    ∃! δ : adjointForms Q I, hP.act x (formPoint hI δ) = y := by
  let γ := h.translation x y hxy
  have hγ : hP.act x γ = y := h.act_translation x y hxy
  let q : C →ₐ[k] C ⧸ I := Ideal.Quotient.mkₐ k I
  have hq : toConv (q.comp γ.ofConv) = 1 := by
    refine (h.existsUnique_act_eq (q.comp x) (q.comp x) fun _ ↦ rfl).unique ?_ (hP.act_one _)
    rw [← hP.comp_act, hγ]
    exact AlgHom.ext fun a ↦ Ideal.Quotient.eq.2 (hmem a)
  have hcov : hQ.IsCovariant γ := (h.isEquivariant_act_iff hQ x hx γ).1 (by rw [hγ]; exact hy)
  have hmod : ∀ f, γ.ofConv f - algebraMap k C (counit f) ∈ I := fun f ↦ by
    refine Ideal.Quotient.eq.1 ?_
    have := congrArg (fun g : WithConv (H →ₐ[k] C ⧸ I) ↦ g.ofConv f) hq
    simpa [q] using this
  obtain ⟨δ, hδ⟩ := (exists_formPoint_eq_iff hI hQ γ).2 ⟨hcov, hmod⟩
  refine ⟨δ, by show hP.act x _ = y; rw [hδ, hγ], fun δ' hδ' ↦ formPoint_injective hI ?_⟩
  exact (h.eq_translation hxy hδ').trans hδ.symm

/-- A stable ideal is sent into `J` together with the group coordinates, by maps sending it
there. -/
theorem comp_adjointForm_eq (hP : P.IsAlgebraCoaction) {I₁ : Ideal A}
    (hI₁ : P.IsStable (I₁.restrictScalars k)) {x : A →ₐ[k] C} (hxI : ∀ i ∈ I₁, x i ∈ I)
    (ε : adjointForms Q I) (δ : adjointForms P I₁) :
    (hP.act x (formPoint hI ε)).toLinearMap ∘ₗ δ.1 = x.toLinearMap ∘ₗ δ.1 := by
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨z, hz⟩ := hI₁ _ (δ.2.2.1 f)
  have key : ∀ z : (I₁.restrictScalars k : Submodule k A) ⊗[k] H,
      Algebra.TensorProduct.lift x (formPoint hI ε).ofConv (fun _ _ ↦ Commute.all _ _)
        ((I₁.restrictScalars k).subtype.rTensor H z) =
      x (TensorProduct.rid k A ((counit (R := k)).lTensor A
        ((I₁.restrictScalars k).subtype.rTensor H z))) := by
    intro z
    induction z with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b f =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, Algebra.TensorProduct.lift_tmul,
        formPoint_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      rw [mul_add, mul_eq_zero_of_sq_eq_bot hI (hxI _ b.2) (ε.2.2.1 f), add_zero,
        Algebra.smul_def, mul_comm]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, IsAlgebraCoaction.act_apply]
  rw [← hz, key, hz, P.rid_lTensor_counit_coact]

/-- The kernel of an equivariant map is stable. -/
theorem isStable_ker {P' : RightComodule k H C} (π : A →ₐ[k] C)
    (hπ : P.IsEquivariant P' π.toLinearMap) :
    P.IsStable ((RingHom.ker π.toRingHom).restrictScalars k) := by
  intro a ha
  have hker : (RingHom.ker π.toRingHom).restrictScalars k = LinearMap.ker π.toLinearMap := rfl
  have hex : Function.Exact ((LinearMap.ker π.toLinearMap).subtype.rTensor H)
      (π.toLinearMap.rTensor H) :=
    Module.Flat.rTensor_exact H (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)
  rw [hker] at ha ⊢
  refine (hex _).1 ?_
  rw [hπ.apply, LinearMap.mem_ker.1 ha, map_zero]

end RightComodule
