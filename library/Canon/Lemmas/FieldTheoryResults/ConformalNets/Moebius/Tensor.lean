/-
The Möbius representation and the quarter turn of a tensor product of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.TensorGapUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.QuarterRotation

/-!
# The Möbius representation of a tensor product of nets

A standard form of a tensor product of nets can be read as the tensor product of standard forms of
the factors. The Möbius representation on it is then the tensor product of those of the factors,
because it is unique, and so is the quarter turn.

## Main results

* `FieldTheoryResults.ConformalNets.IsVacuumCircle.isInnerImplementer`: implementers on a vacuum circle are
  inner.
* `FieldTheoryResults.ConformalNets.IsMoebiusRepresentation.tensor`: the Möbius representation.
* `FieldTheoryResults.ConformalNets.IsQuarterRotation.tensor`: the quarter turn.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Inner

variable {A : Net} {C : Net.CircleRep A} {S : StandardForm (A.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space}

/-- **On a vacuum circle every implementer is inner**: it differs from an inner one by an operator
of the centre, which is commutative. -/
theorem IsVacuumCircle.isInnerImplementer (hR : IsVacuumCircle C S R) (hA : A.IsConformal)
    {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) {V : unitary (C.space →L[ℂ] C.space)}
    (hV : C.Implements V Φ) : IsInnerImplementer C V Φ := by
  obtain ⟨W, hW⟩ := exists_isInnerImplementer C hA hΦ
  refine ⟨hV, fun T hT => ?_⟩
  have h := (hW.2 T hT).mul_right
    (commute_of_commutesWithArcs hR hT (commutesWithArcs_of_implements hΦ hW.1 hV))
  rwa [← Submonoid.coe_mul, ← mul_assoc, Unitary.mul_star_self, one_mul] at h

/-- The quarter turn carries an operator that commutes with both actions of the gluing interval to
one that commutes with the left action of the upper half. -/
theorem IsQuarterRotation.apply_rep (hA : A.IsConformal)
    {M : StandardForm (A.alg gluingInterval).alg} {W : M.space ≃ₗᵢ[ℂ] S.space}
    (h : IsQuarterRotation (B := A) M S W) {u : M.space ≃ₗᵢ[ℂ] M.space}
    (hl : ∀ x v, u (M.rep x v) = M.rep x (u v))
    (hr : ∀ x v, u ((M.right x).unop v) = (M.right x).unop (u v)) {k : S.space ≃ₗᵢ[ℂ] S.space}
    (hk : ∀ v, k (W v) = W (u v)) (x : (A.alg upperHalf).Elements) (v : S.space) :
    k (S.rep x v) = S.rep x (k v) := by
  obtain ⟨P, q, e, σ, Z, ⟨hP, hq⟩, ⟨he, hσ⟩, hZ, hW⟩ := h
  obtain ⟨σ₀, hb, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => by
    rw [hσ, hσ₀, A.map_congr fun t => (he t).trans (coe_affine_gluingInterval t).symm]
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  -- moved by the canonical unitary alone, the operator commutes with the circle
  let k₀ : S.space ≃ₗᵢ[ℂ] S.space := Z.symm.trans (u.trans Z)
  have hk₀ : ∀ v, k₀ (Z v) = Z (u v) := fun v => congrArg (fun t => Z (u t)) (Z.symm_apply_apply v)
  have h₁ : ∀ y v, k₀ (S.rep y v) = S.rep y (k₀ v) := fun y v => by
    obtain ⟨x, rfl⟩ := hb.2 y
    obtain ⟨v, rfl⟩ := Z.surjective v
    exact (congrArg k₀ (hZ.1 x v)).symm.trans ((hk₀ _).trans ((congrArg Z (hl x v)).trans
      ((hZ.1 x _).trans (congrArg (S.rep (σ x)) (hk₀ v).symm))))
  have h₂ : ∀ y v, k₀ ((S.right y).unop v) = (S.right y).unop (k₀ v) := fun y v => by
    obtain ⟨x, rfl⟩ := hb.2 y
    obtain ⟨v, rfl⟩ := Z.surjective v
    exact (congrArg k₀ (hZ.right x v)).symm.trans ((hk₀ _).trans ((congrArg Z (hr x v)).trans
      ((hZ.right x _).trans (congrArg (S.right (σ x)).unop (hk₀ v).symm))))
  have hR₀ : ∀ (G : S.space ≃ₗᵢ[ℂ] S.space) v,
      (onCircle R G : C.space →L[ℂ] C.space) (R v) = R (G v) := fun G v =>
    congrArg (fun t => R (G t)) (R.symm_apply_apply v)
  have hX : CommutesWithArcs C (onCircle R k₀ : C.space →L[ℂ] C.space) := by
    refine Net.CircleRep.commute_act_of_upper_lower hA
      (fun x => ContinuousLinearMap.ext fun t => ?_) fun y => ContinuousLinearMap.ext fun t => ?_
    · obtain ⟨v, rfl⟩ := R.surjective t
      exact (congrArg (onCircle R k₀ : C.space →L[ℂ] C.space) (hR.1 x v)).symm.trans
        ((hR₀ k₀ _).trans ((congrArg R (h₁ x v)).trans ((hR.1 x _).trans
          (congrArg (C.act upperHalf Net.upperHalf_length x) (hR₀ k₀ v).symm))))
    · obtain ⟨v, rfl⟩ := R.surjective t
      let r : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
        (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
      obtain ⟨x, rfl⟩ : ∃ x, A.map Net.toLowerHalf x = y := ⟨A.map r y, by
        rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _) (fun t => sub_sub_cancel _ _),
          A.map_id]⟩
      exact (congrArg (onCircle R k₀ : C.space →L[ℂ] C.space) (hR.2 x v)).symm.trans
        ((hR₀ k₀ _).trans ((congrArg R (h₂ x v)).trans ((hR.2 x _).trans
          (congrArg (C.act Net.lowerHalf Net.lowerHalf_length _) (hR₀ k₀ v).symm))))
  -- so the rotation does not move it further
  have hc := (hR.isInnerImplementer hA (isCircleDiffeo_coe q)
    ((isMoebiusRepresentation_iff hA hR).1 hP q)).2 _ hX
  have e : ∀ v, k v = k₀ v := fun v => by
    obtain ⟨v, rfl⟩ := W.surjective v
    have hv := DFunLike.congr_fun hc.eq (R (Z v))
    change (onCircle R k₀ : C.space →L[ℂ] C.space) ((onCircle R (P q) : C.space →L[ℂ] C.space)
      (R (Z v))) = (onCircle R (P q) : C.space →L[ℂ] C.space)
        ((onCircle R k₀ : C.space →L[ℂ] C.space) (R (Z v))) at hv
    rw [hR₀, hR₀, hR₀, hR₀, hk₀, ← hW, ← hW] at hv
    exact (hk v).trans (R.injective hv).symm
  rw [e, e, h₁]

end Inner

variable {A B T : Net} {τ : Net.TensorProduct A B T}
  {S₁ : StandardForm (A.alg upperHalf).alg} {S₂ : StandardForm (B.alg upperHalf).alg}
  {S : StandardForm (T.alg upperHalf).alg} {w : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space}

/-- **The Möbius representation of a tensor product of nets is the tensor product of the Möbius
representations.** -/
theorem IsMoebiusRepresentation.tensor (hA : A.IsConformal) (hB : B.IsConformal)
    (hT : T.IsConformal) (hw : IsTensorStandard (τ.iso upperHalf) w)
    {U₁ : moebiusCover →* (S₁.space ≃ₗᵢ[ℂ] S₁.space)} (h₁ : IsMoebiusRepresentation S₁ U₁)
    {U₂ : moebiusCover →* (S₂.space ≃ₗᵢ[ℂ] S₂.space)} (h₂ : IsMoebiusRepresentation S₂ U₂)
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : IsMoebiusRepresentation S U)
    (σ : moebiusCover) (v : S.space) :
    w (U σ v) = map ((U₁ σ).toContinuousLinearEquiv : S₁.space →L[ℂ] S₁.space)
      ((U₂ σ).toContinuousLinearEquiv : S₂.space →L[ℂ] S₂.space) (w v) := by
  choose m hm using fun σ => exists_unitary_eq_map (U₁ σ) (U₂ σ)
  have hmul : ∀ σ ρ t, m (σ * ρ) t = m σ (m ρ t) := fun σ ρ t => by
    rw [hm, hm, hm, ← ContinuousLinearMap.comp_apply, ← HilbertTensor.map_comp]
    exact congrArg₂ (fun a b => map a b t)
      (ContinuousLinearMap.ext fun v => DFunLike.congr_fun (map_mul U₁ σ ρ) v)
      (ContinuousLinearMap.ext fun v => DFunLike.congr_fun (map_mul U₂ σ ρ) v)
  let U₀ : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space) :=
    MonoidHom.mk' (fun σ => w.trans ((m σ).trans w.symm)) fun σ ρ =>
      LinearIsometryEquiv.ext fun v => by
        show w.symm (m (σ * ρ) (w v)) = w.symm (m σ (w (w.symm (m ρ (w v)))))
        rw [w.apply_symm_apply, hmul]
  have hU₀ : ∀ σ v, w (U₀ σ v) = m σ (w v) := fun σ v => w.apply_symm_apply _
  obtain ⟨C₁, R₁, hR₁⟩ := exists_isVacuumCircle hA S₁
  obtain ⟨C₂, R₂, hR₂⟩ := exists_isVacuumCircle hB S₂
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hT S
  obtain ⟨q, hq⟩ := exists_unitary_eq_map R₁ R₂
  let Q : C.space ≃ₗᵢ[ℂ] HilbertTensor C₁.space C₂.space := R.symm.trans (w.trans q)
  have hQ : ∀ s, Q (R s) = map (R₁.toContinuousLinearEquiv : S₁.space →L[ℂ] C₁.space)
      (R₂.toContinuousLinearEquiv : S₂.space →L[ℂ] C₂.space) (w s) := fun s =>
    (congrArg (fun a => q (w a)) (R.symm_apply_apply s)).trans (hq _)
  have h₀ : IsMoebiusRepresentation S U₀ := (isMoebiusRepresentation_iff hT hR).2 fun σ => by
    have hσ := isCircleDiffeo_coe σ
    obtain ⟨V, hV, hVv⟩ := (hR₁.isInnerImplementer hA hσ
      ((isMoebiusRepresentation_iff hA hR₁).1 h₁ σ)).tensor (hw.tensorCircle hA hB hR₁ hR₂ hR hQ) hσ
        (hR₂.isInnerImplementer hB hσ ((isMoebiusRepresentation_iff hB hR₂).1 h₂ σ))
    have hi : C.Implements V σ.1 := hV.1
    rwa [show V = onCircle R (U₀ σ) from Subtype.ext (ContinuousLinearMap.ext fun t => ?_)] at hi
    obtain ⟨s, rfl⟩ := R.surjective t
    refine Q.injective ((hVv _).trans (Eq.trans ?_ ((congrArg (fun t => Q (R (U₀ σ t)))
      (R.symm_apply_apply s)).trans ((hQ _).trans (congrArg (map _ _) ((hU₀ σ s).trans
        (hm σ _))))).symm))
    rw [hQ, ← ContinuousLinearMap.comp_apply, ← HilbertTensor.map_comp,
      ← ContinuousLinearMap.comp_apply, ← HilbertTensor.map_comp]
    exact congrArg₂ (fun a b => map a b (w s))
      (ContinuousLinearMap.ext fun v => congrArg (fun t => R₁ (U₁ σ t)) (R₁.symm_apply_apply v))
      (ContinuousLinearMap.ext fun v => congrArg (fun t => R₂ (U₂ σ t)) (R₂.symm_apply_apply v))
  rw [h.unique hT h₀, hU₀, hm]

variable {M₁ : StandardForm (A.alg gluingInterval).alg}
  {M₂ : StandardForm (B.alg gluingInterval).alg} {M : StandardForm (T.alg gluingInterval).alg}
  {wM : M.space ≃ₗᵢ[ℂ] HilbertTensor M₁.space M₂.space}

/-- **The quarter turn of a tensor product of nets is the tensor product of the quarter turns.** -/
theorem IsQuarterRotation.tensor (hA : A.IsConformal) (hB : B.IsConformal) (hT : T.IsConformal)
    (hM : IsTensorStandard (τ.iso gluingInterval) wM) (hw : IsTensorStandard (τ.iso upperHalf) w)
    {W₁ : M₁.space ≃ₗᵢ[ℂ] S₁.space} (h₁ : IsQuarterRotation (B := A) M₁ S₁ W₁)
    {W₂ : M₂.space ≃ₗᵢ[ℂ] S₂.space} (h₂ : IsQuarterRotation (B := B) M₂ S₂ W₂)
    {W : M.space ≃ₗᵢ[ℂ] S.space} (h : IsQuarterRotation (B := T) M S W) (v : M.space) :
    w (W v) = map (W₁.toContinuousLinearEquiv : M₁.space →L[ℂ] S₁.space)
      (W₂.toContinuousLinearEquiv : M₂.space →L[ℂ] S₂.space) (wM v) := by
  obtain ⟨P₁, q₁, e₁, σ₁, Z₁, ⟨hP₁, hq₁⟩, ⟨he₁, hσ₁⟩, hZ₁, hW₁⟩ := h₁
  obtain ⟨P₂, q₂, e₂, σ₂, Z₂, ⟨hP₂, hq₂⟩, ⟨he₂, hσ₂⟩, hZ₂, hW₂⟩ := h₂
  obtain ⟨P, q, e, σ, Z, ⟨hP, hq⟩, ⟨he, hσ⟩, hZ, hW⟩ := h
  obtain rfl : q₁ = q := Subtype.ext (DFunLike.ext _ _ fun t => (hq₁ t).trans (hq t).symm)
  obtain rfl : q₂ = q₁ := Subtype.ext (DFunLike.ext _ _ fun t => (hq₂ t).trans (hq₁ t).symm)
  have hZv : w (Z v) = map (Z₁.toContinuousLinearEquiv : M₁.space →L[ℂ] S₁.space)
      (Z₂.toContinuousLinearEquiv : M₂.space →L[ℂ] S₂.space) (wM v) := by
    refine hM.canonicalUnitary_apply (τ.bijective _) hw
      ⟨fun z x hz => ?_, fun z y hz => ?_, τ.bijective _, τ.bijective _⟩ hZ₁ hZ₂ hZ v
    · rw [hσ, τ.map_left e z x hz, hσ₁, A.map_congr fun t => (he t).trans (he₁ t).symm]
    · rw [hσ, τ.map_right e z y hz, hσ₂, B.map_congr fun t => (he t).trans (he₂ t).symm]
  rw [hW, hP₁.tensor hA hB hT hw hP₂ hP, hZv, ← ContinuousLinearMap.comp_apply,
    ← HilbertTensor.map_comp]
  exact congrArg₂ (fun a b => map a b (wM v)) (ContinuousLinearMap.ext fun a => (hW₁ a).symm)
    (ContinuousLinearMap.ext fun a => (hW₂ a).symm)

end FieldTheoryResults.ConformalNets
