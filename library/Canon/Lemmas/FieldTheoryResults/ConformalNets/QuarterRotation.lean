/-
The quarter turn of the vacuum circle of a net.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Representation
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation

/-!
# The quarter turn of the vacuum circle

The quarter turn exists, is unique and is natural in isomorphisms of nets, since the Möbius
representation is. It differs by a unitary of the centre from the real one, which carries the
reflection of the gluing interval to the modular conjugation.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isQuarterRotation`: existence.
* `FieldTheoryResults.ConformalNets.IsQuarterRotation.natural`: naturality.
* `FieldTheoryResults.ConformalNets.IsQuarterRotation.unique`: uniqueness.
* `FieldTheoryResults.ConformalNets.IsQuarterRotation.exists_center`: the difference to the real one.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {M : StandardForm (A.alg gluingInterval).alg}
  {S : StandardForm (A.alg upperHalf).alg} {W W' : M.space ≃ₗᵢ[ℂ] S.space}

/-- The affine identification of the gluing interval with the upper half. -/
theorem coe_affine_gluingInterval (t : gluingInterval.carrier) :
    (Interval.affine gluingInterval upperHalf t : ℝ) = 3 / 2 * t := by
  rw [Interval.coe_affine_apply]
  norm_num [gluingInterval, upperHalf]
  ring

/-- **The quarter turn exists.** -/
theorem exists_isQuarterRotation (hA : A.IsConformal) (M : StandardForm (A.alg gluingInterval).alg)
    (S : StandardForm (A.alg upperHalf).alg) : ∃ W, IsQuarterRotation (B := A) M S W := by
  obtain ⟨U, hU⟩ := exists_isMoebiusRepresentation hA S
  obtain ⟨σ, hσ, hσ'⟩ := exists_gluingHom A
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary M S σ hσ
  exact ⟨Z.trans (U ⟨_, addRight_mem_moebiusCover (-1)⟩), U, ⟨_, addRight_mem_moebiusCover (-1)⟩,
    Interval.affine gluingInterval upperHalf, σ, Z, ⟨hU, fun t => (sub_eq_add_neg t 1).symm⟩,
    ⟨coe_affine_gluingInterval, hσ'⟩, hZ, fun _ => rfl⟩

/-- **The quarter turn is natural** in isomorphisms of nets. -/
theorem IsQuarterRotation.natural (hA : A.IsConformal)
    {M' : StandardForm (B.alg gluingInterval).alg} {S' : StandardForm (B.alg upperHalf).alg}
    {W' : M'.space ≃ₗᵢ[ℂ] S'.space}
    (h : IsQuarterRotation (B := A) M S W) (h' : IsQuarterRotation (B := B) M' S' W')
    {α : NetIso A B} {U : M.space ≃ₗᵢ[ℂ] M'.space} {V : S.space ≃ₗᵢ[ℂ] S'.space}
    (hU : IsCanonicalUnitary M M' (α.hom gluingInterval) U)
    (hV : IsCanonicalUnitary S S' (α.hom upperHalf) V) (v : M.space) : V (W v) = W' (U v) := by
  obtain ⟨P, q, e, σ, Z, ⟨hP, hq⟩, ⟨he, hσ⟩, hZ, hW⟩ := h
  obtain ⟨P', q', e', σ', Z', ⟨hP', hq'⟩, ⟨he', hσ'⟩, hZ', hW'⟩ := h'
  obtain rfl : q = q' := Subtype.ext (DFunLike.ext _ _ fun t => (hq t).trans (hq' t).symm)
  obtain ⟨σ₀, hb, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => by
    rw [hσ, hσ₀, A.map_congr fun t => (he t).trans (coe_affine_gluingInterval t).symm]
  have hσσ : σ'.comp (α.hom gluingInterval) = (α.hom upperHalf).comp σ :=
    NormalStarAlgHom.ext fun y => by
      show σ' (α.hom gluingInterval y) = α.hom upperHalf (σ y)
      rw [hσ, hσ', α.natural, B.map_congr fun t => (he' t).trans (he t).symm]
  have hZV : Z.trans V = U.trans Z' :=
    (show IsCanonicalUnitary M S' (σ'.comp (α.hom gluingInterval)) (Z.trans V) from
      hσσ ▸ hZ.trans hV).unique (hσσ ▸ (α.bijective upperHalf).comp hb) (hU.trans hZ')
  rw [hW, hW', hP.natural hA hP' hV]
  exact congrArg (P' q) (DFunLike.congr_fun hZV v)

/-- **The quarter turn is unique.** -/
theorem IsQuarterRotation.unique (hA : A.IsConformal) (h : IsQuarterRotation (B := A) M S W)
    (h' : IsQuarterRotation (B := A) M S W') : W = W' :=
  LinearIsometryEquiv.ext (h.natural hA h' (α := NetIso.id A) (isCanonicalUnitary_id M)
    (isCanonicalUnitary_id S))

/-- **The quarter turn differs by a unitary of the centre from the real one.** -/
theorem IsQuarterRotation.exists_center (hA : A.IsConformal) (hfin : A.IsFinite)
    (h : IsQuarterRotation (B := A) M S W) {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (hl : IsCircleWord l)
    (hw : ∀ t, wordFun l t = t - 1)
    (h' : IsRealGapUnit l id M S (LinearIsometryEquiv.refl ℂ S.space) W') :
    ∃ z : (A.alg gluingInterval).Elements, (∀ x, z * x = x * z) ∧ ∀ v, W v = W' (M.rep z v) := by
  obtain ⟨P, q, e, σ, Z, ⟨hP, hq⟩, ⟨he, hσ⟩, hZ, hW⟩ := h
  obtain ⟨C, R, V, σ', Z', f, τ, G, hR, hV, hσ', hZ', hf, hτ, hτb, hG, hW'⟩ := h'
  obtain ⟨σ₀, hb, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => by
    rw [hσ, hσ₀, A.map_congr fun t => (he t).trans (coe_affine_gluingInterval t).symm]
  obtain rfl : σ = σ' := NormalStarAlgHom.ext fun y => (hσ₀ y).trans (hσ' y).symm
  obtain rfl : Z = Z' := hZ.unique hb hZ'
  have hG₁ : ∀ v, G v = v := fun v => by
    have e : τ = NormalStarAlgHom.id _ := NormalStarAlgHom.ext fun y => by
      rw [hτ, A.map_congr (g := Interval.Emb.id _) fun t => hf t, A.map_id]
      rfl
    subst e
    exact DFunLike.congr_fun (hG.unique hτb (isCanonicalUnitary_id S)) v
  have hqi : C.Implements (onCircle R (P q)) fun t => t - 1 := by
    have h : C.Implements (onCircle R (P q)) q.1 := (isMoebiusRepresentation_iff hA hR).1 hP q
    rwa [show ⇑q.1 = fun t => t - 1 from funext hq] at h
  have hturn : IsCircleDiffeo fun t : ℝ => t - 1 :=
    ⟨contDiff_id.sub contDiff_const, fun t => by simp, fun t => by ring⟩
  have hT := commutesWithArcs_of_implements hturn (hV.implements hA hfin hR hl hw) hqi
  obtain ⟨x, hx⟩ := exists_act_of_commutesWithArcs hR hT
  obtain ⟨z, rfl⟩ := hb.2 x
  have key : ∀ y v, R (Z (M.rep y v)) = C.act upperHalf Net.upperHalf_length (σ y) (R (Z v)) :=
    fun y v => (congrArg R (hZ.1 y v)).trans (hR.1 _ _)
  refine ⟨z, fun y => M.rep_injective (ContinuousLinearMap.ext fun v => Z.injective
    (R.injective ?_)), fun v => ?_⟩
  · rw [map_mul, map_mul]
    show R (Z (M.rep z (M.rep y v))) = R (Z (M.rep y (M.rep z v)))
    rw [key, key, key, key, hx]
    exact DFunLike.congr_fun (hT upperHalf Net.upperHalf_length (σ y)).eq (R (Z v))
  · rw [hW, hW', key, hx, hG₁]
    refine (R.symm_apply_eq.2 ?_).symm
    show (V * (star V * onCircle R (P q)) : unitary (C.space →L[ℂ] C.space)).1 (R (Z v)) = _
    rw [← mul_assoc, Unitary.mul_star_self, one_mul]
    exact congrArg (fun w => R (P q w)) (R.symm_apply_apply _)

end FieldTheoryResults.ConformalNets
