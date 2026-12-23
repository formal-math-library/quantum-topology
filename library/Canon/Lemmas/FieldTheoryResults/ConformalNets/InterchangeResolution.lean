/-
Resolutions with equal Gram operators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionResolution

/-!
# Resolutions with equal Gram operators

A resolution `a` of a space into another identifies it with the range of the projection whose
entries are `a p (a q)⋆`. So two spaces resolved into one space with equal entries are unitarily
equivalent, and operators with equal entries correspond. Resolutions compose, and a resolution of
the second factor of a fusion into the standard form gives one of the fusion into the first factor
whose entries are right actions.

## Main results

* `FieldTheoryResults.ConformalNets.IsResolution.of_hasSum`, `IsResolution.comp`: composites.
* `FieldTheoryResults.ConformalNets.exists_unitary_of_gram`, `IsResolution.intertwine`: equal entries.
* `FieldTheoryResults.ConformalNets.exists_gram_first_factor`: the entries on a fusion.
-/

universe u

open Filter Topology VonNeumannAlgebra VonNeumannAlgebra.StandardForm
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {κ κ' E E₀ E₁ F : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The adjoint of the isometry of a resolution on a vector in one place. -/
theorem adjoint_isometry_single [DecidableEq κ] {T : κ → (E →L[ℂ] E₀)}
    (U : E →ₗᵢ[ℂ] lp (fun _ : κ => E₀) 2) (hU : ∀ v i, U v i = T i v) (i : κ) (w : E₀) :
    U.toContinuousLinearMap.adjoint (lp.single 2 i w) = (T i).adjoint w :=
  ext_inner_right ℂ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_single_left]
    exact congrArg _ (hU v i)

/-- **Maps that preserve the norm together resolve the identity.** -/
theorem IsResolution.of_hasSum {T : κ → (E →L[ℂ] E₀)}
    (h : ∀ v, HasSum (fun i => ‖T i v‖ ^ 2) (‖v‖ ^ 2)) : IsResolution T := by
  classical
  have hmem : ∀ u : E, Memℓp (fun i => T i u) 2 := fun u =>
    memℓp_gen <| by simpa using (h u).summable
  let U₀ : E →ₗ[ℂ] lp (fun _ : κ => E₀) 2 :=
    { toFun := fun u => ⟨fun i => T i u, hmem u⟩
      map_add' := fun u w => lp.ext (funext fun i => map_add _ u w)
      map_smul' := fun c u => lp.ext (funext fun i => map_smul _ c u) }
  let U : E →ₗᵢ[ℂ] lp (fun _ : κ => E₀) 2 := ⟨U₀, fun u => by
    have h1 : HasSum (fun i => ‖U₀ u i‖ ^ 2) (‖U₀ u‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num) (U₀ u)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique (h u))⟩
  let u : E →L[ℂ] lp (fun _ : κ => E₀) 2 := U.toContinuousLinearMap
  have hsum : ∀ (s : Finset κ) v, (∑ i ∈ s, (T i).adjoint ∘L T i) v =
      u.adjoint (∑ i ∈ s, lp.single 2 i (U v i)) := fun s v => by
    rw [sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (adjoint_isometry_single U (fun _ _ => rfl) i (T i v)).symm
  have hu : u.adjoint ∘L u = 1 := (u.norm_map_iff_adjoint_comp_self).1 U.norm_map
  have hu1 : ‖u.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact U.norm_toContinuousLinearMap_le
  refine ⟨fun s => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_, fun v => ?_⟩
  · rw [hsum, one_mul]
    refine (u.adjoint.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu1).trans ?_)
    have h' := lp.norm_sum_single (p := 2) (by norm_num) (fun i => U v i) s
    have h2 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (U v) s
    rw [← U.norm_map v, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h' h2
    rw [h']
    exact h2
  · have h' := (u.adjoint.continuous.tendsto _).comp
      (lp.hasSum_single (p := 2) (by norm_num) (U v))
    rw [show u.adjoint (U v) = v from DFunLike.congr_fun hu v] at h'
    exact h'.congr fun s => (hsum s v).symm

/-- **Resolutions compose.** -/
theorem IsResolution.comp {T : κ → (E →L[ℂ] E₁)} {S : κ' → (E₁ →L[ℂ] E₀)} (hT : IsResolution T)
    (hS : IsResolution S) : IsResolution fun p : κ × κ' => S p.2 ∘L T p.1 := by
  refine IsResolution.of_hasSum fun v => ?_
  have hfib : ∀ i, HasSum (fun j => ‖(S j ∘L T i) v‖ ^ 2) (‖T i v‖ ^ 2) :=
    fun i => hS.hasSum_norm_sq (T i v)
  have hsum : Summable fun p : κ × κ' => ‖(S p.2 ∘L T p.1) v‖ ^ 2 :=
    (summable_prod_of_nonneg fun p => sq_nonneg _).2 ⟨fun i => (hfib i).summable,
      (hT.hasSum_norm_sq v).summable.congr fun i => (hfib i).tsum_eq.symm⟩
  convert hsum.hasSum using 1
  exact (hT.hasSum_norm_sq v).unique (hsum.hasSum.prod_fiberwise hfib)

/-- Maps out of a resolved space agree when they agree on the images of the adjoints. -/
theorem IsResolution.hom_ext {T : κ → (E →L[ℂ] E₀)} (hT : IsResolution T) {A B : E →L[ℂ] F}
    (h : ∀ i, A ∘L (T i).adjoint = B ∘L (T i).adjoint) : A = B := by
  refine ContinuousLinearMap.adjoint.injective (ContinuousLinearMap.ext fun w => hT.ext fun i => ?_)
  have h' := congrArg ContinuousLinearMap.adjoint (h i)
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at h'
  exact DFunLike.congr_fun h' w

/-- **Spaces resolved with equal Gram operators are unitarily equivalent.** -/
theorem exists_unitary_of_gram {a : κ → (E →L[ℂ] E₀)} {b : κ → (F →L[ℂ] E₀)}
    (ha : IsResolution a) (hb : IsResolution b)
    (h : ∀ p q, a p ∘L (a q).adjoint = b p ∘L (b q).adjoint) :
    ∃ U : F ≃ₗᵢ[ℂ] E, ∀ p v, a p (U v) = b p v := by
  classical
  obtain ⟨Ua, hUa⟩ := ha.exists_isometry
  obtain ⟨Ub, hUb⟩ := hb.exists_isometry
  let ua := Ua.toContinuousLinearMap
  let ub := Ub.toContinuousLinearMap
  have key : ua ∘L ua.adjoint = ub ∘L ub.adjoint := ContinuousLinearMap.ext fun w => by
    have hw := lp.hasSum_single (p := 2) (by norm_num) w
    refine ((hw.mapL (ua ∘L ua.adjoint)).unique ?_)
    convert hw.mapL (ub ∘L ub.adjoint) using 2 with q
    refine lp.ext (funext fun p => ?_)
    show Ua (ua.adjoint (lp.single 2 q (w q))) p = Ub (ub.adjoint (lp.single 2 q (w q))) p
    rw [hUa, hUb, adjoint_isometry_single Ua hUa, adjoint_isometry_single Ub hUb]
    exact DFunLike.congr_fun (h p q) (w q)
  have hb1 : ∀ v, ub.adjoint (Ub v) = v :=
    DFunLike.congr_fun ((ub.norm_map_iff_adjoint_comp_self).1 Ub.norm_map)
  have ha1 : ∀ v, ua.adjoint (Ua v) = v :=
    DFunLike.congr_fun ((ua.norm_map_iff_adjoint_comp_self).1 Ua.norm_map)
  have hcomm : ∀ v, Ua (ua.adjoint (Ub v)) = Ub v := fun v =>
    (DFunLike.congr_fun key (Ub v)).trans (congrArg Ub (hb1 v))
  let u : F →L[ℂ] E := ua.adjoint ∘L ub
  have hu : ∀ v, ‖u v‖ = ‖v‖ := fun v =>
    ((Ua.norm_map _).symm.trans (congrArg norm (hcomm v))).trans (Ub.norm_map v)
  refine ⟨LinearIsometryEquiv.ofSurjective ⟨u.toLinearMap, hu⟩ fun x =>
    ⟨ub.adjoint (Ua x), Ua.injective ?_⟩, fun p v => ?_⟩
  · show Ua (ua.adjoint (Ub (ub.adjoint (Ua x)))) = Ua x
    rw [hcomm]
    exact (DFunLike.congr_fun key (Ua x)).symm.trans (congrArg Ua (ha1 x))
  · exact ((hUa _ p).symm.trans
      (congrArg (fun w : lp (fun _ : κ => E₀) 2 => w p) (hcomm v))).trans (hUb v p)

/-- **Operators with equal entries correspond** under the unitary of equal Gram operators. -/
theorem IsResolution.intertwine {a : κ → (E →L[ℂ] E₀)} {b : κ → (F →L[ℂ] E₀)}
    (ha : IsResolution a) (hb : IsResolution b) (U : F ≃ₗᵢ[ℂ] E) (hU : ∀ p v, a p (U v) = b p v)
    (h : ∀ p q, a p ∘L (a q).adjoint = b p ∘L (b q).adjoint) {X : E →L[ℂ] E} {Y : F →L[ℂ] F}
    (hXY : ∀ p q, a p ∘L X ∘L (a q).adjoint = b p ∘L Y ∘L (b q).adjoint) (v : F) :
    U (Y v) = X (U v) := by
  have hUb : ∀ q w, U ((b q).adjoint w) = (a q).adjoint w := fun q w => ha.ext fun r => by
    rw [hU]
    exact (DFunLike.congr_fun (h r q) w).symm
  have heq : ∀ p, a p ∘L X ∘L (U.toContinuousLinearEquiv : F →L[ℂ] E) = b p ∘L Y :=
    fun p => hb.hom_ext fun q => ContinuousLinearMap.ext fun w => by
      show a p (X (U ((b q).adjoint w))) = b p (Y ((b q).adjoint w))
      rw [hUb]
      exact DFunLike.congr_fun (hXY p q) w
  exact ha.ext fun p => (hU p (Y v)).trans (DFunLike.congr_fun (heq p) v).symm

/-- **A resolution of the second factor gives one of the fusion with known entries.** The second
factor is resolved into the standard form commuting with the left action. The fusion is then
resolved into the first factor, and where the entries of an operator of the right action are
right actions of the standard form, its entries on the fusion are those right actions. -/
theorem exists_gram_first_factor {K₁ K₂ K₃ : Type} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    [CompleteSpace K₂] [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]
    {M : VonNeumannAlgebra K₁} {N : VonNeumannAlgebra K₂} {P : VonNeumannAlgebra K₃}
    {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (R : RelativeTensorProduct S X Y)
    {ι : Type} {T : ι → (Y.space →L[ℂ] S.toBimodule.space)} (hT : IsResolution T)
    (hl : ∀ i n, T i ∘L Y.left n = S.toBimodule.left n ∘L T i) :
    ∃ W : ι → (R.toBimodule.space →L[ℂ] X.space), IsResolution W ∧
      (∀ i x, W i ∘L R.toBimodule.left x = X.left x ∘L W i) ∧
      (∀ i z z', T i ∘L (Y.right z).unop = (S.toBimodule.right z').unop ∘L T i →
          W i ∘L (R.toBimodule.right z).unop = (X.right z').unop ∘L W i) ∧
      ∀ i j z m, T i ∘L (Y.right z).unop ∘L (T j).adjoint = (S.toBimodule.right m).unop →
          W i ∘L (R.toBimodule.right z).unop ∘L (W j).adjoint = (X.right m).unop := by
  let F₀ := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  let W : ι → (R.toBimodule.space →L[ℂ] X.space) := fun i =>
    (fuseRightUnit F₀).hom.toCLM ∘L R.mapSecond F₀ (T i) (hl i)
  have hW : ∀ i ξ η, W i (R.tmul ξ η) = ξ.1 (T i η) := fun i ξ η =>
    (congrArg (fuseRightUnit F₀).hom.toCLM (R.mapSecond_tmul F₀ _ _ ξ η)).trans
      (fuseRightUnit_tmul F₀ ξ (T i η))
  have hWadj : ∀ j (ξ : S.boundedVectors X) v,
      (W j).adjoint (ξ.1 v) = R.tmul ξ ((T j).adjoint v) := fun j ξ v =>
    R.eq_of_inner_tmul fun ζ θ => by
      have hadj : (T j).adjoint ∘L S.toBimodule.left (innerN ζ ξ) =
          Y.left (innerN ζ ξ) ∘L (T j).adjoint := by
        have h := congrArg ContinuousLinearMap.adjoint (hl j (star (innerN ζ ξ)))
        simp only [ContinuousLinearMap.adjoint_comp, adjoint_left, star_star] at h
        exact h.symm
      rw [ContinuousLinearMap.adjoint_inner_right, hW, R.inner_tmul]
      exact (inner_rep_innerN ζ ξ (T j θ) v).symm.trans
        ((ContinuousLinearMap.adjoint_inner_right (T j) θ _).symm.trans
          (congrArg (fun w => ⟪θ, w⟫_ℂ) (DFunLike.congr_fun hadj v)))
  refine ⟨W, IsResolution.of_hasSum fun v => ?_, fun i x => ?_,
    fun i z z' h => ?_, fun i j z m h => ?_⟩
  · exact ((hT.mapSecond hl R F₀).hasSum_norm_sq v).congr_fun fun i => by
      show ‖(fuseRightUnit F₀).hom.toCLM (R.mapSecond F₀ (T i) (hl i) v)‖ ^ 2 = _
      rw [norm_fuseRightUnit]
  · refine R.ext_tmul fun ξ η => ?_
    simp only [ContinuousLinearMap.comp_apply, R.left_tmul_comp, hW]
    rfl
  · refine R.ext_tmul fun ξ η => ?_
    simp only [ContinuousLinearMap.comp_apply, R.tmul_right, hW]
    exact (congrArg ξ.1 (DFunLike.congr_fun h η)).trans
      (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 z') (T i η))
  · have key : (W i ∘L (R.toBimodule.right z).unop ∘L (W j).adjoint) ∘L
        (fuseRightUnit F₀).hom.toCLM = (X.right m).unop ∘L (fuseRightUnit F₀).hom.toCLM := by
      refine F₀.ext_tmul fun ξ v => ?_
      have hr : (W i) ((R.toBimodule.right z).unop (R.tmul ξ ((T j).adjoint v))) =
          (X.right m).unop (ξ.1 v) :=
        ((congrArg (W i) (R.tmul_right z ξ _)).trans (hW i ξ _)).trans
          ((congrArg ξ.1 (DFunLike.congr_fun h v)).trans
            (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 m) v))
      have hu := fuseRightUnit_tmul F₀ ξ v
      show W i ((R.toBimodule.right z).unop ((W j).adjoint
        ((fuseRightUnit F₀).hom.toCLM (F₀.tmul ξ v)))) =
          (X.right m).unop ((fuseRightUnit F₀).hom.toCLM (F₀.tmul ξ v))
      exact (congrArg (fun x => W i ((R.toBimodule.right z).unop ((W j).adjoint x))) hu).trans
        (((congrArg (fun x => W i ((R.toBimodule.right z).unop x)) (hWadj j ξ v)).trans hr).trans
          (congrArg (X.right m).unop hu).symm)
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : (fuseRightUnit F₀).hom.toCLM ((fuseRightUnit F₀).inv.toCLM x) = x :=
      DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM (fuseRightUnit F₀).inv_hom_id) x
    rw [← hx]
    exact DFunLike.congr_fun key _

end FieldTheoryResults.ConformalNets
