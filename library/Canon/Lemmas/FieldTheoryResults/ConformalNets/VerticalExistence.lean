/-
Vacuum sectors and vertical fusions exist.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorBuild
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorFaithful
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionResolution
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealisedFusion
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectVacuum
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Vacuum sectors and vertical fusions exist

On a standard form of the algebra of the upper half of a defect the vacuum sector axiom supplies
the intervals across the two ends of the half, so the standard form is a vacuum sector. The
Connes fusion of two sectors over such a form is a sector: an interval across an end of the
middle half acts through a resolution of the second space by the vacuum sector.

## Main results

* `FieldTheoryResults.ConformalNets.exists_vacuumSector`: a vacuum sector on any standard form.
* `FieldTheoryResults.ConformalNets.exists_fusedSector`: vertical fusion over any standard form.
* `FieldTheoryResults.ConformalNets.exists_defectSector_vacuum`,
  `FieldTheoryResults.ConformalNets.exists_defectSector_fusion`: the same for finite nets, separably.
-/

open Set CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B : Net} {D E F : BicolouredNet A B}

section Halves

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra K}

/-- The right action of a bimodule over the upper half, as a representation of the lower half. -/
def lowerHalf (X : Bimodule M (F.alg standard).alg) :
    (F.alg standard.reverse).Elements →⋆ₐ[ℂ] (X.space →L[ℂ] X.space) where
  toFun y := (X.right (F.map (BicolouredNet.flipBack standard) y)).unop
  map_one' := by rw [(F.map_oriented _).map_one, map_one, MulOpposite.unop_one]
  map_mul' x y := by
    rw [(F.map_oriented _).map_mul_rev (p := (BicolouredNet.flipBack standard).IsPreserving)
      (fun h => absurd h (by simp [BiInterval.Emb.IsPreserving, BiInterval.reverse, standard])), map_mul, MulOpposite.unop_mul]
  map_zero' := by rw [map_zero, map_zero, MulOpposite.unop_zero]
  map_add' x y := by rw [map_add, map_add, MulOpposite.unop_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      (F.map_oriented _).map_one, map_smul, map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
  map_star' x := by rw [(F.map_oriented _).map_star, map_star, MulOpposite.unop_star]

/-- The lower half is normal. -/
theorem isNormalMap_lowerHalf (X : Bimodule M (F.alg standard).alg) :
    IsNormalMap fun y => lowerHalf X y :=
  isNormalMap_comp (φ := fun y => F.map (BicolouredNet.flipBack standard) y)
    (π := fun z => (X.right z).unop) (F.map_oriented _).normal X.right_normal

/-- The lower half read back in the coordinate of the upper half. -/
theorem lowerHalf_flip (X : Bimodule M (F.alg standard).alg) (y : (F.alg standard).Elements) :
    lowerHalf X (F.map standard.flip y) = (X.right y).unop := by
  show (X.right (F.map (BicolouredNet.flipBack standard) (F.map standard.flip y))).unop = _
  rw [← F.map_comp, show (BicolouredNet.flipBack standard).comp standard.flip =
    BiInterval.Emb.id standard from rfl, F.map_id]

end Halves

/-- A resolution followed by an isometric isomorphism is one. -/
theorem IsResolution.comp_isometry {κ P P₀ P₁ : Type} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] [CompleteSpace P] [NormedAddCommGroup P₀] [InnerProductSpace ℂ P₀]
    [CompleteSpace P₀] [NormedAddCommGroup P₁] [InnerProductSpace ℂ P₁] [CompleteSpace P₁]
    {T : κ → (P →L[ℂ] P₀)} (hT : IsResolution T) (U : P₀ →L[ℂ] P₁) (hU : ∀ v, ‖U v‖ = ‖v‖) :
    IsResolution fun i => U ∘L T i := by
  have h : U.adjoint ∘L U = 1 := (U.norm_map_iff_adjoint_comp_self).1 hU
  have h' : ∀ s : Finset κ, ∑ i ∈ s, (U ∘L T i).adjoint ∘L (U ∘L T i) =
      ∑ i ∈ s, (T i).adjoint ∘L T i := fun s => Finset.sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc U.adjoint, h]
    rfl
  exact ⟨fun s => (congrArg norm (h' s)).trans_le (hT.norm_sum_le s),
    fun v => (hT.tendsto v).congr fun s => (DFunLike.congr_fun (h' s) v).symm⟩

/-- The unitary of an isometric isomorphism of bimodules. -/
theorem exists_unitary_of_iso {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {X Y : Bimodule M N} (i : X ≅ Y)
    (hi : ∀ v, ‖i.hom.toCLM v‖ = ‖v‖) :
    ∃ U : X.space ≃ₗᵢ[ℂ] Y.space, ∀ v, U v = i.hom.toCLM v :=
  ⟨LinearIsometryEquiv.ofSurjective ⟨i.hom.toCLM.toLinearMap, hi⟩ fun w =>
    ⟨i.inv.toCLM w, DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.inv_hom_id) w⟩,
    fun _ => rfl⟩

/-- **A vacuum sector on any standard form.** -/
theorem exists_vacuumSector (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (S : StandardForm (D.alg standard).alg) :
    ∃ (V : Sector D D) (u : S.toBimodule ≅ V.toBimodule), ∀ v, ‖u.hom.toCLM v‖ = ‖v‖ := by
  let l := lowerHalf S.toBimodule
  have hw : ∀ J : Interval, J.IsWhite → ∃ π, IsWhiteAction S.rep l J π := fun J hJ => by
    obtain ⟨m, hm, hm'⟩ := exists_between (max_lt (max_lt hJ.2 (show -2 - J.lo < 0 by
      linarith [hJ.1])) (neg_one_lt_zero (R := ℝ)))
    obtain ⟨hm₀, hm₁⟩ := max_lt_iff.1 hm
    obtain ⟨hmJ, hmJ'⟩ := max_lt_iff.1 hm₀
    obtain ⟨Φ, hΦ, hσ, hτ⟩ := (hD.vacuumSectorLo standard hm₁ hm' rfl).exists_on S
    let j : Interval.Emb J (standard.toInterval.initial hm₁).doubleLo :=
      Interval.Emb.incl (show 2 * (-1 : ℝ) - m ≤ J.lo by linarith) hmJ.le
    have hj : j.IsPreserving := Net.isPreserving_of_forall_eq (fun _ => rfl)
    refine ⟨Φ.comp (A.mapHom j hj), hΦ.comp (A.normalMapHom j hj), fun P f hf => ⟨?_, ?_⟩⟩
    · intro g hg x
      have hP : (-1 : ℝ) ≤ P.lo := le_of_le_of_eq (g.toFun ⟨P.lo, P.lo_mem⟩).2.1 (hg _)
      let k : Interval.Emb P (standard.toInterval.initial hm₁) :=
        Interval.Emb.incl hP ((Net.bounds_of_forall_eq hf).2.trans hmJ.le)
      show Φ (A.map j (A.map f x)) = _
      rw [← A.map_comp, show j.comp f = (Interval.Emb.incl (I := standard.toInterval.initial hm₁)
          (J := (standard.toInterval.initial hm₁).doubleLo)
          (show 2 * (-1 : ℝ) - m ≤ -1 by linarith) (le_refl m)).comp k from
        Interval.Emb.ext (funext fun t => Subtype.ext (hf t)), A.map_comp, hσ, ← D.white_comp]
      exact congrArg (fun e => S.rep (D.white e x))
        (BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hg t).symm))
    · intro g hg x
      have hP : P.hi ≤ (-1 : ℝ) := by
        have h : (-1 : ℝ) ≤ -2 - P.hi := le_of_le_of_eq (g.toFun ⟨P.hi, P.hi_mem⟩).2.1 (hg _)
        linarith
      let k : Interval.Emb P (standard.toInterval.initial hm₁) :=
        Interval.Emb.reflect (-2) (show (-1 : ℝ) ≤ -2 - P.hi by linarith)
          (show -2 - P.lo ≤ m by linarith [(Net.bounds_of_forall_eq hf).1])
      show Φ (A.map j (A.map f x)) = _
      rw [← A.map_comp, show j.comp f = (standard.toInterval.initial hm₁).reflectLo.comp k from
        Interval.Emb.ext (funext fun t => Subtype.ext <| by
          show (f t : ℝ) = 2 * (-1 : ℝ) - (-2 - t)
          rw [hf t]; ring), A.map_comp, hτ, ← D.white_comp]
      show _ = (S.right (D.map (BicolouredNet.flipBack standard) (D.white g x))).unop
      rw [← D.map_white]
      exact congrArg (fun e => (S.right (D.white e x)).unop)
        (BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hg t).symm))
  have hb : ∀ J : Interval, J.IsBlack → ∃ π, IsBlackAction S.rep l J π := fun J hJ => by
    obtain ⟨m, hm', hm⟩ := exists_between (lt_min (lt_min hJ.1 (show (0 : ℝ) < 2 - J.hi by
      linarith [hJ.2])) (zero_lt_one' ℝ))
    obtain ⟨hm₀, hm₁⟩ := lt_min_iff.1 hm
    obtain ⟨hmJ, hmJ'⟩ := lt_min_iff.1 hm₀
    obtain ⟨Φ, hΦ, hσ, hτ⟩ := (hD.vacuumSectorHi standard hm' hm₁ rfl).exists_on S
    let j : Interval.Emb J (standard.toInterval.final hm₁).doubleHi :=
      Interval.Emb.incl hmJ.le (show J.hi ≤ 2 * (1 : ℝ) - m by linarith)
    have hj : j.IsPreserving := Net.isPreserving_of_forall_eq (fun _ => rfl)
    refine ⟨Φ.comp (B.mapHom j hj), hΦ.comp (B.normalMapHom j hj), fun P f hf => ⟨?_, ?_⟩⟩
    · intro g hg x
      have hP : P.hi ≤ (1 : ℝ) := (hg _).symm.trans_le (g.toFun ⟨P.hi, P.hi_mem⟩).2.2
      let k : Interval.Emb P (standard.toInterval.final hm₁) :=
        Interval.Emb.incl (hmJ.le.trans (Net.bounds_of_forall_eq hf).1) hP
      show Φ (B.map j (B.map f x)) = _
      rw [← B.map_comp, show j.comp f = (Interval.Emb.incl (I := standard.toInterval.final hm₁)
          (J := (standard.toInterval.final hm₁).doubleHi)
          (le_refl m) (show (1 : ℝ) ≤ 2 * 1 - m by linarith)).comp k from
        Interval.Emb.ext (funext fun t => Subtype.ext (hf t)), B.map_comp, hσ, ← D.black_comp]
      exact congrArg (fun e => S.rep (D.black e x))
        (BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hg t).symm))
    · intro g hg x
      have hP : (1 : ℝ) ≤ P.lo := by
        have h : 2 - P.lo ≤ (1 : ℝ) := (hg _).symm.trans_le (g.toFun ⟨P.lo, P.lo_mem⟩).2.2
        linarith
      let k : Interval.Emb P (standard.toInterval.final hm₁) :=
        Interval.Emb.reflect 2 (show m ≤ 2 - P.hi by linarith [(Net.bounds_of_forall_eq hf).2])
          (show 2 - P.lo ≤ (1 : ℝ) by linarith)
      show Φ (B.map j (B.map f x)) = _
      rw [← B.map_comp, show j.comp f = (standard.toInterval.final hm₁).reflectHi.comp k from
        Interval.Emb.ext (funext fun t => Subtype.ext <| by
          show (f t : ℝ) = 2 * (1 : ℝ) - (2 - t)
          rw [hf t]; ring), B.map_comp, hτ, ← D.black_comp]
      show _ = (S.right (D.map (BicolouredNet.flipBack standard) (D.black g x))).unop
      rw [← D.map_black]
      exact congrArg (fun e => (S.right (D.black e x)).unop)
        (BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hg t).symm))
  obtain ⟨V, U, hUu, hUl⟩ := exists_sector hA hB hD hD S.rep_normal
    (isNormalMap_lowerHalf S.toBimodule) (fun x y => S.toBimodule.left_right_comm x _) hw hb
  let U' : S.toBimodule.space ≃ₗᵢ[ℂ] V.toBimodule.space := U
  exact ⟨V, Bimodule.isoOfUnitary U' hUu fun y v =>
    (congrArg (fun T : S.space →L[ℂ] S.space => U (T v)) (lowerHalf_flip S.toBimodule y)).symm.trans
      (hUl (D.map standard.flip y) v), U.norm_map⟩

/-- A fusion over a standard form is resolved into the first bimodule by a resolution of the
second one into the standard form that commutes with the left action. -/
theorem exists_resolution_first_factor {K₁ K₂ K₃ : Type} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    [CompleteSpace K₂] [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]
    {M : VonNeumannAlgebra K₁} {N : VonNeumannAlgebra K₂} {P : VonNeumannAlgebra K₃}
    {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (R : RelativeTensorProduct S X Y)
    {κ : Type} {T : κ → (Y.space →L[ℂ] S.toBimodule.space)} (hT : IsResolution T)
    (hl : ∀ i n, T i ∘L Y.left n = S.toBimodule.left n ∘L T i) :
    ∃ W : κ → (R.toBimodule.space →L[ℂ] X.space), IsResolution W ∧
      (∀ i x, W i ∘L R.toBimodule.left x = X.left x ∘L W i) ∧
      ∀ i z z', T i ∘L (Y.right z).unop = (S.toBimodule.right z').unop ∘L T i →
          W i ∘L (R.toBimodule.right z).unop = (X.right z').unop ∘L W i := by
  let F₀ := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  refine ⟨fun i => (fuseRightUnit F₀).hom.toCLM ∘L R.mapSecond F₀ (T i) (hl i),
    (hT.mapSecond hl R F₀).comp_isometry _ (norm_fuseRightUnit F₀), fun i x => ?_,
    fun i z z' h => ?_⟩
  · refine R.ext_tmul fun ξ η => ?_
    simp only [ContinuousLinearMap.comp_apply, R.left_tmul_comp,
      RelativeTensorProduct.mapSecond_tmul]
    exact (fuseRightUnit_tmul F₀ _ _).trans
      (congrArg (X.left x) (fuseRightUnit_tmul F₀ ξ (T i η)).symm)
  · refine R.ext_tmul fun ξ η => ?_
    simp only [ContinuousLinearMap.comp_apply, R.tmul_right,
      RelativeTensorProduct.mapSecond_tmul]
    rw [show T i ((Y.right z).unop η) = (S.toBimodule.right z').unop (T i η) from
      DFunLike.congr_fun h η]
    exact (fuseRightUnit_tmul F₀ ξ _).trans
      ((DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 z') (T i η)).trans
        (congrArg (X.right z').unop (fuseRightUnit_tmul F₀ ξ (T i η)).symm))

section Fusion

variable {H : Sector D E} {K : Sector E F} {H₀ : Sector E E}
  {S : StandardForm (E.alg standard).alg}

/-- **A white interval across the lower end of the middle half acts on a fusion.** -/
theorem exists_fused_white (hA : A.IsConformal) (hE : E.IsDefect)
    (R : RelativeTensorProduct S H.toBimodule K.toBimodule) (u₀ : S.toBimodule ≅ H₀.toBimodule)
    (hu₀ : ∀ v, ‖u₀.hom.toCLM v‖ = ‖v‖) {J : Interval} (hJ : J.IsWhite) :
    ∃ π, IsWhiteAction R.toBimodule.left (lowerHalf R.toBimodule) J π := by
  obtain ⟨U, hU⟩ := exists_unitary_of_iso u₀ hu₀
  have hH₀ : H₀.IsVacuum :=
    ⟨S, U, fun x v => by rw [hU, hU]; exact DFunLike.congr_fun (u₀.hom.comp_left x) v,
      fun y v => by rw [hU, hU]; exact DFunLike.congr_fun (u₀.hom.comp_right y) v⟩
  let I : BiInterval := ⟨⟨min J.lo (-1), 1, (min_le_right _ _).trans_lt (by norm_num)⟩,
    (min_le_right J.lo (-1)).trans_lt (by norm_num), one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, lt_min hJ.1 (by norm_num), one_lt_two⟩
  obtain ⟨κ, T, hT, hTI⟩ := exists_resolution (K.upper I hI) (K.upper_normal I hI)
    (H₀.upper I hI) (H₀.upper_normal I hI) (injective_upper_of_hi hH₀ hA hE hI le_rfl)
  let V : H₀.space →L[ℂ] S.toBimodule.space := u₀.inv.toCLM
  have hV : ∀ v, ‖V v‖ = ‖v‖ := fun v => (hu₀ (V v)).symm.trans
    (congrArg norm (DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM u₀.inv_hom_id) v))
  let j : BiInterval.Emb standard I := BiInterval.Emb.incl (min_le_right _ _) le_rfl
  have hl : ∀ i n, (V ∘L T i) ∘L K.toBimodule.left n =
      S.toBimodule.left n ∘L (V ∘L T i) := fun i n => by
    have h : T i ∘L K.toBimodule.left n = H₀.toBimodule.left n ∘L T i :=
      ((congrArg (fun Z => T i ∘L Z) (K.upper_incl isUpper_standard hI _ _ n)).symm.trans
        (hTI i (E.map j n))).trans
        (congrArg (fun Z => Z ∘L T i) (H₀.upper_incl isUpper_standard hI _ _ n))
    exact ContinuousLinearMap.ext fun v => (congrArg V (DFunLike.congr_fun h v)).trans
      (DFunLike.congr_fun (u₀.inv.comp_left n) (T i v))
  obtain ⟨W, hW, hWl, hWr⟩ := exists_resolution_first_factor R (hT.comp_isometry V hV) hl
  let gens : Set ((A.alg J).space →L[ℂ] (A.alg J).space) :=
    {s | ∃ (P : Interval) (f : Interval.Emb P J) (x : (A.alg P).Elements),
      (∀ t, (f t : ℝ) = t) ∧ (P.hi ≤ -1 ∨ -1 ≤ P.lo) ∧ s = (A.map f x).1}
  have hgen : (A.alg J).alg ≤ generated gens := by
    rcases le_or_gt J.hi (-1) with h | h
    · exact fun z hz => subset_generated _
        ⟨J, Interval.Emb.id J, ⟨z, hz⟩, fun _ => rfl, .inl h, by rw [A.map_id]⟩
    rcases le_or_gt (-1 : ℝ) J.lo with h' | h'
    · exact fun z hz => subset_generated _
        ⟨J, Interval.Emb.id J, ⟨z, hz⟩, fun _ => rfl, .inr h', by rw [A.map_id]⟩
    let f : Interval.Emb (J.initial h') J := Interval.Emb.incl (le_refl J.lo) h.le
    let g : Interval.Emb (J.final h) J := Interval.Emb.incl h'.le (le_refl J.hi)
    refine (hA.le_generated f g ?_).trans (generated_le (Set.Subset.trans ?_ (subset_generated gens)))
    · rw [Net.range_eq_Icc_of_forall_eq f (fun _ => rfl),
        Net.range_eq_Icc_of_forall_eq g (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h'.le h.le
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, f, x, fun _ => rfl, .inl le_rfl, rfl⟩
    · exact ⟨_, g, y, fun _ => rfl, .inr le_rfl, rfl⟩
  have hup : ∀ (P : Interval) (f : Interval.Emb P J), (∀ t, (f t : ℝ) = t) →
      ∀ (g : BiInterval.WhiteEmb P standard), (∀ t, (g.toFun t : ℝ) = t) → ∀ x i,
        W i ∘L R.toBimodule.left (D.white g x) = H.white J hJ (A.map f x) ∘L W i := by
    intro P f hf g hg x i
    have hb := Net.bounds_of_forall_eq hf
    have hP : (-1 : ℝ) ≤ P.lo := le_of_le_of_eq (g.toFun ⟨P.lo, P.lo_mem⟩).2.1 (hg _)
    have hPw : P.IsWhite := ⟨hJ.1.trans_le hb.1, hb.2.trans_lt hJ.2⟩
    refine (hWl i _).trans (congrArg (fun Z => Z ∘L W i) ?_)
    rw [show g = BiInterval.WhiteEmb.incl (I := standard) hP hPw.2 from
      BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hg t))]
    refine (H.upper_white hPw isUpper_standard hP x).trans ?_
    rw [show f = Interval.Emb.incl hb.1 hb.2 from
      Interval.Emb.ext (funext fun t => Subtype.ext (hf t)), H.white_incl hPw hJ]
  have hlow : ∀ (P : Interval) (f : Interval.Emb P J), (∀ t, (f t : ℝ) = t) →
      ∀ (g : BiInterval.WhiteEmb P standard.reverse), (∀ t, (g.toFun t : ℝ) = -2 - t) → ∀ x i,
        W i ∘L lowerHalf R.toBimodule (F.white g x) = H.white J hJ (A.map f x) ∘L W i := by
    intro P f hf g hg x i
    have hb := Net.bounds_of_forall_eq hf
    have hg' : (-1 : ℝ) ≤ -2 - P.hi := le_of_le_of_eq (g.toFun ⟨P.hi, P.hi_mem⟩).2.1 (hg _)
    have hPw : P.IsWhite := ⟨hJ.1.trans_le hb.1, hb.2.trans_lt hJ.2⟩
    let k : BiInterval.WhiteEmb P standard :=
      (BicolouredNet.flipBack standard).compWhite g
    have hk : ∀ (G : BicolouredNet A B) (L : Sector E G) z, ((L.toBimodule.right (G.white k z)).unop :
        L.space →L[ℂ] L.space) = L.white P hPw z := fun G L z => by
      show L.lower _ isLower_standard_reverse (G.map standard.flip (G.white k z)) = _
      rw [← G.map_white, show standard.flip.compWhite k =
        BiInterval.WhiteEmb.below (I := standard.reverse) hPw.1 hg' from
          BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hg t))]
      exact L.lower_white hPw _ hg' z
    have hHk : (H.toBimodule.right (E.white k x)).unop = H.white P hPw x := by
      show H.lower _ isLower_standard_reverse (E.map standard.flip (E.white k x)) = _
      rw [← E.map_white, show standard.flip.compWhite k =
        BiInterval.WhiteEmb.below (I := standard.reverse) hPw.1 hg' from
          BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (hg t))]
      exact H.lower_white hPw _ hg' x
    show W i ∘L (R.toBimodule.right (F.map (BicolouredNet.flipBack standard) (F.white g x))).unop = _
    rw [← F.map_white]
    refine (hWr i _ (E.white k x) ?_).trans (congrArg (fun Z => Z ∘L W i) ?_)
    · have h := hTI i (E.white (BiInterval.WhiteEmb.incl (I := I)
        ((min_le_left _ _).trans hb.1) hPw.2) x)
      rw [K.upper_white hPw hI, H₀.upper_white hPw hI, ← hk F K, ← hk E H₀] at h
      show (V ∘L T i) ∘L (K.toBimodule.right (F.white k x)).unop =
        (S.toBimodule.right (E.white k x)).unop ∘L (V ∘L T i)
      exact ContinuousLinearMap.ext fun v => (congrArg V (DFunLike.congr_fun h v)).trans
        (DFunLike.congr_fun (u₀.inv.comp_right (E.white k x)) (T i v))
    · rw [hHk, show f = Interval.Emb.incl hb.1 hb.2 from
        Interval.Emb.ext (funext fun t => Subtype.ext (hf t)), H.white_incl hPw hJ]
  obtain ⟨π, hπ, hπu⟩ := hW.exists_rep hgen (H.white J hJ) (H.white_normal J hJ) <| by
    rintro _ ⟨P, f, x, hf, hP, rfl⟩
    have hb := Net.bounds_of_forall_eq hf
    refine ⟨A.map f x, rfl, ?_⟩
    rw [← A.map_star f x]
    rcases hP with hP | hP
    · let g : BiInterval.WhiteEmb P standard.reverse :=
        BiInterval.WhiteEmb.below (hJ.1.trans_le hb.1) (show (-1 : ℝ) ≤ -2 - P.hi by linarith)
      exact ⟨_, _, hlow P f hf g (fun _ => rfl) x, hlow P f hf g (fun _ => rfl) (star x)⟩
    · let g : BiInterval.WhiteEmb P standard :=
        BiInterval.WhiteEmb.incl (show (-1 : ℝ) ≤ P.lo from hP) (hb.2.trans_lt hJ.2)
      exact ⟨_, _, hup P f hf g (fun _ => rfl) x, hup P f hf g (fun _ => rfl) (star x)⟩
  exact ⟨π, hπ, fun P f hf => ⟨fun g hg x => hπu _ _ fun i => hup P f hf g hg x i,
    fun g hg x => hπu _ _ fun i => hlow P f hf g hg x i⟩⟩

/-- **A black interval across the upper end of the middle half acts on a fusion.** -/
theorem exists_fused_black (hB : B.IsConformal) (hE : E.IsDefect)
    (R : RelativeTensorProduct S H.toBimodule K.toBimodule) (u₀ : S.toBimodule ≅ H₀.toBimodule)
    (hu₀ : ∀ v, ‖u₀.hom.toCLM v‖ = ‖v‖) {J : Interval} (hJ : J.IsBlack) :
    ∃ π, IsBlackAction R.toBimodule.left (lowerHalf R.toBimodule) J π := by
  obtain ⟨U, hU⟩ := exists_unitary_of_iso u₀ hu₀
  have hH₀ : H₀.IsVacuum :=
    ⟨S, U, fun x v => by rw [hU, hU]; exact DFunLike.congr_fun (u₀.hom.comp_left x) v,
      fun y v => by rw [hU, hU]; exact DFunLike.congr_fun (u₀.hom.comp_right y) v⟩
  let I : BiInterval := ⟨⟨-1, max J.hi 1, lt_max_of_lt_right (by norm_num)⟩,
    neg_one_lt_zero, lt_max_of_lt_right one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, max_lt hJ.2 one_lt_two⟩
  obtain ⟨κ, T, hT, hTI⟩ := exists_resolution (K.upper I hI) (K.upper_normal I hI)
    (H₀.upper I hI) (H₀.upper_normal I hI) (injective_upper_of_lo hH₀ hB hE hI le_rfl)
  let V : H₀.space →L[ℂ] S.toBimodule.space := u₀.inv.toCLM
  have hV : ∀ v, ‖V v‖ = ‖v‖ := fun v => (hu₀ (V v)).symm.trans
    (congrArg norm (DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM u₀.inv_hom_id) v))
  let j : BiInterval.Emb standard I := BiInterval.Emb.incl le_rfl (le_max_right _ _)
  have hl : ∀ i n, (V ∘L T i) ∘L K.toBimodule.left n =
      S.toBimodule.left n ∘L (V ∘L T i) := fun i n => by
    have h : T i ∘L K.toBimodule.left n = H₀.toBimodule.left n ∘L T i :=
      ((congrArg (fun Z => T i ∘L Z) (K.upper_incl isUpper_standard hI _ _ n)).symm.trans
        (hTI i (E.map j n))).trans
        (congrArg (fun Z => Z ∘L T i) (H₀.upper_incl isUpper_standard hI _ _ n))
    exact ContinuousLinearMap.ext fun v => (congrArg V (DFunLike.congr_fun h v)).trans
      (DFunLike.congr_fun (u₀.inv.comp_left n) (T i v))
  obtain ⟨W, hW, hWl, hWr⟩ := exists_resolution_first_factor R (hT.comp_isometry V hV) hl
  let gens : Set ((B.alg J).space →L[ℂ] (B.alg J).space) :=
    {s | ∃ (P : Interval) (f : Interval.Emb P J) (x : (B.alg P).Elements),
      (∀ t, (f t : ℝ) = t) ∧ (P.hi ≤ 1 ∨ 1 ≤ P.lo) ∧ s = (B.map f x).1}
  have hgen : (B.alg J).alg ≤ generated gens := by
    rcases le_or_gt J.hi 1 with h | h
    · exact fun z hz => subset_generated _
        ⟨J, Interval.Emb.id J, ⟨z, hz⟩, fun _ => rfl, .inl h, by rw [B.map_id]⟩
    rcases le_or_gt (1 : ℝ) J.lo with h' | h'
    · exact fun z hz => subset_generated _
        ⟨J, Interval.Emb.id J, ⟨z, hz⟩, fun _ => rfl, .inr h', by rw [B.map_id]⟩
    let f : Interval.Emb (J.initial h') J := Interval.Emb.incl (le_refl J.lo) h.le
    let g : Interval.Emb (J.final h) J := Interval.Emb.incl h'.le (le_refl J.hi)
    refine (hB.le_generated f g ?_).trans (generated_le (Set.Subset.trans ?_ (subset_generated gens)))
    · rw [Net.range_eq_Icc_of_forall_eq f (fun _ => rfl),
        Net.range_eq_Icc_of_forall_eq g (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h'.le h.le
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, f, x, fun _ => rfl, .inl le_rfl, rfl⟩
    · exact ⟨_, g, y, fun _ => rfl, .inr le_rfl, rfl⟩
  have hup : ∀ (P : Interval) (f : Interval.Emb P J), (∀ t, (f t : ℝ) = t) →
      ∀ (g : BiInterval.BlackEmb P standard), (∀ t, (g.toFun t : ℝ) = t) → ∀ x i,
        W i ∘L R.toBimodule.left (D.black g x) = H.black J hJ (B.map f x) ∘L W i := by
    intro P f hf g hg x i
    have hb := Net.bounds_of_forall_eq hf
    have hP : P.hi ≤ (1 : ℝ) := (hg _).symm.trans_le (g.toFun ⟨P.hi, P.hi_mem⟩).2.2
    have hPb : P.IsBlack := ⟨hJ.1.trans_le hb.1, hb.2.trans_lt hJ.2⟩
    refine (hWl i _).trans (congrArg (fun Z => Z ∘L W i) ?_)
    rw [show g = BiInterval.BlackEmb.incl (I := standard) hPb.1 hP from
      BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hg t))]
    refine (H.upper_black hPb isUpper_standard hP x).trans ?_
    rw [show f = Interval.Emb.incl hb.1 hb.2 from
      Interval.Emb.ext (funext fun t => Subtype.ext (hf t)), H.black_incl hPb hJ]
  have hlow : ∀ (P : Interval) (f : Interval.Emb P J), (∀ t, (f t : ℝ) = t) →
      ∀ (g : BiInterval.BlackEmb P standard.reverse), (∀ t, (g.toFun t : ℝ) = 2 - t) → ∀ x i,
        W i ∘L lowerHalf R.toBimodule (F.black g x) = H.black J hJ (B.map f x) ∘L W i := by
    intro P f hf g hg x i
    have hb := Net.bounds_of_forall_eq hf
    have hg' : 2 - P.lo ≤ (1 : ℝ) := (hg _).symm.trans_le (g.toFun ⟨P.lo, P.lo_mem⟩).2.2
    have hPb : P.IsBlack := ⟨hJ.1.trans_le hb.1, hb.2.trans_lt hJ.2⟩
    let k : BiInterval.BlackEmb P standard :=
      (BicolouredNet.flipBack standard).compBlack g
    have hk : ∀ (G : BicolouredNet A B) (L : Sector E G) z, ((L.toBimodule.right (G.black k z)).unop :
        L.space →L[ℂ] L.space) = L.black P hPb z := fun G L z => by
      show L.lower _ isLower_standard_reverse (G.map standard.flip (G.black k z)) = _
      rw [← G.map_black, show standard.flip.compBlack k =
        BiInterval.BlackEmb.below (I := standard.reverse) hPb.2 hg' from
          BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hg t))]
      exact L.lower_black hPb _ hg' z
    have hHk : (H.toBimodule.right (E.black k x)).unop = H.black P hPb x := by
      show H.lower _ isLower_standard_reverse (E.map standard.flip (E.black k x)) = _
      rw [← E.map_black, show standard.flip.compBlack k =
        BiInterval.BlackEmb.below (I := standard.reverse) hPb.2 hg' from
          BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (hg t))]
      exact H.lower_black hPb _ hg' x
    show W i ∘L (R.toBimodule.right (F.map (BicolouredNet.flipBack standard) (F.black g x))).unop = _
    rw [← F.map_black]
    refine (hWr i _ (E.black k x) ?_).trans (congrArg (fun Z => Z ∘L W i) ?_)
    · have h := hTI i (E.black (BiInterval.BlackEmb.incl (I := I) hPb.1
        (hb.2.trans (le_max_left _ _))) x)
      rw [K.upper_black hPb hI, H₀.upper_black hPb hI, ← hk F K, ← hk E H₀] at h
      show (V ∘L T i) ∘L (K.toBimodule.right (F.black k x)).unop =
        (S.toBimodule.right (E.black k x)).unop ∘L (V ∘L T i)
      exact ContinuousLinearMap.ext fun v => (congrArg V (DFunLike.congr_fun h v)).trans
        (DFunLike.congr_fun (u₀.inv.comp_right (E.black k x)) (T i v))
    · rw [hHk, show f = Interval.Emb.incl hb.1 hb.2 from
        Interval.Emb.ext (funext fun t => Subtype.ext (hf t)), H.black_incl hPb hJ]
  obtain ⟨π, hπ, hπu⟩ := hW.exists_rep hgen (H.black J hJ) (H.black_normal J hJ) <| by
    rintro _ ⟨P, f, x, hf, hP, rfl⟩
    have hb := Net.bounds_of_forall_eq hf
    refine ⟨B.map f x, rfl, ?_⟩
    rw [← B.map_star f x]
    rcases hP with hP | hP
    · let g : BiInterval.BlackEmb P standard :=
        BiInterval.BlackEmb.incl (hJ.1.trans_le hb.1) (show P.hi ≤ (1 : ℝ) from hP)
      exact ⟨_, _, hup P f hf g (fun _ => rfl) x, hup P f hf g (fun _ => rfl) (star x)⟩
    · let g : BiInterval.BlackEmb P standard.reverse :=
        BiInterval.BlackEmb.below (hb.2.trans_lt hJ.2) (show 2 - P.lo ≤ (1 : ℝ) by linarith)
      exact ⟨_, _, hlow P f hf g (fun _ => rfl) x, hlow P f hf g (fun _ => rfl) (star x)⟩
  exact ⟨π, hπ, fun P f hf => ⟨fun g hg x => hπu _ _ fun i => hup P f hf g hg x i,
    fun g hg x => hπu _ _ fun i => hlow P f hf g hg x i⟩⟩

end Fusion

/-- **Two sectors have a vertical fusion over any standard form of the middle half.** -/
theorem exists_fusedSector (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) (hF : F.IsDefect) (S : StandardForm (E.alg standard).alg) (H : Sector D E)
    (K : Sector E F) :
    ∃ (L : Sector D F) (r : Realisation S H.toBimodule K.toBimodule L.toBimodule),
      ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨H₀, u₀, hu₀⟩ := exists_vacuumSector hA hB hE S
  let R := VonNeumannAlgebra.ConnesFusion.fusion S H.toBimodule K.toBimodule
  obtain ⟨L, U, hUu, hUl⟩ := exists_sector hA hB hD hF R.toBimodule.left_normal
    (isNormalMap_lowerHalf R.toBimodule) (fun x y => R.toBimodule.left_right_comm x _)
    (fun J hJ => exists_fused_white hA hE R u₀ hu₀ hJ)
    (fun J hJ => exists_fused_black hB hE R u₀ hu₀ hJ)
  let U' : R.toBimodule.space ≃ₗᵢ[ℂ] L.toBimodule.space := U
  exact ⟨L, ⟨R, Bimodule.isoOfUnitary U' hUu fun y v =>
    (congrArg (fun T : R.toBimodule.space →L[ℂ] R.toBimodule.space => U (T v))
      (lowerHalf_flip R.toBimodule y)).symm.trans (hUl (F.map standard.flip y) v)⟩, U.norm_map⟩

/-- **A vacuum sector on any standard form, for finite nets.** -/
theorem exists_defectSector_vacuum {A B : FiniteNet} {D : Defect A B}
    (S : StandardForm (D.net.alg standard).alg) :
    ∃ (V : DefectSector D D) (u : S.toBimodule ≅ V.sector.toBimodule),
      ∀ v, ‖u.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨V, u, hu⟩ := exists_vacuumSector A.isConformal B.isConformal D.isDefect S
  obtain ⟨U, -⟩ := exists_unitary_of_iso u hu
  have := D.separable standard
  have : TopologicalSpace.SeparableSpace S.toBimodule.space := StandardForm.separableSpace S
  exact ⟨⟨V, U.surjective.denseRange.separableSpace U.continuous⟩, u, hu⟩

/-- **Vertical fusion of separable sectors over any standard form.** -/
theorem exists_defectSector_fusion {A B : FiniteNet} {D E F : Defect A B}
    (S : StandardForm (E.net.alg standard).alg) (H : DefectSector D E) (K : DefectSector E F) :
    ∃ (L : DefectSector D F)
      (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule),
      ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨L, r, hr⟩ := exists_fusedSector A.isConformal B.isConformal D.isDefect E.isDefect
    F.isDefect S H.sector K.sector
  obtain ⟨U, -⟩ := exists_unitary_of_iso r.iso hr
  have := E.separable standard
  have : TopologicalSpace.SeparableSpace S.space := StandardForm.separableSpace S
  have : TopologicalSpace.SeparableSpace H.sector.toBimodule.space := H.separable
  have : TopologicalSpace.SeparableSpace K.sector.toBimodule.space := K.separable
  have := r.product.separableSpace
  exact ⟨⟨L, U.surjective.denseRange.separableSpace U.continuous⟩, r, hr⟩

end FieldTheoryResults.ConformalNets
