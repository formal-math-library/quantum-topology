import Canon.Bridge.Proofs.Hyperbolic.CuspCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CentralElement
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Invariance
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickThin

/-!
# Finite volume is a property of the space

Let a group of finite covolume with a cusp cover and a second group of Poincaré extensions
uniformize one space. The lifted homeomorphism turns the lattice of a cusp into a lattice of
translations and keeps the horoball above a positive height: otherwise the image would hold all
low points, every element would lie in the lattice of the cusp, and the first group would have a
central element. So a compact set and finitely many boxes reach every orbit of the second group.
By smearing the covolumes are then equal.

## Main results

* `Canon.CuspCover.measure_ne_top_of_equiv`
* `Hyperbolic.CompleteStructure.volume_eq_of_isOrientableManifold`: on an orientable space with a
  complete structure of finite volume all complete structures have this volume.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}

/-- An equivariant homeomorphism from a group of finite covolume with a cusp cover onto a group of
Poincaré extensions shows that the second has finite covolume. -/
theorem CuspCover.measure_ne_top_of_equiv {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [Finite ι] (C : CuspCover Γ ι) (hΓ : IsUniformizingGroup Γ X)
    (hΓ' : IsUniformizingGroup Γ' X') (hlift : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    {D D' : Set UpperHalfSpace3} (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hDf : hyperbolicMeasure D ≠ ⊤) (hD' : IsFundamentalDomain Γ' D' hyperbolicMeasure)
    (θ : Γ ≃* Γ') (F : UpperHalfSpace3 ≃ₜ UpperHalfSpace3)
    (hF : ∀ (γ : Γ) p, F (γ • p) = θ γ • F p) : hyperbolicMeasure D' ≠ ⊤ := by
  have hframe : ∀ i, ∃ (g : SL(2, ℂ)) (v w : ℂ), LinearIndependent ℝ ![v, w] ∧
      (θ (C.translation i 1 0)).1 = frameTranslation g v ∧
        (θ (C.translation i 0 1)).1 = frameTranslation g w := fun i =>
    exists_frameTranslation hΓ' hlift _ _ ((C.commute_translation i).map θ.toMonoidHom)
      fun m n he => C.eq_zero_of_translation_eq_one (θ.injective (a₁ := C.translation i m n) (by
        rw [C.translation_eq, map_mul, map_zpow, map_zpow, he, map_one]))
  choose g' v w hli hv hw using hframe
  have hθ : ∀ i (m n : ℤ),
      (θ (C.translation i m n)).1 = frameTranslation (g' i) (m * v i + n * w i) := fun i m n => by
    rw [C.translation_eq, map_mul, map_zpow, map_zpow, Subgroup.coe_mul, SubgroupClass.coe_zpow,
      SubgroupClass.coe_zpow, hv, hw, frameTranslation_add]
  -- the homeomorphism read in the two frames
  let f : ι → UpperHalfSpace3 ≃ₜ UpperHalfSpace3 := fun i =>
    ((Homeomorph.smul (C.frame i)).trans F).trans (Homeomorph.smul (g' i)⁻¹)
  have hfT : ∀ i (m n : ℤ) p,
      f i (translationMatrix (m * C.first i + n * C.second i) • p) =
        translationMatrix (m * v i + n * w i) • f i p := fun i m n p => by
    show (g' i)⁻¹ • F (C.frame i • _) = _ • (g' i)⁻¹ • F (C.frame i • p)
    rw [show C.frame i • translationMatrix (m * C.first i + n * C.second i) • p =
      C.translation i m n • (C.frame i • p) from ?_, hF, ← inv_smul_frameTranslation, ← hθ]
    · rfl
    · change _ = frameTranslation (C.frame i) _ (C.frame i • p)
      rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]
  have hred : ∀ {a b : ℂ}, LinearIndependent ℝ ![a, b] → ∀ z : ℂ, ∃ m n : ℤ,
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, z = (m * a + n * b) + (s * a + t * b) := by
    intro a b hab z
    let B := basisOfLinearIndependentOfCardEqFinrank hab (by simp [Complex.finrank_real_complex])
    refine ⟨⌊B.repr z 0⌋, ⌊B.repr z 1⌋, Int.fract (B.repr z 0),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract (B.repr z 1),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    conv_lhs => rw [← B.sum_repr z]
    simp [Fin.sum_univ_two, B, Complex.real_smul, ← Int.self_sub_floor]
    ring
  -- the image of a horoball stays above a positive height
  have hlow : ∀ i, ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ p : UpperHalfSpace3, C.height i ≤ p.height → t₀ ≤ (f i p).height := by
    intro i
    set h := C.height i
    have hh := C.height_pos i
    set P : Set UpperHalfSpace3 := (fun x : ℝ × ℝ =>
      (⟨x.1 * C.first i + x.2 * C.second i, h, hh⟩ : UpperHalfSpace3)) '' (Icc 0 1 ×ˢ Icc 0 1)
    have hPc : IsCompact P :=
      (isCompact_Icc.prod isCompact_Icc).image (continuous_mk (by fun_prop) continuous_const _)
    obtain ⟨p₀, -, hmin⟩ := hPc.exists_isMinOn
      ⟨_, (0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩, rfl⟩
      (continuous_height.comp (f i).continuous).continuousOn
    set t₀ := (f i p₀).height
    have ht₀ : 0 < t₀ := (f i p₀).height_pos
    have hplane : ∀ p : UpperHalfSpace3, p.height = h → t₀ ≤ (f i p).height := fun p hp => by
      obtain ⟨m, n, s, hs, t, ht, hz⟩ := hred (C.linearIndependent i) p.base
      rw [show p = translationMatrix (m * C.first i + n * C.second i) •
          (⟨s * C.first i + t * C.second i, h, hh⟩ : UpperHalfSpace3) by
        ext1
        · rw [translationMatrix_smul_base, hz]; ring
        · rw [translationMatrix_smul_height, hp],
        hfT, translationMatrix_smul_height]
      exact hmin ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    refine ⟨t₀, ht₀, fun p hp => not_lt.1 fun hlt => ?_⟩
    -- all low points then come from the horoball
    have hall : ∀ q : UpperHalfSpace3, q.height < t₀ → h < ((f i).symm q).height := by
      intro q hq
      by_contra! hqle
      obtain ⟨x, hx, hxh⟩ := (isPreconnected_setOf_height (ordConnected_Iio (a := t₀))
        ).intermediate_value hq hlt
        (continuous_height.comp (f i).symm.continuous).continuousOn
        ⟨hqle, show h ≤ ((f i).symm (f i p)).height by rwa [Homeomorph.symm_apply_apply]⟩
      have := hplane _ hxh
      rw [Homeomorph.apply_symm_apply] at this
      exact (not_lt.2 this) hx
    -- so every element is a translation of this cusp
    have hmem : ∀ γ : Γ', ∃ m n : ℤ, γ = θ (C.translation i m n) := fun γ => by
      obtain ⟨A, hA⟩ := hlift γ
      obtain ⟨q, ⟨hq, -⟩, hBq, -⟩ := exists_low_pair ((g' i)⁻¹ * A * g' i) ht₀ 0
      set x := (f i).symm q
      set y := (f i).symm (((g' i)⁻¹ * A * g' i) • q)
      have hFx : F (C.frame i • x) = g' i • q := by
        rw [← inv_smul_eq_iff]
        exact (f i).apply_symm_apply q
      have hFy : F (C.frame i • y) = γ • g' i • q := by
        show _ = γ.1 (g' i • q)
        rw [← hA, toIsometryEquiv_apply, ← smul_inv_smul (g' i) (A • g' i • q), ← mul_smul A,
          ← mul_smul (g' i)⁻¹, ← mul_assoc, ← inv_smul_eq_iff]
        exact (f i).apply_symm_apply _
      obtain ⟨-, m, n, hmn⟩ := C.eq_of_mem i i (θ.symm γ) (C.frame i • x)
        (by rw [inv_smul_smul]; exact hall q hq) (by
          rw [show θ.symm γ • C.frame i • x = C.frame i • y from F.injective (by
            rw [hF, MulEquiv.apply_symm_apply, hFx, hFy]), inv_smul_smul]
          exact hall _ hBq)
      exact ⟨m, n, by rw [show C.translation i m n = θ.symm γ from Subtype.ext hmn.symm,
        MulEquiv.apply_symm_apply]⟩
    -- a translation of the cusp is then central
    refine hDf (hΓ.measure_eq_top_of_central (C.translation_mem i 1 0) (fun h1 => ?_) ?_ hD)
    · exact one_ne_zero (C.eq_zero_of_translation_eq_one (i := i) (m := 1) (n := 0)
        (Subtype.ext h1)).1
    · intro e he
      obtain ⟨m, n, hmn⟩ := hmem (θ ⟨e, he⟩)
      have hc : Commute (C.translation i m n) (C.translation i 1 0) := by
        show _ * _ = _ * _
        rw [C.translation_mul, C.translation_mul, add_comm m, add_comm n]
      rw [← θ.injective hmn] at hc
      exact congrArg Subtype.val hc.eq
  choose t₀ ht₀ hge using hlow
  let R : ι → ℝ := fun i => ‖v i‖ + ‖w i‖
  let A : Set UpperHalfSpace3 := F '' C.core ∪
    ⋃ i, (fun p => g' i • p) '' cuspBox (-R i) (R i) (-R i) (R i) (t₀ i)
  have hA : ∀ x, ∃ γ : Γ', γ • x ∈ A := fun x => by
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := C.exists_smul_mem (F.symm x)
    · refine ⟨θ γ, Or.inl ⟨γ • F.symm x, hγ, ?_⟩⟩
      rw [hF, Homeomorph.apply_symm_apply]
    set q := f i ((C.frame i)⁻¹ • γ • F.symm x) with hq
    have hqx : q = (g' i)⁻¹ • θ γ • x := by
      show (g' i)⁻¹ • F (C.frame i • _) = _
      rw [smul_inv_smul, hF, Homeomorph.apply_symm_apply]
    obtain ⟨m, n, s, hs, t, ht, hz⟩ := hred (hli i) q.base
    refine ⟨θ (C.translation i (-m) (-n)) * θ γ, Or.inr (mem_iUnion.2 ⟨i,
      translationMatrix ((-m : ℤ) * v i + (-n : ℤ) * w i) • q, ?_, ?_⟩)⟩
    · have hb : (translationMatrix ((-m : ℤ) * v i + (-n : ℤ) * w i) • q).base =
          s * v i + t * w i := by
        rw [translationMatrix_smul_base, hz]; push_cast; ring
      have hbd : ‖(s : ℂ) * v i + t * w i‖ ≤ R i := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by first | exact hs.1 | exact ht.1)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by first | exact hs.2 | exact ht.2)
      refine ⟨?_, ?_, ?_⟩
      · rw [hb]; exact abs_le.1 ((Complex.abs_re_le_norm _).trans hbd)
      · rw [hb]; exact abs_le.1 ((Complex.abs_im_le_norm _).trans hbd)
      · rw [translationMatrix_smul_height]; exact hge i _ hi.le
    · show g' i • _ = _
      rw [mul_smul]
      change _ = (θ (C.translation i (-m) (-n))).1 (θ γ • x)
      rw [hθ, hqx, ← inv_smul_frameTranslation]
      exact smul_inv_smul (g' i) _
  refine ne_top_of_le_ne_top ?_ (hΓ'.measure_le hD' hA)
  refine measure_union_ne_top (hyperbolicMeasure_ne_top_of_isCompact
    (C.isCompact_core.image F.continuous)) ?_
  have := Fintype.ofFinite ι
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => ?_) (measure_iUnion_fintype_le _ _)
  have himage : (fun p => g' i • p) '' cuspBox (-R i) (R i) (-R i) (R i) (t₀ i) =
      toIsometryEquiv (g' i)⁻¹ ⁻¹' cuspBox (-R i) (R i) (-R i) (R i) (t₀ i) :=
    congrFun (image_eq_preimage_of_inverse (inv_smul_smul (g' i)) (smul_inv_smul (g' i))) _
  rw [himage, (Canon.UpperHalfSpace3.measurePreserving_smul (g' i)⁻¹).measure_preimage
    (isClosed_cuspBox _ _ _ _ _).measurableSet.nullMeasurableSet,
    hyperbolicMeasure_cuspBox (ht₀ i)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

end Canon

namespace Hyperbolic.CompleteStructure

open Canon.UpperHalfSpace3 (hyperbolicMeasure)

variable {X : Type*} [TopologicalSpace X]

/-- If an orientable space has a complete structure of finite volume, all its complete structures
have that volume. -/
theorem volume_eq_of_isOrientableManifold (S S' : CompleteStructure X)
    (hX : Canon.IsOrientableManifold 3 X) (hS : S.volume < ⊤) : S'.volume = S.volume := by
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hS
  obtain ⟨κ, hκ, ⟨C⟩⟩ := S.exists_cuspCover hX hS
  obtain ⟨θ, F, hF⟩ :=
    S.isUniformizingGroup.exists_mulEquiv_homeomorph S'.isUniformizingGroup
  obtain ⟨s', -, hs'⟩ := S'.isUniformizingGroup.exists_isFundamentalDomain
  have hs'f := C.measure_ne_top_of_equiv S.isUniformizingGroup S'.isUniformizingGroup
    (S'.exists_toIsometryEquiv_eq hX) hs hsf hs' θ F hF
  rw [S'.volume_eq_hyperbolicMeasure hs', S.volume_eq_hyperbolicMeasure hs]
  exact (S.isUniformizingGroup.measure_eq_of_cuspCover S'.isUniformizingGroup hX C hs hs' hsf
    hs'f).symm

/-- On an orientable space with a complete structure of finite volume every complete structure
has finite volume. -/
theorem volume_lt_top_of_isOrientableManifold (S S' : CompleteStructure X)
    (hX : Canon.IsOrientableManifold 3 X) (hS : S.volume < ⊤) : S'.volume < ⊤ :=
  (S.volume_eq_of_isOrientableManifold S' hX hS).symm ▸ hS

end Hyperbolic.CompleteStructure

end
