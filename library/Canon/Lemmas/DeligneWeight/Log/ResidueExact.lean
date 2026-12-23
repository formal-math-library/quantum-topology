/-
Logarithmic forms with given residues.
-/
import Canon.Lemmas.DeligneWeight.Log.Residue
import Canon.Lemmas.DeligneWeight.Polydisc.Punctured
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Logarithmic forms with given residues

Let `T` be a set of coordinates of `ℂ^d`, and let a holomorphic form be given near the point `x` on
the intersection of each `m` of the hyperplanes `z_i = 0` with `i ∈ T` through `x`.  If these forms
change by the sign when the hyperplanes are put in another order, they are the residues of a form
with logarithmic poles: the sum of the products of the given forms, extended so that they do not
depend on the coordinates of the hyperplanes, with the forms `dz_i / z_i` of the hyperplanes.

## Main results

* `FurtherNotions.DeligneWeight.IsLogAt.eventually_contDiffAt`: logarithmic forms are smooth off the
  hyperplanes.
* `FurtherNotions.DeligneWeight.exists_isLogAt_isResidueAt`: existence of a logarithmic form with given
  residues.
-/

open Topology Filter TensorProduct

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d m k : ℕ}

/-! ### Products of alternating maps -/

section

variable {R M N₁ N₂ ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂]
  [Module R N₂] (a : M [⋀^ι]→ₗ[R] N₁) (b : M [⋀^ι']→ₗ[R] N₂)

/-- The product of two alternating maps vanishes when the second one vanishes on all the families of
vectors that it can get. -/
theorem domCoprod_eq_zero {v : ι ⊕ ι' → M}
    (h : ∀ σ : Equiv.Perm (ι ⊕ ι'), b (fun j => v (σ (.inr j))) = 0) : a.domCoprod b v = 0 := by
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  induction q using Quotient.inductionOn' with | _ σ
  rw [AlternatingMap.domCoprod.summand_mk'']
  show Equiv.Perm.sign σ • (a (fun i => v (σ (.inl i))) ⊗ₜ[R] b fun j => v (σ (.inr j))) = 0
  rw [h, TensorProduct.tmul_zero, smul_zero]

/-- The product of two alternating maps when the second one vanishes on the first vectors. -/
theorem domCoprod_sumElim {e : ι → M} (h : ∀ v : ι' → M, (∃ j i, v j = e i) → b v = 0)
    (w : ι' → M) : a.domCoprod b (Sum.elim e w) = a e ⊗ₜ b w := by
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply]
  refine (Finset.sum_eq_single (Quotient.mk'' 1 : Equiv.Perm.ModSumCongr ι ι')
    (fun q _ hq => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · induction q using Quotient.inductionOn' with | _ σ
    rw [AlternatingMap.domCoprod.summand_mk'']
    show Equiv.Perm.sign σ • (a (fun i => Sum.elim e w (σ (.inl i))) ⊗ₜ[R]
      b fun j => Sum.elim e w (σ (.inr j))) = 0
    rw [h _ ?_, TensorProduct.tmul_zero, smul_zero]
    by_contra hσ
    push Not at hσ
    have h1 : Set.MapsTo σ (Set.range Sum.inr) (Set.range Sum.inr) := by
      rintro _ ⟨j, rfl⟩
      rcases h2 : σ (.inr j) with i | i
      · exact absurd (by rw [h2]; rfl) (hσ j i)
      · exact ⟨i, rfl⟩
    refine hq (Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)).symm
    rw [inv_one, one_mul]
    exact Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr σ).2 h1)
  · rw [AlternatingMap.domCoprod.summand_mk'']
    show Equiv.Perm.sign (1 : Equiv.Perm (ι ⊕ ι')) • (a e ⊗ₜ[R] b w) = _
    rw [Equiv.Perm.sign_one, one_smul]

end

/-- An alternating map on `ℂ^d` is continuous. -/
theorem continuous_alternatingMap (f : (Fin d → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ) : Continuous f := by
  have h (v : Fin k → Fin d → ℂ) : f v =
      ∑ κ : Fin k → Fin d, (∏ j, v j (κ j)) • f fun j => Pi.single (κ j) 1 := by
    have h1 : v = fun j => ∑ l, v j l • (Pi.single l 1 : Fin d → ℂ) := by
      funext j
      rw [← Finset.univ_sum_single (v j)]
      simp [← Pi.single_smul]
    conv_lhs => rw [h1]
    exact (f.toMultilinearMap.map_sum _).trans (Finset.sum_congr rfl fun κ _ =>
      f.toMultilinearMap.map_smul_univ _ _)
  rw [show (f : (Fin k → Fin d → ℂ) → ℂ) = _ from funext h]
  fun_prop

/-- The product of the coordinates in the family `J` and an alternating map. -/
def coordProd (J : Fin m ↪ Fin d) : ((Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) →L[ℂ]
    (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun g :=
        let f := (LinearMap.mul' ℂ ℂ).compAlternatingMap (((Matrix.detRowAlternating.compLinearMap
          (LinearMap.funLeft ℂ ℂ J)).domCoprod g.toAlternatingMap).domDomCongr finSumFinEquiv)
        { f with cont := continuous_alternatingMap f }
      map_add' g g' := by
        ext v
        show LinearMap.mul' ℂ ℂ (AlternatingMap.domCoprod _ (g.toAlternatingMap +
          g'.toAlternatingMap) _) = LinearMap.mul' ℂ ℂ _ + LinearMap.mul' ℂ ℂ _
        rw [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_add, map_add,
          AlternatingMap.add_apply, map_add]
        rfl
      map_smul' c g := by
        ext v
        show LinearMap.mul' ℂ ℂ (AlternatingMap.domCoprod _ (c • g.toAlternatingMap) _) =
          c • LinearMap.mul' ℂ ℂ _
        rw [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_smul, map_smul,
          AlternatingMap.smul_apply, map_smul]
        rfl }

theorem coordProd_apply (J : Fin m ↪ Fin d) (g : (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ)
    (v : Fin (m + k) → Fin d → ℂ) : coordProd J g v =
      LinearMap.mul' ℂ ℂ ((Matrix.detRowAlternating.compLinearMap
        (LinearMap.funLeft ℂ ℂ J)).domCoprod g.toAlternatingMap fun i => v (finSumFinEquiv i)) :=
  rfl

section

variable {d' : ℕ} (J : Fin m ↪ Fin d) (g : (Fin d' → ℂ) [⋀^Fin k]→L[ℂ] ℂ)
  {P : (Fin d → ℂ) →L[ℂ] Fin d' → ℂ}

/-- The product of `m` coordinates and an alternating map vanishes when this map does not depend on
more than `m` of the vectors. -/
theorem coordProd_comp_eq_zero {v : Fin (m + k) → Fin d → ℂ} {S : Finset (Fin (m + k))}
    (hS : m < S.card) (h : ∀ j ∈ S, P (v j) = 0) :
    coordProd J (g.compContinuousLinearMap P) v = 0 := by
  rw [coordProd_apply, domCoprod_eq_zero, map_zero]
  intro σ
  obtain ⟨j, hj⟩ : ∃ j, finSumFinEquiv (σ (.inr j)) ∈ S := by
    by_contra hσ
    push Not at hσ
    have h1 : S ⊆ Finset.univ.image fun i : Fin m => finSumFinEquiv (σ (.inl i)) := by
      intro l hl
      obtain ⟨p, rfl⟩ := (σ.trans finSumFinEquiv).surjective l
      rcases p with i | j
      exacts [Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩, (hσ j hl).elim]
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  exact g.map_coord_zero j (h _ hj)

/-- The product of `m` coordinates and an alternating map when this map does not depend on the first
`m` vectors. -/
theorem coordProd_comp_append {e : Fin m → Fin d → ℂ} (h : ∀ i, P (e i) = 0)
    (w : Fin k → Fin d → ℂ) : coordProd J (g.compContinuousLinearMap P) (Fin.append e w) =
      (Matrix.of fun i j => e i (J j)).det * g fun j => P (w j) := by
  have h1 : (fun i => (Fin.append e w : Fin (m + k) → Fin d → ℂ) (finSumFinEquiv i)) =
      Sum.elim e w := by
    funext i
    rcases i with i | i <;> simp
  rw [coordProd_apply, h1, domCoprod_sumElim]
  · rfl
  · rintro v ⟨j, i, hj⟩
    exact g.map_coord_zero j ((congrArg P hj).trans (h i))

end

/-! ### Logarithmic forms with given residues -/

section

variable {T : Finset (Fin d)} {x : Fin d → ℂ}

open scoped ContDiff in
/-- **A logarithmic form is smooth** off the hyperplanes. -/
theorem IsLogAt.eventually_contDiffAt {n : ℕ} {l : ℤ}
    {η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ} (h : IsLogAt T l η x) :
    ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → ContDiffAt ℝ ∞ η z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 hf
  filter_upwards [hUo.mem_nhds hx] with z hz h0
  have hVo : IsOpen (U ∩ {w | ∀ i ∈ T, w i ≠ 0}) :=
    hUo.inter (isOpen_iff_mem_nhds.2 fun w hw => eventually_ne_zero hw)
  have h1 : DifferentiableOn ℂ (fun w => (f w).compContinuousLinearMap (frame T w))
      (U ∩ {w | ∀ i ∈ T, w i ≠ 0}) := fun w hw =>
    ((hU w hw.1).1.continuousAlternatingMapCompContinuousLinearMap
      (differentiableAt_frame hw.2)).differentiableWithinAt
  have h2 := ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hVo h1).restrict_scalars
    ℝ).contDiffAt (hVo.mem_nhds ⟨hz, h0⟩)
  refine ((restrictForm d n).contDiff.contDiffAt.comp z h2).congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds ⟨hz, h0⟩] with w hw
  ext v
  have h3 := (hU w hw.1).2.1 hw.2 fun j => frame T w (v j)
  simp only [anchor_frame hw.2] at h3
  exact h3

/-- The product of a holomorphic form on the intersection of the hyperplanes `J` and the forms
`dz_i / z_i` of these hyperplanes has this form as its residue there, and no residue on the
intersections of other hyperplanes. -/
theorem exists_isResidueAt_of_range_ne {J : Fin m ↪ Fin d} (hJ : ∀ i, J i ∈ T)
    (hx : ∀ i, x (J i) = 0) {b : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℂ] ℂ}
    (hb : ∀ᶠ u in 𝓝 (restrictCoord J x), DifferentiableAt ℂ b u) :
    ∃ ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ, IsLogAt T m ω x ∧
      IsResidueAt T J ω (fun u => (b u).restrictScalars ℝ) (restrictCoord J x) ∧
        ∀ J' : Fin m ↪ Fin d, (∀ i, J' i ∈ T) → (∀ i, x (J' i) = 0) →
          Set.range J' ≠ Set.range J → IsResidueAt T J' ω 0 (restrictCoord J' x) := by
  let f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℂ] ℂ := fun z =>
    (-1 : ℂ) ^ (m * k) • coordProd J ((b (restrictCoord J z)).compContinuousLinearMap
      ((restrictCoord J).comp (anchor T z)))
  have hf : IsLogCoeffAt T m (fun z => constLogForm T (f z) z) f x := by
    filter_upwards [(restrictCoord J).continuous.continuousAt.eventually hb] with z hz
    have h1 : DifferentiableAt ℂ (fun z => (restrictCoord J).comp (anchor T z)) z :=
      (differentiableAt_const _).clm_comp (differentiable_anchor T z)
    refine ⟨((coordProd J).differentiableAt.comp z ((hz.comp z
      (restrictCoord J).differentiableAt).continuousAlternatingMapCompContinuousLinearMap
        h1)).const_smul ((-1 : ℂ) ^ (m * k)), fun hzT v => ?_, fun v S hS hv => ?_⟩
    · rw [constLogForm_apply]
      simp only [frame_anchor hzT]
    · refine (congrArg _ (coordProd_comp_eq_zero J _ (by exact_mod_cast hS) fun j hj => ?_)).trans
        (smul_zero _)
      rw [ContinuousLinearMap.comp_apply, hv j hj, map_zero]
  have key (J' : Fin m ↪ Fin d) (hJ' : ∀ i, J' i ∈ T) (u : Fin (d - m) → ℂ)
      (v : Fin k → Fin (d - m) → ℂ) : residueCoeff J' f u v =
        (Matrix.of fun i j => (Pi.single (J' i) 1 : Fin d → ℂ) (J j)).det *
          b (restrictCoord J (extendCoord J' u)) fun j => restrictCoord J
            (extendCoord J' (anchor (otherIndex T J') u (v j))) := by
    have h1 : (-1 : ℂ) ^ (m * k) * (-1) ^ (m * k) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [residueCoeff_apply]
    show (-1 : ℂ) ^ (m * k) * ((-1) ^ (m * k) * coordProd J _ _) = _
    rw [← mul_assoc, h1, one_mul, coordProd_comp_append]
    · simp only [ContinuousLinearMap.comp_apply, extendCoord_anchor]
    · intro i
      rw [ContinuousLinearMap.comp_apply, anchor_single hJ', map_zero]
  refine ⟨_, ⟨f, hf⟩, ⟨f, ?_, Eventually.of_forall fun u v => ?_⟩, fun J' hJ' hx' hne =>
    ⟨f, ?_, Eventually.of_forall fun u v => ?_⟩⟩
  · rwa [extendCoord_restrictCoord J hx]
  · rw [key J hJ]
    simp only [restrictCoord_extendCoord]
    have h1 : (Matrix.of fun i j => (Pi.single (J i) 1 : Fin d → ℂ) (J j)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1, Matrix.det_one, one_mul]
    rfl
  · rwa [extendCoord_restrictCoord J' hx']
  · obtain ⟨i, hi⟩ : ∃ i, J' i ∉ Set.range J := by
      by_contra h
      push Not at h
      refine hne (Set.eq_of_subset_of_card_le (Set.range_subset_iff.2 h) ?_)
      rw [Set.card_range_of_injective J.injective, Set.card_range_of_injective J'.injective]
    rw [key J' hJ', Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_, zero_mul]
    · rfl
    · exact Pi.single_eq_of_ne (fun h => hi ⟨j, h⟩) _

/-- **Existence of logarithmic forms with given residues**: a family of holomorphic forms on the
intersections of `m` hyperplanes through `x` that changes by the sign with the order of the
hyperplanes consists of the residues of a logarithmic form with at most `m` poles at a time. -/
theorem exists_isLogAt_isResidueAt
    (b : (J : Fin m ↪ Fin d) → (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℂ] ℂ)
    (hb : ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) → (∀ i, x (J i) = 0) →
      ∀ᶠ u in 𝓝 (restrictCoord J x), DifferentiableAt ℂ (b J) u)
    (hσ : ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) → (∀ i, x (J i) = 0) → ∀ σ : Equiv.Perm (Fin m),
      ∀ᶠ u in 𝓝 (restrictCoord J x),
        b (σ.toEmbedding.trans J) u = (Equiv.Perm.sign σ : ℤ) • b J u) :
    ∃ ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ, IsLogAt T m ω x ∧
      ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) → (∀ i, x (J i) = 0) →
        IsResidueAt T J ω (fun u => (b J u).restrictScalars ℝ) (restrictCoord J x) := by
  classical
  suffices H : ∀ R : Finset (Set (Fin d)),
      ∃ ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ, IsLogAt T m ω x ∧
        ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) → (∀ i, x (J i) = 0) → IsResidueAt T J ω
          (if Set.range J ∈ R then fun u => (b J u).restrictScalars ℝ else 0)
            (restrictCoord J x) by
    simpa using H Finset.univ
  intro R
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨0, .zero, fun J _ _ => ⟨0, Eventually.of_forall fun z =>
      ⟨differentiableAt_const _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, Eventually.of_forall
        fun u v => ?_⟩⟩
    rw [residueCoeff_apply]
    simp
  | insert r R hr ih =>
    obtain ⟨ω, hω, hωJ⟩ := ih
    by_cases h : ∃ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) ∧ (∀ i, x (J i) = 0) ∧ Set.range J = r
    · obtain ⟨J, hJ, hx, rfl⟩ := h
      obtain ⟨ω', hω', hJω', hω'J⟩ := exists_isResidueAt_of_range_ne hJ hx (hb J hJ hx)
      refine ⟨ω + ω', hω.add hω', fun J' hJ' hx' => ?_⟩
      by_cases hr' : Set.range J' = Set.range J
      · obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin m), J' = σ.toEmbedding.trans J :=
          ⟨(Equiv.ofInjective J' J'.injective).trans ((Equiv.setCongr hr').trans
            (Equiv.ofInjective J J.injective).symm), by
              ext i
              exact congrArg Fin.val (Equiv.apply_ofInjective_symm J.injective
                (Equiv.setCongr hr' (Equiv.ofInjective J' J'.injective i))).symm⟩
        have hxJ : restrictCoord (σ.toEmbedding.trans J) x = restrictCoord J x :=
          funext fun i => congrArg x (otherEquiv_congr hr' i)
        have h1 := hωJ _ hJ' hx'
        rw [if_neg (by rwa [hr']), hxJ] at h1
        rw [if_pos (by rw [hr']; exact Finset.mem_insert_self _ _), hxJ]
        obtain ⟨f, hf, h⟩ := h1.add (hJω'.perm σ)
        refine ⟨f, hf, (h.and (hσ J hJ hx σ)).mono fun u hu v => ?_⟩
        refine Eq.trans ?_ (hu.1 v)
        show (b (σ.toEmbedding.trans J) u).restrictScalars ℝ _ = 0 + (Equiv.Perm.sign σ : ℤ) • _
        rw [hu.2, zero_add]
        rfl
      · have h1 := (hωJ J' hJ' hx').add (hω'J J' hJ' hx' hr')
        rw [add_zero] at h1
        simpa [hr'] using h1
    · refine ⟨ω, hω, fun J hJ hx => ?_⟩
      have h1 : Set.range J ≠ r := fun h1 => h ⟨J, hJ, hx, h1⟩
      simpa [h1] using hωJ J hJ hx

end

end FurtherNotions.DeligneWeight

end
