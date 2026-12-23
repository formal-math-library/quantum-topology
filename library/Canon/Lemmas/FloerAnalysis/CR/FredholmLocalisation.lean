/-
Fredholm operators assembled from localised ones, and comparison of their indices by excision.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Localisation and excision of Fredholm operators

An operator that is, modulo compact operators, glued from Fredholm operators by maps whose
composites add up to the identity is Fredholm: glue the quasi-inverses.  Two Fredholm operators
that isomorphisms of the spaces intertwine modulo a compact operator have the same index; applied
to sums of two operators and a rotation between two cut-off functions this is excision.  A
continuous family of operators bounded below, one of them invertible, consists of invertible
operators.

## Main results

* `FloerAnalysis.isFredholm_of_localisation`: the glued operator is Fredholm.
* `FloerAnalysis.isFredholm_index_eq_of_intertwine`: the comparison by isomorphisms.
* `FloerAnalysis.isFredholm_prodMap`: the index of a sum of two operators.
* `FloerAnalysis.bijective_of_preconnected`: invertibility along a family.
-/

open Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Two operators that agree up to an operator with finite range agree up to a compact one. -/
theorem isCompactOperator_sub_of_equiv {f g : X →L[𝕜] Y}
    (h : LinearMap.HasFiniteRange (f.toLinearMap - g.toLinearMap)) : IsCompactOperator (f - g) := by
  have hfin : FiniteDimensional 𝕜 (f - g).range :=
    Module.Finite.iff_fg.2 (LinearMap.hasFiniteRange_iff_range.1 h)
  have : ProperSpace (f - g).range := FiniteDimensional.proper_rclike 𝕜 _
  exact (isCompactOperator_of_locallyCompactSpace_dom ((f - g).rangeRestrict)).clm_comp
    (f - g).range.subtypeL

omit [CompleteSpace X] [CompleteSpace Y] in
/-- An isomorphism is Fredholm. -/
theorem isFredholm_equiv (e : X ≃L[𝕜] Y) : IsFredholm (e : X →L[𝕜] Y) :=
  .of_isQuasiInverse (v := (e.symm : Y →L[𝕜] X)) e.toLinearEquiv.isQuasiInverse

/-- An operator with left and right inverses modulo compact operators is Fredholm. -/
theorem isFredholm_of_inverse_mod_compact {D : X →L[𝕜] Y} {R R' : Y →L[𝕜] X}
    (hl : IsCompactOperator (R ∘L D - ContinuousLinearMap.id 𝕜 X))
    (hr : IsCompactOperator (D ∘L R' - ContinuousLinearMap.id 𝕜 Y)) : IsFredholm D := by
  have h1 := (isFredholm_add_compact (u := ContinuousLinearMap.id 𝕜 X)
    (isFredholm_equiv (ContinuousLinearEquiv.refl 𝕜 X)) hl).1
  have h2 := (isFredholm_add_compact (u := ContinuousLinearMap.id 𝕜 Y)
    (isFredholm_equiv (ContinuousLinearEquiv.refl 𝕜 Y)) hr).1
  rw [add_sub_cancel] at h1 h2
  have := h1.finite_ker
  have hker : FiniteDimensional 𝕜 D.ker :=
    Submodule.finiteDimensional_of_le (S₂ := (R ∘L D).ker) fun x hx => by
      simp only [LinearMap.mem_ker] at hx ⊢
      simp [show D x = 0 from hx]
  have : FiniteDimensional 𝕜 (Y ⧸ (D ∘L R').range) := h2.finite_coker
  have hle : (D ∘L R').range ≤ D.range := by rintro _ ⟨y, rfl⟩; exact ⟨R' y, rfl⟩
  exact isFredholm_of_semiFredholm hker
    (Submodule.isClosed_mono_of_finiteDimensional_quotient h2.isClosed_range hle)
    (Module.Finite.of_surjective _ (Submodule.factor_surjective hle))

variable {ι : Type*} [Fintype ι] {A B : ι → Type*}
  [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]

/-- **Localisation.**  If the identities of the source and of the target are glued from the local
spaces by `e`, `r` and `e'`, `r'` up to compact operators, and `D` commutes with the gluing and the
restrictions up to compact operators, then `D` is Fredholm when the local operators are. -/
theorem isFredholm_of_localisation {D : X →L[𝕜] Y} (u : ∀ i, A i →L[𝕜] B i)
    (hu : ∀ i, IsFredholm (u i)) (e : ∀ i, A i →L[𝕜] X) (r : ∀ i, X →L[𝕜] A i)
    (e' : ∀ i, B i →L[𝕜] Y) (r' : ∀ i, Y →L[𝕜] B i)
    (hX : IsCompactOperator (∑ i, e i ∘L r i - ContinuousLinearMap.id 𝕜 X))
    (hY : IsCompactOperator (∑ i, e' i ∘L r' i - ContinuousLinearMap.id 𝕜 Y))
    (he : ∀ i, IsCompactOperator (D ∘L e i - e' i ∘L u i))
    (hr : ∀ i, IsCompactOperator (u i ∘L r i - r' i ∘L D)) : IsFredholm D := by
  choose q hq using fun i => (hu i).exists_isQuasiInverse
  have hql : ∀ i, IsCompactOperator (q i ∘L u i - ContinuousLinearMap.id 𝕜 (A i)) := fun i =>
    isCompactOperator_sub_of_equiv (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 (hq i).1)
  have hqr : ∀ i, IsCompactOperator (u i ∘L q i - ContinuousLinearMap.id 𝕜 (B i)) := fun i =>
    isCompactOperator_sub_of_equiv (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 (hq i).2)
  set R : Y →L[𝕜] X := ∑ i, e i ∘L q i ∘L r' i with hR
  refine isFredholm_of_inverse_mod_compact (R := R) (R' := R) ?_ ?_
  · have key : R ∘L D - ContinuousLinearMap.id 𝕜 X =
        ∑ i, ((e i).comp ((q i ∘L u i - ContinuousLinearMap.id 𝕜 (A i)).comp (r i)) -
          (e i ∘L q i).comp (u i ∘L r i - r' i ∘L D)) +
          (∑ i, e i ∘L r i - ContinuousLinearMap.id 𝕜 X) := by
      ext x
      simp only [hR, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.finsetSum_comp, sub_apply, add_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        Finset.sum_sub_distrib]
      abel
    rw [key]
    refine IsCompactOperator.add ?_ hX
    refine Submodule.sum_mem (compactOperator (RingHom.id 𝕜) X X) fun i _ => ?_
    exact ((((hql i).comp_clm (r i)).clm_comp (e i)).sub ((hr i).clm_comp (e i ∘L q i)) : _)
  · have key : D ∘L R - ContinuousLinearMap.id 𝕜 Y =
        ∑ i, ((D ∘L e i - e' i ∘L u i).comp (q i ∘L r' i) +
          (e' i).comp ((u i ∘L q i - ContinuousLinearMap.id 𝕜 (B i)).comp (r' i))) +
          (∑ i, e' i ∘L r' i - ContinuousLinearMap.id 𝕜 Y) := by
      ext y
      simp only [hR, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_finsetSum, sub_apply, add_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [key]
    refine IsCompactOperator.add ?_ hY
    refine Submodule.sum_mem (compactOperator (RingHom.id 𝕜) Y Y) fun i _ => ?_
    exact (((he i).comp_clm (q i ∘L r' i)).add
      (((hqr i).comp_clm (r' i)).clm_comp (e' i)) : _)

variable {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y'] [CompleteSpace Y']

omit [CompleteSpace X] [CompleteSpace Y] in
/-- An operator intertwined with a Fredholm one by isomorphisms, modulo a compact operator, is
Fredholm with the same index. -/
theorem isFredholm_index_eq_of_intertwine {u : X →L[𝕜] Y} {u' : X' →L[𝕜] Y'} (hu : IsFredholm u)
    (e : X ≃L[𝕜] X') (f : Y ≃L[𝕜] Y')
    (h : IsCompactOperator (u' ∘L (e : X →L[𝕜] X') - (f : Y →L[𝕜] Y') ∘L u)) :
    IsFredholm u' ∧ u'.toLinearMap.index = u.toLinearMap.index := by
  obtain ⟨h1, h2⟩ := isFredholm_equiv_comp hu e.symm f
  have hK : IsCompactOperator (u' - (f : Y →L[𝕜] Y') ∘L u ∘L (e.symm : X' →L[𝕜] X)) := by
    have := h.comp_clm (e.symm : X' →L[𝕜] X)
    have e1 : (u' - (f : Y →L[𝕜] Y') ∘L u ∘L (e.symm : X' →L[𝕜] X)) =
        (u' ∘L (e : X →L[𝕜] X') - (f : Y →L[𝕜] Y') ∘L u) ∘L (e.symm : X' →L[𝕜] X) := by
      ext x; simp
    rw [e1]
    exact this
  obtain ⟨h3, h4⟩ := isFredholm_add_compact h1 hK
  rw [add_sub_cancel] at h3 h4
  exact ⟨h3, h4.trans h2⟩

/-- The sum of two Fredholm operators is Fredholm, and the indices add. -/
theorem isFredholm_prodMap {u : X →L[𝕜] Y} {u' : X' →L[𝕜] Y'} (hu : IsFredholm u)
    (hu' : IsFredholm u') :
    IsFredholm (u.prodMap u') ∧
      (u.prodMap u').toLinearMap.index = u.toLinearMap.index + u'.toLinearMap.index := by
  have := hu.finite_ker
  have := hu'.finite_ker
  have : FiniteDimensional 𝕜 (Y ⧸ u.range) := hu.finite_coker
  have : FiniteDimensional 𝕜 (Y' ⧸ u'.range) := hu'.finite_coker
  have hkr := LinearMap.ker_prodMap u.toLinearMap u'.toLinearMap
  have hrg := LinearMap.range_prodMap u.toLinearMap u'.toLinearMap
  let ek : (u.prodMap u').toLinearMap.ker ≃ₗ[𝕜] u.ker × u'.ker :=
    (LinearEquiv.ofEq _ _ hkr).trans
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hqs : Function.Surjective (u.range.mkQ.prodMap u'.range.mkQ) :=
    u.range.mkQ_surjective.prodMap u'.range.mkQ_surjective
  have hqk : (u.range.mkQ.prodMap u'.range.mkQ).ker = (u.prodMap u').toLinearMap.range :=
    ((LinearMap.ker_prodMap _ _).trans (by simp)).trans hrg.symm
  let er : ((Y × Y') ⧸ (u.prodMap u').toLinearMap.range) ≃ₗ[𝕜] (Y ⧸ u.range) × (Y' ⧸ u'.range) :=
    (Submodule.quotEquivOfEq _ _ hqk.symm).trans (LinearMap.quotKerEquivOfSurjective _ hqs)
  refine ⟨isFredholm_of_semiFredholm ek.symm.finiteDimensional ?_ er.symm.finiteDimensional, ?_⟩
  · have h : ((u.prodMap u').range : Set (Y × Y')) = (u.range : Set Y) ×ˢ (u'.range : Set Y') := by
      exact (congrArg (fun s : Submodule 𝕜 (Y × Y') => (s : Set (Y × Y'))) hrg).trans rfl
    rw [h]
    exact hu.isClosed_range.prod hu'.isClosed_range
  simp only [LinearMap.index]
  rw [ek.finrank_eq, er.finrank_eq, finrank_prod, finrank_prod]
  push_cast
  ring

/-- In a continuous family of operators bounded below, over a preconnected space, one bijective
member makes all of them bijective. -/
theorem bijective_of_preconnected {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u : T → X →L[𝕜] Y} (hu : Continuous u) (hbd : ∀ t, ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖u t x‖)
    {t₀ : T} (h₀ : Function.Bijective (u t₀)) (t : T) : Function.Bijective (u t) := by
  have hanti : ∀ t, ∃ C : NNReal, AntilipschitzWith C (u t) := fun t => by
    obtain ⟨C, hC⟩ := hbd t
    refine ⟨C.toNNReal, AddMonoidHomClass.antilipschitz_of_bound _ fun x => (hC x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)
  have hker : ∀ t, (u t).ker = ⊥ := fun t => by
    obtain ⟨C, hC⟩ := hanti t
    exact LinearMap.ker_eq_bot.2 hC.injective
  have hcl : ∀ t, IsClosed ((u t).range : Set Y) := fun t => by
    obtain ⟨C, hC⟩ := hanti t
    exact hC.isClosed_range (u t).uniformContinuous
  have hs : ∀ t, FiniteDimensional 𝕜 (u t).ker ∧ IsClosed ((u t).range : Set Y) := fun t =>
    ⟨by rw [hker t]; infer_instance, hcl t⟩
  let e := ContinuousLinearEquiv.ofBijective (u t₀) (LinearMap.ker_eq_bot.2 h₀.1)
    (LinearMap.range_eq_top.2 h₀.2)
  obtain ⟨hf, hi⟩ := isFredholm_index_eq_of_preconnected hu hs
    (t₀ := t₀) (ContinuousLinearEquiv.coe_ofBijective (u t₀) _ _ ▸ isFredholm_equiv e) t
  refine ⟨LinearMap.ker_eq_bot.1 (hker t), ?_⟩
  have hz : (u t₀).toLinearMap.index = 0 :=
    (LinearMap.index_of_injective (f := (u t₀).toLinearMap) h₀.1).trans (by
      rw [LinearMap.range_eq_top.2 h₀.2, finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero])
  rw [hz, LinearMap.index_of_injective (f := (u t).toLinearMap) (LinearMap.ker_eq_bot.1 (hker t)),
    neg_eq_zero, Nat.cast_eq_zero] at hi
  have : FiniteDimensional 𝕜 (Y ⧸ (u t).range) := hf.finite_coker
  have hs0 : Subsingleton (Y ⧸ (u t).range) := finrank_zero_iff.1 hi
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hs0)

end FloerAnalysis
