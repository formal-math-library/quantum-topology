/-
The twist forms of `X_h` have the twist values of the other part of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Clasp
import Canon.Lemmas.Hadic.PowerBasis
import Canon.Lemmas.Hadic.TwistFormExists
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootExtend
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistValues
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm

/-!
# The twist forms of `X_h` in the two parts of the library

When the rescaled monomials and their dual family present the clasp element and the ribbon element
and its inverse are those of the other part of the library, `X_h` has one twist form of each sign for all
presentations, and their values at the rescaled monomials are the twist values of the other
part of the library.

## Main statements

* `Bridge.UhFormal.isTopologicalBasis_ofFormal_pbw`: the monomials are a topological basis of
  `U_√h`.
* `Bridge.UhFormal.isTwistFormValue_coreElt`: forms with the coordinates of the twist elements
  as values have the twist values.
* `Bridge.UhFormal.exists_twistForms_isTwistFormValue`: the twist forms and their values.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)
include h

/-- The monomials are a topological basis of `U_√h`. -/
theorem isTopologicalBasis_ofFormal_pbw :
    Hadic.IsTopologicalBasis k fun J : PBWIndex w =>
      ofFormal C (pbwMonomial C.toOther (scaling k C) w J.1 J.2.1 J.2.2) := by
  classical
  set e : PBWIndex w → U k C := fun J =>
    ofFormal C (pbwMonomial C.toOther (scaling k C) w J.1 J.2.1 J.2.2)
  have hF : ∀ a, ofFormal C a ∈ Hadic.constSpan (k := k) e := fun a => by
    obtain ⟨c, hc, -⟩ := (isTopologicalBasis_pbw h).existsUnique a
    obtain ⟨s, -, y, hy⟩ := hc 1
    rw [eq_add_of_sub_eq hy, map_add, ofFormal_smul, map_sum, pow_one,
      squareParameter_eq_sqrtHom, QuantumGroup.UhB.sqrtHom_X, sq, mul_smul]
    refine add_mem (Hadic.X_smul_mem_constSpan _ _) (sum_mem fun J _ => ?_)
    rw [ofFormal_smul]
    exact Submodule.smul_mem _ _ (Hadic.mem_constSpan_self e J)
  refine Hadic.isTopologicalBasis_of_span_of_eq_zero e inferInstance (fun x => ?_)
    fun a _ hs => ?_
  · have hx : x = ofFormal C (evenValue C.toOther.a (scaling k C) (single k C x)) +
        (X : k⟦X⟧) • ofFormal C (oddValue C.toOther.a (scaling k C) (single k C x)) :=
      (single k C).injective (by
        rw [map_add, map_smul, single_ofFormal, single_ofFormal, rootLeg_evenValue_add])
    show x ∈ Hadic.constSpan (k := k) e
    rw [hx]
    exact add_mem (hF _) (Hadic.X_smul_mem_constSpan _ _)
  · funext J
    obtain ⟨χ, hχ⟩ := Canon.IsTopologicalBasis.exists_coordinate (isTopologicalBasis_pbw h) J
    obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate (a := C.toOther.a) (d := scaling k C)
      fun _ : Fin 1 => χ
    have he : ∀ J', Φ (single k C (e J')) = if J' = J then 1 else 0 := fun J' => by
      have := hΦ fun _ => pbwMonomial C.toOther (scaling k C) w J'.1 J'.2.1 J'.2.2
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, hχ] at this
      rw [single_ofFormal, this]
      split_ifs <;> simp
    have h1 := hs.map k (Φ ∘ₗ (single k C).toLinearMap)
    have h2 := Hadic.hasSum_of_eq_zero k {J}
      (x := fun J' => (Φ ∘ₗ (single k C).toLinearMap) (a J' • e J')) fun J' hJ' => by
        simp [he, Finset.notMem_singleton.1 hJ']
    rw [map_zero] at h1
    simpa [he] using h2.unique k h1

/-- Forms with the coordinates of the ribbon element and of its inverse as values at the rescaled
monomials have the twist values of the other part of the library there. -/
theorem isTwistFormValue_coreElt (x : ℤˣ → U k C)
    (hx : ∀ ε, ∃ r, IsRibbonSum C.toOther (scaling k C) w r ∧
      if ε = 1 then single k C (x ε) = r else single k C (x ε) * r = 1 ∧ r * single k C (x ε) = 1)
    (T : ℤˣ → coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧)
    (hT : ∀ ε (a : PBWIndex w → k⟦X⟧),
      Hadic.HasSum k (fun J => a J • (claspElt h J : U k C)) (x ε) →
        ∀ J, T ε (coreElt h J) = a J)
    (ε : ℤˣ) (J : PBWIndex w) :
    IsTwistFormValue C.toOther (scaling k C) w ε
      (coreTensorBasis C.toOther (scaling k C) w h fun _ => J) (T ε (coreElt h J)) := by
  classical
  obtain ⟨r, hr, hrx⟩ := hx ε
  obtain ⟨r', x', hr', hx', e, he⟩ := h.exists_twistExpansion ε
  obtain rfl := hr'.unique hr
  have hxx : single k C (x ε) = x' := by
    split_ifs at hrx hx' with hε
    · rw [hrx, hx']
    · rw [← mul_one (single k C (x ε)), ← hx'.2, ← mul_assoc, hrx.1, one_mul]
  have hTe : T ε (coreElt h J) = e J := by
    refine hT ε e ?_ J
    have h1 := Hadic.HasSum.map k (V := Power k C 1) he (single k C).symm.toLinearMap
    simp only [map_smul, AlgEquiv.toLinearMap_apply, ← hxx, AlgEquiv.symm_apply_apply] at h1
    exact h1
  refine ⟨r', single k C (x ε), hr, hrx, h, e, Pi.single J 1, hxx ▸ he, ?_, ?_, ?_⟩
  · exact Hadic.isZeroConvergent_of_eq_zero k {J} fun J' hJ' => by
      rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hJ')]
  · have h1 := Hadic.hasSum_of_eq_zero k {J}
      (x := fun J' => (Pi.single J (1 : k⟦X⟧) : PBWIndex w → k⟦X⟧) J' •
        coreTensorBasis C.toOther (scaling k C) w h fun _ : Fin 1 => J') fun J' hJ' => by
      rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hJ'), zero_smul]
    rw [Finset.sum_singleton, Pi.single_eq_same, one_smul] at h1
    exact h1
  · have h1 := Hadic.hasSum_of_eq_zero k {J}
      (x := fun J' => e J' * (Pi.single J (1 : k⟦X⟧) : PBWIndex w → k⟦X⟧) J') fun J' hJ' => by
      rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hJ'), mul_zero]
    rw [Finset.sum_singleton, Pi.single_eq_same, mul_one, ← hTe] at h1
    exact h1

/-- The twist forms of `X_h`: the only twist forms of every presentation of the clasp element, and
their values at the rescaled monomials are those of the other part of the library. -/
theorem exists_twistForms_isTwistFormValue
    {Δ : U k C →ₐ[k⟦X⟧] Hadic.completedTensor k (U k C) (U k C)}
    {S : U k C →ₗ[k⟦X⟧] U k C} {R : Hadic.completedTensor k (U k C) (U k C)} {g : U k C}
    (hB : Hadic.IsCoreSubalgebra k Δ S R g (coreSubalgebra h))
    (hc : Hadic.IsClaspPresentation k S R (coreSubalgebra h) (coreElt h) (claspElt h))
    (hx : ∀ ε, ∃ r, IsRibbonSum C.toOther (scaling k C) w r ∧
      if ε = 1 then single k C (Hadic.twistElement k S R g ε) = r
      else single k C (Hadic.twistElement k S R g ε) * r = 1 ∧
        r * single k C (Hadic.twistElement k S R g ε) = 1) :
    ∃ Tp Tm : coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧,
      (∀ {ι : Type*} (c' c'' : ι → coreSubalgebra h),
        Hadic.IsClaspPresentation k S R (coreSubalgebra h) c' c'' →
        ∀ T : coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧,
          (Hadic.IsTwistForm k hB c' c'' 1 T ↔ T = Tp) ∧
            (Hadic.IsTwistForm k hB c' c'' (-1) T ↔ T = Tm)) ∧
      ∀ ε J, IsTwistFormValue C.toOther (scaling k C) w ε
        (coreTensorBasis C.toOther (scaling k C) w h fun _ => J)
        ((if ε = 1 then Tp else Tm) (coreElt h J)) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_claspForm_dual h
  obtain ⟨T, hT, hval⟩ := hc.exists_twistForms hB (isTopologicalBasis_ofFormal_pbw h) hφ
  refine ⟨T 1, T (-1), fun c' c'' hd T' => ⟨hT c' c'' hd 1 T', hT c' c'' hd (-1) T'⟩,
    fun ε J => ?_⟩
  have e : (if ε = 1 then T 1 else T (-1)) = T ε := by
    rcases Int.units_eq_one_or ε with hi | hi <;> simp [hi]
  rw [e]
  exact isTwistFormValue_coreElt h _ hx T hval ε J

end Bridge.UhFormal
