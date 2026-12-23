/-
The chamber of small perturbations of a three-manifold with first Betti number one.
-/
import Canon.Lemmas.Checks.SeibergWittenValues.WallClass
import Canon.Lemmas.SeibergWitten.SmallPerturbationWall

/-!
# The chamber of small perturbations is the chamber of zero

On a closed connected oriented three-manifold with first Betti number one let `σ` be the spin-c
structure of a smooth field without zeros.  In the source the perturbations off the wall form two
chambers when `c₁(σ)` is not torsion, the class of `F_A + i η` being a positive or a negative
multiple of the class of `F_A`, and the small perturbations are the chamber of `η = 0`.
`SeibergWitten.smallPerturbations` asks for the positive multiple.  It is shown here, for every such
manifold, that it is the component of zero off the wall and that one other component is left.

## Main statements

* `Checks.SeibergWittenValues.smallPerturbations_eq_component`: the component of zero.
* `Checks.SeibergWittenValues.exists_other_chamber`: the other chamber.
-/

universe u

open AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge MeasureTheory Module Set
open SeibergWitten SeibergWitten.Chambers
open scoped Manifold ContDiff Real

namespace Checks.SeibergWittenValues

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {v : (x : M) → TangentSpace I x}

/-- A space with first Betti number one has a first homology class of infinite order. -/
theorem exists_not_isOfFinAddOrder {X : Type u} [TopologicalSpace X] (hb : bettiNumber 1 X = 1) :
    ∃ t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), ¬ IsOfFinAddOrder t := by
  by_contra! h
  rw [bettiNumber_eq_rank] at hb
  refine one_ne_zero (hb.symm.trans (rank_eq_zero_iff.2 fun t => ?_))
  obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h t)
  exact ⟨n, by exact_mod_cast hn.ne', (Nat.cast_smul_eq_nsmul ℤ n t).trans hnt⟩

variable {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {k : ℕ}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

omit [ConnectedSpace M] in
/-- The small perturbations and the wall coordinate: the class of `F_A + i η` is the multiple of
the class of `F_A` by the quotient of the wall coordinates of `η` and of zero. -/
theorem mem_smallPerturbations_iff_wallCoord
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0) (L : ChamberLine he t)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ smallPerturbations he v k ↔ η ∈ closedTwoForms he k ∧
      0 < wallCoord he v 0 L.form * wallCoord he v η L.form := by
  set A := frameTwoForm he fun x i => areaComponent e (direction he v) (i + 1) (i + 2) x
  have hA : A ∈ closedTwoForms he k := frameTwoForm_areaComponent_mem_closedTwoForms he hv hv0 k
  have hz : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 0 0 hA hA
  have hA0 : wallCoord he v A L.form = 0 := by
    simp [wallCoord, wallForm, A, frameTwoForm_apply_succ]
  have hzA : wallCoord he v 0 L.form =
      ∫ x, ∑ i, A x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e := by
    simp [wallCoord, wallForm, A, frameTwoForm_apply_succ]
  rw [mem_smallPerturbations_iff_of_notMem_restrictedPerturbations hA
    (fun h => (mem_restrictedPerturbations_iff hv hv0 L hA).1 h hA0)]
  refine and_congr_right fun hη => ?_
  have hs : ∀ s : ℝ, η + s • A ∈ restrictedPerturbations he v k ↔
      wallCoord he v η L.form ≠ s * wallCoord he v 0 L.form := fun s => by
    have h1 : η + s • A ∈ closedTwoForms he k := by
      simpa using smul_add_smul_mem_closedTwoForms 1 s hη hA
    have h2 := wallCoord_combination hv hv0 L hη hη hA (a := 1) (b := 0) (c := s) (by ring)
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, ← hzA] at h2
    rw [mem_restrictedPerturbations_iff hv hv0 L h1, h2, sub_ne_zero]
  rw [mem_restrictedPerturbations_iff hv hv0 L hz]
  constructor
  · rintro ⟨h0, s, hs0, hn⟩
    rw [hs, not_not] at hn
    rw [hn]
    have := mul_self_pos.2 h0
    nlinarith [mul_pos hs0 this]
  · intro h
    have h0 : wallCoord he v 0 L.form ≠ 0 := left_ne_zero_of_mul h.ne'
    refine ⟨h0, wallCoord he v η L.form / wallCoord he v 0 L.form, ?_, ?_⟩
    · rwa [div_eq_mul_inv, mul_comm, ← mul_pos_iff_of_pos_left (mul_self_pos.2 h0), mul_assoc,
        mul_inv_cancel_left₀ h0]
    · rw [hs, not_not, div_mul_cancel₀ _ h0]

/-- **The small perturbations are the chamber of zero.**  On a closed connected three-manifold with
first Betti number one, for the spin-c structure of a smooth field without zeros, a form `η` is a
small perturbation exactly when it lies in the component of `0` off the wall. -/
theorem smallPerturbations_eq_component (hb : bettiNumber 1 M = 1)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0) (k : ℕ) :
    smallPerturbations he v k = {η | chamber.SameComponent he v k 0 η} := by
  obtain ⟨t, ht⟩ := exists_not_isOfFinAddOrder hb
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  ext η
  rw [mem_smallPerturbations_iff_wallCoord hv hv0 L, mem_ofPred_eq, sameComponent_iff hv hv0 L]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  simpa using smul_add_smul_mem_closedTwoForms 0 0 h.1 h.1

/-- **The other chamber.**  Let moreover `c₁(σ)` be not torsion: its product with some closed
one-form is not zero.  Then zero is a small perturbation, there are perturbations off the wall that
are not small, and any two of these lie in one component. -/
theorem exists_other_chamber (hb : bettiNumber 1 M = 1) (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (hc : ∃ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm I θ ∧ Manifold.extDeriv I θ = 0 ∧
        integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) θ (detChernForm he v)) ≠ 0)
    (k : ℕ) :
    0 ∈ smallPerturbations he v k ∧
      (restrictedPerturbations he v k \ smallPerturbations he v k).Nonempty ∧
      ∀ η ∈ restrictedPerturbations he v k \ smallPerturbations he v k,
        ∀ η' ∈ restrictedPerturbations he v k \ smallPerturbations he v k,
          chamber.SameComponent he v k η η' := by
  obtain ⟨t, ht⟩ := exists_not_isOfFinAddOrder hb
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  set A := frameTwoForm he fun x i => areaComponent e (direction he v) (i + 1) (i + 2) x
  have hA : A ∈ closedTwoForms he k := frameTwoForm_areaComponent_mem_closedTwoForms he hv hv0 k
  have hz : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 0 0 hA hA
  have h0 : wallCoord he v 0 L.form ≠ 0 := by
    refine (mem_restrictedPerturbations_iff hv hv0 L hz).1
      ((mem_restrictedPerturbations_iff_class o he ho hv hv0 hz).2 ?_)
    obtain ⟨θ, hθ, hθd, hne⟩ := hc
    refine ⟨θ, hθ, hθd, ?_⟩
    rw [integral_wedgeOne_eq_integral_frameVolume I o he ho θ 0 (by simp)]
    simpa using hne
  have hoff : ∀ η ∈ restrictedPerturbations he v k \ smallPerturbations he v k,
      η ∈ closedTwoForms he k ∧ wallCoord he v 0 L.form * wallCoord he v η L.form < 0 := by
    rintro η ⟨hη, hs⟩
    rw [mem_smallPerturbations_iff_wallCoord hv hv0 L, not_and, not_lt] at hs
    exact ⟨hη.1, (hs hη.1).lt_of_ne
      (mul_ne_zero h0 ((mem_restrictedPerturbations_iff hv hv0 L hη.1).1 hη))⟩
  refine ⟨(mem_smallPerturbations_iff_wallCoord hv hv0 L 0).2 ⟨hz, mul_self_pos.2 h0⟩, ?_,
    fun η hη η' hη' => (sameComponent_iff hv hv0 L η η').2 ⟨(hoff η hη).1, (hoff η' hη').1, ?_⟩⟩
  · have hA2 : (2 : ℝ) • A ∈ closedTwoForms he k := by
      simpa using smul_add_smul_mem_closedTwoForms 2 0 hA hA
    have hval : wallCoord he v ((2 : ℝ) • A) L.form = -wallCoord he v 0 L.form := by
      have h1 := wallCoord_combination hv hv0 L hz hz hA (a := 1) (b := 0) (c := 2) (by ring)
      have h2 := wallCoord_combination hv hv0 L hz hz hA (a := 1) (b := 0) (c := 1) (by ring)
      have h3 : wallCoord he v A L.form = 0 := by
        simp [wallCoord, wallForm, A, frameTwoForm_apply_succ]
      simp only [smul_zero, zero_add, one_smul, h3] at h1 h2
      linarith
    refine ⟨(2 : ℝ) • A, (mem_restrictedPerturbations_iff hv hv0 L hA2).2 ?_, fun h => ?_⟩
    · rw [hval]
      exact neg_ne_zero.2 h0
    · have h1 := ((mem_smallPerturbations_iff_wallCoord hv hv0 L _).1 h).2
      rw [hval] at h1
      nlinarith [mul_self_pos.2 h0]
  · have h3 := mul_pos_of_neg_of_neg (hoff η hη).2 (hoff η' hη').2
    have h4 := mul_self_pos.2 h0
    have h5 : 0 < wallCoord he v 0 L.form * wallCoord he v 0 L.form *
        (wallCoord he v η L.form * wallCoord he v η' L.form) := by linarith [h3]
    exact (mul_pos_iff_of_pos_left h4).1 h5

end Checks.SeibergWittenValues
