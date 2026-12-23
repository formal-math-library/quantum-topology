/-
Logarithms off a cut system of a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Topology.BruschlinskyTorsion
import Canon.Lemmas.Topology.CircleMissesPoint

/-!
# Logarithms off a cut system

Let `g` disjoint smooth circles not separate a closed oriented surface of genus `g`.  The classes
of maps to the circle of degree zero along them have rank `g` and contain the classes of the band
maps, which are `-1` exactly on the circles.  So every map of degree zero along the circles has a
logarithm on their complement.

## Main results

* `FloerAnalysis.BDC.isNull_restrict_of_degree_eq_zero`: the logarithm.
-/

open Set Function Module Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

/-- A map to the circle that misses `-1` has a logarithm. -/
theorem isNull_of_forall_ne_neg_one {X : Type*} [TopologicalSpace X] (u : C(X, Circle))
    (h : ∀ x, u x ≠ -1) : IsNull u := by
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne u (-1) h
  refine ⟨⟨fun x => Real.pi + θ x, continuous_const.add θ.continuous⟩, fun x => ?_⟩
  show u x = Circle.exp (Real.pi + θ x)
  rw [hθ, Circle.exp_add, show Circle.exp Real.pi = -1 from
    Circle.exp_eq_neg_one_iff.2 ⟨0, by simp⟩]

/-- **Logarithms off a cut system.**  On a closed oriented surface of genus `g` a map to the circle
of degree zero along `g` disjoint smooth circles that do not separate has a logarithm off them. -/
theorem isNull_restrict_of_degree_eq_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {g : ℕ}
    (o : Canon.ManifoldOrientation (𝓡 2) X) (hS : Surface.IsOfType X g 0 0)
    {f : Fin g → Circle → X} (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hconn : IsPreconnected (⋃ i, range (f i))ᶜ) (θ : C(X, Circle))
    (hθ : ∀ i, Circle.degree (θ.comp ⟨f i, (hf i).isEmbedding.continuous⟩) = 0) :
    IsNull (θ.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(⋃ i, range (f i))ᶜ, X))) := by
  classical
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  obtain ⟨u, W, ht, γ, hband, hnull, hdual⟩ := exists_bandMaps o hf hd hconn
  let D : H1 X →ₗ[ℤ] Fin g → ℤ :=
    LinearMap.pi fun i => degree ⟨f i, (hf i).isEmbedding.continuous⟩
  have hD : ∀ (w : C(X, Circle)) i,
      D (cls w) i = Circle.degree (w.comp ⟨f i, (hf i).isEmbedding.continuous⟩) :=
    fun w i => degree_cls _ _
  have hsurj : Surjective D := by
    choose v hv hone using Diag.exists_circleMap_degree_eq_one o hf hd hconn
    intro c
    refine ⟨∑ i, c i • cls (v i), funext fun k => ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hD, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun i _ hik => ?_) fun h => absurd (Finset.mem_univ k) h,
      hone, mul_one]
    rw [show ((v i).comp ⟨f k, (hf k).isEmbedding.continuous⟩ : C(Circle, Circle)) = 1 from
      ContinuousMap.ext fun z => hv i k hik.symm z,
      isNull_iff_degree_eq_zero.1 isNull_one, mul_zero]
  have hker : finrank ℤ (LinearMap.ker D) ≤ g := by
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
    rw [(D.quotKerEquivOfSurjective hsurj).finrank_eq, hrk rfl, finrank_fin_fun] at h2
    omega
  let fam : Option (Fin g) → LinearMap.ker D := fun o' => o'.elim
    ⟨cls θ, funext fun i => (hD θ i).trans (hθ i)⟩
    fun i => ⟨cls (u i), funext fun k => (hD _ k).trans (hnull i k)⟩
  have hdep : ¬ LinearIndependent ℤ fam := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_option, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc0, hne⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hc : c none • cls θ + ∑ i, c (some i) • cls (u i) = 0 := by
    have h := congrArg Subtype.val hc0
    rw [Fintype.sum_option, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum] at h
    exact h
  have hcne : c none ≠ 0 := fun h0 => by
    obtain ⟨o', ho'⟩ := hne
    cases o' with
    | none => exact ho' h0
    | some k =>
      have h := congrArg (degree (γ k)) hc
      simp only [map_add, map_zero, map_sum, map_zsmul, degree_cls, hdual, h0,
        zero_mul, zero_add, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ,
        if_true] at h
      exact ho' h
  set incl : C(↥(⋃ i, range (f i))ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hzero : ∀ i, pullback incl (cls (u i)) = 0 := fun i => by
    rw [pullback_cls, cls_eq_zero_iff]
    refine isNull_of_forall_ne_neg_one _ fun x hx => x.2 ?_
    exact mem_iUnion.2 ⟨i, ((hband i).2.2.2.2.2.1 _).1 hx⟩
  have h := congrArg (pullback incl) hc
  simp only [map_add, map_sum, map_zsmul, hzero, smul_zero, Finset.sum_const_zero, add_zero,
    map_zero, pullback_cls] at h
  refine isNull_of_pow (Int.natAbs_ne_zero.2 hcne) ?_
  rw [← cls_eq_zero_iff, ← zpow_natCast, cls_zsmul, natCast_zsmul]
  exact natAbs_nsmul_eq_zero.2 h

end FloerAnalysis.BDC

end
