/-
Mutations of feeds give isomorphisms of the Hilbert spaces of the feeds.
-/
import Canon.Cluster.FeedAMutation
import Canon.Cluster.QuantumIntertwiner

/-!
# The Hilbert space of a feed under mutations

The mutation of the `A`-torus of a feed, written in the logarithms of the positive coordinates,
preserves Lebesgue measure up to the sign of the volume form.  So it gives an isomorphism between
the Hilbert spaces `L²(A⁺)` of the feed and of its mutation: page 32 of Fock and Goncharov, *The
quantum dilogarithm and representations of quantum cluster varieties*.

## Main results

* `Checks.FockGoncharov.measurePreserving_logMutation`: the mutation preserves the measure.
* `Checks.FockGoncharov.exists_linearIsometryEquiv_mutation`: the isomorphism of Hilbert spaces.
-/

open Cluster MeasureTheory Real

noncomputable section

namespace Checks.FockGoncharov

universe u

variable {I : Type*} [Fintype I]

/-- The mutation of the `A`-torus in the logarithms of the positive coordinates. -/
def logMutation (f : RationalFeed I) (k : I) (a : I → ℝ) : I → ℝ :=
  fun j => log (f.aMutation k (fun i => exp (a i)) j)

/-- The logarithm of the right hand side of the exchange relation. -/
def logExchange (f : RationalFeed I) (k : I) (a : I → ℝ) : ℝ :=
  log (exp (∑ j, (max (f.ε k j) 0 : ℤ) * a j) + exp (∑ j, (max (-f.ε k j) 0 : ℤ) * a j))

/-- The mutation keeps the other coordinates. -/
theorem logMutation_of_ne (f : RationalFeed I) {k j : I} (h : j ≠ k) (a : I → ℝ) :
    logMutation f k a j = a j := by
  simp [logMutation, RationalFeed.aMutation, h]

/-- The new coordinate is the logarithm of the exchange relation minus the old one. -/
theorem logMutation_self (f : RationalFeed I) (k : I) (a : I → ℝ) :
    logMutation f k a k = logExchange f k a - a k := by
  have h : ∀ (e : I → ℤ), ∏ᶠ (l) (_ : 0 < e l), exp (a l) ^ e l =
      exp (∑ j, (max (e j) 0 : ℤ) * a j) := fun e => by
    rw [finprod_eq_prod_of_fintype, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : 0 < e j
    · rw [finprod_eq_if, if_pos hj, max_eq_left hj.le, ← rpow_intCast, ← exp_mul, mul_comm]
    · rw [finprod_eq_if, if_neg hj, max_eq_right (not_lt.1 hj)]
      simp
  have h1 := h (f.ε k)
  have h2 := h fun j => -f.ε k j
  simp only [Left.neg_pos_iff] at h2
  rw [logMutation, RationalFeed.aMutation, if_pos rfl, h1, h2, log_mul (by positivity)
    (by positivity), log_inv, log_exp, logExchange]
  ring

/-- The exchange relation does not involve the coordinate of its direction. -/
theorem logExchange_congr (f : RationalFeed I) (k : I) {a b : I → ℝ} (h : ∀ j ≠ k, a j = b j) :
    logExchange f k a = logExchange f k b := by
  have h1 : ∀ j, (max (f.ε k j) 0 : ℤ) * a j = (max (f.ε k j) 0 : ℤ) * b j ∧
      (max (-f.ε k j) 0 : ℤ) * a j = (max (-f.ε k j) 0 : ℤ) * b j := fun j => by
    rcases eq_or_ne j k with rfl | hj
    · simp [f.exchange_self]
    · rw [h j hj]
      exact ⟨rfl, rfl⟩
  simp only [logExchange, h1]

/-- The mutation preserves Lebesgue measure. -/
theorem measurePreserving_logMutation (f : RationalFeed I) (k : I) :
    MeasurePreserving (logMutation f k) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (· ≠ k)
  have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) _
  let c : ({j // j ≠ k} → ℝ) → ℝ := fun x => logExchange f k (e.symm (x, 0))
  have hc : Measurable c := by
    have h1 : Measurable fun x : {j // j ≠ k} → ℝ => e.symm (x, 0) :=
      e.symm.measurable.comp (by fun_prop)
    have h2 : ∀ j, Measurable fun x : {j // j ≠ k} → ℝ => e.symm (x, 0) j :=
      fun j => (measurable_pi_apply j).comp h1
    exact measurable_log.comp (((measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
      (h2 j).const_mul _)).add (measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
        (h2 j).const_mul _))))
  have hT : MeasurePreserving fun q : ({j // j ≠ k} → ℝ) × ({j // ¬ j ≠ k} → ℝ) =>
      (q.1, (fun _ => c q.1) - q.2) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => (fun _ => c x) - y)
      (by fun_prop) (ae_of_all _ fun x => (Measure.measurePreserving_sub_left volume _).map_eq)
  have h := (he.symm e).comp (hT.comp he)
  refine (funext fun a => ?_ : e.symm ∘ _ ∘ e = logMutation f k) ▸ h
  ext j
  rcases eq_or_ne j k with rfl | hj
  · have h1 : c (e a).1 = logExchange f j a := logExchange_congr f j fun i hi => by
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hi]
    rw [logMutation_self, ← h1]
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd]
  · rw [logMutation_of_ne f hj]
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hj]

/-- The mutation is its own inverse. -/
theorem logMutation_logMutation (f : RationalFeed I) (k : I) (a : I → ℝ) :
    logMutation f k (logMutation f k a) = a := by
  ext j
  rcases eq_or_ne j k with rfl | hj
  · rw [logMutation_self, logMutation_self,
      logExchange_congr f j fun i hi => logMutation_of_ne f hi a, sub_sub_cancel]
  · rw [logMutation_of_ne f hj, logMutation_of_ne f hj]

/-- The mutated feed has the same mutation in the direction of the mutation. -/
theorem logMutation_comp {I J : Type u} [Fintype I] [Fintype J] {f : RationalFeed I}
    {g : RationalFeed J} {k : I} {μ : I ≃ J} (h : f.IsMutation g k μ) (b : J → ℝ) :
    logMutation g (μ k) b ∘ μ = logMutation f k (b ∘ μ) := by
  have h1 : ∀ i, g.ε (μ k) (μ i) = -f.ε k i := fun i => h.2.1 k i (Or.inl rfl)
  ext j
  rcases eq_or_ne j k with rfl | hj
  · have h2 : logExchange g (μ j) b = logExchange f j (b ∘ μ) := by
      simp only [logExchange, ← Equiv.sum_comp μ, h1, neg_neg, Function.comp_apply]
      rw [add_comm]
    rw [Function.comp_apply, logMutation_self, logMutation_self, h2, Function.comp_apply]
  · rw [Function.comp_apply, logMutation_of_ne g (μ.injective.ne hj), logMutation_of_ne f hj,
      Function.comp_apply]

attribute [local instance] FintypeCat.fintype

/-- **Mutations give isomorphisms of the Hilbert spaces of feeds.**  The composition with a mutation
is an isomorphism, and its inverse is the composition with the mutation back. -/
theorem exists_linearIsometryEquiv_mutation {f g : IndexedFeed.{u}} {k : f.1} {μ : f.1 ≃ g.1}
    (h : f.2.IsMutation g.2 k μ) : ∃ U : g.L2 ≃ₗᵢ[ℂ] f.L2,
      (∀ φ, (U φ : (f.1 → ℝ) → ℂ) =ᵐ[volume] fun a => φ (logMutation f.2 k a ∘ μ.symm)) ∧
        ∀ ψ, (U.symm ψ : (g.1 → ℝ) → ℂ) =ᵐ[volume] fun b => ψ (logMutation g.2 (μ k) b ∘ μ) := by
  have hT : MeasurePreserving fun a : f.1 → ℝ => logMutation f.2 k a ∘ μ.symm :=
    (volume_preserving_arrowCongr' μ (.refl ℝ) (.id volume)).comp
      (measurePreserving_logMutation f.2 k)
  have hS : MeasurePreserving fun b : g.1 → ℝ => logMutation g.2 (μ k) b ∘ μ :=
    (volume_preserving_arrowCongr' μ.symm (.refl ℝ) (.id volume)).comp
      (measurePreserving_logMutation g.2 (μ k))
  have hST : ∀ a : f.1 → ℝ, logMutation g.2 (μ k) (logMutation f.2 k a ∘ μ.symm) ∘ μ = a :=
    fun a => by
      rw [logMutation_comp h, Function.comp_assoc, μ.symm_comp_self, Function.comp_id,
        logMutation_logMutation]
  have hTS : ∀ b : g.1 → ℝ, logMutation f.2 k (logMutation g.2 (μ k) b ∘ μ) ∘ μ.symm = b :=
    fun b => by
      rw [← logMutation_comp h, Function.comp_assoc, μ.self_comp_symm, Function.comp_id,
        logMutation_logMutation]
  have hid : ∀ {J : Type u} [Fintype J] {F : (J → ℝ) → J → ℝ} (hF : MeasurePreserving F)
      (_ : F = id) (φ : Schrodinger.L2 J), Lp.compMeasurePreserving F hF φ = φ := by
    rintro J _ _ hF rfl φ
    exact Lp.ext (Lp.coeFn_compMeasurePreserving φ hF)
  refine ⟨⟨LinearEquiv.ofLinearMap (Lp.compMeasurePreservingₗ ℂ _ hT)
    (Lp.compMeasurePreservingₗ ℂ _ hS) (LinearMap.ext fun φ => ?_) (LinearMap.ext fun φ => ?_),
      fun φ => Lp.norm_compMeasurePreserving φ hT⟩, fun φ => Lp.coeFn_compMeasurePreserving φ hT,
        fun φ => Lp.coeFn_compMeasurePreserving φ hS⟩
  · exact (Lp.compMeasurePreserving_comp_apply φ hS hT).symm.trans
      (hid (hS.comp hT) (funext hST) φ)
  · exact (Lp.compMeasurePreserving_comp_apply φ hT hS).symm.trans
      (hid (hT.comp hS) (funext hTS) φ)

end Checks.FockGoncharov
