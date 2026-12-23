/-
Sol geometry through discrete groups of isometries.
-/
import Canon.Lemmas.Manifold3.SolGrowth
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Quotients of Sol by discrete groups of isometries

A space carries Sol geometry exactly when it is the orbit space of Sol under a discrete group of
isometries without fixed points. Discreteness is meant in the compact-open topology. It implies
that the action is properly discontinuous, as isometries that move one point by a bounded amount
are equicontinuous.

## Main statements

* `Checks.SolQuotient.properlyDiscontinuousSMul_of_isDiscrete`: a discrete group acts properly
  discontinuously.
* `Checks.SolQuotient.hasSolGeometry_iff`: Sol geometry is a homeomorphism with an orbit space.
-/

open Filter Manifold3 Real Set
open scoped Topology

namespace Checks.SolQuotient

/-- Near points of Sol are near in `ℝ³`. -/
theorem norm_sub_le_of_solNear {r : ℝ} {a b : ℝ × ℝ × ℝ} (h : SolNear r a b) :
    ‖b - a‖ ≤ r * exp |a.2.2| := by
  have hr := h.nonneg
  refine max_le ?_ (max_le ?_ ?_)
  · exact h.1.trans (by gcongr; exact le_abs_self _)
  · exact h.2.1.trans (by gcongr; exact neg_le_abs _)
  · exact h.2.2.trans (le_mul_of_one_le_right hr (one_le_exp (abs_nonneg _)))

/-- Points that are near in `ℝ³` are near in Sol. -/
theorem solNear_norm (a b : ℝ × ℝ × ℝ) : SolNear (‖b - a‖ * exp |a.2.2|) a b := by
  have h1 : |b.1 - a.1| ≤ ‖b - a‖ := le_max_left _ _
  have h2 : |b.2.1 - a.2.1| ≤ ‖b - a‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |b.2.2 - a.2.2| ≤ ‖b - a‖ := (le_max_right _ _).trans (le_max_right _ _)
  have h := norm_nonneg (b - a)
  refine ⟨?_, ?_, h3.trans (le_mul_of_one_le_right h (one_le_exp (abs_nonneg _)))⟩
  · rw [mul_assoc, ← exp_add]
    exact h1.trans (le_mul_of_one_le_right h (one_le_exp (by linarith [neg_abs_le a.2.2])))
  · rw [mul_assoc, ← exp_add]
    exact h2.trans (le_mul_of_one_le_right h (one_le_exp (by linarith [le_abs_self a.2.2])))

/-- The radius of nearness of the images of `r`-near points under isometries. -/
noncomputable def radius (r : ℝ) : ℝ := r * (2 * exp r + 1) * exp (r * (2 * exp r + 1))

/-- The scale of the metric is bounded on a ball. -/
theorem exp_height_le {R : ℝ} {a : ℝ × ℝ × ℝ} (ha : ‖a‖ ≤ R) : exp |a.2.2| ≤ exp |R| :=
  exp_le_exp.2 (((le_max_right _ _).trans (le_max_right _ _)).trans (ha.trans (le_abs_self R)))

/-- An isometry of Sol that keeps one point of a ball in the ball moves no point of it far. -/
theorem exists_norm_le (R : ℝ) : ∃ R', R ≤ R' ∧ ∀ φ, IsSolIsometry φ → ∀ a b,
    ‖a‖ ≤ R → ‖b‖ ≤ R → ‖φ a‖ ≤ R → ‖φ b‖ ≤ R' := by
  have h0 : 0 ≤ radius (2 * |R| * exp |R|) := by unfold radius; positivity
  refine ⟨R + radius (2 * |R| * exp |R|) * exp |R|, by linarith [mul_nonneg h0 (exp_nonneg |R|)],
    fun φ hφ a b ha hb hφa => ?_⟩
  have hR := le_abs_self R
  have h1 : ‖b - a‖ ≤ 2 * |R| := (norm_sub_le b a).trans (by linarith)
  have h2 := norm_sub_le_of_solNear (((solNear_norm a b).mono (mul_le_mul h1 (exp_height_le ha)
    (exp_nonneg _) (by positivity))).map hφ)
  calc ‖φ b‖ ≤ ‖φ a‖ + ‖φ b - φ a‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := add_le_add hφa (h2.trans (mul_le_mul_of_nonneg_left (exp_height_le hφa) h0))

/-- Isometries of Sol that keep one point of a ball in the ball are equicontinuous there. -/
theorem exists_norm_sub_lt (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ φ, IsSolIsometry φ →
    ∀ a b, ‖a‖ ≤ R → ‖φ a‖ ≤ R → ‖b - a‖ < δ → ‖φ b - φ a‖ < ε := by
  have hc : Continuous radius := by unfold radius; fun_prop
  have h0 : radius 0 = 0 := by simp [radius]
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 hc 0 (ε * exp (-|R|)) (by positivity)
  refine ⟨η * exp (-|R|), by positivity, fun φ hφ a b ha hφa hab => ?_⟩
  have h1 : ‖b - a‖ * exp |a.2.2| < η := by
    calc ‖b - a‖ * exp |a.2.2| ≤ ‖b - a‖ * exp |R| :=
          mul_le_mul_of_nonneg_left (exp_height_le ha) (norm_nonneg _)
      _ < η * exp (-|R|) * exp |R| := by gcongr
      _ = η := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have h2 := h (‖b - a‖ * exp |a.2.2|) (by
    rwa [dist_zero_right, norm_of_nonneg (by positivity)])
  rw [h0, dist_zero_right] at h2
  calc ‖φ b - φ a‖ ≤ radius (‖b - a‖ * exp |a.2.2|) * exp |(φ a).2.2| :=
        norm_sub_le_of_solNear ((solNear_norm a b).map hφ)
    _ ≤ ‖radius (‖b - a‖ * exp |a.2.2|)‖ * exp |R| :=
        mul_le_mul (le_norm_self _) (exp_height_le hφa) (exp_nonneg _) (norm_nonneg _)
    _ < ε * exp (-|R|) * exp |R| := by gcongr
    _ = ε := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- In a group of isometries of Sol that is discrete in the compact-open topology, only the identity
moves the points of some compact set by less than some amount. -/
theorem exists_eq_one_of_isDiscrete {Γ : Subgroup (Equiv.Perm (ℝ × ℝ × ℝ))}
    (hΓ : ∀ φ ∈ Γ, IsSolIsometry φ)
    (hd : IsDiscrete {f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) | ∃ φ ∈ Γ, ⇑f = φ}) :
    ∃ C : Set (ℝ × ℝ × ℝ), IsCompact C ∧ ∃ ε > 0, ∀ φ ∈ Γ, (∀ x ∈ C, ‖φ x - x‖ < ε) → φ = 1 := by
  obtain ⟨U, hU, hUd⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd (.id _) ⟨1, Γ.one_mem, rfl⟩
  obtain ⟨⟨C, V⟩, ⟨hC, hV⟩, hCV⟩ := (nhds_basis_uniformity'
    ContinuousMap.hasBasis_compactConvergenceUniformity).mem_iff.1 (hU.mem_nhds (hUd.ge rfl).1)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  refine ⟨C, hC, ε, hε, fun φ hφ h => Equiv.ext fun x => ?_⟩
  have : (⟨φ, (hΓ φ hφ).1.continuous⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)) ∈ ({.id _} : Set _) :=
    hUd.le ⟨hCV fun x hx => hεV (by rw [dist_comm, dist_eq_norm]; exact h x hx), φ, hφ, rfl⟩
  exact congrArg (fun f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) => f x) this

/-- **Discrete groups of isometries.** A group of isometries of Sol that is discrete in the
compact-open topology acts properly discontinuously. -/
theorem properlyDiscontinuousSMul_of_isDiscrete {Γ : Subgroup (Equiv.Perm (ℝ × ℝ × ℝ))}
    (hΓ : ∀ φ ∈ Γ, IsSolIsometry φ)
    (hd : IsDiscrete {f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) | ∃ φ ∈ Γ, ⇑f = φ}) :
    ProperlyDiscontinuousSMul Γ (ℝ × ℝ × ℝ) := by
  obtain ⟨C, hC, ε, hε, hone⟩ := exists_eq_one_of_isDiscrete hΓ hd
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨R, hR⟩ := ((hK.union hL).union hC).isBounded.exists_norm_le
  obtain ⟨R', hRR', hR'⟩ := exists_norm_le R
  obtain ⟨δ, hδ, h1⟩ := exists_norm_sub_lt R' hε
  obtain ⟨δ', hδ', h2⟩ := exists_norm_sub_lt R' (ε := δ / 4) (by positivity)
  obtain ⟨N, hNC, hNf, hN⟩ := hC.finite_cover_balls hδ'
  obtain ⟨T, -, hTf, hT⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) R').finite_cover_balls
    (e := δ / 4) (by positivity)
  by_contra hinf
  have := Set.infinite_coe_iff.2 hinf
  have := hNf.to_subtype
  have := hTf.to_subtype
  have hb : ∀ γ : {γ : Γ | ((γ • ·) '' K ∩ L).Nonempty}, ∀ x ∈ C, ‖γ.1.1 x‖ ≤ R' := by
    rintro ⟨γ, _, ⟨a, ha, rfl⟩, haL⟩ x hx
    exact hR' _ (hΓ _ γ.2) a x (hR a (.inl (.inl ha))) (hR x (.inr hx)) (hR _ (.inl (.inr haL)))
  have hcode : ∀ γ : {γ : Γ | ((γ • ·) '' K ∩ L).Nonempty}, ∀ n : N, ∃ t : T,
      ‖γ.1.1 n - t‖ < δ / 4 := fun γ n => by
    obtain ⟨t, ht, hnt⟩ := mem_iUnion₂.1 (hT (mem_closedBall_zero_iff.2 (hb γ n (hNC n.2))))
    exact ⟨⟨t, ht⟩, by rwa [← dist_eq_norm]⟩
  choose code hcode using hcode
  obtain ⟨γ, γ', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite code
  refine hne (Subtype.ext (Subtype.ext (inv_mul_eq_one.1
    (hone _ (Γ.mul_mem (Γ.inv_mem γ.1.2) γ'.1.2) fun x hx => ?_))))
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (hN hx)
  have hxR := (hR x (.inr hx)).trans hRR'
  have hnR := (hR n (.inr (hNC hn))).trans hRR'
  have hxn' : ‖x - n‖ < δ' := by rwa [← dist_eq_norm]
  have e1 := h2 _ (hΓ _ γ.1.2) n x hnR (hb γ n (hNC hn)) hxn'
  have e2 := h2 _ (hΓ _ γ'.1.2) n x hnR (hb γ' n (hNC hn)) hxn'
  have e3 := hcode γ ⟨n, hn⟩
  have e4 := hcode γ' ⟨n, hn⟩
  rw [← heq] at e4
  have h := h1 _ (hΓ _ (Γ.inv_mem γ.1.2)) (γ.1.1 x) (γ'.1.1 x) (hb γ x hx) (by simpa using hxR) ?_
  · simpa using h
  · calc ‖γ'.1.1 x - γ.1.1 x‖ = ‖(γ'.1.1 x - γ'.1.1 n) + (γ'.1.1 n - code γ ⟨n, hn⟩)
          - (γ.1.1 n - code γ ⟨n, hn⟩) - (γ.1.1 x - γ.1.1 n)‖ := by congr 1; abel
      _ ≤ ‖γ'.1.1 x - γ'.1.1 n‖ + ‖γ'.1.1 n - code γ ⟨n, hn⟩‖ + ‖γ.1.1 n - code γ ⟨n, hn⟩‖ +
          ‖γ.1.1 x - γ.1.1 n‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
      _ < δ := by linarith

/-- **Sol geometry.** A space carries Sol geometry exactly when it is homeomorphic to the orbit
space of Sol under a discrete group of isometries of which only the identity has fixed points. -/
theorem hasSolGeometry_iff (X : Type*) [TopologicalSpace X] :
    HasSolGeometry X ↔ ∃ Γ : Subgroup (Equiv.Perm (ℝ × ℝ × ℝ)), (∀ φ ∈ Γ, IsSolIsometry φ) ∧
      IsDiscrete {f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) | ∃ φ ∈ Γ, ⇑f = φ} ∧
      (∀ φ ∈ Γ, ∀ a, φ a = a → φ = 1) ∧
      Nonempty (MulAction.orbitRel.Quotient Γ (ℝ × ℝ × ℝ) ≃ₜ X) := by
  constructor
  · rintro ⟨p, hp, hs, ht⟩
    have huniq : ∀ φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous φ → Continuous ψ → p ∘ φ = p →
        p ∘ ψ = p → ∀ a, φ a = ψ a → φ = ψ := fun φ ψ hφ hψ h1 h2 a h =>
      hp.eq_of_comp_eq hφ hψ (h1.trans h2.symm) a h
    have hiso : ∀ f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous f → p ∘ f = p → IsSolIsometry f := by
      intro f hf hpf
      obtain ⟨χ, hχ, hpχ, h0⟩ := ht 0 (f 0) (congrFun hpf 0).symm
      exact huniq χ f hχ.1.continuous hf hpχ hpf 0 h0 ▸ hχ
    let Γ : Subgroup (Equiv.Perm (ℝ × ℝ × ℝ)) :=
      { carrier := {φ | IsSolIsometry φ ∧ p ∘ φ = p}
        mul_mem' := fun {φ ψ} hφ hψ => by
          have h : p ∘ (φ * ψ : Equiv.Perm _) = p := by
            rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hφ.2, hψ.2]
          exact ⟨hiso _ (hφ.1.1.continuous.comp hψ.1.1.continuous) h, h⟩
        one_mem' := ⟨hiso _ continuous_id rfl, rfl⟩
        inv_mem' := fun {φ} hφ => by
          obtain ⟨χ, hχ, hpχ, h0⟩ := ht (φ 0) 0 (congrFun hφ.2 0)
          have h : χ = (φ⁻¹ : Equiv.Perm _) := funext fun x => by
            have := congrFun (huniq (χ ∘ φ) id (hχ.1.continuous.comp hφ.1.1.continuous)
              continuous_id (by rw [← Function.comp_assoc, hpχ, hφ.2]) rfl 0 h0) (φ⁻¹ x)
            simpa using this
          exact ⟨h ▸ hχ, h ▸ hpχ⟩ }
    refine ⟨Γ, fun φ hφ => hφ.1, isDiscrete_iff_forall_mem_exists_isOpen.2 ?_, fun φ hφ a h =>
      Equiv.ext (congrFun (huniq φ id hφ.1.1.continuous continuous_id hφ.2 rfl a h)), ⟨?_⟩⟩
    · rintro f ⟨φ, hφ, hf⟩
      obtain ⟨U, hU, hfU, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (f 0)
      refine ⟨{g | g 0 ∈ U}, hU.preimage (continuous_eval_const 0),
        Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hfU, φ, hφ, hf⟩)⟩
      rintro g ⟨hg, ψ, hψ, hgψ⟩
      refine ContinuousMap.coe_injective (huniq g f g.continuous f.continuous (hgψ ▸ hψ.2)
        (hf ▸ hφ.2) 0 (hinj hg hfU ?_))
      rw [hf, hgψ]
      exact (congrFun hψ.2 0).trans (congrFun hφ.2 0).symm
    · have hq : Topology.IsQuotientMap (⟨p, hp.continuous⟩ : C(ℝ × ℝ × ℝ, X)) := hp.isQuotientMap hs
      refine (Homeomorph.Quotient.congrRight fun a b => ⟨?_, fun h => ?_⟩).trans hq.homeomorph
      · rintro ⟨γ, rfl⟩
        exact congrFun γ.2.2 b
      · obtain ⟨χ, hχ, hpχ, h0⟩ := ht b a h.symm
        exact ⟨⟨.ofBijective χ hχ.2.1, hχ, hpχ⟩, h0⟩
  · rintro ⟨Γ, hΓ, hd, hfree, ⟨e⟩⟩
    have := properlyDiscontinuousSMul_of_isDiscrete hΓ hd
    have : ContinuousConstSMul Γ (ℝ × ℝ × ℝ) := ⟨fun γ => (hΓ _ γ.2).1.continuous⟩
    have : IsCancelSMul Γ (ℝ × ℝ × ℝ) :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ a h => Subtype.ext (hfree _ γ.2 a h)
    have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := ℝ × ℝ × ℝ)).homeomorph_comp e
    refine ⟨_, hq.isCoveringMap, hq.surjective, fun a b hab => ?_⟩
    obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1 hab.symm
    exact ⟨γ.1, hΓ _ γ.2, funext fun x => hq.map_smul γ, hγ⟩

end Checks.SolQuotient
