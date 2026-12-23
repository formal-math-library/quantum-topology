import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Prelude
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.PointK

noncomputable section

open Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}

open Spa

/-- `K_x` is nonarchimedean: every neighbourhood of `0` contains an open ball, an open
additive subgroup. -/
theorem K_nonarchimedean (x : Spa P) :
    ∀ U ∈ nhds (0 : K x), ∃ G : AddSubgroup (K x),
      IsOpen (G : Set (K x)) ∧ (G : Set (K x)) ⊆ U :=
  fun U hU => by
    obtain ⟨γ, hγ⟩ := (Valued.mem_nhds_zero (R := K x)
      (Γ₀ := @ValuativeRel.ValueGroupWithZero A _ x.1)).1 hU
    exact ⟨Valuation.ltAddSubgroup Valued.v.restrict γ, Valued.isOpen_ball (K x) γ.1, hγ⟩

/-- An element of `K_x` of valuation at most `1` is power-bounded. -/
theorem isPowerBounded_of_vK_le_one (x : Spa P) {y : K x} (hy : vK x y ≤ 1) :
    IsPowerBounded y := by
  intro U hU
  obtain ⟨γ, hγ⟩ := (Valued.mem_nhds_zero (R := K x)
    (Γ₀ := @ValuativeRel.ValueGroupWithZero A _ x.1)).1 hU
  refine ⟨{z : K x | Valued.v.restrict z < γ.1},
    (Valued.isOpen_ball (K x) γ.1).mem_nhds ?_, ?_⟩
  · change Valued.v.restrict (0 : K x) < γ.1
    rw [map_zero]
    exact zero_lt_iff.2 γ.ne_zero
  · rintro w hw _ ⟨n, rfl⟩
    refine hγ ?_
    change Valued.v.restrict w < γ.1 at hw
    change Valued.v.restrict (w * y ^ n) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding] at hw ⊢
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' (pow_le_one' hy n)).trans_lt hw

/-- `ψ(t/s) · s = t` in `K_x`. -/
theorem psi_frac_mul (x : Spa P) (p : RationalPresentation A) (hs : IsUnit (toK x p.s)) (t : A) :
    psi x p hs (frac p t) * toK x p.s = toK x t := by
  have h : psi x p hs (frac p t * algebraMap A p.AwayRing p.s) =
      psi x p hs (algebraMap A p.AwayRing t) :=
    congrArg (psi x p hs) (IsLocalization.mk'_spec (Localization.Away p.s) t
      (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s))
  rw [map_mul] at h
  have ha : ∀ a : A, psi x p hs (algebraMap A p.AwayRing a) = toK x a :=
    fun a => RingHom.congr_fun (psi_comp_algebraMap x p hs) a
  rw [ha, ha] at h
  exact h

/-- `|ψ(t/s)|_x ≤ 1` for `t ∈ T` and `x ∈ U(T/s)`. -/
theorem vK_psi_frac_le_one (x : Spa P) (p : RationalPresentation A)
    (hx : x ∈ rationalOpen P p.T p.s) (hs : IsUnit (toK x p.s)) {t : A} (ht : t ∈ p.T) :
    vK x (psi x p hs (frac p t)) ≤ 1 := by
  have hle : vK x (toK x t) ≤ vK x (toK x p.s) := (vK_toK_le_iff x t p.s).2 (hx.1 t ht)
  have h0 : 0 < vK x (toK x p.s) := zero_lt_iff.2 ((vK x).ne_zero_iff.2 hs.ne_zero)
  rw [← psi_frac_mul x p hs t, map_mul] at hle
  exact le_of_mul_le_mul_right (hle.trans_eq (one_mul _).symm) h0

/-- H9 as a step holds: H9 follows from H7 through H2. -/
theorem H9_step_holds (P : HuberPair A) : H9_step P := by
  intro h7 x p hx hs
  refine H_continuous_of_lift_holds p (K x) (K_nonarchimedean x) (psi x p hs) ?_
    fun t ht => isPowerBounded_of_vK_le_one x (vK_psi_frac_le_one x p hx hs ht)
  rw [psi_comp_algebraMap]
  exact h7 x

/-- H9 holds (H7 is proved in `PointK`). -/
theorem H_psi_continuous_holds (x : Spa P) (p : RationalPresentation A) :
    H_psi_continuous x p :=
  H9_step_holds P (fun y => H_toK_continuous_holds y) x p

/-- `ψ_r ∘ refineLift = ψ_p` on `A(p)`: both restrict to `toK x` on `A`. -/
theorem psi_comp_refineLift (x : Spa P) (p r : RationalPresentation A) (c : A)
    (hc : r.s = p.s * c) (hs : IsUnit (toK x p.s)) (hs' : IsUnit (toK x r.s)) :
    (psi x r hs').comp (refineLift p r c hc) = psi x p hs := by
  refine IsLocalization.ringHom_ext (M := Submonoid.powers p.s) (S := Localization.Away p.s) ?_
  change ((psi x r hs').comp (refineLift p r c hc)).comp (algebraMap A p.AwayRing) =
    (psi x p hs).comp (algebraMap A p.AwayRing)
  rw [RingHom.comp_assoc, refineLift_comp, psi_comp_algebraMap, psi_comp_algebraMap]

/-- H10 holds, with its right twin: `ψ̂_r ∘ φ = ψ̂_p` for every refinement `r.s = p.s * c`. -/
theorem H_psiHat_refine_holds (x : Spa P) (p r : RationalPresentation A) (c : A)
    (hc : r.s = p.s * c) (hT : ∀ t ∈ p.T, t * c ∈ r.T) : H_psiHat_refine x p r c hc hT := by
  intro hs hs' hψ hψ'
  refine RingHom.ext (UniformSpace.Completion.ext'
    (UniformSpace.Completion.continuous_extension.comp (refineMap_continuous p r c hc hT))
    UniformSpace.Completion.continuous_extension fun a => ?_)
  change psiHat x r hs' hψ' (refineMap p r c hc hT (a : p.CompletedRing)) =
    psiHat x p hs hψ (a : p.CompletedRing)
  have hφ : refineMap p r c hc hT (a : p.CompletedRing) =
      ((refineLift p r c hc a : r.AwayRing) : r.CompletedRing) :=
    UniformSpace.Completion.extensionHom_coe _ _ a
  rw [hφ, psiHat, psiHat, UniformSpace.Completion.extensionHom_coe,
    UniformSpace.Completion.extensionHom_coe]
  exact RingHom.congr_fun (psi_comp_refineLift x p r c hc hs hs') a

/-- The left factor of a meet: `ψ̂_{p∧q} ∘ φ = ψ̂_p`. -/
theorem H_psiHat_meet_left [DecidableEq A] (x : Spa P) (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) :
    H_psiHat_refine x p (meet p q h) q.s (meet_s_left p q h) (meet_left_mem p q h) :=
  H_psiHat_refine_holds x p _ q.s _ _

/-- The right factor of a meet (the twin): `ψ̂_{p∧q} ∘ φ' = ψ̂_q`. -/
theorem H_psiHat_meet_right [DecidableEq A] (x : Spa P) (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) :
    H_psiHat_refine x q (meet p q h) p.s (meet_s_right p q h) (meet_right_mem p q h) :=
  H_psiHat_refine_holds x q _ p.s _ _

/-- The whole point side at once: H9 for every `x, p` and H10 for every refinement. -/
theorem wave_two_psi (P : HuberPair A) :
    (∀ (x : Spa P) p, H_psi_continuous x p) ∧
      ∀ (x : Spa P) p r c hc hT, H_psiHat_refine x p r c hc hT :=
  ⟨H_psi_continuous_holds, H_psiHat_refine_holds⟩

end StalkValuation
