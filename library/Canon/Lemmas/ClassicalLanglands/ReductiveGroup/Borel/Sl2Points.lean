/-
A closed subgroup with an sl₂-triple in its Lie algebra is not solvable.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Stabiliser
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Solvable

/-!
# An sl₂-triple forces a non-solvable group of points

If the Lie algebra of a closed subgroup of `G = Spec H` contains an `sl₂`-triple `e`, `f`, `h`,
then `e` and `f` exponentiate to points of the subgroup, and the group that they generate is
perfect: conjugation by `exp e · exp (-f) · exp e` carries `exp (s e)` to `exp (-s f)`, and the
same for the triple `2 e`, `f / 2`.  So the group of points of the subgroup is not solvable.

## Main results

* `RightComodule.isNilpotent_restrict_of_lie_eq_smul`: root vectors act nilpotently.
* `HopfAlgebra.restrict_convAction_expPoint`: `exp (s ξ)` acts as the exponential of the action.
* `HopfAlgebra.not_isSolvable_closure_of_triple`: the conclusion.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

open RightComodule

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- An eigenvector of the bracket with a non-zero eigenvalue acts nilpotently on a
finite-dimensional stable space of functions. -/
theorem isNilpotent_restrict_of_lie_eq_smul {V : Submodule k H}
    (hV : (RightComodule.self k H).IsStable V) [FiniteDimensional k V]
    {h ξ : PointDerivation k H} {c : k} (hc : c ≠ 0) (hξ : ⁅h, ξ⁆ = c • ξ) :
    IsNilpotent (((RightComodule.self k H).lieAction ξ).restrict
      fun _ hm ↦ hV.lieAction_mem ξ hm : Module.End k V) := by
  refine isNilpotent_of_lie_eq_smul (H := ((RightComodule.self k H).lieAction h).restrict
    fun _ hm ↦ hV.lieAction_mem h hm) hc (LinearMap.ext fun m ↦ Subtype.ext ?_)
  have e := LinearMap.congr_fun (congrArg (RightComodule.self k H).lieAction hξ) (m : H)
  rw [LieHom.map_lie, map_smul, Ring.lie_def] at e
  simpa [LinearMap.coe_restrict_apply] using e

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- An eigenvector of the bracket with a non-zero eigenvalue has a locally nilpotent invariant
derivation. -/
theorem exists_iterate_invariantDerivation_eq_zero {h ξ : PointDerivation k H} {c : k}
    (hc : c ≠ 0) (hξ : ⁅h, ξ⁆ = c • ξ) (f : H) :
    ∃ n, (invariantDerivation k H ξ)^[n] f = 0 := by
  obtain ⟨U, hfU, _, hU⟩ := (RightComodule.self k H).exists_finite_stable f
  obtain ⟨n, hn⟩ := isNilpotent_restrict_of_lie_eq_smul hU hc hξ
  refine ⟨n, ?_⟩
  have h1 := congrArg Subtype.val (LinearMap.congr_fun hn ⟨f, hfU⟩)
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at h1
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply] at h1
  rw [← h1, Module.End.pow_apply]
  rfl

section Exponential

variable (ξ : PointDerivation k H) (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0)

/-- Where the invariant derivation is nilpotent, `exp (s ξ)` translates by the exponential
series. -/
theorem formTranslate_expPoint {N : ℕ} {f : H} (hN : (invariantDerivation k H ξ)^[N] f = 0)
    (s : k) :
    formTranslate k H (toConv (expPoint ξ hξ s).toLinearMap) f =
      ∑ i ∈ Finset.range N, ((i.factorial : k)⁻¹ * s ^ i) • (invariantDerivation k H ξ)^[i] f := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  refine sub_eq_zero.1 (IsNilpotent.eq_zero
    (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun (p : H →ₐ[k] k) ↦ ?_))
  have hp : ∀ (φ : WithConv (H →ₗ[k] k)) (y : H),
      p (formTranslate k H φ y) = φ.ofConv (leftShift p y) := fun φ y ↦ by
    rw [apply_leftShift_linear, ← apply_formTranslate]
    rfl
  have hcoeff : ∀ n, (expCurve ξ hξ (leftShift p f)).coeff n =
      (n.factorial : k)⁻¹ * p ((invariantDerivation k H ξ)^[n] f) := fun n ↦ by
    rw [coeff_expCurve, iterate_invariantDerivation, hp]
  have hdeg : (expCurve ξ hξ (leftShift p f)).degree < N := by
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun n hn ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hcoeff, add_comm, Function.iterate_add_apply, hN, iterate_map_zero, map_zero, mul_zero]
  rw [map_sub, sub_eq_zero, map_sum, hp, ofConv_toConv, AlgHom.toLinearMap_apply,
    expPoint_apply, Polynomial.eval_eq_sum, Polynomial.sum_eq_of_subset _ (by simp) fun i hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff, map_smul, smul_eq_mul]
    ring
  · rw [Finset.mem_range]
    exact_mod_cast lt_of_le_of_lt
      (Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.1 hi)) hdeg

/-- On a finite-dimensional stable space of functions `exp (s ξ)` acts as the exponential of the
action of `ξ`. -/
theorem restrict_convAction_expPoint {V : Submodule k H}
    (hV : (RightComodule.self k H).IsStable V) [Algebra ℚ (Module.End k V)]
    (hQ : ∀ (q : ℚ) (T : Module.End k V), q • T = (q : k) • T)
    (hnil : IsNilpotent (((RightComodule.self k H).lieAction ξ).restrict
      fun _ hm ↦ hV.lieAction_mem ξ hm : Module.End k V)) (s : k) :
    (((RightComodule.self k H).convAction (toConv (expPoint ξ hξ s).toLinearMap)).restrict
      fun _ hm ↦ hV.convAction_mem _ hm : Module.End k V) =
      IsNilpotent.exp (s • (((RightComodule.self k H).lieAction ξ).restrict
      fun _ hm ↦ hV.lieAction_mem ξ hm : Module.End k V)) := by
  obtain ⟨N, hN⟩ := hnil
  have hpow : ∀ (n : ℕ) (m : V), (((((RightComodule.self k H).lieAction ξ).restrict
      fun _ hm ↦ hV.lieAction_mem ξ hm : Module.End k V) ^ n) m : H) =
        (invariantDerivation k H ξ)^[n] m := fun n m ↦ by
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, Module.End.pow_apply]
    rfl
  rw [IsNilpotent.exp_eq_sum (k := N) (by rw [smul_pow, hN, smul_zero])]
  refine LinearMap.ext fun m ↦ Subtype.ext ?_
  rw [LinearMap.coe_restrict_apply]
  change formTranslate k H _ (m : H) = _
  rw [formTranslate_expPoint ξ hξ (N := N)
    (by rw [← hpow, hN, LinearMap.zero_apply, ZeroMemClass.coe_zero]) s,
    LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hQ, smul_pow, smul_smul, LinearMap.smul_apply, SetLike.val_smul, hpow]
  simp

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The points `exp (s ξ)` of a vector `ξ` killing a Hopf ideal vanish on it. -/
theorem expPoint_eq_zero_of_mem {J : Ideal H} [hJ : J.IsHopfIdeal k]
    (hξJ : ∀ a ∈ J, PointDerivation.toForm k H ξ a = 0) (s : k) {a : H} (ha : a ∈ J) :
    expPoint ξ hξ s a = 0 := by
  have hpow : ∀ (n : ℕ), ∀ b ∈ J, (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv b = 0 := by
    intro n
    induction n with
    | zero =>
      intro b hb
      simpa [LinearMap.convOne_def] using hJ.counit_eq_zero hb
    | succ n ih =>
      intro b hb
      rw [pow_succ, LinearMap.convMul_apply]
      obtain ⟨y, hy⟩ : ∃ y, TensorProduct.map (J.restrictScalars k).mkQ
          (J.restrictScalars k).mkQ y = 0 ∧ comul b = y :=
        ⟨_, hJ.map_mkQ_comul_eq_zero hb, rfl⟩
      let φ := (J.restrictScalars k).liftQ
        (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv fun x hx ↦ ih x hx
      let ψ := (J.restrictScalars k).liftQ (PointDerivation.toForm k H ξ) fun x hx ↦ hξJ x hx
      have key : ∀ z : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map
          (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv (PointDerivation.toForm k H ξ) z) =
          LinearMap.mul' k k (TensorProduct.map φ ψ (TensorProduct.map (J.restrictScalars k).mkQ
            (J.restrictScalars k).mkQ z)) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v => simp [φ, ψ]; rfl
      rw [hy.2, ofConv_toConv, key, hy.1, map_zero, map_zero]
  rw [expPoint_apply, Polynomial.eval_eq_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  simp [coeff_expCurve, hpow n a ha]

end Exponential

/-- **A closed subgroup with an `sl₂`-triple in its Lie algebra is not solvable.** -/
theorem not_isSolvable_closure_of_triple {J : Ideal H} [J.IsHopfIdeal k]
    {e f h : PointDerivation k H} (he0 : e ≠ 0) (hef : ⁅e, f⁆ = h)
    (hhe : ⁅h, e⁆ = (2 : k) • e) (hhf : ⁅h, f⁆ = (-2 : k) • f)
    (he : ∀ a ∈ J, PointDerivation.toForm k H e a = 0)
    (hf : ∀ a ∈ J, PointDerivation.toForm k H f a = 0) :
    ¬ Group.IsSolvable (Subgroup.closure {g : (WithConv (H →ₐ[k] k))ˣ |
      ∀ a ∈ J, g.val.ofConv a = 0}) := by
  intro hsolv
  obtain ⟨V, hV, _, hfaith⟩ := exists_faithful_isStable (k := k) (H := H)
  let _ : Algebra ℚ (Module.End k V) := Algebra.compHom _ (algebraMap ℚ k)
  have hQ : ∀ (q : ℚ) (T : Module.End k V), q • T = (q : k) • T := fun q T ↦ rfl
  have hene := exists_iterate_invariantDerivation_eq_zero two_ne_zero hhe
  have hfne := exists_iterate_invariantDerivation_eq_zero (neg_ne_zero.2 two_ne_zero) hhf
  let op : WithConv (H →ₗ[k] k) →* Module.End k V :=
    { toFun := fun φ ↦ ((RightComodule.self k H).convAction φ).restrict
        fun _ hm ↦ hV.convAction_mem _ hm
      map_one' := by ext m; simp
      map_mul' := fun φ ψ ↦ by ext m; simp }
  let pe : k → (WithConv (H →ₐ[k] k))ˣ := fun s ↦ toUnits (toConv (expPoint e hene s))
  let pf : k → (WithConv (H →ₐ[k] k))ˣ := fun s ↦ toUnits (toConv (expPoint f hfne s))
  let ρ : (WithConv (H →ₐ[k] k))ˣ →* Module.End k V :=
    { toFun := fun g ↦ op (toConv g.val.ofConv.toLinearMap)
      map_one' := by simp [AlgHom.toLinearMap_convOne]
      map_mul' := fun g g' ↦ by simp [AlgHom.toLinearMap_convMul] }
  have hρinj : ∀ g g', ρ g = ρ g' → g = g' := fun g g' hgg' ↦ by
    have h1 : ρ (g * g'⁻¹) = 1 := by
      rw [map_mul, hgg', ← map_mul, mul_inv_cancel, map_one]
    refine mul_inv_eq_one.1 (Units.ext (ofConv_injective ?_))
    exact hfaith _ fun m hm ↦ congrArg Subtype.val (LinearMap.congr_fun h1 ⟨m, hm⟩)
  let E : Module.End k V := ((RightComodule.self k H).lieAction e).restrict
    fun _ hm ↦ hV.lieAction_mem e hm
  let F : Module.End k V := ((RightComodule.self k H).lieAction f).restrict
    fun _ hm ↦ hV.lieAction_mem f hm
  let K : Module.End k V := ((RightComodule.self k H).lieAction h).restrict
    fun _ hm ↦ hV.lieAction_mem h hm
  have hEn : IsNilpotent E := isNilpotent_restrict_of_lie_eq_smul hV two_ne_zero hhe
  have hFn : IsNilpotent F :=
    isNilpotent_restrict_of_lie_eq_smul hV (neg_ne_zero.2 two_ne_zero) hhf
  have hbr : ∀ {x y z : PointDerivation k H}, ⁅x, y⁆ = z → ∀ m : V,
      (RightComodule.self k H).lieAction x ((RightComodule.self k H).lieAction y m) -
        (RightComodule.self k H).lieAction y ((RightComodule.self k H).lieAction x m) =
        (RightComodule.self k H).lieAction z m := fun {x y z} hxy m ↦ by
    have e' := LinearMap.congr_fun (congrArg (RightComodule.self k H).lieAction hxy) (m : H)
    rw [LieHom.map_lie, Ring.lie_def] at e'
    simpa using e'
  have hEF : E * F - F * E = K := LinearMap.ext fun m ↦ Subtype.ext (hbr hef m)
  have hKE : K * E - E * K = (2 : ℚ) • E := LinearMap.ext fun m ↦ Subtype.ext <|
    (hbr hhe m).trans (by simp [E, hQ])
  have hKF : K * F - F * K = -((2 : ℚ) • F) := LinearMap.ext fun m ↦ Subtype.ext <|
    (hbr hhf m).trans (by simp [F, hQ])
  have hρe : ∀ s, ρ (pe s) = IsNilpotent.exp (s • E) := fun s ↦
    restrict_convAction_expPoint e hene hV hQ hEn s
  have hρf : ∀ s, ρ (pf s) = IsNilpotent.exp (s • F) := fun s ↦
    restrict_convAction_expPoint f hfne hV hQ hFn s
  -- additivity and the two conjugations
  have hadd : ∀ s t, pe (s + t) = pe s * pe t := fun s t ↦ hρinj _ _ <| by
    rw [map_mul, hρe, hρe, hρe, add_smul, IsNilpotent.exp_add_of_commute
      (((Commute.refl E).smul_left s).smul_right t) (hEn.smul s) (hEn.smul t)]
  have hfadd : ∀ s t, pf (s + t) = pf s * pf t := fun s t ↦ hρinj _ _ <| by
    rw [map_mul, hρf, hρf, hρf, add_smul, IsNilpotent.exp_add_of_commute
      (((Commute.refl F).smul_left s).smul_right t) (hFn.smul s) (hFn.smul t)]
  have hconj : ∀ a b : k, a * b = 1 → ∀ s,
      pe a * pf (-b) * pe a * pe (a * s) = pf (-(b * s)) * (pe a * pf (-b) * pe a) := by
    intro a b hab s
    refine hρinj _ _ ?_
    have hneg : ∀ (r : k) (T : Module.End k V), (-r) • T = -(r • T) := fun r T ↦ neg_smul r T
    simp only [map_mul, hρe, hρf, hneg]
    have hw := IsNilpotent.exp_triple_mul (hEn.smul a) (hFn.smul b) (H := K)
      (by rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b a, hab, one_smul, one_smul, hEF])
      (by rw [mul_smul_comm, smul_mul_assoc]
          exact (smul_sub a (K * E) (E * K)).symm.trans
            (by rw [hKE, hQ, hQ, smul_smul, smul_smul, mul_comm]))
      (by rw [mul_smul_comm, smul_mul_assoc]
          exact (smul_sub b (K * F) (F * K)).symm.trans
            (by rw [hKF, hQ, hQ]; module))
    rw [mul_comm a s, mul_comm b s]
    refine IsNilpotent.exp_mul_eq_mul_exp (hEn.smul _)
      (IsNilpotent.neg (R := Module.End k V) (hFn.smul (s * b))) ?_
    rw [mul_smul s a E, mul_smul s b F, mul_smul_comm, hw, ← smul_mul_assoc]
    exact congrArg (· * _) (smul_neg s _)
  -- the generated group is perfect
  let Γ : Subgroup (WithConv (H →ₐ[k] k))ˣ := Subgroup.closure (Set.range pe ∪ Set.range pf)
  let ge : k → Γ := fun s ↦ ⟨pe s, Subgroup.subset_closure (.inl ⟨s, rfl⟩)⟩
  let gf : k → Γ := fun s ↦ ⟨pf s, Subgroup.subset_closure (.inr ⟨s, rfl⟩)⟩
  have habel : ∀ a b : k, a * b = 1 → ∀ s,
      Abelianization.of (ge (a * s)) = Abelianization.of (gf (-(b * s))) := by
    intro a b hab s
    have e' : ge a * gf (-b) * ge a * ge (a * s) = gf (-(b * s)) * (ge a * gf (-b) * ge a) :=
      Subtype.ext (hconj a b hab s)
    have e'' := congrArg Abelianization.of e'
    simp only [map_mul] at e'' ⊢
    exact mul_left_cancel (e''.trans (mul_comm _ _))
  have h4 : ∀ u, Abelianization.of (gf (4 * u)) = Abelianization.of (gf u) := fun u ↦ by
    have h1 := habel 1 1 (one_mul 1) (-(4 * u))
    have h2 := habel 2 2⁻¹ (mul_inv_cancel₀ two_ne_zero) (-(2 * u))
    rw [show (2 : k) * -(2 * u) = 1 * -(4 * u) by ring,
      show -((2 : k)⁻¹ * -(2 * u)) = u by field_simp] at h2
    rw [← h2, h1]
    congr 2
    ring
  have hf1 : ∀ u, Abelianization.of (gf u) = 1 := fun u ↦ by
    have h3 : ∀ v, Abelianization.of (gf v) * Abelianization.of (gf v) *
        Abelianization.of (gf v) = 1 := fun v ↦ by
      have h := h4 v
      rw [show gf (4 * v) = gf v * gf v * gf v * gf v from Subtype.ext <| by
        simp only [gf, Subgroup.coe_mul, ← hfadd]; congr 1; ring] at h
      simp only [map_mul] at h
      exact mul_right_cancel (h.trans (one_mul _).symm)
    rw [show gf u = gf (u / 3) * gf (u / 3) * gf (u / 3) from Subtype.ext <| by
      simp only [gf, Subgroup.coe_mul, ← hfadd]; congr 1; ring]
    simp only [map_mul, h3]
  have he1 : ∀ u, Abelianization.of (ge u) = 1 := fun u ↦ by
    have := habel 1 1 (one_mul 1) u
    rwa [one_mul, hf1] at this
  have hperf : ∀ n, derivedSeries Γ n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [derivedSeries_succ, ih, eq_top_iff]
      refine (Subgroup.closure_closure_coe_preimage
        (k := Set.range pe ∪ Set.range pf)).ge.trans ((Subgroup.closure_le _).2 ?_)
      rintro ⟨g, hg⟩ hgg
      rcases hgg with ⟨s, hs⟩ | ⟨s, hs⟩
      · obtain rfl : g = pe s := hs.symm
        exact (QuotientGroup.eq_one_iff _).1 (he1 s)
      · obtain rfl : g = pf s := hs.symm
        exact (QuotientGroup.eq_one_iff _).1 (hf1 s)
  -- but it lies in the solvable group
  have hle : Γ ≤ Subgroup.closure {g : (WithConv (H →ₐ[k] k))ˣ |
      ∀ a ∈ J, g.val.ofConv a = 0} := Subgroup.closure_mono <| by
    rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact fun a ha ↦ expPoint_eq_zero_of_mem e hene he s ha
    · exact fun a ha ↦ expPoint_eq_zero_of_mem f hfne hf s ha
  have hΓ : Group.IsSolvable Γ := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  obtain ⟨n, hn⟩ := hΓ.solvable
  have htriv : ∀ s, pe s = 1 := fun s ↦ by
    have : ge s ∈ (⊥ : Subgroup Γ) := hn ▸ hperf n ▸ Subgroup.mem_top _
    exact congrArg Subtype.val (Subgroup.mem_bot.1 this)
  refine he0 (PointDerivation.ext fun a ↦ ?_)
  have hconst : expCurve e hene a = Polynomial.C (counit (R := k) a) := by
    refine Polynomial.funext fun s ↦ ?_
    have h1 := congrArg (fun g : (WithConv (H →ₐ[k] k))ˣ ↦ g.val.ofConv a) (htriv s)
    simp only [pe, val_toUnits_apply, Units.val_one, ofConv_toConv, expPoint_apply] at h1
    simpa using h1
  have h2 := coeff_expCurve e hene a 1
  rw [hconst, Polynomial.coeff_C] at h2
  simpa using h2.symm

end HopfAlgebra
