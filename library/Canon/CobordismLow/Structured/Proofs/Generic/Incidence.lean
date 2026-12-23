import Canon.Lemmas.CobordismLow.Generic.Hermite
import Canon.Lemmas.CobordismLow.Generic.NullProjection
import Canon.Other.Proofs.TQFT.Extended.Submanifold

/-!
# Generic positions of a submanifold with respect to the last coordinates

For a submanifold `X` of dimension `n` of `ℝ^N × ℝ^n` and a finite-dimensional space of smooth
perturbations with arbitrary values and derivatives at any `n + l + 2` points, the apices of cones
on a smooth family of at most `l` parameters all of whose points move `X` to thin position are
dense.  Thin means: the fibres of the projection to the times `ℝ^n` are totally disconnected, and
on every line in a direction `i` the values at which the times from `i` on are critical have empty
interior.  Both follow from the absence of `n + l + 2` incidences of prescribed rational levels,
an overdetermined system that the perturbations move independently.

## Main definitions

* `CobordismLow.IsThinImage`: thin position of a moved submanifold.

## Main results

* `CobordismLow.Incidence.dimH_critical_incidence_lt`: apices with an overdetermined system of
  critical points form a small set.
* `CobordismLow.exists_dense_isThinImage`: generic cones are thin.
-/

open Set Module
open scoped ContDiff Topology

namespace CobordismLow

variable {N n : ℕ}

/-- The image of `X` under `x ↦ x + f x` has totally disconnected fibres over the times, and on
each line in direction `i` the values at which the times from `i` on are critical on it have
empty interior. -/
structure IsThinImage (X : Set ((Fin N → ℝ) × (Fin n → ℝ)))
    (f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)) : Prop where
  isTotallyDisconnected : ∀ y : Fin n → ℝ,
    IsTotallyDisconnected
      {e : (Fin N → ℝ) × (Fin n → ℝ) | e ∈ (fun x => x + f x) '' X ∧ e.2 = y}
  interior_critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    interior ((fun x => (x + f x).2 i) ''
      {x : ((Fin N → ℝ) × (Fin n → ℝ)) | x ∈ X ∧ (∀ j, i < j → (x + f x).2 j = y j) ∧
      ∃ w : Fin n → ℝ, ¬ ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
        ∀ j, i ≤ j → (v + fderiv ℝ f x v).2 j = w j}) = ∅

namespace Incidence

variable {K : ℕ} {J : Type} [Fintype J]
  {ev : (Fin K → ℝ) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
  {X : Set ((Fin N → ℝ) × (Fin n → ℝ))}

/-- A linear direction of the parameter spans the partial derivative of a map affine in it. -/
theorem surjective_fderiv_inl {P Z W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Φ : P × Z → W} {p : P} {z : Z} (hΦ : DifferentiableAt ℝ Φ (p, z))
    (L : P →ₗ[ℝ] W) (h : ∀ q, Φ (q, z) = Φ (0, z) + L q) (hL : Function.Surjective L) :
    Function.Surjective ((fderiv ℝ Φ (p, z)).comp (ContinuousLinearMap.inl ℝ P Z)) := by
  have h₁ : HasFDerivAt (fun q => Φ (q, z))
      ((fderiv ℝ Φ (p, z)).comp (ContinuousLinearMap.inl ℝ P Z)) p :=
    hΦ.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const z p))
  have h₂ : HasFDerivAt (fun q => Φ (q, z)) (LinearMap.toContinuousLinearMap L) p := by
    rw [funext h]
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.const_add _
  rw [h₁.unique h₂]
  exact hL

/-- Parameters with solutions of countably many overdetermined systems form a set of smaller
dimension. -/
theorem dimH_exceptional_lt {ι : Type*} [Countable ι] (hK : 0 < K) {Z W : ι → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, FiniteDimensional ℝ (Z i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    (Φ : ∀ i, (Fin K → ℝ) × Z i → W i) (U : ∀ i, Set ((Fin K → ℝ) × Z i))
    (hdim : ∀ i, finrank ℝ (Z i) < finrank ℝ (W i))
    (hΦ : ∀ i, ∀ x ∈ U i, Φ i x = 0 → ContDiffAt ℝ 1 (Φ i) x ∧ Function.Surjective
      ((fderiv ℝ (Φ i) x).comp (ContinuousLinearMap.inl ℝ (Fin K → ℝ) (Z i))))
    {B : Set (Fin K → ℝ)} (hB : ∀ p ∈ B, ∃ i z, (p, z) ∈ U i ∧ Φ i (p, z) = 0) :
    dimH B < K := by
  refine (dimH_mono (t := ⋃ i, Prod.fst '' {x ∈ U i | Φ i x = 0}) fun p hp => ?_).trans_lt ?_
  · obtain ⟨i, z, hz, h⟩ := hB p hp
    exact mem_iUnion.2 ⟨i, (p, z), ⟨hz, h⟩, rfl⟩
  refine lt_of_le_of_lt ?_ (show ((K - 1 : ℕ) : ENNReal) < K by
    exact_mod_cast Nat.sub_lt hK one_pos)
  rw [dimH_iUnion]
  refine iSup_le fun i => (dimH_fst_zeros_le fun x hx => ⟨hx.2, hΦ i x hx.1 hx.2⟩).trans ?_
  have := hdim i
  rw [finrank_fin_fun]
  norm_cast
  omega

/-- An interval of reals contains `M` distinct rationals. -/
theorem exists_injective_rat_Ioo (M : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ r : {r : Fin M → ℚ // Function.Injective r}, ∀ k, (r.1 k : ℝ) ∈ Ioo a b := by
  obtain ⟨q₀, h₀, h₀'⟩ := exists_rat_btwn hab
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn h₀'
  have hq : (0 : ℚ) < q₁ - q₀ := sub_pos.2 (by exact_mod_cast h₁)
  refine ⟨⟨fun k => q₀ + (q₁ - q₀) * ((k : ℕ) / M), fun k k' e => ?_⟩, fun k => ?_⟩
  · have hM : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    simp only [add_right_inj, mul_eq_mul_left_iff, hq.ne', or_false,
      div_left_inj' hM, Nat.cast_inj] at e
    exact Fin.ext e
  · have hk : ((k : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.2 k.pos)).2 (by exact_mod_cast k.2.le)⟩
    have hq' : (0 : ℝ) ≤ q₁ - q₀ := sub_nonneg.2 h₁.le
    push_cast at hk ⊢
    constructor <;> nlinarith [hk.1, hk.2]

omit [Fintype J] in
/-- If the times from `i` on of the moved tangent vectors of a chart do not span, a functional on
them, normalised at one of the times, kills them. -/
theorem exists_normalised_functional {i : Fin n} {c : Canon.SubmanifoldChart n X} {v : Fin n → ℝ}
    (hv : v ∈ c.domain) {f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : ∃ w : Fin n → ℝ, ¬ ∃ u ∈ Submodule.span ℝ (tangentConeAt ℝ X (c.param v)),
      ∀ j, i ≤ j → (u + fderiv ℝ f (c.param v) u).2 j = w j) :
    ∃ k : {k : Fin n // i ≤ k}, ∃ lam : {j : Fin n // i ≤ j} → ℝ, lam k = 1 ∧
      ∀ m : Fin n → ℝ, ∑ j, lam j * (fderiv ℝ c.param v m +
        fderiv ℝ f (c.param v) (fderiv ℝ c.param v m)).2 j.1 = 0 := by
  obtain ⟨w', hw'⟩ := h
  let T : (Fin n → ℝ) →ₗ[ℝ] {j : Fin n // i ≤ j} → ℝ := LinearMap.pi fun j =>
    (LinearMap.proj j.1).comp ((LinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)).comp
      ((LinearMap.id + (fderiv ℝ f (c.param v) :
          ((Fin N → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)))).comp
        (fderiv ℝ c.param v : (Fin n → ℝ) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)))))
  have hT : LinearMap.range T < ⊤ := lt_top_iff_ne_top.2 fun htop => hw' (by
    obtain ⟨m, hm⟩ := LinearMap.range_eq_top.1 htop fun j => w' j.1
    refine ⟨fderiv ℝ c.param v m, Submodule.subset_span ?_,
      fun j hj => congrFun hm ⟨j, hj⟩⟩
    have hd := (c.differentiableAt_param hv).hasFDerivAt
    have hm0 : m ∈ tangentConeAt ℝ c.domain v := by
      rw [tangentConeAt_congr (t := univ) (by
        rw [nhdsWithin_univ, nhdsWithin_eq_nhds.2 (c.isOpen_domain.mem_nhds hv)]),
        tangentConeAt_univ]
      trivial
    exact tangentConeAt_mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact (c.param_mem q hq).1)
      (hd.hasFDerivWithinAt.mapsTo_tangent_cone hm0))
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hT
  let lam₀ : {j : Fin n // i ≤ j} → ℝ := fun j => φ (Pi.single j 1)
  have hsum : ∀ q, φ q = ∑ j, q j * lam₀ j := fun q => by
    conv_lhs => rw [pi_eq_sum_univ' q]
    simp [lam₀]
  obtain ⟨k, hk⟩ : ∃ k, lam₀ k ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ0 (LinearMap.ext fun q => by simp [hsum, h])
  refine ⟨k, fun j => lam₀ j / lam₀ k, div_self hk, fun m => ?_⟩
  have h0 : φ (T m) = 0 := LinearMap.mem_ker.1 (hφ (LinearMap.mem_range_self T m))
  rw [hsum] at h0
  calc ∑ j : {j : Fin n // i ≤ j}, lam₀ j / lam₀ k * (fderiv ℝ c.param v m +
        fderiv ℝ f (c.param v) (fderiv ℝ c.param v m)).2 j.1
      = (∑ j, T m j * lam₀ j) / lam₀ k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by simp [T]; ring
    _ = 0 := by rw [h0, zero_div]

/-- The unknowns of a system of `L` critical points on one line: the line, a point of a cone, and
for each critical point its chart coordinates and a normalised functional on the times. -/
abbrev CriticalUnknowns (J : Type) {L : ℕ} (i : Fin n) (k : Fin L → {k : Fin n // i ≤ k}) : Type :=
  (Fin n → ℝ) × ((J → ℝ) × ℝ) ×
    ((a : Fin L) → (Fin n → ℝ) × ({j : {j : Fin n // i ≤ j} // j ≠ k a} → ℝ))

variable (ev) in
/-- The derivative of the map moved by a parameter, at a point and on a vector. -/
noncomputable def moveDeriv (b : Fin K → ℝ) (x v : (Fin N → ℝ) × (Fin n → ℝ)) :
    (Fin N → ℝ) × (Fin n → ℝ) :=
  v + fderiv ℝ (ev b) x v

variable {g : (J → ℝ) → Fin K → ℝ}

/-- The functional on the times from `i` on with value `1` at `k` and the other values `l`. -/
def normalisedAt {i : Fin n} (k : {k : Fin n // i ≤ k})
    (l : {j : {j : Fin n // i ≤ j} // j ≠ k} → ℝ) : {j : Fin n // i ≤ j} → ℝ :=
  fun j => if h : j = k then 1 else l ⟨j, h⟩

variable {L : ℕ} {i : Fin n} {k : Fin L → {k : Fin n // i ≤ k}}

variable (ev g) in
/-- The system saying that `L` chart points, moved by a point of the cone over `g`, lie on one
line in direction `i` at the levels `r`, and that the given functionals on the times from `i` on
kill their moved tangent vectors. -/
noncomputable def criticalSystem (c : Fin L → Canon.SubmanifoldChart n X) (r : Fin L → ℚ)
    (i : Fin n) (k : Fin L → {k : Fin n // i ≤ k})
    (q : (Fin K → ℝ) × CriticalUnknowns J i k) :
    Fin L → ({j : Fin n // i ≤ j} → ℝ) × (Fin n → ℝ) := fun a =>
  (fun j => ((c a).param (q.2.2.2 a).1 +
      ev (q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1) ((c a).param (q.2.2.2 a).1)).2 j.1 -
      if j.1 = i then (r a : ℝ) else q.2.1 j.1,
    fun m => ∑ j, normalisedAt (k a) (q.2.2.2 a).2 j *
      (moveDeriv ev (q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1) ((c a).param (q.2.2.2 a).1)
        (fderiv ℝ (c a).param (q.2.2.2 a).1 (Pi.single m 1))).2 j.1)

/-- A system of at least `n + l + 2` critical points on one line, in `l` parameters, has more
equations than unknowns. -/
theorem finrank_criticalUnknowns_lt (hL : n + Fintype.card J + 2 ≤ L) (i : Fin n)
    (k : Fin L → {k : Fin n // i ≤ k}) :
    finrank ℝ (CriticalUnknowns J i k) <
      finrank ℝ (Fin L → ({j : Fin n // i ≤ j} → ℝ) × (Fin n → ℝ)) := by
  have hcard : ∀ a, Fintype.card {j : {j : Fin n // i ≤ j} // j ≠ k a} =
      Fintype.card {j : Fin n // i ≤ j} - 1 := fun a => by
    rw [show Fintype.card {j : {j : Fin n // i ≤ j} // j ≠ k a} =
      Fintype.card {j : {j : Fin n // i ≤ j} // ¬ j = k a} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card {j : Fin n // i ≤ j} = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨⟨i, le_rfl⟩⟩).ne'
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hcard, hq,
    Nat.add_sub_cancel, mul_add]
  omega

omit [Fintype J] in
/-- The points of a solution of the critical system at distinct levels are distinct. -/
theorem injective_of_criticalSystem_eq_zero {c : Fin L → Canon.SubmanifoldChart n X}
    {r : Fin L → ℚ} (hr : Function.Injective r) {q : (Fin K → ℝ) × CriticalUnknowns J i k}
    (h : criticalSystem ev g c r i k q = 0) :
    Function.Injective fun a => (c a).param (q.2.2.2 a).1 := fun a a' e => by
  have e : (c a).param (q.2.2.2 a).1 = (c a').param (q.2.2.2 a').1 := e
  have ha := congrFun (congrArg Prod.fst (congrFun h a)) ⟨i, le_rfl⟩
  have ha' := congrFun (congrArg Prod.fst (congrFun h a')) ⟨i, le_rfl⟩
  simp only [criticalSystem, if_true, Pi.zero_apply, Prod.fst_zero, sub_eq_zero] at ha ha'
  rw [e, ha'] at ha
  exact (hr (Rat.cast_injective ha)).symm

omit [Fintype J] in
/-- Critical points on one line at the levels `r`, with functionals normalised at `k` killing
their moved tangent vectors, solve the critical system. -/
theorem criticalSystem_eq_zero {c : Fin L → Canon.SubmanifoldChart n X} {r : Fin L → ℚ}
    {p : Fin K → ℝ} {y : Fin n → ℝ} {w : J → ℝ} {θ : ℝ} {v : Fin L → Fin n → ℝ}
    {lam : Fin L → {j : Fin n // i ≤ j} → ℝ} (hlam : ∀ a, lam a (k a) = 1)
    (hi : ∀ a, ((c a).param (v a) + ev (θ • p + (1 - θ) • g w) ((c a).param (v a))).2 i = (r a : ℝ))
    (hy : ∀ a j, i < j →
      ((c a).param (v a) + ev (θ • p + (1 - θ) • g w) ((c a).param (v a))).2 j = y j)
    (hd : ∀ a, ∀ u : Fin n → ℝ, ∑ j, lam a j * (moveDeriv ev (θ • p + (1 - θ) • g w)
      ((c a).param (v a)) (fderiv ℝ (c a).param (v a) u)).2 j.1 = 0) :
    criticalSystem ev g c r i k (p, y, (w, θ), fun a => (v a, fun j => lam a j.1)) = 0 := by
  refine funext fun a => Prod.ext (funext fun j => ?_) (funext fun m => ?_)
  · simp only [criticalSystem, Pi.zero_apply, Prod.fst_zero, sub_eq_zero]
    split_ifs with hj
    · rw [hj]; exact hi a
    · exact hy a j.1 (lt_of_le_of_ne j.2 (Ne.symm hj))
  · simp only [criticalSystem, Pi.zero_apply, Prod.snd_zero]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hd a (Pi.single m 1))
    simp only [normalisedAt]
    split_ifs with hj
    · rw [hj, hlam a]
    · rfl

variable (hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2)
include hev

/-- Each perturbation is differentiable. -/
theorem differentiableAt_ev (b : Fin K → ℝ) (x : (Fin N → ℝ) × (Fin n → ℝ)) :
    DifferentiableAt ℝ (ev b) x :=
  ((hev.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt

/-- The derivative of the perturbation is linear in the parameter. -/
theorem fderiv_ev_add_smul (b b' : Fin K → ℝ) (θ θ' : ℝ) (x : ((Fin N → ℝ) × (Fin n → ℝ))) :
    fderiv ℝ (θ • ev b + θ' • ev b') x = θ • fderiv ℝ (ev b) x + θ' • fderiv ℝ (ev b') x := by
  rw [fderiv_add ((differentiableAt_ev hev b x).const_smul θ)
    ((differentiableAt_ev hev b' x).const_smul θ'),
    fderiv_const_smul (differentiableAt_ev hev b x),
    fderiv_const_smul (differentiableAt_ev hev b' x)]

/-- At a point of a chart the moved point is `C¹` in the parameter and the unknowns. -/
theorem contDiffAt_move {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Z → Fin K → ℝ}
    {x : Z → (Fin N → ℝ) × (Fin n → ℝ)} {z : Z} (hb : ContDiffAt ℝ 1 b z)
    (hx : ContDiffAt ℝ 1 x z) :
    ContDiffAt ℝ 1 (fun z => x z + ev (b z) (x z)) z :=
  hx.add (((hev.of_le (by simp)).contDiffAt).comp z (hb.prodMk hx))

/-- At a point the moved derivative is `C¹` in the parameter and the unknowns. -/
theorem contDiffAt_moveDeriv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : Z → Fin K → ℝ} {x v : Z → ((Fin N → ℝ) × (Fin n → ℝ))} {z : Z} (hb : ContDiffAt ℝ 1 b z)
    (hx : ContDiffAt ℝ 1 x z) (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun z => moveDeriv ev (b z) (x z) (v z)) z := by
  have h : ContDiff ℝ 1 fun q : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) =>
      fderiv ℝ (ev q.1) q.2 :=
    ContDiff.fderiv (f := fun q : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev q.1) (n := 1)
      (m := ∞)
      (hev.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (WithTop.coe_le_coe.2 le_top)
  exact hv.add ((h.contDiffAt.comp z (hb.prodMk hx)).clm_apply hv)

/-- The critical system is `C¹` at unknowns in the domains of the charts. -/
theorem contDiffAt_criticalSystem (hg : ContDiff ℝ 1 g)
    {c : Fin L → Canon.SubmanifoldChart n X} {r : Fin L → ℚ}
    {q₀ : (Fin K → ℝ) × CriticalUnknowns J i k} (hv : ∀ a, (q₀.2.2.2 a).1 ∈ (c a).domain) :
    ContDiffAt ℝ 1 (criticalSystem ev g c r i k) q₀ := by
  have hd : ∀ a, ContDiffAt ℝ ∞ (c a).param (q₀.2.2.2 a).1 := fun a =>
    (c a).contDiffOn_param.contDiffAt ((c a).isOpen_domain.mem_nhds (hv a))
  have hva : ∀ a, ContDiffAt ℝ 1
      (fun q : (Fin K → ℝ) × CriticalUnknowns J i k => q.2.2.2 a) q₀ := fun a =>
    contDiffAt_pi.1 (by fun_prop : ContDiffAt ℝ 1
      (fun q : (Fin K → ℝ) × CriticalUnknowns J i k => q.2.2.2) q₀) a
  have hx : ∀ a, ContDiffAt ℝ 1
      (fun q : (Fin K → ℝ) × CriticalUnknowns J i k => (c a).param (q.2.2.2 a).1) q₀ := fun a =>
    ContDiffAt.comp (g := (c a).param) _ ((hd a).of_le (by simp)) (hva a).fst
  have hdψ : ∀ a (m : Fin n), ContDiffAt ℝ 1 (fun q : (Fin K → ℝ) × CriticalUnknowns J i k =>
      fderiv ℝ (c a).param (q.2.2.2 a).1 (Pi.single m 1)) q₀ := fun a m => by
    have h : ContDiffAt ℝ 1 (fderiv ℝ (c a).param) (q₀.2.2.2 a).1 :=
      (hd a).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    exact (h.comp q₀ (f := fun q : (Fin K → ℝ) × CriticalUnknowns J i k => (q.2.2.2 a).1)
      (hva a).fst).clm_apply contDiffAt_const
  have hb : ContDiffAt ℝ 1 (fun q : (Fin K → ℝ) × CriticalUnknowns J i k =>
      q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1) q₀ := ContDiff.contDiffAt (by fun_prop)
  refine contDiffAt_pi.2 fun a =>
    (contDiffAt_pi.2 fun j => ?_).prodMk (contDiffAt_pi.2 fun m => ?_)
  · refine ((contDiff_apply ℝ ℝ j.1).contDiffAt.comp _
      (contDiffAt_move hev hb (hx a)).snd).sub ?_
    by_cases h : j.1 = i
    · simp only [h, if_true]; fun_prop
    · simp only [h, if_false]; fun_prop
  · refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ ((contDiff_apply ℝ ℝ j.1).contDiffAt.comp
      _ (contDiffAt_moveDeriv hev hb (hx a) (hdψ a m)).snd)
    by_cases h : j = k a
    · simp only [normalisedAt, h, dite_true]; fun_prop
    · simp only [normalisedAt, h, dite_false]
      exact contDiffAt_pi.1 (hva a).snd ⟨j, h⟩

/-- When the perturbations have arbitrary values and derivatives at the points of a tuple of
unknowns off the base of the cone, the apex moves the critical system in every direction. -/
theorem surjective_fderiv_criticalSystem (hg : ContDiff ℝ 1 g)
    {c : Fin L → Canon.SubmanifoldChart n X} {r : Fin L → ℚ} {p : Fin K → ℝ} {y : Fin n → ℝ}
    {w : J → ℝ} {θ : ℝ}
    {v : (a : Fin L) → (Fin n → ℝ) × ({j : {j : Fin n // i ≤ j} // j ≠ k a} → ℝ)}
    (hθ : θ ≠ 0) (hv : ∀ a, (v a).1 ∈ (c a).domain)
    (hjets : ∀ (u : Fin L → (Fin N → ℝ) × (Fin n → ℝ))
      (T : Fin L → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ))),
      ∃ δ, ∀ a, ev δ ((c a).param (v a).1) = u a ∧
        HasFDerivAt (ev δ) (T a) ((c a).param (v a).1)) :
    Function.Surjective ((fderiv ℝ (criticalSystem ev g c r i k) (p, y, (w, θ), v)).comp
      (ContinuousLinearMap.inl ℝ (Fin K → ℝ) (CriticalUnknowns J i k))) := by
  classical
  -- the linear dependence on the apex
  let D : (Fin K → ℝ) →ₗ[ℝ] Fin L → ({j : Fin n // i ≤ j} → ℝ) × (Fin n → ℝ) :=
    { toFun := fun δ a => θ • ((fun j => (ev δ ((c a).param (v a).1)).2 j.1),
        fun m => ∑ j, normalisedAt (k a) (v a).2 j * (fderiv ℝ (ev δ) ((c a).param (v a).1)
          (fderiv ℝ (c a).param (v a).1 (Pi.single m 1))).2 j.1)
      map_add' := fun δ δ' => by
        funext a
        have h := fderiv_ev_add_smul hev δ δ' 1 1 ((c a).param (v a).1)
        simp only [one_smul] at h
        ext <;> simp [h, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s δ => by
        funext a
        have h : fderiv ℝ (s • ev δ) ((c a).param (v a).1) =
            s • fderiv ℝ (ev δ) ((c a).param (v a).1) :=
          fderiv_const_smul (differentiableAt_ev hev δ _) s
        ext <;> simp [h, map_smul, Finset.mul_sum, mul_left_comm] }
  refine surjective_fderiv_inl
    ((contDiffAt_criticalSystem hev hg hv).differentiableAt one_ne_zero) D (fun δ => ?_) fun t => ?_
  · funext a
    refine Prod.ext (funext fun j => ?_) (funext fun m => ?_)
    · simp [criticalSystem, D, map_add, map_smul]
      ring
    · have h := fderiv_ev_add_smul hev δ (g w) θ (1 - θ) ((c a).param (v a).1)
      have h' := fderiv_const_smul (differentiableAt_ev hev (g w) ((c a).param (v a).1)) (1 - θ)
      simp [criticalSystem, D, moveDeriv, h, h', Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  · let T : Fin L → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) := fun a =>
      LinearMap.toContinuousLinearMap
      ((LinearMap.inr ℝ (Fin N → ℝ) (Fin n → ℝ)).comp
        ((LinearMap.single ℝ (fun _ => ℝ) (k a).1).comp
        ((θ⁻¹ • Fintype.linearCombination ℝ (t a).2).comp
          (fderiv ℝ (c a).coord ((c a).param (v a).1) :
            ((Fin N → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Fin n → ℝ))))
    obtain ⟨δ, hδ⟩ := hjets
      (fun a => (0, θ⁻¹ • fun j => if h : i ≤ j then (t a).1 ⟨j, h⟩ else 0)) T
    refine ⟨δ, funext fun a => Prod.ext (funext fun j => ?_) (funext fun m => ?_)⟩
    · simp [D, (hδ a).1, j.2, mul_inv_cancel_left₀ hθ]
    · have hR := (c a).fderiv_coord_param (hv a) (Pi.single m 1)
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        (hδ a).2.fderiv, T, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.inr_apply, LinearMap.smul_apply,
        LinearMap.coe_single, hR]
      rw [Finset.sum_eq_single (k a) (fun j _ hj => by
        rw [Pi.single_eq_of_ne (fun h => hj (Subtype.ext h)), mul_zero]) (by simp)]
      simp [normalisedAt, Fintype.linearCombination_apply_single, mul_inv_cancel_left₀ hθ]

variable (hL : n + Fintype.card J + 2 ≤ L) (hK : 0 < K)
  (hjets : ∀ x : Fin L → ((Fin N → ℝ) × (Fin n → ℝ)), Function.Injective x →
    ∀ (v : Fin L → (Fin N → ℝ) × (Fin n → ℝ))
      (T : Fin L → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ))),
      ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a))
  (hg : ContDiff ℝ 1 g)
include hL hK hjets hg

/-- Apices of cones some point of which has `L` points in one fibre at prescribed values of a
coordinate form a small set. -/
theorem dimH_fibre_incidence_lt {ι : Type} [Countable ι] (c : ι → Canon.SubmanifoldChart n X) :
    dimH {p : Fin K → ℝ | ∃ (f : Fin N) (κ : Fin L → ι)
      (r : {r : Fin L → ℚ // Function.Injective r}) (y : Fin n → ℝ)
      (w : J → ℝ) (θ : ℝ) (v : Fin L → Fin n → ℝ),
      θ ≠ 0 ∧ (∀ a, v a ∈ (c (κ a)).domain) ∧
      ∀ a, ((c (κ a)).param (v a) + ev (θ • p + (1 - θ) • g w) ((c (κ a)).param (v a))).2 = y ∧
        ((c (κ a)).param (v a) + ev (θ • p + (1 - θ) • g w) ((c (κ a)).param (v a))).1 f =
          (r.1 a : ℝ)} < K := by
  let Idx := Fin N × (Fin L → ι) × {r : Fin L → ℚ // Function.Injective r}
  let e : Idx → (Fin K → ℝ) × (Fin n → ℝ) × ((J → ℝ) × ℝ) × (Fin L → Fin n → ℝ) →
      Fin L → ((Fin N → ℝ) × (Fin n → ℝ)) := fun i q a =>
    (c (i.2.1 a)).param (q.2.2.2 a) + ev (q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1)
      ((c (i.2.1 a)).param (q.2.2.2 a))
  let Φ : Idx → (Fin K → ℝ) × (Fin n → ℝ) × ((J → ℝ) × ℝ) × (Fin L → Fin n → ℝ) →
      Fin L → (Fin n → ℝ) × ℝ := fun i q a =>
    ((e i q a).2 - q.2.1, (e i q a).1 i.1 - (i.2.2.1 a : ℝ))
  let U : Idx → Set ((Fin K → ℝ) × (Fin n → ℝ) × ((J → ℝ) × ℝ) × (Fin L → Fin n → ℝ)) := fun i =>
    {q | q.2.2.1.2 ≠ 0 ∧ ∀ a, q.2.2.2 a ∈ (c (i.2.1 a)).domain}
  have hdim : finrank ℝ ((Fin n → ℝ) × ((J → ℝ) × ℝ) × (Fin L → Fin n → ℝ)) <
      finrank ℝ (Fin L → (Fin n → ℝ) × ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_add]
    omega
  refine dimH_exceptional_lt hK Φ U (fun _ => hdim) ?_ ?_
  · rintro i ⟨p, y, ⟨w, θ⟩, v⟩ ⟨hθ, hv⟩ h0
    have hx : ∀ a, ContDiffAt ℝ 1 (fun q : (Fin K → ℝ) × (Fin n → ℝ) × ((J → ℝ) × ℝ) ×
        (Fin L → Fin n → ℝ) =>
        (c (i.2.1 a)).param (q.2.2.2 a)) (p, y, (w, θ), v) := fun a => by
      refine ContDiffAt.comp (g := (c (i.2.1 a)).param) _ ?_ (by fun_prop)
      exact ((c (i.2.1 a)).contDiffOn_param.contDiffAt
        ((c (i.2.1 a)).isOpen_domain.mem_nhds (hv a))).of_le (by simp)
    have hb : ContDiffAt ℝ 1 (fun q : (Fin K → ℝ) × (Fin n → ℝ) × ((J → ℝ) × ℝ) ×
        (Fin L → Fin n → ℝ) =>
        q.2.2.1.2 • q.1 + (1 - q.2.2.1.2) • g q.2.2.1.1) (p, y, (w, θ), v) :=
      ContDiff.contDiffAt (by fun_prop)
    have hΦ : ContDiffAt ℝ 1 (Φ i) (p, y, (w, θ), v) := contDiffAt_pi.2 fun a => by
      have h := contDiffAt_move hev hb (hx a)
      exact (h.snd.sub (by fun_prop)).prodMk
        (((contDiff_apply ℝ ℝ i.1).contDiffAt.comp _ h.fst).sub contDiffAt_const)
    refine ⟨hΦ, surjective_fderiv_inl (hΦ.differentiableAt one_ne_zero)
      (LinearMap.pi fun a => θ • (LinearMap.prod
        ((LinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)).comp
          ((LinearMap.proj ((c (i.2.1 a)).param (v a))).comp ev))
        ((LinearMap.proj i.1).comp ((LinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ)).comp
          ((LinearMap.proj ((c (i.2.1 a)).param (v a))).comp ev))))) (fun q => ?_) fun t => ?_⟩
    · funext a
      refine Prod.ext ?_ ?_
      · simp [Φ, e, map_add, map_smul]
        abel
      · simp [Φ, e, map_add, map_smul]
        ring
    · have hinj : Function.Injective fun a => (c (i.2.1 a)).param (v a) := fun a b hab => by
        have hab : (c (i.2.1 a)).param (v a) = (c (i.2.1 b)).param (v b) := hab
        have ha := congrArg Prod.snd (congrFun h0 a)
        have hb := congrArg Prod.snd (congrFun h0 b)
        simp only [Φ, e, Pi.zero_apply, Prod.snd_zero, sub_eq_zero] at ha hb
        rw [hab, hb] at ha
        exact (i.2.2.2 (Rat.cast_injective ha)).symm
      classical
      obtain ⟨δ, hδ⟩ := hjets _ hinj
        (fun a => θ⁻¹ • (Pi.single i.1 (t a).2, (t a).1)) fun _ => 0
      refine ⟨δ, funext fun a => ?_⟩
      simp [(hδ a).1, smul_smul, mul_inv_cancel₀ hθ, mul_inv_cancel_left₀ hθ]
  · rintro p ⟨f, κ, r, y, w, θ, v, hθ, hv, h⟩
    refine ⟨(f, κ, r), (y, (w, θ), v), ⟨hθ, hv⟩, funext fun a => ?_⟩
    simp only [Φ, e, (h a).1, (h a).2, sub_self, Pi.zero_apply]
    rfl

/-- Apices of cones some point of which has `L` critical points on one line at prescribed levels
form a small set. -/
theorem dimH_critical_incidence_lt {ι : Type} [Countable ι]
    (c : ι → Canon.SubmanifoldChart n X) :
    dimH {p : Fin K → ℝ | ∃ (i : Fin n) (k : Fin L → {k : Fin n // i ≤ k}) (κ : Fin L → ι)
      (r : {r : Fin L → ℚ // Function.Injective r}) (y : Fin n → ℝ)
      (w : J → ℝ) (θ : ℝ) (v : Fin L → Fin n → ℝ)
      (lam : Fin L → {j : Fin n // i ≤ j} → ℝ),
      θ ≠ 0 ∧ (∀ a, v a ∈ (c (κ a)).domain) ∧ (∀ a, lam a (k a) = 1) ∧
      ∀ a, ((c (κ a)).param (v a) +
          ev (θ • p + (1 - θ) • g w) ((c (κ a)).param (v a))).2 i = (r.1 a : ℝ) ∧
        (∀ j, i < j → ((c (κ a)).param (v a) +
          ev (θ • p + (1 - θ) • g w) ((c (κ a)).param (v a))).2 j = y j) ∧
        ∀ u : Fin n → ℝ, ∑ j, lam a j * (moveDeriv ev (θ • p + (1 - θ) • g w)
          ((c (κ a)).param (v a)) (fderiv ℝ (c (κ a)).param (v a) u)).2 j.1 = 0} < K := by
  let Idx := (i : Fin n) × (Fin L → {k : Fin n // i ≤ k}) × (Fin L → ι) ×
    {r : Fin L → ℚ // Function.Injective r}
  refine dimH_exceptional_lt hK
    (fun s : Idx => criticalSystem ev g (fun a => c (s.2.2.1 a)) s.2.2.2.1 s.1 s.2.1)
    (fun s => {q | q.2.2.1.2 ≠ 0 ∧ ∀ a, (q.2.2.2 a).1 ∈ (c (s.2.2.1 a)).domain})
    (fun s => finrank_criticalUnknowns_lt hL s.1 s.2.1) ?_ ?_
  · rintro s ⟨p, y, ⟨w, θ⟩, v⟩ ⟨hθ, hv⟩ h0
    exact ⟨contDiffAt_criticalSystem hev hg hv, surjective_fderiv_criticalSystem hev hg hθ hv
      fun u T => hjets _ (injective_of_criticalSystem_eq_zero s.2.2.2.2 h0) u T⟩
  · rintro p ⟨i, k, κ, r, y, w, θ, v, lam, hθ, hv, hlam, h⟩
    exact ⟨⟨i, k, κ, r⟩, (y, (w, θ), fun a => (v a, fun j => lam a j.1)), ⟨hθ, hv⟩,
      criticalSystem_eq_zero hlam (fun a => (h a).1) (fun a => (h a).2.1) fun a => (h a).2.2⟩

end Incidence

/-- **Generic cones are thin.** There is a finite-dimensional space of smooth perturbations such
that for every submanifold of dimension `n` and every smooth family of at most `l` parameters the
apices of the cones on it all of whose points move the submanifold to thin position are dense. -/
theorem exists_dense_isThinImage (N n l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) → ((Fin N → ℝ) × (Fin n → ℝ))),
      ContDiff ℝ ∞ (fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2) ∧
      ∀ X : Set ((Fin N → ℝ) × (Fin n → ℝ)), Canon.IsSubmanifold n X → ∀ (J : Type) [Fintype J],
        Fintype.card J ≤ l → ∀ g : (J → ℝ) → Fin K → ℝ, ContDiff ℝ 1 g →
          Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
            IsThinImage X (ev (θ • p + (1 - θ) • g w))} := by
  obtain ⟨K₀, ev₀, hev₀, hjets₀⟩ :=
    exists_finite_jets_surjective ((Fin N → ℝ) × (Fin n → ℝ)) ((Fin N → ℝ) × (Fin n → ℝ))
      (n + l + 2)
  let π : (Fin (K₀ + 1) → ℝ) →ₗ[ℝ] Fin K₀ → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
  have hev : ContDiff ℝ ∞ fun z : (Fin (K₀ + 1) → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) =>
      ev₀.comp π z.1 z.2 :=
    hev₀.comp (f := fun z : (Fin (K₀ + 1) → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => (π z.1, z.2))
      (((LinearMap.toContinuousLinearMap π).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨K₀ + 1, ev₀.comp π, hev, fun X hX J _ hJ g hg => ?_⟩
  have hjets : ∀ x : Fin (n + l + 2) → ((Fin N → ℝ) × (Fin n → ℝ)), Function.Injective x →
      ∀ (v : Fin (n + l + 2) → (Fin N → ℝ) × (Fin n → ℝ))
        (T : Fin (n + l + 2) → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ))),
      ∃ p, ∀ a, ev₀.comp π p (x a) = v a ∧ HasFDerivAt (ev₀.comp π p) (T a) (x a) :=
    fun x hx v T => by
      obtain ⟨p, hp⟩ := hjets₀ x hx v T
      have e : π (Fin.snoc p 0) = p := funext fun j => by simp [π, LinearMap.funLeft]
      exact ⟨Fin.snoc p 0, fun a => by rw [LinearMap.comp_apply, e]; exact hp a⟩
  choose c hc using hX
  obtain ⟨u, hu, hucover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (c x.1 x.2).source) fun x => (c x.1 x.2).isOpen_source
  have : Countable u := hu.to_subtype
  let C : u → Canon.SubmanifoldChart n X := fun x => c x.1.1 x.1.2
  have hcov : ∀ x ∈ X, ∃ (ι : u) (v : Fin n → ℝ), v ∈ (C ι).domain ∧ (C ι).param v = x := by
    intro x hx
    have : x ∈ ⋃ i ∈ u, (c i.1 i.2).source := hucover ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hc x hx⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
    exact ⟨⟨i, hi⟩, _, (C ⟨i, hi⟩).coord_mem x hxi, (C ⟨i, hi⟩).param_coord x ⟨hx, hxi⟩⟩
  have hL : n + Fintype.card J + 2 ≤ n + l + 2 := by omega
  have hbad := max_lt
    (Incidence.dimH_fibre_incidence_lt hev hL K₀.succ_pos hjets hg C)
    (Incidence.dimH_critical_incidence_lt hev hL K₀.succ_pos hjets hg C)
  rw [← dimH_union] at hbad
  refine (dense_compl_of_dimH_lt_finrank (hbad.trans_eq ?_)).mono fun p hp w θ hθ => ?_
  · simp
  rw [mem_compl_iff, mem_union, not_or] at hp
  obtain ⟨hfib, hcrit⟩ := hp
  set f := ev₀.comp π (θ • p + (1 - θ) • g w) with hf
  refine ⟨fun y t ht htc a ha b hb => ?_, fun i y => ?_⟩
  · -- two points of one preconnected set in a fibre differ in some coordinate
    by_contra hab
    obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ b.1 k := by
      by_contra h
      push Not at h
      exact hab (Prod.ext (funext h) ((ht ha).2.trans (ht hb).2.symm))
    have him := (htc.image (fun e : ((Fin N → ℝ) × (Fin n → ℝ)) => e.1 k)
      (by fun_prop)).ordConnected.uIcc_subset
      (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    obtain ⟨r, hr⟩ := Incidence.exists_injective_rat_Ioo (n + l + 2) (min_lt_max.2 hk)
    have hpts : ∀ a, ∃ ι : u, ∃ v ∈ (C ι).domain,
        ((C ι).param v + f ((C ι).param v)).2 = y ∧
          ((C ι).param v + f ((C ι).param v)).1 k = (r.1 a : ℝ) := fun a => by
      obtain ⟨e, het, he⟩ := him (Ioo_subset_Icc_self (hr a))
      obtain ⟨⟨x, hx, rfl⟩, hy⟩ := ht het
      obtain ⟨ι, v, hv, rfl⟩ := hcov x hx
      exact ⟨ι, v, hv, hy, he⟩
    choose κ v hv hy he using hpts
    exact hfib ⟨k, κ, r, y, w, θ, v, hθ.1.ne', hv, fun a => ⟨hy a, he a⟩⟩
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨r, hr⟩ :=
      Incidence.exists_injective_rat_Ioo (n + l + 2) (by linarith : z - ε < z + ε)
    have hpts : ∀ a, ∃ (ι : u) (v : Fin n → ℝ), v ∈ (C ι).domain ∧
        ∃ k : {k : Fin n // i ≤ k}, ∃ lam : {j : Fin n // i ≤ j} → ℝ, lam k = 1 ∧
          ((C ι).param v + f ((C ι).param v)).2 i = (r.1 a : ℝ) ∧
          (∀ j, i < j → ((C ι).param v + f ((C ι).param v)).2 j = y j) ∧
          ∀ m : Fin n → ℝ, ∑ j, lam j * (fderiv ℝ (C ι).param v m +
            fderiv ℝ f ((C ι).param v) (fderiv ℝ (C ι).param v m)).2 j.1 = 0 := fun a => by
      obtain ⟨x, ⟨hxX, hxy, w', hw'⟩, hxa⟩ := hball (by
        rw [Real.ball_eq_Ioo]; exact hr a : (r.1 a : ℝ) ∈ Metric.ball z ε)
      obtain ⟨ι, v, hv, rfl⟩ := hcov x hxX
      obtain ⟨k, lam, hk, hd⟩ := Incidence.exists_normalised_functional hv ⟨w', hw'⟩
      exact ⟨ι, v, hv, k, lam, hk, hxa, hxy, hd⟩
    choose κ v hv k lam hlam hi hy hd using hpts
    exact hcrit ⟨i, k, κ, r, y, w, θ, v, lam, hθ.1.ne', hv, hlam, fun a => ⟨hi a, hy a, hd a⟩⟩

end CobordismLow
