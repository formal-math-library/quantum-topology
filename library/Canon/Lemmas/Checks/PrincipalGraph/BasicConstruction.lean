import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape

/-!
# The ideal of the last Jones projection

Jones (Lemma 3.1.1 (v), p.68) describes the ideal of the last Jones projection `e` of `P (+, n + 2)`
by the algebra two levels below: `p ↦ p e` carries minimal projections to minimal projections of the
ideal, and the ideal is the sum of the ideals which they generate. Here `p` runs through all minimal
projections of `P (+, n)`, also those inside the ideal of level `n`.

* `isMinimalProjection_mul_jonesProjection`: `p e` is a minimal projection;
* `mvNEquiv_mul_jonesProjection_iff`: equivalent projections, and only these, stay equivalent;
* `mem_basicIdeal_iff_exists_mvNEquiv`: the minimal projections of the ideal are those equivalent
  to some `p e`;
* `edgeDim_mul_jonesProjection`: `p e` is joined to the level between as `p` is, so every level of
  the Bratteli diagram is reflected in the next one.
-/

noncomputable section

namespace Checks.PrincipalGraph

open ShadedPlanar PlanarEmbedding PlanarEmbedding.SubfactorCalculus EndBox Module

universe u

section Boxes

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {n : ℕ}

/-- A box with as many strings below as above keeps its points under two more cups. -/
theorem cup_cup_mem {x : W false} (hx : x ∈ K.gr false (n + n)) :
    K.cup n (K.cup n x) ∈ K.gr false (n + 2 + (n + 2)) :=
  K.mem_of_eq (K.cup_mem (p := n) (K.cup_mem (p := n) hx (by omega)) (by omega)) (by omega)

/-- A box with a cup and a cap on its right. -/
def capCup : K.EndBox n →ₗ[ℂ] K.EndBox (n + 2) where
  toFun x := of (K.cup n (K.cup n (val x))) (cup_cup_mem (val_mem x))
  map_add' x y := EndBox.ext (by simp)
  map_smul' c x := EndBox.ext (by simp)

/-- As an element, the box `capCup x` is `x` under two cups. -/
theorem val_capCup (x : K.EndBox n) : val (capCup x) = K.cup n (K.cup n (val x)) := rfl

/-- A cup is created next to the box, and a cap closes the last two strings of what is below. -/
theorem act_capCup (x : K.EndBox n) {r : ℕ} {y : W false} (hy : y ∈ K.gr false (n + 2 + r)) :
    K.act (n + 2) (n + 2) (val (capCup x)) y = K.cup n (K.act n n (val x) (K.cap n y)) := by
  have hx : K.cup n (val x) ∈ K.gr false (n + (n + 2)) :=
    K.mem_of_eq (K.cup_mem (p := n) (val_mem x) (by omega)) (by omega)
  rw [val_capCup, K.cup_act_left hx hy le_rfl, SliceCalculus.act_succ,
    K.cup_act (val_mem x) (r := r + 1) (K.mem_of_eq hy (by omega))]
  congr 1
  exact (K.act_cap (q := 0) (val_mem x) (K.mem_of_eq hy (by omega)) (Nat.zero_le r)).symm

/-- The last cup may be drawn among the strings above or among those below. -/
theorem cup_add_two_cup {x : W false} (hx : x ∈ K.gr false (n + n)) :
    K.cup (n + 2) (K.cup n x) = K.cup n (K.cup n x) := by
  have hc : K.cup n x ∈ K.gr false (n + n + 2) := K.cup_mem hx (by omega)
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  rw [K.cup_eq_ins hc (p := n) (by omega), K.cup_eq_ins hx (p := n) (by omega),
    K.ins_comm rfl rfl (shade_add_two false n).symm (hu _) (hu _) hx le_rfl (by omega),
    ← K.cup_eq_ins hx (by omega), K.cup_eq_ins hc (p := n + 2) (by omega), shade_add_two]

/-- The adjoint of `capCup x` is `capCup` of the adjoint of `x`. -/
theorem star_capCup (x : K.EndBox n) : star (capCup x) = capCup (star x) := by
  refine EndBox.ext ?_
  rw [val_star, val_capCup, val_capCup, val_star,
    K.adj_cup (K.cup_mem (p := n) (val_mem x) (by omega)) (by omega),
    K.adj_cup (val_mem x) (by omega), Nat.add_sub_cancel, show n + n + 2 - n = n + 2 by omega,
    cup_add_two_cup (K.adj_mem (val_mem x))]

/-- A box is determined by the same box with a cup and a cap on its right. -/
theorem capCup_injective : Function.Injective (capCup : K.EndBox n → K.EndBox (n + 2)) := by
  refine (injective_iff_map_eq_zero (capCup (K := K) (n := n))).2 fun x hx => EndBox.ext ?_
  have h0 : K.cap n (K.cap n (val (capCup x))) = 0 := by rw [hx, map_zero, map_zero, map_zero]
  have hδ : (K.δ : ℂ) ≠ 0 := by exact_mod_cast K.δ_pos.ne'
  rw [val_capCup, K.cap_cup_self (K.cup_mem (p := n) (val_mem x) (by omega)) (by omega), map_smul,
    K.cap_cup_self (val_mem x) (by omega), smul_smul] at h0
  exact (smul_eq_zero.1 h0).resolve_left (mul_ne_zero hδ hδ)

/-- The loop between two boxes with a cup and a cap is removed. -/
theorem capCup_mul_capCup (x y : K.EndBox n) :
    capCup x * capCup y = (K.δ : ℂ) • capCup (x * y) := by
  have hy : K.cup n (val y) ∈ K.gr false (n + (n + 2)) :=
    K.mem_of_eq (K.cup_mem (p := n) (val_mem y) (by omega)) (by omega)
  refine EndBox.ext ?_
  rw [val_mul, act_capCup x (r := n + 2) (val_mem _), val_capCup, K.cap_cup_self hy (by omega),
    map_smul, map_smul, map_smul, val_capCup, val_mul]
  congr 2
  exact K.act_cup (q := 0) ⟨n, rfl⟩ (val_mem x) (val_mem y) (Nat.zero_le n)

/-- What stands between two boxes with a cup and a cap is closed up. -/
theorem exists_capCup_mul_mul (x y : K.EndBox n) (z : K.EndBox (n + 2)) :
    ∃ w, capCup x * z * capCup y = capCup (x * w) := by
  have hy : K.cup n (val y) ∈ K.gr false (n + 2 + n) :=
    K.mem_of_eq (K.cup_mem (p := n) (val_mem y) (by omega)) (by omega)
  have hu := K.act_mem (val_mem z) hy
  have hcu : K.cap n (K.act (n + 2) (n + 2) (val z) (K.cup n (val y))) ∈ K.gr false (n + n) :=
    K.cap_mem (m := n + n) (K.mem_of_eq hu (by omega)) (by omega)
  refine ⟨of _ hcu, EndBox.ext ?_⟩
  have h1 : K.act (n + 2) (n + 2) (val z) (val (capCup y)) =
      K.cup (n + 2) (K.act (n + 2) (n + 2) (val z) (K.cup n (val y))) := by
    rw [val_capCup, ← cup_add_two_cup (val_mem y)]
    exact K.act_cup (q := 0) ⟨n + 2, rfl⟩ (val_mem z) hy (Nat.zero_le n)
  have h2 : K.cap n (K.cup (n + 2) (K.act (n + 2) (n + 2) (val z) (K.cup n (val y)))) =
      K.cup n (K.cap n (K.act (n + 2) (n + 2) (val z) (K.cup n (val y)))) := by
    rw [K.cup_eq_ins hu (by omega), K.cup_eq_ins hcu (by omega), shade_add_two]
    exact K.cap_ins_left rfl (K.cup_mem (K.unit_mem _) le_rfl) (K.mem_of_eq hu (by omega))
      le_rfl (m := n + n) (by omega)
  rw [mul_assoc, val_mul, act_capCup x (r := n + 2) (val_mem _), val_mul, h1, h2, val_capCup,
    val_mul, val_of]
  congr 1
  exact K.act_cup (q := 0) ⟨n, rfl⟩ (val_mem x) hcu (Nat.zero_le n)

/-- Between boxes of projections with a cup and a cap there is a box between the projections. -/
theorem exists_capCup_mul_mul_of_isStarProjection {p q : K.EndBox n} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (z : K.EndBox (n + 2)) :
    ∃ w, capCup p * z * capCup q = capCup (p * w * q) := by
  obtain ⟨w, hw⟩ := exists_capCup_mul_mul p q z
  obtain ⟨w', hw'⟩ := exists_capCup_mul_mul q p (star z)
  have h1 := congrArg star hw'
  rw [star_mul, star_mul, star_star, star_capCup, star_capCup, star_capCup, star_mul,
    hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, ← mul_assoc, hw] at h1
  have h2 : p * w = star w' * q := capCup_injective h1
  exact ⟨star w', by rw [hw, mul_assoc, ← h2, ← mul_assoc, hp.isIdempotentElem.eq]⟩

/-- With the factor `δ⁻¹` the map `capCup` is multiplicative. -/
theorem smul_capCup_mul (x y : K.EndBox n) : ((K.δ : ℂ)⁻¹ • capCup x) * ((K.δ : ℂ)⁻¹ • capCup y) =
    (K.δ : ℂ)⁻¹ • capCup (x * y) := by
  have hδ : (K.δ : ℂ) ≠ 0 := by exact_mod_cast K.δ_pos.ne'
  rw [smul_mul_smul_comm, capCup_mul_capCup, smul_smul, mul_assoc, inv_mul_cancel₀ hδ, mul_one]

/-- With the factor `δ⁻¹` the map `capCup` commutes with taking adjoints. -/
theorem star_smul_capCup (x : K.EndBox n) :
    star ((K.δ : ℂ)⁻¹ • capCup x) = (K.δ : ℂ)⁻¹ • capCup (star x) := by
  rw [star_smul, star_capCup, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- A minimal projection with a normalised cup and cap is a minimal projection. -/
theorem isMinimalProj_capCup {p : K.EndBox n} (hp : IsMinimalProj p) :
    IsMinimalProj ((K.δ : ℂ)⁻¹ • capCup p) := by
  have hδ : (K.δ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast K.δ_pos.ne')
  refine ⟨⟨?_, ?_⟩, smul_ne_zero hδ fun h0 => ?_, fun z => ?_⟩
  · rw [IsIdempotentElem, smul_capCup_mul, hp.1.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_smul_capCup, hp.1.isSelfAdjoint.star_eq]
  · exact hp.ne_zero (capCup_injective (h0.trans (map_zero _).symm))
  · obtain ⟨w, hw⟩ := exists_capCup_mul_mul_of_isStarProjection hp.1 hp.1 z
    obtain ⟨c, hc⟩ := hp.2.2 w
    exact ⟨(K.δ : ℂ)⁻¹ * c, by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hw, hc, map_smul]
      module⟩

/-- Equivalence of minimal projections is seen after a cup and a cap are added. -/
theorem projEquiv_capCup_iff {p q : K.EndBox n} (hp : IsMinimalProj p) (hq : IsMinimalProj q) :
    ProjEquiv ((K.δ : ℂ)⁻¹ • capCup p) ((K.δ : ℂ)⁻¹ • capCup q) ↔ ProjEquiv p q := by
  constructor
  · rintro ⟨u, hu, hu'⟩
    have h1 := (isPosTrace (K := K) (n + 2)).mul_eq_self (isMinimalProj_capCup hp).1 hu
    have h2 := (isPosTrace (K := K) (n + 2)).mul_eq_self_left (isMinimalProj_capCup hq).1 hu'
    obtain ⟨w, hw⟩ := exists_capCup_mul_mul_of_isStarProjection hq.1 hp.1 u
    refine (isPosTrace n).projEquiv_of_mul_mul_ne_zero hp hq (y := w) fun h0 => ?_
    rw [h0, map_zero] at hw
    have h3 : (K.δ : ℂ)⁻¹ • capCup q * u * ((K.δ : ℂ)⁻¹ • capCup p) = 0 := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hw, smul_zero, smul_zero]
    rw [h2, h1] at h3
    exact (isMinimalProj_capCup hp).ne_zero (by rw [← hu, h3, mul_zero])
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨(K.δ : ℂ)⁻¹ • capCup u, by rw [star_smul_capCup, smul_capCup_mul],
      by rw [star_smul_capCup, smul_capCup_mul]⟩

/-- A box of the level between with its last string bent down and a cup beside it. -/
def bend : K.EndBox (n + 1) →ₗ[ℂ] K.EndBox (n + 2) where
  toFun x := of (K.cup n (val x))
    (K.mem_of_eq (K.cup_mem (p := n) (val_mem x) (by omega)) (by omega))
  map_add' x y := EndBox.ext (by simp)
  map_smul' c x := EndBox.ext (by simp)

/-- A box is determined by its bent form. -/
theorem bend_injective : Function.Injective (bend : K.EndBox (n + 1) → K.EndBox (n + 2)) := by
  refine (injective_iff_map_eq_zero (bend (K := K) (n := n))).2 fun x hx => EndBox.ext ?_
  have h0 : K.cap n (K.cup n (val x)) = 0 :=
    (congrArg (K.cap n) (congrArg val hx)).trans (by rw [map_zero, map_zero])
  rw [K.cap_cup_self (val_mem x) (by omega)] at h0
  exact (smul_eq_zero.1 h0).resolve_left (by exact_mod_cast K.δ_pos.ne')

/-- The normalised box `capCup p` times a bent box `x` is the bent product of `p` with one more
string and `x`. -/
theorem capCup_mul_bend (p : K.EndBox n) (x : K.EndBox (n + 1)) :
    (K.δ : ℂ)⁻¹ • capCup p * bend x = bend (addStrand p * x) := by
  have hδ : (K.δ : ℂ) ≠ 0 := by exact_mod_cast K.δ_pos.ne'
  refine EndBox.ext ?_
  have h1 : val (capCup p * bend x) = K.cup n (K.act n n (val p) (K.cap n (K.cup n (val x)))) :=
    act_capCup p (r := n + 2) (val_mem (bend x))
  rw [smul_mul_assoc, map_smul, h1, K.cap_cup_self (val_mem x) (by omega), map_smul, map_smul,
    smul_smul, inv_mul_cancel₀ hδ, one_smul]
  exact congrArg (K.cup n) (K.cup_act (val_mem p) (r := n + 1) (val_mem x)).symm

/-- A bent box times `q` with one more string is the bent product of the box with `q`. -/
theorem bend_mul_addStrand (x q : K.EndBox (n + 1)) : bend x * addStrand q = bend (x * q) := by
  have hx : val x ∈ K.gr false (n + (n + 2)) := K.mem_of_eq (val_mem x) (by omega)
  refine EndBox.ext ((K.cup_act_left hx (r := n + 2) (val_mem (addStrand q)) le_rfl).trans ?_)
  exact congrArg (K.cup n) (K.act_cup_self ⟨n + 1, by omega⟩ hx (r := n + 1) (val_mem q))

/-- Every product with `capCup p` on the left is a bent box. -/
theorem exists_bend_eq (p : K.EndBox n) (x : K.EndBox (n + 2)) :
    ∃ y, capCup p * x = bend y := by
  have hc : K.cap n (val x) ∈ K.gr false (n + (n + 2)) :=
    K.cap_mem (K.mem_of_eq (val_mem x) (by omega)) (by omega)
  exact ⟨of (K.act n n (val p) (K.cap n (val x)))
    (K.mem_of_eq (K.act_mem (val_mem p) hc) (by omega)),
    EndBox.ext (act_capCup p (r := n + 2) (val_mem x))⟩

/-- The corners at a projection and at the same projection with a cup and a cap are the same. -/
theorem finrank_corner_capCup {p : K.EndBox n} {q : K.EndBox (n + 1)} (hp : IsMinimalProj p)
    (hq : IsStarProjection q) :
    finrank ℂ (corner ((K.δ : ℂ)⁻¹ • capCup p) (addStrand q)) =
      finrank ℂ (corner (addStrand p) q) := by
  have h : corner ((K.δ : ℂ)⁻¹ • capCup p) (addStrand q) = (corner (addStrand p) q).map bend := by
    ext x
    rw [mem_corner_iff (isMinimalProj_capCup hp).1.isIdempotentElem
      (isStarProjection_addStrand hq).isIdempotentElem, Submodule.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := exists_bend_eq p x
      rw [smul_mul_assoc, hy, ← map_smul] at h1
      refine ⟨_, (mem_corner_iff (isStarProjection_addStrand hp.1).isIdempotentElem
        hq.isIdempotentElem).2 ⟨bend_injective ?_, bend_injective ?_⟩, h1⟩
      · rw [← capCup_mul_bend, h1, smul_mul_assoc, hy, ← map_smul, h1]
      · rw [← bend_mul_addStrand, h1, h2]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_corner_iff (isStarProjection_addStrand hp.1).isIdempotentElem
        hq.isIdempotentElem).1 hy
      rw [capCup_mul_bend, bend_mul_addStrand, h1, h2]
      exact ⟨rfl, rfl⟩
  rw [h]
  exact (Submodule.equivMapOfInjective _ bend_injective _).finrank_eq.symm

end Boxes

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {n : ℕ}

/-- The product `p e` with the Jones projection `e` is the box of `p` with a normalised cup and cap
on its right. -/
theorem boxEquiv_mul_jonesProjection (p : P (false, n)) :
    boxEquiv h (n + 2) (O.mul (O.incl (O.incl p)) (O.jonesProjection n)) =
      ((subfactorCalculus h).δ : ℂ)⁻¹ • capCup (boxEquiv h n p) := by
  set K := subfactorCalculus h
  have hp := val_mem (boxEquiv h n p)
  have hD := K.doubleCup_mem n
  have hI : K.cup n (K.idn false n) ∈ K.gr false (n + (n + 2)) :=
    K.mem_of_eq (K.cup_mem (K.idn_mem n) (by omega)) (by omega)
  refine EndBox.ext ?_
  rw [boxEquiv_mul, boxEquiv_incl, boxEquiv_incl, val_mul, val_boxEquiv h (O.jonesProjection n),
    towerSingle_jonesProjection h, map_smul, map_smul, val_capCup, val_addStrand, val_addStrand,
    K.cup_act (r := n + 2) (K.mem_of_eq (K.cup_mem hp (p := n) (by omega)) (by omega)) hD,
    K.cup_act hp (r := n + 3) (K.mem_of_eq hD (by omega))]
  congr 1
  refine (K.act_cup (q := 0) ⟨n, rfl⟩ hp hI (Nat.zero_le _)).trans (congrArg (K.cup n) ?_)
  refine (K.act_cup (q := 0) ⟨n, rfl⟩ hp (K.idn_mem n) (Nat.zero_le _)).trans ?_
  exact congrArg (K.cup n) (K.act_idn hp ⟨n, rfl⟩)

include h

/-- **Lemma 3.1.1 (v).** A minimal projection `p` gives the minimal projection `p e` two levels
higher. -/
theorem isMinimalProjection_mul_jonesProjection {p : P (false, n)} (hp : O.IsMinimalProjection p) :
    O.IsMinimalProjection (O.mul (O.incl (O.incl p)) (O.jonesProjection n)) := by
  rw [isMinimalProjection_iff h, boxEquiv_mul_jonesProjection]
  exact isMinimalProj_capCup ((isMinimalProjection_iff h p).1 hp)

/-- The projections `p e` and `q e` are equivalent exactly when `p` and `q` are. -/
theorem mvNEquiv_mul_jonesProjection_iff {p q : P (false, n)} (hp : O.IsMinimalProjection p)
    (hq : O.IsMinimalProjection q) :
    O.MvNEquiv (O.mul (O.incl (O.incl p)) (O.jonesProjection n))
      (O.mul (O.incl (O.incl q)) (O.jonesProjection n)) ↔ O.MvNEquiv p q := by
  rw [mvNEquiv_iff h, mvNEquiv_iff h, boxEquiv_mul_jonesProjection, boxEquiv_mul_jonesProjection]
  exact projEquiv_capCup_iff ((isMinimalProjection_iff h p).1 hp)
    ((isMinimalProjection_iff h q).1 hq)

/-- The last Jones projection lies in its own ideal. -/
theorem jonesProjection_mem_basicIdeal : O.jonesProjection n ∈ O.basicIdeal (n + 2) := by
  refine Submodule.subset_span ⟨O.unit false (n + 1), O.unit false (n + 1),
    (boxEquiv h (n + 2)).injective ?_⟩
  have h1 : boxEquiv h (n + 2) (O.incl (O.unit false (n + 1))) = 1 := by
    rw [boxEquiv_incl, boxEquiv_unit, addStrand_one]
  rw [boxEquiv_mul, boxEquiv_mul, h1, one_mul, mul_one]

/-- The minimal projections in the ideal of the last Jones projection `e` are those equivalent to
`p e` for a minimal projection `p` two levels lower. -/
theorem mem_basicIdeal_iff_exists_mvNEquiv {q : P (false, n + 2)} (hq : O.IsMinimalProjection q) :
    q ∈ O.basicIdeal (n + 2) ↔ ∃ p, O.IsMinimalProjection p ∧
      O.MvNEquiv q (O.mul (O.incl (O.incl p)) (O.jonesProjection n)) := by
  have hq' := (isMinimalProjection_iff h q).1 hq
  constructor
  · intro hmem
    by_contra! hno
    obtain ⟨m, e, he, -, hsum⟩ := (isPosTrace (K := subfactorCalculus h) n).exists_decomposition
      (p := 1) (IsStarProjection.one _)
    have hzero : ∀ z, boxEquiv h (n + 2) q * z *
        capCup (1 : (subfactorCalculus h).EndBox n) = 0 := by
      intro z
      rw [← hsum, map_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨p, hp⟩ := (boxEquiv h n).surjective (e i)
      have hpm : O.IsMinimalProjection p := (isMinimalProjection_iff h p).2 (hp ▸ (he i).1)
      have := hno p hpm
      rw [mvNEquiv_iff h, boxEquiv_mul_jonesProjection, hp] at this
      have h0 := (isPosTrace (n + 2)).mul_mul_eq_zero_of_not_projEquiv hq'
        (isMinimalProj_capCup (he i).1) this z
      rw [mul_smul_comm] at h0
      exact (smul_eq_zero.1 h0).resolve_left
        (inv_ne_zero (by exact_mod_cast (subfactorCalculus h).δ_pos.ne'))
    have key : O.basicIdeal (n + 2) ≤ LinearMap.ker
        (LinearMap.mulLeft ℂ (boxEquiv h (n + 2) q) ∘ₗ (boxEquiv h (n + 2)).toLinearMap) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, y, rfl⟩
      have he : boxEquiv h (n + 2) (O.jonesProjection n) =
          ((subfactorCalculus h).δ : ℂ)⁻¹ • capCup 1 := EndBox.ext (towerSingle_jonesProjection h n)
      show boxEquiv h (n + 2) q * boxEquiv h (n + 2) _ = 0
      rw [boxEquiv_mul, boxEquiv_mul, he, ← mul_assoc, ← mul_assoc, mul_smul_comm, hzero, smul_zero,
        zero_mul]
    refine hq'.ne_zero ?_
    rw [← hq'.1.isIdempotentElem.eq]
    exact key hmem
  · rintro ⟨p, hp, u, hu, hu'⟩
    have e : q = O.mul (O.star u) (O.mul (O.mul (O.incl (O.incl p)) (O.jonesProjection n)) u) := by
      refine (boxEquiv h (n + 2)).injective ?_
      rw [← hu', ← hq'.1.isIdempotentElem.eq, ← hu]
      simp only [boxEquiv_mul, mul_assoc]
    rw [e]
    exact (mul_mem_basicIdeal h
      (mul_mem_basicIdeal h (mul_mem_basicIdeal h (jonesProjection_mem_basicIdeal h)).1).2).1

/-- **Reflection.** The projection `p e` is joined to a projection of the level between by as many
edges as `p` is. -/
theorem edgeDim_mul_jonesProjection {p : P (false, n)} {q : P (false, n + 1)}
    (hp : O.IsMinimalProjection p) (hq : O.IsProjection q) :
    O.edgeDim q (O.mul (O.incl (O.incl p)) (O.jonesProjection n)) = O.edgeDim p q := by
  have hp' := (isMinimalProjection_iff h p).1 hp
  have hq' := (isProjection_iff h q).1 hq
  rw [edgeDim_eq_finrank_corner (h := h), edgeDim_eq_finrank_corner (h := h),
    boxEquiv_mul_jonesProjection, finrank_corner_capCup hp' hq',
    finrank_corner_comm hq' (isStarProjection_addStrand hp'.1)]

end Checks.PrincipalGraph
