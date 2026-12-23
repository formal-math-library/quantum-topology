import Canon.GroupTheory.GroupAlgebraCompletion
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Tests for the completed group algebra and the Malcev Lie algebra

The values of the maps on group elements, the first steps of the filtration, the vanishing of
torsion over the rationals, and, for the infinite cyclic group, the logarithm of the generator
as a non-zero primitive element.
-/

namespace Group.GroupAlgebraCompletion.Sanity

noncomputable section

section General

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The completion consists of compatible classes. -/
theorem transition_proj (m : ℕ) (x : GroupAlgebraCompletion k G) :
    transition k G m (proj k G (m + 1) x) = proj k G m x :=
  x.2 m

/-- Every compatible family of classes is an element of the completion. -/
theorem exists_of_compatible (c : ∀ m, Level k G m)
    (h : ∀ m, transition k G m (c (m + 1)) = c m) :
    ∃ x : GroupAlgebraCompletion k G, ∀ m, proj k G m x = c m :=
  ⟨⟨c, h⟩, fun _ => rfl⟩

/-- The completion of an element of the group algebra has its classes. -/
theorem proj_of (m : ℕ) (a : MonoidAlgebra k G) :
    proj k G m (of k G a) = Ideal.Quotient.mk (augIdeal k G ^ m) a :=
  rfl

/-- The map of completions follows the homomorphism of groups. -/
theorem map_of {H : Type*} [Group H] (f : G →* H) (g : G) :
    map k f (of k G (MonoidAlgebra.of k G g)) = of k H (MonoidAlgebra.of k H (f g)) :=
  ext k H fun m => by
    change Ideal.Quotient.mk _ (MonoidAlgebra.mapDomainAlgHom k k f (MonoidAlgebra.of k G g)) =
      Ideal.Quotient.mk _ (MonoidAlgebra.of k H (f g))
    simp

/-- The comultiplication sends a group element `g` to `g ⊗ g`. -/
theorem comul_of (g : G) :
    comul k G (of k G (MonoidAlgebra.of k G g)) =
      includeLeft k G (of k G (MonoidAlgebra.of k G g)) *
        includeRight k G (of k G (MonoidAlgebra.of k G g)) := by
  rw [comul, includeLeft, includeRight, map_of, map_of, map_of, ← map_mul, ← map_mul]
  congr 2
  simp

/-- The left inclusion sends `g` to `(g, 1)`. -/
theorem includeLeft_of (g : G) :
    includeLeft k G (of k G (MonoidAlgebra.of k G g)) =
      of k (G × G) (MonoidAlgebra.of k (G × G) (g, 1)) :=
  map_of k G (MonoidHom.inl G G) g

/-- The right inclusion sends `g` to `(1, g)`. -/
theorem includeRight_of (g : G) :
    includeRight k G (of k G (MonoidAlgebra.of k G g)) =
      of k (G × G) (MonoidAlgebra.of k (G × G) (1, g)) :=
  map_of k G (MonoidHom.inr G G) g

/-- The zeroth step of the filtration is everything. -/
theorem filtration_zero : filtration k G 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G 0 x)
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, ← ha,
    Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- The element `g - 1` lies in the first step of the filtration. -/
theorem of_sub_one_mem_filtration_one (g : G) :
    of k G (MonoidAlgebra.of k G g - 1) ∈ filtration k G 1 := by
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, proj_of,
    Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_one, RingHom.mem_ker]
  simp

/-- The unit is not in the first step of the filtration. -/
theorem one_notMem_filtration_one [Nontrivial k] :
    (1 : GroupAlgebraCompletion k G) ∉ filtration k G 1 := by
  intro h
  rw [← map_one (of k G), filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, proj_of,
    Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_one, RingHom.mem_ker, map_one] at h
  exact one_ne_zero h

/-- An element of the group algebra lies in the `m`-th step exactly when it lies in `J^m`. -/
theorem of_mem_filtration_iff (m : ℕ) (a : MonoidAlgebra k G) :
    of k G a ∈ filtration k G m ↔ a ∈ augIdeal k G ^ m := by
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, proj_of,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The classes at a level determine those at every lower level. -/
theorem exists_proj_eq {m n : ℕ} (h : n ≤ m) (x : GroupAlgebraCompletion k G) :
    ∃ a, proj k G m x = Ideal.Quotient.mk (augIdeal k G ^ m) a ∧
      proj k G n x = Ideal.Quotient.mk (augIdeal k G ^ n) a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  refine ⟨a, ha.symm, ?_⟩
  induction m, h using Nat.le_induction with
  | base => exact ha.symm
  | succ m _ ih =>
    refine ih ?_
    rw [← transition_proj k G m x, ← ha]
    rfl

/-- The filtration decreases. -/
theorem filtration_antitone : Antitone (filtration k G) := by
  intro n m h x hx
  obtain ⟨a, ham, han⟩ := exists_proj_eq k G h x
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, ham,
    Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, han,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_le_pow_right h hx

/-- The filtration is separated. -/
theorem iInf_filtration : ⨅ m, filtration k G m = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 (ext k G fun m => ?_)
  rw [map_zero]
  exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx m)

/-- The product of the steps `a` and `b` lies in the step `a + b`. -/
theorem mul_mem_filtration {a b : ℕ} {x y : GroupAlgebraCompletion k G}
    (hx : x ∈ filtration k G a) (hy : y ∈ filtration k G b) :
    x * y ∈ filtration k G (a + b) := by
  obtain ⟨c, hc, hca⟩ := exists_proj_eq k G (Nat.le_add_right a b) x
  obtain ⟨d, hd, hdb⟩ := exists_proj_eq k G (Nat.le_add_left b a) y
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx hy
  rw [hca, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [hdb, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, hc, hd, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact Ideal.mul_mem_right _ _ hx
  · rw [Submodule.pow_add _ hb.ne']
    exact Ideal.mul_mem_mul hx hy

/-- Each step is a two-sided ideal. -/
theorem mul_mem_filtration_ideal {m : ℕ} (x : GroupAlgebraCompletion k G)
    {y : GroupAlgebraCompletion k G} (hy : y ∈ filtration k G m) :
    x * y ∈ filtration k G m ∧ y * x ∈ filtration k G m := by
  rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hy
  exact ⟨by rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, hy, mul_zero],
    by rw [filtration, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, hy, zero_mul]⟩

/-- The Lie algebra of primitive elements has the commutator as its bracket. -/
theorem coe_lie (x y : malcevLie k G) :
    ((⁅x, y⁆ : malcevLie k G) : GroupAlgebraCompletion k G) = x.1 * y.1 - y.1 * x.1 :=
  rfl

end General

/-- Over the rationals an involution becomes the unit in the completion. -/
theorem of_eq_one_of_sq {G : Type*} [Group G] (g : G) (hg : g ^ 2 = 1) :
    of ℚ G (MonoidAlgebra.of ℚ G g) = 1 := by
  refine ext ℚ G fun m => ?_
  rw [map_one (proj ℚ G m)]
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ (1 : MonoidAlgebra ℚ G)).2 ?_
  have hsq : MonoidAlgebra.of ℚ G g * MonoidAlgebra.of ℚ G g = 1 := by
    rw [← map_mul, ← pow_two, hg, map_one]
  generalize hu : MonoidAlgebra.of ℚ G g - 1 = u
  have he : u ∈ augIdeal ℚ G := by rw [← hu, RingHom.mem_ker]; simp
  have hm : u = (-2⁻¹ : ℚ) • (u * u) := by
    subst hu
    simp only [sub_mul, mul_sub, one_mul, mul_one, hsq]
    module
  induction m with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    rw [hm, Submodule.pow_succ]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_mul ih he)

/-- The unit is not primitive. -/
theorem one_notMem_malcevLie (G : Type*) [Group G] :
    (1 : GroupAlgebraCompletion ℚ G) ∉ malcevLie ℚ G := by
  intro h
  change comul ℚ G 1 = includeLeft ℚ G 1 + includeRight ℚ G 1 at h
  rw [map_one, map_one, map_one] at h
  have h1 : (1 : GroupAlgebraCompletion ℚ (G × G)) = 0 := by
    have := congrArg (fun x => x - (1 : GroupAlgebraCompletion ℚ (G × G))) h
    simpa using this.symm
  exact one_notMem_filtration_one ℚ (G × G) (h1 ▸ Submodule.zero_mem _)

/-- The truncated polynomial ring `ℚ[t] / t^m`. -/
abbrev Trunc (m : ℕ) : Type :=
  Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}

/-- The variable of the truncated polynomial ring. -/
def t (m : ℕ) : Trunc m :=
  Ideal.Quotient.mk _ Polynomial.X

/-- The variable is nilpotent. -/
theorem t_pow (m : ℕ) : t m ^ m = 0 := by
  rw [t, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- The infinite cyclic group. -/
abbrev Z : Type :=
  Multiplicative ℤ

/-- The generator of the infinite cyclic group. -/
def zGen : Z :=
  Multiplicative.ofAdd 1

/-- The exponential of the variable, a unit. -/
def expUnit (m : ℕ) : (Trunc m)ˣ :=
  (IsNilpotent.isUnit_exp ⟨m, t_pow m⟩ : IsUnit (IsNilpotent.exp (t m))).unit

/-- The map `g ↦ exp t` on the group algebra of the infinite cyclic group. -/
def expHom (m : ℕ) : MonoidAlgebra ℚ Z →ₐ[ℚ] Trunc m :=
  MonoidAlgebra.lift ℚ (Trunc m) Z ((Units.coeHom _).comp (zpowersHom _ (expUnit m)))

/-- The value at the generator. -/
theorem expHom_gen (m : ℕ) :
    expHom m (MonoidAlgebra.of ℚ Z zGen) = IsNilpotent.exp (t m) := by
  simp [expHom, zGen, expUnit]

/-- The augmentation ideal goes to the multiples of the variable. -/
theorem expHom_mem_span (m : ℕ) {a : MonoidAlgebra ℚ Z} (ha : a ∈ augIdeal ℚ Z) :
    expHom m a ∈ Ideal.span {t m} := by
  have key : ∀ g : Z, expHom m (MonoidAlgebra.of ℚ Z g) - 1 ∈ Ideal.span {t m} := by
    intro g
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_one]
    have h1 : Ideal.Quotient.mk (Ideal.span {t m}) (IsNilpotent.exp (t m)) = 1 := by
      rw [IsNilpotent.map_exp ⟨m, t_pow m⟩,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), IsNilpotent.exp_zero]
    have h2 : ((Ideal.Quotient.mk (Ideal.span {t m})).toMonoidHom.comp
        ((Units.coeHom _).comp (zpowersHom _ (expUnit m)))) g = 1 := by
      have : (Units.map (Ideal.Quotient.mk (Ideal.span {t m})).toMonoidHom) (expUnit m) = 1 :=
        Units.ext (by simpa [expUnit] using h1)
      have h3 : Units.map (Ideal.Quotient.mk (Ideal.span {t m})).toMonoidHom
          (zpowersHom _ (expUnit m) g) = 1 := by
        rw [zpowersHom_apply, map_zpow, this, one_zpow]
      exact congrArg Units.val h3
    simpa [expHom] using h2
  have hsplit : expHom m a - algebraMap ℚ (Trunc m) (MonoidAlgebra.lift ℚ ℚ Z 1 a) ∈
      Ideal.span {t m} := by
    clear ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb
    | single g r =>
      have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.of ℚ Z g := by simp
      rw [hs, map_smul, map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def, ← smul_sub]
      refine Submodule.smul_of_tower_mem _ r ?_
      simpa using key g
  rw [RingHom.mem_ker] at ha
  simpa [ha] using hsplit

/-- The map `g ↦ exp t` on the quotient by the `m`-th power of the augmentation ideal. -/
def expLevel (m : ℕ) : Level ℚ Z m →ₐ[ℚ] Trunc m :=
  Ideal.Quotient.liftₐ _ (expHom m) fun a ha => by
    have h : ∀ j a, a ∈ augIdeal ℚ Z ^ j → expHom m a ∈ Ideal.span {t m} ^ j := by
      intro j
      induction j with
      | zero => intro a _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ j ih =>
        intro a ha
        rw [Submodule.pow_succ] at ha ⊢
        refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
        · rw [map_mul]
          exact Ideal.mul_mem_mul (ih x hx) (expHom_mem_span m hy)
        · rw [map_add]
          exact Ideal.add_mem _ hx hy
    have h' := h m a ha
    rwa [Ideal.span_singleton_pow, t_pow, Ideal.span_singleton_zero, Ideal.mem_bot] at h'

/-- The class of `g - 1`. -/
def e (m : ℕ) : Level ℚ Z m :=
  Ideal.Quotient.mk _ (MonoidAlgebra.of ℚ Z zGen - 1)

/-- The class of `g - 1` is nilpotent. -/
theorem e_pow (m : ℕ) : e m ^ m = 0 := by
  rw [e, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.pow_mem_pow ?_ m
  rw [RingHom.mem_ker]
  simp

/-- The map `t ↦ g - 1`. -/
def polyLevel (m : ℕ) : Trunc m →ₐ[ℚ] Level ℚ Z m :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (e m)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, Polynomial.aeval_X, e_pow, mul_zero]

/-- The powers of `g - 1` span the quotient. -/
theorem polyLevel_surjective (m : ℕ) : Function.Surjective (polyLevel m) := by
  let S := (polyLevel m).range
  have hg : Ideal.Quotient.mk (augIdeal ℚ Z ^ m) (MonoidAlgebra.of ℚ Z zGen) ∈ S :=
    ⟨1 + t m, by
      change polyLevel m (1 + t m) = _
      rw [map_add, map_one]
      change 1 + Polynomial.aeval (e m) Polynomial.X = _
      rw [Polynomial.aeval_X, e, map_sub, map_one, add_sub_cancel]⟩
  have hinv : Ideal.Quotient.mk (augIdeal ℚ Z ^ m) (MonoidAlgebra.of ℚ Z zGen⁻¹) ∈ S := by
    refine ⟨∑ i ∈ Finset.range m, (-t m) ^ i, ?_⟩
    change polyLevel m (∑ i ∈ Finset.range m, (-t m) ^ i) = _
    have ht : polyLevel m (-t m) = -e m := by
      rw [map_neg]
      exact congrArg Neg.neg (Polynomial.aeval_X (e m))
    rw [map_sum, Finset.sum_congr rfl fun i _ => (map_pow (polyLevel m) (-t m) i).trans
      (congrArg (· ^ i) ht)]
    have h1 := geom_sum_mul_neg (-e m) m
    rw [sub_neg_eq_add, neg_pow, e_pow, mul_zero, sub_zero, e, map_sub, map_one,
      add_sub_cancel] at h1
    have h2 := congrArg (· * Ideal.Quotient.mk (augIdeal ℚ Z ^ m)
      (MonoidAlgebra.of ℚ Z zGen⁻¹)) h1
    rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul, mul_one] at h2
    rw [e, map_sub, map_one]
    exact h2
  have hall : ∀ g : Z, Ideal.Quotient.mk (augIdeal ℚ Z ^ m) (MonoidAlgebra.of ℚ Z g) ∈ S := by
    intro g
    have eg : g = zGen ^ Multiplicative.toAdd g := by
      apply Multiplicative.toAdd.injective
      simp [zGen]
    rw [eg]
    generalize Multiplicative.toAdd g = n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, map_one, map_one]; exact one_mem S
    | succ i hi => rw [zpow_add_one, map_mul, map_mul]; exact mul_mem hi hg
    | pred i hi => rw [zpow_sub_one, map_mul, map_mul]; exact mul_mem hi hinv
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  show Ideal.Quotient.mk (augIdeal ℚ Z ^ m) a ∈ S
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem S
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single g r =>
    rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.of ℚ Z g by simp]
    exact S.smul_mem (hall g) r

/-- The variable is a value of the exponential map. -/
theorem expLevel_surjective (m : ℕ) : Function.Surjective (expLevel m) := by
  let S := (expLevel m).range
  have hs : IsNilpotent.exp (t m) - 1 ∈ S :=
    sub_mem ⟨Ideal.Quotient.mk _ (MonoidAlgebra.of ℚ Z zGen), expHom_gen m⟩ (one_mem S)
  obtain ⟨r, hr⟩ : ∃ r, IsNilpotent.exp (t m) - 1 = t m + t m ^ 2 * r := by
    refine ⟨∑ i ∈ Finset.range m, ((i + 2).factorial : ℚ)⁻¹ • t m ^ i, ?_⟩
    have h2 : t m ^ (m + 2) = 0 := by rw [pow_add, t_pow, zero_mul]
    rw [IsNilpotent.exp_eq_sum h2, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m,
      Finset.mul_sum]
    simp [add_assoc, mul_smul_comm, ← pow_add, add_comm 2]
    ring
  have hall : ∀ i, ∀ b : Trunc m, t m ^ (m - i) * b ∈ S := by
    intro i
    induction i with
    | zero => intro b; rw [Nat.sub_zero, t_pow, zero_mul]; exact zero_mem S
    | succ i ih =>
      rcases Nat.lt_or_ge i m with him | him
      · obtain ⟨j, hj, hj'⟩ : ∃ j, m - (i + 1) = j ∧ m - i = j + 1 := ⟨_, rfl, by omega⟩
        rw [hj'] at ih
        rw [hj]
        obtain ⟨c, hc⟩ : ∃ c, (1 + t m * r) ^ j = 1 + t m * c := by
          clear hj hj' ih
          induction j with
          | zero => exact ⟨0, by simp⟩
          | succ j ihj =>
            obtain ⟨c, hc⟩ := ihj
            exact ⟨r + c + t m * c * r, by rw [pow_succ, hc]; ring⟩
        have hpow : t m ^ j ∈ S := by
          have h1 : (IsNilpotent.exp (t m) - 1) ^ j = t m ^ j + t m ^ (j + 1) * c := by
            rw [hr, show t m + t m ^ 2 * r = t m * (1 + t m * r) by ring, mul_pow, hc]
            ring
          rw [eq_sub_of_add_eq h1.symm]
          exact sub_mem (pow_mem hs j) (ih c)
        intro b
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        obtain ⟨q, hq⟩ : ∃ q, p = Polynomial.C (p.coeff 0) + Polynomial.X * q :=
          ⟨p.divX, ((add_comm _ _).trans p.X_mul_divX_add).symm⟩
        rw [hq, map_add, map_mul, mul_add]
        refine add_mem ?_ ?_
        · rw [mul_comm, show Ideal.Quotient.mk _ (Polynomial.C (p.coeff 0)) =
            algebraMap ℚ (Trunc m) (p.coeff 0) from rfl, ← Algebra.smul_def]
          exact S.smul_mem hpow _
        · rw [← mul_assoc]
          exact (pow_succ (t m) j).symm ▸ ih (Ideal.Quotient.mk _ q)
      · intro b
        have h := ih b
        rwa [show m - (i + 1) = m - i by omega]
  intro y
  have h := hall m y
  rw [Nat.sub_self, pow_zero, one_mul] at h
  exact h

/-- The exponential map is bijective on every quotient. -/
theorem expLevel_bijective (m : ℕ) : Function.Bijective (expLevel m) := by
  refine ⟨?_, expLevel_surjective m⟩
  have : Module.Finite ℚ (Trunc m) :=
    Polynomial.Monic.finite_adjoinRoot (Polynomial.monic_X_pow m)
  have h := IsNoetherian.injective_of_surjective_endomorphism
    ((expLevel m).comp (polyLevel m)).toLinearMap
    ((expLevel_surjective m).comp (polyLevel_surjective m))
  intro x y hxy
  obtain ⟨a, rfl⟩ := polyLevel_surjective m x
  obtain ⟨b, rfl⟩ := polyLevel_surjective m y
  exact congrArg _ (h hxy)

/-- The class of the logarithm of the generator. -/
def logClass (m : ℕ) : Level ℚ Z m :=
  Function.surjInv (expLevel_surjective m) (t m)

/-- The value of the logarithm. -/
theorem expLevel_logClass (m : ℕ) : expLevel m (logClass m) = t m :=
  Function.surjInv_eq _ _

/-- The logarithm of the generator, an element of the completion. -/
def logGen : GroupAlgebraCompletion ℚ Z :=
  ⟨logClass, fun m => by
    apply (expLevel_bijective m).1
    rw [expLevel_logClass]
    let π : Trunc (m + 1) →ₐ[ℚ] Trunc m := Ideal.Quotient.factorₐ ℚ
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ m.le_succ))
    have hπ : (expLevel m).comp (transition ℚ Z m) = π.comp (expLevel (m + 1)) := by
      refine Ideal.Quotient.algHom_ext ℚ (MonoidAlgebra.algHom_ext (fun g => ?_)
        (Subsingleton.elim _ _))
      have hu : Units.map π.toRingHom.toMonoidHom (expUnit (m + 1)) = expUnit m :=
        Units.ext (by
          change π (IsNilpotent.exp (t (m + 1))) = IsNilpotent.exp (t m)
          exact IsNilpotent.map_exp ⟨m + 1, t_pow _⟩ _)
      change expHom m (MonoidAlgebra.single g 1) = π (expHom (m + 1) (MonoidAlgebra.single g 1))
      simp only [expHom, MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
        zpowersHom_apply, ← hu, ← map_zpow]
      rfl
    have h := congrArg (fun f => f (logClass (m + 1))) hπ
    simp only [AlgHom.comp_apply, expLevel_logClass] at h
    exact h⟩

/-- A nilpotent element with exponential one vanishes. -/
theorem eq_zero_of_exp_eq_one {A : Type*} [Ring A] [Algebra ℚ A] {z : A} (hz : IsNilpotent z)
    (h : IsNilpotent.exp z = 1) : z = 0 := by
  obtain ⟨n, hn⟩ := hz
  have hbig : z ^ (n + 2) = 0 := by rw [pow_add, hn, zero_mul]
  let r : A := ∑ i ∈ Finset.range n, ((i + 2).factorial : ℚ)⁻¹ • z ^ i
  have hr : IsNilpotent.exp z = 1 + z * (1 + z * r) := by
    rw [IsNilpotent.exp_eq_sum hbig, Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ n, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    simp only [Nat.reduceAdd, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul, pow_zero, pow_one, mul_smul_comm, ← pow_succ']
    abel
  rw [hr, add_eq_left] at h
  have hc : Commute z r := Commute.sum_right _ _ _ fun i _ => (Commute.self_pow z i).smul_right _
  have hu : IsUnit (1 + z * r) :=
    (hc.isNilpotent_mul_right ⟨n, hn⟩).isUnit_one_add
  exact hu.mul_left_eq_zero.1 h

/-- The exponential of the logarithm of the generator is the generator. -/
theorem exp_logClass (m : ℕ) :
    IsNilpotent.exp (logClass m) = Ideal.Quotient.mk _ (MonoidAlgebra.of ℚ Z zGen) := by
  have hn : IsNilpotent (logClass m) :=
    ⟨m, (expLevel_bijective m).1 (by rw [map_pow, expLevel_logClass, t_pow, map_zero])⟩
  refine (expLevel_bijective m).1 ?_
  rw [IsNilpotent.map_exp hn (expLevel m), expLevel_logClass]
  exact (expHom_gen m).symm

/-- The logarithm of the generator is primitive. -/
theorem logGen_mem_malcevLie : logGen ∈ malcevLie ℚ Z := by
  refine ext ℚ (Z × Z) fun m => ?_
  rw [map_add]
  have hn : IsNilpotent (logClass m) :=
    ⟨m, (expLevel_bijective m).1 (by rw [map_pow, expLevel_logClass, t_pow, map_zero])⟩
  let L := levelMap ℚ (MonoidHom.inl Z Z) m
  let R' := levelMap ℚ (MonoidHom.inr Z Z) m
  let D := levelMap ℚ ((MonoidHom.id Z).prod (MonoidHom.id Z)) m
  change D (logClass m) = L (logClass m) + R' (logClass m)
  have hcomm : ∀ a b, Commute (L a) (R' b) := by
    intro a b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ =
      Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
    rw [← map_mul, ← map_mul, mul_comm]
  have hDL : Commute (D (logClass m)) (L (logClass m) + R' (logClass m)) := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (logClass m)
    rw [← ha]
    change Ideal.Quotient.mk _ _ * (Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _) =
      (Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _) * Ideal.Quotient.mk _ _
    rw [← map_add, ← map_mul, ← map_mul, mul_comm]
  have hLR : IsNilpotent (L (logClass m) + R' (logClass m)) :=
    (hcomm _ _).isNilpotent_add (hn.map L) (hn.map R')
  have hexp : IsNilpotent.exp (D (logClass m)) =
      IsNilpotent.exp (L (logClass m) + R' (logClass m)) := by
    rw [IsNilpotent.exp_add_of_commute (hcomm _ _) (hn.map L) (hn.map R'),
      ← IsNilpotent.map_exp hn D, ← IsNilpotent.map_exp hn L, ← IsNilpotent.map_exp hn R',
      exp_logClass]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
    rw [← map_mul]
    simp
  refine sub_eq_zero.1 (eq_zero_of_exp_eq_one (hDL.isNilpotent_sub (hn.map D) hLR) ?_)
  rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute hDL.neg_right (hn.map D) hLR.neg, hexp,
    IsNilpotent.exp_mul_exp_neg_self hLR]

/-- The logarithm of the generator is not zero. -/
theorem logGen_ne_zero : logGen ≠ 0 := by
  intro h
  have h2 := congrArg (fun x => expLevel 2 (proj ℚ Z 2 x)) h
  simp only [map_zero] at h2
  change expLevel 2 (logClass 2) = 0 at h2
  rw [expLevel_logClass, t, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  have := Polynomial.natDegree_le_of_dvd h2 Polynomial.X_ne_zero
  simp at this

/-- The Malcev Lie algebra of the infinite cyclic group is not zero. -/
theorem exists_ne_zero_mem_malcevLie :
    ∃ x : GroupAlgebraCompletion ℚ Z, x ∈ malcevLie ℚ Z ∧ x ≠ 0 :=
  ⟨logGen, logGen_mem_malcevLie, logGen_ne_zero⟩

/-- The map of completions of the identity is the identity. -/
theorem map_refl {k : Type*} [CommRing k] {G : Type*} [Group G] :
    map k (MonoidHom.id G) = AlgHom.id k (GroupAlgebraCompletion k G) := by
  refine AlgHom.ext fun x => ext k G fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  change levelMap k (MonoidHom.id G) m (proj k G m x) = proj k G m x
  rw [← ha]
  exact congrArg (Ideal.Quotient.mk _)
    (AlgHom.congr_fun (MonoidAlgebra.algHom_ext
      (φ₁ := MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.id G)) (φ₂ := AlgHom.id k _)
      (fun u => by simp) (Subsingleton.elim _ _)) a)

/-- The maps of completions follow composites of homomorphisms, in the same order. -/
theorem map_trans {k : Type*} [CommRing k] {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) : map k (g.comp f) = (map k g).comp (map k f) := by
  refine AlgHom.ext fun x => ext k K fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  change levelMap k (g.comp f) m (proj k G m x) = levelMap k g m (levelMap k f m (proj k G m x))
  rw [← ha]
  exact congrArg (Ideal.Quotient.mk _)
    (AlgHom.congr_fun (MonoidAlgebra.algHom_ext
      (φ₁ := MonoidAlgebra.mapDomainAlgHom k k (g.comp f))
      (φ₂ := (MonoidAlgebra.mapDomainAlgHom k k g).comp (MonoidAlgebra.mapDomainAlgHom k k f))
      (fun u => by simp) (Subsingleton.elim _ _)) a)

/-- Doubling on the infinite cyclic group multiplies the logarithm of the generator by two. -/
theorem map_double_logGen : map ℚ (powMonoidHom 2 : Z →* Z) logGen = logGen + logGen := by
  refine ext ℚ Z fun m => ?_
  rw [map_add]
  have hn : IsNilpotent (logClass m) :=
    ⟨m, (expLevel_bijective m).1 (by rw [map_pow, expLevel_logClass, t_pow, map_zero])⟩
  let D := levelMap ℚ (powMonoidHom 2 : Z →* Z) m
  change D (logClass m) = logClass m + logClass m
  have hcomm : ∀ a b : Level ℚ Z m, Commute a b := by
    intro a b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ =
      Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
    rw [← map_mul, ← map_mul, mul_comm]
  have hexp : IsNilpotent.exp (D (logClass m)) =
      IsNilpotent.exp (logClass m + logClass m) := by
    rw [IsNilpotent.exp_add_of_commute (hcomm _ _) hn hn, ← IsNilpotent.map_exp hn D,
      exp_logClass]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
    rw [← map_mul]
    simp [pow_two]
  have hsum : IsNilpotent (logClass m + logClass m) := (hcomm _ _).isNilpotent_add hn hn
  refine sub_eq_zero.1
    (eq_zero_of_exp_eq_one ((hcomm _ _).isNilpotent_sub (hn.map D) hsum) ?_)
  rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute (hcomm _ _) (hn.map D) hsum.neg, hexp,
    IsNilpotent.exp_mul_exp_neg_self hsum]

/-- The generator of the infinite cyclic group minus one lies in the first step of the filtration
and not in the second. -/
theorem gen_sub_one_notMem_filtration_two :
    of ℚ Z (MonoidAlgebra.of ℚ Z zGen - 1) ∈ filtration ℚ Z 1 ∧
      of ℚ Z (MonoidAlgebra.of ℚ Z zGen - 1) ∉ filtration ℚ Z 2 := by
  refine ⟨?_, fun h => ?_⟩
  · change Ideal.Quotient.mk (augIdeal ℚ Z ^ 1) (MonoidAlgebra.of ℚ Z zGen - 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, RingHom.mem_ker]
    simp
  · change Ideal.Quotient.mk (augIdeal ℚ Z ^ 2) (MonoidAlgebra.of ℚ Z zGen - 1) = 0 at h
    have h2 := congrArg (expLevel 2) h
    rw [map_zero] at h2
    change expHom 2 (MonoidAlgebra.of ℚ Z zGen - 1) = 0 at h2
    rw [map_sub, map_one, expHom_gen, sub_eq_zero] at h2
    have h3 := eq_zero_of_exp_eq_one ⟨2, t_pow 2⟩ h2
    rw [t, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h3
    have := Polynomial.natDegree_le_of_dvd h3 Polynomial.X_ne_zero
    simp at this

/-- The generator of the infinite cyclic group minus one is not primitive. -/
theorem gen_sub_one_notMem_malcevLie :
    of ℚ Z (MonoidAlgebra.of ℚ Z zGen - 1) ∉ malcevLie ℚ Z := by
  intro h
  change comul ℚ Z _ = includeLeft ℚ Z _ + includeRight ℚ Z _ at h
  simp only [map_sub, map_one, comul_of, includeLeft_of, includeRight_of, ← map_mul,
    Prod.mk_mul_mk, one_mul, mul_one] at h
  have h2 := congrArg (map ℚ ((MonoidHom.id Z).coprod (MonoidHom.id Z))) h
  simp only [map_sub, map_add, map_one, map_of, MonoidHom.coprod_apply, MonoidHom.id_apply,
    one_mul, mul_one] at h2
  have h3 := congrArg (fun x => expLevel 3 (proj ℚ Z 3 x)) h2
  simp only [map_sub, map_add, map_one, map_mul, proj_of] at h3
  change expHom 3 _ * expHom 3 _ - 1 = (expHom 3 _ - 1) + (expHom 3 _ - 1) at h3
  rw [expHom_gen, IsNilpotent.exp_eq_sum (t_pow 3)] at h3
  simp [Finset.sum_range_succ, Nat.factorial] at h3
  have h4 : t 3 ^ 2 = 0 := by
    have h5 := t_pow 3
    have e1 : ((2⁻¹ : ℚ) • (t 3 ^ 2) : Trunc 3) = algebraMap ℚ (Trunc 3) 2⁻¹ * t 3 ^ 2 := by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (t 3 ^ 2)
      rw [← hb]
      change Ideal.Quotient.mk _ ((2⁻¹ : ℚ) • b) = _
      rw [Polynomial.smul_eq_C_mul, map_mul]
      rfl
    rw [e1] at h3
    generalize algebraMap ℚ (Trunc 3) 2⁻¹ = a at h3
    linear_combination h3 - (2 * a + a ^ 2 * t 3) * h5
  rw [t, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h4
  have := Polynomial.natDegree_le_of_dvd h4 (pow_ne_zero _ Polynomial.X_ne_zero)
  simp at this

end

end Group.GroupAlgebraCompletion.Sanity
