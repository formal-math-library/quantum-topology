import Canon.DAHA.TypeA.Polynomial
import Canon.Lemmas.DAHA.TypeA.EvaluationSymmetry
import Canon.Lemmas.DAHA.TypeA.StableDunkl
import Canon.Lemmas.DAHA.TypeA.WeightFaithful
import Canon.Lemmas.DAHA.TypeA.WeightLattice
import Canon.Lemmas.DAHA.TypeA.WeightReverse
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the polynomial representation and the evaluation

`X_i` acts by multiplication, `1` is an eigenvector of the `Y_i` with eigenvalues `t^(ρ_i)`,
`{f(X)} = f(t^(-ρ))`, and the representation on the weight lattice is the quotient of the one on
all Laurent polynomials.  The relations (iii)–(v) of Cherednik hold for the `X_b`, the operator
`T_0 = π T_n π⁻¹` is the Demazure–Lusztig operator of `X_0 = q X_θ⁻¹`, and the values of `X`, `T`,
`π`, `Y` are given on the classes modulo `X_1 ⋯ X_N = 1`.

On the weight lattice the actions of the `X_b`, `π` and the `T_i` fix the representation
(`weightPolynomialRep_recipe`), it is induced from the character of `1` on the subalgebra of the
`T_i` and `Y_i` (`weightPolynomialRep_induced`, `weightPolynomialRep_universal`), and `X_1` is a
joint eigenvector of the `Y_i`.
-/

namespace DAHA.TypeA.PolynomialSanity

variable {K : Type*} [Field K] {n : ℕ}

/-- `X_(i+1)` acts by multiplication. -/
theorem polynomialRep_x (q e v : Kˣ) (i : ℕ) (hi : i ≤ n) (f : Laurent K n) :
    scaledRep n q e v (x i : (ScaledAlgebra n q e v)ˣ) f = mon (eps ⟨i, by omega⟩) * f := by
  obtain ⟨hx, -, ht⟩ := polynomialRep_units n q e v
  refine Eq.trans ?_ (lift_apply v i hi f)
  rw [← hx, ← show _ = heckeUnit v from funext ht]
  exact LinearMap.congr_fun (congrArg Units.val (Words.map_lift
    (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n)))
    tUnit xUnit i)) f

/-- `π` acts by the shift and `T_(i+1)` by the Demazure–Lusztig operator. -/
theorem polynomialRep_generators (q e v : Kˣ) (i : Fin n) (f : Laurent K n) :
    scaledRep n q e v (piUnit : (ScaledAlgebra n q e v)ˣ) f = scaledShift q e f ∧
      scaledRep n q e v (tUnit i : (ScaledAlgebra n q e v)ˣ) f = demazureLusztig v i f := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q e v
  refine ⟨LinearMap.congr_fun (congrArg Units.val hp) f, ?_⟩
  refine (LinearMap.congr_fun (congrArg Units.val (ht i)) f).trans ?_
  rw [heckeUnit_apply v i.2]

/-- The operators fix the constants up to `t^(1/2)`. -/
theorem demazureLusztig_one (v : Kˣ) (i : Fin n) :
    demazureLusztig v i (1 : Laurent K n) = (v : K) • 1 := by
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero i)) ?_
  rw [demazureLusztig_spec]
  simp [smul_sub]

/-- The constant `1` is an eigenvector of `Y_(i+1)`, with eigenvalue `t^((n - 2 i) / 2)`. -/
theorem y_one (q e v : Kˣ) (i : ℕ) (hi : i ≤ n) :
    scaledRep n q e v (y i : (ScaledAlgebra n q e v)ˣ) 1 =
      ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) • 1 := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q e v
  let Φ := Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
  have down : ∀ k ≤ n, (Φ (Words.down tUnit k)).val (1 : Laurent K n) = ((v ^ k : Kˣ) : K) • 1 := by
    intro k hk
    induction k with
    | zero => simp [Words.down, Φ]
    | succ k ih =>
      rw [Words.down, map_mul, Units.val_mul, Module.End.mul_apply, ih (by omega), map_smul,
        show Φ (tUnit k) = heckeUnit v k from ht k, heckeUnit_apply v (by omega),
        demazureLusztig_one, smul_smul, pow_succ, Units.val_mul]
  have one : scaledShift q e (1 : Laurent K n) = 1 := map_one _
  show (Φ (y i)).val 1 = _
  induction i with
  | zero =>
    rw [y, map_mul, Units.val_mul, Module.End.mul_apply, down n le_rfl, map_smul,
      show Φ piUnit = shiftUnit q e from hp, shiftUnit_apply, one]
    simp
  | succ i ih =>
    have inv : ∀ c : Kˣ, (Φ (tUnit i)⁻¹).val ((c : K) • (1 : Laurent K n)) =
        ((c * v⁻¹ : Kˣ) : K) • 1 := by
      intro c
      rw [map_smul, map_inv]
      have h : (Φ (tUnit i)).val (1 : Laurent K n) = (v : K) • 1 := by
        rw [show Φ (tUnit i) = heckeUnit v i from ht i, heckeUnit_apply v (by omega),
          demazureLusztig_one]
      have h' := congrArg ((Φ (tUnit i))⁻¹.val) h
      rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h'
      conv_lhs => arg 2; rw [show (Φ (tUnit i))⁻¹.val 1 = (↑v⁻¹ : K) • (1 : Laurent K n) by
        conv_rhs => rw [h', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]]
      rw [smul_smul, Units.val_mul]
    rw [y, map_mul, map_mul, Units.val_mul, Units.val_mul, Module.End.mul_apply,
      Module.End.mul_apply, show (Φ (tUnit i)⁻¹).val (1 : Laurent K n) =
        ((1 * v⁻¹ : Kˣ) : K) • 1 by simpa using inv 1, map_smul, ih (by omega), smul_smul,
      ← Units.val_mul, inv]
    congr 2
    rw [one_mul, show (n : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = -1 + ((n : ℤ) - 2 * i) + -1 by
      push_cast; ring, zpow_add, zpow_add, zpow_neg_one]

/-- The monomial of a unit vector in the algebra is the generator `X_(j+1)`. -/
theorem xMonomial_eps (q e v : Kˣ) (j : Fin (n + 1)) :
    xMonomial (Multiplicative.ofAdd (eps j)) = (x j : (ScaledAlgebra n q e v)ˣ) := by
  simp only [xMonomial, MonoidHom.comp_apply]
  rw [show (MulEquiv.piMultiplicative fun _ : Fin (n + 1) => ℤ).toMonoidHom
      (Multiplicative.ofAdd (eps j)) = Pi.mulSingle j (Multiplicative.ofAdd 1) from ?_,
    MonoidHom.noncommPiCoprod_mulSingle]
  · simp
  · funext k
    by_cases hk : k = j
    · subst hk; simp [eps]
    · simp [eps, hk]

/-- `f(X)` acts by multiplication by `f`. -/
theorem polynomialRep_ofLaurent (q e v : Kˣ) (f g : Laurent K n) :
    scaledRep n q e v (scaledOfLaurent f : ScaledAlgebra n q e v) g = f * g := by
  have h : (scaledRep n q e v).comp (scaledOfLaurent (n := n) (q := q) (e := e) (v := v)) =
      Algebra.lmul K (Laurent K n) := by
    refine AddMonoidAlgebra.algHom_ext' ?_ (Subsingleton.elim _ _)
    · let F : Multiplicative (Exponent n) →* (Module.End K (Laurent K n))ˣ :=
        (Units.map (scaledRep n q e v :
          ScaledAlgebra n q e v →* Module.End K (Laurent K n))).comp xMonomial
      let G : Multiplicative (Exponent n) →* (Module.End K (Laurent K n))ˣ :=
        { toFun := fun a => monUnit a.toAdd
          map_one' := Units.ext (LinearMap.ext fun g => by simp [monUnit_apply, mon_zero])
          map_mul' := fun a b => Units.ext (LinearMap.ext fun g => by
            simp [monUnit_apply, ← mon_mul, mul_assoc]) }
      have key : F = G := by
        suffices hgen : ∀ j : Fin (n + 1),
            F (Multiplicative.ofAdd (eps j)) = G (Multiplicative.ofAdd (eps j)) by
          refine MonoidHom.ext fun a => ?_
          let H : AddSubgroup (Exponent n) := Subgroup.toAddSubgroup' (MonoidHom.eqLocus F G)
          have : a.toAdd ∈ H := by
            rw [show a.toAdd = ∑ j, a.toAdd j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
            exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hgen j) _
          exact this
        intro j
        refine Units.ext (LinearMap.ext fun g => ?_)
        have hx := xMonomial_eps q e v j
        show (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
          (xMonomial (Multiplicative.ofAdd (eps j)))).val g = mon (eps j) * g
        rw [hx]
        exact polynomialRep_x q e v j (Nat.le_of_lt_succ j.2) g
      refine MonoidHom.ext fun a => LinearMap.ext fun g => ?_
      have h := LinearMap.congr_fun (congrArg Units.val (DFunLike.congr_fun key a)) g
      simpa [scaledOfLaurent, mon, F, G, monUnit_apply] using h
  exact LinearMap.congr_fun (AlgHom.congr_fun h f) g

/-- `{f(X)} = f(t^(-ρ))`. -/
theorem evaluation_ofLaurent (q e v : Kˣ) (f : Laurent K n) :
    scaledEvaluation n q e v (scaledOfLaurent f) = evalRho v f := by
  simp [scaledEvaluation, polynomialRep_ofLaurent]

/-- The element `X_a` of a monomial. -/
theorem ofLaurent_mon (q e v : Kˣ) (a : Exponent n) :
    (scaledOfLaurent (mon a) : ScaledAlgebra n q e v) =
      (xMonomial (Multiplicative.ofAdd a) : (ScaledAlgebra n q e v)ˣ) := by
  simp [scaledOfLaurent, mon]

/-- In the algebra of `GL_N` each element `f(X)` acts by multiplication by `f`, its evaluation is
`f(t^(-ρ))`, and the monomial of `ε_1` gives the generator `X_1`. -/
theorem ofLaurent_gl (q v : Kˣ) (f g : Laurent K n) :
    polynomialRep n q v (ofLaurent f) g = f * g ∧ evaluation n q v (ofLaurent f) = evalRho v f ∧
      (ofLaurent (mon (eps 0)) : Algebra n q v) = ((xUnit : (Algebra n q v)ˣ) : Algebra n q v) :=
  ⟨polynomialRep_ofLaurent q 1 v f g, evaluation_ofLaurent q 1 v f, by
    have h := xMonomial_eps q 1 v (0 : Fin (n + 1))
    rw [show x ((0 : Fin (n + 1)) : ℕ) = (xUnit : (Algebra n q v)ˣ) from Words.lift_zero _ _] at h
    exact (ofLaurent_mon q 1 v (eps 0)).trans (congrArg Units.val h)⟩

/-- An additive subgroup with all unit vectors weighted by an exponent contains the exponent. -/
theorem mem_of_eps_mem (H : AddSubgroup (Exponent n)) (a : Exponent n)
    (h : ∀ j, a j ≠ 0 → eps j ∈ H) : a ∈ H := by
  rw [show a = ∑ j, a j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (a j) 0 with h0 | h0
  · simp [h0]
  · exact AddSubgroup.zsmul_mem _ (h j h0) _

/-- Relation (v): `π X_b π⁻¹ = X_(π(b))`, with the factor `e^(b_1 + ⋯ + b_N) q^(-b_N)`. -/
theorem pi_mul_ofLaurent (q e v : Kˣ) (a : Exponent n) :
    ((piUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * scaledOfLaurent (mon a) =
      ((e ^ (∑ j, a j) * q ^ (-a (Fin.last n)) : Kˣ) : K) •
        (scaledOfLaurent (mon (rotate n a)) * ((piUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) := by
  let F : Multiplicative (Exponent n) →* (ScaledAlgebra n q e v)ˣ :=
    (MulAut.conj piUnit).toMonoidHom.comp xMonomial
  let G : Multiplicative (Exponent n) →* (ScaledAlgebra n q e v)ˣ :=
    { toFun := fun b => scalar _ (shiftScalar q e b.toAdd) *
        xMonomial (Multiplicative.ofAdd (rotate n b.toAdd))
      map_one' := by simp [shiftScalar_zero, scalar]
      map_mul' := fun b c => by
        rw [toAdd_mul, shiftScalar_add, map_add, ofAdd_add, map_mul, scalar, scalar, scalar,
          map_mul]
        exact Commute.mul_mul_mul_comm (scalar_central _ _) _ _ }
  let H : AddSubgroup (Exponent n) := Subgroup.toAddSubgroup' (MonoidHom.eqLocus F G)
  have ha : a ∈ H := mem_of_eps_mem H a fun j _ => by
    show piUnit * xMonomial (Multiplicative.ofAdd (eps j)) * piUnit⁻¹ =
      scalar _ (shiftScalar q e (eps j)) * xMonomial (Multiplicative.ofAdd (rotate n (eps j)))
    rw [rotate_eps, shiftScalar_eps, xMonomial_eps, xMonomial_eps, mul_inv_eq_iff_eq_mul, x, x,
      coe_finRotate]
    split_ifs with h
    · subst h
      simpa [Words.lift_zero] using rels.p_last
    · exact rels.p_lift (Fin.val_lt_last h)
  have h1 : piUnit * xMonomial (Multiplicative.ofAdd a) =
      scalar (ScaledAlgebra n q e v) (shiftScalar q e a) *
        xMonomial (Multiplicative.ofAdd (rotate n a)) * piUnit :=
    mul_inv_eq_iff_eq_mul.1 ha
  rw [ofLaurent_mon, ofLaurent_mon, ← Units.val_mul, ← Units.val_mul, h1, mul_assoc,
    Units.val_mul, ← shiftScalar, Algebra.smul_def]
  rfl

/-- In the algebra of `GL_N`, `π X_j = X_(j+1) π` and `π X_N = q⁻¹ X_1 π`. -/
theorem pi_mul_ofLaurent_eps (q v : Kˣ) (j : Fin (n + 1)) :
    ((piUnit : (Algebra n q v)ˣ) : Algebra n q v) * ofLaurent (mon (eps j)) =
      (if j = Fin.last n then ((q⁻¹ : Kˣ) : K) else 1) •
        (ofLaurent (mon (eps (finRotate (n + 1) j))) *
          ((piUnit : (Algebra n q v)ˣ) : Algebra n q v)) := by
  refine (pi_mul_ofLaurent q 1 v (eps j)).trans ?_
  rw [rotate_eps]
  congr 1
  by_cases h : j = Fin.last n
  · simp [h, eps]
  · simp [h, eps, Ne.symm h]

/-- Relation (iv): `T_i X_b = X_b T_i` for `(b, α_i) = 0`. -/
theorem t_mul_ofLaurent (q e v : Kˣ) (i : Fin n) (a : Exponent n)
    (ha : a i.castSucc = a i.succ) :
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * scaledOfLaurent (mon a) =
      scaledOfLaurent (mon a) * ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  let H : AddSubgroup (Exponent n) := Subgroup.toAddSubgroup'
    ((Subgroup.centralizer {(tUnit i : (ScaledAlgebra n q e v)ˣ)}).comap xMonomial)
  have hH : ∀ b, Commute (tUnit i : (ScaledAlgebra n q e v)ˣ) (xMonomial (Multiplicative.ofAdd b)) →
      b ∈ H := fun b hb => Subgroup.mem_centralizer_singleton_iff.2 hb.symm.eq
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have hpair : eps i.castSucc + eps i.succ ∈ H := hH _ <| by
    rw [ofAdd_add, map_mul, xMonomial_eps, xMonomial_eps]
    have hx := rels.lift_comm (n := n) (t := (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ))
      (i := (i : ℕ)) (j := (i : ℕ) + 1) (by omega) (by omega)
    simp only [Fin.val_castSucc, Fin.val_succ, x]
    rw [Words.lift_succ] at hx ⊢
    generalize (tUnit i : (ScaledAlgebra n q e v)ˣ) = T at hx ⊢
    generalize Words.lift (tUnit (n := n) (q := q) (e := e) (v := v)) xUnit (i : ℕ) = L at hx ⊢
    show T * (L * (T * L * T)) = L * (T * L * T) * T
    calc T * (L * (T * L * T)) = (T * L * T) * L * T := by group
      _ = L * (T * L * T) * T := by rw [hx.eq]
  have hrest : a - a i.castSucc • (eps i.castSucc + eps i.succ) ∈ H := by
    refine mem_of_eps_mem H _ fun j hj => hH _ ?_
    rw [xMonomial_eps]
    have h1 : j ≠ i.castSucc := by rintro rfl; simp [eps, hne] at hj
    have h2 : j ≠ i.succ := by rintro rfl; simp [eps, hne.symm, ha] at hj
    exact rels.t_lift i.2 (Nat.le_of_lt_succ j.2) (fun h => h1 (Fin.ext h))
      (fun h => h2 (Fin.ext h))
  have hmem : a ∈ H := by
    simpa using H.add_mem hrest (H.zsmul_mem hpair (a i.castSucc))
  rw [ofLaurent_mon, ← Units.val_mul, ← Units.val_mul]
  exact congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 hmem).symm

/-- Relation (iii): `T_i X_b = X_b X_(α_i)⁻¹ T_i⁻¹` for `(b, α_i) = 1`. -/
theorem t_mul_ofLaurent_of_one (q e v : Kˣ) (i : Fin n) (a : Exponent n)
    (ha : a i.castSucc = a i.succ + 1) :
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * scaledOfLaurent (mon a) =
      scaledOfLaurent (mon (a - root i)) * (↑(tUnit i : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have hc := t_mul_ofLaurent q e v i (a - eps i.castSucc)
    (by simp [eps, hne.symm, ha])
  rw [ofLaurent_mon, ← Units.val_mul, ← Units.val_mul] at hc
  have hc' : Commute (tUnit i : (ScaledAlgebra n q e v)ˣ)
      (xMonomial (Multiplicative.ofAdd (a - eps i.castSucc))) := Units.ext hc
  rw [ofLaurent_mon, ofLaurent_mon, ← Units.val_mul, ← Units.val_mul]
  refine congrArg Units.val ?_
  rw [show a = eps i.castSucc + (a - eps i.castSucc) by abel,
    show eps i.castSucc + (a - eps i.castSucc) - root i = eps i.succ + (a - eps i.castSucc) by
      rw [root]; abel]
  simp only [ofAdd_add, map_mul, xMonomial_eps, Fin.val_castSucc, Fin.val_succ, x,
    Words.lift_succ]
  generalize (xMonomial (Multiplicative.ofAdd (a - eps i.castSucc)) :
    (ScaledAlgebra n q e v)ˣ) = C at hc' ⊢
  generalize (tUnit i : (ScaledAlgebra n q e v)ˣ) = T at hc' ⊢
  generalize Words.lift (tUnit (n := n) (q := q) (e := e) (v := v)) xUnit (i : ℕ) = L
  calc T * (L * C) = T * L * (T * C) * T⁻¹ := by rw [hc'.eq]; group
    _ = T * L * T * C * T⁻¹ := by group

/-- The operator `T_0 = π T_n π⁻¹` is the Demazure–Lusztig operator of `X_0 = q X_θ⁻¹`, with
`s_0 X_b = q^(b, θ) X_b X_θ^(-(b, θ))`. -/
theorem polynomialRep_tZero (q e v : Kˣ) (m : ℕ) (a : Exponent (m + 1)) :
    let d : ℤ := a 0 - a (Fin.last (m + 1))
    let z : Laurent K (m + 1) := (q : K) • mon (eps (Fin.last (m + 1)) - eps 0) - 1
    let s : Laurent K (m + 1) :=
      ((q ^ d : Kˣ) : K) • mon (a - d • (eps 0 - eps (Fin.last (m + 1))))
    z * scaledRep (m + 1) q e v
        ((piUnit * tUnit m * piUnit⁻¹ : (ScaledAlgebra (m + 1) q e v)ˣ) : ScaledAlgebra (m + 1) q e v)
        (mon a) = (v : K) • (z * s) + ((v : K) - ↑v⁻¹) • (s - mon a) := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units (m + 1) q e v
  set k : Fin (m + 1) := Fin.last m
  obtain ⟨b, hb⟩ : ∃ b, rotate (m + 1) b = a := ⟨_, (rotate (m + 1)).apply_symm_apply a⟩
  have hc : scaledShift q e (((↑(shiftScalar q e b)⁻¹ : K)) • mon b) = (mon a : Laurent K (m + 1)) := by
    rw [map_smul, shift_mon, hb, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]
  have hT : scaledRep (m + 1) q e v
      ((piUnit * tUnit m * piUnit⁻¹ : (ScaledAlgebra (m + 1) q e v)ˣ) : ScaledAlgebra (m + 1) q e v) (mon a) =
      scaledShift q e (demazureLusztig v k (((↑(shiftScalar q e b)⁻¹ : K)) • mon b)) := by
    have hi : scaledRep (m + 1) q e v
        ((piUnit⁻¹ : (ScaledAlgebra (m + 1) q e v)ˣ) : ScaledAlgebra (m + 1) q e v) (mon a) =
        ((↑(shiftScalar q e b)⁻¹ : K)) • mon b := by
      rw [← hc]
      have h := congrArg Units.val (show Units.map (scaledRep (m + 1) q e v :
        ScaledAlgebra (m + 1) q e v →* Module.End K (Laurent K (m + 1))) piUnit⁻¹ =
          (shiftUnit q e)⁻¹ by rw [map_inv, hp])
      exact (LinearMap.congr_fun h _).trans ((scaledShift q e).symm_apply_apply _)
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hi, (polynomialRep_generators q e v k _).1]
    congr 1
    exact (polynomialRep_generators q e v k _).2
  have hz : scaledShift q e (mon (root k)) =
      (q : K) • (mon (eps (Fin.last (m + 1)) - eps 0) : Laurent K (m + 1)) := by
    rw [shift_mon, root, map_sub, rotate_eps, rotate_eps]
    have e1 : finRotate (m + 1 + 1) k.castSucc = Fin.last (m + 1) := by
      ext; simp [k]
    have e2 : finRotate (m + 1 + 1) k.succ = 0 := by simp [k, Fin.succ_last]
    rw [e1, e2]
    congr 2
    have hsum : ∀ j : Fin (m + 1 + 1), ∑ x, eps j x = 1 := fun j => by simp [eps]
    have hne : k.castSucc ≠ Fin.last (m + 1) := by simp [k, Fin.ext_iff]
    simp [shiftScalar, Finset.sum_sub_distrib, hsum]
    simp [eps, hne.symm, show k.succ = Fin.last (m + 1) from Fin.succ_last m]
  have hs : scaledShift q e (simpleSwap k (((↑(shiftScalar q e b)⁻¹ : K)) • mon b)) =
      ((q ^ (a 0 - a (Fin.last (m + 1))) : Kˣ) : K) •
        (mon (a - (a 0 - a (Fin.last (m + 1))) • (eps 0 - eps (Fin.last (m + 1)))) :
          Laurent K (m + 1)) := by
    have a0 : a 0 = b (Fin.last (m + 1)) := by
      rw [← hb]; show b ((finRotate (m + 1 + 1)).symm 0) = _
      congr 1
    have al : a (Fin.last (m + 1)) = b k.castSucc := by
      rw [← hb]; show b ((finRotate (m + 1 + 1)).symm _) = _
      congr 1; rw [Equiv.symm_apply_eq]; ext; simp [k]
    have hne : k.castSucc ≠ Fin.last (m + 1) := by simp [k, Fin.ext_iff]
    have hsw : swapExponent k b =
        b + (b (Fin.last (m + 1)) - b k.castSucc) • (eps k.castSucc - eps (Fin.last (m + 1))) := by
      funext j
      show b (Equiv.swap k.castSucc k.succ j) = _
      rw [show k.succ = Fin.last (m + 1) from Fin.succ_last m]
      by_cases h1 : j = k.castSucc
      · subst h1; simp [eps, hne]
      · by_cases h2 : j = Fin.last (m + 1)
        · subst h2; simp [eps, hne.symm]
        · simp [eps, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [map_smul, simpleSwap_mon, map_smul, shift_mon, smul_smul, hsw, map_add, map_zsmul,
      map_sub, rotate_eps, rotate_eps, hb, ← Units.val_mul]
    have e1 : finRotate (m + 1 + 1) k.castSucc = Fin.last (m + 1) := by
      ext; simp [k]
    have e2 : finRotate (m + 1 + 1) (Fin.last (m + 1)) = 0 := by simp
    rw [e1, e2, a0, al]
    congr 2
    · rw [inv_mul_eq_iff_eq_mul, shiftScalar_add]
      congr 1
      simp [shiftScalar, eps, hne.symm, Pi.single_apply, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    · rw [smul_sub, smul_sub]
      abel
  intro d z s
  simp only [d, z, s]
  generalize ((↑(shiftScalar q e b)⁻¹ : K) • mon b : Laurent K (m + 1)) = g at hT hc hs
  have h := congrArg (scaledShift q e) (demazureLusztig_spec v k g)
  simp only [map_mul, map_sub, map_one, map_add, map_smul, hz, hc, hs] at h
  rw [hT]
  exact h

/-- `{Y_(i+1)} = t^((n - 2 i) / 2)`. -/
theorem evaluation_y (q e v : Kˣ) (i : ℕ) (hi : i ≤ n) :
    scaledEvaluation n q e v (y i : (ScaledAlgebra n q e v)ˣ) = ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) := by
  simp [scaledEvaluation, y_one q e v i hi]

/-- In the algebra of `GL_N` the generator `π` acts by the inverse of `γ`, `T_(i+1)` by the
Demazure–Lusztig operator and `X_(j+1)` by multiplication, and `1` is an eigenvector of `Y_(j+1)`. -/
theorem polynomialRep_gl (q v : Kˣ) (i : Fin n) (f : Laurent K n) :
    polynomialRep n q v (piUnit : (Algebra n q v)ˣ) f = (shift q).symm f ∧
      polynomialRep n q v (tUnit i : (Algebra n q v)ˣ) f = demazureLusztig v i f ∧
      (∀ j : Fin (n + 1),
        polynomialRep n q v (x j : (Algebra n q v)ˣ) f = mon (eps j) * f) ∧
      ∀ j ≤ n, polynomialRep n q v (y j : (Algebra n q v)ˣ) 1 =
        ((v ^ ((n : ℤ) - 2 * j) : Kˣ) : K) • 1 :=
  ⟨by rw [← scaledShift_one]; exact (polynomialRep_generators q 1 v i f).1,
    (polynomialRep_generators q 1 v i f).2,
    fun j => polynomialRep_x q 1 v j (Nat.le_of_lt_succ j.2) f, fun j hj => y_one q 1 v j hj⟩

/-- In the algebra of `GL_N`, for the exponents of `(b, α_i) = 0` the elements `T_i` and `X_b`
commute, and for those of `(b, α_i) = 1` one has `T_i X_b = X_b X_(α_i)⁻¹ T_i⁻¹`. -/
theorem ofLaurent_relations (q v : Kˣ) (i : Fin n) (b : Exponent n) :
    let T : (Algebra n q v)ˣ := tUnit i
    (b i.castSucc = b i.succ →
      (T : Algebra n q v) * ofLaurent (mon b) = ofLaurent (mon b) * (T : Algebra n q v)) ∧
      (b i.castSucc = b i.succ + 1 →
        (T : Algebra n q v) * ofLaurent (mon b) =
          ofLaurent (mon (b - root i)) * (↑T⁻¹ : Algebra n q v)) :=
  ⟨t_mul_ofLaurent q 1 v i b, t_mul_ofLaurent_of_one q 1 v i b⟩

/-- A concrete value: `{X_1} = 1/2` in two variables at `t^(1/2) = 2`. -/
theorem evaluation_value :
    evaluation 1 (1 : ℚˣ) (Units.mk0 2 two_ne_zero)
      (x 0 : (Algebra 1 (1 : ℚˣ) (Units.mk0 2 two_ne_zero))ˣ) = 1 / 2 := by
  simp [scaledEvaluation, polynomialRep_x _ _ _ 0 (Nat.zero_le 1), evalRho, mon, rhoScalar, eps,
    Fin.sum_univ_two]

/-- The representation on the weight lattice is induced by the representation on all Laurent
polynomials. -/
theorem weightPolynomialRep_mk (u v : Kˣ) (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)
    (f : Laurent K n) :
    weightPolynomialRep n u v (toWeight n u v a) (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (scaledRep n _ _ v a f) := by
  refine (LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ a) _).trans ?_
  rfl

/-- On the weight lattice the evaluation agrees with that on all Laurent polynomials. -/
theorem weightEvaluation_toWeight (u v : Kˣ) (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    weightEvaluation n u v (toWeight n u v a) = scaledEvaluation n _ _ v a := by
  simp only [weightEvaluation, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply, weightPolynomialRep_mk]
  rfl

/-- On the classes: `X_(i+1)` multiplies, `π X_(j+1) = q^(1/N) X_(j+2)` for `j + 1 < N`, `T` fixes
`1` up to `t^(1/2)`, and `1` is an eigenvector of the `Y`. -/
theorem weightPolynomialRep_values (u v : Kˣ) (i : Fin (n + 1)) (j : Fin n) (f : Laurent K n) :
    weightPolynomialRep n u v
        (toWeight n u v (x i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ))
        (Submodule.Quotient.mk f) = Submodule.Quotient.mk (mon (eps i) * f) ∧
      weightPolynomialRep n u v
        (toWeight n u v (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ))
        (Submodule.Quotient.mk (mon (eps j.castSucc))) =
        ((u ^ 2 : Kˣ) : K) • Submodule.Quotient.mk (mon (eps j.succ)) ∧
      weightPolynomialRep n u v
        (toWeight n u v (tUnit j : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ))
        (Submodule.Quotient.mk 1) = (v : K) • Submodule.Quotient.mk 1 ∧
      weightPolynomialRep n u v
        (toWeight n u v (y i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ))
        (Submodule.Quotient.mk 1) =
        ((v ^ ((n : ℤ) - 2 * (i : ℕ)) : Kˣ) : K) • Submodule.Quotient.mk 1 := by
  simp only [weightPolynomialRep_mk, ← Submodule.Quotient.mk_smul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply congrArg Submodule.Quotient.mk
  · exact polynomialRep_x _ _ _ i (Nat.le_of_lt_succ i.2) f
  · rw [(polynomialRep_generators _ _ _ j _).1, shift_mon, shiftScalar_eps, rotate_eps,
      if_neg (Fin.castSucc_lt_last j).ne]
    congr 3
    ext
    simp
  · rw [(polynomialRep_generators _ _ _ j _).2, demazureLusztig_one]
  · exact y_one _ _ _ i (Nat.le_of_lt_succ i.2)

/-- On classes the evaluation is the value at `t^(-ρ)`. -/
theorem weightEvalRho_mk (v : Kˣ) (f : Laurent K n) :
    weightEvalRho v (Ideal.Quotient.mk (weightIdeal K n) f) = evalRho v f :=
  rfl

/-- The value of the class `1` is `1`. -/
theorem weightEvalRho_one (v : Kˣ) : weightEvalRho v (1 : WeightLaurent K n) = 1 :=
  (weightEvalRho_mk v 1).trans (map_one _)

/-- In two variables at `q^(1/4) = 2`: `π X_1 = 4 X_1⁻¹` on the classes, not `X_1⁻¹`. -/
theorem weightPolynomialRep_pi_value :
    let u : ℚˣ := Units.mk0 2 two_ne_zero
    let w : WeightLaurent ℚ 1 := weightPolynomialRep 1 u 1
      (toWeight 1 u 1 (piUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) 1)ˣ))
      (Submodule.Quotient.mk (mon ![1, 0]))
    w = (4 : ℚ) • Submodule.Quotient.mk (mon ![-1, 0]) ∧
      w ≠ Submodule.Quotient.mk (mon ![-1, 0]) := by
  intro u w
  have h : w = (4 : ℚ) • Submodule.Quotient.mk (mon ![-1, 0]) := by
    show weightPolynomialRep 1 u 1 _ _ = _
    rw [show (mon ![1, 0] : Laurent ℚ 1) = mon (eps (0 : Fin 1).castSucc) from
      congrArg mon (funext fun k => by fin_cases k <;> simp [eps]),
      (weightPolynomialRep_values (n := 1) u 1 0 0 1).2.1]
    congr 1
    refine (Submodule.Quotient.eq _).2 ⟨mon ![-1, 0], ?_⟩
    rw [LinearMap.mulLeft_apply, sub_mul, one_mul, mon_mul]
    congr 2
    funext k
    fin_cases k <;> simp [eps]
  refine ⟨h, fun h1 => ?_⟩
  rw [h] at h1
  have h2 := congrArg (weightEvalRho (1 : ℚˣ)) h1
  simp [weightEvalRho_mk, evalRho, mon, rhoScalar] at h2

/-- On the weight lattice `π^k` carries `X_(ω_1)` to `q^(k/N) X_(k+1)` for `k < N`. -/
theorem weight_pi_pow_apply (u v : Kˣ) (k : ℕ) (hk : k < n + 1) :
    weightPolynomialRep n u v
        ((Units.map (toWeight n u v : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →*
          WeightAlgebra n u v) piUnit ^ k : (WeightAlgebra n u v)ˣ) : WeightAlgebra n u v)
        (Submodule.Quotient.mk (mon (eps 0))) =
      ((u ^ (2 * k) : Kˣ) : K) • Submodule.Quotient.mk (mon (eps ⟨k, hk⟩)) := by
  rw [← map_pow, Units.coe_map, MonoidHom.coe_coe, weightPolynomialRep_mk,
    ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk ?_
  have h := shiftUnit_pow_eps (u ^ (2 * (n + 1))) (u ^ 2) (0 : Fin (n + 1)) k
  have hd : ((0 : Fin (n + 1)) : ℕ) + k = k := Nat.zero_add k
  simp only [hd, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, pow_zero, mul_one, ← pow_mul] at h
  rw [← h, ← (polynomialRep_units n _ _ v).2.1, ← map_pow]
  rfl

/-- Cherednik's group `Π ≅ P/Q` of order `N`: on the weight lattice `π^k` carries `X_(ω_1)` to
`q^(k/N)` times the class of `X_(k+1)` for `k < N`, `π^N = 1`, and no smaller positive power is
`1`. -/
theorem weight_pi_order :
    (∀ (u v : Kˣ) (k : ℕ) (hk : k < n + 1),
      let P := Units.map (toWeight n u v : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v) piUnit
      P ^ (n + 1) = 1 ∧
        weightPolynomialRep n u v ((P ^ k : (WeightAlgebra n u v)ˣ) : WeightAlgebra n u v)
            (Submodule.Quotient.mk (mon (eps 0))) =
          ((u ^ (2 * k) : Kˣ) : K) • Submodule.Quotient.mk (mon (eps ⟨k, hk⟩))) ∧
      ∀ k : ℕ, 0 < k → k < n + 1 →
        let v : ℚˣ := Units.mk0 2 two_ne_zero
        (Units.map (toWeight n (1 : ℚˣ) v : ScaledAlgebra n ((1 : ℚˣ) ^ (2 * (n + 1))) ((1 : ℚˣ) ^ 2) v →*
          WeightAlgebra n (1 : ℚˣ) v) piUnit) ^ k ≠ 1 := by
  refine ⟨fun u v k hk => ⟨?_, weight_pi_pow_apply u v k hk⟩, fun k hk0 hk h => ?_⟩
  · rw [← map_pow]
    exact (toWeight_one n u v).2
  have h' := weight_pi_pow_apply (1 : ℚˣ) (Units.mk0 2 two_ne_zero) k hk
  rw [h, Units.val_one, map_one, Module.End.one_apply] at h'
  have h'' := congrArg (weightEvalRho (Units.mk0 (2 : ℚ) two_ne_zero)) h'
  simp [weightEvalRho_mk, evalRho, mon, rhoScalar, eps, Pi.single_apply] at h''
  rw [← zpow_natCast, ← zpow_neg] at h''
  have := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h''
  omega

/-- In `K[P]` an element `c X_b - 1` with a weight `b ≠ 0` can be cancelled. -/
theorem weight_mon_cancel {b : Exponent n} (hb : ∃ i j, b i ≠ b j) (c : K) {f g : WeightLaurent K n}
    (h : (c • Ideal.Quotient.mk (weightIdeal K n) (mon b) - 1) * f =
      (c • Ideal.Quotient.mk (weightIdeal K n) (mon b) - 1) * g) : f = g := by
  have : IsDomain (WeightLaurent K n) :=
    (weightLaurentEquiv (K := K) (n := n)).toMulEquiv.isDomain _
  refine mul_left_cancel₀ (fun h0 => ?_) h
  have hw : weightCoords n b ≠ 0 := fun hw => by
    obtain ⟨m, hm⟩ := weightCoords_eq_iff.1 (hw.trans (map_zero (weightCoords n)).symm)
    obtain ⟨i, j, hij⟩ := hb
    have hi := congrFun hm i
    have hj := congrFun hm j
    simp only [Pi.zero_apply, Pi.add_apply] at hi hj
    omega
  have h1 := congrArg (fun f => (weightLaurentEquiv f).coeff 0) h0
  simp only [map_sub, map_smul, map_one, map_zero,
    show weightLaurentEquiv (Ideal.Quotient.mk (weightIdeal K n) (mon b)) =
      AddMonoidAlgebra.single (weightCoords n b) 1 from weightLaurentEquiv_mon b] at h1
  simp [AddMonoidAlgebra.one_def, hw] at h1

/-- Cherednik's recipe for the representation on `K[P]`: `X_a` multiplies, `π` sends `X_b` to
`q^((ω_n, b)) X_(π(b))` with `(ω_n, b) = (b_1 + ⋯ + b_N) / N - b_N`, and `T_i` is the operator
`t^(1/2) s_i + (t^(1/2) - t^(-1/2)) (X_(α_i) - 1)⁻¹ (s_i - 1)`.  No other algebra map does this. -/
theorem weightPolynomialRep_recipe (u v : Kˣ)
    (σ : WeightAlgebra n u v →ₐ[K] Module.End K (WeightLaurent K n)) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let X : Exponent n → WeightLaurent K n := fun b => Ideal.Quotient.mk _ (mon b)
    σ = weightPolynomialRep n u v ↔
      (∀ a f, σ (toWeight n u v (scaledOfLaurent (mon a))) f = X a * f) ∧
      (∀ b, σ (toWeight n u v (piUnit : Aˣ)) (X b) =
        ((u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n))) : Kˣ) : K) • X (rotate n b)) ∧
      ∀ i b, (X (root i) - 1) * σ (toWeight n u v (tUnit i : Aˣ)) (X b) =
        (v : K) • ((X (root i) - 1) * X (swapExponent i b)) +
          ((v : K) - ↑v⁻¹) • (X (swapExponent i b) - X b) := by
  intro A X
  let I : Laurent K n →ₐ[K] WeightLaurent K n := Ideal.Quotient.mkₐ K (weightIdeal K n)
  have hX : ∀ a f, weightPolynomialRep n u v (toWeight n u v (scaledOfLaurent (mon a))) f =
      X a * f := fun a f => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    refine (weightPolynomialRep_mk u v _ f).trans ?_
    rw [polynomialRep_ofLaurent]
    exact map_mul I _ _
  have hπ : ∀ b, weightPolynomialRep n u v (toWeight n u v (piUnit : Aˣ)) (X b) =
      ((u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n))) : Kˣ) : K) • X (rotate n b) := fun b => by
    have h := LinearMap.congr_fun (congrArg Units.val
      (polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v).2.1) (mon b)
    refine (weightPolynomialRep_mk u v _ (mon b)).trans
      ((congrArg I (h.trans (shift_mon _ _ b))).trans ((map_smul I _ _).trans ?_))
    refine congrArg (fun c : Kˣ => (c : K) • X (rotate n b)) ?_
    rw [shiftScalar, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have hT : ∀ i b, (X (root i) - 1) * weightPolynomialRep n u v (toWeight n u v (tUnit i : Aˣ))
      (X b) = (v : K) • ((X (root i) - 1) * X (swapExponent i b)) +
        ((v : K) - ↑v⁻¹) • (X (swapExponent i b) - X b) := fun i b => by
    have h := congrArg I (demazureLusztig_spec v i (mon b))
    rw [simpleSwap_mon] at h
    simp only [map_mul, map_add, map_sub, map_smul, map_one] at h
    have h' := (weightPolynomialRep_mk u v (tUnit i : Aˣ) (mon b)).trans
      (congrArg I (polynomialRep_generators _ _ v i (mon b)).2)
    exact (congrArg ((X (root i) - 1) * ·) h').trans h
  refine ⟨?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · rintro rfl
    exact ⟨hX, hπ, hT⟩
  · have hs : ∀ a : WeightAlgebra n u v, (∀ c, σ a (X c) = weightPolynomialRep n u v a (X c)) →
        σ a = weightPolynomialRep n u v a := fun a h => by
      refine LinearMap.ext fun f => ?_
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
      have : σ a ∘ₗ I.toLinearMap = weightPolynomialRep n u v a ∘ₗ I.toLinearMap :=
        (AddMonoidAlgebra.basis (Exponent n) K).ext fun c => by
          rw [AddMonoidAlgebra.basis_apply]
          exact h c
      exact LinearMap.congr_fun this f
    have hx : toWeight n u v (xUnit : Aˣ) = toWeight n u v (scaledOfLaurent (mon (eps 0))) := by
      rw [ofLaurent_mon_eps]
      simp [x, Words.lift_zero]
    refine RingQuot.ringQuot_ext' K _ _ (hom_ext (hs _ fun c => ?_) (hs _ fun c => ?_)
      fun i hi => hs _ fun c => ?_)
    · show σ (toWeight n u v (xUnit : Aˣ)) _ = weightPolynomialRep n u v (toWeight n u v _) _
      rw [hx, h1, hX]
    · exact (h2 c).trans (hπ c).symm
    · refine weight_mon_cancel (b := root ⟨i, hi⟩) ⟨Fin.castSucc ⟨i, hi⟩, Fin.succ ⟨i, hi⟩, ?_⟩ 1 ?_
      · simp [root, eps, Fin.ext_iff]
      · rw [one_smul]
        exact (h3 ⟨i, hi⟩ c).trans (hT ⟨i, hi⟩ c).symm

/-- Cherednik's formula for `T_0 = π T_n π⁻¹` on `K[P]`, where `X_0 = q X_θ⁻¹` and
`s_0(X_b) = q^((b, θ)) X_b X_θ^(-(b, θ))`: the operator is
`t^(1/2) s_0 + (t^(1/2) - t^(-1/2)) (X_0 - 1)⁻¹ (s_0 - 1)`. -/
theorem weightPolynomialRep_tZero (u v : Kˣ) (m : ℕ) (b : Exponent (m + 1)) :
    let A := ScaledAlgebra (m + 1) (u ^ (2 * (m + 1 + 1))) (u ^ 2) v
    let X : Exponent (m + 1) → WeightLaurent K (m + 1) := fun b => Ideal.Quotient.mk _ (mon b)
    let q : Kˣ := u ^ (2 * (m + 1 + 1))
    let θ : Exponent (m + 1) := eps 0 - eps (Fin.last (m + 1))
    let d : ℤ := b 0 - b (Fin.last (m + 1))
    let X₀ : WeightLaurent K (m + 1) := (q : K) • X (-θ)
    let s : WeightLaurent K (m + 1) := ((q ^ d : Kˣ) : K) • X (b - d • θ)
    (X₀ - 1) * weightPolynomialRep (m + 1) u v
        (toWeight (m + 1) u v (piUnit * tUnit m * piUnit⁻¹ : Aˣ)) (X b) =
      (v : K) • ((X₀ - 1) * s) + ((v : K) - ↑v⁻¹) • (s - X b) := by
  intro A X q θ d X₀ s
  have h := congrArg (Ideal.Quotient.mkₐ K (weightIdeal K (m + 1)))
    (polynomialRep_tZero q (u ^ 2) v m b)
  simp only [map_mul, map_add, map_sub, map_smul, map_one] at h
  rw [show eps (Fin.last (m + 1)) - eps 0 = -θ from (neg_sub _ _).symm] at h
  exact (congrArg ((X₀ - 1) * ·) (weightPolynomialRep_mk u v _ (mon b))).trans h

/-- The operator `t^(1/2) s + (t^(1/2) - t^(-1/2)) (z - 1)⁻¹ (s - 1)` where `s` is the identity, a
division by `z` or a multiplication by `z`. -/
theorem solve_demazureLusztig {R : Type*} [CommRing R] [_root_.Algebra K R] (v : Kˣ) {z F s x : R}
    (hz : ∀ G, (z - 1) * F = (z - 1) * G → F = G)
    (h : (z - 1) * F = (v : K) • ((z - 1) * s) + ((v : K) - ↑v⁻¹) • (s - x)) :
    (s = x → F = (v : K) • x) ∧ (z * s = x → F = (↑v⁻¹ : K) • s) ∧
      (s = z * x → F = (v : K) • s + ((v : K) - ↑v⁻¹) • x) := by
  refine ⟨fun e => hz _ (h.trans ?_), fun e => hz _ (h.trans ?_), fun e => hz _ (h.trans ?_)⟩ <;>
    subst e <;> simp only [Algebra.smul_def, map_sub] <;> ring

/-- Values of `T_0` on `K[P]`: it multiplies `X_b` by `t^(1/2)` if `(b, θ) = 0`, and it gives
`t^(-1/2) q⁻¹ X_(b + θ)` if `(b, θ) = -1` and `t^(1/2) q X_(b - θ) + (t^(1/2) - t^(-1/2)) X_b` if
`(b, θ) = 1`. -/
theorem weightPolynomialRep_tZero_values (u v : Kˣ) (m : ℕ) (b : Exponent (m + 1)) :
    let A := ScaledAlgebra (m + 1) (u ^ (2 * (m + 1 + 1))) (u ^ 2) v
    let X : Exponent (m + 1) → WeightLaurent K (m + 1) := fun b => Ideal.Quotient.mk _ (mon b)
    let q : Kˣ := u ^ (2 * (m + 1 + 1))
    let θ : Exponent (m + 1) := eps 0 - eps (Fin.last (m + 1))
    let T := weightPolynomialRep (m + 1) u v
      (toWeight (m + 1) u v (piUnit * tUnit m * piUnit⁻¹ : Aˣ))
    (b 0 = b (Fin.last (m + 1)) → T (X b) = (v : K) • X b) ∧
      (b 0 = b (Fin.last (m + 1)) - 1 → T (X b) = ((v⁻¹ * q⁻¹ : Kˣ) : K) • X (b + θ)) ∧
      (b 0 = b (Fin.last (m + 1)) + 1 →
        T (X b) = ((v * q : Kˣ) : K) • X (b - θ) + ((v : K) - ↑v⁻¹) • X b) := by
  intro A X q θ T
  have hmul : ∀ (a c : Exponent (m + 1)) (i j : K), i • X a * j • X c = (i * j) • X (a + c) :=
    fun a c i j => by
      rw [smul_mul_smul_comm]
      exact congrArg _ ((map_mul (Ideal.Quotient.mk (weightIdeal K (m + 1))) _ _).symm.trans
        (congrArg _ (mon_mul a c)))
  have hθ : ∃ i j, (-θ) i ≠ (-θ) j := ⟨0, Fin.last (m + 1), by simp [θ, eps, Fin.ext_iff]⟩
  obtain ⟨h1, h2, h3⟩ := solve_demazureLusztig v (fun G hG => weight_mon_cancel hθ (q : K) hG)
    (weightPolynomialRep_tZero u v m b)
  have hs : ∀ d : ℤ, b 0 - b (Fin.last (m + 1)) = d →
      ((q ^ (b 0 - b (Fin.last (m + 1))) : Kˣ) : K) • X (b - (b 0 - b (Fin.last (m + 1))) • θ) =
        ((q ^ d : Kˣ) : K) • X (b - d • θ) := fun d hd => by rw [hd]
  refine ⟨fun hb => h1 ((hs 0 (by omega)).trans ?_), fun hb => (h2 ?_).trans ?_,
    fun hb => (h3 ?_).trans ?_⟩
  · rw [zpow_zero, Units.val_one, one_smul, zero_smul, sub_zero]
  · refine (congrArg _ (hs (-1) (by omega))).trans ((hmul _ _ _ _).trans ?_)
    rw [zpow_neg_one, Units.mul_inv, one_smul]
    congr 1
    rw [neg_one_smul]
    abel
  · refine (congrArg _ (hs (-1) (by omega))).trans ?_
    rw [smul_smul, ← Units.val_mul, zpow_neg_one, neg_one_smul, sub_neg_eq_add]
  · refine (hs 1 (by omega)).trans (Eq.trans ?_ (congrArg (_ * ·) (one_smul K (X b))))
    refine Eq.trans ?_ (hmul _ _ _ _).symm
    rw [zpow_one, mul_one, one_smul, neg_add_eq_sub]
  · refine congrArg (· + _) ((congrArg _ (hs 1 (by omega))).trans ?_)
    rw [smul_smul, ← Units.val_mul, zpow_one, one_smul]

/-- The variable `X_1` is an eigenvector of all the `Y_i`. -/
theorem y_variable (q e v : Kˣ) :
    scaledRep n q e v (y 0 : (ScaledAlgebra n q e v)ˣ) (mon (eps 0)) =
        ((e * q⁻¹ * (v ^ n)⁻¹ : Kˣ) : K) • mon (eps 0) ∧
      ∀ i < n, scaledRep n q e v (y (i + 1) : (ScaledAlgebra n q e v)ˣ) (mon (eps 0)) =
        ((e * v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) • mon (eps 0) := by
  let Φ : (ScaledAlgebra n q e v)ˣ →* (Module.End K (Laurent K n))ˣ :=
    Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
  let E : (ScaledAlgebra n q e v)ˣ → Kˣ → Laurent K n → Prop := fun w c f =>
    (Φ w).val f = (c : K) • f
  have hx : (Φ xUnit).val 1 = mon (eps 0) := by
    have h := polynomialRep_x q e v 0 (Nat.zero_le n) 1
    rwa [mul_one, x, Words.lift_zero] at h
  have mul : ∀ {a b c d f}, E a c f → E b d f → E (a * b) (c * d) f := fun {a b c d f} ha hb => by
    show (Φ (a * b)).val f = _
    rw [map_mul, Units.val_mul, Module.End.mul_apply, show (Φ b).val f = _ from hb, map_smul,
      show (Φ a).val f = _ from ha, smul_smul, mul_comm, Units.val_mul]
  have inv : ∀ {a c f}, E a c f → E a⁻¹ c⁻¹ f := fun {a c f} ha => by
    show (Φ a⁻¹).val f = _
    have h := congrArg (Φ a⁻¹).val (show (Φ a).val f = _ from ha)
    rw [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
      Module.End.one_apply, map_smul] at h
    conv_rhs => rw [h, smul_smul, Units.inv_mul, one_smul]
  have hT : ∀ i < n, E (tUnit i) v 1 := fun i hi =>
    (polynomialRep_generators q e v ⟨i, hi⟩ 1).2.trans (demazureLusztig_one v ⟨i, hi⟩)
  have hs : ∀ (c : Kˣ) f, E (scalar _ c) c f := fun c f => by
    show (Φ (scalar _ c)).val f = _
    rw [show Φ (scalar _ c) = scalar _ c from map_scalar _ _, scalar_apply]
  have hp : E piUnit 1 1 := (LinearMap.congr_fun
    (congrArg Units.val (polynomialRep_units n q e v).2.1) 1).trans
      ((map_one (scaledShift q e)).trans (one_smul K _).symm)
  have hup : ∀ k ≤ n, E (Words.up tUnit k) (v ^ k) 1 := fun k hk => by
    induction k with
    | zero => simp [E, Words.up]
    | succ k ih => exact pow_succ v k ▸ mul (ih (by omega)) (hT k (by omega))
  have hy : E (y 0) (v ^ n) 1 := (y_one q e v 0 (Nat.zero_le n)).trans (by simp)
  -- `w X_1 = X_1 w'` in the algebra carries the eigenvalue of `w'` at `1` to that of `w` at `X_1`
  have move : ∀ {w w' c}, w * xUnit = xUnit * w' → E w' c 1 → E w c (mon (eps 0)) :=
    fun {w w' c} h hw => by
      show (Φ w).val _ = _
      rw [← hx, ← Module.End.mul_apply, ← Units.val_mul, ← map_mul, h, map_mul, Units.val_mul,
        Module.End.mul_apply, show (Φ w').val 1 = _ from hw, map_smul]
  have R := rels (n := n) (q := q) (e := e) (v := v)
  refine ⟨?_, fun i hi => ?_⟩
  · refine move (w' := scalar _ (e * q⁻¹) * piUnit * (Words.up tUnit n)⁻¹) ?_ ?_
    · rw [y, eq_mul_inv_of_mul_eq R.y_x_up, (scalar_central _ xUnit).eq]
      simp only [mul_assoc]
    · simpa using mul (mul (hs (e * q⁻¹) 1) hp) (inv (hup n le_rfl))
  · show E (y (i + 1)) _ _
    induction i with
    | zero =>
      refine move (w' := scalar _ e * (tUnit 0 * y 0 * (tUnit 0)⁻¹)) ?_ ?_
      · have h := eq_mul_inv_of_mul_eq (eq_inv_mul_iff_mul_eq.1 (R.x_t_y hi)).symm
        rw [show y 1 = (tUnit 0)⁻¹ * (piUnit * Words.down tUnit n) * (tUnit 0)⁻¹ from rfl, h,
          ← mul_assoc xUnit (scalar _ e), ← (scalar_central e xUnit).eq]
        simp only [y, mul_assoc]
      · simpa using mul (hs e 1) (mul (mul (hT 0 hi) hy) (inv (hT 0 hi)))
    | succ i ih =>
      have ht : E (tUnit (i + 1)) v (mon (eps 0)) :=
        move (R.x_far (i + 1) (by omega) hi).eq.symm (hT _ hi)
      have h := mul (mul (inv ht) (ih (by omega))) (inv ht)
      rwa [show v⁻¹ * (e * v ^ ((n : ℤ) - 2 * (i : ℤ))) * v⁻¹ =
        e * v ^ ((n : ℤ) - 2 * ((i + 1 : ℕ) : ℤ)) by
          rw [show (n : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = -1 + (n - 2 * i) + -1 by push_cast; ring,
            zpow_add, zpow_add, zpow_neg_one, mul_left_comm, mul_assoc, mul_assoc]] at h

/-- The variable `X_1 = X_(ω_1)` is the nonsymmetric Macdonald polynomial of `ω_1`: it is an
eigenvector of all `Y_i`, with the eigenvalue `q^(-n/N) t^(-n/2)` of `Y_1` and
`q^(1/N) t^((n - 2 i) / 2)` of `Y_(i+2)`. -/
theorem weightPolynomialRep_y_variable (u v : Kˣ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let X₁ : WeightLaurent K n := Ideal.Quotient.mk _ (mon (eps 0))
    weightPolynomialRep n u v (toWeight n u v (y 0 : Aˣ)) X₁ =
        (((u ^ (2 * n) * v ^ n)⁻¹ : Kˣ) : K) • X₁ ∧
      ∀ i < n, weightPolynomialRep n u v (toWeight n u v (y (i + 1) : Aˣ)) X₁ =
        ((u ^ 2 * v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) • X₁ := by
  intro A X₁
  obtain ⟨h0, h1⟩ := y_variable (n := n) (u ^ (2 * (n + 1))) (u ^ 2) v
  refine ⟨((weightPolynomialRep_mk u v _ _).trans (congrArg _ h0)).trans ?_, fun i hi =>
    (weightPolynomialRep_mk u v _ _).trans (congrArg _ (h1 i hi))⟩
  refine congrArg (fun c : Kˣ => (c : K) • X₁) ?_
  rw [mul_inv, show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, mul_inv, mul_inv_cancel_left]

/-- Modulo a left ideal that contains the `T_i - t^(1/2)` and `π - 1`, the product `H f(X)` is
`(H f)(X)`. -/
theorem mul_ofLaurent_sub_mem {u v : Kˣ} {L : Ideal (WeightAlgebra n u v)}
    (hT : ∀ i < n, toWeight n u v (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) -
      algebraMap K _ (v : K) ∈ L)
    (hp : toWeight n u v (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) - 1 ∈ L)
    (H : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    ∀ f : Laurent K n, toWeight n u v (H * scaledOfLaurent f) -
      toWeight n u v (scaledOfLaurent (scaledRep n _ _ v H f)) ∈ L := by
  let P : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v → Prop := fun H => ∀ f : Laurent K n,
    toWeight n u v (H * scaledOfLaurent f) -
      toWeight n u v (scaledOfLaurent (scaledRep n _ _ v H f)) ∈ L
  have inv : ∀ w : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ, P w → P w⁻¹.val :=
    fun w hw f => by
      have h := L.mul_mem_left (toWeight n u v w⁻¹.val) (hw (scaledRep n _ _ v w⁻¹.val f))
      rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply, mul_sub,
        ← map_mul, ← map_mul, Units.inv_mul_cancel_left] at h
      simpa using L.neg_mem h
  obtain ⟨hux, hup, -⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
  have hX : P (xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) := fun f => by
    rw [show scaledRep n _ _ v xUnit.val f = mon (eps 0) * f from
        LinearMap.congr_fun (congrArg Units.val hux) f,
      map_mul (scaledOfLaurent (K := K) (n := n)), ofLaurent_mon_eps]
    simp [x, Words.lift_zero]
  have hP : P (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) := fun f => by
    have h := L.mul_mem_left (toWeight n u v (scaledOfLaurent
      (scaledShift (u ^ (2 * (n + 1))) (u ^ 2) f))) hp
    rw [mul_sub, mul_one] at h
    rwa [show scaledRep n _ _ v piUnit.val f = scaledShift _ _ f from
        LinearMap.congr_fun (congrArg Units.val hup) f, piUnit_mul_ofLaurent, map_mul]
  refine algebra_induction (P := P) (fun c f => ?_) (fun a b ha hb f => ?_) (fun a b ha hb f => ?_)
    (fun i hi f => ?_) hX (inv _ hX) hP (inv _ hP) H
  · rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, ← Algebra.smul_def, sub_self]
    exact L.zero_mem
  · have h := L.add_mem (ha f) (hb f)
    simp only [add_mul, map_add, LinearMap.add_apply] at h ⊢
    rwa [add_sub_add_comm]
  · have h := L.add_mem (L.mul_mem_left (toWeight n u v a) (hb f)) (ha (scaledRep n _ _ v b f))
    rwa [mul_sub, ← map_mul, ← map_mul, sub_add_sub_cancel, ← Module.End.mul_apply, ← map_mul,
      ← mul_assoc] at h
  · have h := L.mul_mem_left (toWeight n u v (scaledOfLaurent (simpleSwap ⟨i, hi⟩ f))) (hT i hi)
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def] at h
    rw [(polynomialRep_generators _ _ v ⟨i, hi⟩ f).2, tUnit_mul_ofLaurent ⟨i, hi⟩]
    simpa only [demazureLusztig, map_add, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
      map_smul, add_sub_add_right_eq_sub, AlgEquiv.toLinearMap_apply] using h

/-- The representation on the weight lattice is the module induced from the character
`T_i ↦ t^(1/2)`, `Y_(i+1) ↦ t^((n - 2 i) / 2)` of the subalgebra of the `T_i` and `Y_i`: every
element of `K[P]` is some `H(1)`, and `H(1) = 0` exactly for the `H` in the left ideal generated by
the `T_i - t^(1/2)` and `Y_(i+1) - t^((n - 2 i) / 2)`. -/
theorem weightPolynomialRep_induced (u v : Kˣ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let L : Ideal (WeightAlgebra n u v) := Ideal.span
      ((Set.range fun i : Fin n => toWeight n u v (tUnit i : Aˣ) - algebraMap K _ (v : K)) ∪
        Set.range fun i : Fin (n + 1) => toWeight n u v (y i : Aˣ) -
          algebraMap K _ ((v ^ ((n : ℤ) - 2 * (i : ℕ)) : Kˣ) : K))
    (∀ f : WeightLaurent K n, ∃ H, weightPolynomialRep n u v H 1 = f) ∧
      ∀ H, weightPolynomialRep n u v H 1 = 0 ↔ H ∈ L := by
  intro A L
  have h1 : (1 : WeightLaurent K n) = Submodule.Quotient.mk 1 := rfl
  have hT : ∀ i < n, toWeight n u v (tUnit i : Aˣ) - algebraMap K _ (v : K) ∈ L := fun i hi =>
    Ideal.subset_span (Or.inl ⟨⟨i, hi⟩, rfl⟩)
  have hY : ∀ i : Fin (n + 1), toWeight n u v (y i : Aˣ) -
      algebraMap K _ ((v ^ ((n : ℤ) - 2 * (i : ℕ)) : Kˣ) : K) ∈ L := fun i =>
    Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  have hdown : ∀ k ≤ n, toWeight n u v (Words.down tUnit k : Aˣ) -
      algebraMap K _ ((v ^ k : Kˣ) : K) ∈ L := by
    intro k hk
    induction k with
    | zero => simp [Words.down]
    | succ k ih =>
      have h := L.add_mem (L.mul_mem_left (toWeight n u v (tUnit k : Aˣ)) (ih (by omega)))
        (L.mul_mem_left (algebraMap K _ ((v ^ k : Kˣ) : K)) (hT k (by omega)))
      rw [mul_sub, mul_sub, Algebra.commutes, sub_add_sub_cancel, ← map_mul, ← map_mul,
        ← Units.val_mul, ← Units.val_mul, ← pow_succ] at h
      exact h
  have hp : toWeight n u v (piUnit : Aˣ) - 1 ∈ L := by
    have h := hY 0
    rw [show toWeight n u v (y ((0 : Fin (n + 1)) : ℕ) : Aˣ) = toWeight n u v (piUnit : Aˣ) *
        toWeight n u v (Words.down tUnit n : Aˣ) from map_mul _ _ _, Fin.val_zero, Nat.cast_zero,
      mul_zero, sub_zero, zpow_natCast] at h
    have h' := L.mul_mem_left (algebraMap K _ (↑(v ^ n)⁻¹ : K))
      (L.sub_mem h (L.mul_mem_left (toWeight n u v (piUnit : Aˣ)) (hdown n le_rfl)))
    rwa [mul_sub (toWeight n u v (piUnit : Aˣ)), sub_sub_sub_cancel_left, ← Algebra.commutes,
      ← mul_sub_one, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h'
  have key := mul_ofLaurent_sub_mem hT hp
  refine ⟨fun f => ?_, fun H => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (weightIdeal K n) f
    refine ⟨toWeight n u v (scaledOfLaurent f), ?_⟩
    rw [h1, weightPolynomialRep_mk, polynomialRep_ofLaurent, mul_one]
  · obtain ⟨H, rfl⟩ : ∃ a, toWeight n u v a = H :=
      RingQuot.mkAlgHom_surjective K (WeightRelation n u v) H
    rw [h1, weightPolynomialRep_mk] at h
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero (weightIdeal K n)).1 h
    have hone : toWeight n u v (scaledOfLaurent (mon fun _ => 1)) = 1 := by
      rw [toWeight_mon_eq_iff.2 ⟨-1, rfl⟩]
      simp [← Pi.zero_def, Pi.add_def, mon_zero]
    have hz : toWeight n u v (scaledOfLaurent (scaledRep n _ _ v H 1)) = 0 := by
      rw [← hg, LinearMap.mulLeft_apply]
      simp only [map_mul, map_sub, hone, map_one, sub_self, zero_mul]
    have := key H 1
    rwa [hz, sub_zero, map_one, mul_one] at this
  · induction h using Submodule.span_induction with
    | mem H hH =>
      rcases hH with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, h1,
          (weightPolynomialRep_values u v 0 i 1).2.2.1]
        exact sub_self _
      · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, h1, weightPolynomialRep_mk,
          y_one _ _ _ i (Nat.le_of_lt_succ i.2)]
        exact sub_self _
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hb, map_zero]

/-- The universal property of the induced module: for every module over the algebra and every vector
on which the `T_i` and the `Y_(i+1)` act by `t^(1/2)` and `t^((n - 2 i) / 2)` there is exactly one
module map from `K[P]` that sends `1` to the vector. -/
theorem weightPolynomialRep_universal (u v : Kˣ) {M : Type*} [AddCommGroup M] [Module K M]
    (σ : WeightAlgebra n u v →ₐ[K] Module.End K M) (m : M)
    (hT : ∀ i : Fin n, σ (toWeight n u v
      (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) m = (v : K) • m)
    (hY : ∀ i : Fin (n + 1), σ (toWeight n u v
      (y i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) m =
        ((v ^ ((n : ℤ) - 2 * (i : ℕ)) : Kˣ) : K) • m) :
    ∃! F : WeightLaurent K n →ₗ[K] M, F 1 = m ∧
      ∀ H f, F (weightPolynomialRep n u v H f) = σ H (F f) := by
  obtain ⟨hs, hk⟩ := weightPolynomialRep_induced (n := n) u v
  let ε : WeightAlgebra n u v →ₗ[K] WeightLaurent K n :=
    LinearMap.applyₗ (1 : WeightLaurent K n) ∘ₗ (weightPolynomialRep n u v).toLinearMap
  let g : WeightAlgebra n u v →ₗ[K] M := LinearMap.applyₗ m ∘ₗ σ.toLinearMap
  have hg : LinearMap.ker ε ≤ LinearMap.ker g := fun H hH => by
    have hL := (hk H).1 hH
    clear hH
    show σ H m = 0
    induction hL using Submodule.span_induction with
    | mem H hH =>
      rcases hH with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, hT i]
        exact sub_self _
      · rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, hY i]
        exact sub_self _
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hb, map_zero]
  have hε : Function.Surjective ε := hs
  let F : WeightLaurent K n →ₗ[K] M :=
    (LinearMap.ker ε).liftQ g hg ∘ₗ (ε.quotKerEquivOfSurjective hε).symm.toLinearMap
  have hF : ∀ H, F (weightPolynomialRep n u v H 1) = σ H m := fun H => by
    show (LinearMap.ker ε).liftQ g hg ((ε.quotKerEquivOfSurjective hε).symm (ε H)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨F, ⟨by simpa using hF 1, fun H f => ?_⟩, fun G hG => LinearMap.ext fun f => ?_⟩
  · obtain ⟨H', rfl⟩ := hs f
    rw [← Module.End.mul_apply, ← map_mul, hF, hF, map_mul, Module.End.mul_apply]
  · obtain ⟨H, rfl⟩ := hs f
    rw [hF, hG.2, hG.1]

/-- The substitution of p.8 that determines the functional: in a product `X_a T_w Y_b` the left
factor `f(X)` gives `f(t^(-ρ))`, and on the right every `T_i` gives `t^(1/2)`, every `Y_(i+1)` gives
`t^((n - 2 i) / 2)` and `π` gives `1`. -/
theorem evaluation_substitution (q e v : Kˣ) (f : Laurent K n) (h : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v (scaledOfLaurent f * h) = evalRho v f * scaledEvaluation n q e v h ∧
      (∀ i : Fin n, scaledEvaluation n q e v (h * (tUnit i : (ScaledAlgebra n q e v)ˣ)) =
        (v : K) * scaledEvaluation n q e v h) ∧
      (∀ i ≤ n, scaledEvaluation n q e v (h * (y i : (ScaledAlgebra n q e v)ˣ)) =
        ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) * scaledEvaluation n q e v h) ∧
      scaledEvaluation n q e v (h * (piUnit : (ScaledAlgebra n q e v)ˣ)) = scaledEvaluation n q e v h := by
  refine ⟨?_, fun i => ?_, fun i hi => ?_, ?_⟩
  · simp [scaledEvaluation, polynomialRep_ofLaurent]
  · simp [scaledEvaluation, (polynomialRep_generators q e v i _).2, demazureLusztig_one]
  · simp [scaledEvaluation, y_one q e v i hi]
  · obtain ⟨-, hp, -⟩ := polynomialRep_units n q e v
    have h1 : scaledRep n q e v (piUnit : (ScaledAlgebra n q e v)ˣ) (1 : Laurent K n) = 1 :=
      (LinearMap.congr_fun (congrArg Units.val hp) 1).trans (map_one (scaledShift q e))
    simp [scaledEvaluation, h1]

/-- The same on the weight lattice, for every element of that algebra: with linearity this fixes
the functional on all the `X_a T_w Y_b`. -/
theorem weightEvaluation_substitution (u v : Kˣ) (f : Laurent K n) (h : WeightAlgebra n u v) :
    weightEvaluation n u v (toWeight n u v (scaledOfLaurent f) * h) =
        evalRho v f * weightEvaluation n u v h ∧
      (∀ i : Fin n, weightEvaluation n u v (h * toWeight n u v
          (tUnit i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
        (v : K) * weightEvaluation n u v h) ∧
      (∀ i ≤ n, weightEvaluation n u v (h * toWeight n u v
          (y i : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
        ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) * weightEvaluation n u v h) ∧
      weightEvaluation n u v (h * toWeight n u v
          (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) = weightEvaluation n u v h := by
  obtain ⟨g, hg⟩ : ∃ g, toWeight n u v g = h := RingQuot.mkAlgHom_surjective K (WeightRelation n u v) h
  subst hg
  obtain ⟨hf, ht, hy, hp⟩ := evaluation_substitution (u ^ (2 * (n + 1))) (u ^ 2) v f g
  simp only [← map_mul, weightEvaluation_toWeight]
  exact ⟨hf, ht, hy, hp⟩

/-- Values on the weight lattice in two variables: `{X_a} = t^((a_2 - a_1) / 2)`, so
`{X_(ω_1)} = t^(-1/2)`, while `{T_1} = {Y_1} = t^(1/2)`; at `t^(1/2) = 2` these are `1/2`, `2`
and `2`. -/
theorem weightEvaluation_values :
    let v : ℚˣ := Units.mk0 2 two_ne_zero
    (∀ a : Exponent 1, weightEvaluation 1 1 v (toWeight 1 1 v (scaledOfLaurent (mon a))) =
        (2 : ℚ) ^ (a 1 - a 0)) ∧
      weightEvaluation 1 1 v (toWeight 1 1 v (scaledOfLaurent (mon ![1, 0]))) = 1 / 2 ∧
      weightEvaluation 1 1 v (toWeight 1 1 v
        (tUnit 0 : (ScaledAlgebra 1 ((1 : ℚˣ) ^ (2 * (1 + 1))) ((1 : ℚˣ) ^ 2) v)ˣ)) = 2 ∧
      weightEvaluation 1 1 v (toWeight 1 1 v
        (y 0 : (ScaledAlgebra 1 ((1 : ℚˣ) ^ (2 * (1 + 1))) ((1 : ℚˣ) ^ 2) v)ˣ)) = 2 := by
  intro v
  obtain ⟨-, ht, hy, -⟩ := weightEvaluation_substitution (n := 1) 1 v 1 1
  have h1 : weightEvaluation 1 1 v 1 = 1 := by
    rw [← map_one (toWeight 1 (1 : ℚˣ) v), weightEvaluation_toWeight,
      ← map_one (scaledOfLaurent (K := ℚ) (n := 1)), evaluation_ofLaurent, map_one]
  have hX : ∀ a : Exponent 1, weightEvaluation 1 1 v (toWeight 1 1 v (scaledOfLaurent (mon a))) =
      (2 : ℚ) ^ (a 1 - a 0) := fun a => by
    rw [weightEvaluation_toWeight, evaluation_ofLaurent]
    simp [evalRho, mon, rhoScalar, Fin.sum_univ_two, v, sub_eq_add_neg, add_comm]
  refine ⟨hX, by rw [hX]; norm_num, ?_, ?_⟩
  · simpa [h1, v] using ht 0
  · simpa [h1, v] using hy 0 zero_le_one

open MvPolynomial in
/-- For independent `q` and `t` the representation on the weight lattice is faithful, so no
relation is missing from the presentation of the algebra on the weight lattice. -/
theorem weightPolynomialRep_faithful {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) (n : ℕ) :
    Function.Injective (weightPolynomialRep n u v) :=
  weightPolynomialRep_injective hu hv n

/-- At `e = 1` the inverse of `π` acts by the operator `γ` of Gorsky and Neguț, which gives a monomial
the factor `q^(a_1)` and moves every exponent one place back; their
`Y_1 = t^((N-1)/2) T_1 ⋯ T_(N-1) γ` has the eigenvalue `t^(N-1)` at `1`. -/
theorem polynomialRep_gamma (q v : Kˣ) (a : Exponent n) :
    polynomialRep n q v ((piUnit⁻¹ : (Algebra n q v)ˣ) : Algebra n q v) (mon a) =
        ((q ^ a 0 : Kˣ) : K) • mon (fun j => a (finRotate (n + 1) j)) ∧
      polynomialRep n q v
          ((scalar _ (v ^ n) * (Words.up tUnit n * piUnit⁻¹) : (Algebra n q v)ˣ) :
            Algebra n q v) 1 = ((v ^ (2 * n) : Kˣ) : K) • 1 := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q 1 v
  let Φ := Units.map (polynomialRep n q v : Algebra n q v →* Module.End K (Laurent K n))
  have hi : ∀ f, (Φ piUnit⁻¹).val f = (scaledShift q 1).symm f := fun f => by
    rw [map_inv, show Φ piUnit = shiftUnit q 1 from hp]
    rfl
  have hup : ∀ k ≤ n, (Φ (Words.up tUnit k)).val (1 : Laurent K n) = ((v ^ k : Kˣ) : K) • 1 := by
    intro k hk
    induction k with
    | zero => simp [Words.up, Φ]
    | succ k ih =>
      rw [Words.up, map_mul, Units.val_mul, Module.End.mul_apply,
        show Φ (tUnit k) = heckeUnit v k from ht k, heckeUnit_apply v (by omega),
        demazureLusztig_one, map_smul, ih (by omega), smul_smul, ← Units.val_mul, pow_succ']
  refine ⟨(hi _).trans ((AlgEquiv.symm_apply_eq _).2 ?_), ?_⟩
  · have hr : rotate n (fun j => a (finRotate (n + 1) j)) = a :=
      funext fun j => congrArg a ((finRotate (n + 1)).apply_symm_apply j)
    rw [map_smul, shift_mon, hr, smul_smul, ← Units.val_mul]
    simp [shiftScalar]
  · show (Φ (scalar _ (v ^ n) * (Words.up tUnit n * piUnit⁻¹))).val 1 = _
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Module.End.mul_apply,
      Module.End.mul_apply, hi, map_one, hup n le_rfl,
      show Φ (scalar _ (v ^ n)) = scalar _ (v ^ n) from map_scalar _ _]
    rw [map_smul, scalar_apply, smul_smul, ← Units.val_mul, ← pow_add, ← two_mul]

/-- The element of the fundamental weight `ω_k` is `X_1 ⋯ X_k`, and on the weight lattice two
exponents give one element exactly when they have one weight. -/
theorem ofLaurent_fundamental (q u v : Kˣ) {k : ℕ} (hk : k ≤ n + 1) (a b : Exponent n) :
    (ofLaurent (mon fun j : Fin (n + 1) => if (j : ℕ) < k then 1 else 0) : Algebra n q v) =
        ((Words.liftProd tUnit xUnit k : (Algebra n q v)ˣ) : Algebra n q v) ∧
      (toWeight n u v (scaledOfLaurent (mon a)) = toWeight n u v (scaledOfLaurent (mon b)) ↔
        ∃ m : ℤ, b = a + fun _ => m) :=
  ⟨ofLaurent_indicator hk, toWeight_mon_eq_iff⟩

/-- Where `H(1)` is homogeneous of degree `d` the evaluation is `t^(-n d / 2)` times the value of
`H(1)` at `(1, t, …, t^n)`, for symmetric `H(1)` the value `ε_N(H(1))` of Gorsky and Neguț. -/
theorem evaluation_epsilon (q v : Kˣ) (h : Algebra n q v) {d : ℤ}
    (hd : polynomialRep n q v h 1 ∈ degreePart K n d) :
    (∀ j : Fin (n + 1), evalPow v (mon (eps j) : Laurent K n) = ((v : K) ^ 2) ^ (j : ℕ)) ∧
      evaluation n q v h =
        ((v ^ (-((n : ℤ) * d)) : Kˣ) : K) * evalPow v (polynomialRep n q v h 1) :=
  ⟨fun j => by simp [evalPow_single, mon, eps, Pi.single_apply, mul_comm, ← pow_mul, zpow_mul],
    evalRho_eq_smul_evalPow v hd⟩

/-- The evaluation of `GL_N` on a product: an `f(X)` on the left gives the factor `f(t^(-ρ))`, and
on the right `T_i` gives `t^(1/2)`, `Y_(i+1)` gives `t^((n - 2 i) / 2)` and `π` gives `1`. -/
theorem evaluation_gl (q v : Kˣ) (f : Laurent K n) (h : Algebra n q v) :
    evaluation n q v (ofLaurent f * h) = evalRho v f * evaluation n q v h ∧
      (∀ i : Fin n, evaluation n q v (h * (tUnit i : (Algebra n q v)ˣ)) =
        (v : K) * evaluation n q v h) ∧
      (∀ i ≤ n, evaluation n q v (h * (y i : (Algebra n q v)ˣ)) =
        ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) * evaluation n q v h) ∧
      evaluation n q v (h * (piUnit : (Algebra n q v)ˣ)) = evaluation n q v h :=
  evaluation_substitution q 1 v f h

/-- For `t ≠ 1` the evaluation on the weight lattice is invariant under the anti-involution `φ`
with `φ(X_1) = Y_1⁻¹` and `φ(T_i) = T_i`, so the pairing `{f, g} = {φ(f(X)) g(X)}` has
`{H f, g} = {f, φ(H) g}`. -/
theorem weightEvaluation_phi (u v : Kˣ) (hv : (v : K) ^ 2 ≠ 1) (i : ℕ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let X : Laurent K n → WeightAlgebra n u v := fun f => toWeight n u v (scaledOfLaurent f)
    let φ := fun a => (weightReverseHom n u v a).unop
    φ (toWeight n u v (xUnit : Aˣ)) = toWeight n u v ((y 0)⁻¹ : Aˣ).val ∧
      φ (toWeight n u v (tUnit i : Aˣ)) = toWeight n u v (tUnit i : Aˣ) ∧
        (∀ a, weightEvaluation n u v (φ a) = weightEvaluation n u v a) ∧
          ∀ (H : WeightAlgebra n u v) (f F g : Laurent K n),
            weightPolynomialRep n u v H (Submodule.Quotient.mk f) = Submodule.Quotient.mk F →
              weightEvaluation n u v (φ (X F) * X g) =
                weightEvaluation n u v (φ (X f) * φ H * X g) := by
  intro A X φ
  have inv : ∀ a, weightEvaluation n u v (φ a) = weightEvaluation n u v a :=
    weightEvaluation_weightReverseHom hv
  refine ⟨(weightReverseHom_toWeight _).trans
      (congrArg (fun b : Aᵐᵒᵖˣ => toWeight n u v b.val.unop) reverseHom_apply.1),
    (weightReverseHom_toWeight _).trans
      (congrArg (fun b : Aᵐᵒᵖˣ => toWeight n u v b.val.unop) (reverseHom_apply.2.2 i)),
    inv, fun H f F g hF => ?_⟩
  have hm : ∀ a b, φ (a * b) = φ b * φ a := fun a b => by simp only [φ, map_mul, MulOpposite.unop_mul]
  have hX : ∀ f, φ (φ (X f)) = X f := fun f => by
    simp only [φ, X, weightReverseHom_toWeight, reverseHom_ofLaurent, reverseHom_yLaurent,
      invertVars_invertVars]
  have hact : ∀ f, weightPolynomialRep n u v (X f) (Submodule.Quotient.mk 1) =
      Submodule.Quotient.mk f := fun f => by
    rw [weightPolynomialRep_mk, polynomialRep_ofLaurent, mul_one]
  have hright : ∀ a, weightEvaluation n u v (a * H * X f) = weightEvaluation n u v (a * X F) :=
    fun a => by
      simp only [weightEvaluation, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply, hact, hF]
  calc weightEvaluation n u v (φ (X F) * X g)
      = weightEvaluation n u v (φ (X g) * X F) := by rw [← inv, hm, hX]
    _ = weightEvaluation n u v (φ (X g) * H * X f) := (hright _).symm
    _ = weightEvaluation n u v (φ (X f) * φ H * X g) := by rw [← inv, hm, hm, hX, mul_assoc]

/-- The evaluation of `GL_N` is invariant under the anti-involution `φ` with `φ(X_1) = Y_1⁻¹` and
`φ(T_i) = T_i`, for every value of the parameters, so the pairing `{f, g} = {φ(f(X)) g(X)}` has
`{H f, g} = {f, φ(H) g}`. -/
theorem evaluation_phi (q v : Kˣ) (i : ℕ) :
    let A := Algebra n q v
    let φ := fun a : A => (reverseHom a).unop
    φ (xUnit : Aˣ) = (((y 0)⁻¹ : Aˣ) : A) ∧ φ (tUnit i : Aˣ) = ((tUnit i : Aˣ) : A) ∧
      (∀ a, evaluation n q v (φ a) = evaluation n q v a) ∧
        ∀ (H : A) (f g : Laurent K n),
          evaluation n q v (φ (ofLaurent (polynomialRep n q v H f)) * ofLaurent g) =
            evaluation n q v (φ (ofLaurent f) * φ H * ofLaurent g) := by
  intro A φ
  have inv : ∀ a, evaluation n q v (φ a) = evaluation n q v a :=
    fun a => evaluation_reverseHom_all a
  refine ⟨congrArg (fun b : Aᵐᵒᵖˣ => b.val.unop) reverseHom_apply.1,
    congrArg (fun b : Aᵐᵒᵖˣ => b.val.unop) (reverseHom_apply.2.2 i), inv, fun H f g => ?_⟩
  have hm : ∀ a b, φ (a * b) = φ b * φ a := fun a b => by
    simp only [φ, map_mul, MulOpposite.unop_mul]
  have hX : ∀ f, φ (φ (ofLaurent f)) = ofLaurent f := fun f => by
    simp only [φ, reverseHom_ofLaurent, reverseHom_yLaurent, invertVars_invertVars]
  have hright : ∀ a, evaluation n q v (a * H * ofLaurent f) =
      evaluation n q v (a * ofLaurent (polynomialRep n q v H f)) := fun a => by
    simp [scaledEvaluation, polynomialRep_ofLaurent]
  calc evaluation n q v (φ (ofLaurent (polynomialRep n q v H f)) * ofLaurent g)
      = evaluation n q v (φ (ofLaurent g) * ofLaurent (polynomialRep n q v H f)) := by
        rw [← inv, hm, hX]
    _ = evaluation n q v (φ (ofLaurent g) * H * ofLaurent f) := (hright _).symm
    _ = evaluation n q v (φ (ofLaurent f) * φ H * ofLaurent g) := by
        rw [← inv, hm, hm, hX, mul_assoc]

end DAHA.TypeA.PolynomialSanity
