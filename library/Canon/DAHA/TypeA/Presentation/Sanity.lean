import Canon.DAHA.TypeA.Presentation
import Canon.Lemmas.DAHA.TypeA.AffineRoot
import Canon.Lemmas.DAHA.TypeA.Symmetries
import Canon.Lemmas.DAHA.TypeA.WeightLattice
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for the presentation of the double affine Hecke algebra

The letters become invertible and generate the algebra, which acts on Laurent polynomials for all
parameters, so that it does not collapse, and faithfully for generic ones.  Cherednik's remaining
generators are words: `T_0 = π T_n π⁻¹`, with `X_0 = q X_θ⁻¹`, satisfies his relations for `i = 0`, and
the powers of `π` are his group `Π ≅ P/Q`.  The relations of Gorsky–Neguț follow, and imply the
given ones.
-/

namespace DAHA.TypeA.PresentationSanity

variable {K : Type*} [Field K] {n : ℕ}

/-- The invertible elements `X_1`, `π` and `T_(i+1)` of the tests are the classes of the letters. -/
theorem letters (q v : Kˣ) :
    (mk n q 1 v : FreeAlgebra K (Gen n) →ₐ[K] Algebra n q v) = RingQuot.mkAlgHom K (Relation n q v) ∧
      ((xUnit : (Algebra n q v)ˣ) : Algebra n q v) = mk n q 1 v (freeX n) ∧
      ((piUnit : (Algebra n q v)ˣ) : Algebra n q v) = mk n q 1 v (freePi n) ∧
      ∀ i, ((tUnit i : (Algebra n q v)ˣ) : Algebra n q v) = mk n q 1 v (freeT n i) :=
  ⟨rfl, rfl, rfl, val_tUnit⟩

/-- The letters `T_1, …, T_n`, `X_1` and `π` become invertible in the algebra. -/
theorem letters_isUnit (q v : Kˣ) :
    IsUnit (mk n q 1 v (freeX n)) ∧ IsUnit (mk n q 1 v (freePi n)) ∧
      ∀ i < n, IsUnit (mk n q 1 v (freeT n i)) :=
  ⟨(xUnit : (Algebra n q v)ˣ).isUnit, (piUnit : (Algebra n q v)ˣ).isUnit,
    fun i _ => val_tUnit (q := q) (e := 1) (v := v) i ▸ (tUnit i : (Algebra n q v)ˣ).isUnit⟩

/-- Maps of algebras that agree at `T_1, …, T_n`, `X_1` and `π` are equal: these elements and their
inverses generate the algebra, and no letter is free. -/
theorem letters_generate (q v : Kˣ) {B : Type*} [Ring B] [_root_.Algebra K B]
    (f g : Algebra n q v →ₐ[K] B) (hx : f (mk n q 1 v (freeX n)) = g (mk n q 1 v (freeX n)))
    (hp : f (mk n q 1 v (freePi n)) = g (mk n q 1 v (freePi n)))
    (ht : ∀ i < n, f (mk n q 1 v (freeT n i)) = g (mk n q 1 v (freeT n i))) : f = g :=
  hom_ext hx hp fun i hi => by rw [val_tUnit]; exact ht i hi

/-- In every rank and for all parameters the algebra acts on Laurent polynomials: `X_1` by
multiplication, `T_i` by the Demazure–Lusztig operator, and `π` carries the monomial
`X_1^(a_1) ⋯ X_N^(a_N)` to `q^(-a_N) X_1^(a_N) X_2^(a_1) ⋯ X_N^(a_(N-1))`. -/
theorem polynomial_action (q v : Kˣ) :
    ∃ φ : Algebra n q v →ₐ[K] Module.End K (Laurent K n),
      (∀ f, φ (mk n q 1 v (freeX n)) f = mon (eps 0) * f) ∧
        (∀ (i : Fin n) f, φ (mk n q 1 v (freeT n i)) f = demazureLusztig v i f) ∧
          ∀ a, φ (mk n q 1 v (freePi n)) (mon a) =
            ((q ^ (-a (Fin.last n)) : Kˣ) : K) • mon (a ∘ (finRotate (n + 1)).symm) := by
  obtain ⟨hx, hp, ht⟩ := polynomialRep_units n q 1 v
  refine ⟨polynomialRep n q v, fun f => LinearMap.congr_fun (congrArg Units.val hx) f,
    fun i f => ?_, fun a => ?_⟩
  · rw [← val_tUnit]
    exact (LinearMap.congr_fun (congrArg Units.val (ht i)) f).trans
      (by rw [heckeUnit_apply v i.2])
  · refine (LinearMap.congr_fun (congrArg Units.val hp) (mon a)).trans ?_
    rw [shiftUnit_apply, shift_mon]
    simp [shiftScalar]
    rfl

/-- The presentation does not collapse, whatever the parameters. -/
theorem algebra_nontrivial (q v : Kˣ) : Nontrivial (Algebra n q v) := by
  obtain ⟨φ, -⟩ := polynomial_action (n := n) q v
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 := LinearMap.congr_fun ((map_zero φ).symm.trans ((congrArg φ h).trans (map_one φ))) 1
  exact zero_ne_one h1

/-- For generic parameters the action on Laurent polynomials is faithful. -/
theorem polynomial_faithful {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 1))
    (n : ℕ) : Function.Injective (polynomialRep n (r ^ 2) v) :=
  polynomialRep_injective hr hv n

/-- The identities among invertible elements behind `affine_letter`. -/
theorem affine_word {G : Type*} [Group G] {t : ℕ → G} {x p z : G} {m : ℕ}
    (R : Words.Rels (m + 1) t x p 1 z) :
    let T := p * t m * p⁻¹
    let L := Words.lift t x
    p * T * p⁻¹ = t 0 ∧ T * L (m + 1) * T = z * x ∧
      (∀ i, 0 < i → i < m + 1 → Commute T (L i)) ∧
      (0 < m → T * t 0 * T = t 0 * T * t 0 ∧ T * t m * T = t m * T * t m) ∧
      ∀ i, 0 < i → i < m → Commute T (t i) := by
  intro T L
  have conj : ∀ {a b : G}, p * a = b * p → p * a * p⁻¹ = b := fun h => by
    rw [h, mul_inv_cancel_right]
  have shift : ∀ i, i < m → p * t i * p⁻¹ = t (i + 1) := fun i hi => conj (R.p_shift i (by omega))
  have lift : ∀ i, i < m + 1 → p * L i * p⁻¹ = L (i + 1) := fun i hi =>
    conj (by simpa using R.p_lift hi)
  have h0 : p * T * p⁻¹ = t 0 := by
    calc p * T * p⁻¹ = p * p * t m * (p * p)⁻¹ := by simp only [T]; group
      _ = t 0 := by rw [R.p_sq m rfl, mul_inv_cancel_right]
  have conj₃ : ∀ a b : G, p * a * p⁻¹ * (p * b * p⁻¹) * (p * a * p⁻¹) = p * (a * b * a) * p⁻¹ :=
    fun a b => by group
  have hbraid : 0 < m → T * t m * T = t m * T * t m := fun hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := conj₃ (t (k + 1)) (t k)
    rw [← R.braid k (by omega), ← conj₃, shift k (by omega)] at h
    exact h
  refine ⟨h0, ?_, fun i h1 h2 => ?_, fun hm => ⟨?_, hbraid hm⟩, fun i h1 h2 => ?_⟩
  · calc T * L (m + 1) * T = p * (t m * L m * t m) * p⁻¹ := by
          rw [← lift m (by omega)]; simp only [T]; group
      _ = z * x := by rw [← Words.lift_succ]; exact conj R.p_last
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [← lift k (by omega)]
    exact (R.t_lift (i := m) (k := k) (by omega) (by omega) (by omega) (by omega)).conj p
  · have h := conj₃ (t m) T
    rw [← hbraid hm, ← conj₃, h0] at h
    exact h
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [← shift k (by omega)]
    exact (R.far k m (by omega) (by omega)).symm.conj p

/-- Cherednik's `T_0` and `X_0 = q X_θ⁻¹` need no letters: `T_0 = π T_n π⁻¹` satisfies his relations
(o)-(iv) for `i = 0`.  In (iii) the weights with `(b, α_0) = 1` are those of `X_N` and `X_1⁻¹`. -/
theorem affine_letter (q v : Kˣ) (m : ℕ) :
    let A := Algebra (m + 1) q v
    let T₀ : Aˣ := piUnit * tUnit m * piUnit⁻¹
    let X₀ : Aˣ := scalar A q * (x 0 * (x (m + 1))⁻¹)⁻¹
    ((T₀ : A) - algebraMap K A v) * ((T₀ : A) + algebraMap K A ↑v⁻¹) = 0 ∧
      (0 < m → T₀ * tUnit 0 * T₀ = tUnit 0 * T₀ * tUnit 0 ∧
        T₀ * tUnit m * T₀ = tUnit m * T₀ * tUnit m) ∧
      (∀ i, 0 < i → i < m → Commute T₀ (tUnit i)) ∧
      piUnit * T₀ * piUnit⁻¹ = tUnit 0 ∧
      (T₀ * x (m + 1) = x (m + 1) * X₀⁻¹ * T₀⁻¹ ∧ T₀ * (x 0)⁻¹ = (x 0)⁻¹ * X₀⁻¹ * T₀⁻¹) ∧
      ∀ i, 0 < i → i < m + 1 → Commute T₀ (x i) := by
  intro A T₀ X₀
  have R := rels (n := m + 1) (q := q) (e := 1) (v := v)
  have hone : scalar A (1 : Kˣ) = 1 := map_one (Units.map (algebraMap K A).toMonoidHom)
  rw [hone, one_mul] at R
  obtain ⟨h1, h2, h3, h4, h5⟩ := affine_word R
  have hx : (x 0 : Aˣ) = xUnit := Words.lift_zero _ _
  have hz : (scalar A q⁻¹ : Aˣ) = (scalar A q)⁻¹ := by rw [scalar, scalar, ← map_inv]
  have hc : ∀ g : Aˣ, scalar A q * g = g * scalar A q := fun g => (scalar_central q g).eq
  have hcomm : Commute (x 0 : Aˣ) (x (m + 1)) := R.lift_comm (by omega) le_rfl
  -- `T_0 X_N T_0 = q⁻¹ X_1`
  have key : T₀ * x (m + 1) * T₀ = (scalar A q)⁻¹ * x 0 := by rw [← hz, hx]; exact h2
  refine ⟨?_, h4, h5, h1, ⟨?_, ?_⟩, h3⟩
  · have h := congrArg (conj (K := K) (piUnit : Aˣ))
      (tUnit_quadratic (n := m + 1) (q := q) (e := 1) (v := v) (i := m) (by omega))
    rwa [map_mul, map_sub, map_add, map_zero, AlgHom.commutes, AlgHom.commutes] at h
  · have h : x (m + 1) * X₀⁻¹ = T₀ * x (m + 1) * T₀ := by
      calc x (m + 1) * X₀⁻¹ = x (m + 1) * x 0 * (x (m + 1))⁻¹ * (scalar A q)⁻¹ := by
            simp only [X₀]; group
        _ = (scalar A q)⁻¹ * x 0 := by
            rw [← hcomm.eq, mul_inv_cancel_right, ← hz, (scalar_central q⁻¹ (x 0 : Aˣ)).eq]
        _ = T₀ * x (m + 1) * T₀ := key.symm
    rw [h, mul_inv_cancel_right]
  · have h : (x 0)⁻¹ * X₀⁻¹ = T₀ * (x 0)⁻¹ * T₀ := by
      calc (x 0)⁻¹ * X₀⁻¹ = (x (m + 1))⁻¹ * (scalar A q)⁻¹ := by simp only [X₀]; group
        _ = T₀ * (T₀ * x (m + 1) * T₀)⁻¹ * T₀ * (scalar A q)⁻¹ := by group
        _ = T₀ * (x 0)⁻¹ * (scalar A q * T₀) * (scalar A q)⁻¹ := by rw [key]; group
        _ = T₀ * (x 0)⁻¹ * T₀ := by rw [hc, ← mul_assoc, mul_inv_cancel_right]
    rw [h, mul_inv_cancel_right]

/-- The root lattice of `A_n` in `ℤ^N` consists of the exponents of degree `0`. -/
theorem mem_closure_root {b : Exponent n} :
    b ∈ AddSubgroup.closure (Set.range (root (n := n))) ↔ ∑ i, b i = 0 := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      simp [root, eps, Finset.sum_sub_distrib]
    | zero => simp
    | add a c _ _ ha hc => simp [Finset.sum_add_distrib, ha, hc]
    | neg a _ ha => simp [ha]
  · intro h
    have hj : ∀ j : Fin (n + 1), eps j - eps 0 ∈ AddSubgroup.closure (Set.range (root (n := n))) := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hr : root i ∈ AddSubgroup.closure (Set.range (root (n := n))) :=
          AddSubgroup.subset_closure ⟨i, rfl⟩
        have := AddSubgroup.sub_mem _ ih hr
        rwa [root, show eps i.castSucc - eps 0 - (eps i.castSucc - eps i.succ) = eps i.succ - eps 0 by
          abel] at this
    have hb : b = ∑ j, b j • (eps j - eps 0) := by
      rw [Finset.sum_congr rfl fun j _ => smul_sub (b j) (eps j) (eps 0), Finset.sum_sub_distrib,
        ← Finset.sum_smul, h, zero_smul, sub_zero]
      funext k
      simp [eps, Pi.single_apply]
    rw [hb]
    exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hj j) _

/-- The relations are homogeneous in `π`: they stay true if `π` is multiplied by a central
element. -/
theorem rels_twist {A B : Type*} [Ring A] [Ring B] [_root_.Algebra K A] [_root_.Algebra K B]
    {q : Kˣ} (f : A →ₐ[K] B) {t : ℕ → Aˣ} {x p : Aˣ} {z : Bˣ} (hz : ∀ g, Commute z g)
    (R : Words.Rels n t x p (scalar A (1 : Kˣ)) (scalar A (1 * q⁻¹))) :
    Words.Rels n (fun i => Units.map (f : A →* B) (t i)) (Units.map (f : A →* B) x)
      (z * Units.map (f : A →* B) p) (scalar B (1 : Kˣ)) (scalar B (1 * q⁻¹)) := by
  have h := (R.map (Units.map (f : A →* B)) (scalar_central 1) (scalar_central (1 * q⁻¹))
    (fun _ => rfl) rfl rfl (map_scalar f 1) (map_scalar f _)).pi_twist (a := 1) (g := 1) (g' := 1)
    hz Commute.one_left (fun _ _ _ => Commute.one_left _) (Commute.one_left _)
    (fun _ => Commute.one_left _) (fun _ => by simp)
    (fun _ => by rw [one_mul]; exact Commute.one_left _)
  rwa [mul_one] at h

/-- In the form of `GL_N` the element `π` has infinite order, whatever the parameters. -/
theorem pi_zpow_eq_one_iff (q v : Kˣ) (k : ℤ) :
    (piUnit : (Algebra n q v)ˣ) ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  let B := LaurentPolynomial (Algebra n q v)
  let f : Algebra n q v →ₐ[K] B := AddMonoidAlgebra.singleZeroAlgHom
  let F : (Algebra n q v)ˣ →* Bˣ := Units.map (f : Algebra n q v →* B)
  let T : Multiplicative ℤ →* Bˣ := MonoidHom.toHomUnits
    { toFun := fun m => LaurentPolynomial.T m.toAdd
      map_one' := LaurentPolynomial.T_zero
      map_mul' := fun a b => LaurentPolynomial.T_add a.toAdd b.toAdd }
  let z : Bˣ := T (Multiplicative.ofAdd 1)
  have hz : ∀ g, Commute z g := fun g => Units.ext (LaurentPolynomial.commute_T 1 _).eq
  have R := rels_twist f hz (rels (n := n) (q := q) (e := 1) (v := v))
  have hT : ∀ i, n ≤ i → F (tUnit i) = 1 := fun i hi => by
    rw [show (tUnit i : (Algebra n q v)ˣ) = 1 by simp [tUnit, Nat.not_lt.2 hi], map_one]
  have hq : ∀ i < n, ((F (tUnit i) : B) - algebraMap K B (v : K)) *
      ((F (tUnit i) : B) + algebraMap K B (↑v⁻¹ : K)) = 0 := fun i hi => by
    have h := congrArg f (tUnit_quadratic (n := n) (q := q) (e := 1) (v := v) hi)
    rwa [map_mul, map_sub, map_add, map_zero, f.commutes, f.commutes] at h
  obtain ⟨-, hp, -⟩ := liftHom_unit (n := n) (q := q) (e := 1) (v := v) _ _ _ hT hq R
  have h1 := congrArg (Units.map ((liftHom _ _ _ hT hq R : Algebra n q v →ₐ[K] B) :
    Algebra n q v →* B)) h
  have hF : F piUnit ^ k = 1 := by rw [← map_zpow, h, map_one]
  rw [map_zpow, hp, map_one, (hz _).mul_zpow, show Units.map (f : Algebra n q v →* B) piUnit ^ k = 1
    from hF, mul_one] at h1
  have : Nontrivial (Algebra n q v) := algebra_nontrivial q v
  have h2 : (AddMonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ) ^ k).toAdd 1 : B) =
      AddMonoidAlgebra.single 0 1 := congrArg Units.val ((map_zpow T _ k).trans h1)
  simpa using AddMonoidAlgebra.single_left_injective one_ne_zero h2

/-- On the weight lattice the element `π` has order `N`, whatever the parameters. -/
theorem weight_pi_orderOf (u v : Kˣ) :
    orderOf (Units.map (toWeight n u v : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →*
      WeightAlgebra n u v) piUnit) = n + 1 := by
  refine (orderOf_eq_iff n.succ_pos).2 ⟨by rw [← map_pow]; exact (toWeight_one n u v).2,
    fun k hk hk0 h => ?_⟩
  -- `π^k` carries the class of `X_1` to a multiple of that of `X_(k+1)`
  have h1 : weightPolynomialRep n u v (toWeight n u v ((piUnit ^ k :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra n _ _ v))
        (Submodule.Quotient.mk (mon (eps 0))) =
      ((u ^ (2 * k) : Kˣ) : K) • Submodule.Quotient.mk (mon (eps ⟨k, hk⟩)) := by
    rw [show weightPolynomialRep n u v (toWeight n u v _) = preWeightRep n u v _ from
      RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk ?_
    have h := shiftUnit_pow_eps (u ^ (2 * (n + 1))) (u ^ 2) (0 : Fin (n + 1)) k
    simp only [Fin.val_zero, Nat.zero_add, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, pow_zero,
      mul_one, ← pow_mul] at h
    rw [← h, ← (polynomialRep_units n _ _ v).2.1, ← map_pow]
    rfl
  rw [← map_pow] at h
  rw [show toWeight n u v _ = 1 from congrArg Units.val h, map_one, Module.End.one_apply] at h1
  have h2 := congrArg (weightLaurentEquiv (K := K) (n := n)) h1
  rw [weightLaurentEquiv_mon, map_smul, weightLaurentEquiv_mon] at h2
  have h3 : weightCoords n (eps ⟨k, hk⟩) = weightCoords n (eps 0) := by
    by_contra hne
    have := congrArg (fun g => AddMonoidAlgebra.coeff g (weightCoords n (eps 0))) h2
    simp [hne] at this
  obtain ⟨m, hm⟩ := weightCoords_eq_iff.1 h3
  have e1 := congrFun hm 0
  have e2 := congrFun hm ⟨k, hk⟩
  simp [eps, Fin.ext_iff, hk0.ne, hk0.ne'] at e1 e2
  omega

/-- Cherednik's group `Π ≅ P/Q`: the map `b ↦ π^(b_1 + ⋯ + b_N)` from `ℤ^N` onto the powers of `π` has
the root lattice `Q` as its kernel in the form of `GL_N`, and on the weight lattice, where `P` is
`ℤ^N` modulo `(1, …, 1)`, the sum of `Q` and the multiples of `(1, …, 1)`. -/
theorem pi_group (q u v : Kˣ) (b : Exponent n) :
    let A := Algebra n q v
    let Q := AddSubgroup.closure (Set.range (root (n := n)))
    ((piUnit : Aˣ) ^ (∑ i, b i) = 1 ↔ b ∈ Q) ∧
      (Units.map (toWeight n u v : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →*
        WeightAlgebra n u v) piUnit ^ (∑ i, b i) = 1 ↔
          b ∈ Q ⊔ AddSubgroup.zmultiples fun _ => 1) := by
  refine ⟨(pi_zpow_eq_one_iff q v _).trans mem_closure_root.symm, ?_⟩
  rw [← orderOf_dvd_iff_zpow_eq_one, weight_pi_orderOf, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨b - fun _ => m, mem_closure_root.2 ?_, fun _ => m, ⟨m, ?_⟩, sub_add_cancel _ _⟩
    · simp [Finset.sum_sub_distrib, hm]
    · funext j; simp
  · rintro ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    simp [Finset.sum_add_distrib, mem_closure_root.1 ha]

/-- The elements `X_i` commute. -/
theorem x_comm (q e v : Kˣ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Commute (x i : (ScaledAlgebra n q e v)ˣ) (x j) :=
  rels.lift_comm hi hj

/-- In one variable the only relations are the inverses and `π X = e q⁻¹ X π`. -/
theorem relation_one_variable (q e v : Kˣ) (a b : FreeAlgebra K (Gen 0)) :
    ScaledRelation 0 q e v a b ↔
      (a = freeX 0 * FreeAlgebra.ι K .xInv ∧ b = 1) ∨
      (a = FreeAlgebra.ι K .xInv * freeX 0 ∧ b = 1) ∨
      (a = freePi 0 * FreeAlgebra.ι K .piInv ∧ b = 1) ∨
      (a = FreeAlgebra.ι K .piInv * freePi 0 ∧ b = 1) ∨
      (a = freePi 0 * freeX 0 ∧ b = ((e : K) * (↑q⁻¹ : K)) • (freeX 0 * freePi 0)) := by
  have hl : Words.lift (freeT (K := K) 0) (freeX 0) 0 = freeX 0 := Words.lift_zero _ _
  constructor
  · intro h
    induction h using ScaledRelation.elim with
    | x_mul_inv => simp
    | inv_mul_x => simp
    | pi_mul_inv => simp
    | inv_mul_pi => simp
    | quadratic i h => omega
    | braid i h => omega
    | far i j h hj => omega
    | x_far j h hj => omega
    | x_braid h => omega
    | pi_shift i h => omega
    | pi_sq m h => omega
    | pi_x h => omega
    | pi_last => simp [hl]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .x_mul_inv
    · exact .inv_mul_x
    · exact .pi_mul_inv
    · exact .inv_mul_pi
    · simpa [hl] using ScaledRelation.pi_last (n := 0) (q := q) (e := e) (v := v)

/-- The relations of `GL_N` hold in its algebra, and `π X_N = q⁻¹ X_1 π` is among them. -/
theorem relation_gl (q v : Kˣ) :
    (∀ a b, Relation n q v a b → (mk n q 1 v a : Algebra n q v) = mk n q 1 v b) ∧
      Relation n q v (freePi n * Words.lift (freeT n) (freeX n) n)
        ((↑q⁻¹ : K) • (freeX n * freePi n)) := by
  refine ⟨fun a b h => mk_rel h, ?_⟩
  have h := ScaledRelation.pi_last (n := n) (q := q) (e := (1 : Kˣ)) (v := v)
  rwa [one_mul] at h

/-- Each `T_(i+1)` has the eigenvalues `t^(1/2)` and `-t^(-1/2)`. -/
theorem tUnit_quadratic (q e v : Kˣ) (i : ℕ) (hi : i < n) :
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * (tUnit i : (ScaledAlgebra n q e v)ˣ) =
      algebraMap K (ScaledAlgebra n q e v) ((v : K) - ↑v⁻¹) * (tUnit i : (ScaledAlgebra n q e v)ˣ) + 1 := by
  have h := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i hi)
  simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, ← val_tUnit] at h
  have h' := (hecke_inv h).2
  rw [sub_mul, sub_eq_iff_eq_add] at h'
  exact h'.trans (add_comm _ _)

/-- The product `X_1 ⋯ X_N` commutes with every `T_i`. -/
theorem tUnit_comm_prod (q e v : Kˣ) {i : ℕ} (hi : i < n) :
    Commute (tUnit i : (ScaledAlgebra n q e v)ˣ) (Words.liftProd tUnit xUnit (n + 1)) := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  have low : ∀ k ≤ i, Commute (tUnit i : (ScaledAlgebra n q e v)ˣ) (Words.liftProd tUnit xUnit k) := by
    intro k hk
    induction k with
    | zero => exact Commute.one_right _
    | succ k ih =>
      exact (ih (by omega)).mul_right (R.t_lift hi (by omega) (by omega) (by omega))
  have high : ∀ k, i + 2 ≤ k → k ≤ n + 1 →
      Commute (tUnit i : (ScaledAlgebra n q e v)ˣ) (Words.liftProd tUnit xUnit k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [Words.liftProd, Words.liftProd, mul_assoc]
      refine (low i le_rfl).mul_right ?_
      have h := (R.lift_comm (i := i) (j := i + 1) (by omega) (by omega)).eq
      rw [Words.lift_succ] at h ⊢
      generalize (Words.lift tUnit xUnit i : (ScaledAlgebra n q e v)ˣ) = a at h ⊢
      generalize (tUnit i : (ScaledAlgebra n q e v)ˣ) = t at h ⊢
      show t * (a * (t * a * t)) = a * (t * a * t) * t
      conv_rhs => rw [h]
      simp only [mul_assoc]
    | succ k hk ih =>
      intro hk'
      exact (ih (by omega)).mul_right (R.t_lift hi (by omega) (by omega) (by omega))
  exact high (n + 1) (by omega) le_rfl

/-- In every rank `π` moves `X_1 ⋯ X_N` past itself with the factor `e^N q⁻¹`. -/
theorem piUnit_mul_prod (q e v : Kˣ) :
    piUnit * Words.liftProd tUnit xUnit (n + 1) =
      scalar (ScaledAlgebra n q e v) (e ^ (n + 1) * q⁻¹) *
        Words.liftProd tUnit xUnit (n + 1) * piUnit := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  let A := ScaledAlgebra n q e v
  let L : ℕ → Aˣ := Words.liftProd tUnit xUnit
  let E : Aˣ := scalar A e
  have hk : ∀ k ≤ n, piUnit * L k = E ^ k * (xUnit⁻¹ * L (k + 1)) * piUnit := by
    intro k hk
    induction k with
    | zero => simp [L, Words.liftProd, Words.lift_zero]
    | succ k ih =>
      calc piUnit * (L k * Words.lift tUnit xUnit k)
          = piUnit * L k * Words.lift tUnit xUnit k := (mul_assoc _ _ _).symm
        _ = E ^ k * (xUnit⁻¹ * L (k + 1)) * (piUnit * Words.lift tUnit xUnit k) := by
            rw [ih (by omega), mul_assoc]
        _ = E ^ k * (xUnit⁻¹ * L (k + 1) * E) * Words.lift tUnit xUnit (k + 1) * piUnit := by
            rw [R.p_lift (by omega)]
            simp only [mul_assoc]
            rfl
        _ = E ^ k * (E * (xUnit⁻¹ * L (k + 1))) * Words.lift tUnit xUnit (k + 1) * piUnit := by
            rw [(scalar_central e (xUnit⁻¹ * L (k + 1))).eq]
        _ = E ^ (k + 1) * (xUnit⁻¹ * L (k + 1 + 1)) * piUnit := by
            simp only [L, pow_succ, Words.liftProd, mul_assoc]
  have hx : Commute (xUnit : Aˣ) (L (n + 1)) := by
    have : ∀ k ≤ n + 1, Commute (xUnit : Aˣ) (L k) := by
      intro k hk
      induction k with
      | zero => exact Commute.one_right _
      | succ k ih => exact (ih (by omega)).mul_right (R.x_lift (by omega))
    exact this _ le_rfl
  calc piUnit * (L n * Words.lift tUnit xUnit n)
      = E ^ n * (xUnit⁻¹ * L (n + 1)) * (piUnit * Words.lift tUnit xUnit n) := by
        rw [← mul_assoc, hk n le_rfl, mul_assoc]
    _ = E ^ n * (xUnit⁻¹ * L (n + 1) * scalar A (e * q⁻¹)) * xUnit * piUnit := by
        rw [R.p_last]
        simp only [mul_assoc]
        rfl
    _ = E ^ n * scalar A (e * q⁻¹) * L (n + 1) * piUnit := by
        rw [← (scalar_central _ (xUnit⁻¹ * L (n + 1))).eq, ← hx.inv_left.symm.eq]
        simp only [mul_assoc, inv_mul_cancel_left]
        rfl
    _ = scalar A (e ^ (n + 1) * q⁻¹) * L (n + 1) * piUnit := by
        rw [show E ^ n = scalar A (e ^ n) from (map_pow (Units.map (algebraMap K A).toMonoidHom) e n).symm,
          scalar, scalar, scalar, ← map_mul, pow_succ, mul_assoc (e ^ n)]

/-- The product of the variables: `π X_1 ⋯ X_N = q⁻¹ X_1 ⋯ X_N π` in the form of `GL_N`. -/
theorem gl_product (q v : Kˣ) :
    mk n q 1 v (freePi n * Words.liftProd (freeT n) (freeX n) (n + 1)) =
      ((q⁻¹ : Kˣ) : K) • mk n q 1 v (Words.liftProd (freeT n) (freeX n) (n + 1) * freePi n) := by
  have h : mk n q 1 v (Words.liftProd (freeT n) (freeX n) (n + 1)) =
      (Words.liftProd tUnit xUnit (n + 1) : (Algebra n q v)ˣ) := by
    rw [Words.map_liftProd (mk n q 1 v), ← Units.coeHom_apply, Words.map_liftProd]
    exact congrArg (fun t => Words.liftProd t _ (n + 1)) (funext fun i => (val_tUnit i).symm)
  have h1 := congrArg Units.val (piUnit_mul_prod (n := n) q 1 v)
  rw [map_mul, map_mul, h, Algebra.smul_def]
  rw [one_pow, one_mul, mul_assoc] at h1
  exact h1

/-- The inverses of the `T_i` and of `X_1` satisfy the relations with inverse parameters. -/
theorem rels_inv {G : Type*} [Group G] {t : ℕ → G} {x p e z : G} (R : Words.Rels n t x p e z) :
    Words.Rels n (fun i => (t i)⁻¹) x⁻¹ p e⁻¹ z⁻¹ := by
  have key : ∀ {a b c : G}, (∀ g, Commute c g) → p * a = c * b * p → p * a⁻¹ = c⁻¹ * b⁻¹ * p :=
    fun {a b c} hc h => by
      calc p * a⁻¹ = (p * a * p⁻¹)⁻¹ * p := by group
        _ = c⁻¹ * b⁻¹ * p := by rw [h, mul_inv_cancel_right, (hc b).eq, mul_inv_rev]
  have hl : ∀ k, Words.lift (fun i => (t i)⁻¹) x⁻¹ k = (Words.lift t x k)⁻¹ := fun k => by
    induction k with
    | zero => rw [Words.lift_zero, Words.lift_zero]
    | succ k ih => rw [Words.lift_succ, Words.lift_succ, ih]; group
  refine Words.Rels.mk (fun g => (R.e_central g).inv_left) (fun g => (R.z_central g).inv_left)
    (fun i h => ?_) (fun i j h hj => (R.far i j h hj).inv_inv)
    (fun j h hj => (R.x_far j h hj).inv_inv) (fun h => ?_) (fun i h => ?_) (fun m h => ?_)
    (fun h => ?_) (hl n ▸ key R.z_central R.p_last)
  · simpa only [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) (R.braid i h)
  · simpa only [mul_inv_rev, mul_assoc] using (R.x_braid h).inv_inv
  · simpa using key (c := 1) (fun g => Commute.one_left g) ((R.p_shift i h).trans (by group))
  · rw [eq_inv_mul_iff_mul_eq, ← mul_assoc (t 0), ← R.p_sq m h, mul_inv_cancel_right]
  · have h1 := key R.e_central (R.p_x h)
    rw [h1]
    group

/-- The elements `Y_1 = c T_1 ⋯ T_n π⁻¹` and `Y_(i+1) = T_i⁻¹ Y_i T_i⁻¹` commute with each other, and
`T_i` commutes with the others than `Y_i` and `Y_(i+1)`. -/
theorem rels_y {G : Type*} [Group G] {t : ℕ → G} {x p e z c : G} (R : Words.Rels n t x p e z)
    (hc : ∀ g, Commute c g) :
    let Y := Words.lift (fun i => (t i)⁻¹) (c * (Words.up t n * p⁻¹))
    (∀ i j, i ≤ n → j ≤ n → Commute (Y i) (Y j)) ∧
      ∀ i k, i < n → k ≤ n → k ≠ i → k ≠ i + 1 → Commute (t i) (Y k) := by
  intro Y
  let s : ℕ → G := fun i => (t i)⁻¹
  let Z : G := (p * Words.down s n)⁻¹
  have S := (rels_inv R).reverse
  have hd : ∀ k, (Words.down s k)⁻¹ = Words.up t k := fun k => by
    induction k with
    | zero => simp [Words.down, Words.up]
    | succ k ih => rw [Words.down, mul_inv_rev, ih, inv_inv, Words.up]
  have hY : ∀ k, Y k = c * Words.lift s Z k := fun k => by
    simp only [Y, Words.lift, Z, mul_inv_rev, hd]
    rw [← mul_assoc _ c, ← (hc _).eq]
    simp only [s, mul_assoc]
  have hl : ∀ k, Words.lift (fun i => MulOpposite.op (s i)) (MulOpposite.op Z) k =
      MulOpposite.op (Words.lift s Z k) := fun k => by
    rw [Words.lift, Words.down_op, Words.up_op, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      Words.lift, mul_assoc]
  refine ⟨fun i j hi hj => ?_, fun i k hi hk h1 h2 => ?_⟩
  · rw [hY, hY]
    have h : Commute (Words.lift s Z i) (Words.lift s Z j) := by
      have := (S.lift_comm hi hj).unop
      rwa [hl, hl] at this
    exact ((hc _).mul_left (((hc _).symm).mul_right h))
  · rw [hY]
    have h := (S.t_lift hi hk h1 h2).unop
    rw [hl] at h
    exact (hc _).symm.mul_right (by simpa using h.inv_left)

/-- The relations of Gorsky–Neguț hold with the same `q`, for `Y_1 = t^((N-1)/2) T_1 ⋯ T_(N-1) π⁻¹` and
`Y_(i+1) = T_i⁻¹ Y_i T_i⁻¹`, and `π` is a word in `Y_1` and the `T_i`. -/
theorem gorskyNegut_relations (q v : Kˣ) :
    let A := Algebra n q v
    let Y : ℕ → Aˣ :=
      Words.lift (fun i => (tUnit i)⁻¹) (scalar A (v ^ n) * (Words.up tUnit n * piUnit⁻¹))
    let P : Aˣ := Words.liftProd tUnit xUnit (n + 1)
    Y 0 * P = scalar A q * (P * Y 0) ∧
      (0 < n → (x 0)⁻¹ * Y 1 = Y 1 * (x 0)⁻¹ * ((tUnit 0)⁻¹ * (tUnit 0)⁻¹)) ∧
      (∀ i j, i ≤ n → j ≤ n → Commute (x i : Aˣ) (x j) ∧ Commute (Y i) (Y j)) ∧
      (∀ i k, i < n → k ≤ n → k ≠ i → k ≠ i + 1 →
        Commute (tUnit i : Aˣ) (x k) ∧ Commute (tUnit i) (Y k)) ∧
      piUnit = (Y 0)⁻¹ * (scalar A (v ^ n) * Words.up tUnit n) := by
  intro A Y P
  have R := rels (n := n) (q := q) (e := 1) (v := v)
  have x0 : (x 0 : Aˣ) = xUnit := Words.lift_zero ..
  have hone : scalar A (1 : Kˣ) = 1 := map_one (Units.map (algebraMap K A).toMonoidHom)
  have hY := rels_y R (scalar_central (v ^ n))
  have Y0 : Y 0 = scalar A (v ^ n) * (Words.up tUnit n * piUnit⁻¹) := Words.lift_zero _ _
  have Y1 : Y 1 = (tUnit 0)⁻¹ * Y 0 * (tUnit 0)⁻¹ := Words.lift_succ _ _ 0
  refine ⟨?_, fun hn => ?_, fun i j hi hj => ⟨x_comm q 1 v hi hj, hY.1 i j hi hj⟩,
    fun i k hi hk h1 h2 => ⟨R.t_lift hi hk h1 h2, hY.2 i k hi hk h1 h2⟩, ?_⟩
  · have hP : piUnit⁻¹ * P = scalar A q * (P * piUnit⁻¹) := by
      have h : piUnit * P = scalar A q⁻¹ * P * (piUnit : Aˣ) := by
        rw [piUnit_mul_prod q 1 v, one_pow, one_mul]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← (scalar_central q (piUnit : Aˣ)).eq,
        mul_assoc (scalar A q), ← mul_assoc piUnit, h, mul_inv_cancel_right, scalar, scalar,
        ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have hT : Commute (Words.up tUnit n) P :=
      (Words.commute_up _ P n fun i hi => (tUnit_comm_prod q 1 v hi).symm).symm
    rw [Y0, mul_assoc, mul_assoc, hP, ← (scalar_central q (Words.up tUnit n : Aˣ)).left_comm,
      ← mul_assoc (Words.up tUnit n), hT.eq,
      ← (scalar_central q (scalar A (v ^ n) : Aˣ)).left_comm,
      mul_assoc P, (scalar_central (v ^ n) (P : Aˣ)).left_comm]
  · obtain ⟨S, hS, hc⟩ : ∃ S : Aˣ, Words.up tUnit n = tUnit 0 * S ∧ Commute xUnit S := by
      refine ⟨(tUnit 0)⁻¹ * Words.up tUnit n, (mul_inv_cancel_left _ _).symm, ?_⟩
      have : ∀ k, 1 ≤ k → k ≤ n → Commute (xUnit : Aˣ) ((tUnit 0)⁻¹ * Words.up tUnit k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; simp [Words.up]
        | succ k hk ih =>
          intro hk'
          rw [Words.up, ← mul_assoc]
          exact (ih (by omega)).mul_right (R.x_far k hk (by omega))
      exact this n hn le_rfl
    have hx : xUnit⁻¹ * piUnit⁻¹ = piUnit⁻¹ * (tUnit 0 * (xUnit : Aˣ) * tUnit 0)⁻¹ := by
      have h := R.p_x hn
      rw [hone, one_mul] at h
      rw [← mul_inv_rev, h, mul_inv_rev]
    have key : ∀ (c : Aˣ), (∀ g, Commute c g) →
        xUnit⁻¹ * ((tUnit 0)⁻¹ * (c * (tUnit 0 * S * piUnit⁻¹)) * (tUnit 0)⁻¹) =
          (tUnit 0)⁻¹ * (c * (tUnit 0 * S * piUnit⁻¹)) * (tUnit 0)⁻¹ * xUnit⁻¹ *
            ((tUnit 0)⁻¹ * (tUnit 0)⁻¹) := by
      intro c hc'
      have e : (tUnit 0)⁻¹ * (c * (tUnit 0 * S * piUnit⁻¹)) = c * (S * piUnit⁻¹) := by
        rw [← (hc' _).left_comm]; group
      rw [e]
      calc xUnit⁻¹ * (c * (S * piUnit⁻¹) * (tUnit 0)⁻¹)
          = c * (xUnit⁻¹ * S) * piUnit⁻¹ * (tUnit 0)⁻¹ := by
            rw [← mul_assoc, ← mul_assoc, (hc' xUnit⁻¹).symm.eq]; group
        _ = c * S * (xUnit⁻¹ * piUnit⁻¹) * (tUnit 0)⁻¹ := by rw [hc.inv_left.eq]; group
        _ = _ := by rw [hx]; group
    rw [Y1, Y0, x0, hS]
    exact key _ (scalar_central _)
  · simp [Y0]

/-- Conversely, invertible elements that satisfy Gorsky–Neguț's relations give a map from the
algebra: `π = Y_1⁻¹ (t^((N-1)/2) T_1 ⋯ T_(N-1))` satisfies the relations with `π`. -/
theorem gorskyNegut_converse {B : Type*} [Ring B] [_root_.Algebra K B] (q v : Kˣ) (T : ℕ → Bˣ) (X Y : Bˣ) (hT : ∀ i, n ≤ i → T i = 1)
    (quadratic : ∀ i < n, ((T i : B) - algebraMap K B (v : K)) *
      ((T i : B) + algebraMap K B (↑v⁻¹ : K)) = 0)
    (braid : ∀ i, i + 1 < n → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
    (far : ∀ i j, i + 1 < j → j < n → Commute (T i) (T j))
    (t_x : ∀ i k, i < n → k ≤ n → k ≠ i → k ≠ i + 1 → Commute (T i) (Words.lift T X k))
    (x_x : ∀ i j, i ≤ n → j ≤ n → Commute (Words.lift T X i) (Words.lift T X j))
    (t_y : ∀ j, 1 ≤ j → j < n → Commute (T j) Y)
    (y_y : 0 < n → Commute Y ((T 0)⁻¹ * Y * (T 0)⁻¹))
    (y_prod : Y * Words.liftProd T X (n + 1) =
      scalar B q * (Words.liftProd T X (n + 1) * Y))
    (x_y : 0 < n → X⁻¹ * ((T 0)⁻¹ * Y * (T 0)⁻¹) =
      (T 0)⁻¹ * Y * (T 0)⁻¹ * X⁻¹ * ((T 0)⁻¹ * (T 0)⁻¹)) :
    ∃ f : Algebra n q v →ₐ[K] B,
      Units.map (f : Algebra n q v →* B) xUnit = X ∧
        (∀ i, Units.map (f : Algebra n q v →* B) (tUnit i) = T i) ∧
        Units.map (f : Algebra n q v →* B) piUnit =
          Y⁻¹ * (scalar B (v ^ n) * Words.up T n) := by
  have hc : ∀ (c : Kˣ) (g : Bˣ), Commute (scalar B c) g := scalar_central
  have shift : ∀ k, k ≤ n → ∀ j, j + 1 < k → Words.up T k * T j = T (j + 1) * Words.up T k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge (j + 1) k with h | h
      · rw [Words.up, mul_assoc, ← (far j k h (by omega)).eq, ← mul_assoc, ih (by omega) j h,
          mul_assoc]
      · obtain rfl : k = j + 1 := by omega
        have hu : Commute (T (j + 1)) (Words.up T j) :=
          Words.commute_up T _ j fun i hi => (far i (j + 1) (by omega) (by omega)).symm
        rw [Words.up, Words.up]
        calc Words.up T j * T j * T (j + 1) * T j
            = Words.up T j * (T j * T (j + 1) * T j) := by group
          _ = Words.up T j * T (j + 1) * (T j * T (j + 1)) := by
              rw [braid j (by omega)]; group
          _ = T (j + 1) * (Words.up T j * T j * T (j + 1)) := by rw [← hu.eq]; group
  set p : Bˣ := Y⁻¹ * Words.up T n with hp
  have p_shift : ∀ i, i + 1 < n → p * T i = T (i + 1) * p := fun i hi => by
    rw [hp, mul_assoc, shift n le_rfl i hi, ← mul_assoc,
      ← (t_y (i + 1) (by omega) hi).inv_right.eq, mul_assoc]
  have p_sq : ∀ m, n = m + 1 → p * p * T m = T 0 * (p * p) := by
    intro m hm
    set Y₂ := (T 0)⁻¹ * Y * (T 0)⁻¹ with hY₂
    have hpair : Commute (T 0)⁻¹ (Y * Y₂) := by
      show (T 0)⁻¹ * (Y * Y₂) = Y * Y₂ * (T 0)⁻¹
      calc (T 0)⁻¹ * (Y * Y₂) = (T 0)⁻¹ * Y * (T 0)⁻¹ * Y * (T 0)⁻¹ := by rw [hY₂]; group
        _ = Y₂ * Y * (T 0)⁻¹ := by rw [hY₂]
        _ = Y * Y₂ * (T 0)⁻¹ := by rw [(y_y (by omega)).eq]
    set S := (T 0)⁻¹ * Words.up T n
    have hS : Words.up T n = T 0 * S := (mul_inv_cancel_left _ _).symm
    have hcomm : Commute Y⁻¹ S := by
      have : ∀ k, 1 ≤ k → k ≤ n → Commute Y⁻¹ ((T 0)⁻¹ * Words.up T k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; simp [Words.up]
        | succ k hk ih =>
          intro hk'
          rw [Words.up, ← mul_assoc]
          exact (ih (by omega)).mul_right (t_y k hk (by omega)).symm.inv_left
      exact this n (by omega) le_rfl
    have hpp : p * p = (Y₂ * Y)⁻¹ * ((T 0)⁻¹ * S * Words.up T n) := by
      calc p * p = Y⁻¹ * T 0 * (S * Y⁻¹) * Words.up T n := by rw [hp]; nth_rw 1 [hS]; group
        _ = Y⁻¹ * T 0 * (Y⁻¹ * S) * Words.up T n := by rw [hcomm.eq]
        _ = _ := by rw [hY₂]; group
    have hu : Commute (T 0) (Y₂ * Y)⁻¹ := by
      rw [(y_y (by omega)).eq] at hpair
      simpa using hpair.inv_left.inv_right
    have hU : Words.up T n * Words.up T m = S * Words.up T n := by
      have : ∀ k, k ≤ m → Words.up T n * Words.up T k =
          (T 0)⁻¹ * Words.up T (k + 1) * Words.up T n := by
        intro k hk
        induction k with
        | zero => simp [Words.up]
        | succ k ih =>
          rw [Words.up, ← mul_assoc, ih (by omega), mul_assoc, shift n le_rfl k (by omega)]
          show _ = (T 0)⁻¹ * (Words.up T (k + 1) * T (k + 1)) * Words.up T n
          group
      simpa [hm, S] using this m le_rfl
    have hlast : Words.up T n = Words.up T m * T m := by rw [hm]; rfl
    have hUU : S * Words.up T n * T m = T 0 * (S * Words.up T n) := by
      rw [← mul_assoc, ← hS, ← hU]
      nth_rw 3 [hlast]
      group
    have hW : (T 0)⁻¹ * S * Words.up T n * T m = T 0 * ((T 0)⁻¹ * S * Words.up T n) :=
      calc _ = (T 0)⁻¹ * (S * Words.up T n * T m) := by group
        _ = _ := by rw [hUU]; group
    rw [hpp, mul_assoc, hW, ← mul_assoc, ← hu.eq, mul_assoc]
  have x_lift : ∀ k, k ≤ n → Commute X (Words.lift T X k) := fun k hk => by
    simpa [Words.lift_zero] using x_x 0 k (Nat.zero_le _) hk
  have p_x : 0 < n → p * X = T 0 * X * T 0 * p := by
    intro hn
    have hS : Commute X ((T 0)⁻¹ * Words.up T n) := by
      have : ∀ k, 1 ≤ k → k ≤ n → Commute X ((T 0)⁻¹ * Words.up T k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; simp [Words.up]
        | succ k hk ih =>
          intro hk'
          rw [Words.up, ← mul_assoc]
          refine (ih (by omega)).mul_right ?_
          simpa [Words.lift_zero] using (t_x k 0 (by omega) (by omega) (by omega) (by omega)).symm
      exact this n hn le_rfl
    have h := congrArg (·⁻¹) (x_y hn)
    simp only [mul_inv_rev, inv_inv] at h
    calc p * X = Y⁻¹ * T 0 * ((T 0)⁻¹ * Words.up T n * X) := by rw [hp]; group
      _ = (T 0)⁻¹ * ((T 0 * (Y⁻¹ * T 0)) * X) * ((T 0)⁻¹ * Words.up T n) := by
          rw [← hS.eq]; group
      _ = (T 0)⁻¹ * (T 0 * T 0 * (X * (T 0 * (Y⁻¹ * T 0)))) * ((T 0)⁻¹ * Words.up T n) := by
          rw [h]
      _ = T 0 * X * T 0 * p := by rw [hp]; group
  have p_lift : ∀ i < n, p * Words.lift T X i = Words.lift T X (i + 1) * p := by
    intro i hi
    induction i with
    | zero => simpa [Words.lift_succ, Words.lift_zero] using p_x hi
    | succ i ih =>
      rw [Words.lift_succ, Words.lift_succ T X (i + 1)]
      simp only [← mul_assoc]
      rw [p_shift i hi, mul_assoc (T (i + 1)), ih (by omega)]
      simp only [mul_assoc]
      rw [p_shift i hi]
  have t_prod : ∀ i < n, ∀ k, k ≤ n + 1 → k ≠ i + 1 → Commute (T i) (Words.liftProd T X k) := by
    intro i hi k hk
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hne
      rcases k with _ | k
      · exact Commute.one_right _
      by_cases h : k = i + 1
      · subst h
        simp only [Words.liftProd, mul_assoc]
        refine (ih i (by omega) (by omega) (by omega)).mul_right ?_
        have hx := (x_x i (i + 1) (by omega) (by omega)).eq
        rw [Words.lift_succ] at hx ⊢
        show T i * (Words.lift T X i * _) = Words.lift T X i * _ * T i
        calc T i * (Words.lift T X i * (T i * Words.lift T X i * T i))
            = (T i * Words.lift T X i * T i * Words.lift T X i) * T i := by group
          _ = _ := by rw [← hx]
      · exact (ih k (by omega) (by omega) (by omega)).mul_right
          (t_x i k hi (by omega) (by omega) h)
  have p_last : p * Words.lift T X n = scalar B q⁻¹ * X * p := by
    let S : ℕ → Bˣ := fun k => X⁻¹ * Words.liftProd T X (k + 1)
    have hSk : ∀ k, k ≤ n → p * Words.liftProd T X k = S k * p := by
      intro k hk
      induction k with
      | zero => simp [S, Words.liftProd, Words.lift_zero]
      | succ k ih =>
        rw [Words.liftProd, ← mul_assoc, ih (by omega), mul_assoc, p_lift k hk, ← mul_assoc]
        simp [S, Words.liftProd, mul_assoc]
    have hXP : Commute X (Words.liftProd T X (n + 1)) := by
      have : ∀ k, k ≤ n + 1 → Commute X (Words.liftProd T X k) := by
        intro k hk
        induction k with
        | zero => exact Commute.one_right _
        | succ k ih => exact (ih (by omega)).mul_right (x_lift k (by omega))
      exact this _ le_rfl
    have hUP : Commute (Words.up T n) (Words.liftProd T X (n + 1)) :=
      (Words.commute_up T _ n fun i hi => (t_prod i hi (n + 1) le_rfl (by omega)).symm).symm
    have hPY : Y⁻¹ * Words.liftProd T X (n + 1) =
        scalar B q⁻¹ * (Words.liftProd T X (n + 1) * Y⁻¹) := by
      have h : Words.liftProd T X (n + 1) * Y =
          scalar B q⁻¹ * (Y * Words.liftProd T X (n + 1)) := by
        rw [y_prod, ← mul_assoc, scalar, scalar, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← (hc q⁻¹ Y).eq, mul_assoc, ← mul_assoc Y,
        ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
    have hfull : p * Words.liftProd T X (n + 1) =
        scalar B q⁻¹ * Words.liftProd T X (n + 1) * p := by
      rw [hp, mul_assoc, hUP.eq, ← mul_assoc, hPY]
      group
    have hsplit : S n * (p * Words.lift T X n) = S n * (scalar B q⁻¹ * X * p) := by
      rw [← mul_assoc, ← hSk n le_rfl, mul_assoc]
      show p * Words.liftProd T X (n + 1) = _
      rw [hfull]
      calc scalar B q⁻¹ * Words.liftProd T X (n + 1) * p
          = scalar B q⁻¹ * (X⁻¹ * (Words.liftProd T X (n + 1) * X)) * p := by
            rw [← hXP.eq]; group
        _ = scalar B q⁻¹ * S n * X * p := by simp only [S]; group
        _ = _ := by rw [(hc q⁻¹ (S n)).eq]; group
    exact mul_left_cancel hsplit
  have R : Words.Rels n T X (Y⁻¹ * (scalar B (v ^ n) * Words.up T n)) (scalar B (1 : Kˣ))
      (scalar B (1 * q⁻¹)) := by
    have hz : Y⁻¹ * (scalar B (v ^ n) * Words.up T n) = scalar B (v ^ n) * p := by
      rw [hp, ← mul_assoc, ← (hc _ Y⁻¹).eq, mul_assoc]
    rw [hz]
    have hone : scalar B (1 : Kˣ) = 1 := map_one (Units.map (algebraMap K B).toMonoidHom)
    refine Words.Rels.mk (hc _) (hc _) braid far
      (fun j h1 hj => by simpa [Words.lift_zero] using
        (t_x j 0 hj (Nat.zero_le _) (by omega) (by omega)).symm)
      (fun hn => by simpa [Words.lift_succ, Words.lift_zero] using x_lift 1 hn) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mul_assoc, p_shift i hi, ← mul_assoc, (hc _ (T (i + 1))).eq, mul_assoc]
    · intro m hm
      have h : scalar B (v ^ n) * p * (scalar B (v ^ n) * p) =
          scalar B (v ^ n) * scalar B (v ^ n) * (p * p) := by
        rw [mul_assoc, ← mul_assoc p, ← (hc _ p).eq]; group
      rw [h, mul_assoc _ (p * p), p_sq m hm, ← mul_assoc, ← mul_assoc,
        ((hc _ (T 0)).mul_left (hc _ (T 0))).eq]
      group
    · intro hn
      rw [mul_assoc, p_x hn, hone, one_mul, ← mul_assoc, (hc _ (T 0 * X * T 0)).eq, mul_assoc]
    · rw [mul_assoc, p_last, one_mul, ← mul_assoc, (hc _ (scalar B q⁻¹ * X)).eq, mul_assoc]
  obtain ⟨h1, h2, h3⟩ := liftHom_unit (q := q) (e := (1 : Kˣ)) T X _ hT quadratic R
  exact ⟨liftHom T X _ hT quadratic R, h1, h3, h2⟩

/-- Conjugation by `π` carries `X_(α_i)` to `X_(α_(i+1))` for `i < n` and `X_(α_n)` to
`X_0 = q X_θ⁻¹`. -/
theorem root_cycle (q v : Kˣ) (m : ℕ) :
    let A := Algebra (m + 1) q v
    (∀ i < m, piUnit * (x i * (x (i + 1))⁻¹) * piUnit⁻¹ = (x (i + 1) * (x (i + 2))⁻¹ : Aˣ)) ∧
      piUnit * (x m * (x (m + 1))⁻¹) * piUnit⁻¹ =
        (scalar A q * (x 0 * (x (m + 1))⁻¹)⁻¹ : Aˣ) := by
  refine ⟨fun _ hi => pi_conj_root (Nat.succ_lt_succ hi), ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact pi_conj_last_root

/-- Cherednik's relation (v) for every weight, in the form of `GL_N`: `π X_b π⁻¹ = q^(-b_N) X_(π b)`,
where `π` permutes the coordinates of `b` in a cycle. -/
theorem pi_weight (q v : Kˣ) (b : Exponent n) :
    let A := Algebra n q v
    mk n q 1 v (freePi n) * (ofLaurent (mon b) : A) =
      ((q ^ (-b (Fin.last n)) : Kˣ) : K) •
        ((ofLaurent (mon (b ∘ (finRotate (n + 1)).symm)) : A) * mk n q 1 v (freePi n)) := by
  intro A
  refine (piUnit_mul_ofLaurent (mon b)).trans ?_
  rw [shift_mon, map_smul, smul_mul_assoc]
  simp [shiftScalar]
  rfl

end DAHA.TypeA.PresentationSanity
