import Canon.Skein.Cluster.QuantumEnsemble.Torus
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The mutation of a quantum double at `q = 1`

At `q = 1` the functions on the quantum torus of a double are Laurent polynomials, and their field
of fractions is a field of rational functions. Each coordinate is multiplied under the mutation in
direction `l` by a rational function in coordinates that the mutation fixes; so the formulas give an
automorphism of the field, and the mutation exists over every field.
-/

noncomputable section

open Module

namespace ComplementaryLemmas.ClassicalDouble

variable (k : Type) [Field k] {σ : Type}

/-- The rational functions in a set of variables. -/
abbrev Functions (σ : Type) : Type := FractionRing (MvPolynomial σ k)

/-- A variable, as a rational function. -/
def var (s : σ) : Functions k σ := algebraMap (MvPolynomial σ k) _ (MvPolynomial.X s)

/-- The rational functions in the variables of a subset. -/
abbrev functionsIn (T : Set σ) : IntermediateField k (Functions k σ) :=
  IntermediateField.adjoin k (var k '' T)

variable {k}

/-- Maps out of the rational functions agree if they agree on the variables. -/
theorem algHom_ext {L : Type*} [Field L] [Algebra k L] {f g : Functions k σ →ₐ[k] L}
    (h : ∀ s, f (var k s) = g (var k s)) : f = g := by
  have h1 : f.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Functions k σ)) =
      g.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Functions k σ)) :=
    MvPolynomial.algHom_ext h
  refine AlgHom.ext fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) z
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (AlgHom.congr_fun h1 a) (AlgHom.congr_fun h1 b)

/-- Variables stay algebraically independent when each is multiplied by a rational function in the
variables that are not changed. -/
theorem algebraicIndependent_var_mul [Finite σ] {T : Set σ} {c : σ → Functions k σ}
    (hT : ∀ s ∈ T, c s = 1) (hc : ∀ s, c s ∈ functionsIn k T) (h0 : ∀ s, c s ≠ 0) :
    AlgebraicIndependent k fun s => var k s * c s := by
  have : Algebra.IsAlgebraic (MvPolynomial σ k) (Functions k σ) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := Functions k σ)).2 inferInstance
  have hX : IsTranscendenceBasis k (var k : σ → Functions k σ) :=
    (IsTranscendenceBasis.mvPolynomial σ k).algebraMap_comp
  let A := Algebra.adjoin k (Set.range fun s => var k s * c s)
  have h1 (z : Functions k σ) (hz : z ∈ functionsIn k T) : IsAlgebraic A z := by
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨s, hs, rfl⟩ := hz
      refine isAlgebraic_algebraMap (⟨var k s, Algebra.subset_adjoin ⟨s, ?_⟩⟩ : A)
      change var k s * c s = var k s
      rw [hT s hs, mul_one]
    | algebraMap q => exact isAlgebraic_algebraMap (algebraMap k A q)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
    | inv _ _ h1 => exact h1.inv
  have h2 (s : σ) : IsAlgebraic A (var k s) := by
    have := (isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨s, rfl⟩⟩ : A)).mul
      (h1 _ (hc s)).inv
    rwa [show algebraMap A (Functions k σ) ⟨_, Algebra.subset_adjoin ⟨s, rfl⟩⟩ =
      var k s * c s from rfl, mul_inv_cancel_right₀ (h0 s)] at this
  have h3 (p : MvPolynomial σ k) : IsAlgebraic A (algebraMap _ (Functions k σ) p) := by
    induction p using MvPolynomial.induction_on with
    | C q =>
      exact (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (Functions k σ) q) ▸
        isAlgebraic_algebraMap (algebraMap k A q)
    | add _ _ h1 h2 => rw [map_add]; exact h1.add h2
    | mul_X _ s h => rw [map_mul]; exact h.mul (h2 s)
  have : Algebra.IsAlgebraic A (Functions k σ) := ⟨fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) z
    rw [div_eq_mul_inv]
    exact (h3 a).mul (h3 b).inv⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k _
    hX.cardinalMk_eq_trdeg.le).1

/-- Each variable times a rational function, as a map of the rational functions. -/
def scaleHom [Finite σ] {T : Set σ} {c : σ → Functions k σ} (hT : ∀ s ∈ T, c s = 1)
    (hc : ∀ s, c s ∈ functionsIn k T) (h0 : ∀ s, c s ≠ 0) : Functions k σ →ₐ[k] Functions k σ :=
  IsFractionRing.liftAlgHom (algebraicIndependent_var_mul hT hc h0)

section Scale

variable [Finite σ] {T : Set σ} {c : σ → Functions k σ} (hT : ∀ s ∈ T, c s = 1)
  (hc : ∀ s, c s ∈ functionsIn k T) (h0 : ∀ s, c s ≠ 0)

/-- The value of the map at a variable. -/
theorem scaleHom_var (s : σ) : scaleHom hT hc h0 (var k s) = var k s * c s :=
  (IsFractionRing.lift_algebraMap (algebraicIndependent_var_mul hT hc h0) _).trans
    (MvPolynomial.aeval_X _ s)

/-- The map fixes the rational functions in the variables that it fixes. -/
theorem scaleHom_eq_self {z : Functions k σ} (hz : z ∈ functionsIn k T) :
    scaleHom hT hc h0 z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨s, hs, rfl⟩ := hz
    rw [scaleHom_var, hT s hs, mul_one]
  | algebraMap q => exact AlgHom.commutes _ q
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2]
  | mul _ _ _ _ h1 h2 => rw [map_mul, h1, h2]
  | inv _ _ h1 => rw [map_inv₀, h1]

/-- Scaling by inverse factors gives inverse maps. -/
theorem scaleHom_comp {c' : σ → Functions k σ} (hT' : ∀ s ∈ T, c' s = 1)
    (hc' : ∀ s, c' s ∈ functionsIn k T) (h0' : ∀ s, c' s ≠ 0) (h : ∀ s, c s * c' s = 1) :
    (scaleHom hT hc h0).comp (scaleHom hT' hc' h0') = AlgHom.id k _ :=
  algHom_ext fun s => by
    rw [AlgHom.comp_apply, scaleHom_var, map_mul, scaleHom_var, scaleHom_eq_self hT hc h0 (hc' s),
      mul_assoc, h, mul_one, AlgHom.id_apply]

/-- The automorphism of the rational functions that multiplies each variable by a rational function
in the variables that it fixes. -/
def scale : Functions k σ ≃ₐ[k] Functions k σ :=
  have hT' : ∀ s ∈ T, (c s)⁻¹ = 1 := fun s hs => by rw [hT s hs, inv_one]
  have hc' : ∀ s, (c s)⁻¹ ∈ functionsIn k T := fun s => inv_mem (hc s)
  have h0' : ∀ s, (c s)⁻¹ ≠ 0 := fun s => inv_ne_zero (h0 s)
  AlgEquiv.ofAlgHom (scaleHom hT hc h0) (scaleHom hT' hc' h0')
    (scaleHom_comp _ _ _ _ _ _ fun s => mul_inv_cancel₀ (h0 s))
    (scaleHom_comp _ _ _ _ _ _ fun s => inv_mul_cancel₀ (h0 s))

/-- The value of the automorphism at a variable. -/
theorem scale_var (s : σ) : scale hT hc h0 (var k s) = var k s * c s :=
  scaleHom_var hT hc h0 s

end Scale

/-! ### Laurent monomials -/

/-- A variable is not zero. -/
theorem var_ne_zero (s : σ) : var k s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ k) _)).2 (MvPolynomial.X_ne_zero s)

variable [Fintype σ] {E : Type} [AddCommGroup E] (b : Basis σ ℤ E)

variable (k) in
/-- The Laurent monomial of an element of a lattice with a basis. -/
def mono (v : E) : Functions k σ := ∏ s, var k s ^ b.repr v s

/-- The monomial of a sum is the product of the monomials. -/
theorem mono_add (v w : E) : mono k b (v + w) = mono k b v * mono k b w := by
  rw [mono, mono, mono, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => by
    rw [map_add, Finsupp.add_apply, zpow_add₀ (var_ne_zero s)]

/-- The monomial of zero is `1`. -/
theorem mono_zero : mono k b 0 = 1 := by simp [mono]

/-- The monomial of `-v` is the inverse of that of `v`. -/
theorem mono_neg (v : E) : mono k b (-v) = (mono k b v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mono_add, neg_add_cancel, mono_zero])

/-- The monomial of a basis vector is a variable. -/
theorem mono_basis (s : σ) : mono k b (b s) = var k s := by
  classical
  refine (Finset.prod_eq_single_of_mem s (Finset.mem_univ s) fun t _ ht => ?_).trans ?_
  · rw [b.repr_self, Finsupp.single_eq_of_ne ht, zpow_zero]
  · rw [b.repr_self, Finsupp.single_eq_same, zpow_one]

/-- Laurent monomials are linearly independent. -/
theorem linearIndependent_mono : LinearIndependent k (mono k b) := by
  classical
  rw [linearIndependent_iff']
  intro S g hg v hv
  let w : E := b.repr.symm (Finsupp.equivFunOnFinite.symm fun s => ∑ u ∈ S, |b.repr u s|)
  have hw (u : E) (hu : u ∈ S) (s : σ) : 0 ≤ b.repr (u + w) s := by
    have h1 : b.repr w s = ∑ u ∈ S, |b.repr u s| := by
      rw [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [map_add, Finsupp.add_apply, h1]
    have h2 := Finset.single_le_sum (f := fun u => |b.repr u s|) (fun _ _ => abs_nonneg _) hu
    have h3 := neg_abs_le (b.repr u s)
    linarith
  let e (u : E) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (b.repr (u + w) s).toNat
  have he (u : E) (hu : u ∈ S) (q : k) : q • mono k b (u + w) =
      algebraMap (MvPolynomial σ k) _ (MvPolynomial.monomial (e u) q) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod]
    refine (Algebra.smul_def q _).trans (congrArg₂ (· * ·)
      (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (Functions k σ) q)
      (Finset.prod_congr rfl fun s _ => ?_))
    rw [map_pow, ← zpow_natCast]
    exact congrArg (var k s ^ ·) (Int.toNat_of_nonneg (hw u hu s)).symm
  have h1 : algebraMap (MvPolynomial σ k) (Functions k σ)
      (∑ u ∈ S, MvPolynomial.monomial (e u) (g u)) = 0 := by
    rw [map_sum, ← zero_mul (mono k b w), ← hg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u hu => by rw [← he u hu, mono_add, smul_mul_assoc]
  have h2 := congrArg (MvPolynomial.coeff (e v))
    ((map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial σ k) _)).1 h1)
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem v hv fun u hu huv => ?_,
    MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at h2
  · exact h2
  · refine (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun h => huv ?_)
    refine add_right_cancel (b := w) (b.repr.injective (Finsupp.ext fun s => ?_))
    rw [← Int.toNat_of_nonneg (hw u hu s), ← Int.toNat_of_nonneg (hw v hv s)]
    exact congrArg Nat.cast (DFunLike.congr_fun h s)

/-! ### Quantum tori at `q = 1` -/

open LinearMap.BilinForm ClusterAlgebra

/-- The functions on the torus of a lattice with a basis, as rational functions. -/
def torusHom (B : LinearMap.BilinForm ℤ E) : QuantumTorus k 1 B →ₐ[k] Functions k σ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (mono k b), by
    rintro x y (⟨u, v, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, one_zpow, Units.val_one, map_one, one_mul,
        mono_add]
    · rw [FreeAlgebra.lift_ι_apply, mono_zero, map_one]⟩

/-- The map takes monomials to monomials. -/
theorem torusHom_monomial (B : LinearMap.BilinForm ℤ E) (v : E) :
    torusHom (k := k) b B (QuantumTorus.monomial k 1 B v) = mono k b v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

/-- The functions on the torus embed into the rational functions. -/
theorem torusHom_injective (B : LinearMap.BilinForm ℤ E) :
    Function.Injective (torusHom (k := k) b B) := by
  have h : (torusHom (k := k) b B).toLinearMap =
      Finsupp.linearCombination k (mono k b) ∘ₗ (QuantumTorus.basis 1 B).repr.toLinearMap :=
    (QuantumTorus.basis 1 B).ext fun v => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.repr_self,
        Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply, QuantumTorus.basis,
        Basis.mk_apply, torusHom_monomial]
  exact fun x y hxy => (QuantumTorus.basis 1 B).repr.injective (linearIndependent_mono b
    ((LinearMap.congr_fun h x).symm.trans (hxy.trans (LinearMap.congr_fun h y))))

/-- The rational functions are the field of fractions of the functions on the torus. -/
def chart (B : LinearMap.BilinForm ℤ E) : SkewFractionField k (QuantumTorus k 1 B) where
  K := Functions k σ
  ι := torusHom b B
  injective := torusHom_injective b B
  closure_eq := by
    refine eq_top_iff.2 ((IsFractionRing.closure_range_algebraMap (MvPolynomial σ k)
      (Functions k σ)).ge.trans (Subfield.closure_le.2 ?_))
    rintro _ ⟨p, rfl⟩
    have hv (s : σ) : var k s ∈ Subfield.closure (Set.range (torusHom (k := k) b B)) :=
      Subfield.subset_closure ⟨QuantumTorus.monomial k 1 B (b s), by
        rw [torusHom_monomial, mono_basis]⟩
    induction p using MvPolynomial.induction_on with
    | C q =>
      exact Subfield.subset_closure ⟨algebraMap k _ q, (AlgHom.commutes _ q).trans
        (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (Functions k σ) q)⟩
    | add _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul_X _ s h => rw [map_mul]; exact mul_mem h (hv s)

/-- The value of the functions on the torus at the point where one coordinate is `-1` and the others
are `1`. -/
def evalNegOne (B : LinearMap.BilinForm ℤ E) (s : σ) : QuantumTorus k 1 B →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun v => (-1) ^ b.repr v s, by
    rintro x y (⟨u, v, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, one_zpow, Units.val_one, map_one, one_mul,
        map_add, Finsupp.add_apply, zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := k)))]
    · rw [FreeAlgebra.lift_ι_apply, map_zero, Finsupp.zero_apply, zpow_zero, map_one]⟩

/-- The inverse of `1 + x`, for a coordinate `x`, is no Laurent polynomial. -/
theorem torusHom_mul_one_add_ne_one (B : LinearMap.BilinForm ℤ E) (y : QuantumTorus k 1 B) (s : σ) :
    torusHom b B y * (1 + var k s) ≠ 1 := by
  intro h
  have h1 : y * (1 + QuantumTorus.monomial k 1 B (b s)) = 1 := torusHom_injective b B (by
    rw [map_mul, map_add, map_one, torusHom_monomial, mono_basis, h])
  have h2 : evalNegOne b B s (QuantumTorus.monomial k 1 B (b s)) = -1 :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans ((FreeAlgebra.lift_ι_apply ..).trans (by
      rw [b.repr_self, Finsupp.single_eq_same, zpow_one]))
  have h3 := congrArg (evalNegOne b B s) h1
  rw [map_mul, map_add, map_one, h2, add_neg_cancel, mul_zero] at h3
  exact zero_ne_one h3

/-- One plus a monomial other than `1` is not zero. -/
theorem one_add_mono_ne_zero {v : E} (hv : v ≠ 0) : 1 + mono k b v ≠ 0 := fun h => by
  have h1 := linearIndependent_iff.1 (linearIndependent_mono (k := k) b)
    (Finsupp.single 0 1 + Finsupp.single v 1) (by
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, mono_zero, h])
  have h2 := DFunLike.congr_fun h1 v
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hv, Finsupp.single_eq_same, zero_add] at h2
  exact one_ne_zero h2

include b in
/-- One plus a coordinate is not zero. -/
theorem one_add_var_ne_zero (s : σ) : 1 + var k s ≠ 0 :=
  mono_basis (k := k) b s ▸ one_add_mono_ne_zero b (b.ne_zero s)

/-- A monomial divided by a power of `1 + x`, for a coordinate `x`, is no Laurent polynomial. -/
theorem torusHom_ne_mono_mul_inv (B : LinearMap.BilinForm ℤ E) (y : QuantumTorus k 1 B) (v : E)
    (s : σ) {n : ℕ} (hn : n ≠ 0) : torusHom b B y ≠ mono k b v * ((1 + var k s) ^ n)⁻¹ := by
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine torusHom_mul_one_add_ne_one b B (QuantumTorus.monomial k 1 B (-v) * y *
    (1 + QuantumTorus.monomial k 1 B (b s)) ^ m) s ?_
  rw [map_mul, map_mul, map_pow, map_add, map_one, torusHom_monomial, torusHom_monomial, mono_basis,
    h, ← mul_assoc, ← mono_add, neg_add_cancel, mono_zero, one_mul, mul_assoc, ← pow_succ,
    inv_mul_cancel₀ (pow_ne_zero _ (one_add_var_ne_zero b s))]

/-! ### The mutation -/

variable {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (l : I)

omit [DecidableEq I] in
/-- The exchange matrix of a feed has zeros on its diagonal. -/
theorem ε_self : i.ε l l = 0 := by
  have h := i.skew l l
  exact (mul_eq_zero.1 (by linarith : i.ε l l * i.d l = 0)).resolve_right (i.d_pos l).ne'

/-- The exponents of the monomial that is called `X̃` in the direction `l`. -/
def tilde : i.toFeedLattice.DoubleLattice :=
  i.toFeedLattice.doubleBasis (.inl l) + ∑ j, i.ε l j • i.toFeedLattice.doubleBasis (.inr j)

/-- The exponents of the coordinates of the first kind in the monomial `X̃`. -/
theorem repr_tilde_inl (a : I) :
    i.toFeedLattice.doubleBasis.repr (tilde i l) (.inl a) = if a = l then 1 else 0 := by
  rw [tilde, map_add, map_sum, Finsupp.add_apply, Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · by_cases h : a = l
    · rw [h, if_pos rfl, Finsupp.single_eq_same]
    · rw [if_neg h, Finsupp.single_eq_of_ne (by simpa using h)]
  · rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp), smul_zero]

/-- The exponents of the coordinates of the second kind in the monomial `X̃`. -/
theorem repr_tilde_inr (a : I) :
    i.toFeedLattice.doubleBasis.repr (tilde i l) (.inr a) = i.ε l a := by
  rw [tilde, map_add, map_sum, Finsupp.add_apply, Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun j _ hj => ?_,
    Finsupp.single_eq_of_ne (by simp), zero_add]
  · rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by simpa using hj.symm), smul_zero]

variable (k) in
/-- The scalar `q_l`, which is `1`. -/
def scalar : Functions k (I ⊕ I) := algebraMap k _ ↑((1 : kˣ) ^ i.integralLanglandsDual.d l)

omit [DecidableEq I] in
/-- The scalar `q_l` is `1`. -/
theorem scalar_eq_one : scalar k i l = 1 := by
  rw [scalar, one_zpow, Units.val_one, map_one]

variable (k) in
/-- The factors by which the mutation multiplies the coordinates. -/
def factor : I ⊕ I → Functions k (I ⊕ I)
  | .inl a => quantumDilogRatio (scalar k i l) (var k (.inl l)) (i.ε a l)
  | .inr a => if a = l then (1 + scalar k i l * var k (.inl l)) *
      (1 + scalar k i l * mono k i.toFeedLattice.doubleBasis (tilde i l))⁻¹ else 1

/-- The coordinates that the mutation fixes. -/
def fixedVars : Set (I ⊕ I) := {s | s = .inl l ∨ ∃ a ≠ l, s = .inr a}

/-- The coordinates that the mutation fixes have the factor `1`. -/
theorem factor_eq_one (s : I ⊕ I) (hs : s ∈ fixedVars l) : factor k i l s = 1 := by
  obtain rfl | ⟨a, ha, rfl⟩ := hs
  · simp [factor, quantumDilogRatio, ε_self]
  · exact if_neg ha

omit [Fintype I] [DecidableEq I] in
/-- A fixed coordinate is a function in the fixed coordinates. -/
theorem var_mem {s : I ⊕ I} (hs : s ∈ fixedVars l) : var k s ∈ functionsIn k (fixedVars l) :=
  IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩

/-- The monomial `X̃` is a function in the fixed coordinates. -/
theorem mono_tilde_mem :
    mono k i.toFeedLattice.doubleBasis (tilde i l) ∈ functionsIn k (fixedVars l) := by
  refine prod_mem fun s _ => ?_
  rcases s with a | a
  · by_cases h : a = l
    · exact zpow_mem (var_mem l (Or.inl (h ▸ rfl))) _
    · rw [repr_tilde_inl, if_neg h, zpow_zero]
      exact one_mem _
  · by_cases h : a = l
    · rw [repr_tilde_inr, h, ε_self, zpow_zero]
      exact one_mem _
    · exact zpow_mem (var_mem l (Or.inr ⟨a, h, rfl⟩)) _

/-- The factors are functions in the fixed coordinates. -/
theorem factor_mem (s : I ⊕ I) : factor k i l s ∈ functionsIn k (fixedVars l) := by
  have hx : var k (.inl l) ∈ functionsIn k (fixedVars l) := var_mem l (Or.inl rfl)
  rcases s with a | a
  · rw [factor, scalar_eq_one, quantumDilogRatio]
    split_ifs
    · refine list_prod_mem fun y hy => ?_
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
      exact add_mem (one_mem _) (mul_mem (by simp [one_mem]) hx)
    · refine inv_mem (list_prod_mem fun y hy => ?_)
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
      exact add_mem (one_mem _) (mul_mem (by simp [one_mem]) hx)
  · rw [factor, scalar_eq_one, one_mul, one_mul]
    split_ifs
    · exact mul_mem (add_mem (one_mem _) hx) (inv_mem (add_mem (one_mem _) (mono_tilde_mem i l)))
    · exact one_mem _

/-- The factors are not zero. -/
theorem factor_ne_zero (s : I ⊕ I) : factor k i l s ≠ 0 := by
  have h1 : 1 + var k (Sum.inl l : I ⊕ I) ≠ 0 :=
    one_add_var_ne_zero i.toFeedLattice.doubleBasis _
  have h2 (n : ℕ) : (List.map (fun _ => 1 + var k (.inl l : I ⊕ I)) (List.range n)).prod ≠ 0 := by
    rw [List.map_const', List.prod_replicate]
    exact pow_ne_zero _ h1
  rcases s with a | a
  · rw [factor, scalar_eq_one, quantumDilogRatio]
    simp only [one_pow, inv_one, one_mul]
    split_ifs
    · exact h2 _
    · exact inv_ne_zero (h2 _)
  · rw [factor, scalar_eq_one, one_mul, one_mul]
    split_ifs
    · refine mul_ne_zero h1 (inv_ne_zero (one_add_mono_ne_zero _ fun h => ?_))
      have h3 := repr_tilde_inl i l l
      rw [h, map_zero, if_pos rfl] at h3
      exact zero_ne_one h3
    · exact one_ne_zero

variable (k) in
/-- The chart of a feed at `q = 1`. -/
def feedChart : SkewFractionField k (i.doubleQuantumTorus k 1) :=
  chart i.toFeedLattice.doubleBasis i.doubleQuantumForm

variable (k) in
/-- The chart of the mutated feed, with the same field. -/
def mutatedChart : SkewFractionField k ((i.mutate l).doubleQuantumTorus k 1) :=
  chart (i.toFeedLattice.doubleBasis.map (i.basisChangeD l).symm) (i.mutate l).doubleQuantumForm

/-- The coordinates of the second kind in the chart. -/
theorem feedChart_doubleB (a : I) : (feedChart k i).ι (i.doubleB k 1 a) = var k (.inr a) :=
  (torusHom_monomial _ _ _).trans (mono_basis _ _)

/-- The coordinates of the first kind in the chart. -/
theorem feedChart_doubleX (a : I) : (feedChart k i).ι (i.doubleX k 1 a) = var k (.inl a) :=
  (torusHom_monomial _ _ _).trans (mono_basis _ _)

/-- The monomial `X̃` in the chart. -/
theorem feedChart_tilde : (feedChart k i).ι (QuantumTorus.monomial k 1 _
    (i.toFeedLattice.doubleBasis (.inl l) + ∑ j, i.ε l j • i.toFeedLattice.doubleBasis (.inr j))) =
      mono k i.toFeedLattice.doubleBasis (tilde i l) :=
  torusHom_monomial _ _ _

variable (k) in
/-- The automorphism of the field of the chart. -/
def sharp : Functions k (I ⊕ I) ≃ₐ[k] Functions k (I ⊕ I) :=
  scale (factor_eq_one i l) (factor_mem i l) (factor_ne_zero i l)

/-- The automorphism on the coordinates of the first kind. -/
theorem sharp_inl (a : I) : sharp k i l (var k (.inl a)) =
    var k (.inl a) * quantumDilogRatio (scalar k i l) (var k (.inl l)) (i.ε a l) :=
  scale_var _ _ _ _

/-- The automorphism on the coordinates of the second kind. -/
theorem sharp_inr (a : I) : sharp k i l (var k (.inr a)) =
    if a = l then var k (.inr l) * (1 + scalar k i l * var k (.inl l)) *
      (1 + scalar k i l * mono k i.toFeedLattice.doubleBasis (tilde i l))⁻¹
    else var k (.inr a) := by
  refine (scale_var _ _ _ _).trans ?_
  rw [factor]
  split_ifs with h
  · rw [h, mul_assoc]
  · rw [mul_one]

/-- A coordinate of the first kind is divided by a power of `1 + X_l` when `ε_al` is positive. -/
theorem sharp_inl_of_pos {a : I} (h : 0 < i.ε a l) : sharp k i l (var k (.inl a)) =
    var k (.inl a) * ((1 + var k (.inl l)) ^ (i.ε a l).toNat)⁻¹ := by
  rw [sharp_inl, scalar_eq_one, quantumDilogRatio, if_neg h.not_ge]
  simp only [one_pow, inv_one, one_mul, List.map_const', List.length_range, List.prod_replicate]

/-- The coordinate `X_l` is fixed. -/
theorem sharp_inl_self : sharp k i l (var k (.inl l)) = var k (.inl l) := by
  rw [sharp_inl, ε_self]
  simp [quantumDilogRatio]

/-- The inverse automorphism multiplies by that power of `1 + X_l`. -/
theorem sharp_symm_inl_of_pos {a : I} (h : 0 < i.ε a l) : (sharp k i l).symm (var k (.inl a)) =
    var k (.inl a) * (1 + var k (.inl l)) ^ (i.ε a l).toNat := by
  rw [AlgEquiv.symm_apply_eq, map_mul, map_pow, map_add, map_one, sharp_inl_self,
    sharp_inl_of_pos i l h, inv_mul_cancel_right₀
      (pow_ne_zero _ (one_add_var_ne_zero i.toFeedLattice.doubleBasis _))]

variable (k) in
/-- The mutation of the quantum double at `q = 1`. -/
def mutation : Feed.QuantumDoubleMutation k 1 i l (feedChart k i) (mutatedChart k i l) where
  sharp := sharp k i l
  prime := AlgHom.id k (Functions k (I ⊕ I))
  prime_ι v := (torusHom_monomial _ _ _).trans
    (Eq.trans (by simp [mono]) (torusHom_monomial _ _ _).symm)
  sharp_B a := by
    rw [feedChart_doubleB, feedChart_doubleB, feedChart_doubleX, feedChart_tilde]
    exact sharp_inr i l a
  sharp_X a := by
    rw [feedChart_doubleX, feedChart_doubleX]
    exact sharp_inl i l a

end ComplementaryLemmas.ClassicalDouble

end
