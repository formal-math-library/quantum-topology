/-
The algebra of functions of a Laurent series, and its modes.
-/
import Canon.Lemmas.ComplementaryLemmas.CommutativeModes
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.LinearTopology

/-!
# Functions of a Laurent series

The polynomials in `u₀, u₁, …` are the functions of a power series `u(w) = Σ uₖ wᵏ`. The derivation
`T uₖ = (k + 1) uₖ₊₁` comes from `d/dw` and makes them a commutative vertex algebra.

For a Laurent series `u` there is a variable `uₖ` for every integer `k`. The functions of `u` are
then the complete ring `lim_n ℚ[uₖ : k ≥ -n]`, a limit of discrete rings. A function `a` of power
series gives a Laurent series over this ring, whose coefficients are the modes of `a`. They satisfy
the relations between the modes of a vertex algebra and tend to zero.

The series `1/(w - 1) = Σ w^(-n-1)`, expanded at infinity, gives modes in `ℚ` that satisfy the same
relations but do not tend to zero.
-/

noncomputable section

namespace ComplementaryLemmas.JetModes

open CommutativeModes Filter MvPolynomial Topology VertexOperator

/-- The derivation `T uₖ = (k + 1) uₖ₊₁` of the polynomials in `u₀, u₁, …`. -/
def jetDerivation : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) :=
  mkDerivation ℚ fun k => (k + 1) • X (k + 1)

theorem jetDerivation_X (k : ℕ) : jetDerivation (X k) = (k + 1) • X (k + 1) :=
  mkDerivation_X ..

/-- A map of algebras turns `T` into a derivation `D` if it does so on the `uₖ`. -/
theorem map_jetDerivation {B : Type*} [CommRing B] [Algebra ℚ B] (D : Derivation ℚ B B)
    (φ : MvPolynomial ℕ ℚ →ₐ[ℚ] B) (h : ∀ k, (k + 1) • φ (X (k + 1)) = D (φ (X k)))
    (a : MvPolynomial ℕ ℚ) : φ (jetDerivation a) = D (φ a) := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    rw [← algebraMap_eq, Derivation.map_algebraMap, map_zero, AlgHom.commutes,
      Derivation.map_algebraMap]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a k ha =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, ha,
      Derivation.leibniz, jetDerivation_X, map_nsmul, h, smul_eq_mul, smul_eq_mul]

/-! ### The ring of functions of a Laurent series -/

/-- The map that puts `uₖ = 0` for all `k < -n`. -/
def cut (n : ℕ) : MvPolynomial ℤ ℚ →ₐ[ℚ] MvPolynomial ℤ ℚ :=
  aeval fun k => if -n ≤ k then X k else 0

theorem cut_X (n : ℕ) (k : ℤ) : cut n (X k) = if -n ≤ k then X k else 0 :=
  aeval_X ..

/-- The ring `lim_n ℚ[uₖ : k ≥ -n]` of the functions of a Laurent series `Σ uₖ wᵏ`: its elements are
sequences of polynomials `fₙ` such that `fₘ` is `fₙ` with `uₖ = 0` for all `k < -m`, if `m ≤ n`. -/
def puncturedJets : Subalgebra ℚ (ℕ → DiscreteRing (MvPolynomial ℤ ℚ)) where
  carrier := {f | ∀ m n, m ≤ n → DiscreteRing.map (cut m) (f n) = f m}
  mul_mem' hf hg m n h := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hf m n h, hg m n h]
  add_mem' hf hg m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hf m n h, hg m n h]
  algebraMap_mem' r _ _ _ := AlgHom.commutes _ r

/-- The functions of a Laurent series, as a topological ring. -/
abbrev PuncturedJets : Type :=
  puncturedJets

instance : IsTopologicalRing PuncturedJets :=
  inferInstanceAs (IsTopologicalRing puncturedJets.toSubring)

instance : IsUniformAddGroup PuncturedJets :=
  .comap puncturedJets.val

instance : CompleteSpace PuncturedJets := by
  have h : IsClosed (puncturedJets : Set (ℕ → DiscreteRing (MvPolynomial ℤ ℚ))) := by
    change IsClosed {f : ℕ → DiscreteRing (MvPolynomial ℤ ℚ) | ∀ m n, m ≤ n → _}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n))
      (continuous_apply m)
  exact h.completeSpace_coe

/-- The image of a function in `ℚ[uₖ : k ≥ -n]`. -/
def component (n : ℕ) : PuncturedJets →ₐ[ℚ] MvPolynomial ℤ ℚ :=
  (Pi.evalAlgHom ℚ (fun _ : ℕ => DiscreteRing (MvPolynomial ℤ ℚ)) n).comp puncturedJets.val

theorem cut_component {m n : ℕ} (h : m ≤ n) (f : PuncturedJets) :
    cut m (component n f) = component m f :=
  f.2 m n h

theorem ext_component {f g : PuncturedJets} (h : ∀ n, component n f = component n g) : f = g :=
  Subtype.ext (funext h)

/-- A family of functions converges when each of its components is eventually constant. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → PuncturedJets} {x : PuncturedJets} :
    Tendsto f l (𝓝 x) ↔ ∀ n, ∀ᶠ i in l, component n (f i) = component n x := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  refine forall_congr' fun n => ?_
  rw [nhds_discrete, tendsto_pure]
  rfl

/-- The functions with vanishing `n`-th component form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero : (𝓝 (0 : PuncturedJets)).HasBasis (fun _ => True)
    fun n => (RingHom.ker (component n) : Set PuncturedJets) := by
  have h : 𝓝 (0 : PuncturedJets) = ⨅ n, 𝓟 (RingHom.ker (component n) : Set PuncturedJets) := by
    refine eq_of_forall_le_iff fun l => ?_
    rw [le_iInf_iff]
    refine (tendsto_iff (f := id)).trans (forall_congr' fun n => ?_)
    rw [le_principal_iff, map_zero]
    rfl
  rw [h]
  refine hasBasis_iInf_principal (directed_of_isDirected_le fun m n hmn f hf => ?_)
  rw [SetLike.mem_coe, RingHom.mem_ker] at hf ⊢
  rw [← cut_component hmn, hf, map_zero]

instance : IsLinearTopology PuncturedJets PuncturedJets :=
  .mk_of_hasBasis _ hasBasis_nhds_zero

/-! ### The modes -/

/-- The Laurent series `Σ uₖ wᵏ` with `uₖ = 0` for all `k < -n`. -/
def cutSeries (n : ℕ) : LaurentSeries (MvPolynomial ℤ ℚ) :=
  HahnSeries.ofSuppBddBelow (fun k => if -n ≤ k then X k else 0)
    ⟨-n, fun _ hk => by_contra fun h => hk (if_neg h)⟩

/-- The functions of power series, applied to `Σ uₖ wᵏ` with `uₖ = 0` for all `k < -n`: the variable
`uₖ` goes to the `k`-th derivative, divided by `k!`. -/
def expand (n : ℕ) : MvPolynomial ℕ ℚ →ₐ[ℚ] LaurentSeries (MvPolynomial ℤ ℚ) :=
  aeval fun k => LaurentSeries.hasseDeriv (MvPolynomial ℤ ℚ) k (cutSeries n)

theorem expand_X (n k : ℕ) : expand n (X k) =
    LaurentSeries.hasseDeriv (MvPolynomial ℤ ℚ) k (cutSeries n) :=
  aeval_X ..

theorem coeff_expand_X (n k : ℕ) (i : ℤ) : (expand n (X k)).coeff i =
    Ring.choose (i + k) k • cut n (X (i + k)) := by
  rw [expand_X, LaurentSeries.hasseDeriv_coeff, cut_X]
  rfl

theorem mapCoeff_comp_expand {m n : ℕ} (h : m ≤ n) :
    (LaurentSeries.mapCoeffAlgHom (cut m)).comp (expand n) = expand m := by
  ext k i : 3
  rw [AlgHom.comp_apply, LaurentSeries.coeff_mapCoeffAlgHom, coeff_expand_X, coeff_expand_X,
    map_zsmul, cut_X, cut_X]
  split_ifs with h1 h2 h2
  · rw [cut_X, if_pos h2]
  · rw [cut_X, if_neg h2]
  · omega
  · rw [map_zero]

theorem expand_jetDerivation (n : ℕ) (a : MvPolynomial ℕ ℚ) :
    expand n (jetDerivation a) = LaurentSeries.derivative (MvPolynomial ℤ ℚ) (expand n a) := by
  refine map_jetDerivation (LaurentSeries.derivationT ℚ _) (expand n) (fun k => ?_) a
  rw [LaurentSeries.derivationT_apply, expand_X, expand_X, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_comp, add_comm 1 k, Nat.choose_one_right]

/-- The modes of `a`: the coefficients of the function `a` of the series `Σ uₖ wᵏ`. -/
def mode : MvPolynomial ℕ ℚ →ₗ[ℚ] ℤ → PuncturedJets where
  toFun a i := ⟨fun n => (expand n a).coeff (-i - 1), fun _ _ h =>
    congrArg (fun s => (s a).coeff (-i - 1)) (mapCoeff_comp_expand h)⟩
  map_add' a b := funext fun i => Subtype.ext <| funext fun n => by
    simp only [map_add]
    rfl
  map_smul' c a := funext fun i => Subtype.ext <| funext fun n => by
    simp only [map_rat_smul]
    rfl

theorem component_mode (n : ℕ) (a : MvPolynomial ℕ ℚ) (i : ℤ) :
    component n (mode a i) = (expand n a).coeff (-i - 1) :=
  rfl

/-- The modes tend to zero. -/
theorem tendsto_mode (a : MvPolynomial ℕ ℚ) : Tendsto (mode a) atTop (𝓝 0) := by
  refine tendsto_iff.2 fun n => ?_
  filter_upwards [eventually_gt_atTop (-(expand n a).order - 1)] with i hi
  rw [component_mode, map_zero, HahnSeries.coeff_eq_zero_of_lt_order]
  omega

theorem mode_vacuum (n : ℤ) :
    mode jetDerivation.vertexAlgebra.vacuum n = if n = -1 then 1 else 0 := by
  refine ext_component fun m => ?_
  rw [component_mode]
  change (expand m 1).coeff (-n - 1) = _
  rw [map_one, HahnSeries.coeff_one]
  split_ifs
  · rw [map_one]
  · omega
  · omega
  · rw [map_zero]

theorem mode_translation (a : MvPolynomial ℕ ℚ) (n : ℤ) :
    mode (jetDerivation.vertexAlgebra.translation a) n = -n • mode a (n - 1) := by
  refine ext_component fun m => ?_
  rw [map_zsmul, component_mode, component_mode]
  change (expand m (jetDerivation a)).coeff (-n - 1) = _
  rw [expand_jetDerivation, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Nat.cast_one, Ring.choose_one_right]
  congr 2 <;> ring

/-- The modes of a product come from the product of the series. -/
theorem hasSum_mode (a b : MvPolynomial ℕ ℚ) (n : ℤ) :
    HasSum (fun i : ℤ => mode a i * mode b (n - 1 - i)) (mode (a * b) n) := by
  refine tendsto_iff.2 fun l => ?_
  have h := hasSum_coeff_mul (R := DiscreteRing (MvPolynomial ℤ ℚ)) (expand l a) (expand l b)
    (-n - 1)
  rw [← (Equiv.subLeft (-1 : ℤ)).hasSum_iff, HasSum, nhds_discrete, tendsto_pure] at h
  filter_upwards [h] with s hs
  rw [map_sum, component_mode, map_mul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
  rw [map_mul, component_mode, component_mode]
  change _ = (expand l a).coeff (-1 - i) * (expand l b).coeff (-n - 1 - (-1 - i))
  congr 2 <;> ring

theorem mode_normalOrder (a b : MvPolynomial ℕ ℚ) (n : ℤ) :
    HasSum (fun j : ℕ => mode a (-1 - j) * mode b (n + j) + mode b (n - 1 - j) * mode a j)
      (mode (((jetDerivation.vertexAlgebra.Y a)[[-1]]) b) n) :=
  CommutativeModes.mode_normalOrder jetDerivation mode a b n (hasSum_mode a b n)

theorem lie_mode (a b : MvPolynomial ℕ ℚ) (m n : ℤ) :
    mode a m * mode b n - mode b n * mode a m = ∑ᶠ j : ℕ, Ring.choose m j •
      mode (((jetDerivation.vertexAlgebra.Y a)[[j]]) b) (m + n - j) :=
  CommutativeModes.lie_mode jetDerivation mode a b m n

/-- The polynomials in the coefficients `uₖ` of a Laurent series; `uₖ` is a mode of `u₀`. -/
def polynomial : MvPolynomial ℤ ℚ →ₐ[ℚ] PuncturedJets :=
  aeval fun k => mode (X 0) (-k - 1)

theorem polynomial_X (k : ℤ) : polynomial (X k) = mode (X 0) (-k - 1) :=
  aeval_X ..

theorem component_polynomial (n : ℕ) (p : MvPolynomial ℤ ℚ) :
    component n (polynomial p) = cut n p := by
  have h : (component n).comp polynomial = cut n := by
    ext k : 1
    rw [AlgHom.comp_apply, polynomial_X, component_mode, coeff_expand_X, Ring.choose_zero_right,
      one_smul, Nat.cast_zero]
    congr 2
    ring
  exact DFunLike.congr_fun h p

theorem denseRange_polynomial : DenseRange polynomial := by
  intro f
  have h : Tendsto (fun n => polynomial (component n f)) atTop (𝓝 f) := by
    refine tendsto_iff.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [component_polynomial, cut_component hn]
  exact mem_closure_of_tendsto h (Eventually.of_forall fun n => Set.mem_range_self _)

/-- The modes generate a dense subalgebra. -/
theorem dense_mode : Dense (Algebra.adjoin ℚ (⋃ a, Set.range (mode a)) : Set PuncturedJets) := by
  refine denseRange_polynomial.mono ?_
  rw [polynomial, ← AlgHom.coe_range, ← Algebra.adjoin_range_eq_range_aeval]
  refine Algebra.adjoin_mono (Set.range_subset_iff.2 fun k => ?_)
  exact Set.mem_iUnion.2 ⟨X 0, Set.mem_range_self _⟩

/-! ### The modes of an expansion at infinity -/

/-- The functions of power series, applied to `u = 1/(w - 1)`: the variable `uₖ` goes to the `k`-th
derivative, divided by `k!`. -/
def inverseJet : MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval fun k => (k.factorial : ℚ)⁻¹ • inverseDerivation^[k] .X

theorem inverseJet_X (k : ℕ) :
    inverseJet (X k) = (k.factorial : ℚ)⁻¹ • inverseDerivation^[k] .X :=
  aeval_X ..

theorem inverseJet_jetDerivation (a : MvPolynomial ℕ ℚ) :
    inverseJet (jetDerivation a) = inverseDerivation (inverseJet a) := by
  refine map_jetDerivation inverseDerivation inverseJet (fun k => ?_) a
  rw [inverseJet_X, inverseJet_X, Derivation.map_smul,
    ← Function.iterate_succ_apply' inverseDerivation, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (by positivity)]

/-- The modes of the functions of `u = 1/(w - 1)`, expanded at infinity. -/
def modeAtInfinity : MvPolynomial ℕ ℚ →ₗ[ℚ] ℤ → DiscreteRing ℚ :=
  infinityMode ∘ₗ inverseJet.toLinearMap

/-- All nonnegative modes of `u₀` are `1`. -/
theorem modeAtInfinity_X_zero (n : ℕ) : modeAtInfinity (X 0) n = 1 := by
  change infinityMode (inverseJet (X 0)) n = 1
  simpa [inverseJet_X] using infinityMode_X n

theorem modeAtInfinity_vacuum (n : ℤ) :
    modeAtInfinity jetDerivation.vertexAlgebra.vacuum n = if n = -1 then 1 else 0 := by
  change infinityMode (inverseJet 1) n = _
  rw [map_one, infinityMode_vacuum]

theorem modeAtInfinity_translation (a : MvPolynomial ℕ ℚ) (n : ℤ) :
    modeAtInfinity (jetDerivation.vertexAlgebra.translation a) n =
      -n • modeAtInfinity a (n - 1) := by
  change infinityMode (inverseJet (jetDerivation a)) n = _
  rw [inverseJet_jetDerivation, infinityMode_translation]
  rfl

theorem lie_modeAtInfinity (a b : MvPolynomial ℕ ℚ) (m n : ℤ) :
    modeAtInfinity a m * modeAtInfinity b n - modeAtInfinity b n * modeAtInfinity a m =
      ∑ᶠ j : ℕ, Ring.choose m j •
        modeAtInfinity (((jetDerivation.vertexAlgebra.Y a)[[j]]) b) (m + n - j) :=
  CommutativeModes.lie_mode jetDerivation modeAtInfinity a b m n

theorem modeAtInfinity_normalOrder (a b : MvPolynomial ℕ ℚ) (n : ℤ) :
    HasSum (fun j : ℕ => modeAtInfinity a (-1 - j) * modeAtInfinity b (n + j) +
      modeAtInfinity b (n - 1 - j) * modeAtInfinity a j)
        (modeAtInfinity (((jetDerivation.vertexAlgebra.Y a)[[-1]]) b) n) := by
  refine CommutativeModes.mode_normalOrder jetDerivation modeAtInfinity a b n ?_
  have h := hasSum_infinityMode (inverseJet a) (inverseJet b) n
  rwa [← map_mul] at h

theorem dense_modeAtInfinity :
    Dense (Algebra.adjoin ℚ (⋃ a, Set.range (modeAtInfinity a)) : Set (DiscreteRing ℚ)) :=
  fun r => subset_closure (Subalgebra.algebraMap_mem _ (r : ℚ))

end ComplementaryLemmas.JetModes
