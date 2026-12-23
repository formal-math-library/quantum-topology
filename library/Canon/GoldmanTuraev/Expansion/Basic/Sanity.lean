/-
Tests for expansions: the annulus and the disc with two holes.
-/
import Canon.GoldmanTuraev.Expansion.Basic
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CarriedBracket
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CarriedOperations
import Canon.Lemmas.GoldmanTuraev.Annulus
import Canon.Lemmas.GoldmanTuraev.Assembly.Operations
import Canon.Lemmas.GoldmanTuraev.Centre.Center
import Canon.Lemmas.GoldmanTuraev.Completion.Carries
import Canon.Lemmas.GoldmanTuraev.ExpansionLeading
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated
import Canon.Lemmas.GoldmanTuraev.TwoHoles
import Mathlib.Data.Rat.Defs

/-!
# Tests for expansions

For the annulus, with the clockwise loop `γ`, the map `θ(γᵏ) = e^{k x}` is a special expansion,
induces a map `f` of free classes, and identifies the completion of `K|π|` with the series.

* A special expansion is group-like.  With two holes the exponential expansion is not special, nor
  are all group-like expansions with the right product: the values at the loops must be conjugate
  to the `e^{xᵢ}`.  The constant map, exponentials of series that are not Lie series and loops that
  are no standard system give no group-like expansion.
* `θ(γ) = e^{-x}` is not special; `f + 1` is not induced, and `f` is the only induced map.
* The trivial loop is not in the first step of the filtration, `|γ| - 1` is in the first and not in
  the second; the steps decrease; for a group-like expansion they are given by the lengths of the
  words; likewise for the pairs.
* The map on the completion is bijective, matches the filtrations, extends the map of free classes
  and may be read on any representative.
* The leading parts keep exactly the degree `-1` and the order of the arguments.  For every
  special expansion the graded bracket is the necklace bracket and the graded cobrackets are
  `δ^alg`, the unframed one away from the empty word.
* Every group-like expansion carries the bracket to exactly one operation.  It is a Lie bracket and
  its lowest part is the necklace bracket; for the exponential expansion with two holes there are
  higher terms.
* The carried bracket has the source's sign: on a generic pair of curves it is minus the signed sum
  over the crossings, so Goldman's bracket goes to its negative; the cobracket has the plain sign.
* The transferred operations are unique.  For a disc with two holes a special expansion carries
  the bracket to the necklace bracket and not to its negative or to zero, and, for a solution of
  the Kashiwara–Vergne problem, the framed cobracket to `δ^alg` and Turaev's to its part away from
  the empty word; the graded operations have non-zero values there.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev.ExpansionSanity

open scoped TensorProduct

open KV GradedCompletion Annulus

variable {K : Type*} [Field K] [CharZero K]

/-- The loop system of the annulus. -/
def γ : Fin 1 → annulus.Pi := ![annulus.outerLoop]

variable (K) in
/-- The series `e^{k x}`. -/
def expGen (k : ℤ) : Ass K (Fin 1) :=
  exp ((k : K) • Ass.gen 0)

omit [CharZero K] in
theorem coeff_nil_smul_gen (c : K) : Ass.coeff [] (c • Ass.gen 0 : Ass K (Fin 1)) = 0 := by
  simp [Ass.coeff_gen]

theorem expGen_zero : expGen K 0 = 1 := by
  rw [expGen, Int.cast_zero, zero_smul, GradedCompletion.exp_zero]

theorem expGen_add (a b : ℤ) : expGen K (a + b) = expGen K a * expGen K b := by
  rw [expGen, Int.cast_add, add_smul]
  exact GradedCompletion.exp_add (Ass.component_zero_eq_zero_iff.mpr (coeff_nil_smul_gen _))
    (Ass.component_zero_eq_zero_iff.mpr (coeff_nil_smul_gen _))
    ((Commute.refl _).smul_left _ |>.smul_right _)

variable (K) in
/-- The exponential expansion of the annulus. -/
def θ : annulus.Pi →* Ass K (Fin 1) where
  toFun g := expGen K (-Multiplicative.toAdd (winding g))
  map_one' := by rw [map_one, toAdd_one, neg_zero, expGen_zero]
  map_mul' a b := by rw [map_mul, toAdd_mul, neg_add, expGen_add]

/-- The value on the loop is `e^x`. -/
theorem θ_loop : θ K annulus.outerLoop = exp (Ass.gen 0) := by
  show expGen K (-Multiplicative.toAdd (winding annulus.outerLoop)) = _
  rw [winding_outerLoop]
  simp [expGen]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The exponential expansion is special. -/
theorem θ_special : IsSpecialExpansion γ (θ K) := by
  have hexp : ∀ α, ∃ u ∈ lie K (Fin 1), θ K α = exp u := fun α =>
    ⟨_, Submodule.smul_mem (lie K (Fin 1)).toSubmodule _ (gen_mem_lie 0), rfl⟩
  have hconj : ∀ i, ∃ v ∈ lie K (Fin 1),
      θ K (γ i) = exp v * exp (Ass.gen i) * exp (-v) := fun i => by
    refine ⟨0, Submodule.zero_mem (lie K (Fin 1)).toSubmodule, ?_⟩
    fin_cases i
    simp [γ, θ_loop, GradedCompletion.exp_zero]
  refine ⟨hexp, hconj, ?_, Annulus.isStandardSystem, coeff_singleton_apply_lift hexp hconj⟩
  · show (θ K) ((List.ofFn ![annulus.outerLoop]).prod) = _
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Matrix.cons_val_zero, θ_loop,
      Fin.sum_univ_one]

/-- The constant map is not a special expansion. -/
theorem one_not_special : ¬IsSpecialExpansion γ (1 : annulus.Pi →* Ass K (Fin 1)) := by
  intro h
  have h' := congrArg (Ass.coeff [0]) h.2.2.1
  simp [γ, Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen] at h'

/-- The expansion that counts the loop counterclockwise is not special. -/
theorem inverse_not_special (θ' : annulus.Pi →* Ass K (Fin 1))
    (h' : θ' annulus.outerLoop = exp (-Ass.gen 0)) : ¬IsSpecialExpansion γ θ' := by
  intro h
  have e := h.2.2.1
  simp only [γ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, h'] at e
  have e' := congrArg (Ass.coeff [0]) e
  simp [Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen] at e'
  norm_num at e'

/-- With two holes the exponential expansion is not special, whatever the loops are: the word
`x₁ x₂` has coefficient `1` in `e^{x₁} e^{x₂}` and `1/2` in `e^{x₁ + x₂}`. -/
theorem exponential_not_special {P : PlanarSurface 2} {γ : Fin 2 → P.Pi}
    {θ : P.Pi →* Ass K (Fin 2)} (h : ∀ i, θ (γ i) = exp (Ass.gen i)) :
    ¬IsSpecialExpansion γ θ := by
  rintro ⟨-, -, hprod, -⟩
  have e := congrArg (Ass.coeff [0, 1]) hprod
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul, h,
    Fin.sum_univ_two] at e
  simp [Ass.coeff_mul, Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen] at e
  simp [pow_two, Ass.coeff_mul, Finset.sum_range_succ, Ass.coeff_gen] at e
  try norm_num at e

/-- Values that would be special for the loop run backwards are not, as this loop is no standard
system of the annulus. -/
theorem backwards_not_special (θ' : annulus.Pi →* Ass K (Fin 1)) :
    ¬IsSpecialExpansion ![annulus.outerLoop⁻¹] θ' := by
  rintro ⟨-, -, -, ⟨-, -, hprod⟩, -⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Matrix.cons_val_zero] at hprod
  have h := congrArg (fun g => Multiplicative.toAdd (winding g)) hprod
  simp [winding_outerLoop] at h

/-- The linear term of a special expansion is the homology class: the `k`-th power of the loop of
the annulus has the coefficient `k` at the letter. -/
theorem coeff_letter_zpow {θ' : annulus.Pi →* Ass K (Fin 1)} (h : IsSpecialExpansion γ θ')
    (k : ℤ) : Ass.coeff [0] (θ' (annulus.outerLoop ^ k)) = k := by
  have e := h.2.2.2.2 (FreeGroup.of 0 ^ k) 0
  simpa [γ, map_zpow, toAdd_zpow] using e

/-! ### Group-like expansions -/

/-- A special expansion is group-like; so is the exponential expansion of the annulus. -/
theorem special_isGroupLike {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} (h : IsSpecialExpansion γ θ) : IsGroupLikeExpansion γ θ :=
  h.isGroupLike

theorem θ_groupLike : IsGroupLikeExpansion γ (θ K) :=
  special_isGroupLike θ_special

/-- The linear term of a group-like expansion is the homology class. -/
theorem groupLike_coeff_zpow {θ' : annulus.Pi →* Ass K (Fin 1)} (h : IsGroupLikeExpansion γ θ')
    (k : ℤ) : Ass.coeff [0] (θ' (annulus.outerLoop ^ k)) = k := by
  have e := h.2.2 (FreeGroup.of 0 ^ k) 0
  simpa [γ, map_zpow, toAdd_zpow] using e

/-- The constant map is not group-like. -/
theorem one_not_groupLike : ¬IsGroupLikeExpansion γ (1 : annulus.Pi →* Ass K (Fin 1)) := fun h => by
  simpa [Ass.coeff_one] using groupLike_coeff_zpow h 1

/-- The exponential of `x + x²`, which is no Lie series, is not a group-like value. -/
theorem square_not_groupLike (θ' : annulus.Pi →* Ass K (Fin 1))
    (h' : θ' annulus.outerLoop = exp (Ass.gen 0 + Ass.gen 0 * Ass.gen 0)) :
    ¬IsGroupLikeExpansion γ θ' := fun h => by
  obtain ⟨u, hu, e⟩ := h.1 annulus.outerLoop
  have h0 : component (FreeAlgebra.gradedPart K (Fin 1)) 0
      (Ass.gen 0 + Ass.gen 0 * Ass.gen 0) = 0 :=
    Ass.component_zero_eq_zero_iff.2 (by simp [Ass.coeff_gen, Ass.coeff_mul])
  have e' : u = Ass.gen 0 + Ass.gen 0 * Ass.gen 0 := by
    rw [← log_exp (Ass.component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie hu)), ← e, h',
      log_exp h0]
  have h2 := coeff_replicate_of_mem_lie hu 0 (k := 2) (by decide)
  simp [e', List.replicate, Ass.coeff_mul, Ass.coeff_gen, Finset.sum_range_succ] at h2

/-- The loop run backwards has no group-like expansion. -/
theorem backwards_not_groupLike (θ' : annulus.Pi →* Ass K (Fin 1)) :
    ¬IsGroupLikeExpansion ![annulus.outerLoop⁻¹] θ' := by
  rintro ⟨-, ⟨-, -, hprod⟩, -⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Matrix.cons_val_zero] at hprod
  have h := congrArg (fun g => Multiplicative.toAdd (winding g)) hprod
  simp [winding_outerLoop] at h

attribute [local instance] LieRing.ofAssociativeRing in
/-- Lie series `uᵢ` with linear terms `xᵢ` give a group-like expansion with `θ(γᵢ) = e^{uᵢ}`. -/
theorem exists_groupLike {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    (hγ : P.IsStandardSystem γ) {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (h1 : ∀ i j, Ass.coeff [j] (exp (u i)) = if i = j then 1 else 0) :
    ∃ θ : P.Pi →* Ass K (Fin n), IsGroupLikeExpansion γ θ ∧ ∀ i, θ (γ i) = exp (u i) := by
  have h0 := fun i => coeff_nil_of_mem_lie (hu i)
  let g : Fin n → (Ass K (Fin n))ˣ := fun i =>
    ⟨exp (u i), exp (-u i), Ass.exp_mul_exp_neg (h0 i), Ass.exp_neg_mul_exp (h0 i)⟩
  let e := MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1
  let θ : P.Pi →* Ass K (Fin n) :=
    (Units.coeHom _).comp ((FreeGroup.lift g).comp e.symm.toMonoidHom)
  have hθ : ∀ i, θ (γ i) = exp (u i) := fun i => by
    have : e.symm (γ i) = FreeGroup.of i :=
      e.symm_apply_eq.2 (FreeGroup.lift_apply_of (f := γ)).symm
    simp [θ, this, g]
  have hexp : ∀ α, ∃ v ∈ lie K (Fin n), θ α = exp v := fun α => by
    show ∃ v ∈ lie K (Fin n), ((FreeGroup.lift g (e.symm α) : (Ass K (Fin n))ˣ) :
      Ass K (Fin n)) = exp v
    induction e.symm α using FreeGroup.induction_on with
    | C1 => exact ⟨0, zero_mem _, by rw [map_one, Units.val_one, exp_zero]⟩
    | of i => exact ⟨u i, hu i, by simp [g]⟩
    | inv_of i hi => exact ⟨-u i, neg_mem (hu i), by simp [g]⟩
    | mul x y hx hy =>
      obtain ⟨v, hv, hxv⟩ := hx
      obtain ⟨w, hw, hyw⟩ := hy
      exact ⟨ch v w, ch_mem_lie hv hw, by rw [map_mul, Units.val_mul, hxv, hyw, exp_ch]⟩
  clear_value θ
  have hnil : ∀ α, Ass.coeff [] (θ α) = 1 := fun α => by
    obtain ⟨v, -, e⟩ := hexp α
    simp [e, Ass.coeff_exp, Ass.coeff_one]
  refine ⟨θ, ⟨hexp, hγ, fun w i => ?_⟩, hθ⟩
  let L : P.Pi →* Multiplicative K :=
    { toFun := fun α => Multiplicative.ofAdd (Ass.coeff [i] (θ α))
      map_one' := by rw [map_one, Ass.coeff_one, if_neg (List.cons_ne_nil i []), ofAdd_zero]
      map_mul' := fun a b => by
        rw [map_mul, ← ofAdd_add, Ass.coeff_mul]
        simp [Finset.sum_range_succ, hnil, add_comm] }
  refine congrArg Multiplicative.toAdd (DFunLike.congr_fun (FreeGroup.ext_hom
    (L.comp (FreeGroup.lift γ))
    (FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)) fun j => ?_) w)
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  exact congrArg Multiplicative.ofAdd ((congrArg _ (hθ j)).trans (h1 j i))

attribute [local instance] LieRing.ofAssociativeRing in
/-- With two holes there is a group-like expansion with the right product that is not special: its
value `e^{x₁ + [x₂, [x₁, x₂]]}` at `γ₁` is not conjugate to `e^{x₁}`, as the cyclic word
`x₁ x₂ x₁ x₂` occurs in the square of the logarithm. -/
theorem exists_groupLike_not_special {P : PlanarSurface 2} {γ : Fin 2 → P.Pi}
    (hγ : P.IsStandardSystem γ) :
    ∃ θ : P.Pi →* Ass K (Fin 2), IsGroupLikeExpansion γ θ ∧
      θ (γ 0 * γ 1) = exp (Ass.gen 0 + Ass.gen 1) ∧ ¬IsSpecialExpansion γ θ := by
  let x : Fin 2 → Ass K (Fin 2) := Ass.gen
  let u : Ass K (Fin 2) := x 0 + ⁅x 1, ⁅x 0, x 1⁆⁆
  have hx : ∀ i, x i ∈ lie K (Fin 2) := gen_mem_lie
  have hu : u ∈ lie K (Fin 2) := add_mem (hx 0) (LieSubalgebra.lie_mem _ (hx 1)
    (LieSubalgebra.lie_mem _ (hx 0) (hx 1)))
  have hx0 := coeff_nil_of_mem_lie (hx 0)
  have hu0 := coeff_nil_of_mem_lie hu
  have hu1 : ∀ j, Ass.coeff [j] u = if 0 = j then 1 else 0 := fun j => by
    simp [u, x, Ring.lie_def, Ass.coeff_mul, Ass.coeff_gen, Finset.sum_range_succ, eq_comm]
  have hu2 : ∀ i j, Ass.coeff [i, j] u = 0 := fun i j => by
    simp [u, x, Ring.lie_def, Ass.coeff_mul, Ass.coeff_gen, Finset.sum_range_succ]
  have hu3 : Ass.coeff [1, 0, 1] u = 2 := by
    simp [u, x, Ring.lie_def, Ass.coeff_mul, Ass.coeff_gen, Finset.sum_range_succ]
    norm_num
  obtain ⟨θ, h, e⟩ := exists_groupLike hγ (u := ![u, ch (-u) (x 0 + x 1)])
    (by simpa [Fin.forall_fin_two] using ⟨hu, ch_mem_lie (neg_mem hu) (add_mem (hx 0) (hx 1))⟩)
    (Fin.forall_fin_two.2 ⟨fun j => by
      simp [Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, hu1], fun j => by
      fin_cases j <;> simp [exp_ch, Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one,
        Ass.coeff_mul, hu1, x, Ass.coeff_gen]⟩)
  refine ⟨θ, h, ?_, fun hs => ?_⟩
  · rw [map_mul, e, e, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero, exp_ch,
      ← mul_assoc, Ass.exp_mul_exp_neg hu0, one_mul]
  obtain ⟨v, hv, ev⟩ := hs.2.1 0
  have hv0 := coeff_nil_of_mem_lie hv
  have hT := Ass.isFilteredAlgHom_conj (Ass.exp_mul_exp_neg hv0) (Ass.exp_neg_mul_exp hv0)
  have huv : exp v * (x 0 * exp (-v)) = u := by
    have hl := congrArg log
      ((hT.map_exp hx0).symm.trans ((mul_assoc _ _ _).symm.trans (ev.symm.trans (e 0))))
    rwa [log_exp (Ass.component_zero_eq_zero_iff.2 (hT.coeff_nil hx0)), Matrix.cons_val_zero,
      log_exp (Ass.component_zero_eq_zero_iff.2 hu0)] at hl
  have key : Ass.cyclicClass (u * u) = Ass.cyclicClass (x 0 * x 0) := by
    rw [← huv]
    refine (congrArg _ (hT.2.1 (x 0) (x 0)).symm).trans ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Ass.cyclicClass_mul_comm, mul_assoc, Ass.exp_neg_mul_exp hv0, mul_one]
  have hl : (↑([0, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 1, 0, 1], [1, 0, 1, 0]} := by decide
  have key' := congrFun key ↑([0, 1, 0, 1] : List (Fin 2))
  rw [Ass.cyclicClass_apply, Ass.cyclicClass_apply, hl, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)] at key'
  simp [Finset.sum_range_succ, Ass.coeff_mul, hu0, hu1, hu2, hu3, x, Ass.coeff_gen] at key'

variable (K) in
/-- The map induced on free classes. -/
def f (c : Goldman.FreeLoopClass annulus.carrier) : CyclicSeries K (Fin 1) :=
  Ass.cyclicClass (expGen K (-Multiplicative.toAdd (turns c)))

/-- It is induced by the expansion. -/
theorem f_induced : IsInducedMap (θ K) (f K) := fun α => by
  show Ass.cyclicClass (expGen K (-Multiplicative.toAdd (turns (annulus.classOf α)))) = _
  rw [turns_classOf]
  rfl

/-- It is the only induced map. -/
theorem induced_unique (f' : Goldman.FreeLoopClass annulus.carrier → CyclicSeries K (Fin 1))
    (h : IsInducedMap (θ K) f') : f' = f K := funext fun c => by
  obtain ⟨g, rfl⟩ := classOf_surjective c
  rw [h g, f_induced g]

/-- Adding `1` gives a map that is not induced. -/
theorem shift_not_induced : ¬IsInducedMap (θ K) (fun c => f K c + 1) := fun h => by
  have h' := congrFun (congrFun (induced_unique _ h) (annulus.classOf 1)) ↑([] : List (Fin 1))
  simp at h'

/-! ### The filtration -/

omit [CharZero K] in
/-- The steps of the filtration decrease. -/
theorem loopFiltration_succ_le {n : ℕ} (P : PlanarSurface n) (m : ℕ) :
    loopFiltration K P (m + 1) ≤ loopFiltration K P m := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨h, g, rfl⟩
  have e : MonoidAlgebra.of K P.Pi h *
      (List.ofFn fun i => MonoidAlgebra.of K P.Pi (g i) - 1).prod =
      MonoidAlgebra.of K P.Pi (h * g 0) *
          (List.ofFn fun i : Fin m => MonoidAlgebra.of K P.Pi (g i.succ) - 1).prod -
        MonoidAlgebra.of K P.Pi h *
          (List.ofFn fun i : Fin m => MonoidAlgebra.of K P.Pi (g i.succ) - 1).prod := by
    rw [List.ofFn_succ, List.prod_cons, map_mul]
    noncomm_ring
  rw [e, MonoidAlgebra.coeff_sub, Finsupp.mapDomain_sub]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

omit [CharZero K] in
theorem loopFiltration_antitone {n : ℕ} (P : PlanarSurface n) :
    Antitone (loopFiltration K P) :=
  antitone_nat_of_succ_le (loopFiltration_succ_le P)

variable (K) in
/-- The lift `|γ| - 1` of the letter. -/
def t : LoopModule K annulus := wordLift γ ↑([0] : List (Fin 1))

/-- The coefficient of the letter in the image of a combination of classes. -/
def letter (x : LoopModule K annulus) : K :=
  extendLoops (f K) x ↑([0] : List (Fin 1))

omit [CharZero K] in
theorem t_eq :
    t K = Finsupp.single (annulus.classOf annulus.outerLoop) 1 - trivialLoop K annulus := by
  rw [t, wordLift_coe, List.map_singleton, List.prod_singleton, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.of_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]
  rfl

omit [CharZero K] in
/-- The trivial loop is the lift of the empty word. -/
theorem trivialLoop_eq_lift : trivialLoop K annulus = wordLift γ ↑([] : List (Fin 1)) := by
  rw [wordLift_coe, List.map_nil, List.prod_nil, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.mapDomain_single]
  rfl

/-- The image of the trivial loop is the empty word. -/
theorem extendLoops_trivialLoop :
    extendLoops (f K) (trivialLoop K annulus) ↑([] : List (Fin 1)) = 1 := by
  rw [trivialLoop_eq_lift, θ_special.isGroupLike.extendLoops_wordLift f_induced [] (by simp),
    if_pos rfl]

omit [CharZero K] in
/-- The lift of the letter is in the first step. -/
theorem t_mem : t K ∈ loopFiltration K annulus 1 := by
  refine Submodule.subset_span ⟨1, fun _ => annulus.outerLoop, ?_⟩
  rw [t, wordLift_coe, map_one, one_mul]
  simp [γ]

/-- The first step does not contain the trivial loop. -/
theorem trivialLoop_notMem : trivialLoop K annulus ∉ loopFiltration K annulus 1 := fun h => by
  have h' := θ_special.isGroupLike.extendLoops_eq_zero_of_mem f_induced h
    (c := ↑([] : List (Fin 1))) (by simp)
  exact one_ne_zero (extendLoops_trivialLoop.symm.trans h')

theorem letter_t : letter (t K) = 1 := by
  rw [letter, t, θ_special.isGroupLike.extendLoops_wordLift f_induced [0] (by simp), if_pos rfl]

theorem letter_eq_zero {x : LoopModule K annulus} {m : ℕ} (hm : 2 ≤ m)
    (hx : x ∈ loopFiltration K annulus m) : letter x = 0 :=
  θ_special.isGroupLike.extendLoops_eq_zero_of_mem f_induced hx (by simp; omega)

/-- The second step does not contain the lift of the letter. -/
theorem t_notMem : t K ∉ loopFiltration K annulus 2 := fun h =>
  one_ne_zero (letter_t.symm.trans (letter_eq_zero le_rfl h))

omit [CharZero K] in
/-- The zeroth step is everything. -/
theorem loopFiltration_zero' {n : ℕ} (P : PlanarSurface n) : loopFiltration K P 0 = ⊤ :=
  loopFiltration_zero P.classOf_surjective

/-- For a group-like expansion the `m`-th step consists of the combinations without cyclic words
shorter than `m` in their image. -/
theorem mem_loopFiltration_iff {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} (h : IsGroupLikeExpansion γ θ)
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} (hf : IsInducedMap θ f) {m : ℕ}
    {x : LoopModule K P} :
    x ∈ loopFiltration K P m ↔ ∀ c : Cycle (Fin n), c.length < m → extendLoops f x c = 0 :=
  h.mem_loopFiltration_iff hf h.2.1.1.2 P.classOf_surjective

/-- Pairs of the trivial loop are in the zeroth step and not in the first, and pairs of lifts of
the letter are in the second. -/
theorem pairFiltration_values :
    trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus ∈ pairFiltration K annulus 0 ∧
      trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus ∉ pairFiltration K annulus 1 ∧
      t K ⊗ₜ[K] t K ∈ pairFiltration K annulus 2 ∧
      t K ⊗ₜ[K] trivialLoop K annulus ∈ pairFiltration K annulus 1 := by
  have he : trivialLoop K annulus ∈ loopFiltration K annulus 0 := by
    rw [loopFiltration_zero']
    trivial
  refine ⟨Submodule.subset_span ⟨0, 0, _, _, rfl, he, he, rfl⟩, fun h => ?_,
    Submodule.subset_span ⟨1, 1, _, _, rfl, t_mem, t_mem, rfl⟩,
    Submodule.subset_span ⟨1, 0, _, _, rfl, t_mem, he, rfl⟩⟩
  have h' := θ_special.isGroupLike.pairCoeff_eq_zero_of_mem f_induced h
    (cd := (↑([] : List (Fin 1)), ↑([] : List (Fin 1)))) (by simp)
  simp only [pairCoeff, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.mul_apply', extendLoops_trivialLoop, mul_one] at h'
  exact one_ne_zero h'

/-- The pair of the trivial loop with itself is in the zeroth step. -/
theorem trivialLoop_tmul_mem :
    trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus ∈ pairFiltration K annulus 0 :=
  pairFiltration_values.1

/-! ### The map on the completion -/

section Completion

variable {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
  {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- The map on the completion is an isomorphism of filtered spaces that extends the map of free
classes. -/
theorem completedLoops_iso (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) :
    Function.Bijective (completedLoops f) ∧
      (∀ s t, completedLoops f (s + t) = completedLoops f s + completedLoops f t) ∧
      (∀ (r : K) s, completedLoops f (r • s) = r • completedLoops f s) ∧
      (∀ x, completedLoops f (filtrationCompletion.of (loopFiltration K P) x) = extendLoops f x) ∧
      ∀ s m, s ∈ filtrationCompletion.filtration (loopFiltration K P) m ↔
        ∀ c : Cycle (Fin n), c.length < m → completedLoops f s c = 0 := by
  obtain ⟨Φ, e, hof, hzero, -⟩ := h.exists_completedLoops_equiv hf
  rw [← e]
  exact ⟨Φ.bijective, map_add Φ, map_smul Φ, hof, hzero⟩

/-- The coefficient at a word may be read on any representative of a step beyond its length. -/
theorem completedLoops_rule (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (s : filtrationCompletion (loopFiltration K P)) (m : ℕ) (a : LoopModule K P)
    (ha : (loopFiltration K P m).mkQ a = s.1 m) (c : Cycle (Fin n)) (hc : c.length < m) :
    completedLoops f s c = extendLoops f a c := by
  obtain ⟨Φ, e, -, -, hrule⟩ := h.exists_completedLoops_equiv hf
  rw [← e]
  exact hrule s m a ha c hc

end Completion

/-- The values on the trivial loop and on zero at the empty word, and on the lift of the letter at
the letter. -/
theorem completedLoops_values :
    completedLoops (f K) (filtrationCompletion.of _ (trivialLoop K annulus))
        ↑([] : List (Fin 1)) = 1 ∧
      completedLoops (f K) (filtrationCompletion.of (loopFiltration K annulus) 0)
        ↑([] : List (Fin 1)) = 0 ∧
      completedLoops (f K) (filtrationCompletion.of _ (t K)) ↑([0] : List (Fin 1)) = 1 := by
  rw [θ_groupLike.completedLoops_of f_induced, θ_groupLike.completedLoops_of f_induced,
    θ_groupLike.completedLoops_of f_induced]
  exact ⟨extendLoops_trivialLoop, by simp, letter_t⟩

/-! ### The leading parts -/

variable (K) in
/-- A bracket of degree `-1` on the loops of the annulus. -/
def br : LoopModule K annulus →ₗ[K] LoopModule K annulus →ₗ[K] LoopModule K annulus :=
  LinearMap.mk₂ K (fun x y => (letter x * letter y) • t K)
    (fun x x' y => by simp [letter, add_mul, add_smul])
    (fun r x y => by simp [letter, mul_assoc, smul_smul])
    (fun x y y' => by simp [letter, mul_add, add_smul])
    (fun r x y => by simp [letter, mul_left_comm, smul_smul])

variable (K) in
/-- A cobracket of degree `-1` on the loops of the annulus. -/
def δ : LoopModule K annulus →ₗ[K]
    (LoopModule K annulus ⊗[K] LoopModule K annulus) ⧸
      (⊥ : Submodule K (LoopModule K annulus ⊗[K] LoopModule K annulus)) :=
  (LinearMap.proj ↑([0] : List (Fin 1)) ∘ₗ extendLoops (f K)).smulRight
    ((⊥ : Submodule K (LoopModule K annulus ⊗[K] LoopModule K annulus)).mkQ
      (trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus))

theorem br_apply (x y : LoopModule K annulus) : br K x y = (letter x * letter y) • t K := rfl

theorem δ_apply (x : LoopModule K annulus) : δ K x =
    letter x • (⊥ : Submodule K (LoopModule K annulus ⊗[K] LoopModule K annulus)).mkQ
      (trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus) := rfl

/-- The pairing of two trivial loops is `1` on two empty words and `0` elsewhere. -/
theorem pairCoeff_trivial :
    pairCoeff (f K) (↑([] : List (Fin 1)), ↑([] : List (Fin 1)))
      (trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus) = 1 := by
  simp only [pairCoeff, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.mul_apply', extendLoops_trivialLoop, mul_one]

/-- The first word is read in the first factor: the lift of the letter beside the trivial loop has
the coefficient `1` at the letter and the empty word, and `0` at the empty word and the letter. -/
theorem pairCoeff_order :
    pairCoeff (f K) (↑([0] : List (Fin 1)), ↑([] : List (Fin 1)))
        (t K ⊗ₜ[K] trivialLoop K annulus) = 1 ∧
      pairCoeff (f K) (↑([] : List (Fin 1)), ↑([0] : List (Fin 1)))
        (t K ⊗ₜ[K] trivialLoop K annulus) = 0 := by
  have h1 : extendLoops (f K) (t K) ↑([0] : List (Fin 1)) = 1 := letter_t
  have h0 : extendLoops (f K) (t K) ↑([] : List (Fin 1)) = 0 :=
    θ_special.isGroupLike.extendLoops_eq_zero_of_mem f_induced t_mem (by simp)
  constructor
  · rw [pairCoeff_tmul, h1, extendLoops_trivialLoop, mul_one]
  · rw [pairCoeff_tmul, h0, zero_mul]

/-- The graded bracket has the leading part in its length and nothing in the next one. -/
theorem leadingBracket_values :
    leadingBracket γ (f K) (br K) (Pi.single ↑([0] : List (Fin 1)) 1)
        (Pi.single ↑([0] : List (Fin 1)) 1) ↑([0] : List (Fin 1)) = 1 ∧
      leadingBracket γ (f K) (br K) (Pi.single ↑([0] : List (Fin 1)) 1)
        (Pi.single ↑([0] : List (Fin 1)) 1) ↑([0, 0] : List (Fin 1)) = 0 := by
  constructor
  · rw [leadingBracket, extendBracket_single, if_pos (by simp)]
    show extendLoops (f K) (br K (t K) (t K)) _ = 1
    rw [br_apply, letter_t, one_mul, one_smul]
    exact letter_t
  · rw [leadingBracket, extendBracket_single, if_neg (by simp)]

variable (K) in
/-- A bracket which tells its two arguments apart: the coefficient of the letter in the first one
times that of the empty word in the second one, times the trivial loop. -/
def brOrdered : LoopModule K annulus →ₗ[K] LoopModule K annulus →ₗ[K] LoopModule K annulus :=
  LinearMap.mk₂ K
    (fun x y => (letter x * extendLoops (f K) y ↑([] : List (Fin 1))) • trivialLoop K annulus)
    (fun x x' y => by simp [letter, add_mul, add_smul])
    (fun r x y => by simp [letter, mul_assoc, smul_smul])
    (fun x y y' => by simp [mul_add, add_smul])
    (fun r x y => by simp [mul_left_comm, smul_smul])

/-- The first word of the graded bracket goes to the first argument of the bracket of loops. -/
theorem leadingBracket_order :
    leadingBracket γ (f K) (brOrdered K) (Pi.single ↑([0] : List (Fin 1)) 1)
      (Pi.single ↑([] : List (Fin 1)) 1) ↑([] : List (Fin 1)) = 1 := by
  rw [leadingBracket, extendBracket_single, if_pos (by simp), ← trivialLoop_eq_lift]
  show extendLoops (f K) ((letter (t K) * extendLoops (f K) (trivialLoop K annulus)
    ↑([] : List (Fin 1))) • trivialLoop K annulus) _ = 1
  rw [letter_t, map_smul, Pi.smul_apply, extendLoops_trivialLoop, one_mul, one_smul]

/-- The graded cobracket of the letter is `1 ⊗ 1`. -/
theorem leadingCobracket_value :
    leadingCobracket γ (f K) (fun x => Quotient.out (δ K x)) (Pi.single ↑([0] : List (Fin 1)) 1)
      (↑([] : List (Fin 1)), ↑([] : List (Fin 1))) = 1 := by
  rw [leadingCobracket, extendCobracket_single, if_pos (by simp)]
  have hout : Quotient.out (δ K (t K)) = trivialLoop K annulus ⊗ₜ[K] trivialLoop K annulus := by
    have h := Quotient.out_eq (δ K (t K))
    conv_rhs at h => rw [δ_apply, letter_t, one_smul, Submodule.mkQ_apply]
    exact sub_eq_zero.1 ((Submodule.mem_bot K).1 ((Submodule.Quotient.eq _).1 h))
  show pairCoeff (f K) _ (Quotient.out (δ K (t K))) = 1
  rw [hout, pairCoeff_trivial]

/-! ### The graded operations of a surface -/

section Surface

variable {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi} {θ θ' : P.Pi →* Ass K (Fin n)}
  {f f' : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- The part of length `m` of an element of the `m`-th step is the same for all special
expansions. -/
theorem leadingPart_eq (h : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f)
    (h' : IsSpecialExpansion γ θ') (hf' : IsInducedMap θ' f') {m : ℕ} {x : LoopModule K P}
    (hx : x ∈ loopFiltration K P m) {c : Cycle (Fin n)} (hc : c.length = m) :
    extendLoops f x c = extendLoops f' x c := by
  have hy := h.isGroupLike.sub_sum_wordLift_mem hf h.2.2.2.1.1.2 hx
  have h0 := h'.isGroupLike.extendLoops_eq_zero_of_mem hf' hy (c := c) (by omega)
  rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero] at h0
  rw [h0, Finset.sum_eq_single c]
  · obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = c := ⟨_, coe_cycleWord c⟩
    rw [map_smul, Pi.smul_apply, h'.isGroupLike.extendLoops_wordLift hf' w (by simp), if_pos rfl,
      smul_eq_mul, mul_one]
  · intro u hu hne
    obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = u := ⟨_, coe_cycleWord u⟩
    have hl := mem_cyclicWords.1 hu
    rw [Cycle.length_coe] at hl
    rw [map_smul, Pi.smul_apply, h'.isGroupLike.extendLoops_wordLift hf' w (by omega),
      if_neg hne, smul_zero]
  · intro hn
    exact absurd (mem_cyclicWords.2 hc) hn

/-- The same for pairs. -/
theorem pairCoeff_leading_eq (h : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f)
    (h' : IsSpecialExpansion γ θ') (hf' : IsInducedMap θ' f') {m : ℕ}
    {z : LoopModule K P ⊗[K] LoopModule K P} (hz : z ∈ pairFiltration K P m)
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd.1.length + cd.2.length = m) :
    pairCoeff f cd z = pairCoeff f' cd z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, x, y, hab, hx, hy, rfl⟩ := hz
    simp only [pairCoeff_tmul]
    rcases lt_trichotomy cd.1.length a with hl | hl | hl
    · rw [h.isGroupLike.extendLoops_eq_zero_of_mem hf hx hl,
        h'.isGroupLike.extendLoops_eq_zero_of_mem hf' hx hl, zero_mul, zero_mul]
    · rw [leadingPart_eq h hf h' hf' hx hl, leadingPart_eq h hf h' hf' hy (c := cd.2) (by omega)]
    · rw [h.isGroupLike.extendLoops_eq_zero_of_mem hf hy (c := cd.2) (by omega),
        h'.isGroupLike.extendLoops_eq_zero_of_mem hf' hy (c := cd.2) (by omega), mul_zero, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

omit [CharZero K] in
/-- The lift of a word of length `m` is in the `m`-th step. -/
theorem wordLift_mem (w : List (Fin n)) :
    wordLift γ ↑w ∈ loopFiltration K P w.length := by
  refine Submodule.subset_span ⟨1, fun i => γ (w.get i), ?_⟩
  rw [wordLift_coe, map_one, one_mul]
  conv_lhs => rw [← List.ofFn_get w, List.map_ofFn]
  rfl

/-- **The graded bracket is the necklace bracket**, for every special expansion: the source's
bracket of loops, minus Goldman's, has the bracket of Kirillov, Kostant and Souriau as lowest
part. -/
theorem gradedBracket_eq_necklace (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f) :
    gradedBracket hθ hf = necklaceBracket :=
  hθ.gradedBracket_eq hf

/-- Every special expansion carries the bracket of loops to the necklace bracket. -/
theorem special_carries_necklace (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f) :
    CarriesBracket γ θ f necklaceBracket :=
  hθ.carriesBracket_necklace hf

/-- A solution of the Kashiwara–Vergne problem gives an expansion that carries `δ⁺` to `δ^alg`. -/
theorem exists_carries_divCobracket (hγ : P.IsStandardSystem γ) :
    ∃ (θ : P.Pi →* Ass K (Fin n)) (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)),
      IsSpecialExpansion γ θ ∧ IsInducedMap θ f ∧ CarriesFramedCobracket γ θ f divCobracket := by
  obtain ⟨Φ, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨v, a, hva⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, -, -, hu, hsum, hD⟩ := exists_isKVSolution_iteratedInverse n hva
  rw [mem_tangentialDerivations_iff] at hu
  obtain ⟨θ, hθ, -, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hsum
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  exact ⟨θ, f, hθ, hf, hθ.carriesFramed_divCobracket hf hu hfit hD⟩

/-- The framed cobracket of a combination in the `m`-th step is in the step `m - 1` of the pairs. -/
theorem framed_mem_pairFiltration
    {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (h : CarriesFramedCobracket γ θ f D) {m : ℕ} {x : LoopModule K P}
    (hx : x ∈ loopFiltration K P m) :
    framedTuraevCobracket K P x ∈ pairFiltration K P (m - 1) := by
  obtain ⟨-, -, δ', hd1, hd2, -⟩ := h
  have h1 := hd2 (filtrationCompletion.of _ x) m
    (LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 hx))
  rw [hd1] at h1
  obtain ⟨z, hz, hz'⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 h1)
  obtain rfl : z = framedTuraevCobracket K P x :=
    sub_eq_zero.1 ((Submodule.mem_bot K).1 ((Submodule.Quotient.eq _).1 hz'))
  exact hz

/-- **The graded framed cobracket is `δ^alg`**, for every special expansion. -/
theorem gradedFramedCobracket_eq_divCobracket (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) : gradedFramedCobracket hθ hf = divCobracket := by
  obtain ⟨θ', f', hθ', hf', hC⟩ := exists_carries_divCobracket (K := K) hθ.2.2.2.1
  rw [← hθ'.gradedFramedCobracket_eq hf' hC]
  funext s cd
  refine Finset.sum_congr rfl fun w hw => congrArg (s w * ·) ?_
  exact pairCoeff_leading_eq hθ hf hθ' hf'
    (framed_mem_pairFiltration hC (wordLift_mem_loopFiltration γ w))
    (by rw [mem_cyclicWords.1 hw]; omega)

/-- **The graded cobracket is `δ^alg` on pairs of nonempty words** and has no coefficient at the
others. -/
theorem gradedCobracket_eq_divCobracket (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f)
    (s : CyclicSeries K (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    gradedCobracket hθ hf s cd =
      if cd.1.length = 0 ∨ cd.2.length = 0 then 0 else divCobracket s cd := by
  obtain ⟨c, -, hT⟩ := exists_hasFormulas K hθ.2.2.2.1
  rw [← gradedFramedCobracket_eq_divCobracket hθ hf, gradedCobracket]
  split
  · rfl
  next hcd =>
    refine Finset.sum_congr rfl fun w hw => congrArg (s w * ·) ?_
    have hz := pairCoeff_eq_zero_of_mem_trivialPairs hf
      ((Submodule.Quotient.eq _).1 ((Quotient.out_eq (turaevCobracket K P (wordLift γ w))).trans
        (LinearMap.congr_fun hT (wordLift γ w)))) (not_or.1 hcd)
    rw [map_sub, sub_eq_zero] at hz
    exact hz

/-- **The transferred bracket is unique.** -/
theorem carriesBracket_unique
    {B B' : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (h : CarriesBracket γ θ f B) (h' : CarriesBracket γ θ f B') : B = B' := by
  obtain ⟨hθ, hf, b, hb, hbc, hbB⟩ := h
  obtain ⟨-, -, b', hb', hbc', hbB'⟩ := h'
  obtain ⟨Φ, e, hΦ, hL, -⟩ := hθ.exists_completedLoops_equiv hf
  rw [← e] at hbB hbB'
  let F := loopFiltration K P
  have happ : ∀ (s : filtrationCompletion F) m, ∃ x,
      s - filtrationCompletion.of F x ∈ filtrationCompletion.filtration F m := fun s m => by
    obtain ⟨x, hx⟩ := (F m).mkQ_surjective (s.1 m)
    exact ⟨x, LinearMap.mem_ker.2 (sub_eq_zero.2 hx.symm)⟩
  refine funext fun u => funext fun v => funext fun c => ?_
  obtain ⟨s, rfl⟩ := Φ.surjective u
  obtain ⟨t, rfl⟩ := Φ.surjective v
  rw [← hbB, ← hbB']
  have h0 : ∀ p, p ∈ filtrationCompletion.filtration F 0 := fun p =>
    (hL p 0).2 fun c hc => absurd hc (Nat.not_lt_zero _)
  obtain ⟨x, hx⟩ := happ s (c.length + 2)
  obtain ⟨y, hy⟩ := happ t (c.length + 2)
  have key : ∀ q : filtrationCompletion F →ₗ[K] filtrationCompletion F →ₗ[K]
      filtrationCompletion F,
      (∀ a b, q (filtrationCompletion.of F a) (filtrationCompletion.of F b) =
        filtrationCompletion.of F (curveBracket K P a b)) →
      (∀ s t i j, s ∈ filtrationCompletion.filtration F i →
        t ∈ filtrationCompletion.filtration F j →
        q s t ∈ filtrationCompletion.filtration F (i + j - 1)) →
      Φ (q s t) c = extendLoops f (curveBracket K P x y) c := fun q hq hqc => by
    have e : q s t = q (s - filtrationCompletion.of F x) t +
        q (filtrationCompletion.of F x) (t - filtrationCompletion.of F y) +
          filtrationCompletion.of F (curveBracket K P x y) := by
      simp [← hq]
    have h1 := (hL _ _).1 (hqc _ _ _ _ hx (h0 t)) c (by omega)
    have h2 := (hL _ _).1 (hqc _ _ _ _ (h0 (filtrationCompletion.of F x)) hy) c (by omega)
    rw [e, map_add, map_add, Pi.add_apply, Pi.add_apply, h1, h2, zero_add, zero_add, hΦ]
  rw [key b hb hbc, key b' hb' hbc']

/-- **The transferred cobrackets are unique**: a carried value is determined on its pairs. -/
theorem carriesModulo_unique (hθ : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    {N : Submodule K (LoopModule K P ⊗[K] LoopModule K P)}
    {δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ N}
    {D D' : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    {S : Set (Cycle (Fin n) × Cycle (Fin n))}
    (h : CarriesModulo f N δ D S) (h' : CarriesModulo f N δ D' S) :
    ∀ s, ∀ cd ∈ S, D s cd = D' s cd := by
  obtain ⟨d, hd, hdc, hdD⟩ := h
  obtain ⟨d', hd', hdc', hdD'⟩ := h'
  intro u cd hcd
  obtain ⟨s, rfl⟩ := (hθ.completedLoops_bijective hf).2 u
  let F := loopFiltration K P
  let G := fun m => (pairFiltration K P m).map N.mkQ
  obtain ⟨x, hx⟩ := (F (cd.1.length + cd.2.length + 2)).mkQ_surjective
    (s.1 (cd.1.length + cd.2.length + 2))
  have hxs : s - filtrationCompletion.of F x ∈
      filtrationCompletion.filtration F (cd.1.length + cd.2.length + 2) :=
    LinearMap.mem_ker.2 (sub_eq_zero.2 hx.symm)
  obtain ⟨a, ha⟩ := N.mkQ_surjective (δ x)
  have key : ∀ q : filtrationCompletion F →ₗ[K] filtrationCompletion G,
      (∀ z, q (filtrationCompletion.of F z) = filtrationCompletion.of G (δ z)) →
      (∀ s m, s ∈ filtrationCompletion.filtration F m →
        q s ∈ filtrationCompletion.filtration G (m - 1)) →
      (G (cd.1.length + cd.2.length + 1)).mkQ (N.mkQ a) =
        (q s).1 (cd.1.length + cd.2.length + 1) := fun q hq hqc => by
    have h1 : (q (s - filtrationCompletion.of F x)).1 (cd.1.length + cd.2.length + 1) = 0 :=
      LinearMap.mem_ker.1 (hqc _ _ hxs)
    have e : q s = q (s - filtrationCompletion.of F x) + q (filtrationCompletion.of F x) := by
      rw [← q.map_add, sub_add_cancel]
    rw [e, hq, ← ha]
    show _ = (q (s - filtrationCompletion.of F x)).1 _ + (G _).mkQ (N.mkQ a)
    rw [h1, zero_add]
  rw [← hdD s _ cd hcd (Nat.lt_succ_self _) a (key d hd hdc),
    ← hdD' s _ cd hcd (Nat.lt_succ_self _) a (key d' hd' hdc')]

theorem carriesFramed_unique
    {D D' : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (h : CarriesFramedCobracket γ θ f D) (h' : CarriesFramedCobracket γ θ f D') : D = D' :=
  funext₂ fun s cd => carriesModulo_unique h.1 h.2.1 h.2.2 h'.2.2 s cd (Set.mem_univ cd)

/-- **Every group-like expansion carries the framed cobracket**, to exactly one operation. -/
theorem existsUnique_carriesFramed (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) :
    ∃! D, CarriesFramedCobracket γ θ f D := by
  obtain ⟨-, -, -, -, -, -, δ', h1, h2, -⟩ := exists_carries_divCobracket (K := K) h.2.1
  obtain ⟨Φ, e, -⟩ := h.exists_completedLoops_equiv hf
  let N : Submodule K (LoopModule K P ⊗[K] LoopModule K P) := ⊥
  let G := fun m => (pairFiltration K P m).map N.mkQ
  have hrep : ∀ s m, ∃ a, (G m).mkQ (N.mkQ a) = (δ' s).1 m := fun s m => by
    obtain ⟨b, hb⟩ := (G m).mkQ_surjective ((δ' s).1 m)
    obtain ⟨a, rfl⟩ := N.mkQ_surjective b
    exact ⟨a, hb⟩
  choose r hr using hrep
  have hN : ∀ z ∈ N, ∀ cd ∈ Set.univ, pairCoeff f cd z = 0 := fun z hz cd _ => by
    rw [(Submodule.mem_bot K).1 hz, map_zero]
  refine existsUnique_of_exists_of_unique
    ⟨fun a cd => pairCoeff f cd (r (Φ.symm a) (cd.1.length + cd.2.length + 1)), h, hf, δ', h1, h2,
      fun s m cd hcd hl a ha => ?_⟩ fun D D' hD hD' => carriesFramed_unique hD hD'
  obtain ⟨b, hb, hb'⟩ := (δ' s).2 m (cd.1.length + cd.2.length + 1)
  obtain ⟨b, rfl⟩ := N.mkQ_surjective b
  rw [h.pairCoeff_eq_of_mkQ hf hN (ha.trans hb.symm) hcd hl, ← e]
  show _ = pairCoeff f cd (r (Φ.symm (Φ s)) _)
  rw [Φ.symm_apply_apply]
  exact h.pairCoeff_eq_of_mkQ hf hN (hb'.trans (hr s _).symm) hcd (Nat.lt_succ_self _)

theorem carriesTuraev_unique
    {D D' : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (h : CarriesTuraevCobracket γ θ f D) (h' : CarriesTuraevCobracket γ θ f D')
    (s : CyclicSeries K (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n))
    (hcd : cd.1.length ≠ 0 ∧ cd.2.length ≠ 0) : D s cd = D' s cd :=
  carriesModulo_unique h.1 h.2.1 h.2.2 h'.2.2 s cd hcd

/-- **Every group-like expansion carries the bracket of loops**, to exactly one bracket. -/
theorem existsUnique_carriesBracket (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) :
    ∃! B, CarriesBracket γ θ f B :=
  h.existsUnique_carriesBracket hf

/-- **The carried bracket is a Lie bracket**: it is bilinear and alternating, and the bracket with a
series is a derivation. -/
theorem carriesBracket_lie
    {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (h : CarriesBracket γ θ f B) :
    (∃ L : CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n),
      ∀ a b, L a b = B a b) ∧ (∀ a, B a a = 0) ∧
      ∀ a b c, B a (B b c) = B (B a b) c + B b (B a c) :=
  h.isLieBracket

/-- **The bracket of Kirillov, Kostant and Souriau is the lowest part of every carried bracket**:
on series that start in the lengths `p` and `q` the two agree below the length `p + q`. -/
theorem carriesBracket_lowest
    {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (h : CarriesBracket γ θ f B) {a b : CyclicSeries K (Fin n)} {p q : ℕ}
    (ha : ∀ u : Cycle (Fin n), u.length < p → a u = 0)
    (hb : ∀ v : Cycle (Fin n), v.length < q → b v = 0) {c : Cycle (Fin n)}
    (hc : c.length < p + q) : B a b c = necklaceBracket a b c :=
  h.lowest_part ha hb hc

/-- **With two holes the exponential expansion does not carry the bracket to the necklace
bracket**: higher terms occur.  The boundary loop `γ₁ γ₂` is central for the bracket of loops, and
its image `|e^x e^y|` is not central for the necklace bracket: there the coefficients at `|xxyy|`
and `|xyxy|` would be as `2` to `1`, and they are `1/4` and `0`. -/
theorem exponential_not_carries_necklace {P : PlanarSurface 2} {γ : Fin 2 → P.Pi}
    {θ : P.Pi →* Ass K (Fin 2)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin 2)}
    (h : ∀ i, θ (γ i) = exp (Ass.gen i)) : ¬CarriesBracket γ θ f necklaceBracket := by
  intro hC
  obtain ⟨θ', f', hθ', hf'⟩ := exists_isSpecialExpansion_isInducedMap K hC.1.2.1
  obtain ⟨T, hT, -⟩ := hC.1.exists_change hC.2.1 hθ'.isGroupLike hf'
  let z := filtrationCompletion.of (loopFiltration K P)
    (Finsupp.single (P.classOf (List.ofFn γ).prod) 1)
  have hz : completedLoops f z = Ass.cyclicClass (exp (Ass.gen 0) * exp (Ass.gen 1)) := by
    rw [hC.1.completedLoops_of hC.2.1, extendLoops, Finsupp.linearCombination_single, one_smul,
      hC.2.1]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul, h]
    rfl
  have hz' : completedLoops f' z = Ass.cyclicClass ((∑ i, Ass.evalSeries 0 (Ass.gen i)) -
      Ass.evalSeries (-PowerSeries.exp K) (∑ i, Ass.gen i)) := by
    rw [hθ'.isGroupLike.completedLoops_of hf', extendLoops, Finsupp.linearCombination_single,
      one_smul, hf', hθ'.2.2.1]
    exact congrArg _ (Ass.ext fun w => by
      simp [Ass.coeff_exp, Ass.coeff_evalSeries, PowerSeries.coeff_exp])
  obtain ⟨p, p₀, hp⟩ := exists_eq_of_forall_necklaceBracket_eq_zero (completedLoops f z) fun a => by
    obtain ⟨b, rfl⟩ := T.surjective a
    rw [← hT, hC.conj (hθ'.carriesBracket_necklace hf') hT, hz',
      necklaceBracket_sum_evalSeries_eq_zero, map_zero]
  have key := rotationCount_mul_cyclicClass_sum_evalSeries p p₀
  rw [← hp, hz] at key
  have h1 := key [0, 0, 1, 1]
  have h2 := key [0, 1, 0, 1]
  rw [Ass.rotationCount_mul_cyclicClass] at h1 h2
  simp [Finset.sum_range_succ, Ass.coeff_mul, Ass.coeff_exp, Ass.coeff_gen_pow] at h1 h2
  norm_num [h2] at h1

open scoped Manifold ContDiff in
/-- **The sign of the carried bracket.**  On the classes of a generic pair of closed curves `α`,
`β` the carried `B` is minus the sum over the crossings of the sign times `|θ(α_p β_p)|`. -/
theorem carriesBracket_generic
    {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (h : CarriesBracket γ θ f B) (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    (hαβ : Goldman.IsGenericPair α β) :
    B (f (interiorClass ⟨α, α.contMDiff.continuous⟩))
        (f (interiorClass ⟨β, β.contMDiff.continuous⟩)) =
      -((Goldman.loopBracket P.orientation α β).sum fun c k => (k : K) •
        f (Quotient.map (fun g : C(Circle, P.openPart) => P.inclusion.comp g)
          (fun _ _ e => (ContinuousMap.Homotopic.refl P.inclusion).comp e) c)) := by
  have e := h.extendLoops_bracket
    (loopGen K P (interiorClass ⟨α, α.contMDiff.continuous⟩))
    (loopGen K P (interiorClass ⟨β, β.contMDiff.continuous⟩))
  rw [curveBracket, LinearMap.neg_apply, LinearMap.neg_apply, goldmanBracket,
    (existsUnique_isGoldmanBracket K P).exists.choose_spec α β hαβ] at e
  simp only [map_neg, map_finsuppSum, map_smul, extendLoops,
    Finsupp.linearCombination_single, one_smul, loopGen] at e
  refine e.symm.trans (congrArg Neg.neg (Finsupp.sum_congr fun c _ => ?_))
  exact congrArg _ ((Finsupp.linearCombination_single K 1 _).trans (one_smul K _))

/-- Goldman's bracket itself goes to `-B`. -/
theorem carriesBracket_goldman
    {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (h : CarriesBracket γ θ f B) (x y : LoopModule K P) :
    extendLoops f (goldmanBracket K P x y) = -B (extendLoops f x) (extendLoops f y) := by
  rw [← h.extendLoops_bracket, curveBracket, LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
    neg_neg]

/-- For the framed cobracket the carried `D` has the plain sign: on a loop combination it is the
image of `δ⁺` at every pair. -/
theorem carriesFramed_value {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (h : CarriesFramedCobracket γ θ f D) (x : LoopModule K P)
    (cd : Cycle (Fin n) × Cycle (Fin n)) :
    D (extendLoops f x) cd = pairCoeff f cd (framedTuraevCobracket K P x) :=
  (h.2.2.pairCoeff_cobracket h.1 h.2.1 rfl (Set.mem_univ cd)).symm

/-- A carried framed cobracket also carries Turaev's, to the same `D` on the pairs of nonempty
words. -/
theorem carriesFramed_turaev {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (h : CarriesFramedCobracket γ θ f D) : CarriesTuraevCobracket γ θ f D :=
  FurtherTheory.carriesTuraevCobracket_of_framed h

/-- **A disc with two holes.**  With `x`, `y` the letters, `[|xxyy|, |xxy|]` has coefficient `-1`
at `|xxyyxy|`; `δ⁺ |xxy| = |xy| ∧ 1 + |x| ∧ |y|` has coefficient `1` at `(|x|, |y|)` and `-1` at
`(1, |xy|)`, and the unframed cobracket keeps the first and drops the second. -/
theorem twoHoles_values :
    ∃ (γ : Fin 2 → TwoHoles.twoHoles.Pi) (θ : TwoHoles.twoHoles.Pi →* Ass ℚ (Fin 2))
      (f : Goldman.FreeLoopClass TwoHoles.twoHoles.carrier → CyclicSeries ℚ (Fin 2))
      (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f),
      gradedBracket hθ hf (Pi.single ↑([0, 0, 1, 1] : List (Fin 2)) 1)
          (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1) ↑([0, 0, 1, 1, 0, 1] : List (Fin 2)) = -1 ∧
        gradedFramedCobracket hθ hf (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1)
          (↑([0] : List (Fin 2)), ↑([1] : List (Fin 2))) = 1 ∧
        gradedFramedCobracket hθ hf (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1)
          (↑([] : List (Fin 2)), ↑([0, 1] : List (Fin 2))) = -1 ∧
        gradedCobracket hθ hf (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1)
          (↑([0] : List (Fin 2)), ↑([1] : List (Fin 2))) = 1 ∧
        gradedCobracket hθ hf (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1)
          (↑([] : List (Fin 2)), ↑([0, 1] : List (Fin 2))) = 0 := by
  obtain ⟨γ, hγ, -⟩ := TwoHoles.exists_isStandardSystem
  obtain ⟨θ, f, hθ, hf, -⟩ := exists_carries_divCobracket (K := ℚ) hγ
  refine ⟨γ, θ, f, hθ, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gradedBracket_eq_necklace, necklaceBracket_single]
    decide +kernel
  · rw [gradedFramedCobracket_eq_divCobracket, divCobracket_single]
    decide +kernel
  · rw [gradedFramedCobracket_eq_divCobracket, divCobracket_single]
    decide +kernel
  · rw [gradedCobracket_eq_divCobracket, if_neg (by simp), divCobracket_single]
    decide +kernel
  · rw [gradedCobracket_eq_divCobracket, if_pos (by simp)]

/-- **A disc with two holes**: the bracket is carried to the necklace bracket, not to its negative
or to zero, the framed cobracket to `δ^alg`, not to its negative, to its part away from the empty
word or to zero, and Turaev's cobracket to this part. -/
theorem twoHoles_carries :
    ∃ (γ : Fin 2 → TwoHoles.twoHoles.Pi) (θ : TwoHoles.twoHoles.Pi →* Ass ℚ (Fin 2))
      (f : Goldman.FreeLoopClass TwoHoles.twoHoles.carrier → CyclicSeries ℚ (Fin 2))
      (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f),
      CarriesBracket γ θ f necklaceBracket ∧ CarriesFramedCobracket γ θ f divCobracket ∧
        CarriesTuraevCobracket γ θ f (gradedCobracket hθ hf) ∧
        ¬CarriesBracket γ θ f (-necklaceBracket) ∧ ¬CarriesBracket γ θ f 0 ∧
        ¬CarriesFramedCobracket γ θ f (-divCobracket) ∧
        ¬CarriesFramedCobracket γ θ f (gradedCobracket hθ hf) ∧
        ¬CarriesFramedCobracket γ θ f 0 := by
  obtain ⟨γ, hγ, -⟩ := TwoHoles.exists_isStandardSystem
  obtain ⟨θ, f, hθ, hf, hC⟩ := exists_carries_divCobracket (K := ℚ) hγ
  have hB := special_carries_necklace hθ hf
  have v1 : necklaceBracket (Pi.single ↑([0, 0, 1, 1] : List (Fin 2)) (1 : ℚ))
      (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1)
      (↑([0, 0, 1, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2)) = -1 := by
    rw [necklaceBracket_single]
    decide +kernel
  have v2 : divCobracket (Pi.single ↑([0, 0, 1] : List (Fin 2)) (1 : ℚ))
      ((↑([] : List (Fin 2)) : Cycle (Fin 2)), (↑([0, 1] : List (Fin 2)) : Cycle (Fin 2))) =
        -1 := by
    rw [divCobracket_single]
    decide +kernel
  refine ⟨γ, θ, f, hθ, hf, hB, hC, hθ.carriesTuraev_graded hf hC,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := congrFun (congrFun₂ (carriesBracket_unique hB h)
      (Pi.single ↑([0, 0, 1, 1] : List (Fin 2)) (1 : ℚ))
      (Pi.single ↑([0, 0, 1] : List (Fin 2)) 1))
      (↑([0, 0, 1, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2))
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, v1] at e
    norm_num at e
  · rw [carriesBracket_unique hB h] at v1
    simp at v1
  · have e := congrFun (congrFun (carriesFramed_unique hC h)
      (Pi.single ↑([0, 0, 1] : List (Fin 2)) (1 : ℚ)))
      ((↑([] : List (Fin 2)) : Cycle (Fin 2)), (↑([0, 1] : List (Fin 2)) : Cycle (Fin 2)))
    rw [Pi.neg_apply, Pi.neg_apply, v2] at e
    norm_num at e
  · rw [carriesFramed_unique hC h, gradedCobracket_eq_divCobracket, if_pos (by simp)] at v2
    norm_num at v2
  · rw [carriesFramed_unique hC h] at v2
    simp at v2

end Surface

end GoldmanTuraev.ExpansionSanity

end
