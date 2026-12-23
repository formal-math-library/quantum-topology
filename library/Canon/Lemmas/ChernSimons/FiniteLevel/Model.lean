/-
A universal bundle with connection for a finite gauge group.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.FiniteGauge.CoveringBridge
import Canon.Lemmas.Gauge.DiscreteBundle
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.ZMod

/-!
# A model of universal connections for the group `(ℤ / 4) ^ 3`

The group acts by three characters on the triples of nowhere vanishing vectors of the Banach space
`C([0, 1], ℂ)`.  Monomials separate the local sections of a bundle, so every bundle maps
equivariantly to this space, and two such maps are joined by pushing one to the left half of the
interval, the other to the right half, and passing between them.

## Main results

* `ChernSimons.FiniteLevel.bundle`: the bundle over the space of orbits.
* `ChernSimons.FiniteLevel.exists_map`: every smooth bundle of the group maps to it.
* `ChernSimons.FiniteLevel.exists_path`: any two such maps are joined through such maps.
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ChernSimons.FiniteLevel

/-- The finite gauge group `(ℤ / 4) ^ 3`. -/
abbrev Gauge : Type := Multiplicative (Fin 3 → ZMod 4)

/-- The group is discrete. -/
instance : DiscreteTopology Gauge := inferInstanceAs (DiscreteTopology (Fin 3 → ZMod 4))

/-- The charts of the group. -/
@[instance_reducible]
def charts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Gauge := ChartedSpace.ofDiscreteTopology

attribute [local instance] charts

/-- The group is a Lie group. -/
theorem lieGroup : LieGroup (𝓡 0) ∞ Gauge :=
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Gauge)
  { contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

attribute [local instance] lieGroup

/-- The `i`-th character of the group. -/
def weight (g : Gauge) (i : Fin 3) : ℂ := ZMod.toCircle (Multiplicative.toAdd g i)

theorem weight_mul (g h : Gauge) (i : Fin 3) : weight (g * h) i = weight g i * weight h i := by
  simp [weight, AddChar.map_add_eq_mul]

theorem weight_one (i : Fin 3) : weight 1 i = 1 := by simp [weight]

theorem weight_ne_zero (g : Gauge) (i : Fin 3) : weight g i ≠ 0 := Circle.coe_ne_zero _

/-- The three characters separate the group. -/
theorem eq_one_of_weight {g : Gauge} (h : ∀ i, weight g i = 1) : g = 1 :=
  Multiplicative.toAdd.injective (funext fun i => ZMod.injective_toCircle (by
    rw [toAdd_one, Pi.zero_apply, AddChar.map_zero_eq_one]
    exact Circle.coe_eq_one.1 (h i)))

/-- One component of the total space. -/
abbrev Slot : Type := C(I, ℂ)

/-- The vector space in which the total space is open. -/
abbrev Slots : Type := Fin 3 → Slot

/-- The triples of non-zero vectors. -/
def total : TopologicalSpace.Opens Slots :=
  ⟨{v | ∀ i, v i ≠ 0}, by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_apply i)⟩

/-- The total space, the triples of non-zero vectors. -/
def Total : Type := total

instance : TopologicalSpace Total := inferInstanceAs (TopologicalSpace total)

instance : T2Space Total := inferInstanceAs (T2Space total)

instance : SecondCountableTopology Total := inferInstanceAs (SecondCountableTopology total)

instance : ChartedSpace Slots Total := inferInstanceAs (ChartedSpace Slots total)

instance : IsManifold 𝓘(ℝ, Slots) ∞ Total := inferInstanceAs (IsManifold 𝓘(ℝ, Slots) ∞ total)

instance : Finite Gaugeᵐᵒᵖ := Finite.of_equiv Gauge opEquiv

/-- The group acts on the triples by its characters. -/
instance : MulAction Gaugeᵐᵒᵖ Total where
  smul g v := ⟨fun i => weight g.unop i • v.1 i,
    fun i => smul_ne_zero (weight_ne_zero _ _) (v.2 i)⟩
  one_smul v := Subtype.ext (funext fun i => by
    show weight 1 i • v.1 i = v.1 i
    rw [weight_one, one_smul])
  mul_smul g h v := Subtype.ext (funext fun i => by
    show weight (h.unop * g.unop) i • v.1 i = weight g.unop i • weight h.unop i • v.1 i
    rw [weight_mul, mul_comm, mul_smul])

theorem coe_smul (g : Gauge) (v : Total) (i : Fin 3) :
    (op g • v).1 i = weight g i • v.1 i := rfl

/-- The action is smooth. -/
theorem contMDiff_act (g : Gaugeᵐᵒᵖ) :
    ContMDiff 𝓘(ℝ, Slots) 𝓘(ℝ, Slots) ∞ fun v : Total => g • v := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
  have h : ContDiff ℝ ∞ fun v : Slots => fun i => weight g.unop i • v i :=
    contDiff_pi.2 fun i => (contDiff_apply ℝ Slot i).const_smul _
  exact h.contMDiff.comp contMDiff_subtype_val

instance : ContinuousConstSMul Gaugeᵐᵒᵖ Total := ⟨fun g => (contMDiff_act g).continuous⟩

/-- The base: the space of orbits. -/
abbrev Base : Type := MulAction.orbitRel.Quotient Gaugeᵐᵒᵖ Total

/-- The projection to the orbits. -/
def proj : Total → Base := Quotient.mk _

theorem isOpenQuotientMap_proj : IsOpenQuotientMap proj :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩

/-- The projection is the covering by the action of the group. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj Gaugeᵐᵒᵖ := by
  refine .of_free_finite isOpenQuotientMap_proj.isQuotientMap
    (fun {_ _} => Quotient.eq'') fun g v h => unop_injective (eq_one_of_weight fun i => ?_)
  have h' : weight g.unop i • v.1 i = (1 : ℂ) • v.1 i := by
    rw [one_smul]
    exact congrArg (fun w : Total => w.1 i) h
  exact smul_left_injective ℂ (v.2 i) h'

instance : T2Space Base :=
  (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_proj).2 <| by
    have h : {q : Total × Total | proj q.1 = proj q.2} =
        ⋃ g : Gaugeᵐᵒᵖ, {q : Total × Total | q.1 = g • q.2} := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion]
      exact Quotient.eq''.trans
        ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
    rw [h]
    exact isClosed_iUnion_of_finite fun g =>
      isClosed_eq continuous_fst ((continuous_const_smul g).comp continuous_snd)

instance : SecondCountableTopology Base :=
  isOpenQuotientMap_proj.isQuotientMap.secondCountableTopology isOpenQuotientMap_proj.isOpenMap

instance : ChartedSpace Slots Base :=
  isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph.chartedSpaceOfRightInverse
    isOpenQuotientMap_proj.surjective.hasRightInverse.choose_spec

theorem exists_deck (v w : Total) (h : proj v = proj w) :
    ∃ φ : Total → Total, ContMDiffAt 𝓘(ℝ, Slots) 𝓘(ℝ, Slots) ∞ φ v ∧ φ v = w ∧
      ∀ᶠ z in nhds v, proj (φ z) = proj z := by
  obtain ⟨k, hk⟩ := isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h.symm
  exact ⟨(k • ·), (contMDiff_act k) v, hk,
    .of_forall fun z => isQuotientCoveringMap_proj.map_smul k⟩

instance : IsManifold 𝓘(ℝ, Slots) ∞ Base :=
  IsLocalHomeomorph.isManifold_of_chartedSpaceOfRightInverse
    isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
    isOpenQuotientMap_proj.surjective.hasRightInverse.choose_spec rfl exists_deck

theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph 𝓘(ℝ, Slots) 𝓘(ℝ, Slots) ∞ proj :=
  IsLocalHomeomorph.isLocalDiffeomorph_of_chartedSpaceOfRightInverse
    isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
    isOpenQuotientMap_proj.surjective.hasRightInverse.choose_spec rfl exists_deck

/-- The bundle over the orbits. -/
abbrev bundle : PrincipalBundle.{0} Gauge Base :=
  PrincipalBundle.ofCovering
    { TotalSpace := Total
      proj := proj
      isQuotientCoveringMap := isQuotientCoveringMap_proj }

instance : ChartedSpace Slots bundle.E := inferInstanceAs (ChartedSpace Slots Total)

instance : IsManifold 𝓘(ℝ, Slots) ∞ bundle.E := inferInstanceAs (IsManifold 𝓘(ℝ, Slots) ∞ Total)

theorem isSmooth : bundle.IsSmooth 𝓘(ℝ, Slots) (𝓡 0) 𝓘(ℝ, Slots) :=
  PrincipalBundle.isSmooth_of_isLocalDiffeomorph isLocalDiffeomorph_proj
    fun g => contMDiff_act (op g)

theorem isConnection : bundle.IsConnection (𝓡 0) 𝓘(ℝ, Slots) isSmooth 0 where
  contMDiff := contMDiff_of_subsingleton
  equivariant _ _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  vertical _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _


/-- The monomial of degree `n`. -/
def mono (n : ℕ) : Slot := ⟨fun x => ((x : ℝ) : ℂ) ^ n, by fun_prop⟩

/-- Monomials of distinct degrees are independent. -/
theorem sum_smul_mono_ne_zero {ι : Type*} (T : Finset ι) {n : ι → ℕ} (hn : Injective n)
    {c : ι → ℂ} {b : ι} (hb : b ∈ T) (hc : c b ≠ 0) : ∑ j ∈ T, c j • mono (n j) ≠ 0 := by
  intro h
  set P : Polynomial ℂ := ∑ j ∈ T, Polynomial.monomial (n j) (c j) with hP
  have hcoeff : P.coeff (n b) = c b := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      rw [Polynomial.coeff_monomial, if_neg (hn.ne hj)]
    · exact fun h => absurd hb h
  have hzero : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono ?_
      ((Icc_infinite (zero_lt_one' ℝ)).image Complex.ofReal_injective.injOn))
    rintro _ ⟨x, hx, rfl⟩
    have h' := ContinuousMap.congr_fun h ⟨x, hx⟩
    simp [mono] at h'
    simp [hP, Polynomial.eval_finsetSum, h']
  exact hc (by rw [← hcoeff, hzero, Polynomial.coeff_zero])

/-- The reversal of the interval. -/
def rev : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- A vector reversed. -/
def flip : Slot →L[ℂ] Slot :=
  ⟨{ toFun := fun f => f.comp rev
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }, ContinuousMap.continuous_precomp rev⟩

theorem flip_flip (f : Slot) : flip (flip f) = f :=
  ContinuousMap.ext fun x => congrArg f (unitInterval.symm_symm x)

/-- A function vanishing exactly on the right half of the interval. -/
def leftWeight : Slot := ⟨fun x => ((max 0 (1 / 2 - (x : ℝ)) : ℝ) : ℂ), by fun_prop⟩

/-- The left third stretched over the interval. -/
def leftMap : C(I, I) := ⟨fun x => projIcc 0 1 zero_le_one (3 * (x : ℝ)), by fun_prop⟩

/-- A vector pushed to the left half of the interval. -/
def left : Slot →L[ℂ] Slot :=
  ⟨{ toFun := fun f => leftWeight * f.comp leftMap
     map_add' := fun f g => by rw [← mul_add]; rfl
     map_smul' := fun c f => by rw [RingHom.id_apply, ← mul_smul_comm]; rfl },
    continuous_const.mul (ContinuousMap.continuous_precomp _)⟩

theorem left_apply (f : Slot) (x : I) :
    left f x = ((max 0 (1 / 2 - (x : ℝ)) : ℝ) : ℂ) * f (projIcc 0 1 zero_le_one (3 * (x : ℝ))) :=
  rfl

theorem left_apply_of_le (f : Slot) {x : I} (hx : 1 / 2 ≤ (x : ℝ)) : left f x = 0 := by
  rw [left_apply, max_eq_left (by linarith), Complex.ofReal_zero, zero_mul]

theorem eq_zero_of_left_eq_zero {f : Slot} (h : left f = 0) : f = 0 := by
  ext y
  have h' := ContinuousMap.congr_fun h ⟨(y : ℝ) / 3, by linarith [y.2.1], by linarith [y.2.2]⟩
  rw [left_apply, ContinuousMap.zero_apply, mul_eq_zero] at h'
  rcases h' with h' | h'
  · rw [Complex.ofReal_eq_zero, max_eq_right (by linarith [y.2.2])] at h'
    linarith [y.2.2]
  · rw [ContinuousMap.zero_apply, ← h', show 3 * ((y : ℝ) / 3) = y by ring, projIcc_val]

/-- A vector and its push to the left are positively independent. -/
theorem eq_zero_of_add_left_eq_zero {f : Slot} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≠ 0) (h : a • f + b • left f = 0) : f = 0 := by
  have key : ∀ x : I, (a : ℂ) * f x + (b : ℂ) * left f x = 0 := fun x => by
    simpa [Complex.real_smul] using ContinuousMap.congr_fun h x
  rcases eq_or_lt_of_le ha with rfl | ha'
  · refine eq_zero_of_left_eq_zero (ContinuousMap.ext fun x => ?_)
    have := key x
    simp only [Complex.ofReal_zero, zero_mul, zero_add, mul_eq_zero, Complex.ofReal_eq_zero] at this
    exact this.resolve_left (by simpa using hab)
  have hbig : ∀ x : I, 1 / 2 ≤ (x : ℝ) → f x = 0 := fun x hx => by
    have := key x
    rw [left_apply_of_le f hx, mul_zero, add_zero, mul_eq_zero] at this
    exact this.resolve_left (Complex.ofReal_ne_zero.2 ha'.ne')
  have hstep : ∀ k : ℕ, ∀ x : I, 1 / 2 ≤ 3 ^ k * (x : ℝ) → f x = 0 := by
    intro k
    induction k with
    | zero => exact fun x hx => hbig x (by simpa using hx)
    | succ k ih =>
      intro x hx
      by_cases h2 : 1 / 2 ≤ (x : ℝ)
      · exact hbig x h2
      have hy : f (projIcc 0 1 zero_le_one (3 * (x : ℝ))) = 0 := by
        by_cases h3 : 3 * (x : ℝ) ≤ 1
        · rw [projIcc_of_mem _ ⟨by linarith [x.2.1], h3⟩]
          exact ih _ (by rw [pow_succ] at hx; linarith)
        · rw [projIcc_of_right_le _ (by linarith)]
          exact hbig _ (by norm_num)
      have := key x
      rw [left_apply, hy, mul_zero, mul_zero, add_zero, mul_eq_zero] at this
      exact this.resolve_left (Complex.ofReal_ne_zero.2 ha'.ne')
  ext x
  rw [ContinuousMap.zero_apply]
  rcases eq_or_lt_of_le x.2.1 with h0 | h0
  · have hx0 : x = 0 := Subtype.ext h0.symm
    have := key x
    rw [left_apply, hx0] at this
    simp only [Icc.coe_zero, mul_zero, projIcc_left, Icc.mk_zero, sub_zero] at this
    rw [← mul_assoc, ← add_mul, mul_eq_zero, max_eq_right (by norm_num), ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_eq_zero] at this
    rw [hx0]
    exact this.resolve_left (by linarith)
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (2 * (x : ℝ))) (show (1 : ℝ) < 3 by norm_num)
    refine hstep k x ?_
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith

/-- A vector pushed to the right half of the interval. -/
def right : Slot →L[ℂ] Slot := flip.comp (left.comp flip)

theorem right_apply_of_le (f : Slot) {x : I} (hx : (x : ℝ) ≤ 1 / 2) : right f x = 0 := by
  show left (flip f) (unitInterval.symm x) = 0
  refine left_apply_of_le _ ?_
  rw [unitInterval.coe_symm_eq]
  linarith

theorem eq_zero_of_add_right_eq_zero {f : Slot} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≠ 0) (h : a • f + b • right f = 0) : f = 0 := by
  have h' : a • flip f + b • left (flip f) = 0 := by
    have := congrArg flip h
    rwa [map_add, map_zero, flip.map_smul_of_tower, flip.map_smul_of_tower,
      show flip (right f) = left (flip f) from flip_flip _] at this
  rw [← flip_flip f, eq_zero_of_add_left_eq_zero ha hb hab h', map_zero]

theorem add_eq_zero_of_left_right {f g : Slot} {a b : ℝ} (h : a • left f + b • right g = 0) :
    a • left f = 0 ∧ b • right g = 0 := by
  have ha : a • left f = 0 := by
    ext x
    by_cases hx : 1 / 2 ≤ (x : ℝ)
    · simp [left_apply_of_le f hx]
    · simpa [right_apply_of_le g (le_of_not_ge hx)] using ContinuousMap.congr_fun h x
  exact ⟨ha, by rwa [ha, zero_add] at h⟩

/-- The `k`-th step of a path. -/
def step (k : ℝ) (t : ℝ) : ℝ := Real.smoothTransition (3 * t - k)

theorem step_mem (k t : ℝ) : 0 ≤ step k t ∧ 0 ≤ 1 - step k t :=
  ⟨Real.smoothTransition.nonneg _, sub_nonneg.2 (Real.smoothTransition.le_one _)⟩

/-- The path between two vectors. -/
def join (t : ℝ) (f g : Slot) : Slot :=
  (1 - step 0 t) • f + (step 0 t * (1 - step 1 t)) • left f +
    ((step 1 t * (1 - step 2 t)) • right g + step 2 t • g)

theorem join_apply (t : ℝ) (f g : Slot) (x : I) :
    join t f g x = ((1 - step 0 t : ℝ) : ℂ) * f x + ((step 0 t * (1 - step 1 t) : ℝ) : ℂ) * left f x +
      (((step 1 t * (1 - step 2 t) : ℝ) : ℂ) * right g x + (step 2 t : ℂ) * g x) := by
  simp [join, Complex.real_smul]

theorem join_zero (f g : Slot) : join 0 f g = f := by
  ext x
  simp [join_apply, step, Real.smoothTransition.zero_of_nonpos]

theorem join_one (f g : Slot) : join 1 f g = g := by
  ext x
  simp [join_apply, step, Real.smoothTransition.one_of_one_le, show (3 : ℝ) - 1 = 2 by norm_num,
    show (3 : ℝ) - 2 = 1 by norm_num]

theorem join_smul (t : ℝ) (f g : Slot) (c : ℂ) : join t (c • f) (c • g) = c • join t f g := by
  ext x
  simp only [join_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem join_ne_zero (t : ℝ) {f g : Slot} (hf : f ≠ 0) (hg : g ≠ 0) : join t f g ≠ 0 := by
  intro h
  have hx := fun x => ContinuousMap.congr_fun h x
  simp only [join_apply, ContinuousMap.zero_apply] at hx
  rcases le_or_gt t (1 / 3) with h1 | h1
  · have e1 : step 1 t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have e2 : step 2 t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    refine hf (eq_zero_of_add_left_eq_zero (step_mem 0 t).2 (step_mem 0 t).1 (by norm_num)
      (ContinuousMap.ext fun x => ?_))
    simpa [e1, e2, Complex.real_smul] using hx x
  have e0 : step 0 t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rcases le_or_gt t (2 / 3) with h2 | h2
  · have e2 : step 2 t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    obtain ⟨ha, hb⟩ := add_eq_zero_of_left_right (f := f) (g := g) (a := 1 - step 1 t) (b := step 1 t)
      (ContinuousMap.ext fun x => by simpa [e0, e2, Complex.real_smul] using hx x)
    have hcases : ∀ {r : ℝ} {v : Slot}, r • v = 0 → r = 0 ∨ v = 0 := fun {r v} e =>
      or_iff_not_imp_left.2 fun hr => ContinuousMap.ext fun x => by
        simpa [Complex.real_smul, hr] using ContinuousMap.congr_fun e x
    rcases hcases ha with ha | ha
    · rcases hcases hb with hb | hb
      · linarith
      · refine hg (eq_zero_of_add_right_eq_zero (a := 0) (b := 1) le_rfl zero_le_one (by norm_num)
          (ContinuousMap.ext fun x => ?_))
        simp [hb]
    · exact hf (eq_zero_of_left_eq_zero ha)
  have e1 : step 1 t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine hg (eq_zero_of_add_right_eq_zero (step_mem 2 t).1 (step_mem 2 t).2 (by norm_num)
    (ContinuousMap.ext fun x => ?_))
  simpa [e0, e1, Complex.real_smul, add_comm] using hx x

section Maps

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} Gauge X} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]

/-- Every smooth bundle of the group over a finite-dimensional manifold maps to the model: on the
`j`-th chart of a countable atlas of trivialisations it goes to the `j`-th monomial. -/
theorem exists_map [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X]
    (hQ : Q.IsSmooth IX (𝓡 0) IQ) :
    ∃ F : Q.E → bundle.E, ContMDiff IQ 𝓘(ℝ, Slots) ∞ F ∧
      ∀ (g : Gauge) q, F (op g • q) = op g • F q := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) IX
  choose e hb he hec _ using hQ.exists_trivialization
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun b => (e b).open_baseSet.mem_nhds (hb b)
  have : Countable s := hs.to_subtype
  obtain ⟨n, hn⟩ := exists_injective_nat s
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IX isClosed_univ
    (fun b : s => (e b).baseSet) (fun b => (e b).open_baseSet) fun x hx => by
      rw [← hcov] at hx
      obtain ⟨b, hbs, hxb⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨b, hbs⟩, hxb⟩
  let f : Q.E → Slots := fun q i =>
    ∑ᶠ b : s, ρ b (Q.proj q) • (weight (e b q).2 i • mono (n b))
  have hf : ContMDiff IQ 𝓘(ℝ, Slots) ∞ f := by
    refine contMDiff_pi_space.2 fun i => contMDiff_finsum (fun b q => ?_)
      ((ρ.locallyFinite.preimage_continuous hQ.contMDiff_proj.continuous).subset fun b q h e =>
        h ((congrArg (· • _) e).trans (zero_smul ℝ (_ : Slot))))
    by_cases hq : Q.proj q ∈ (e b).baseSet
    · have hsrc : q ∈ (e b).source := (e b).mem_source.2 hq
      have h2 : ContMDiffAt IQ (𝓡 0) ∞ (fun q => (e b q).2) q :=
        contMDiff_snd.contMDiffAt.comp q
          (((hec b) q hsrc).contMDiffAt ((e b).open_source.mem_nhds hsrc))
      have h3 : ContMDiff (𝓡 0) 𝓘(ℝ, Slot) ∞ fun g : Gauge => weight g i • mono (n b) :=
        contMDiff_of_discreteTopology
      exact (((ρ b).contMDiff.comp hQ.contMDiff_proj).contMDiffAt).smul (h3.contMDiffAt.comp q h2)
    · refine (contMDiffAt_const (c := (0 : Slot))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport (ρ b)).isOpen_compl.preimage
        hQ.contMDiff_proj.continuous).mem_nhds fun h => hq (hρ b h)] with q' hq'
      exact (congrArg (· • _) (image_eq_zero_of_notMem_tsupport hq')).trans (zero_smul ℝ (_ : Slot))
  have hne : ∀ q i, f q i ≠ 0 := fun q i => by
    have hfin : {b | ρ b (Q.proj q) ≠ 0}.Finite := ρ.locallyFinite.point_finite (Q.proj q)
    obtain ⟨b, hb⟩ : ∃ b, ρ b (Q.proj q) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      simpa [hc] using ρ.sum_eq_one (mem_univ (Q.proj q))
    show ∑ᶠ b : s, _ ≠ (0 : Slot)
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun j hj => hfin.mem_toFinset.2
      fun e => hj ((congrArg (· • _) e).trans (zero_smul ℝ (_ : Slot)))]
    simp_rw [← smul_assoc]
    refine sum_smul_mono_ne_zero _ hn (hfin.mem_toFinset.2 hb) ?_
    exact smul_ne_zero hb (weight_ne_zero _ _)
  refine ⟨fun q => ⟨f q, hne q⟩, (ContMDiff.subtypeVal_comp_iff total _).1 hf,
    fun g q => Subtype.ext (funext fun i => ?_)⟩
  show ∑ᶠ b : s, _ = weight g i • ∑ᶠ b : s, _
  rw [smul_finsum' _ ((ρ.locallyFinite.point_finite (Q.proj q)).subset fun b h e =>
    h ((congrArg (· • _) e).trans (zero_smul ℝ (_ : Slot))))]
  refine finsum_congr fun b => ?_
  rw [Q.proj_smul]
  by_cases hq : ρ b (Q.proj q) = 0
  · ext x
    simp [hq]
  · rw [he b q ((e b).mem_source.2 (hρ b (subset_closure hq))) g, weight_mul,
      mul_comm, mul_smul, smul_comm]

omit [IsManifold IX ∞ X] [IsManifold IQ ∞ Q.E] in
/-- Two smooth maps to the model are joined by a smooth family of maps to it. -/
theorem exists_path {F₀ F₁ : Q.E → bundle.E} (h₀ : ContMDiff IQ 𝓘(ℝ, Slots) ∞ F₀)
    (h₁ : ContMDiff IQ 𝓘(ℝ, Slots) ∞ F₁) (g₀ : ∀ (g : Gauge) q, F₀ (op g • q) = op g • F₀ q)
    (g₁ : ∀ (g : Gauge) q, F₁ (op g • q) = op g • F₁ q) :
    ∃ K : ℝ × Q.E → bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, Slots) ∞ K ∧
      (∀ (g : Gauge) t q, K (t, op g • q) = op g • K (t, q)) ∧
        (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q := by
  refine ⟨fun z => ⟨fun i => join z.1 ((F₀ z.2).1 i) ((F₁ z.2).1 i),
    fun i => join_ne_zero z.1 ((F₀ z.2).2 i) ((F₁ z.2).2 i)⟩, ?_,
    fun g t q => Subtype.ext (funext fun i => ?_), fun q => Subtype.ext (funext fun i => ?_),
    fun q => Subtype.ext (funext fun i => ?_)⟩
  · refine (ContMDiff.subtypeVal_comp_iff total _).1 (contMDiff_pi_space.2 fun i => ?_)
    have hv : ∀ {F : Q.E → bundle.E}, ContMDiff IQ 𝓘(ℝ, Slots) ∞ F →
        ContMDiff (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, Slot) ∞ fun z : ℝ × Q.E => (F z.2).1 i := fun hF =>
      ((contDiff_apply ℝ Slot i).contMDiff.comp (contMDiff_subtype_val.comp hF)).comp contMDiff_snd
    have hs : ∀ k : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod IQ) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × Q.E => step k z.1 :=
      fun k => ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff).comp contMDiff_fst
    have hl : ∀ L : Slot →L[ℂ] Slot, ContMDiff 𝓘(ℝ, Slot) 𝓘(ℝ, Slot) ∞ L :=
      fun L => (L.restrictScalars ℝ).contDiff.contMDiff
    exact (((contMDiff_const.sub (hs 0)).smul (hv h₀)).add
      (((hs 0).mul (contMDiff_const.sub (hs 1))).smul ((hl left).comp (hv h₀)))).add
      ((((hs 1).mul (contMDiff_const.sub (hs 2))).smul ((hl right).comp (hv h₁))).add
        ((hs 2).smul (hv h₁)))
  · show join t ((F₀ (op g • q)).1 i) ((F₁ (op g • q)).1 i) = weight g i • _
    rw [g₀, g₁]
    exact join_smul t _ _ _
  · exact join_zero _ _
  · exact join_one _ _

end Maps

end ChernSimons.FiniteLevel
