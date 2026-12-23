/-
Tests for hat classes that generate the plus group.
-/
import Canon.HeegaardFloer.PlusGenerator
import Canon.Lemmas.FurtherTheory.OrientationSystems.Ratio
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Canon.Models.FurtherNotions.KnotFloer.TrefoilHomology
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

/-!
# Tests for homogeneous generators of the plus group

The model has two generators `x`, `y` and one arrow from `[x, i]` to `[y, i - 1]`.  As for the
canonical structure of a fibred manifold its hat group is free of rank two and its plus group is
free of rank one.

* The class of `x` is a homogeneous generator when `x` has its own degree, and is none when no
  generator is comparable with itself.
* Zero and the class of `y`, which dies in the plus group, are no generators.
* With an arrow of either sign the classes `± x` are all the homogeneous generators, so that such a
  class is unique up to sign; a sum of `x` and a multiple of `y` has two degrees.
* A diagram of genus one of the three-sphere has two crossings joined by one disk, which contains
  the basepoint once: exactly the two classes of the first crossing are homogeneous generators for
  this pair.
* On the diagram of genus zero of the three-sphere the plus group is a tower and not cyclic: no
  class is a homogeneous generator.
* Zero is a homogeneous generator only where the plus group vanishes.
* Where the plus group is infinite cyclic, as in the source, the homogeneous generators are the
  homogeneous classes that the natural map carries to one of its two generators.
-/

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

namespace PlusGeneratorSanity

open scoped Polynomial

open private levelShift levelShift_apply lowerLevel_eq levelDifferential_single_apply
  finite_of_bddBelow levelShift_levelDifferential bddBelow_levels commute_hat_plus
  from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-- The arrow from `false` to `true` of multiplicity one. -/
def drop (a b : Bool) (n : ℤ) : ℤ :=
  if a = false ∧ b = true ∧ n = 1 then 1 else 0

/-- The level `0` of the hat flavour. -/
abbrev hat0 : Flavour.hat.levels := ⟨0, rfl⟩

/-- The level `0` of the plus flavour. -/
abbrev plus0 : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩

/-- The level above a level of the plus flavour. -/
def succLevel (i : Flavour.plus.levels) : Flavour.plus.levels :=
  ⟨(i : ℤ) + 1, show (0 : ℤ) ≤ (i : ℤ) + 1 by have : (0 : ℤ) ≤ i := i.2; omega⟩

/-- A polynomial acts on a vector killed by `U` by its constant term. -/
theorem smul_of_killed {L : Set ℤ} {v : Bool × L →₀ ℤ} (hU : lowerLevel ℤ Bool L v = 0)
    (P : ℤ[X]) : P • Module.AEval'.of (lowerLevel ℤ Bool L) v =
      Module.AEval'.of (lowerLevel ℤ Bool L) (P.coeff 0 • v) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, hp, hq, Polynomial.coeff_add, add_smul, map_add]
  | monomial n r =>
    rw [← Module.AEval.of_aeval_smul, Polynomial.aeval_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Polynomial.coeff_monomial, if_true]
      rfl
    | succ n =>
      rw [Polynomial.coeff_monomial, if_neg (by omega), zero_smul]
      refine congrArg _ ?_
      show algebraMap ℤ (Module.End ℤ _) r ((lowerLevel ℤ Bool L ^ (n + 1)) v) = 0
      rw [pow_succ]
      show algebraMap ℤ (Module.End ℤ _) r ((lowerLevel ℤ Bool L ^ n) (lowerLevel ℤ Bool L v)) = 0
      rw [hU, map_zero, map_zero]

/-- The hat differential vanishes. -/
theorem differential_hat : levelDifferential drop Flavour.hat.levels = 0 :=
  Finsupp.lhom_ext fun p r => by
    rw [levelDifferential, Finsupp.linearCombination_single]
    refine smul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun p' => ?_)
    obtain ⟨a, i, hi⟩ := p
    obtain ⟨b, j, hj⟩ := p'
    obtain rfl : i = 0 := hi
    obtain rfl : j = 0 := hj
    simp [drop]

/-- The plus differential read on the entries. -/
theorem differential_plus_apply (u : Bool × Flavour.plus.levels →₀ ℤ)
    (q : Bool × Flavour.plus.levels) :
    levelDifferential drop Flavour.plus.levels u q =
      if q.1 = true then u (false, succLevel q.2) else 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single p r =>
    classical
    obtain ⟨a, i⟩ := p
    rw [levelDifferential, Finsupp.linearCombination_single]
    rcases em (a = false ∧ 1 ≤ (i : ℤ)) with ⟨rfl, hi⟩ | h
    · rw [finsum_eq_single _ (true, (⟨(i : ℤ) - 1, show (0 : ℤ) ≤ (i : ℤ) - 1 by omega⟩ :
        Flavour.plus.levels)) fun p' hp' => ?_]
      · obtain ⟨b, j⟩ := q
        cases b <;> simp [drop, Finsupp.single_apply, succLevel, Subtype.ext_iff]
        congr 1
        rw [eq_iff_iff]
        omega
      · obtain ⟨b, j⟩ := p'
        refine Finsupp.single_eq_zero.2 (if_neg ?_)
        rintro ⟨-, hb, hn⟩
        dsimp only at hb hn
        subst hb
        exact hp' (Prod.ext rfl (Subtype.ext (show (j : ℤ) = (i : ℤ) - 1 by omega)))
    · rw [finsum_eq_zero_of_forall_eq_zero fun p' => Finsupp.single_eq_zero.2 (if_neg fun hp => h
        ⟨hp.1, by have : (0 : ℤ) ≤ p'.2 := p'.2.2; obtain ⟨-, -, hn⟩ := hp; dsimp only at hn; omega⟩)]
      obtain ⟨b, j⟩ := q
      cases b <;> simp [succLevel, Finsupp.single_apply, Subtype.ext_iff]
      intro ha hij
      exact absurd ⟨ha, by have : (0 : ℤ) ≤ j := j.2; omega⟩ h

/-- The span of the boundaries has no component at `false`. -/
theorem apply_false_of_mem_span {u : Module.AEval' (lowerLevel ℤ Bool Flavour.plus.levels)}
    (hu : u ∈ Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels) ''
      (LinearMap.range (levelDifferential drop Flavour.plus.levels) :
        Set (Bool × Flavour.plus.levels →₀ ℤ)))) (i : Flavour.plus.levels) :
    (Module.AEval'.of _).symm u (false, i) = 0 := by
  induction hu using Submodule.span_induction generalizing i with
  | mem u hu =>
    obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hu
    simp [differential_plus_apply]
  | zero => simp
  | add a b _ _ ha hb => simp [ha i, hb i]
  | smul P a _ ha =>
    obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels)).surjective a
    simp only [LinearEquiv.symm_apply_apply] at ha
    have hUv : ∀ (f : Bool × Flavour.plus.levels →₀ ℤ) (j : Flavour.plus.levels),
        lowerLevel ℤ Bool Flavour.plus.levels f (false, j) = f (false, succLevel j) := by
      intro f j
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [hf, hg]
      | single p r =>
        classical
        obtain ⟨b, k⟩ := p
        rw [lowerLevel, Finsupp.linearCombination_single]
        have hj : (0 : ℤ) ≤ j := j.2
        by_cases hk : (k : ℤ) - 1 ∈ Flavour.plus.levels
        · simp [hk, succLevel, Finsupp.single_apply, Subtype.ext_iff]
          congr 1
          rw [eq_iff_iff]
          exact and_congr_right fun _ => by omega
        · simp [hk, succLevel, Finsupp.single_apply, Subtype.ext_iff]
          intro _ h
          exact absurd (show (0 : ℤ) ≤ (k : ℤ) - 1 by omega) hk
    rw [← Module.AEval.of_aeval_smul]
    show (Module.AEval'.of _).symm (Module.AEval'.of _
      (Polynomial.aeval (lowerLevel ℤ Bool Flavour.plus.levels) P v)) (false, i) = 0
    rw [LinearEquiv.symm_apply_apply]
    induction P using Polynomial.induction_on' generalizing i with
    | add p q hp hq => simp [hp, hq]
    | monomial n r =>
      have hn : ∀ n (j : Flavour.plus.levels),
          (lowerLevel ℤ Bool Flavour.plus.levels ^ n) v (false, j) = 0 := by
        intro n
        induction n with
        | zero => exact ha
        | succ n ih =>
          intro j
          rw [pow_succ']
          exact (hUv _ j).trans (ih _)
      simp [Polynomial.aeval_monomial, hn]

/-- The hat class of a generator. -/
def hatClass (a : Bool) : levelHomology drop Flavour.hat.levels :=
  Submodule.Quotient.mk ⟨Module.AEval'.of _ (Finsupp.single (a, hat0) 1), fun P => by
    rw [differential_hat, LinearMap.zero_apply]⟩

/-- The hat cycle of a class is unique. -/
theorem cycle_unique {a b : ↥(stableCycles (lowerLevel ℤ Bool Flavour.hat.levels)
    (levelDifferential drop Flavour.hat.levels))}
    (h : (Submodule.Quotient.mk a : levelHomology drop Flavour.hat.levels) =
      Submodule.Quotient.mk b) : a = b := by
  have h' : ((a - b : ↥(stableCycles _ _)) : Module.AEval' (lowerLevel ℤ Bool Flavour.hat.levels)) ∈
      Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ Bool Flavour.hat.levels) ''
        (LinearMap.range (levelDifferential drop Flavour.hat.levels) :
          Set (Bool × Flavour.hat.levels →₀ ℤ))) := by
    have h0 := (Submodule.Quotient.eq _).1 h
    exact h0
  have hb : Module.AEval'.of (lowerLevel ℤ Bool Flavour.hat.levels) ''
      (LinearMap.range (levelDifferential drop Flavour.hat.levels) :
        Set (Bool × Flavour.hat.levels →₀ ℤ)) = {0} := by simp [differential_hat]
  rw [hb, Submodule.span_zero_singleton, Submodule.mem_bot, Submodule.coe_sub, sub_eq_zero] at h'
  exact Subtype.ext h'

/-- A class of multiplicity `n` joins one degree exactly when its index is `2 n`: index `4` at
multiplicity `2` does, index `6` and index `2` at multiplicity `2` do not. -/
theorem sameDegree_values :
    IsHomogeneousGenerator.sameDegree (fun (_ : Unit) n => n = 2) (fun _ i => i = 4) ∧
      ¬ IsHomogeneousGenerator.sameDegree (fun (_ : Unit) n => n = 2) (fun _ i => i = 6) ∧
      ¬ IsHomogeneousGenerator.sameDegree (fun (_ : Unit) n => n = 2) (fun _ i => i = 2) := by
  refine ⟨⟨(), 2, rfl, by norm_num⟩, ?_, ?_⟩ <;> rintro ⟨-, n, rfl, h⟩ <;> norm_num at h

/-- Example: the class of `x` is a generator for the relation of having one degree. -/
theorem model_x : IsHomogeneousGenerator.model drop Eq (hatClass false) := by
  classical
  let e : Bool × Flavour.plus.levels →₀ ℤ := Finsupp.single (false, plus0) 1
  have he : lowerLevel ℤ Bool Flavour.plus.levels e = 0 := by
    rw [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_neg]
    show ¬ (0 : ℤ) ≤ 0 - 1
    omega
  have hd : levelDifferential drop Flavour.plus.levels e = 0 := Finsupp.ext fun q => by
    rw [differential_plus_apply]
    have : (0 : ℤ) ≤ q.2 := q.2.2
    simp [e, succLevel, Finsupp.single_apply, Subtype.ext_iff]
    omega
  have hw : Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels) e ∈
      stableCycles _ (levelDifferential drop Flavour.plus.levels) := fun P => by
    rw [smul_of_killed he, LinearEquiv.symm_apply_apply, map_smul, hd, smul_zero]
  refine ⟨_, ⟨_, hw⟩, rfl, ?_, ?_, fun g => ?_⟩
  · simp [IsHomogeneousGenerator.inclusion, e]
  · intro p hp p' hp'
    simp at hp hp'
    rw [hp, hp']
  · obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels)).surjective u
    have hv : levelDifferential drop Flavour.plus.levels v = 0 := by simpa using hu 1
    refine ⟨v (false, plus0), ((Submodule.Quotient.mk_smul _ _ _).symm.trans
      ((Submodule.Quotient.eq _).2 ?_))⟩
    let q : Bool × Flavour.plus.levels →₀ ℤ := Finsupp.linearCombination ℤ
      (fun p : Bool × Flavour.plus.levels =>
        if p.1 = true then Finsupp.single (false, succLevel p.2) (1 : ℤ) else 0) v
    have hq' : ∀ (f : Bool × Flavour.plus.levels →₀ ℤ) (j : Flavour.plus.levels),
        Finsupp.linearCombination ℤ (fun p : Bool × Flavour.plus.levels =>
          if p.1 = true then Finsupp.single (false, succLevel p.2) (1 : ℤ) else 0) f
            (false, succLevel j) = f (true, j) := fun f j => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [hf, hg]
      | single p r =>
        obtain ⟨b, k⟩ := p
        cases b <;> simp [Finsupp.single_apply, succLevel, Subtype.ext_iff]
    have hq : ∀ j : Flavour.plus.levels, q (false, succLevel j) = v (true, j) := hq' v
    refine Submodule.subset_span ⟨-levelDifferential drop Flavour.plus.levels q,
      ⟨-q, map_neg _ _⟩, ?_⟩
    show Module.AEval'.of _ _ =
      Polynomial.C (v (false, plus0)) • Module.AEval'.of _ e - Module.AEval'.of _ v
    rw [smul_of_killed he, Polynomial.coeff_C_zero, ← map_sub]
    refine congrArg _ (Finsupp.ext fun p => ?_)
    obtain ⟨b, j⟩ := p
    rw [Finsupp.neg_apply, differential_plus_apply, Finsupp.sub_apply, Finsupp.smul_apply]
    cases b
    · by_cases hj : j = plus0
      · subst hj; simp [e]
      · have hj' : 1 ≤ (j : ℤ) := by
          have : (0 : ℤ) ≤ j := j.2
          have : (j : ℤ) ≠ 0 := fun h => hj (Subtype.ext h)
          omega
        let j' : Flavour.plus.levels := ⟨(j : ℤ) - 1, show (0 : ℤ) ≤ (j : ℤ) - 1 by omega⟩
        have h0 := DFunLike.congr_fun hv (true, j')
        rw [differential_plus_apply, if_pos rfl] at h0
        have hjj : succLevel j' = j := Subtype.ext (by simp [succLevel, j'])
        rw [hjj] at h0
        simp [e, h0, Ne.symm hj]
    · simp [e, hq]

/-- Non-examples: zero and the class of `y` are no generators, and neither is that of `x` when no
generator has a degree in common with itself. -/
theorem not_model :
    ¬ IsHomogeneousGenerator.model drop Eq (0 : levelHomology drop Flavour.hat.levels) ∧
      ¬ IsHomogeneousGenerator.model drop Eq (hatClass true) ∧
      ¬ IsHomogeneousGenerator.model drop (fun _ _ => False) (hatClass false) := by
  classical
  have key : ∀ h : levelHomology drop Flavour.hat.levels,
      IsHomogeneousGenerator.model drop Eq h → ∀ v, h = Submodule.Quotient.mk v →
        (Module.AEval'.of _).symm (v : Module.AEval' (lowerLevel ℤ Bool Flavour.hat.levels))
          (false, hat0) ≠ 0 := by
    rintro h ⟨v, ⟨w, hw'⟩, rfl, hw, -, hgen⟩ v' hv' h0
    obtain rfl := cycle_unique hv'
    obtain ⟨_, ⟨u, hu⟩, -, -, -, -⟩ := model_x
    let e : Bool × Flavour.plus.levels →₀ ℤ := Finsupp.single (false, plus0) 1
    have he : lowerLevel ℤ Bool Flavour.plus.levels e = 0 := by
      rw [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_neg]
      show ¬ (0 : ℤ) ≤ 0 - 1
      omega
    have hd : levelDifferential drop Flavour.plus.levels e = 0 := Finsupp.ext fun q => by
      rw [differential_plus_apply]
      have : (0 : ℤ) ≤ q.2 := q.2.2
      simp [e, succLevel, Finsupp.single_apply, Subtype.ext_iff]
      omega
    obtain ⟨k, hk⟩ := hgen (Submodule.Quotient.mk ⟨Module.AEval'.of _ e, fun P => by
      rw [smul_of_killed he, LinearEquiv.symm_apply_apply, map_smul, hd, smul_zero]⟩)
    have hm := (Submodule.Quotient.eq _).1 ((Submodule.Quotient.mk_smul _ _ _).trans hk)
    have hf := apply_false_of_mem_span hm plus0
    obtain ⟨z, rfl⟩ := (Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels)).surjective w
    simp only [LinearEquiv.symm_apply_apply] at hw
    have hz : z (false, plus0) = 0 := by
      rw [hw, IsHomogeneousGenerator.inclusion]
      exact (Finsupp.mapDomain_apply (f := fun p : Bool × Flavour.hat.levels => (p.1, plus0))
        (fun p p' hp => Prod.ext (Prod.ext_iff.1 hp).1
          (Subtype.ext (show (p.2 : ℤ) = p'.2 from p.2.2.trans p'.2.2.symm))) _ (false, hat0)).trans
        h0
    change (Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels)).symm
      (Polynomial.C k • Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels) z -
        Module.AEval'.of (lowerLevel ℤ Bool Flavour.plus.levels) e) (false, plus0) = 0 at hf
    rw [← Module.AEval.of_aeval_smul, Polynomial.aeval_C, map_sub] at hf
    simp [e, hz] at hf
  refine ⟨fun h => key 0 h 0 rfl (by simp), fun h => key _ h _ rfl (by simp), ?_⟩
  rintro ⟨v, w, hv, -, hr, -⟩
  obtain rfl := cycle_unique hv
  exact hr (false, hat0) (by simp) (false, hat0) (by simp)

section OneArrow

open FloerAnalysis.FlavourLevels PolynomialHomology

variable {G : Type*} {x y : G} {ε : ℤˣ} {c : G → G → ℤ → ℤ} {r : G → G → Prop}

/-- Without differential the hat classes are the chains. -/
theorem exists_addEquiv_cycleClass {R : Type*} [CommRing R] {B : Type*}
    {U δ : Module.End R (B →₀ R)} (h : Commute U δ) (hδ : δ = 0) : ∃ κ : (B →₀ R) ≃+ polynomialHomology U δ,
      ∀ v hv, κ v = cycleClass h v hv := by
  have hv : ∀ v, δ v = 0 := fun v => by rw [hδ, LinearMap.zero_apply]
  let f : (B →₀ R) →+ polynomialHomology U δ := AddMonoidHom.mk' (fun v => cycleClass h v (hv v))
    fun v w => congrArg Submodule.Quotient.mk (Subtype.ext (map_add (Module.AEval'.of U) v w))
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v h0 => ?_, fun g => ?_⟩,
    fun v _ => rfl⟩
  · obtain ⟨u, hu⟩ := (cycleClass_eq_zero h (hv := hv v)).1 h0
    exact hu.symm.trans (hv u)
  · obtain ⟨v, _, e⟩ := exists_cycleClass_eq h g
    exact ⟨v, e⟩

/-- Two cycles with one class differ by a boundary. -/
theorem sub_mem_range_of_cycleClass_eq {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {U δ : Module.End R M} (h : Commute U δ) {v w : M} {hv : δ v = 0} {hw : δ w = 0}
    (e : cycleClass h v hv = cycleClass h w hw) : v - w ∈ LinearMap.range δ := by
  have h1 := (Submodule.Quotient.eq _).1 e
  rw [← mem_span_range h, map_sub]
  exact h1

/-- Two generators with one arrow between them, of multiplicity one: exactly the class of the first
generator and its negative are homogeneous and go to a generator of the plus group. -/
theorem exists_model_iff (hxy : x ≠ y) (hG : ∀ u, u = x ∨ u = y) (hc : c x y 1 = ε)
    (hc0 : ∀ u v n, c u v n ≠ 0 → u = x ∧ v = y ∧ n = 1) (hr : ∀ u v, r u v ↔ u = v) :
    ∃ κ : (G × Flavour.hat.levels →₀ ℤ) ≃+ levelHomology c Flavour.hat.levels,
      ∀ v, IsHomogeneousGenerator.model c r (κ v) ↔
        v = Finsupp.single (x, hat0) 1 ∨ v = -Finsupp.single (x, hat0) 1 := by
  classical
  have : Finite G := Finite.of_surjective (fun b : Bool => if b then x else y) fun u =>
    (hG u).elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
  have hneg : ∀ u v n, n < 0 → c u v n = 0 := fun u v n hn => by
    by_contra h
    have := (hc0 u v n h).2.2
    omega
  obtain ⟨hH, hP⟩ := commute_hat_plus (c := c) hneg
  have hδ : levelDifferential c Flavour.hat.levels = 0 := Finsupp.lhom_ext fun p s => by
    rw [levelDifferential, Finsupp.linearCombination_single, finsum_eq_zero_of_forall_eq_zero,
      smul_zero, LinearMap.zero_apply]
    intro q
    have hp : (p.2 : ℤ) = 0 := p.2.2
    have hq : (q.2 : ℤ) = 0 := q.2.2
    rw [Finsupp.single_eq_zero]
    by_contra h
    have := (hc0 _ _ _ h).2.2
    omega
  have hap : ∀ (u : G × Flavour.plus.levels →₀ ℤ) (g : G) (k : Flavour.plus.levels),
      levelDifferential c Flavour.plus.levels u (g, k) =
        if g = y then u (x, succLevel k) * ε else 0 := fun u g k => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp [add_mul]
    | single p s =>
      obtain ⟨u, i⟩ := p
      rw [levelDifferential_single_apply
        fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.2 x y i]
      by_cases h : u = x ∧ g = y ∧ (i : ℤ) - k = 1
      · obtain ⟨rfl, rfl, h⟩ := h
        rw [if_pos rfl, h, hc, show i = succLevel k from Subtype.ext (by simp [succLevel]; omega),
          Finsupp.single_eq_same]
      · have h0 : c u g ((i : ℤ) - k) = 0 := by
          by_contra h'
          exact h (hc0 _ _ _ h')
        rw [h0, mul_zero]
        split_ifs with hg
        · rw [Finsupp.single_eq_of_ne, zero_mul]
          rintro h'
          rw [Prod.mk.injEq] at h'
          exact h ⟨h'.1.symm, hg, by rw [← h'.2]; simp [succLevel]⟩
        · rfl
  obtain ⟨κ, hκ⟩ := exists_addEquiv_cycleClass hH hδ
  have hinc : ∀ v : G × Flavour.hat.levels →₀ ℤ, ∀ g k,
      IsHomogeneousGenerator.inclusion v (g, k) = if k = plus0 then v (g, hat0) else 0 :=
    fun v g k => by
      have hinj : Function.Injective fun p : G × Flavour.hat.levels => (p.1, plus0) :=
        fun p q h => Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (p.2.2.trans q.2.2.symm))
      split_ifs with h
      · subst h
        exact Finsupp.mapDomain_apply hinj v (g, hat0)
      · refine Finsupp.mapDomain_of_notMem_range v _ ?_
        rintro ⟨p, hp⟩
        exact h (Prod.ext_iff.1 hp).2.symm
  have hcyc : ∀ v, levelDifferential c Flavour.plus.levels
      (IsHomogeneousGenerator.inclusion v) = 0 := fun v => Finsupp.ext fun q => by
      have h0 : succLevel q.2 ≠ plus0 := fun h => by
        have h1 : (q.2 : ℤ) + 1 = 0 := congrArg Subtype.val h
        have h2 : (0 : ℤ) ≤ q.2 := q.2.2
        omega
      rw [← Prod.mk.eta (p := q), hap, hinc, if_neg h0, zero_mul, ite_self, Finsupp.zero_apply]
  -- the classes of the plus group
  have hran : ∀ f : G × Flavour.plus.levels →₀ ℤ, f ∈ LinearMap.range
      (levelDifferential c Flavour.plus.levels) ↔ ∀ k, f (x, k) = 0 := fun f => by
    refine ⟨?_, fun hf => ?_⟩
    · rintro ⟨u, rfl⟩ k
      rw [hap, if_neg hxy]
    · let q : (G × Flavour.plus.levels →₀ ℤ) → G × Flavour.plus.levels →₀ ℤ := fun f =>
        Finsupp.linearCombination ℤ (fun p : G × Flavour.plus.levels =>
          if p.1 = y then Finsupp.single (x, succLevel p.2) (ε : ℤ) else 0) f
      have hq : ∀ f k, q f (x, succLevel k) = f (y, k) * ε := fun f k => by
        induction f using Finsupp.induction_linear with
        | zero => simp [q]
        | add a b ha hb =>
          rw [show q (a + b) = q a + q b from map_add _ a b, Finsupp.add_apply, ha, hb,
            Finsupp.add_apply, add_mul]
        | single p s =>
          simp only [q, Finsupp.linearCombination_single]
          obtain ⟨g, i⟩ := p
          split_ifs with h
          · obtain rfl : g = y := h
            rcases eq_or_ne i k with rfl | hk
            · simp
            · have hk' : succLevel i ≠ succLevel k := fun h => hk (Subtype.ext
                (add_right_cancel (congrArg Subtype.val h)))
              simp [hk.symm, hk'.symm]
          · simp [Ne.symm h]
      refine ⟨q f, Finsupp.ext fun p => ?_⟩
      rw [← Prod.mk.eta (p := p), hap]
      split_ifs with h
      · rw [hq, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one, h]
      · rw [(hG p.1).resolve_right h, hf]
  have hgen : ∀ v : G × Flavour.hat.levels →₀ ℤ,
      (∀ g : levelHomology c Flavour.plus.levels, ∃ k : ℤ, Polynomial.C k •
        cycleClass hP (IsHomogeneousGenerator.inclusion v) (hcyc v) = g) ↔
          IsUnit (v (x, hat0)) := by
    intro v
    have hsmul : ∀ (k : ℤ) u hu hku, (Polynomial.C k : ℤ[X]) • cycleClass hP u hu =
        cycleClass hP (k • u) hku := fun k u hu hku =>
      congrArg Submodule.Quotient.mk (Subtype.ext
        ((Module.AEval.C_smul _ k _).trans (map_smul (Module.AEval'.of _) k u).symm))
    have hker : ∀ u : G × Flavour.plus.levels →₀ ℤ,
        levelDifferential c Flavour.plus.levels u = 0 → ∀ k, k ≠ plus0 → u (x, k) = 0 := by
      intro u hu k hk
      have h0 : (0 : ℤ) ≤ k := k.2
      have h1 : (k : ℤ) ≠ 0 := fun h => hk (Subtype.ext h)
      have h2 := DFunLike.congr_fun hu (y, (⟨(k : ℤ) - 1, show (0 : ℤ) ≤ (k : ℤ) - 1 by omega⟩ :
        Flavour.plus.levels))
      rw [hap, if_pos rfl, Finsupp.zero_apply] at h2
      have h3 : u (x, k) * ε = 0 := by
        convert h2 using 4
        exact Subtype.ext (by simp [succLevel])
      exact (mul_eq_zero.1 h3).resolve_right ε.ne_zero
    have hv0 : ∀ (k : ℤ), levelDifferential c Flavour.plus.levels
        (k • IsHomogeneousGenerator.inclusion v) = 0 := fun k => by rw [map_smul, hcyc, smul_zero]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h (cycleClass hP (IsHomogeneousGenerator.inclusion
        (Finsupp.single (x, hat0) 1)) (hcyc _))
      rw [hsmul k _ _ (hv0 k)] at hk
      have h1 := (hran _).1 (sub_mem_range_of_cycleClass_eq hP hk) plus0
      rw [Finsupp.sub_apply, Finsupp.smul_apply, hinc, hinc, if_pos rfl, if_pos rfl,
        Finsupp.single_eq_same, sub_eq_zero] at h1
      exact IsUnit.of_mul_eq_one k ((mul_comm _ _).trans h1)
    · intro h g
      obtain ⟨t, ht⟩ := h
      obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq hP g
      refine ⟨u (x, plus0) * t, (hsmul _ _ _ (hv0 _)).trans (cycleClass_eq hP ((hran _).2
        fun k => ?_))⟩
      rw [Finsupp.sub_apply, Finsupp.smul_apply, hinc, smul_eq_mul]
      by_cases hk : k = plus0
      · rw [if_pos hk, ← ht, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          mul_one, hk, sub_self]
      · rw [if_neg hk, hker u hu k hk, mul_zero, sub_zero]
  have h0 : ∀ v, levelDifferential c Flavour.hat.levels v = 0 := fun v => by
    rw [hδ, LinearMap.zero_apply]
  refine ⟨κ, fun v => ⟨?_, fun h => ⟨⟨_, (mem_stableCycles hH).2 (h0 v)⟩,
    ⟨_, (mem_stableCycles hP).2 (hcyc v)⟩, (hκ v (h0 v)).symm, ?_, ?_, (hgen v).2 ?_⟩⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hv, hw, hhom, hg⟩
    obtain ⟨a, rfl⟩ := (Module.AEval'.of _).surjective a
    obtain ⟨b, rfl⟩ := (Module.AEval'.of _).surjective b
    simp only [LinearEquiv.symm_apply_apply] at hw hhom
    obtain ⟨u, hu⟩ := sub_mem_range_of_cycleClass_eq hH (hv := h0 a) (hv.trans (hκ v (h0 v)))
    obtain rfl : a = v := sub_eq_zero.1 (hu.symm.trans (h0 u))
    subst hw
    have h1 := (hgen a).1 hg
    have h2 : a (y, hat0) = 0 := by
      by_contra h2
      exact hxy ((hr x y).1 (hhom (x, hat0) (Finsupp.mem_support_iff.2 h1.ne_zero) (y, hat0)
        (Finsupp.mem_support_iff.2 h2)))
    have h3 : a = Finsupp.single (x, hat0) (a (x, hat0)) := Finsupp.ext fun p => by
      obtain ⟨g, i, rfl⟩ := p
      rcases hG g with rfl | rfl
      · rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (by simp [hxy.symm]), h2]
    rcases Int.isUnit_iff.1 h1 with h | h <;> rw [h] at h3
    · exact Or.inl h3
    · exact Or.inr (by rw [h3, Finsupp.single_neg])
  · simp
  · simp only [LinearEquiv.symm_apply_apply]
    rcases h with rfl | rfl <;> intro p hp q hq <;> rw [hr] <;> simp at hp hq <;> rw [hp, hq]
  · rcases h with rfl | rfl <;> simp

end OneArrow

section Diagram

open scoped Manifold
open Set FloerAnalysis FurtherTheory.TrefoilDiagram FurtherNotions.KnotFloer

/-- Example and values on a diagram: among the three crossings of a diagram of genus one of the
three-sphere two, `x` and `y`, are joined by one disk, which runs from `x` to `y` and contains the
basepoint once.  For this pair the hat group is free on `x` and `y`, and exactly `x` and `-x` are
homogeneous and go to a generator: such a class is unique up to sign. -/
theorem exists_isHomogeneousGenerator_iff :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (or : D.Orientations)
      (J : D.StructurePath) (x y : D.Generator), x ≠ y ∧
      (∀ u ∈ ({x, y} : Set D.Generator), ∀ v ∈ ({x, y} : Set D.Generator),
        ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (u : D.SymProduct) v) (n : ℤ),
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            D.basepoint φ n ∧
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ n) ∧
      ∃ κ : (({x, y} : Set D.Generator) × Flavour.hat.levels →₀ ℤ) ≃+
          D.integralHomology or J Flavour.hat {x, y},
        ∀ v, D.IsHomogeneousGenerator or J {x, y} (κ v) ↔
          v = Finsupp.single (⟨x, mem_insert x _⟩, hat0) 1 ∨
            v = -Finsupp.single (⟨x, mem_insert x _⟩, hat0) 1 := by
  classical
  obtain ⟨or⟩ := analyticDiagram.nonempty_orientations
  obtain ⟨ε, hε⟩ := exists_signedCount_waves (AnalyticBridge.data analyticDiagram Nat.one_pos)
    (fun _ h => h) or
  have hne : (gen 1 : analyticDiagram.Generator) ≠ gen 0 := fun h =>
    absurd (gen_bijective.1 h) (by decide)
  have hcl : ∀ i j : Fin 3, Nonempty (WhitneyClass (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen i).1 (gen j).1) := fun i j => by
    obtain ⟨β⟩ := exists_class_from_middle i
    obtain ⟨γ⟩ := exists_class_from_middle j
    obtain ⟨β', -⟩ := FurtherTheory.OrientationSystems.exists_inverse (D := analyticDiagram)
      (x := gen 1) (y := gen i) Nat.one_pos β
    exact ⟨juxtapose β' γ⟩
  refine ⟨analyticDiagram, or, wavePath, gen 1, gen 0, hne, ?_, ?_⟩
  · have key : ∀ i ∈ ({1, 0} : Set (Fin 3)), ∀ j ∈ ({1, 0} : Set (Fin 3)),
        ∃ (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
          (gen i).1 (gen j).1) (n : ℤ),
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
            wPoint φ n ∧
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
            (range ∘ upperCurve) φ n := by
      intro i hi j hj
      obtain ⟨φ⟩ := hcl i j
      refine ⟨φ, _, (multiplicity_wPoint_iff φ _).2 rfl, (isMaslovIndex_iff φ _).2 ?_⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [height]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact key 1 (Or.inl rfl) 1 (Or.inl rfl)
    · exact key 1 (Or.inl rfl) 0 (Or.inr rfl)
    · exact key 0 (Or.inr rfl) 1 (Or.inl rfl)
    · exact key 0 (Or.inr rfl) 0 (Or.inr rfl)
  · have hcount : ∀ (i j : Fin 3) (n : ℤ) (φ : WhitneyClass (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen i).1 (gen j).1),
        integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) wPoint φ n ↔
          height i - height j = 1 ∧ n = (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i :=
      fun i j n φ => and_congr
        ⟨fun h => ((isMaslovIndex_iff φ 1).1 ((h 1).2 rfl)).symm,
          fun h μ => h ▸ isMaslovIndex_iff φ μ⟩
        ⟨fun h => (multiplicity_wPoint_iff φ n).1 ((h n).2 rfl),
          fun h k => h ▸ multiplicity_wPoint_iff φ k⟩
    have hval : ∀ (i j : Fin 3) (n : ℤ), 0 ≤ n → integralHomology.count SymmetricProductSpace.mk
        (range ∘ lowerCurve) (range ∘ upperCurve) wPoint wavePath (gen i).1 (gen j).1
        (fun φ O => CoherentOrientation.diskSign or (x := gen i) (y := gen j) wavePath φ O) n =
        if height i - height j = 1 ∧ n = (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i then (ε j : ℤ)
          else 0 := fun i j n hn => by
      refine (if_neg hn.not_gt).trans ((hε i j (fun φ => integralHomology.IsCounted
        SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) wPoint φ n)
        fun φ h => ((hcount i j n φ).1 h).1).trans (if_congr ?_ rfl rfl))
      exact ⟨fun ⟨φ, h⟩ => (hcount i j n φ).1 h, fun h => (hcl i j).elim fun φ =>
        ⟨φ, (hcount i j n φ).2 h⟩⟩
    let G : Set analyticDiagram.Generator := {gen 1, gen 0}
    let c : G → G → ℤ → ℤ := fun x y => integralHomology.count SymmetricProductSpace.mk
      (range ∘ lowerCurve) (range ∘ upperCurve) wPoint wavePath x.1.1 y.1.1
      fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) wavePath φ O
    have hG : ∀ u : G, u = ⟨gen 1, mem_insert _ _⟩ ∨ u = ⟨gen 0, mem_insert_of_mem _ rfl⟩ :=
      fun u => (mem_insert_iff.1 u.2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    refine exists_model_iff (c := c) (ε := ε 0) (x := ⟨gen 1, mem_insert _ _⟩)
      (y := ⟨gen 0, mem_insert_of_mem _ rfl⟩) (fun h => hne (congrArg Subtype.val h)) hG
      ((hval 1 0 1 zero_le_one).trans (if_pos (by simp [height]))) (fun u v n h => ?_)
      fun u v => ⟨?_, ?_⟩
    · have hn : 0 ≤ n := not_lt.1 fun hn => h (if_pos hn)
      rcases hG u with rfl | rfl <;> rcases hG v with rfl | rfl
      · exact absurd ((hval 1 1 n hn).trans (if_neg (by simp [height]))) h
      · refine ⟨rfl, rfl, ?_⟩
        by_contra hn1
        exact h ((hval 1 0 n hn).trans (if_neg (by simpa [height] using hn1)))
      · exact absurd ((hval 0 1 n hn).trans (if_neg (by simp [height]))) h
      · exact absurd ((hval 0 0 n hn).trans (if_neg (by simp [height]))) h
    · have key : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → ∀ (φ : WhitneyClass (torus (range ∘ lowerCurve))
          (torus (range ∘ upperCurve)) (gen i).1 (gen j).1) (n : ℤ),
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
            wPoint φ n → HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
            (range ∘ upperCurve) φ (2 * n) → i = j := fun i j hi hj φ n h1 h2 => by
        have h3 := (multiplicity_wPoint_iff φ n).1 h1
        have h4 := (isMaslovIndex_iff φ _).1 h2
        fin_cases i <;> fin_cases j <;> simp [height] at hi hj h3 h4 ⊢ <;> omega
      rintro ⟨φ, n, h1, h2⟩
      rcases hG u with rfl | rfl <;> rcases hG v with rfl | rfl
      · rfl
      · exact absurd (key 1 0 (by decide) (by decide) φ n h1 h2) (by decide)
      · exact absurd (key 0 1 (by decide) (by decide) φ n h1 h2) (by decide)
      · rfl
    · rintro rfl
      have key : ∀ i : Fin 3, ∃ (φ : WhitneyClass (torus (range ∘ lowerCurve))
          (torus (range ∘ upperCurve)) (gen i).1 (gen i).1) (n : ℤ),
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
            wPoint φ n ∧ HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
            (range ∘ upperCurve) φ (2 * n) := fun i => (hcl i i).elim fun φ =>
        ⟨φ, 0, (multiplicity_wPoint_iff φ 0).2 (sub_self _).symm,
          (isMaslovIndex_iff φ _).2 (by rw [sub_self, mul_zero])⟩
      rcases hG u with rfl | rfl
      exacts [key 1, key 0]

end Diagram

section Degenerate

open scoped Manifold ContDiff
open Set FloerAnalysis.FlavourLevels PolynomialHomology

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- The inclusion of the level zero is a chain map. -/
theorem inclusion_differential {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    (hneg : ∀ u v n, n < 0 → c u v n = 0) (v : G × Flavour.hat.levels →₀ ℤ) :
    IsHomogeneousGenerator.inclusion (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.plus.levels (IsHomogeneousGenerator.inclusion v) := by
  have he : ∀ v : G × Flavour.hat.levels →₀ ℤ, IsHomogeneousGenerator.inclusion v =
      levelShift ℤ G 0 Flavour.hat.levels Flavour.plus.levels v := fun v => by
    refine LinearMap.congr_fun (f := Finsupp.lmapDomain ℤ ℤ fun p : G × Flavour.hat.levels =>
      (p.1, plus0)) (Finsupp.lhom_ext fun p s => ?_) v
    have hp : (p.2 : ℤ) = 0 := p.2.2
    have h0 : (p.2 : ℤ) + 0 ∈ Flavour.plus.levels := by
      rw [hp]; exact le_refl (0 : ℤ)
    rw [levelShift, Finsupp.linearCombination_single, dif_pos h0, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact congrArg (fun k => Finsupp.single (p.1, k) s) (Subtype.ext (by simp [hp]))
  rw [he, he]
  refine levelShift_levelDifferential
    (fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.1 x y i)
    (fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.2 x y i) hneg 0 (fun i hi k hk => ?_) v
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  simp only [mH, mP] at hi hk ⊢
  omega

/-- Degenerate case: zero is a homogeneous generator only where the plus group vanishes, which is
never so for the canonical structure of a fibred manifold. -/
theorem subsingleton_of_isHomogeneousGenerator_zero {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} [Finite G] (h : D.IsHomogeneousGenerator or J G 0) :
    Subsingleton (D.integralHomology or J Flavour.plus G) := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, h0, hi, -, hg⟩ := h
  have hneg : ∀ (u v : G) (n : ℤ), n < 0 → integralHomology.count SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J u.1.1 v.1.1
      (fun φ O => CoherentOrientation.diskSign or J φ O) n = 0 := fun u v n hn => if_pos hn
  obtain ⟨hH, hP⟩ := commute_hat_plus hneg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hi
  obtain ⟨u, rfl⟩ := (cycleClass_eq_zero hH (hv := (mem_stableCycles hH).1 hv)).1 h0
  have hw0 := (cycleClass_eq_zero hP (hv := (mem_stableCycles hP).1 hw)).2
    ⟨_, (inclusion_differential hneg u).symm.trans hi.symm⟩
  refine subsingleton_of_forall_eq 0 fun g => ?_
  obtain ⟨k, rfl⟩ := hg g
  have hz : ∀ a : D.integralHomology or J Flavour.plus G, a = 0 → (Polynomial.C k : ℤ[X]) • a = 0 :=
    fun a ha => by rw [ha, smul_zero]
  exact hz _ hw0

/-- With one generator and no arrow the plus group is a tower and not cyclic. -/
theorem not_model_of_unique {G : Type*} [Unique G] {c : G → G → ℤ → ℤ} (hc : ∀ x y n, c x y n = 0)
    {r : G → G → Prop} (h : levelHomology c Flavour.hat.levels) :
    ¬ IsHomogeneousGenerator.model c r h := by
  rintro ⟨v, w, -, -, -, hg⟩
  obtain ⟨Φ, hC, -⟩ := FlavourValues.exists_addEquiv (L := Flavour.plus.levels) hc
  obtain ⟨k, hk⟩ := hg (Φ.symm (Finsupp.single plus0 1))
  obtain ⟨l, hl⟩ := hg (Φ.symm (Finsupp.single (succLevel plus0) 1))
  have h1 := (hC k _).symm.trans ((congrArg Φ hk).trans (Φ.apply_symm_apply _))
  have h2 := (hC l _).symm.trans ((congrArg Φ hl).trans (Φ.apply_symm_apply _))
  have hne : succLevel plus0 ≠ plus0 := fun h => by simpa [succLevel] using congrArg Subtype.val h
  have h3 := DFunLike.congr_fun h1 plus0
  have h4 := DFunLike.congr_fun h1 (succLevel plus0)
  have h5 := DFunLike.congr_fun h2 (succLevel plus0)
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h3 h5
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hne] at h4
  rcases mul_eq_zero.1 h4 with h | h
  · rw [h, zero_mul] at h3
    exact zero_ne_one h3
  · rw [h, mul_zero] at h5
    exact zero_ne_one h5

/-- Non-example: the plus group of the diagram of genus zero of the three-sphere is a tower, and
no hat class goes to a generator of it. -/
theorem not_isHomogeneousGenerator_sphere (or : SphereDiagram.analyticDiagram.Orientations)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (h : SphereDiagram.analyticDiagram.integralHomology or J Flavour.hat univ) :
    ¬ SphereDiagram.analyticDiagram.IsHomogeneousGenerator or J univ h := by
  have hS : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let _ : Unique ↥(univ : Set SphereDiagram.analyticDiagram.Generator) :=
    { default := ⟨⟨SymmetricProductSpace.mk fun k => k.elim0,
        ⟨fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩,
        fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩, trivial⟩
      uniq := fun _ => Subtype.ext (Subtype.ext (hS.elim _ _)) }
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
    rintro S _ _ _ _ _ rfl a b u v φ h
    have := SphereDiagram.subsingleton_symmetricProduct S
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h)
  refine not_model_of_unique (G := ↥(univ : Set SphereDiagram.analyticDiagram.Generator))
    (fun x y n => ?_) h
  unfold integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      key SphereDiagram.analyticDiagram.Surface _ rfl _ _ _ _ φ ((h.1 1).2 rfl)

end Degenerate

section InfiniteCyclic

open scoped Manifold ContDiff
open Set FloerAnalysis.FlavourLevels PolynomialHomology

variable {G : Type*} {c : G → G → ℤ → ℤ}

/-- Any two generators of some cycle of the hat class `h` are in relation. -/
def IsHomogeneous (r : G → G → Prop) (h : levelHomology c Flavour.hat.levels) : Prop :=
  ∃ (v : G × Flavour.hat.levels →₀ ℤ) (hv : Module.AEval'.of _ v ∈ stableCycles
      (lowerLevel ℤ G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels)),
    Submodule.Quotient.mk ⟨_, hv⟩ = h ∧ ∀ x y, v (x, hat0) ≠ 0 → v (y, hat0) ≠ 0 → r x y

/-- The natural map from the hat group to the plus group: it carries the class of a cycle `v` to
the class of the cycle that is `v` at the level zero and has no other level. -/
def IsNaturalMap (π : levelHomology c Flavour.hat.levels →+ levelHomology c Flavour.plus.levels) :
    Prop :=
  ∀ (v : G × Flavour.hat.levels →₀ ℤ) (hv : Module.AEval'.of _ v ∈ stableCycles
      (lowerLevel ℤ G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels))
    (w : G × Flavour.plus.levels →₀ ℤ) (hw : Module.AEval'.of _ w ∈ stableCycles
      (lowerLevel ℤ G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels)),
    (∀ x i, w (x, i) = if i = plus0 then v (x, hat0) else 0) →
    π (Submodule.Quotient.mk ⟨_, hv⟩) = Submodule.Quotient.mk ⟨_, hw⟩

/-- The inclusion read on the entries. -/
theorem inclusion_apply (v : G × Flavour.hat.levels →₀ ℤ) (x : G) (i : Flavour.plus.levels) :
    IsHomogeneousGenerator.inclusion v (x, i) = if i = plus0 then v (x, hat0) else 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [IsHomogeneousGenerator.inclusion]
  | add a b ha hb =>
    rw [IsHomogeneousGenerator.inclusion, Finsupp.mapDomain_add, Finsupp.add_apply]
    refine (congrArg₂ (· + ·) ha hb).trans ?_
    split_ifs <;> simp
  | single p s =>
    obtain ⟨y, k, rfl⟩ := p
    rw [IsHomogeneousGenerator.inclusion, Finsupp.mapDomain_single]
    simp only [Finsupp.single_apply, Prod.mk.injEq, and_true, eq_comm (a := plus0)]
    split_ifs <;> simp_all

/-- Where the plus group is infinite cyclic the homogeneous generators are the homogeneous classes
that the natural map carries to one of the two generators. -/
theorem exists_naturalMap [Finite G] (hneg : ∀ u v n, n < 0 → c u v n = 0) (r : G → G → Prop) :
    ∃ π : levelHomology c Flavour.hat.levels →+ levelHomology c Flavour.plus.levels,
      IsNaturalMap π ∧ ∀ (e : levelHomology c Flavour.plus.levels ≃+ ℤ) h,
        IsHomogeneousGenerator.model c r h ↔ IsHomogeneous r h ∧ (e (π h) = 1 ∨ e (π h) = -1) := by
  obtain ⟨hH, hP⟩ := commute_hat_plus hneg
  have hcyc : ∀ v, levelDifferential c Flavour.hat.levels v = 0 →
      levelDifferential c Flavour.plus.levels (IsHomogeneousGenerator.inclusion v) = 0 :=
    fun v hv => by
      rw [← inclusion_differential hneg, hv]
      exact Finsupp.mapDomain_zero
  obtain ⟨π, hπ⟩ := FloerAnalysis.PolynomialHomology.exists_map hH hP
    (Finsupp.lmapDomain ℤ ℤ fun p : G × Flavour.hat.levels => (p.1, plus0)) hcyc
    (fun v => ⟨_, (inclusion_differential hneg v).symm⟩) fun v _ => ⟨0, by
      rw [map_zero, eq_comm, sub_eq_zero, lowerLevel_eq, lowerLevel_eq]
      refine Finsupp.ext fun ⟨x, k⟩ => (inclusion_apply _ _ _).trans ?_
      have hk : (0 : ℤ) ≤ k := k.2
      rw [levelShift_apply, levelShift_apply,
        dif_neg (show ((hat0 : Flavour.hat.levels) : ℤ) - -1 ∉ Flavour.hat.levels from one_ne_zero),
        ite_self]
      split_ifs
      · exact ((inclusion_apply _ _ _).trans (if_neg fun h => by
          have : (k : ℤ) - -1 = 0 := congrArg Subtype.val h
          omega)).symm
      · rfl⟩
  have hnat : IsNaturalMap (c := c) π.toAddMonoidHom := fun v hv w hw h => by
    obtain rfl : w = IsHomogeneousGenerator.inclusion v :=
      Finsupp.ext fun p => (h _ _).trans (inclusion_apply _ _ _).symm
    exact hπ v ((mem_stableCycles hH).1 hv)
  have hgen : ∀ (e : levelHomology c Flavour.plus.levels ≃+ ℤ) (a : levelHomology c _),
      (∀ g, ∃ k : ℤ, Polynomial.C k • a = g) ↔ e a = 1 ∨ e a = -1 := fun e a => by
    have hC : ∀ k : ℤ, e (Polynomial.C k • a) = k * e a := fun k => by
      rw [eq_intCast Polynomial.C k, Int.cast_smul_eq_zsmul, map_zsmul, smul_eq_mul]
    refine ⟨fun h => ?_, fun h g => ⟨e g * e a, e.injective ?_⟩⟩
    · obtain ⟨k, hk⟩ := h (e.symm 1)
      refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k ?_)
      rw [mul_comm, ← hC, hk, AddEquiv.apply_symm_apply]
    · rw [hC]
      rcases h with h | h <;> rw [h] <;> ring
  refine ⟨_, hnat, fun e h => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hi, hr, hg⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
    simp only [LinearEquiv.symm_apply_apply] at hi hr
    refine ⟨⟨v, hv, rfl, fun x y hx hy =>
      hr (x, hat0) (Finsupp.mem_support_iff.2 hx) (y, hat0) (Finsupp.mem_support_iff.2 hy)⟩, ?_⟩
    rw [hnat v hv w hw fun x i => by rw [hi, inclusion_apply]]
    exact (hgen e _).1 hg
  · rintro ⟨⟨v, hv, rfl, hr⟩, he⟩
    have hw := (mem_stableCycles hP).2 (hcyc v ((mem_stableCycles hH).1 hv))
    rw [hnat v hv _ hw (inclusion_apply v)] at he
    refine ⟨⟨_, hv⟩, ⟨_, hw⟩, rfl, by simp, ?_, (hgen e _).2 he⟩
    simp only [LinearEquiv.symm_apply_apply]
    rintro ⟨x, i, rfl⟩ hx ⟨y, j, rfl⟩ hy
    exact hr x y (Finsupp.mem_support_iff.1 hx) (Finsupp.mem_support_iff.1 hy)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- The notion of the source: where `HF⁺` is infinite cyclic, as for the canonical structure of a
fibred manifold, the homogeneous generators are the hat classes of one degree that the natural map
carries to one of the two generators of `HF⁺`.  Two generators have one degree when they are joined
by a class of disks of index twice its multiplicity at the basepoint. -/
theorem exists_naturalMap_isHomogeneousGenerator_iff (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) [Finite G] :
    ∃ π : D.integralHomology or J Flavour.hat G →+ D.integralHomology or J Flavour.plus G,
      IsNaturalMap π ∧ ∀ (e : D.integralHomology or J Flavour.plus G ≃+ ℤ) h,
        D.IsHomogeneousGenerator or J G h ↔
          IsHomogeneous (fun x y : G => ∃ (φ : WhitneyClass (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (x.1 : D.SymProduct) y.1) (n : ℤ),
              HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
                D.basepoint φ n ∧
              HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ
                (2 * n)) h ∧ (e (π h) = 1 ∨ e (π h) = -1) :=
  exists_naturalMap (G := G) (fun _ _ _ hn => if_pos hn) _

/-- In the setting of the source zero is no homogeneous generator. -/
theorem not_isHomogeneousGenerator_zero {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} [Finite G] (e : D.integralHomology or J Flavour.plus G ≃+ ℤ) :
    ¬ D.IsHomogeneousGenerator or J G 0 := fun h =>
  have := subsingleton_of_isHomogeneousGenerator_zero h
  zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm 1)))

end InfiniteCyclic

end PlusGeneratorSanity

end HeegaardFloer.AnalyticDiagram

end
