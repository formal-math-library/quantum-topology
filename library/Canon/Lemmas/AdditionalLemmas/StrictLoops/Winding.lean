import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Path

/-!
# Running along a loop several times

For a loop `γ` and an integer `n` the loop `s ↦ γ(ns)` runs `n` times along `γ`. On double loops the
sum of the numbers becomes the concatenation of loops in the other variable.

## Main definitions

* `AdditionalLemmas.StrictLoops.unroll γ x`: the point of the loop `γ` at the real time `x`.
* `AdditionalLemmas.StrictLoops.wind n γ`: the loop `s ↦ γ(ns)`.

## Main results

* `AdditionalLemmas.StrictLoops.wind_wind`: the numbers multiply.
* `AdditionalLemmas.StrictLoops.homotopic_windAdd`: the numbers add, up to homotopy.
-/

noncomputable section

open scoped unitInterval Topology
open Topology Set

namespace AdditionalLemmas.StrictLoops

variable {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z] {w : W} {z : Z}

/-- The point of a loop at a real time, the loop being repeated. -/
def unroll (γ : Path w w) (x : ℝ) : W :=
  γ.extend (Int.fract x)

theorem continuous_unroll {T : Type*} [TopologicalSpace T] {γ : T → Path w w} {x : T → ℝ}
    (hγ : Continuous γ) (hx : Continuous x) : Continuous fun t => unroll (γ t) (x t) := by
  refine ContinuousOn.comp_fract (f := fun t x => (γ t).extend x) ?_ hx fun t => ?_
  · exact (Continuous.pathExtend (γ := fun q : T × ℝ => γ q.1)
      (Path.continuous_uncurry_iff.2 (hγ.comp continuous_fst)) continuous_snd).continuousOn
  · rw [Path.extend_zero, Path.extend_one]

theorem unroll_intCast (γ : Path w w) (n : ℤ) : unroll γ n = w := by
  rw [unroll, Int.fract_intCast, Path.extend_zero]

theorem unroll_zero (γ : Path w w) : unroll γ 0 = w := by
  simpa using unroll_intCast γ 0

theorem unroll_add_intCast (γ : Path w w) (x : ℝ) (n : ℤ) : unroll γ (x + n) = unroll γ x := by
  rw [unroll, Int.fract_add_intCast, unroll]

theorem unroll_coe (γ : Path w w) (s : I) : unroll γ s = γ s := by
  rcases s.2.2.lt_or_eq with h | h
  · rw [unroll, Int.fract_eq_self.2 ⟨s.2.1, h⟩]
    exact γ.extend_apply s.2
  · have hs : s = 1 := Subtype.ext h
    rw [hs, γ.target]
    simpa using unroll_intCast γ 1

theorem unroll_refl (x : ℝ) : unroll (Path.refl w) x = w := by
  rw [unroll, Path.refl_extend]
  rfl

/-- The loop `s ↦ γ(ns)`. -/
def wind (n : ℤ) (γ : Path w w) : Path w w where
  toFun s := unroll γ (n * s)
  continuous_toFun := continuous_unroll continuous_const (by fun_prop)
  source' := by simpa using unroll_zero γ
  target' := by simpa using unroll_intCast γ n

theorem wind_apply (n : ℤ) (γ : Path w w) (s : I) : wind n γ s = unroll γ (n * s) :=
  rfl

theorem continuous_wind {T : Type*} [TopologicalSpace T] {n : T → ℤ} {γ : T → Path w w}
    (hn : Continuous n) (hγ : Continuous γ) : Continuous fun t => wind (n t) (γ t) := by
  refine Path.continuous_uncurry_iff.1 ?_
  have h : Continuous fun t : T => (n t : ℝ) :=
    (continuous_of_discreteTopology : Continuous fun m : ℤ => (m : ℝ)).comp hn
  exact continuous_unroll (hγ.comp continuous_fst) (by fun_prop)

theorem wind_one (γ : Path w w) : wind 1 γ = γ :=
  Path.ext (funext fun s => by rw [wind_apply, Int.cast_one, one_mul, unroll_coe])

theorem wind_zero (γ : Path w w) : wind 0 γ = Path.refl w :=
  Path.ext (funext fun s => by rw [wind_apply, Int.cast_zero, zero_mul, unroll_zero]; rfl)

theorem wind_refl (n : ℤ) : wind n (Path.refl w) = Path.refl w :=
  Path.ext (funext fun s => unroll_refl (n * s))

theorem unroll_wind (n : ℤ) (γ : Path w w) (x : ℝ) : unroll (wind n γ) x = unroll γ (n * x) := by
  have h : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [unroll, Path.extend_apply _ h, wind_apply]
  have e : (n : ℝ) * x = n * Int.fract x + (n * ⌊x⌋ : ℤ) := by
    push_cast
    rw [← mul_add, Int.fract_add_floor]
  rw [e, unroll_add_intCast]

/-- The numbers multiply. -/
theorem wind_wind (m n : ℤ) (γ : Path w w) : wind m (wind n γ) = wind (m * n) γ :=
  Path.ext (funext fun s => by
    rw [wind_apply, unroll_wind, wind_apply]
    push_cast
    ring_nf)

section Family

variable {T : Type*} [TopologicalSpace T]

/-- A family of squares with constant boundary, as a family of double loops. -/
def familyMap (K : T × I × I → Z) (hK : Continuous K)
    (hb : ∀ p t s, t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 → K (p, t, s) = z) :
    C(T, Path (Path.refl z) (Path.refl z)) :=
  let L (q : T) (t : I) : Path z z :=
    { toFun := fun s => K (q, t, s)
      continuous_toFun := by fun_prop
      source' := hb _ _ _ (by simp)
      target' := hb _ _ _ (by simp) }
  have hL : Continuous fun p : T × I => L p.1 p.2 := Path.continuous_uncurry_iff.1
    (hK.comp (by fun_prop : Continuous fun p : (T × I) × I => (p.1.1, p.1.2, p.2)))
  { toFun := fun q =>
      { toFun := L q
        continuous_toFun := hL.comp (by fun_prop : Continuous fun t : I => (q, t))
        source' := Path.ext (funext fun s => hb _ _ _ (by simp))
        target' := Path.ext (funext fun s => hb _ _ _ (by simp)) }
    continuous_toFun := Path.continuous_uncurry_iff.1 hL }

theorem familyMap_apply (K : T × I × I → Z) (hK : Continuous K)
    (hb : ∀ p t s, t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 → K (p, t, s) = z) (p : T) (t s : I) :
    familyMap K hK hb p t s = K (p, t, s) :=
  rfl

/-- A homotopy of families of squares with constant boundary is one of families of double
loops. -/
theorem homotopic_of_family {f g : C(T, Path (Path.refl z) (Path.refl z))}
    (K : (I × T) × I × I → Z) (hK : Continuous K)
    (hb : ∀ p t s, t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 → K (p, t, s) = z)
    (h0 : ∀ p t s, K ((0, p), t, s) = f p t s) (h1 : ∀ p t s, K ((1, p), t, s) = g p t s) :
    f.Homotopic g :=
  ⟨{ toContinuousMap := familyMap K hK hb
     map_zero_left := fun p => Path.ext (funext fun t => Path.ext (funext fun s => h0 p t s))
     map_one_left := fun p => Path.ext (funext fun t => Path.ext (funext fun s => h1 p t s)) }⟩

end Family

/-- The square of a loop of loops, at real times. -/
def square (e : W → Path z z) (γ : Path w w) (x t : ℝ) : Z :=
  (e (unroll γ x)).extend t

section Square

variable {e : W → Path z z} (he : Continuous e) (hw : e w = Path.refl z)

include he in
theorem continuous_square {T : Type*} [TopologicalSpace T] {γ : T → Path w w} {x t : T → ℝ}
    (hγ : Continuous γ) (hx : Continuous x) (ht : Continuous t) :
    Continuous fun q => square e (γ q) (x q) (t q) :=
  Continuous.pathExtend (γ := fun q => e (unroll (γ q) (x q)))
    (Path.continuous_uncurry_iff.2 (he.comp (continuous_unroll hγ hx))) ht

include hw in
theorem square_intCast (γ : Path w w) (n : ℤ) (t : ℝ) : square e γ n t = z := by
  rw [square, unroll_intCast, hw, Path.refl_extend]
  rfl

theorem square_of_nonpos (γ : Path w w) (x : ℝ) {t : ℝ} (ht : t ≤ 0) : square e γ x t = z :=
  Path.extend_of_le_zero _ ht

theorem square_of_one_le (γ : Path w w) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) : square e γ x t = z :=
  Path.extend_of_one_le _ ht

theorem square_add_intCast (γ : Path w w) (x : ℝ) (n : ℤ) (t : ℝ) :
    square e γ (x + n) t = square e γ x t := by
  rw [square, unroll_add_intCast, square]

theorem square_wind (n : ℤ) (γ : Path w w) (s t : I) :
    e (wind n γ s) t = square e γ (n * s) t := by
  rw [square, wind_apply]
  exact ((e _).extend_apply t.2).symm

end Square

variable (e : C(W, Path z z)) (hw : e w = Path.refl z)

/-- A loop of loops, read as a double loop in the other order. -/
def flipLoop : C(Path w w, Path (Path.refl z) (Path.refl z)) :=
  familyMap (fun p => e (p.1 p.2.2) p.2.1)
    (Path.continuous_uncurry_iff.2 e.continuous |>.comp
      ((continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp continuous_snd)))
    (by
      rintro γ t s (rfl | rfl | rfl | rfl)
      · exact Path.source _
      · exact Path.target _
      · simp [hw]
      · simp [hw])

theorem flipLoop_apply (γ : Path w w) (t s : I) : flipLoop e hw γ t s = e (γ s) t :=
  rfl

theorem flipLoop_wind (n : ℤ) (γ : Path w w) (t s : I) :
    flipLoop e hw (wind n γ) t s = square e γ (n * s) t :=
  square_wind n γ s t

/-- The numbers add, up to a homotopy that depends continuously on the loop. -/
theorem homotopic_windAdd {T : Type*} [TopologicalSpace T] (m n : C(T, ℤ)) (γ : C(T, Path w w)) :
    ContinuousMap.Homotopic
      ((flipLoop e hw).comp ⟨fun q => wind (m q + n q) (γ q),
        continuous_wind (m.continuous.add n.continuous) γ.continuous⟩)
      ⟨fun q => (flipLoop e hw (wind (m q) (γ q))).trans (flipLoop e hw (wind (n q) (γ q))),
        ((flipLoop e hw).continuous.comp
          (continuous_wind m.continuous γ.continuous)).path_trans
          ((flipLoop e hw).continuous.comp (continuous_wind n.continuous γ.continuous))⟩ := by
  have hm : Continuous fun q : T => (m q : ℝ) :=
    (continuous_of_discreteTopology : Continuous fun m : ℤ => (m : ℝ)).comp m.continuous
  have hn : Continuous fun q : T => (n q : ℝ) :=
    (continuous_of_discreteTopology : Continuous fun m : ℤ => (m : ℝ)).comp n.continuous
  have hγ := γ.continuous
  have hz (γ : Path w w) {x : ℝ} (k : ℤ) (hx : x = k) (t : ℝ) : square e γ x t = z :=
    hx ▸ square_intCast hw γ k t
  -- first the sum of the numbers becomes a concatenation in the variable `s`
  let K₁ : (I × T) × I × I → Z := fun p => square e (γ p.1.2)
    ((1 - (p.1.1 : ℝ)) * ((m p.1.2 + n p.1.2) * p.2.2) +
      p.1.1 * (m p.1.2 * min (2 * (p.2.2 : ℝ)) 1 + n p.1.2 * max (2 * (p.2.2 : ℝ) - 1) 0)) p.2.1
  have hK₁ : Continuous K₁ := continuous_square e.continuous (by fun_prop) (by fun_prop)
    (by fun_prop)
  have hb₁ : ∀ p t s, t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 → K₁ (p, t, s) = z := by
    rintro p t s (rfl | rfl | rfl | rfl)
    · exact square_of_nonpos _ _ le_rfl
    · exact square_of_one_le _ _ le_rfl
    · exact hz _ 0 (by simp) _
    · exact hz _ (m p.2 + n p.2) (by norm_num; ring) _
  -- then the two halves are moved apart in the variable `t`
  let K₂ : (I × T) × I × I → Z := fun p => if (p.2.2 : ℝ) ≤ 1 / 2 then
      square e (γ p.1.2) (m p.1.2 * (2 * p.2.2)) ((1 + p.1.1) * p.2.1)
    else square e (γ p.1.2) (n p.1.2 * (2 * p.2.2 - 1)) ((1 + p.1.1) * p.2.1 - p.1.1)
  have hK₂ : Continuous K₂ := by
    refine Continuous.if_le (continuous_square e.continuous (by fun_prop) (by fun_prop)
      (by fun_prop)) (continuous_square e.continuous (by fun_prop) (by fun_prop)
      (by fun_prop)) (by fun_prop) continuous_const fun p hp => ?_
    rw [hz _ (m p.1.2) (by rw [hp]; ring), hz _ 0 (by rw [hp]; norm_num)]
  have hb₂ : ∀ p t s, t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 → K₂ (p, t, s) = z := by
    rintro p t s h
    have hp := p.1.2.1
    simp only [K₂]
    split_ifs with hs
    · rcases h with (rfl | rfl | rfl | rfl)
      · exact square_of_nonpos _ _ (by simp)
      · exact square_of_one_le _ _ (by simpa using hp)
      · exact hz _ 0 (by simp) _
      · norm_num at hs
    · rcases h with (rfl | rfl | rfl | rfl)
      · exact square_of_nonpos _ _ (by simpa using hp)
      · exact square_of_one_le _ _ (by simp)
      · norm_num at hs
      · exact hz _ (n p.2) (by norm_num) _
  -- at last both halves are stretched in the variable `s`
  let K₃ : (I × T) × I × I → Z := fun p => if (p.2.1 : ℝ) ≤ 1 / 2 then
      square e (γ p.1.2) (m p.1.2 * ((1 - p.1.1) * min (2 * (p.2.2 : ℝ)) 1 + p.1.1 * p.2.2))
        (2 * p.2.1)
    else square e (γ p.1.2)
      (n p.1.2 * ((1 - p.1.1) * max (2 * (p.2.2 : ℝ) - 1) 0 + p.1.1 * p.2.2)) (2 * p.2.1 - 1)
  have hK₃ : Continuous K₃ := by
    refine Continuous.if_le (continuous_square e.continuous (by fun_prop) (by fun_prop)
      (by fun_prop)) (continuous_square e.continuous (by fun_prop) (by fun_prop)
      (by fun_prop)) (by fun_prop) continuous_const fun p hp => ?_
    rw [square_of_one_le _ _ (by rw [hp]; norm_num), square_of_nonpos _ _ (by rw [hp]; norm_num)]
  have hb₃ : ∀ p t s, t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 → K₃ (p, t, s) = z := by
    rintro p t s h
    simp only [K₃]
    split_ifs with ht
    · rcases h with (rfl | rfl | rfl | rfl)
      · exact square_of_nonpos _ _ (by simp)
      · norm_num at ht
      · exact hz _ 0 (by simp) _
      · exact hz _ (m p.2) (by norm_num) _
    · rcases h with (rfl | rfl | rfl | rfl)
      · norm_num at ht
      · exact square_of_one_le _ _ (by norm_num)
      · exact hz _ 0 (by norm_num) _
      · exact hz _ (n p.2) (by norm_num) _
  let g₁ : C(T, Path (Path.refl z) (Path.refl z)) :=
    familyMap (fun p => K₂ ((0, p.1), p.2)) (hK₂.comp (by fun_prop)) fun p => hb₂ (0, p)
  let g₂ : C(T, Path (Path.refl z) (Path.refl z)) :=
    familyMap (fun p => K₃ ((0, p.1), p.2)) (hK₃.comp (by fun_prop)) fun p => hb₃ (0, p)
  have e₁ : ContinuousMap.Homotopic _ g₁ := homotopic_of_family
    (f := (flipLoop e hw).comp ⟨fun q => wind (m q + n q) (γ q),
        continuous_wind (m.continuous.add n.continuous) γ.continuous⟩) K₁ hK₁ hb₁
    (fun p t s => by
      refine Eq.trans ?_ (square_wind (e := e) _ _ s t).symm
      simp [K₁])
    (fun p t s => by
      refine Eq.trans ?_ (familyMap_apply _ _ _ p t s).symm
      simp only [K₁, K₂]
      split_ifs with hs
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        simp
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        have := square_add_intCast (e := e) (γ p) (n p * (2 * (s : ℝ) - 1)) (m p) t
        rw [add_comm] at this
        simpa using this)
  have e₂ : g₁.Homotopic g₂ := homotopic_of_family K₂ hK₂ hb₂ (fun p t s => rfl) fun p t s => by
    refine Eq.trans ?_ (familyMap_apply _ _ _ p t s).symm
    simp only [K₂, K₃]
    split_ifs with hs ht ht
    · rw [min_eq_left (by linarith)]
      norm_num
    · rw [max_eq_right (by linarith), square_of_one_le _ _ (by norm_num; linarith),
        hz _ 0 (by simp)]
    · rw [min_eq_right (by linarith), square_of_nonpos _ _ (by norm_num; linarith),
        hz _ (m p) (by simp)]
    · rw [max_eq_left (by linarith)]
      norm_num
  refine e₁.trans (e₂.trans (homotopic_of_family K₃ hK₃ hb₃ (fun p t s => rfl) fun p t s => ?_))
  change _ = ((flipLoop e hw (wind (m p) (γ p))).trans (flipLoop e hw (wind (n p) (γ p)))) t s
  rw [Path.trans_apply]
  simp only [K₃]
  split_ifs with ht
  · rw [flipLoop_wind]
    simp
  · rw [flipLoop_wind]
    simp

end AdditionalLemmas.StrictLoops
