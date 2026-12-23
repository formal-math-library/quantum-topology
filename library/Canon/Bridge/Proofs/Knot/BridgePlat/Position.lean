import Canon.Bridge.Proofs.Knot.BridgePlat.Peaks
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Two-peaked knots drawn in slices

A knot whose height has two peaks above two troughs is turned on its side, so that the height is
the second coordinate of its shadow, and sheared a little, so that the shadow is generic and at
most one of its double points and turning points lies at each height.

## Main definitions

* `Canon.BridgePlat.IsSlicedPosition`: the shadow is ready to be cut into slices.

## Main results

* `Canon.BridgePlat.exists_isSlicedPosition`: every two-peaked knot has such a position.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.BridgePlat

/-- The component of a knot. -/
def component (K : Knot) : Fin K.1.numComponents :=
  ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩

/-- The shadow of a knot in the plane of its first two coordinates. -/
def shadowAt (K : Knot) (s : ℝ) : ℝ × ℝ :=
  (K.curve s 0, K.curve s 1)

/-- Another branch of the shadow passes through the point of the parameter. -/
def IsCrossed (K : Knot) (s : ℝ) : Prop :=
  ∃ u, (¬ ∃ k : ℤ, s = u + k) ∧ shadowAt K u = shadowAt K s

variable {K : Knot}

/-- A knot has one component. -/
theorem eq_component (i : Fin K.1.numComponents) : i = component K := by
  have h : K.1.numComponents = 1 := K.2
  exact Fin.ext (by have := i.isLt; simp only [component]; omega)

/-- The shadow of the knot as a link is its shadow. -/
theorem shadow_component (K : Knot) : K.1.shadow (component K) = shadowAt K := rfl

/-- The shadow repeats with the periods. -/
theorem shadowAt_add_int (K : Knot) (s : ℝ) (k : ℤ) : shadowAt K (s + k) = shadowAt K s :=
  K.1.shadow_add_int (component K) s k

/-- The velocity of the shadow. -/
theorem deriv_shadowAt (K : Knot) (s : ℝ) :
    deriv (shadowAt K) s =
      (deriv (fun u => K.curve u 0) s, deriv (fun u => K.curve u 1) s) :=
  ((((K.contDiff_curve_apply 0).differentiable (by simp)) s).hasDerivAt.prodMk
    (((K.contDiff_curve_apply 1).differentiable (by simp)) s).hasDerivAt).deriv

/-- Crossed parameters are the double points of the link. -/
theorem isDoublePoint_iff (i : Fin K.1.numComponents) (s : ℝ) :
    K.1.IsDoublePoint (i, s) ↔ IsCrossed K s := by
  rw [eq_component i]
  constructor
  · rintro ⟨⟨j, u⟩, -, hne, h⟩
    rw [eq_component j] at h hne
    exact ⟨u, fun hk => hne ⟨rfl, hk⟩, h⟩
  · rintro ⟨u, hne, h⟩
    refine ⟨(component K, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_, ?_⟩
    · rintro ⟨-, k, hk⟩
      exact hne ⟨k - ⌊u⌋, by
        simp only at hk
        rw [hk, ← Int.self_sub_floor]; push_cast; ring⟩
    · change shadowAt K (Int.fract u) = shadowAt K s
      rw [← h, show Int.fract u = u + ((-⌊u⌋ : ℤ) : ℝ) by
        push_cast; simp [Int.fract, sub_eq_add_neg], shadowAt_add_int]

/-- Crossed parameters repeat with the periods. -/
theorem isCrossed_add_int (s : ℝ) (k : ℤ) : IsCrossed K (s + k) ↔ IsCrossed K s := by
  rw [← isDoublePoint_iff (component K), ← isDoublePoint_iff (component K),
    K.1.isDoublePoint_iff_of_eq_add_int]

section Generic

variable (hK : K.1.IsGeneric)
include hK

/-- A bounded interval holds finitely many crossed parameters. -/
theorem finite_isCrossed (a b : ℝ) : {s ∈ Icc a b | IsCrossed K s}.Finite := by
  refine (((hK.finite_doublePoints.image Prod.snd).prod
    (finite_Icc ⌊a⌋ ⌊b⌋)).image fun x : ℝ × ℤ => x.1 + x.2).subset fun s hs => ?_
  refine ⟨(Int.fract s, ⌊s⌋), ⟨⟨(component K, Int.fract s),
    ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩, rfl⟩,
    Int.floor_mono hs.1.1, Int.floor_mono hs.1.2⟩, Int.fract_add_floor s⟩
  rw [isDoublePoint_iff, ← isCrossed_add_int _ ⌊s⌋, Int.fract_add_floor]
  exact hs.2

/-- There are countably many crossed parameters. -/
theorem countable_isCrossed : {s | IsCrossed K s}.Countable := by
  refine (countable_iUnion fun n : ℕ => (finite_isCrossed hK (-n) n).countable).mono fun s hs => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |s|
  exact mem_iUnion.2 ⟨n, abs_le.1 hn, hs⟩

/-- Two branches of the shadow cross transversally. -/
theorem planeCross_ne_zero {s u : ℝ} (hne : ¬ ∃ k : ℤ, s = u + k)
    (h : shadowAt K u = shadowAt K s) :
    Link.planeCross (deriv (shadowAt K) s) (deriv (shadowAt K) u) ≠ 0 := by
  have e : ∀ v : ℝ, Int.fract v = v + ((-⌊v⌋ : ℤ) : ℝ) := fun v => by
    push_cast; simp [Int.fract, sub_eq_add_neg]
  have := hK.transverse (component K, Int.fract s) (component K, Int.fract u)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (fun he => by
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (congrArg Prod.snd he)
      exact hne ⟨k, by linarith⟩)
    (by rw [e s, e u, K.1.shadow_add_int, K.1.shadow_add_int]; exact h.symm)
  rwa [e s, e u, K.1.deriv_shadow_add_int, K.1.deriv_shadow_add_int, shadow_component] at this

/-- No point of the shadow lies on three branches. -/
theorem no_triple {s u w : ℝ} (h : shadowAt K u = shadowAt K s) (h' : shadowAt K w = shadowAt K s) :
    (∃ k : ℤ, s = u + k) ∨ (∃ k : ℤ, s = w + k) ∨ ∃ k : ℤ, u = w + k := by
  have e : ∀ v : ℝ, K.1.shadow (component K) (Int.fract v) = shadowAt K v := fun v => by
    rw [show Int.fract v = v + ((-⌊v⌋ : ℤ) : ℝ) by push_cast; simp [Int.fract, sub_eq_add_neg],
      K.1.shadow_add_int, shadow_component]
  have hI : ∀ v : ℝ, Int.fract v ∈ Ico (0 : ℝ) 1 := fun v =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have conv : ∀ a b : ℝ, ((component K, Int.fract a) : Fin K.1.numComponents × ℝ) =
      (component K, Int.fract b) → ∃ k : ℤ, a = b + k := fun a b hab => by
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (congrArg Prod.snd hab)
    exact ⟨k, by linarith⟩
  exact (hK.double (component K, Int.fract s) (component K, Int.fract u)
    (component K, Int.fract w) (hI s) (hI u) (hI w) (by rw [e, e]; exact h.symm)
    (by rw [e, e]; exact h'.symm)).imp (conv s u) (Or.imp (conv s w) (conv u w))

end Generic

/-- The shear of the second coordinate by a multiple of the first. -/
def tilt (ε : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (fun u p => !₂[p 0, p 1 + ε * u * p 0, p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, uncurry,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp; ring)

/-- The first coordinate is kept by the tilt. -/
theorem curve_zero_tilt (K : Knot) (ε : ℝ) :
    (fun s => (K.move (tilt ε)).curve s 0) = fun s => K.curve s 0 := by
  funext s; simp [Knot.move_curve_apply, tilt, AmbientIsotopy.ofFlow]

/-- The second coordinate after the tilt. -/
theorem curve_one_tilt (K : Knot) (ε : ℝ) :
    (fun s => (K.move (tilt ε)).curve s 1) = fun s => K.curve s 1 + ε * K.curve s 0 := by
  funext s; simp [Knot.move_curve_apply, tilt, AmbientIsotopy.ofFlow]

/-- The shadow after the tilt. -/
theorem shadowAt_tilt (K : Knot) (ε s : ℝ) :
    shadowAt (K.move (tilt ε)) s =
      ((shadowAt K s).1, (shadowAt K s).2 + ε * (shadowAt K s).1) :=
  Prod.ext (congrFun (curve_zero_tilt K ε) s) (congrFun (curve_one_tilt K ε) s)

/-- The tilt makes and loses no double point. -/
theorem shadowAt_tilt_eq_iff (ε s u : ℝ) :
    shadowAt (K.move (tilt ε)) s = shadowAt (K.move (tilt ε)) u ↔
      shadowAt K s = shadowAt K u := by
  simp only [shadowAt_tilt, Prod.ext_iff]
  exact and_congr_right fun h => by rw [h, add_left_inj]

/-- The crossed parameters after the tilt are those before. -/
theorem isCrossed_tilt_iff (ε s : ℝ) : IsCrossed (K.move (tilt ε)) s ↔ IsCrossed K s :=
  exists_congr fun _ => and_congr_right fun _ => shadowAt_tilt_eq_iff ε _ _

/-- The tilt keeps general position. -/
theorem isGeneric_tilt (hK : K.1.IsGeneric) (ε : ℝ) : (K.move (tilt ε)).1.IsGeneric := by
  set K' := K.move (tilt ε)
  have hd : ∀ s, deriv (shadowAt K') s =
      ((deriv (shadowAt K) s).1, (deriv (shadowAt K) s).2 + ε * (deriv (shadowAt K) s).1) :=
    fun s => by
      simp only [deriv_shadowAt, K', curve_zero_tilt, curve_one_tilt]
      rw [deriv_fun_add (((K.contDiff_curve_apply 1).differentiable (by simp)) s)
        ((((K.contDiff_curve_apply 0).differentiable (by simp)) s).const_mul ε),
        deriv_const_mul ε (((K.contDiff_curve_apply 0).differentiable (by simp)) s)]
  have hsh : ∀ i, K'.1.shadow i = shadowAt K' := fun i => eq_component (K := K') i ▸ rfl
  have hsh₀ : ∀ i, K.1.shadow i = shadowAt K := fun i => eq_component i ▸ rfl
  refine ⟨fun i t h => ?_, fun p q r hp hq hr h h' => ?_, fun p q hp hq hne h => ?_⟩
  · rw [hsh, hd] at h
    refine hK.immersed (component K) t ?_
    rw [shadow_component]
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp only [Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    rw [h₁, mul_zero, add_zero] at h₂
    exact Prod.ext h₁ h₂
  · rw [hsh, hsh, shadowAt_tilt_eq_iff] at h h'
    exact hK.double p q r hp hq hr (((congrFun (hsh₀ p.1) p.2).trans h).trans
      (congrFun (hsh₀ q.1) q.2).symm) (((congrFun (hsh₀ p.1) p.2).trans h').trans
      (congrFun (hsh₀ r.1) r.2).symm)
  · rw [hsh, hsh, shadowAt_tilt_eq_iff] at h
    have := hK.transverse p q hp hq hne (((congrFun (hsh₀ p.1) p.2).trans h).trans
      (congrFun (hsh₀ q.1) q.2).symm)
    erw [hsh₀, hsh₀] at this
    rw [hsh, hsh, hd, hd]
    refine ne_of_eq_of_ne ?_ this
    simp only [Link.planeCross]
    ring

/-- A system of equations has countably many solutions at which its linearisation is
injective. -/
theorem countable_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {S : Set E}
    (h0 : ∀ z ∈ S, G z = 0)
    (h : ∀ z ∈ S, ∃ f : E →L[ℝ] F, HasFDerivAt G f z ∧ ∀ v, f v = 0 → v = 0) : S.Countable := by
  suffices hiso : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, w ∉ S from
    (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete
      (isDiscrete_iff_nhdsNE.2 fun z hz => inf_principal_eq_bot.2 (hiso z hz))
  intro z hz
  obtain ⟨f, hf, hinj⟩ := h z hz
  obtain ⟨C, -, hC⟩ :=
    LinearMap.exists_antilipschitzWith f.toLinearMap (LinearMap.ker_eq_bot'.2 hinj)
  exact (hf.eventually_ne ⟨C, hC⟩).mono fun w hw hwS => hw (h0 w hwS)

/-- The linearisation of `a + e b` at parameters read off linearly. -/
theorem hasFDerivAt_pencil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ → ℝ}
    (e r : E →L[ℝ] ℝ) {z : E} (ha : DifferentiableAt ℝ a (r z))
    (hb : DifferentiableAt ℝ b (r z)) :
    HasFDerivAt (fun w => a (r w) + e w * b (r w))
      ((deriv a (r z) + e z * deriv b (r z)) • r + b (r z) • e) z := by
  have ha' := ha.hasDerivAt.comp_hasFDerivAt z r.hasFDerivAt
  have hb' := hb.hasDerivAt.comp_hasFDerivAt z r.hasFDerivAt
  refine (ha'.add (e.hasFDerivAt.mul hb')).congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

variable (x y : ℝ → ℝ)

/-- The slope `ε` and the turning parameters of `y + ε x` at the level of another point. -/
def levelTurns (p : ℝ) : Set (ℝ × ℝ) :=
  {z | deriv y z.2 + z.1 * deriv x z.2 = 0 ∧
    deriv (deriv y) z.2 + z.1 * deriv (deriv x) z.2 ≠ 0 ∧
    y z.2 - y p + z.1 * (x z.2 - x p) = 0 ∧ x z.2 ≠ x p}

/-- The slope `ε` and two turning parameters of `y + ε x` at one level. -/
def levelPairs : Set (ℝ × ℝ × ℝ) :=
  {z | deriv y z.2.1 + z.1 * deriv x z.2.1 = 0 ∧
    deriv (deriv y) z.2.1 + z.1 * deriv (deriv x) z.2.1 ≠ 0 ∧
    deriv y z.2.2 + z.1 * deriv x z.2.2 = 0 ∧
    deriv (deriv y) z.2.2 + z.1 * deriv (deriv x) z.2.2 ≠ 0 ∧
    y z.2.1 + z.1 * x z.2.1 = y z.2.2 + z.1 * x z.2.2 ∧ x z.2.1 ≠ x z.2.2}

variable {x y} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
include hx hy

/-- Turning points of the pencil at a given level are countable. -/
theorem countable_levelTurns (p : ℝ) : (levelTurns x y p).Countable := by
  obtain ⟨hxd, hx'⟩ := contDiff_infty_iff_deriv.1 hx
  obtain ⟨hyd, hy'⟩ := contDiff_infty_iff_deriv.1 hy
  refine countable_of_injective_fderiv (G := fun z : ℝ × ℝ =>
      (deriv y z.2 + z.1 * deriv x z.2, (y z.2 - y p) + z.1 * (x z.2 - x p)))
    (fun z hz => Prod.ext hz.1 hz.2.2.1) fun z ⟨h₁, h₂, _, hne⟩ => ?_
  refine ⟨_, (hasFDerivAt_pencil (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ)
      (hy'.differentiable (by simp) _) (hx'.differentiable (by simp) _)).prodMk
    (hasFDerivAt_pencil (a := fun u => y u - y p) (b := fun u => x u - x p) (.fst ℝ ℝ ℝ)
      (.snd ℝ ℝ ℝ) ((hyd _).sub_const _) ((hxd _).sub_const _)), fun v hv => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, Prod.ext_iff, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', deriv_sub_const, h₁, zero_smul, zero_add,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
    mul_eq_zero, sub_eq_zero, hne, false_or] at hv
  obtain ⟨hv₁, hv₂⟩ := hv
  rw [hv₂, mul_zero, add_zero, mul_eq_zero] at hv₁
  exact Prod.ext hv₂ (hv₁.resolve_left h₂)

/-- Pairs of turning points of the pencil at one level are countable. -/
theorem countable_levelPairs : (levelPairs x y).Countable := by
  obtain ⟨hxd, hx'⟩ := contDiff_infty_iff_deriv.1 hx
  obtain ⟨hyd, hy'⟩ := contDiff_infty_iff_deriv.1 hy
  let e : ℝ × ℝ × ℝ →L[ℝ] ℝ := .fst ℝ ℝ (ℝ × ℝ)
  let r₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))
  let r₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))
  refine countable_of_injective_fderiv (G := fun z : ℝ × ℝ × ℝ =>
      (deriv y z.2.1 + z.1 * deriv x z.2.1, deriv y z.2.2 + z.1 * deriv x z.2.2,
        (y z.2.1 + z.1 * x z.2.1) - (y z.2.2 + z.1 * x z.2.2)))
    (fun z hz => Prod.ext hz.1 (Prod.ext hz.2.2.1 (sub_eq_zero.2 hz.2.2.2.2.1)))
    fun z ⟨h₁, g₁, h₂, g₂, _, hne⟩ => ?_
  refine ⟨_, (hasFDerivAt_pencil e r₁ (hy'.differentiable (by simp) _)
      (hx'.differentiable (by simp) _)).prodMk
    ((hasFDerivAt_pencil e r₂ (hy'.differentiable (by simp) _)
      (hx'.differentiable (by simp) _)).prodMk
    ((hasFDerivAt_pencil e r₁ (hyd _) (hxd _)).sub (hasFDerivAt_pencil e r₂ (hyd _) (hxd _)))),
    fun v hv => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, Prod.ext_iff, e, r₁, r₂,
    ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', h₁, h₂, zero_smul, zero_add, _root_.add_apply,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
    ← sub_mul, mul_eq_zero, sub_eq_zero, hne, false_or] at hv
  obtain ⟨hv₁, hv₂, hv₃⟩ := hv
  rw [hv₃, mul_zero, add_zero, mul_eq_zero] at hv₁ hv₂
  exact Prod.ext hv₃ (Prod.ext (hv₁.resolve_left g₁) (hv₂.resolve_left g₂))

omit hx hy

/-- The shadow is generic, its second coordinate is two-peaked, no double point is a turning
point, and double points and turning points of different places have different heights. -/
structure IsSlicedPosition (K : Knot) (t : ℤ → ℝ) (c : ℝ) : Prop where
  generic : K.1.IsGeneric
  peaked : IsTwoPeaked (fun s => K.curve s 1) t c
  crossed_ne : ∀ s, IsCrossed K s → deriv (fun u => K.curve u 1) s ≠ 0
  separated : ∀ s u, (IsCrossed K s ∨ deriv (fun v => K.curve v 1) s = 0) →
    (IsCrossed K u ∨ deriv (fun v => K.curve v 1) u = 0) → K.curve s 1 = K.curve u 1 →
      shadowAt K s = shadowAt K u

/-- All but countably many small tilts of a generic two-peaked shadow put it in sliced
position. -/
theorem exists_tilt_isSlicedPosition (hK : K.1.IsGeneric) {t : ℤ → ℝ} {c : ℝ}
    (hy : IsTwoPeaked (fun s => K.curve s 1) t c) :
    ∃ ε t', IsSlicedPosition (K.move (tilt ε)) t' c := by
  set x := fun s => K.curve s 0
  set y := fun s => K.curve s 1
  have hxs : ContDiff ℝ ∞ x := K.contDiff_curve_apply 0
  have hys : ContDiff ℝ ∞ y := K.contDiff_curve_apply 1
  obtain ⟨hxd, hx'⟩ := contDiff_infty_iff_deriv.1 hxs
  obtain ⟨hyd, hy'⟩ := contDiff_infty_iff_deriv.1 hys
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 (hy.eventually_add_mul hys hxs
    (K.periodic_curve.comp fun p => p 1) (K.periodic_curve.comp fun p => p 0))
  set C := {s | IsCrossed K s}
  have hC : C.Countable := countable_isCrossed hK
  set B₁ := (fun p => -deriv y p / deriv x p) '' C
  set B₂ := (fun q : ℝ × ℝ => -(y q.1 - y q.2) / (x q.1 - x q.2)) '' (C ×ˢ C)
  set B₃ := ⋃ p ∈ C, Prod.fst '' levelTurns x y p
  set B₄ := Prod.fst '' levelPairs x y
  have hB : (B₁ ∪ B₂ ∪ B₃ ∪ B₄).Countable :=
    (((hC.image _).union ((hC.prod hC).image _)).union
      (hC.biUnion fun p _ => (countable_levelTurns hxs hys p).image _)).union
      ((countable_levelPairs hxs hys).image _)
  obtain ⟨ε, hεV, hε⟩ := (Set.Countable.dense_compl ℝ hB).inter_open_nonempty V hVo ⟨0, hV0⟩
  simp only [mem_compl_iff, mem_union, not_or] at hε
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hε
  obtain ⟨t', ht'⟩ := hV ε hεV
  set f := fun s => y s + ε * x s with hf
  have hf₁ : deriv f = fun s => deriv y s + ε * deriv x s := funext fun s => by
    rw [hf, deriv_fun_add (hyd s) ((hxd s).const_mul ε), deriv_const_mul ε (hxd s)]
  have hf₂ : ∀ s, deriv (deriv f) s = deriv (deriv y) s + ε * deriv (deriv x) s := fun s => by
    rw [hf₁, deriv_fun_add (hy'.differentiable (by simp) s)
      ((hx'.differentiable (by simp) s).const_mul ε),
      deriv_const_mul ε (hx'.differentiable (by simp) s)]
  have hxne : ∀ {s u}, shadowAt K s ≠ shadowAt K u → f s = f u → x s ≠ x u :=
    fun {s u} hne h he => hne (Prod.ext he (by simp only [f, he, add_left_inj] at h; exact h))
  have hD : ∀ p ∈ C, deriv f p ≠ 0 := fun p hp h => by
    rw [hf₁] at h
    simp only at h
    by_cases hx0 : deriv x p = 0
    · rw [hx0, mul_zero, add_zero] at h
      refine hK.immersed (component K) p ?_
      rw [shadow_component, deriv_shadowAt]
      exact Prod.ext hx0 h
    · exact h₁ ⟨p, hp, by rw [div_eq_iff hx0]; linarith⟩
  have hK' := isGeneric_tilt hK ε
  refine ⟨ε, t', hK', ?_, fun s hs => ?_, fun s u hs hu hsu => ?_⟩
  · rw [curve_one_tilt]; exact ht'
  · rw [curve_one_tilt]
    exact hD s ((isCrossed_tilt_iff ε s).1 hs)
  · rw [curve_one_tilt] at hs hu
    rw [congrFun (curve_one_tilt K ε) s, congrFun (curve_one_tilt K ε) u] at hsu
    simp only [isCrossed_tilt_iff] at hs hu
    rw [shadowAt_tilt_eq_iff]
    by_contra hne
    have hsu' : f s = f u := hsu
    have hxsu := hxne hne hsu'
    have crit : ∀ {r}, deriv f r = 0 → deriv y r + ε * deriv x r = 0 ∧
        deriv (deriv y) r + ε * deriv (deriv x) r ≠ 0 := fun {r} hr =>
      ⟨congrFun hf₁ r ▸ hr, hf₂ r ▸ ht'.hasSimpleCriticalPoints r hr⟩
    simp only [f] at hsu'
    rcases hs with hs | hs <;> rcases hu with hu | hu
    · exact h₂ ⟨(s, u), ⟨hs, hu⟩, by
        change -(y s - y u) / (x s - x u) = ε
        rw [div_eq_iff (sub_ne_zero.2 hxsu)]; linarith⟩
    · exact h₃ (mem_iUnion₂.2 ⟨s, hs, (ε, u), ⟨(crit hu).1, (crit hu).2, by
        change y u - y s + ε * (x u - x s) = 0
        linarith, hxsu.symm⟩, rfl⟩)
    · exact h₃ (mem_iUnion₂.2 ⟨u, hu, (ε, s), ⟨(crit hs).1, (crit hs).2, by
        change y s - y u + ε * (x s - x u) = 0
        linarith, hxsu⟩, rfl⟩)
    · exact h₄ ⟨(ε, s, u), ⟨(crit hs).1, (crit hs).2, (crit hu).1, (crit hu).2, hsu', hxsu⟩, rfl⟩

/-- A knot with two-peaked height is isotopic to one in sliced position. -/
theorem exists_isSlicedPosition (K : Knot) {t : ℤ → ℝ} {c : ℝ}
    (hz : IsTwoPeaked (fun s => K.curve s 2) t c) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧ ∃ t', IsSlicedPosition K' t' c := by
  set K₁ := K.move (CapMoves.rotate (-(π / 2))) with hK₁
  have hy₁ : (fun s => K₁.curve s 1) = fun s => K.curve s 2 := funext fun s => by
    simp [hK₁, Knot.move_curve_apply, CapMoves.rotate_apply]
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 ((hy₁ ▸ hz).eventually_add_mul
    (K₁.contDiff_curve_apply 1) (K₁.contDiff_curve_apply 2)
    (K₁.periodic_curve.comp fun p => p 1) (K₁.periodic_curve.comp fun p => p 2))
  obtain ⟨v, hv, hgen⟩ := GeneralPosition.exists_mem_isGeneric_shearLink K₁.1
    (isOpen_univ.prod hVo) ⟨(0, 0), trivial, hV0⟩
  obtain ⟨t₂, ht₂⟩ := hV v.2 hv.2
  let K₂ : Knot := ⟨GeneralPosition.shearLink K₁.1 v, K₁.2⟩
  have hy₂ : (fun s => K₂.curve s 1) = fun s => K₁.curve s 1 + v.2 * K₁.curve s 2 :=
    funext fun s => by
      change GeneralPosition.shearBy v (K₁.curve s) 1 = _
      simp [GeneralPosition.shearBy]
  obtain ⟨ε, t', ht'⟩ := exists_tilt_isSlicedPosition (K := K₂) hgen (hy₂ ▸ ht₂)
  exact ⟨_, ((K.isIsotopic_move _).trans (GeneralPosition.isIsotopic_shearLink K₁.1 v)).trans
    (K₂.isIsotopic_move _), t', ht'⟩

end Canon.BridgePlat

end
