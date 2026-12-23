import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.Lemmas.AdditionalLemmas.StrictLoops.Winding
import Canon.Lemmas.HomotopyGroup.BoxLoop
import Canon.Lemmas.HomotopyGroup.LoopCurry

/-!
# Spectra as homotopy modules over rings with a map to the integers

Let `A` be an `E∞` ring space with a ring map to the discrete ring `ℤ`. Every infinite loop sequence
gives a homotopy module over `A`: an element of value `n` sends a loop `γ` to `s ↦ γ(ns)`. On
homotopy groups this is the `n`-th power.

## Main definitions

* `AdditionalLemmas.StrictLoops.loopedSequence Y`: the loop spaces of an infinite loop sequence.
* `AdditionalLemmas.StrictLoops.windModule`: the homotopy module.

## Main results

* `AdditionalLemmas.StrictLoops.homotopyClass_eq_zpow_of_act`: the action on homotopy groups.
-/

noncomputable section

universe u

open scoped unitInterval Topology Topology.Homotopy
open Topology Set

namespace AdditionalLemmas.StrictLoops

section Flip

variable {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z] {w : W} {z : Z}

/-- A double loop with its two variables exchanged. -/
def swapLoops : C(Path (Path.refl z) (Path.refl z), Path (Path.refl z) (Path.refl z)) :=
  familyMap (fun p => p.1 p.2.2 p.2.1)
    (continuous_eval.comp ((continuous_eval.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd)))
    (by rintro γ t s (rfl | rfl | rfl | rfl) <;> simp)

theorem swapLoops_apply (γ : Path (Path.refl z) (Path.refl z)) (t s : I) :
    swapLoops γ t s = γ s t :=
  rfl

/-- The loops in a loop space are the double loops. -/
def flipHomeomorph (e : W ≃ₜ Path z z) (hw : e w = Path.refl z) :
    Path w w ≃ₜ Path (Path.refl z) (Path.refl z) where
  toFun := flipLoop (e : C(W, Path z z)) hw
  invFun γ :=
    { toFun := fun s => e.symm (swapLoops γ s)
      continuous_toFun := e.symm.continuous.comp (swapLoops γ).continuous
      source' := by rw [Path.source, ← hw, e.symm_apply_apply]
      target' := by rw [Path.target, ← hw, e.symm_apply_apply] }
  left_inv γ := Path.ext (funext fun s => (congrArg e.symm (Path.ext (funext fun t => rfl))).trans
    (e.symm_apply_apply (γ s)))
  right_inv γ := Path.ext (funext fun t => Path.ext (funext fun s =>
    congrArg (fun δ : Path z z => δ t) (e.apply_symm_apply (swapLoops γ s))))
  continuous_toFun := (flipLoop (e : C(W, Path z z)) hw).continuous
  continuous_invFun := Path.continuous_uncurry_iff.1 (e.symm.continuous.comp
    (Path.continuous_uncurry_iff.2 swapLoops.continuous))

theorem flipLoop_wind_apply (e : C(W, Path z z)) (hw : e w = Path.refl z) (n : ℤ) (γ : Path w w)
    (t : I) : flipLoop e hw (wind n γ) t = wind n (flipLoop e hw γ t) := by
  refine Path.ext (funext fun s => ?_)
  have h : Int.fract ((n : ℝ) * s) ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [flipLoop_apply, wind_apply, wind_apply, unroll, unroll, Path.extend_apply _ h,
    Path.extend_apply _ h, flipLoop_apply]

end Flip

/-- The loop spaces of an infinite loop sequence, as an infinite loop sequence. -/
def loopedSequence (Y : InfiniteLoopSequence.{u}) : InfiniteLoopSequence.{u} where
  space i := Path (Y.base (i + 1)) (Y.base (i + 1))
  base i := Path.refl (Y.base (i + 1))
  toLoop i := flipHomeomorph (Y.toLoop (i + 1)) (Y.toLoop_base (i + 1))
  toLoop_base i := Path.ext (funext fun t => Path.ext (funext fun _ =>
    congrArg (fun γ : Path (Y.base (i + 2)) (Y.base (i + 2)) => γ t) (Y.toLoop_base (i + 1))))

variable {P : Operad.EInfinityPair.{u}}

/-- A map of an `E∞` ring space to the discrete ring of integers. -/
structure IntegerValue (A : EInfinityRingSpace P) where
  /-- The value of a point. -/
  val : C(A.carrier, ℤ)
  map_one : val A.one = 1
  map_zero : val A.zero = 0
  map_mul (c : P.mul.ops 2) (a b : A.carrier) : val (A.mulMap c (a, b)) = val a * val b
  map_add (c : P.add.ops 2) (a b : A.carrier) : val (A.addMap c (a, b)) = val a + val b

/-- The identity of the discrete ring of integers. -/
def intValue (P : Operad.EInfinityPair.{0}) : IntegerValue (EInfinityRingSpace.ofCommRing P ℤ) where
  val := ⟨fun n : ℤ => n, continuous_bot⟩
  map_one := Fin.prod_univ_zero (fun i => (Fin.elim0 i : ℤ))
  map_zero := Fin.sum_univ_zero (fun i => (Fin.elim0 i : ℤ))
  map_mul _ a b := Fin.prod_univ_two (![a, b] : Fin 2 → ℤ)
  map_add _ a b := Fin.sum_univ_two (![a, b] : Fin 2 → ℤ)

variable {A : EInfinityRingSpace P}

theorem homotopic_of_forall_eq {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    {f g : C(V, W)} (h : ∀ x, f x = g x) : f.Homotopic g := by
  rw [ContinuousMap.ext h]

/-- `homotopic_windAdd` for maps given by their values. -/
theorem homotopic_of_windAdd {T W Z : Type*} [TopologicalSpace T] [TopologicalSpace W]
    [TopologicalSpace Z] {w : W} {z : Z} (e : C(W, Path z z)) (hw : e w = Path.refl z)
    (m n : C(T, ℤ)) (γ : C(T, Path w w)) {F G : C(T, Path (Path.refl z) (Path.refl z))}
    (hF : ∀ q, F q = flipLoop e hw (wind (m q + n q) (γ q)))
    (hG : ∀ q, G q = (flipLoop e hw (wind (m q) (γ q))).trans (flipLoop e hw (wind (n q) (γ q)))) :
    F.Homotopic G :=
  (homotopic_of_forall_eq hF).trans ((homotopic_windAdd e hw m n γ).trans
    (homotopic_of_forall_eq fun q => (hG q).symm))

/-- **Every infinite loop sequence gives a homotopy module over a ring with a map to `ℤ`.** -/
def windModule (ρ : IntegerValue A) (Y : InfiniteLoopSequence.{u}) : A.RingSpaceHomotopyModule where
  seq := loopedSequence Y
  act i := ⟨fun p => wind (ρ.val p.1) p.2,
    continuous_wind (ρ.val.continuous.comp continuous_fst) continuous_snd⟩
  act_base i a := wind_refl (ρ.val a)
  toLoop_act i a y t := flipLoop_wind_apply _ (Y.toLoop_base (i + 1)) (ρ.val a) y t
  act_one i := homotopic_of_forall_eq fun y =>
    (congrArg (wind · y) ρ.map_one).trans (wind_one y)
  act_zero i := homotopic_of_forall_eq fun y =>
    (congrArg (wind · y) ρ.map_zero).trans (wind_zero y)
  act_mul i c := homotopic_of_forall_eq fun p =>
    (congrArg (wind · p.2.2) (ρ.map_mul c p.1 p.2.1)).trans (wind_wind _ _ _).symm
  act_add i c := homotopic_of_windAdd
    (T := A.carrier × A.carrier × Path (Y.base (i + 1)) (Y.base (i + 1)))
    ⟨Y.toLoop (i + 1), (Y.toLoop (i + 1)).continuous⟩ (Y.toLoop_base (i + 1))
    ⟨fun p => ρ.val p.1, by fun_prop⟩ ⟨fun p => ρ.val p.2.1, by fun_prop⟩
    ⟨fun p => p.2.2, by fun_prop⟩
    (fun p => congrArg (fun n => flipLoop _ (Y.toLoop_base (i + 1)) (wind n p.2.2))
      (ρ.map_add c p.1 p.2.1))
    fun _ => rfl

section Power

open GenLoop

variable {W : Type*} [TopologicalSpace W] {w : W} {k : ℕ}

/-- A cube of loops, every loop run `n` times. -/
def windCube (n : ℤ) (γ : Ω^ (Fin k) (Path w w) (Path.refl w)) :
    Ω^ (Fin k) (Path w w) (Path.refl w) :=
  ⟨⟨fun t => wind n (γ t), continuous_wind continuous_const γ.1.continuous⟩, fun t ht =>
    (congrArg (wind n) (γ.2 t ht)).trans (wind_refl n)⟩

/-- The numbers add in the homotopy group. -/
theorem homotopyClass_windCube_add (m n : ℤ) (γ : Ω^ (Fin (k + 1)) (Path w w) (Path.refl w)) :
    homotopyClass (windCube (m + n) γ) =
      homotopyClass (windCube m γ) * homotopyClass (windCube n γ) := by
  refine (HomotopyGroup.loopsEquiv (k + 1)).injective ?_
  rw [map_mul]
  refine Eq.trans (Homotopic.homotopyClass_eq ?_) (homotopyClass_transAt (Fin.last (k + 1))
    (ofLoops (windCube n γ)) (ofLoops (windCube m γ)))
  let K : I × (Fin (k + 2) → I) → W := fun p => unroll (γ.1 (Fin.init p.2))
    ((1 - (p.1 : ℝ)) * ((m + n) * p.2 (Fin.last (k + 1))) +
      p.1 * (n * min (2 * (p.2 (Fin.last (k + 1)) : ℝ)) 1 +
        m * max (2 * (p.2 (Fin.last (k + 1)) : ℝ) - 1) 0))
  have hK : Continuous K := continuous_unroll
    (γ.1.continuous.comp continuous_snd.finInit) (by fun_prop)
  have hb : ∀ r, ∀ y ∈ Cube.boundary (Fin (k + 2)), K (r, y) = w := by
    rintro r y ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last =>
      have h : ∀ j : ℤ, ∀ x : ℝ, x = j → unroll (γ.1 (Fin.init y)) x = w := fun j x hx =>
        hx ▸ unroll_intCast _ j
      rcases hi with hi | hi
      · exact h 0 _ (by simp [hi])
      · exact h (m + n) _ (by simp only [hi]; norm_num; ring)
    | cast j =>
      have e : γ.1 (Fin.init y) = Path.refl w := γ.2 _ ⟨j, hi⟩
      simp only [K, e, unroll_refl]
  refine ⟨{ toFun := K, continuous_toFun := hK, map_zero_left := fun y => ?_,
            map_one_left := fun y => ?_, prop' := fun r y hy => ?_ }⟩
  · change K (0, y) = unroll (γ.1 (Fin.init y)) _
    simp [K]
  · have h0 (v : I) : Function.update y (Fin.last (k + 1)) v (Fin.last (k + 1)) = v := by simp
    have hi (v : I) : Fin.init (Function.update y (Fin.last (k + 1)) v) = Fin.init y := by simp
    have hp {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : (projIcc 0 1 zero_le_one x : ℝ) = x :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one h)
    have hy := (y (Fin.last (k + 1))).2
    change _ = if (y (Fin.last (k + 1)) : ℝ) ≤ 1 / 2 then
      unroll (γ.1 (Fin.init (Function.update y (Fin.last (k + 1)) _)))
        (n * (Function.update y (Fin.last (k + 1)) (projIcc 0 1 zero_le_one
          (2 * (y (Fin.last (k + 1)) : ℝ))) (Fin.last (k + 1)) : I))
      else unroll (γ.1 (Fin.init (Function.update y (Fin.last (k + 1)) _)))
        (m * (Function.update y (Fin.last (k + 1)) (projIcc 0 1 zero_le_one
          (2 * (y (Fin.last (k + 1)) : ℝ) - 1)) (Fin.last (k + 1)) : I))
    simp only [h0, hi, K]
    split_ifs with hs
    · rw [hp ⟨by linarith [hy.1], by linarith⟩, min_eq_left (by linarith),
        max_eq_right (by linarith)]
      simp
    · rw [hp ⟨by linarith, by linarith [hy.2]⟩, min_eq_right (by linarith),
        max_eq_left (by linarith)]
      refine (congrArg (unroll _) ?_).trans
        (unroll_add_intCast (γ.1 (Fin.init y)) (m * (2 * (y (Fin.last (k + 1)) : ℝ) - 1)) n)
      rw [Set.Icc.coe_one]
      ring
  · exact (hb r y hy).trans ((ofLoops (windCube (m + n) γ)).2 y hy).symm

/-- **A loop run `n` times gives the `n`-th power in the homotopy group.** -/
theorem homotopyClass_windCube (n : ℤ) (γ : Ω^ (Fin (k + 1)) (Path w w) (Path.refl w)) :
    homotopyClass (windCube n γ) = homotopyClass γ ^ n := by
  let f : Multiplicative ℤ →* π_ (k + 1) (Path w w) (Path.refl w) :=
    MonoidHom.mk' (fun m => homotopyClass (windCube m.toAdd γ))
      fun a b => homotopyClass_windCube_add a.toAdd b.toAdd γ
  have h1 : f (Multiplicative.ofAdd 1) = homotopyClass γ :=
    congrArg homotopyClass (GenLoop.ext _ _ fun t => wind_one (γ t))
  have h : f (Multiplicative.ofAdd 1 ^ n) = f (Multiplicative.ofAdd 1) ^ n := map_zpow f _ n
  rw [h1, ← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  exact h

/-- **An element of value `n` acts on the homotopy groups as the `n`-th power.** -/
theorem homotopyClass_eq_zpow_of_act (ρ : IntegerValue A) (Y : InfiniteLoopSequence.{u}) {j : ℕ}
    (a : A.carrier)
    {γ γ' : Ω^ (Fin (k + 1)) ((windModule ρ Y).seq.space j) ((windModule ρ Y).seq.base j)}
    (h : ∀ t, γ' t = (windModule ρ Y).act j (a, γ t)) :
    homotopyClass γ' = homotopyClass γ ^ ρ.val a :=
  (congrArg homotopyClass (GenLoop.ext _ _ h)).trans
    (homotopyClass_windCube (w := Y.base (j + 1)) (ρ.val a) γ)

end Power

end AdditionalLemmas.StrictLoops
