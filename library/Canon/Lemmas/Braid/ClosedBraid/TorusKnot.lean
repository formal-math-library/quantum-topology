import Canon.Lemmas.Braid.ClosedBraid.TorusReading
import Canon.Lemmas.Braid.ClosedBraid.TorusTrack
import Canon.Lemmas.Braid.ConfLoop.PassOver
import Canon.Lemmas.Braid.ConfLoop.Trans
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Knot.Stereographic
import Canon.Knot.Torus
import Canon.Knot.Sphere

/-!
# The closure of a torus braid is a torus knot

The torus knot `t ↦ (e^{ipt}, e^{iqt}) / √2` of the 3-sphere lies on the Clifford torus, whose
stereographic image in `ℝ³` is a torus of revolution around the vertical axis.  Seen from the
axis the knot is a loop of configurations of `p` strands: at the angle `θ` around the axis the
strand `k` is at the angle `(q θ + 2π k) / p` on the circle that is the section of the torus by
a half-plane.  This file reads the braid of this loop and finds the torus braid with `p` strands
and `q` twists.

To read the word, the loop is changed by a homotopy: a Möbius transformation of the circle
spreads a short arc around its top over its upper half (`Braid.ClosedBraid.trackRadius`), so
that at most one strand is in the upper half at a time, and the phase is shifted by half a
step.  Then in each of the `q` steps of a full turn the last strand passes over all the others,
from the innermost slot to the outermost one, which reads the product of all generators in
decreasing order.

## Main definitions

* `Braid.ClosedBraid.torusAngle p q c k θ`: the angle of the strand `k` on the circle.
* `Braid.ClosedBraid.torusRadius p q a c`, `Braid.ClosedBraid.torusHeight p q a c`: the loop of
  configurations for the Möbius parameter `a` and the phase `c`.

## Main results

* `Braid.ClosedBraid.isConfLoop_torus`: the strands form a loop of configurations, whose
  monodromy is the `q`-th power of the cyclic rotation.
* `Braid.ClosedBraid.exists_readsOn_torus_step`: the word read in one step.
* `Braid.ClosedBraid.stereoInv_cyl_track`: the torus of revolution is the stereographic image
  of the Clifford torus.
* `Braid.exists_isClosure_torusBraid`: for `p ≥ 2`, `q ≥ 1` and `q` prime to `p`, the torus
  braid with `p` strands and `q` twists has a closure in `ℝ³` whose image in the 3-sphere is the
  torus knot `Knot.torusKnot q p`.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

open Real

variable {p q : ℕ}

/-! ### The word read in a full turn -/

/-- The braid of a word repeated `j` times is the `j`-th power of the braid of the word. -/
theorem mk_flatten_replicate (n : ℕ) (W : List (Fin (n - 1) × Bool)) (j : ℕ) :
    BraidGroup.mk n (FreeGroup.mk (List.replicate j W).flatten) =
      BraidGroup.mk n (FreeGroup.mk W) ^ j := by
  induction j with
  | zero => exact map_one _
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, map_mul, ih, pow_succ']

/-- The word read in one step of the torus loop is a word of the product of all generators in
decreasing order. -/
theorem mk_torus_step_word {W : List (Fin (p - 1) × Bool)}
    (hW : W.map (fun l => ((l.1 : ℕ), l.2)) =
      (List.range (p - 1)).map (fun c => (p - 1 - 1 - c, true))) :
    BraidGroup.mk p (FreeGroup.mk W) = dualGarside p := by
  have h : W = (List.finRange (p - 1)).reverse.map (fun i => (i, true)) := by
    have hinj : Function.Injective (fun l : Fin (p - 1) × Bool => ((l.1 : ℕ), l.2)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2
    apply List.map_injective_iff.2 hinj
    rw [hW]
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    simp
  rw [h, mk_map_true_eq_prod, dualGarside_eq_prod]

/-! ### The cycle of the strands -/

/-- For `q` prime to `p`, the `q`-th power of the cyclic rotation of `Fin p` has one cycle. -/
theorem sameCycle_finRotate_pow (hp : 0 < p) (h : Nat.Coprime q p) (k k' : Fin p) :
    (finRotate p ^ q).SameCycle k k' := by
  have key : ∀ k : Fin p, (finRotate p ^ q).SameCycle ⟨0, hp⟩ k := by
    intro k
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime (k : ℕ) h hp.ne'
    refine ⟨(m : ℤ), Fin.ext ?_⟩
    rw [zpow_natCast, ← pow_mul, val_finRotate_pow, Nat.zero_add, hm, Nat.mod_eq_of_lt k.isLt]
  exact (key k).symm.trans (key k')

/-- For `q` prime to `p`, the cycle of the `q`-th power of the cyclic rotation of `Fin p` has
the length `p`. -/
theorem minimalPeriod_finRotate_pow (h : Nat.Coprime q p) (k : Fin p) :
    Function.minimalPeriod (finRotate p ^ q) k = p := by
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    show (finRotate p ^ q)^[p] k = k
    rw [Equiv.Perm.iterate_eq_pow, ← pow_mul]
    exact Fin.ext (by rw [val_finRotate_pow, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt k.isLt])
  · have h1 : (finRotate p ^ q)^[Function.minimalPeriod (finRotate p ^ q) k] k = k :=
      Function.isPeriodicPt_minimalPeriod _ _
    rw [Equiv.Perm.iterate_eq_pow, ← pow_mul] at h1
    have h2 := congrArg Fin.val h1
    rw [val_finRotate_pow] at h2
    have h3 : p ∣ q * Function.minimalPeriod (finRotate p ^ q) k := by
      have h4 : (k + q * Function.minimalPeriod (finRotate p ^ q) k) % p = k % p := by
        rw [h2, Nat.mod_eq_of_lt k.isLt]
      exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).1 h4.symm |>.trans (by simp)
    exact h.symm.dvd_of_dvd_mul_left h3

/-! ### The closure of the torus braid -/

/-- **The closure of a torus braid is a torus knot.** For `p ≥ 2` strands and `q ≥ 1` twists
with `q` prime to `p`, the torus braid has a closure in `ℝ³` whose image in the 3-sphere is
the torus knot `t ↦ (e^{ipt}, e^{iqt}) / √2`: the knot on the torus of revolution that is the
stereographic image of the Clifford torus, winding `p` times around the axis and `q` times
around the core of the torus. -/
theorem _root_.Braid.exists_isClosure_torusBraid (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : Int.gcd q p = 1) :
    ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (torusBraid p q) K₀ ∧ K₀.toSphere = Knot.torusKnot q p h := by
  have hp0 : 0 < p := by omega
  have hcop : Nat.Coprime q p := by simpa [Int.gcd_natCast_natCast] using h
  have hc := isConfLoop_torus hp0 hq (le_refl (0 : ℝ)) zero_lt_one 0
  have hf : ∀ k : Fin p, ∃! c : Fin 1,
      (finRotate p ^ q).SameCycle ((fun _ => ⟨0, hp0⟩ : Fin 1 → Fin p) c) k := fun k =>
    ⟨0, sameCycle_finRotate_pow hp0 hcop _ k, fun c _ => Subsingleton.elim _ _⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ (c : Fin 1) (t : ℝ),
      K₀ c t = cyl (torusRadius p q 0 0 ⟨0, hp0⟩
          (Function.minimalPeriod (finRotate p ^ q) (⟨0, hp0⟩ : Fin p) * t),
        torusHeight p q 0 0 ⟨0, hp0⟩
          (Function.minimalPeriod (finRotate p ^ q) (⟨0, hp0⟩ : Fin p) * t))
        (Function.minimalPeriod (finRotate p ^ q) (⟨0, hp0⟩ : Fin p) * t) :=
    ⟨strandLink (finRotate p ^ q)
      (fun k θ => (torusRadius p q 0 0 k θ, torusHeight p q 0 0 k θ)) (fun _ => ⟨0, hp0⟩) hf
      (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
      (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
      (fun θ k k' hkk => hc.inj θ k k' (congrArg Prod.fst hkk) (congrArg Prod.snd hkk))
      (fun k θ => hc.pos k θ), fun c t => rfl⟩
  refine ⟨K₀, ?_, ?_⟩
  · have ha0 := trackParam_nonneg (torusWidth_pos hp0).le (torusWidth_le hp0)
    have ha1 := trackParam_lt_one (torusWidth_pos hp0) (torusWidth_le hp0)
    have hhom := (confHomotopic_torus hp0 hq ha0 ha1 0).trans
      (confHomotopic_torus_phase hp0 hq ha0 ha1)
    obtain ⟨W, hW, hstep⟩ := exists_readsOn_torus_step hp hq
    have hread := readsOn_torus_steps hp0 hq hstep hq
    rw [mul_div_assoc, div_self (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hq)), mul_one]
      at hread
    have hcl := isClosure_of_confHomotopic_readsOn hhom hread (fun _ => ⟨0, hp0⟩) hf K₀ hK₀
    rw [mk_flatten_replicate, mk_torus_step_word hW] at hcl
    obtain ⟨γ, hγ⟩ := isConj_iff.1 (isConj_torusBraid_dualGarside_zpow p q)
    rw [zpow_natCast] at hγ
    rw [← hγ] at hcl
    exact (isClosure_conj_iff γ).1 hcl
  · refine Knot.Link.ext fun i t => Subtype.ext ?_
    rw [Knot.Link.toSphere_apply, hK₀, minimalPeriod_finRotate_pow hcop]
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
    have e : torusAngle p q 0 ⟨0, hp0⟩ (p * t) = q * t := by
      unfold torusAngle
      field_simp
      simp
    have e' : (Knot.torusKnot q p h i t : EuclideanSpace ℝ (Fin 4)) =
        Knot.torusPoint (1 / √2) (1 / √2) (p * t) (q * t) := by
      show Knot.torusCurve q p 0 t = _
      unfold Knot.torusCurve
      rw [h]
      simp
    rw [e']
    unfold torusRadius torusHeight
    rw [e, stereoInv_cyl_track]

end ClosedBraid

end Braid
