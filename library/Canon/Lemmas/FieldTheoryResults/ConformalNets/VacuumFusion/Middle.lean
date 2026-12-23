/-
Standard forms of the gluing interval inside a vacuum representation of the circle.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance
import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# The middle standard space in the vacuum space

The gluing interval, scaled by `3/2`, is the arc `[-1, 1]` of the circle. So every standard form
of its algebra is the vacuum space, the left action on `[-1, 1]` and the right one on `[1, 3]`.

## Main results

* `FieldTheoryResults.ConformalNets.exists_middleCircleUnitary`: the unitary.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- **A standard form of the gluing interval in the vacuum space.** -/
theorem exists_middleCircleUnitary {B : Net} {V : B.CircleRep} (hB : B.IsConformal) (hV : V.IsVacuum)
    (S : StandardForm (B.alg gluingInterval).alg) {Gl Gr : Interval} (hl : Gl.hi - Gl.lo < 4)
    (hr : Gr.hi - Gr.lo < 4) (hl₀ : Gl.lo = -1) (hl₁ : Gl.hi = 1) (hr₀ : Gr.lo = 1)
    (hr₁ : Gr.hi = 3) :
    ∃ (U : S.space ≃ₗᵢ[ℂ] V.space) (β : Interval.Emb gluingInterval Gl)
      (ρ : Interval.Emb gluingInterval Gr),
      (∀ t, (β t : ℝ) = 3 / 2 * t) ∧ (∀ t, (ρ t : ℝ) = 2 - 3 / 2 * t) ∧
        (∀ n v, U (S.rep n v) = V.act Gl hl (B.map β n) (U v)) ∧
          ∀ n v, U ((S.right n).unop v) = V.act Gr hr (B.map ρ n) (U v) := by
  obtain ⟨S₀, U₀, hU, hR⟩ := hV.exists_unitary_reflected hB (Φ := fun t => t)
    ⟨contDiff_id, fun t => by simp, fun t => by ring⟩
  let f : Interval.Emb upperHalf Gl := Interval.Emb.incl (I := upperHalf) (J := Gl)
    (by show Gl.lo ≤ (-1 : ℝ); linarith) (by show (1 : ℝ) ≤ Gl.hi; linarith)
  let r : Interval.Emb upperHalf Gr := Interval.Emb.reflect 2
    (by show Gr.lo ≤ (2 : ℝ) - 1; linarith) (by show (2 : ℝ) - -1 ≤ Gr.hi; linarith)
  let a : Interval.Emb gluingInterval upperHalf := Interval.affine gluingInterval upperHalf
  let a' : Interval.Emb upperHalf gluingInterval := Interval.affine upperHalf gluingInterval
  have ha : a.IsPreserving := Interval.isPreserving_affine _ _
  have hat : ∀ t, (a t : ℝ) = 3 / 2 * t := fun t => by
    rw [show (a t : ℝ) = _ from Interval.coe_affine_apply gluingInterval upperHalf t]
    norm_num [gluingInterval, upperHalf]
    ring
  have hbij : Function.Bijective (B.normalMapHom a ha) := by
    refine ⟨B.map_injective a, fun y => ⟨B.map a' y, ?_⟩⟩
    show B.map a (B.map a' y) = y
    rw [← B.map_comp, Interval.affine_comp_affine_self, B.map_id]
  obtain ⟨W, hW, -, hWr, -⟩ :=
    StandardForm.exists_unitary S (S₀.pullback (B.normalMapHom a ha) hbij)
  refine ⟨W.trans U₀, f.comp a, r.comp a, fun t => ?_, fun t => ?_, fun n v => ?_, fun n v => ?_⟩
  · show (a t : ℝ) = _
    exact hat t
  · show 2 - (a t : ℝ) = _
    rw [hat]
  · show U₀ (W (S.rep n v)) = _
    rw [hW, B.map_comp]
    exact hU hl f (fun _ => rfl) _ _
  · show U₀ (W ((S.right n).unop v)) = _
    rw [hWr, B.map_comp]
    exact hR hr r (fun _ => rfl) _ _

end FieldTheoryResults.ConformalNets
