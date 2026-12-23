/-
The left unit law for the gluing of bordisms, in abstract form.
-/
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# The left unit law for gluing, in abstract form

A bordism `C` from `M` to itself acts as a left unit for gluing as soon as it has a chart onto a
bottom part `{t ≤ a} × M` of the collar domain `[0, ∞) × M` which turns its out-collar upside
down and restores its in-collar.  Given such a chart `g`, every bordism `W` out of `M` is itself a
gluing of `C` and `W`: squeeze `W` into itself along its in-collar and put `C` into the room so
made, through `g` followed by the in-collar of `W`.  The cylinder has such a chart.

## Main results

* `Unoriented.BordismB.exists_isGluing_of_chart_left`: `W` is a gluing of `C` and `W`.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

open Manifold

variable {m : ℕ} {M N : ClosedManifold m}

/-- Left unit law for gluing, in abstract form.  Let `C` be a bordism from `M` to itself with a
map `g` onto the part `{t ≤ a} × M` of `[0, ∞) × M` which is a local diffeomorphism away from
the outgoing boundary of `C`, turns the out-collar of `C` upside down
(`g (C.outCollar (s, x)) = (a - s, x)` for small `s`) and restores the in-collar
(`g (C.inCollar p) = p` near the boundary).  Then every bordism `W` out of `M` is a gluing of `C`
with itself: squeeze `W` into itself along its in-collar, and put `C` into the room so made,
through `g` followed by the in-collar of `W`. -/
theorem exists_isGluing_of_chart_left (W : BordismB M N) (C : BordismB M M)
    (g : C.carrier → EuclideanHalfSpace 1 × M.carrier) {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ C.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ g w)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (x : M.carrier), 0 ≤ s → s < ε →
      g (C.outCollar (halfLineMk s, x)) = (halfLineMk (a - s), x))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (C.inCollar p) = p) :
    ∃ (j₁ : C.carrier → W.carrier) (j₂ : W.carrier → W.carrier), IsGluing C W W j₁ j₂ := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id ha
  have hΦ : Φ 0 = a := by rw [hΦ0 0 zero_le_one]; ring
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ.symm ▸ ha.le
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  have hc := W.isLocalDiffeomorph_inCollar
  have hinj := W.injective_inCollar
  obtain ⟨ε₁, hε₁, hout⟩ := hout
  obtain ⟨ε₂, hε₂, hin⟩ := hin
  have h5 : ∀ x, g (C.outCollar (halfLineMk 0, x)) = (halfLineMk a, x) := fun x => by
    rw [hout 0 x le_rfl hε₁, sub_zero]
  refine ⟨W.inCollar ∘ g, collarTwist W.inCollar Φ,
    IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact hc.contMDiff.continuous.comp hg
  · exact (contMDiff_collarTwist hc hinj Φ.contMDiff.contDiff hnn hΦR).continuous
  · exact hinj.comp hginj
  · exact injective_collarTwist hinj hnn hmono.injective.injOn
  · rw [union_comm]
    exact range_collarTwist_union_range_comp hinj Φ hmono ha hΦ hrange
  · intro w₁ w₂
    rw [Function.comp_apply, eq_comm, collarTwist_eq_comp_iff hinj Φ hmono ha hΦ hrange]
    constructor
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, hginj (h2.trans (h5 x).symm), h1⟩
    · rintro ⟨x, rfl, h1⟩
      exact ⟨x, h1, h5 x⟩
  · intro w hw
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier (hloc w hw) (hc (g w))
  · intro w hw
    exact isLocalDiffeomorphAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hw
  · intro x
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (W.inCollar ∘ fun p : ℝ × M.carrier => (halfLineMk (a + p.1), p.2)) (0, x) :=
      IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier
        (isLocalDiffeomorphAt_prod_halfLineMk_add (p := ((0 : ℝ), x)) (by simpa using ha)) (hc _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    have hev : ∀ᶠ p : ℝ × M.carrier in 𝓝 ((0 : ℝ), x), -ε₁ < p.1 ∧ p.1 < 1 :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by linarith) one_pos)
    filter_upwards [hev] with p hp
    change W.inCollar (halfLineMk (a + p.1), p.2) = bicollar C W _ _ p
    unfold bicollar
    split_ifs with hle
    · rw [Function.comp_apply, hout (-p.1) p.2 (by linarith) (by linarith)]
      congr 3
      ring
    · rw [collarTwist_apply hinj, halfLineMap_mk Φ (not_le.1 hle).le, hΦ0 _ hp.2.le]
      congr 3
      ring
  · exact ⟨ε₂, hε₂, fun p hp => congrArg W.inCollar (hin p hp)⟩
  · exact ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_right.1 W.disjoint_range ⟨p, rfl⟩ h) Φ⟩

end BordismB

end

end Unoriented
