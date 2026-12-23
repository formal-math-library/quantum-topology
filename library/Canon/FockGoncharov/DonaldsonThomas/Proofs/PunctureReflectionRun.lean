/-
The simple reflections at a puncture are runs.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.ReflectionRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerCycle
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.ReflectedSystem
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FanPotential
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PunctureFan

/-!
# Simple reflections at a puncture are runs

In a triangulation without self-folded faces and without loop at a puncture `p`, the transposition
of two neighbouring levels at `p` is the run along the cycle of the inner vertices of that level,
followed by the exchange of its first two vertices.  The exception is `m = 2` with two faces glued
along all three sides, where a vertex is the apex at every arrow of the cycle.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isTrackedRun_weylImage_swap`.
-/

open Cluster FockGoncharov Surface Finset
open scoped Manifold

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M} {F E : Type*} [Fintype F]
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **A simple reflection at a puncture is a run** in a triangulation without loop there. -/
theorem isTrackedRun_weylImage_swap [DecidableEq P] (hT : ∀ f, Function.Injective (T.side f))
    {p : P} (hp : (p : M) ∉ TopManifold.boundary 2 M)
    (hloop : ∀ f k l, cornerPoint T (f, k) = p → cornerPoint T (f, l) = p → k = l)
    (hexc : m = 2 → ∀ f f', f ≠ f' → ¬ ∀ k, ∃ l, T.IsMate (f, k) (f', l)) {j : ℕ} (hj : j + 1 < m) :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) =>
      IsWeylImage (Pi.mulSingle p (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩)) L L' := by
  obtain ⟨N, c, hfan, hat⟩ := exists_punctureFan hT hp hloop
  obtain ⟨hN, hper, hmate, hinj⟩ := id hfan
  have hexc' : ¬(m = 2 ∧ N = 2 ∧ T.IsMate ((c 0).1, (c 0).2 + 1) ((c 1).1, (c 1).2 + 1)) := by
    rintro ⟨hm, rfl, hfar⟩
    have h1 := hmate 1
    rw [show c (1 + 1) = c 0 from hper 0] at h1
    refine hexc hm (c 0).1 (c 1).1 (hfan.face_succ_ne 0).symm fun k => ?_
    rcases eq_or_eq_add_one_or_eq_add_two (c 0).2 k with rfl | rfl | rfl
    exacts [⟨_, h1.symm⟩, ⟨_, hfar⟩, ⟨_, hmate 0⟩]
  set w := m - (j + 1) with hwdef
  have hw : j + w + 1 = m := by omega
  have hw0 : 0 < w := by omega
  obtain ⟨n, hn⟩ : ∃ n, N * w = n + 2 := ⟨N * w - 2, by
    have := Nat.mul_le_mul hN hw0
    omega⟩
  have hi : 0 < j + 1 := j.succ_pos
  choose d hd hprod using fun x => hfan.exists_isCycleWeight_prod_fanFactor hw hi hj hexc' x
  have hfinite : Finite (InnerVertex T.side m) := by
    unfold InnerVertex
    infer_instance
  refine isTrackedRun_of_cycle (v := hfan.levelVertex hi hj) (n := n) (d := d)
    (by rw [← hn]; exact hfan.isMutationCycle hi hj) (fun x => by rw [← hn]; exact hd x) ?_ ?_
  · obtain ⟨q, hq, hreg⟩ := exists_polynomial_isRegularFamily (T := T) m (show 0 < m by omega)
    refine ⟨q, hq, fun K _ _ x hx hxq L hL => ?_⟩
    obtain ⟨G, hG⟩ := exists_centreFlags T L
    exact exists_isWeylImage (hreg K x hx hxq L hL G hG) hG _
  · intro K _ _ x L L' hL hW
    obtain ⟨a, r, ha, hgap, hrec, hperiod, hnew⟩ :=
      exists_reflection hw hw0 (by omega) hper hmate hinj hat hp hW hL
    have step : ∀ i, r i - r (i + 1) =
        x (hfan.levelVertex hi hj (i + 1)) * (r (i + 1) - r (i + 2)) := fun i => by
      obtain ⟨q, q₀, q₁, q₂, hq⟩ :=
        (hfan.isAtCorner_iff_eq_levelVertex hi hj _ (i + 1)).2 rfl
      refine hrec _ i _ q hq.symm q₀ ?_ ?_
      · rw [q₁, ← hwdef]
        have := Nat.mod_lt (i + 1) hw0
        omega
      · rw [q₂, ← hwdef]
        exact Nat.div_add_mod' (i + 1) w
    have hL' : ∀ i, r (i + (n + 2)) = a * r i := fun i => hn ▸ hperiod i
    refine ⟨a, r, sub_ne_zero.1 (hgap 0), fun i _ => step i, ?_, by simpa using hL' 0,
      fun _ hr => ?_⟩
    · have h := step (n + 1)
      have e1 := hL' 1
      have e0 := hL' 0
      rw [zero_add] at e0
      rw [show 1 + (n + 2) = n + 1 + 2 by omega] at e1
      rw [h, show hfan.levelVertex hi hj (n + 1 + 1) = hfan.levelVertex hi hj 0 by
        rw [show n + 1 + 1 = n + 2 from rfl, ← hn]
        exact (hfan.periodic_levelVertex hi hj).eq, e0, e1]
      ring
    · have hr' : ∀ i, r i ≠ 0 := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          rcases Nat.lt_or_ge i (n + 2) with h | h
          · exact hr i h.le
          · obtain ⟨i, rfl⟩ : ∃ i', i = i' + (n + 2) := ⟨i - (n + 2), by omega⟩
            rw [hL']
            exact mul_ne_zero ha (ih i (by omega))
      convert hnew hr' using 1
      funext y
      rw [reflectedValue, ← hn]
      refine congrArg (x y * ·) ?_
      convert hprod y K r using 1

end GarsideBaxter.DonaldsonThomas
