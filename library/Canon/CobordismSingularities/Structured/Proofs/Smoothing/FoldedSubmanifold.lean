import Canon.CobordismSingularities.Proofs.Excision.AffineSlice

/-!
# Doubles are submanifolds when their parts in the orthant are

A family in `ℝ^N` that is symmetric in the first `c` coordinates and, within a width, kept by the
moves of each of them is a fibrewise submanifold as soon as it has charts at its points with
positive first coordinates: a point is carried there by reflections and by moves of its
coordinates that vanish.

## Main results

* `CobordismSingularities.StrataSmoothing.isFibrewiseSubmanifold_of_symmetric`
-/

open Set Filter Module Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {N : ℕ} {P : Type} [TopologicalSpace P] {d c : ℕ} {S : Set ((Fin N → ℝ) × P)} {D : Set P}
  {ε : P → ℝ}

/-- A symmetric family kept by the moves of its first coordinates near their hyperplanes is a
fibrewise submanifold when it has charts where these coordinates are positive. -/
theorem isFibrewiseSubmanifold_of_symmetric (hD : IsOpen D) (hdom : ∀ q ∈ S, q.2 ∈ D)
    (hε : ContinuousOn ε D) (hε0 : ∀ s ∈ D, 0 < ε s)
    (hflip : ∀ p : Fin N, (p : ℕ) < c → ∀ q ∈ S, (Function.update q.1 p (-(q.1 p)), q.2) ∈ S)
    (hslide : ∀ p : Fin N, (p : ℕ) < c → ∀ q ∈ S, |q.1 p| < ε q.2 → ∀ a, |a| < ε q.2 →
      (Function.update q.1 p a, q.2) ∈ S)
    (hchart : ∀ q ∈ S, (∀ p : Fin N, (p : ℕ) < c → 0 < q.1 p) →
      ∃ (Φ : OpenPartialHomeomorph ((Fin N → ℝ) × P) ((Fin N → ℝ) × P))
        (L : Submodule ℝ (Fin N → ℝ)),
        q ∈ Φ.source ∧ finrank ℝ L = d ∧ (∀ x ∈ Φ.source, (Φ x).2 = x.2) ∧
        IsSmoothAlongFibres (fun x ↦ (Φ x).1) Φ.source ∧
        IsSmoothAlongFibres (fun x ↦ (Φ.symm x).1) Φ.target ∧
        ∀ x ∈ Φ.source, (x ∈ S ↔ (Φ x).1 ∈ L)) :
    IsFibrewiseSubmanifold d S := by
  classical
  -- the part with positive coordinates
  let O : Set ((Fin N → ℝ) × P) := {q | ∀ p : Fin N, (p : ℕ) < c → 0 < q.1 p}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const ((continuous_apply p).comp continuous_fst)
  have hpos : IsFibrewiseSubmanifold d (S ∩ O) := by
    rintro q ⟨hq, hqO⟩
    obtain ⟨Φ, L, hqΦ, hL, hsnd, hs, hs', hmem⟩ := hchart q hq hqO
    exact ⟨Φ.restrOpen O hO, L, ⟨hqΦ, hqO⟩, hL, fun x hx ↦ hsnd x hx.1,
      hs.mono fun x hx ↦ hx.1, hs'.mono fun x hx ↦ hx.1,
      fun x hx ↦ (and_iff_left hx.2).trans (hmem x hx.1)⟩
  refine IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_
  obtain ⟨e, s⟩ := q
  have hsD : s ∈ D := hdom _ hq
  have hs0 : 0 < ε s := hε0 s hsD
  -- the reflections and moves that carry the point to positive coordinates
  let σ : Fin N → ℝ := fun p ↦ if (p : ℕ) < c ∧ e p < 0 then -1 else 1
  let a : Fin N → ℝ := fun p ↦ if (p : ℕ) < c ∧ e p = 0 then ε s / 2 else 0
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun p ↦ σ p • ContinuousLinearMap.proj (R := ℝ) p
  have hLapp : ∀ x p, L x p = σ p * x p := fun x p ↦ rfl
  have hLL : ∀ x, L (L x) = x := fun x ↦ funext fun p ↦ by
    rw [hLapp, hLapp, ← mul_assoc]
    simp only [σ]
    split_ifs <;> simp
  obtain ⟨hT, -⟩ := Excision.isFibrewiseSubmanifold_affineSlice (E := Fin N → ℝ)
    (G := Fin 0 → ℝ) (d' := d) hpos a L L hLL 0 rfl (fun _ ↦ rfl) isOpen_univ
    (fun x _ _ _ ↦ by rw [hLL]; abel) (fun _ _ _ ↦ mem_univ _)
    (fun _ _ _ w ↦ ⟨0, zero_mem _, Subsingleton.elim _ _⟩) (by simp)
  set T : Set ((Fin N → ℝ) × P) := {x | (a + L x.1, x.2) ∈ S ∩ O}
  -- near the point both mean the same
  let Good : Set ((Fin N → ℝ) × P) := {x | x.2 ∈ D ∧ ∀ p : Fin N, (p : ℕ) < c →
    (e p = 0 → |x.1 p| < ε x.2 ∧ |a p + x.1 p| < ε x.2 ∧ 0 < a p + x.1 p) ∧
    (e p < 0 → x.1 p < 0) ∧ (0 < e p → 0 < x.1 p)}
  have hGood : Good ∈ 𝓝 (e, s) := by
    have hεc : ContinuousAt (fun x : (Fin N → ℝ) × P ↦ ε x.2) (e, s) :=
      (hε.continuousAt (hD.mem_nhds hsD)).comp continuousAt_snd
    have hc : ∀ p, ContinuousAt (fun x : (Fin N → ℝ) × P ↦ x.1 p) (e, s) := fun p ↦
      ((continuous_apply p).comp continuous_fst).continuousAt
    refine inter_mem (continuousAt_snd.preimage_mem_nhds (hD.mem_nhds hsD))
      (eventually_all.2 fun p ↦ ?_ : ∀ᶠ x : (Fin N → ℝ) × P in 𝓝 (e, s), ∀ p : Fin N,
        (p : ℕ) < c → (e p = 0 → |x.1 p| < ε x.2 ∧ |a p + x.1 p| < ε x.2 ∧ 0 < a p + x.1 p) ∧
          (e p < 0 → x.1 p < 0) ∧ (0 < e p → 0 < x.1 p))
    by_cases hp : (p : ℕ) < c
    swap
    · exact Eventually.of_forall fun _ h ↦ absurd h hp
    rcases lt_trichotomy (e p) 0 with h | h | h
    · filter_upwards [(hc p).eventually_lt continuousAt_const h] with x hx _
      exact ⟨fun h' ↦ absurd h' h.ne, fun _ ↦ hx, fun h' ↦ absurd h' h.not_gt⟩
    · have hap : a p = ε s / 2 := if_pos ⟨hp, h⟩
      filter_upwards [(hc p).abs.eventually_lt hεc (by simpa [h] using hs0),
        ((hc p).const_add (a p)).abs.eventually_lt hεc
          (show |a p + e p| < ε s by rw [h, add_zero, hap, abs_of_pos (by linarith)]; linarith),
        continuousAt_const.eventually_lt ((hc p).const_add (a p))
          (show 0 < a p + e p by rw [h, add_zero, hap]; linarith)] with x h1 h2 h3 _
      exact ⟨fun _ ↦ ⟨h1, h2, h3⟩, fun h' ↦ absurd h' h.not_lt, fun h' ↦ absurd h' h.symm.not_lt⟩
    · filter_upwards [continuousAt_const.eventually_lt (hc p) h] with x hx _
      exact ⟨fun h' ↦ absurd h' h.ne', fun h' ↦ absurd h' h.not_gt, fun _ ↦ hx⟩
  have hiff : ∀ x ∈ Good, ((x ∈ S ↔ (a + L x.1, x.2) ∈ S) ∧ (a + L x.1, x.2) ∈ O) := by
    rintro ⟨x, t⟩ ⟨htD, hx⟩
    have hval : ∀ p : Fin N, (a + L x) p =
        if (p : ℕ) < c ∧ e p = 0 then a p + x p else if (p : ℕ) < c ∧ e p < 0 then -(x p)
        else x p := by
      intro p
      rw [Pi.add_apply, hLapp]
      simp only [a, σ]
      split_ifs with h1 h2 h3
      · exact absurd h1.2 h2.2.ne
      · simp
      · simp
      · simp
    refine ⟨?_, fun p hp ↦ ?_⟩
    · let f : Finset (Fin N) → Fin N → ℝ := fun A p ↦ if p ∈ A then (a + L x) p else x p
      suffices key : ∀ A, (x, t) ∈ S ↔ (f A, t) ∈ S by
        have := key Finset.univ
        rwa [show f Finset.univ = a + L x from funext fun p ↦ if_pos (Finset.mem_univ p)] at this
      intro A
      induction A using Finset.induction_on with
      | empty => simp [f]
      | insert p A hpA ih =>
        rw [ih]
        have hfp : f A p = x p := if_neg hpA
        have hins : f (insert p A) = Function.update (f A) p ((a + L x) p) := by
          funext q
          rcases eq_or_ne q p with rfl | hq
          · simp [f]
          · simp [f, hq]
        rw [hins, hval]
        split_ifs with h1 h2
        · obtain ⟨hb1, hb2, -⟩ := (hx p h1.1).1 h1.2
          refine ⟨fun hm ↦ hslide p h1.1 _ hm (by simpa [hfp] using hb1) _ hb2, fun hm ↦ ?_⟩
          have := hslide p h1.1 _ hm (by simpa using hb2) (x p) hb1
          rwa [Function.update_idem, ← hfp, Function.update_eq_self] at this
        · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
          · simpa [hfp] using hflip p h2.1 _ hm
          · have := hflip p h2.1 _ hm
            simp only [Function.update_idem, Function.update_self, neg_neg] at this
            rwa [← hfp, Function.update_eq_self] at this
        · rw [← hfp, Function.update_eq_self]
    · show 0 < (a + L x) p
      rw [hval]
      obtain ⟨h0, hn, hpp⟩ := hx p hp
      split_ifs with h1 h2
      · exact (h0 h1.2).2.2
      · exact neg_pos.2 (hn h2.2)
      · exact hpp ((not_lt.1 fun h ↦ h2 ⟨hp, h⟩).lt_of_ne fun h ↦ h1 ⟨hp, h.symm⟩)
  obtain ⟨W, hWG, hW, hqW⟩ := mem_nhds_iff.1 hGood
  have key : ∀ x ∈ W, (x ∈ S ↔ x ∈ T) := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hiff x (hWG hx)
    exact h1.trans (and_iff_left h2).symm
  exact ⟨T, W, hT, (key _ hqW).1 hq, hW, hqW, key⟩

end CobordismSingularities.StrataSmoothing
