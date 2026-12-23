/-
The regions and free curves at the two arcs inside a window.
-/
import Canon.Lemmas.BarNatan.WindowMarkers
import Canon.Lemmas.Diagram.Raw.Drawing.RegionPoints

/-!
# The two arcs inside a window

For a drawing with two arcs inside a set, the markers being the four ends and the darts, the
regions next to the ends are those of the points between them on the frontier.  A curve through
the set either carries darts or is a free curve, and then the ends on it lie on one curve of
markers and its two regions are on the two sides of the arc at each of them.

## Main results

* `BarNatan.notMem_support_of_mem_frontier`;
* `BarNatan.right_next_port`, `BarNatan.right_port`;
* `BarNatan.exists_port_of_free`, `BarNatan.rel_of_free`, `BarNatan.exists_dart_or_free`,
  `BarNatan.right_pair_free`.
-/

open Set Filter ComplexCurve Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing
open scoped Topology

noncomputable section

namespace BarNatan

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {K : Set ℂ}
  {p w : Fin 4 → ℂ} {out : Fin 4 → Bool} {τ : Fin 4 → Fin 4} {D : Type*} [Finite D]
  (S : A.ArcsIn K p w out τ) (e : D ≃ P.Dart)

omit [Finite D] in
include S in
/-- A point of the frontier other than the four ends is off the drawing. -/
theorem notMem_support_of_mem_frontier {x : ℂ} (hK : IsClosed K) (hx : x ∈ frontier K)
    (hne : ∀ q, x ≠ p q) : x ∉ A.support := by
  rintro ⟨i, t, rfl⟩
  obtain ⟨q, θ, hθ, hs⟩ := S.covers i t (hK.frontier_subset hx)
  rcases hθ.1.eq_or_lt with rfl | h0
  · rw [mul_zero, sub_zero] at hs
    exact hne q ((A.curve_eq_of_sameParam hs).trans (S.point q))
  rcases hθ.2.eq_or_lt with rfl | h1
  · exact hne (τ q) ((A.curve_eq_of_sameParam (hs.trans (S.sameParam_pair q).symm)).trans
      (S.point _))
  · exact hx.2 (A.curve_eq_of_sameParam hs ▸ S.mem_interior q θ ⟨h0, h1⟩)

variable {next : Fin 4 ⊕ D → Fin 4 ⊕ D} {dist : Fin 4 ⊕ D → ℝ}
  (h : ∀ z, IsNext S e z (next z) (dist z)) (hK : IsClosed K) (hp : ∀ q, p q ∈ frontier K)
  (hinj : Function.Injective p) (hτ : Function.Involutive τ)
  {ι : Type} {L : ℕ} (N : A.PartData ι L)

omit [Finite D] in
include S in
theorem seam_port_ne (q : Fin 4) : Sum.map τ id (Sum.inl q : Fin 4 ⊕ D) ≠ Sum.inl q := fun he => by
  have := S.out_pair q
  rw [show τ q = q from Sum.inl_injective he] at this
  exact Bool.not_ne_self _ this.symm

omit [Finite D] in
/-- **The region at an end**, seen from outside along the arc that runs into the set there, is
that of the point after it on the frontier. -/
theorem right_next_port (q : Fin 4) :
    (IsNext.markers S e h hK hp hinj hτ).right N (next (Sum.inl q)) =
      fun i => N.partWinding i (w q) := by
  obtain ⟨θ, hθ, v, hv, hS⟩ := S.right q
  set t := S.par q - dirSgn (out q) * θ with ht
  set δ := min θ (S.len q - θ)
  have hδ : 0 < δ := lt_min hθ.1 (by linarith [hθ.2])
  have hs1 : dirSgn (out q) = 1 ∨ dirSgn (out q) = -1 := by cases out q <;> simp [dirSgn]
  have hsim : ∀ u ∈ Ioo (t - δ) (t + δ), A.IsSimple (S.comp q) u := fun u hu => by
    have h1 := min_le_left θ (S.len q - θ)
    have h2 := min_le_right θ (S.len q - θ)
    rcases hs1 with hh | hh <;> rw [hh] at ht
    · have := S.isSimple q (S.par q - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rwa [hh, one_mul, sub_sub_cancel] at this
    · have := S.isSimple q (u - S.par q) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [hh, neg_mul, one_mul, sub_neg_eq_add, add_sub_cancel] at this
  obtain ⟨ε, ⟨C, hC, hCA, hxC, hwC⟩, hoff, hval⟩ := (hS.and (N.eventually_eq_rightValue hsim
    (t := t) (t' := t) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (s := -dirSgn (out q)) (neg_ne_zero.2 (dirSgn_ne_zero _)) (w := v)
    (by push_cast; exact hv))).exists
  rw [← (IsNext.markers S e h hK hp hinj hτ).right_eq_back N (z := Sum.inl q)
    (seam_port_ne S q) (θ := θ) (Ioo_subset_Icc_self hθ) |>.2]
  refine hval.symm.trans (N.partWinding_eq_of_isPreconnected hC (fun i => ?_) hxC hwC)
  exact disjoint_left.2 fun y hy hy' => hCA hy (N.partSet_subset_support i hy')

include hτ in
omit [Finite D] in
/-- Seen from outside along the arc that leaves at an end, it is that of the point before it. -/
theorem right_port (q : Fin 4) (hnb : τ q = q - 1 ∨ τ q = q + 1) :
    (IsNext.markers S e h hK hp hinj hτ).right N (Sum.inl q) =
      fun i => N.partWinding i (w (q - 1)) := by
  rw [← (IsNext.markers S e h hK hp hinj hτ).right_arc_seam N (z := Sum.inl q) (seam_port_ne S q)]
  show (IsNext.markers S e h hK hp hinj hτ).right N (next (Sum.inl (τ q))) = _
  rw [right_next_port S e h hK hp hinj hτ N]
  rcases hnb with h1 | h1
  · rw [h1]
  · obtain ⟨C, hC, hCA, h2, h3⟩ := S.middle (q + 1) (q - 1)
      (fun he => absurd (he.symm.trans (show τ (q + 1) = q by rw [← h1, hτ]))
        ((by decide : ∀ x : Fin 4, x + 1 + 1 ≠ x) q))
      (fun he => absurd ((hτ (q - 1)).symm.trans ((congrArg τ he).trans (by
        rw [sub_add_cancel, h1]))) ((by decide : ∀ x : Fin 4, x - 1 ≠ x + 1) q))
    rw [h1]
    refine N.partWinding_eq_of_isPreconnected hC (fun i => ?_) h2 h3
    exact disjoint_left.2 fun y hy hy' => hCA hy (N.partSet_subset_support i hy')

omit [Finite D] in
/-- A free curve through the set has an end on it. -/
theorem exists_port_of_free {j : Fin L} {t : ℝ} (ht : A.curve (N.free j) t ∈ K) :
    ∃ q, S.comp q = N.free j := by
  obtain ⟨q, θ, -, hc, -⟩ := S.covers _ _ ht
  exact ⟨q, hc.symm⟩

/-- The ends on one free curve lie on one curve of markers. -/
theorem rel_of_free {j : Fin L} {q q' : Fin 4} (hq : S.comp q = N.free j)
    (hq' : S.comp q' = N.free j) :
    (IsNext.markers S e h hK hp hinj hτ).Rel (Sum.inl q) (Sum.inl q') := by
  obtain ⟨m, hm⟩ := exists_int_gt
    (-(dirSgn (out q) * (S.par q' - S.par q)) / (2 * Real.pi))
  set Θ := dirSgn (out q) * (S.par q' - S.par q) + m * (2 * Real.pi) with hΘ
  have hΘ0 : 0 ≤ Θ := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 hm
    linarith
  refine (IsNext.markers S e h hK hp hinj hτ).rel_of_simple (z := Sum.inl q) (w := Sum.inl q')
      (seam_port_ne S q') hΘ0 ?_
    fun θ _ => ?_
  · show SameParam (S.comp q') (S.comp q) (S.par q') (S.par q + dirSgn (out q) * Θ)
    refine ⟨hq'.trans hq.symm, ?_⟩
    rcases Bool.eq_false_or_eq_true (out q) with ho | ho <;> simp only [hΘ, ho, dirSgn,
      Bool.false_eq_true, if_true, if_false]
    · exact ⟨-m, by push_cast; ring⟩
    · exact ⟨m, by ring⟩
  · show A.IsSimple (S.comp q) _
    rw [hq]
    exact N.isSimple_free j _

/-- **A curve of markers carries a dart or is a free curve.** -/
theorem exists_dart_or_free (hfree : ∀ i, (∀ d, A.comp d ≠ i) → ∃ j, N.free j = i)
    (z : Fin 4 ⊕ D) :
    (∃ d, (IsNext.markers S e h hK hp hinj hτ).Rel z ((IsNext.markers S e h hK hp hinj hτ).dart d))
        ∨ ∃ q j, z = Sum.inl q ∧ N.free j = S.comp q := by
  refine ((IsNext.markers S e h hK hp hinj hτ).exists_dart_or_isSimple z).imp id fun hsim => ?_
  rcases z with q | d
  · obtain ⟨j, hj⟩ := hfree (S.comp q) fun d hd => A.not_isSimple_par d (hd ▸ hsim (A.par d))
    exact ⟨q, j, rfl, hj⟩
  · exact absurd (hsim (A.par (e d))) (A.not_isSimple_par (e d))

variable [DecidableEq ι] [Finite ι]

omit [Finite D] in
/-- On the two sides of the arc at an end of a free curve are its two regions. -/
theorem right_pair_free {q : Fin 4} {j : Fin L} (hq : S.comp q = N.free j) :
    s((IsNext.markers S e h hK hp hinj hτ).right N (Sum.inl q),
        (IsNext.markers S e h hK hp hinj hτ).right N (next (Sum.inl q))) =
      s(N.innerValue j, N.outerValue j) := by
  rw [(IsNext.markers S e h hK hp hinj hτ).right_arc N (Sum.inl q)]
  show s(N.rightValue (S.comp q) _ _, N.rightValue (S.comp q) _ _) = _
  rw [hq]
  exact N.rightValue_free_pair j _ (dirSgn_ne_zero _)

end BarNatan

end
