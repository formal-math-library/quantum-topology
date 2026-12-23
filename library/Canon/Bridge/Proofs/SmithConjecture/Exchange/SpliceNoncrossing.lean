/-
The paths of a splice do not cross.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Potential

/-!
# Paths of a splice do not cross

The potential of the orbit of an end under pieces and turns counts the two ends of its path along
each edge and is alike at the two ends of every other path, so the ends of two paths do not
interleave on the rim.

## Main results

* `SmithConjecture.Exchange.Splice.exists_potential`: potentials of paths.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a b : Finset V × ℤ → ZMod 2} {F : Finset V}

open Classical in
/-- **Potentials of paths**: a function of the points of the triangle that counts the two ends of
the path along each edge and is alike at the two ends of every other path. -/
theorem Splice.exists_potential (h : Splice P t Q s γ a b) (hF : F ∈ K.triangles) {e : End V}
    (he : e ∈ endsOf P a Q b) (heF : endEdge e ⊆ F) :
    ∃ φ : (V → ℝ) → ZMod 2,
      (∀ lo hi : V, lo < hi → {lo, hi} ⊆ F → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (∀ u, u = e ∨ u = h.farEnd hF e → endEdge u = {lo, hi} → endPlace t s u ≠ τ) →
        φ (location {lo, hi} τ) = φ (Pi.single lo 1) +
          ((if endEdge e = {lo, hi} ∧ endPlace t s e < τ then 1 else 0) +
            if endEdge (h.farEnd hF e) = {lo, hi} ∧ endPlace t s (h.farEnd hF e) < τ
              then 1 else 0)) ∧
      ∀ u ∈ endsOf P a Q b, endEdge u ⊆ F → u ≠ e → u ≠ h.farEnd hF e →
        φ (location (endEdge (h.farEnd hF u)) (endPlace t s (h.farEnd hF u))) =
          φ (location (endEdge u) (endPlace t s u)) := by
  obtain ⟨hα, hne⟩ := h.piece_spec hF
  set X : {d // d ∈ dartsIn P a Q b γ F} := endIn he heF
  have hfix : turnIn X = X := Subtype.ext (turn_eq_self.2 ⟨e, rfl⟩)
  set g := turnIn ∘ h.piece hF with hg
  let W : Dart V → ZMod 2 := fun d => if ∃ k, (g^[k] X).1 = d then 1 else 0
  have back : ∀ {m y}, g^[m] y = X → ∃ k, g^[k] X = y := by
    intro m y hm
    have hpos : 0 < Function.minimalPeriod g y := Function.minimalPeriod_pos_of_mem_periodicPts
      (mem_periodicPts_end hα turnIn_turnIn y)
    refine ⟨Function.minimalPeriod g y * m - m, ?_⟩
    rw [← hm, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hpos)]
    exact (Function.isPeriodicPt_minimalPeriod g y).mul_const m
  have orbit : ∀ {d}, (∃ k, g^[k] X = d) → (∃ k, g^[k] X = turnIn d) ∧
      ∃ k, g^[k] X = h.piece hF d := by
    rintro d ⟨k, rfl⟩
    exact ⟨back (iterate_turn hα turnIn_turnIn hfix k).1,
      back (iterate_turn hα turnIn_turnIn hfix k).2⟩
  have hWpiece : ∀ d : {d // d ∈ dartsIn P a Q b γ F}, W (h.piece hF d).1 = W d.1 := fun d => by
    refine if_congr ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩ rfl rfl
    · obtain ⟨j, hj⟩ := (orbit ⟨k, Subtype.ext hk⟩).2
      exact ⟨j, by rw [hj, hα d]⟩
    · obtain ⟨j, hj⟩ := (orbit ⟨k, Subtype.ext hk⟩).2
      exact ⟨j, congrArg Subtype.val hj⟩
  have hWturn : ∀ d, W (turn d) = W d := fun d => by
    refine if_congr ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩ rfl rfl
    · obtain ⟨j, hj⟩ := (orbit ⟨k, rfl⟩).1
      exact ⟨j, (congrArg Subtype.val hj).trans ((congrArg turn hk).trans (turn_turn d))⟩
    · obtain ⟨j, hj⟩ := (orbit ⟨k, rfl⟩).1
      exact ⟨j, (congrArg Subtype.val hj).trans (congrArg turn hk)⟩
  let U : Node V → ZMod 2 := fun n => W (.inl n)
  let U' : Node V → ZMod 2 := fun n => W (.inr n)
  have hU : ∀ y, (F, y) ∈ P.arcs → ∀ n ∈ arcNodes P t Q s γ a F y,
      U (pieceEnd P t Q s γ a F n) = U n := fun y hy n hn =>
    hWpiece ⟨.inl n, Finset.inl_mem_disjSum.2 ((mem_nodesIn_iff h.locus.isMateClosed.subset).2
      (by rw [nodeRep_eq hy hn]; exact ⟨hy, hn⟩)).1⟩
  have hU' : ∀ z, (F, z) ∈ Q.arcs → ∀ n ∈ arcNodes Q s P t (γ.image flipPair) b F z,
      U' (pieceEnd Q s P t (γ.image flipPair) b F n) = U' n := fun z hz n hn =>
    hWpiece ⟨.inr n, Finset.inr_mem_disjSum.2
      ((mem_nodesIn_iff (h.setting.isMateClosed_flip h.locus.isMateClosed).subset).2
        (by rw [nodeRep_eq hz hn]; exact ⟨hz, hn⟩)).1⟩
  have hturn : ∀ c ∈ γ, U' (.inr (flipPair c)) = U (.inr c) := fun c _ =>
    hWturn (.inl (.inr c))
  -- the weighted ends are the two ends of the path
  have hends : ∀ u ∈ endsOf P a Q b, endEdge u ⊆ F →
      (W (endDart u) = 1 ↔ u = e ∨ u = h.farEnd hF e) := by
    intro u hu huF
    have hinj : Function.Injective (endDart (V := V)) :=
      Sum.inl_injective.sumMap Sum.inl_injective
    simp only [W, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    constructor
    · rintro ⟨k, hk⟩
      rcases eq_or_eq_otherEnd hα hne turnIn_turnIn hfix (k := k)
        (Subtype.ext (turn_eq_self.2 ⟨u, hk.symm⟩)) with e' | e'
      · exact Or.inl (hinj (by rw [← hk, e']; rfl))
      · exact Or.inr (hinj (by rw [← hk, e', h.endDart_farEnd hF he heF]))
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨_, (h.endDart_farEnd hF he heF).symm⟩
  refine ⟨potential P t Q s γ a b U U' F, fun lo hi hlt hsub τ hτ hoff => ?_,
    fun u hu huF hue huf => ?_⟩
  · have zero : ∀ u : End V, endEdge u = {lo, hi} → endPlace t s u = τ →
        u ∈ endsOf P a Q b → W (endDart u) = 0 := fun u h₁ h₂ hu =>
      ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_right fun h1 =>
        hoff u ((hends u hu (h₁ ▸ hsub)).1 h1) h₁ h₂
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rw [h.potential_location hU hU' hturn hF hlt hsub hτ
      (fun x hx h₁ h₂ => by
        rcases two (a x) with e' | e'
        · simp [weightEnd, e']
        · exact mul_eq_zero_of_right _ (zero (.inl x) h₁ h₂
            (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx, e'⟩))))
      (fun x hx h₁ h₂ => by
        rcases two (b x) with e' | e'
        · simp [weightEnd, e']
        · exact mul_eq_zero_of_right _ (zero (.inr x) h₁ h₂
            (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hx, e'⟩))))]
    congr 1
    have hsum : (∑ x ∈ P.pts with x.1 = {lo, hi} ∧ t x < τ, weightEnd a U x) +
        ∑ x ∈ Q.pts with x.1 = {lo, hi} ∧ s x < τ, weightEnd b U' x =
        ∑ u ∈ endsOf P a Q b with endEdge u = {lo, hi} ∧ endPlace t s u < τ, W (endDart u) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, endsOf, Finset.sum_disjSum,
        Finset.sum_filter, Finset.sum_filter]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_)
        (Finset.sum_congr rfl fun x _ => ?_)
      · rcases two (a x) with e' | e'
        · simp [weightEnd, e']
        · simp [weightEnd, e', endEdge, endPlace, endDart, U]
          congr
      · rcases two (b x) with e' | e'
        · simp [weightEnd, e']
        · simp [weightEnd, e', endEdge, endPlace, endDart, U']
          congr
    obtain ⟨⟨hfar, hfarF⟩, hfe, -⟩ := h.farEnd_spec hF he heF
    rw [hsum, Finset.sum_filter, ← Finset.sum_subset
      (show ({e, h.farEnd hF e} : Finset (End V)) ⊆ endsOf P a Q b by
        simp [Finset.insert_subset_iff, he, hfar])
      (fun u hu hn => by
        split_ifs with hh
        · refine (two _).resolve_right fun h1 => hn ?_
          simpa using (hends u hu (hh.1 ▸ hsub)).1 h1
        · rfl),
      Finset.sum_pair hfe.symm, (hends e he heF).2 (Or.inl rfl),
      (hends _ hfar hfarF).2 (Or.inr rfl)]
  · let Φ : Dart V → ZMod 2 := fun d =>
      if W d = 0 then potential P t Q s γ a b U U' F (dartPoint P t Q s d) else 0
    have h0 : W (endDart u) = 0 := ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_right
      fun h1 => ((hends u hu huF).1 h1).elim hue huf
    have h0' : W (endDart (h.farEnd hF u)) = 0 := by
      rw [h.walk_invariant hF W hWpiece (fun d _ => hWturn d) hu huF, h0]
    have key := h.walk_invariant hF Φ (fun d => ?_) (fun d hd => ?_) hu huF
    · simp only [Φ, h0, h0', if_true] at key
      rcases u with x | x <;> rcases hfar' : h.farEnd hF _ with y | y <;>
        simp only [hfar'] at key ⊢ <;> exact key
    · simp only [Φ, hWpiece d]
      by_cases hd : W d.1 = 0
      swap
      · simp [hd]
      rw [if_pos hd, if_pos hd]
      obtain ⟨n | n, hmem⟩ := d
      · exact h.potential_piece hU' hturn hF (Finset.inl_mem_disjSum.1 hmem) hd
          ((hWpiece ⟨_, hmem⟩).trans hd)
      · have hback : ∀ c ∈ γ.image flipPair, U (.inr (flipPair c)) = U' (.inr c) := fun c _ =>
          (hWturn (.inl (.inr (flipPair c)))).symm
        have := h.symm.potential_piece (U := U') (U' := U) ?_ hback hF
          (Finset.inr_mem_disjSum.1 hmem) hd ((hWpiece ⟨_, hmem⟩).trans hd)
        · rwa [potential_symm hturn, potential_symm hturn] at this
        · rw [Finset.image_image, show (flipPair ∘ flipPair : ArcPair V → ArcPair V) = id from rfl,
            Finset.image_id]
          exact hU
    · simp only [Φ, hWturn d]
      split_ifs
      · exact potential_congr fun v hv => h.dartPoint_turn hd hv
      · rfl

end SmithConjecture.Exchange
