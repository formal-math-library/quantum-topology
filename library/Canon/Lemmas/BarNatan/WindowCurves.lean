/-
Potentials and closed curves of the markers of a window.
-/
import Canon.Lemmas.BarNatan.RegionCocycle
import Canon.Lemmas.BarNatan.WindowSeams

/-!
# Cycles and closed curves at a window

Let the markers be the ends of the two arcs in a window and the darts.  A function on them that
is constant along the curves and bounds at every crossing is, with values on the free curves that
avoid the window, made of the differences of a function on the regions of the drawing.  The
closed curves of markers are the free curves through the window.

## Main results

* `BarNatan.exists_seam_potential`, `BarNatan.exists_loopEquiv`.
-/

open Set Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

noncomputable section

namespace BarNatan

/-- Equal pairs have equal sums. -/
theorem add_eq_add_of_pair_eq {α : Type*} {a b c d : α} (f : α → ZMod 2) (h : s(a, b) = s(c, d)) :
    f a + f b = f c + f d := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, add_comm _ _]

/-- A free curve runs to the same regions at all its points. -/
theorem rightValue_free_eq {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}
    {ι : Type} {L : ℕ} (N : A.PartData ι L) (j : Fin L) (t t' : ℝ) {s : ℝ} (hs : s ≠ 0) :
    N.rightValue (N.free j) t s = N.rightValue (N.free j) t' s :=
  N.rightValue_eq_of_simple (a := min t t' - 1) (b := max t t' + 1)
    (fun u _ => N.isSimple_free j u)
    ⟨by linarith [min_le_right t t'], by linarith [le_max_right t t']⟩
    ⟨by linarith [min_le_left t t'], by linarith [le_max_left t t']⟩ (mul_self_pos.2 hs)

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {K : Set ℂ}
  {p w : Fin 4 → ℂ} {out : Fin 4 → Bool} {τ : Fin 4 → Fin 4} {D : Type*} [Finite D]
  (S : A.ArcsIn K p w out τ) (e : D ≃ P.Dart)
  {next : Fin 4 ⊕ D → Fin 4 ⊕ D} {dist : Fin 4 ⊕ D → ℝ}
  (h : ∀ z, IsNext S e z (next z) (dist z)) (hK : IsClosed K) (hp : ∀ q, p q ∈ frontier K)
  (hinj : Function.Injective p) (hτ : Function.Involutive τ)
  {ι : Type} [DecidableEq ι] [Finite ι] {L : ℕ} (N : A.PartData ι L)
  (hfree : ∀ i, (∀ d, A.comp d ≠ i) → ∃ j, N.free j = i)

include hfree in
/-- **A cycle constant along the curves of markers bounds.** -/
theorem exists_seam_potential
    (hpot : ∀ z : P.Dart → ZMod 2, (∀ d, z (P.edge d) = z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∀ m : Fin L → ZMod 2, ∃ f : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → ZMod 2,
        (∀ d, f (N.sideValue d) + f (N.sideValue (P.edge d)) = z d) ∧
          ∀ j, f (N.innerValue j) + f (N.outerValue j) = m j)
    (z : Fin 4 ⊕ D → ZMod 2) (hz : ∀ x, z (next x) = z x)
    (hzτ : ∀ q, z (Sum.inl (τ q)) = z (Sum.inl q))
    (hsum : ∀ c, ∑ i : ZMod 4, z (Sum.inr (e.symm (c, i))) = 0) (m : Fin L → ZMod 2) :
    ∃ f : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → ZMod 2,
      (∀ x, f ((IsNext.markers S e h hK hp hinj hτ).right N x) +
          f ((IsNext.markers S e h hK hp hinj hτ).right N (next x)) = z x) ∧
      ∀ j, (∀ t, A.curve (N.free j) t ∉ K) →
        f (N.innerValue j) + f (N.outerValue j) = m j := by
  classical
  have := Fintype.ofFinite D
  have hzb : ∀ x, z (Sum.map τ id x) = z x := by
    rintro (q | d)
    exacts [hzτ q, rfl]
  have hrel : ∀ {x y}, (IsNext.markers S e h hK hp hinj hτ).Rel x y → z x = z y := fun hxy =>
    (IsNext.markers S e h hK hp hinj hτ).apply_eq_of_rel hz hzb hxy
  let m' : Fin L → ZMod 2 := fun j =>
    if hq : ∃ q, S.comp q = N.free j then z (Sum.inl hq.choose) else m j
  obtain ⟨f, hf, hfl⟩ := hpot (fun d => z ((IsNext.markers S e h hK hp hinj hτ).dart d))
    (fun d => by
    refine (hrel ?_).symm
    exact (IsNext.markers S e h hK hp hinj hτ).through_dart d ▸ curveSetoid_through _ _
        ((IsNext.markers S e h hK hp hinj hτ).seam_dart d)) hsum m'
  refine ⟨f, fun x => ?_, fun j hj => ?_⟩
  · rcases exists_dart_or_free S e h hK hp hinj hτ N hfree x with ⟨d, hd⟩ | ⟨q, j, rfl, hq⟩
    · have h1 := (IsNext.markers S e h hK hp hinj hτ).sides_eq_of_rel N hd
      have h2 : s((IsNext.markers S e h hK hp hinj hτ).right N x,
          (IsNext.markers S e h hK hp hinj hτ).right N (next x)) =
          s(N.sideValue d, N.sideValue (P.edge d)) := by
        rw [← (IsNext.markers S e h hK hp hinj hτ).right_dart N d,
          ← (IsNext.markers S e h hK hp hinj hτ).left_dart N d]
        unfold Markers.sides at h1
        split_ifs at h1 <;> obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1 <;>
          dsimp only at h3 h4 <;> rw [h3, h4]
        all_goals first | rfl | exact Sym2.eq_swap
      rw [add_eq_add_of_pair_eq f h2, hf]
      exact (hrel hd).symm
    · rw [add_eq_add_of_pair_eq f (right_pair_free S e h hK hp hinj hτ N hq.symm), hfl]
      have hex : ∃ q, S.comp q = N.free j := ⟨q, hq.symm⟩
      simp only [m', dif_pos hex]
      exact hrel (rel_of_free S e h hK hp hinj hτ N hex.choose_spec hq.symm)
  · rw [hfl]
    refine dif_neg ?_
    rintro ⟨q, hq⟩
    refine hj (S.par q) ?_
    rw [← hq, S.point]
    exact hK.frontier_subset (hp q)

/-- A closed curve of markers. -/
abbrev MarkerLoop : Type _ := ClosedCurve (IsNext.markers S e h hK hp hinj hτ).involutive_arc
    (IsNext.markers S e h hK hp hinj hτ).involutive_seam

omit [DecidableEq ι] [Finite ι] in
include hfree in
/-- On a closed curve of markers there are only ends, on one free curve. -/
theorem exists_free_of_markerLoop (c : MarkerLoop S e h hK hp hinj hτ) {x : Fin 4 ⊕ D}
    (hx : Quotient.mk _ x = c.1) : ∃ q j, x = Sum.inl q ∧ N.free j = S.comp q :=
  (exists_dart_or_free S e h hK hp hinj hτ N hfree x).resolve_left fun ⟨d, hd⟩ =>
    c.2 ((IsNext.markers S e h hK hp hinj hτ).dart d) ((Quotient.sound hd).symm.trans hx)
        ((IsNext.markers S e h hK hp hinj hτ).seam_dart d)

omit [DecidableEq ι] [Finite ι] in
include hfree in
/-- **The closed curves of markers are the free curves through the window.** -/
theorem exists_loopEquiv :
    ∃ E : {j : Fin L // ∀ t, A.curve (N.free j) t ∉ K} ⊕ MarkerLoop S e h hK hp hinj hτ ≃ Fin L,
      (∀ j, E (Sum.inl j) = j.1) ∧
      (∀ (c : MarkerLoop S e h hK hp hinj hτ) (q : Fin 4), Quotient.mk _ (Sum.inl q) = c.1 →
        N.free (E (Sum.inr c)) = S.comp q) ∧
      ∀ (c : MarkerLoop S e h hK hp hinj hτ) (x : Fin 4 ⊕ D), Quotient.mk _ x = c.1 →
        ∃ q, x = Sum.inl q := by
  classical
  have hex : ∀ c : MarkerLoop S e h hK hp hinj hτ, ∃ j,
      ∀ q, Quotient.mk _ (Sum.inl q) = c.1 → N.free j = S.comp q := by
    intro c
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.1
    obtain ⟨q, j, rfl, hq⟩ := exists_free_of_markerLoop S e h hK hp hinj hτ N hfree c hx
    exact ⟨j, fun q' hq' =>
      hq.trans ((IsNext.markers S e h hK hp hinj hτ).comp_eq_of_rel (Quotient.exact (hx.trans
          hq'.symm)))⟩
  choose φ hφ using hex
  have hrep : ∀ c, ∃ q, Quotient.mk _ (Sum.inl q) = (c : MarkerLoop S e h hK hp hinj hτ).1 := by
    intro c
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.1
    obtain ⟨q, -, rfl, -⟩ := exists_free_of_markerLoop S e h hK hp hinj hτ N hfree c hx
    exact ⟨q, hx⟩
  have hport : ∀ c, ∃ t, A.curve (N.free (φ c)) t ∈ K := fun c => by
    obtain ⟨q, hq⟩ := hrep c
    refine ⟨S.par q, ?_⟩
    rw [hφ c q hq, S.point]
    exact hK.frontier_subset (hp q)
  refine ⟨Equiv.ofBijective (Sum.elim Subtype.val φ) ⟨?_, fun j => ?_⟩, fun _ => rfl, hφ,
    fun c x hx => ?_⟩
  · rintro (j | c) (j' | c') he <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (Subtype.ext he)
    · obtain ⟨t, ht⟩ := hport c'
      exact absurd (he ▸ ht) (j.2 t)
    · obtain ⟨t, ht⟩ := hport c
      exact absurd (he.symm ▸ ht) (j'.2 t)
    · obtain ⟨q, hq⟩ := hrep c
      obtain ⟨q', hq'⟩ := hrep c'
      refine congrArg Sum.inr (Subtype.ext ?_)
      rw [← hq, ← hq']
      exact Quotient.sound (rel_of_free S e h hK hp hinj hτ N (hφ c q hq).symm
        ((hφ c' q' hq').symm.trans (congrArg N.free he.symm)))
  · by_cases hj : ∀ t, A.curve (N.free j) t ∉ K
    · exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩
    push Not at hj
    obtain ⟨t, ht⟩ := hj
    obtain ⟨q, hq⟩ := exists_port_of_free S N ht
    refine ⟨Sum.inr ⟨Quotient.mk _ (Sum.inl q), fun x hx hxx => ?_⟩, N.free_injective ?_⟩
    · obtain ⟨d, rfl⟩ := (IsNext.markers S e h hK hp hinj hτ).exists_dart x hxx
      have h1 := (IsNext.markers S e h hK hp hinj hτ).comp_eq_of_rel (Quotient.exact hx)
      exact N.comp_ne_free d j (((IsNext.markers S e h hK hp hinj hτ).comp_dart d).symm.trans
          (h1.trans hq))
    · exact (hφ _ q rfl).trans hq
  · obtain ⟨q, -, hq, -⟩ := exists_free_of_markerLoop S e h hK hp hinj hτ N hfree c hx
    exact ⟨q, hq⟩

end BarNatan

end
