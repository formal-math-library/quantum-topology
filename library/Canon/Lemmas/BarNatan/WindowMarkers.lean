/-
The arcs outside a window between its four points and the darts.
-/
import Canon.Lemmas.BarNatan.Markers
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The arcs outside a window

The markers of a drawing with two arcs inside a set are the darts and the four ends of those arcs.
From each marker the curve runs, outside the set and without a crossing, to one next marker, and
this is the same marker in a drawing with the same crossings whose stretches outside the set are
the same.

## Main definitions and results

* `BarNatan.IsNext`, with `BarNatan.IsNext.unique`, `BarNatan.IsNext.symm`;
* `BarNatan.exists_isNext`, `BarNatan.exists_isNext_of_follows`;
* `BarNatan.IsNext.markers`.
-/

open Set Filter ComplexCurve Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing
open scoped Topology

noncomputable section

namespace BarNatan

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {K : Set ℂ}
  {p w : Fin 4 → ℂ} {out : Fin 4 → Bool} {τ : Fin 4 → Fin 4} {D : Type*}
  (S : A.ArcsIn K p w out τ) (e : D ≃ P.Dart)

/-- The curve of an end or dart. -/
def markComp : Fin 4 ⊕ D → Fin k := Sum.elim S.comp fun d => A.comp (e d)

/-- The parameter of an end or dart. -/
def markPar : Fin 4 ⊕ D → ℝ := Sum.elim S.par fun d => A.par (e d)

/-- The direction away from the set, or from the crossing. -/
def markOut (out : Fin 4 → Bool) (o : P.Orientation) (e : D ≃ P.Dart) : Fin 4 ⊕ D → Bool :=
  Sum.elim out fun d => o.out (e d)

/-- The curve runs from the marker `z` to the marker `z'` outside the set without a crossing, at
the length `L`. -/
structure IsNext (z z' : Fin 4 ⊕ D) (L : ℝ) : Prop where
  pos : 0 < L
  out_eq : markOut out o e z' = !markOut out o e z
  sameParam : SameParam (markComp S e z') (markComp S e z) (markPar S e z')
    (markPar S e z + dirSgn (markOut out o e z) * L)
  isSimple : ∀ θ ∈ Ioo 0 L,
    A.IsSimple (markComp S e z) (markPar S e z + dirSgn (markOut out o e z) * θ)
  notMem : ∀ θ ∈ Ioo 0 L,
    A.curve (markComp S e z) (markPar S e z + dirSgn (markOut out o e z) * θ) ∉ K

/-- An end is a simple point. -/
theorem isSimple_end (q : Fin 4) : A.IsSimple (S.comp q) (S.par q) := by
  simpa using S.isSimple q 0 ⟨le_rfl, (S.len_pos q).le⟩

variable (hK : IsClosed K) (hp : ∀ q, p q ∈ frontier K) (hinj : Function.Injective p)

include hK hp in
/-- A marker is at a crossing or in the set. -/
theorem not_isSimple_and_notMem (z : Fin 4 ⊕ D) :
    ¬ (A.IsSimple (markComp S e z) (markPar S e z) ∧
      A.curve (markComp S e z) (markPar S e z) ∉ K) := by
  rintro ⟨h1, h2⟩
  rcases z with q | d
  · exact h2 (S.point q ▸ hK.frontier_subset (hp q) :)
  · exact A.not_isSimple_par _ h1

include hinj in
/-- An end is the only marker at its point. -/
theorem eq_inl_of_sameParam {z : Fin 4 ⊕ D} {q : Fin 4}
    (h : SameParam (markComp S e z) (S.comp q) (markPar S e z) (S.par q)) : z = .inl q := by
  rcases z with q' | d
  · refine congrArg Sum.inl (hinj ?_)
    rw [← S.point q', ← S.point q]
    exact A.curve_eq_of_sameParam h
  · exact absurd ((isSimple_end S q).of_sameParam h) (A.not_isSimple_par (e d))

include hinj in
/-- A marker is known by its parameter point and direction. -/
theorem eq_of_sameParam_mark {z z' : Fin 4 ⊕ D}
    (h : SameParam (markComp S e z) (markComp S e z') (markPar S e z) (markPar S e z'))
    (ho : markOut out o e z = markOut out o e z') : z = z' := by
  rcases z' with q | d'
  · exact eq_inl_of_sameParam S e hinj h
  rcases z with q | d
  · exact (eq_inl_of_sameParam S e hinj h.symm).symm
  · exact congrArg Sum.inr (e.injective (Markers.dart_eq_of_sameParam A h ho))

/-- A point strictly inside an arc in the set is no marker. -/
theorem not_sameParam_mem_arc (hp : ∀ q, p q ∈ frontier K) (z : Fin 4 ⊕ D) {q : Fin 4} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (S.len q)) :
    ¬ SameParam (markComp S e z) (S.comp q) (markPar S e z)
      (S.par q - dirSgn (out q) * θ) := by
  intro h
  rcases z with q' | d
  · refine (hp q').2 ?_
    rw [← S.point q']
    exact (A.curve_eq_of_sameParam h).symm ▸ S.mem_interior q θ hθ
  · exact A.not_isSimple_par (e d) ((S.isSimple q θ (Ioo_subset_Icc_self hθ)).of_sameParam h)

include S in
/-- The point of a dart is off the set. -/
theorem point_notMem (d : P.Dart) : A.point d ∉ K := fun h => by
  obtain ⟨q, θ, hθ, hs⟩ := S.covers _ _ h
  exact A.not_isSimple_par d ((S.isSimple q θ hθ).of_sameParam hs)

include hK hp in
/-- The next marker and its distance are unique. -/
theorem IsNext.unique {z z' z'' : Fin 4 ⊕ D} {L L' : ℝ} (hinj : Function.Injective p)
    (h : IsNext S e z z' L) (h' : IsNext S e z z'' L') : z' = z'' ∧ L = L' := by
  have key : ∀ {z' z'' : Fin 4 ⊕ D} {L L' : ℝ}, IsNext S e z z' L → IsNext S e z z'' L' →
      ¬ L < L' := by
    intro z' z'' L L' h h' hlt
    refine not_isSimple_and_notMem S e hK hp z'
      ⟨(h'.isSimple L ⟨h.pos, hlt⟩).of_sameParam h.sameParam, ?_⟩
    rw [A.curve_eq_of_sameParam h.sameParam]
    exact h'.notMem L ⟨h.pos, hlt⟩
  have hL : L = L' := le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))
  subst hL
  exact ⟨eq_of_sameParam_mark S e hinj (h.sameParam.trans h'.sameParam.symm)
    (h.out_eq.trans h'.out_eq.symm), rfl⟩

/-- The marker before the next marker is the marker itself. -/
theorem IsNext.symm {z z' : Fin 4 ⊕ D} {L : ℝ} (h : IsNext S e z z' L) :
    IsNext S e z' z L := by
  obtain ⟨hc, m, hm⟩ := h.sameParam
  have hsh : ∀ θ, SameParam (markComp S e z') (markComp S e z)
      (markPar S e z' + dirSgn (markOut out o e z') * θ)
      (markPar S e z + dirSgn (markOut out o e z) * (L - θ)) := fun θ => by
    refine ⟨hc, m, ?_⟩
    rw [h.out_eq, dirSgn_not]
    linarith
  refine ⟨h.pos, by rw [h.out_eq, Bool.not_not], ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · simpa using (hsh L).symm
  · exact (h.isSimple (L - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩).of_sameParam (hsh θ)
  · rw [A.curve_eq_of_sameParam (hsh θ)]
    exact h.notMem (L - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

variable (hcross : ∀ i t, ¬ A.IsSimple i t → ∃ d, SameParam (A.comp d) i (A.par d) t)

include hp hinj hcross in
/-- **From every marker the curve runs to a next one.** -/
theorem exists_isNext [Finite D] (z : Fin 4 ⊕ D) : ∃ z' L, IsNext S e z z' L := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set s := dirSgn (markOut out o e z) with hs
  have hs1 : s = 1 ∨ s = -1 := by
    rcases Bool.eq_false_or_eq_true (markOut out o e z) with h | h <;> simp [hs, h, dirSgn]
  set i := markComp S e z
  let δ : Fin 4 ⊕ D → ℝ := fun y =>
    toIocMod Real.two_pi_pos 0 (s * (markPar S e y - markPar S e z))
  have hδs : ∀ y, markComp S e y = i →
      SameParam (markComp S e y) i (markPar S e y) (markPar S e z + s * δ y) := fun y hy => by
    have h := self_sub_toIocMod_eq_mul Real.two_pi_pos 0 (s * (markPar S e y - markPar S e z))
    rcases hs1 with h1 | h1 <;> simp only [δ] <;> rw [h1] at h ⊢
    · exact ⟨hy, toIocDiv Real.two_pi_pos 0 (1 * (markPar S e y - markPar S e z)), by linarith⟩
    · exact ⟨hy, -toIocDiv Real.two_pi_pos 0 (-1 * (markPar S e y - markPar S e z)),
        by push_cast; linarith⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (Finset.univ.filter fun y => markComp S e y = i).exists_min_image δ
    ⟨z, by simp [i]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₀ hmin
  set L := δ y₀
  have hIoc : ∀ y, δ y ∈ Ioc 0 (0 + 2 * Real.pi) := fun y => toIocMod_mem_Ioc _ _ _
  -- no marker before `L`
  have hfirst : ∀ y θ, 0 < θ → θ < L →
      ¬ SameParam (markComp S e y) i (markPar S e y) (markPar S e z + s * θ) := by
    rintro y θ h0 h1 ⟨hc, m, hm⟩
    have he : δ y = θ := by
      refine (toIocMod_eq_iff Real.two_pi_pos).2 ⟨⟨h0, by linarith [(hIoc y₀).2]⟩, ?_⟩
      rcases hs1 with h | h <;> rw [h] at hm ⊢
      · exact ⟨m, by rw [zsmul_eq_mul]; linarith⟩
      · exact ⟨-m, by rw [zsmul_eq_mul]; push_cast; linarith⟩
    linarith [hmin y hc]
  have hsimple : ∀ θ ∈ Ioo 0 L, A.IsSimple i (markPar S e z + s * θ) := fun θ hθ => by
    by_contra hns
    obtain ⟨d, hd⟩ := hcross _ _ hns
    exact hfirst (.inr (e.symm d)) θ hθ.1 hθ.2 (by simpa [markComp, markPar] using hd)
  have hnotMem : ∀ θ ∈ Ioo 0 L, A.curve i (markPar S e z + s * θ) ∉ K := by
    intro θ hθ hK'
    obtain ⟨q, θ', hθ', hc, m, hm⟩ := S.covers _ _ hK'
    rcases hθ'.1.eq_or_lt with rfl | h0
    · exact hfirst (.inl q) θ hθ.1 hθ.2 ⟨hc.symm, -m, by
        push_cast; simp only [markPar, Sum.elim_inl] at hm ⊢; linarith⟩
    rcases hθ'.2.eq_or_lt with rfl | h1
    · exact hfirst (.inl (τ q)) θ hθ.1 hθ.2
        ((S.sameParam_pair q).trans ⟨hc.symm, -m, by
          push_cast; simp only [markPar] at hm ⊢; linarith⟩)
    by_cases ho : out q = markOut out o e z
    · -- the other end of the arc is behind
      have hsq : dirSgn (out q) = s := by rw [hs, ho]
      obtain ⟨hc', m', hm'⟩ := S.sameParam_pair q
      rw [hsq] at hm hm'
      rcases lt_trichotomy (S.len q - θ') θ with h | h | h
      · refine hfirst (.inl (τ q)) (θ - (S.len q - θ')) (by linarith) (by linarith [hθ.2])
          ⟨hc'.trans hc.symm, m' - m, ?_⟩
        simp only [markPar, Sum.elim_inl] at hm ⊢
        push_cast; linarith
      · have hz : z = .inl (τ q) := eq_inl_of_sameParam S e hinj
          ⟨hc.trans hc'.symm, m - m', by push_cast; rw [← h] at hm; linarith⟩
        subst hz
        simp only [markOut, Sum.elim_inl, S.out_pair] at ho
        exact Bool.not_ne_self _ ho.symm
      · refine not_sameParam_mem_arc S e hp z (θ := θ' + θ) ⟨by linarith [hθ.1], by linarith⟩
          ⟨hc, m, ?_⟩
        rw [hsq]
        linarith
    · have hsq : dirSgn (out q) = -s := by
        rw [hs, ← dirSgn_not, Bool.eq_not_of_ne ho]
      rw [hsq] at hm
      rcases lt_trichotomy θ' θ with h | h | h
      · refine hfirst (.inl q) (θ - θ') (by linarith) (by linarith [hθ.2]) ⟨hc.symm, -m, ?_⟩
        simp only [markPar, Sum.elim_inl] at hm ⊢
        push_cast; linarith
      · have hz : z = .inl q := eq_inl_of_sameParam S e hinj
          ⟨hc, m, by rw [h] at hm; linarith⟩
        subst hz
        exact ho rfl
      · refine not_sameParam_mem_arc S e hp z (θ := θ' - θ) ⟨by linarith, by linarith [hθ.1]⟩
          ⟨hc, m, ?_⟩
        rw [hsq]
        linarith
  -- the direction at the end
  have hend := hδs y₀ hy₀
  rcases y₀ with q | d
  · have ho : out q = !markOut out o e z := by
      refine Bool.eq_not_of_ne fun ho => ?_
      set ε := min (S.len q) L / 2 with hε
      have hpos : 0 < min (S.len q) L := lt_min (S.len_pos q) (hIoc (.inl q)).1
      have h1 := min_le_left (S.len q) L
      have h2 := min_le_right (S.len q) L
      obtain ⟨hc, m, hm⟩ := hend
      refine hnotMem (L - ε) ⟨by linarith, by linarith⟩ ?_
      rw [A.curve_eq_of_sameParam (j := S.comp q) (t := S.par q - dirSgn (out q) * ε) ?_]
      · exact interior_subset (S.mem_interior q ε ⟨by linarith, by linarith⟩)
      · refine ⟨hc.symm, -m, ?_⟩
        rw [ho]
        simp only [markPar, Sum.elim_inl] at hm ⊢
        push_cast
        linarith
    exact ⟨.inl q, L, (hIoc _).1, ho, hend, hsimple, hnotMem⟩
  · by_cases ho : o.out (e d) = !markOut out o e z
    · exact ⟨.inr d, L, (hIoc _).1, ho, hend, hsimple, hnotMem⟩
    · refine ⟨.inr (e.symm (P.opp (e d))), L, (hIoc _).1, ?_, ?_, hsimple, hnotMem⟩
      · simp only [markOut, Sum.elim_inr, Equiv.apply_symm_apply, o.out_opp]
        cases h : o.out (e d) <;> cases h' : markOut out o e z <;>
          simp_all [markOut]
      · show SameParam (A.comp (e (e.symm (P.opp (e d))))) _ (A.par (e (e.symm (P.opp (e d))))) _
        rw [e.apply_symm_apply, A.comp_opp, A.par_opp]
        exact hend

section Follows

variable {P' : RawPD} {o' : P'.Orientation} {k' : ℕ} {B : P'.ComplexDrawing o' k'}
  {w' : Fin 4 → ℂ} {τ' : Fin 4 → Fin 4} (S' : B.ArcsIn K p w' out τ') (e' : D ≃ P'.Dart)
  (hout : ∀ d, o'.out (e' d) = o.out (e d)) (hpoint : ∀ d, B.point (e' d) = A.point (e d))
  (hdir : ∀ d, ∃ r : ℝ, 0 < r ∧ B.dir (e' d) = r * A.dir (e d))

include hpoint hdir in
/-- A branch of the second drawing at a marker, in the direction of the first, is the marker. -/
theorem sameParam_mark_of_follows (z : Fin 4 ⊕ D) {j : Fin k'} {u : ℝ}
    (hu : B.curve j u = A.curve (markComp S e z) (markPar S e z))
    (hv : ∃ c : ℝ, 0 < c ∧ B.velocity j u = c * A.velocity (markComp S e z) (markPar S e z)) :
    SameParam j (markComp S' e' z) u (markPar S' e' z) := by
  rcases z with q | d
  · refine isSimple_end S' q j u (hu.trans ?_)
    exact (S.point q).trans (S'.point q).symm
  · obtain ⟨c, hc, hv⟩ := hv
    obtain ⟨r, hr, hd⟩ := hdir d
    rcases B.sameParam_of_curve_eq (e' d) j u (hu.trans (hpoint d).symm) with h | h
    · exact h
    have h1 := B.cross_dir_pos (e' d)
    have hB : B.dir (P'.rot (e' d)) =
        (o'.sgn (P'.rot (e' d)) * (c * (o.sgn (e d)))) * A.dir (e d) := by
      show (o'.sgn (P'.rot (e' d)) : ℂ) * B.velocity _ _ = _
      rw [← B.velocity_eq_of_sameParam h, hv]
      show _ = _ * ((o.sgn (e d) : ℂ) * A.velocity _ _)
      have hsq : (o.sgn (e d) : ℂ) * o.sgn (e d) = 1 := by
        rw [← Complex.ofReal_mul, o.sgn_mul_self, Complex.ofReal_one]
      simp only [markComp, markPar, Sum.elim_inr]
      linear_combination
        (-(o'.sgn (P'.rot (e' d)) : ℂ) * c * A.velocity (A.comp (e d)) (A.par (e d))) * hsq
    rw [hd, hB, cross_real_mul_left, show ((o'.sgn (P'.rot (e' d)) : ℂ) *
      ((c : ℂ) * (o.sgn (e d) : ℂ))) = ((o'.sgn (P'.rot (e' d)) * (c * o.sgn (e d)) : ℝ) : ℂ) by
        push_cast; ring, cross_swap, cross_real_mul_left] at h1
    have h2 : cross (A.dir (e d)) (A.dir (e d)) = 0 := by
      have := cross_swap (A.dir (e d)) (A.dir (e d))
      linarith
    rw [h2] at h1
    simp at h1

include hp hout hpoint hdir in
/-- **The next marker of a drawing that follows is the same**, and the points between are points
between in the first drawing, run through in the same direction. -/
theorem exists_isNext_of_follows (hf : A.Follows B K)
    (hcross' : ∀ i t, ¬ B.IsSimple i t → ∃ d, SameParam (B.comp d) i (B.par d) t)
    {z z' : Fin 4 ⊕ D} {L : ℝ} (h : IsNext S e z z' L) :
    ∃ L', IsNext S' e' z z' L' ∧ ∀ θ ∈ Ioo 0 L', ∃ θ₀ ∈ Ioo 0 L,
      B.curve (markComp S' e' z) (markPar S' e' z + dirSgn (markOut out o e z) * θ) =
          A.curve (markComp S e z) (markPar S e z + dirSgn (markOut out o e z) * θ₀) ∧
        ∃ c : ℝ, 0 < c ∧
          B.velocity (markComp S' e' z) (markPar S' e' z + dirSgn (markOut out o e z) * θ) =
            c * A.velocity (markComp S e z)
              (markPar S e z + dirSgn (markOut out o e z) * θ₀) := by
  have hso : ∀ y, markOut out o' e' y = markOut out o e y := fun y => by
    rcases y with q | d
    exacts [rfl, hout d]
  have hstop : ∀ y, A.curve (markComp S e y) (markPar S e y) ∉ interior K := fun y => by
    rcases y with q | d
    · exact S.point q ▸ (hp q).2
    · exact fun hm => point_notMem S (e d) (interior_subset hm)
  set s := dirSgn (markOut out o e z) with hs
  set t₀ := markPar S e z with ht₀
  set i := markComp S e z
  set t₁ := t₀ + s * L with ht₁
  have hs1 : s = 1 ∨ s = -1 := by
    rcases Bool.eq_false_or_eq_true (markOut out o e z) with h | h <;> simp [hs, h, dirSgn]
  have hinside : ∀ t ∈ Icc (min t₀ t₁) (max t₀ t₁), t = t₀ ∨ t = t₁ ∨
      ∃ θ ∈ Ioo 0 L, t = t₀ + s * θ := by
    intro t ht
    rcases eq_or_ne t t₀ with h0 | h0
    · exact .inl h0
    rcases eq_or_ne t t₁ with h1 | h1
    · exact .inr (.inl h1)
    refine .inr (.inr ⟨s * (t - t₀), ?_, by rw [← mul_assoc]; rcases hs1 with h | h <;> simp [h]⟩)
    rcases hs1 with hh | hh
    · rw [ht₁, hh, min_eq_left (by linarith [h.pos]), max_eq_right (by linarith [h.pos])] at ht
      rw [ht₁, hh] at h1
      rw [hh]
      constructor
      · linarith [ht.1.lt_of_ne (Ne.symm h0)]
      · linarith [ht.2.lt_of_ne h1]
    · rw [ht₁, hh, min_eq_right (by linarith [h.pos]), max_eq_left (by linarith [h.pos])] at ht
      rw [ht₁, hh] at h1
      rw [hh]
      constructor
      · linarith [ht.2.lt_of_ne h0]
      · linarith [ht.1.lt_of_ne (Ne.symm h1)]
  obtain ⟨j, ψ, hψc, hψm, hψ⟩ := hf i (min t₀ t₁) (max t₀ t₁) min_le_max fun t ht => by
    rcases hinside t ht with rfl | rfl | ⟨θ, hθ, rfl⟩
    · exact hstop z
    · rw [← A.curve_eq_of_sameParam h.sameParam]
      exact hstop z'
    · exact fun hm => h.notMem θ hθ (interior_subset hm)
  have hm₀ : t₀ ∈ Icc (min t₀ t₁) (max t₀ t₁) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hm₁ : t₁ ∈ Icc (min t₀ t₁) (max t₀ t₁) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hloc₀ : SameParam j (markComp S' e' z) (ψ t₀) (markPar S' e' z) :=
    sameParam_mark_of_follows S e S' e' hpoint hdir z (hψ t₀ hm₀).1 (hψ t₀ hm₀).2
  have hloc₁ : SameParam j (markComp S' e' z') (ψ t₁) (markPar S' e' z') := by
    refine sameParam_mark_of_follows S e S' e' hpoint hdir z' ?_ ?_
    · exact (hψ t₁ hm₁).1.trans (A.curve_eq_of_sameParam h.sameParam).symm
    · obtain ⟨c, hc, hv⟩ := (hψ t₁ hm₁).2
      exact ⟨c, hc, hv.trans (by rw [A.velocity_eq_of_sameParam h.sameParam])⟩
  set L' := s * (ψ t₁ - ψ t₀) with hL'
  have hL'0 : 0 < L' := by
    rcases hs1 with hh | hh
    · have := hψm hm₀ hm₁ (show t₀ < t₁ by rw [ht₁, hh]; linarith [h.pos])
      rw [hL', hh]; linarith
    · have := hψm hm₁ hm₀ (show t₁ < t₀ by rw [ht₁, hh]; linarith [h.pos])
      rw [hL', hh]; linarith
  obtain ⟨hc₀, m₀, hm0⟩ := hloc₀
  have hshift : ∀ θ, SameParam (markComp S' e' z) j (markPar S' e' z + s * θ) (ψ t₀ + s * θ) :=
    fun θ => ⟨hc₀.symm, -m₀, by push_cast; linarith⟩
  have hinterior : ∀ θ ∈ Ioo 0 L', ∃ θ₀ ∈ Ioo 0 L,
      B.curve j (ψ t₀ + s * θ) = A.curve i (t₀ + s * θ₀) ∧
        ∃ c : ℝ, 0 < c ∧
          B.velocity j (ψ t₀ + s * θ) = c * A.velocity i (t₀ + s * θ₀) := by
    intro θ hθ
    rcases hs1 with hh | hh
    · have hle : t₀ ≤ t₁ := by rw [ht₁, hh]; linarith [h.pos]
      rw [min_eq_left hle, max_eq_right hle] at hψc hψ
      rw [hL', hh] at hθ
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo hle hψc
        (show ψ t₀ + 1 * θ ∈ Ioo (ψ t₀) (ψ t₁) from ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      rw [ht₁, hh] at ht
      refine ⟨t - t₀, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hh, ← hte, one_mul (t - t₀), add_sub_cancel]
      exact hψ t (Ioo_subset_Icc_self (by rw [ht₁, hh]; exact ht))
    · have hle : t₁ ≤ t₀ := by rw [ht₁, hh]; linarith [h.pos]
      rw [min_eq_right hle, max_eq_left hle] at hψc hψ
      rw [hL', hh] at hθ
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo hle hψc
        (show ψ t₀ + -1 * θ ∈ Ioo (ψ t₁) (ψ t₀) from ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      rw [ht₁, hh] at ht
      refine ⟨t₀ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [hh, ← hte, show t₀ + -1 * (t₀ - t) = t by ring]
      exact hψ t (Ioo_subset_Icc_self (by rw [ht₁, hh]; exact ht))
  refine ⟨L', ⟨hL'0, by rw [hso, hso]; exact h.out_eq, ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩,
    fun θ hθ => ?_⟩
  · rw [hso, ← hs]
    refine (hloc₁.symm.trans ?_).trans (hshift L').symm
    refine ⟨rfl, 0, ?_⟩
    rw [hL', ← mul_assoc]
    rcases hs1 with hh | hh <;> simp [hh]
  · rw [hso, ← hs]
    refine IsSimple.of_sameParam ?_ (hshift θ)
    obtain ⟨θ₀, hθ₀, heq, -⟩ := hinterior θ hθ
    by_contra hns
    obtain ⟨d', hd'⟩ := hcross' _ _ hns
    obtain ⟨d, rfl⟩ := e'.surjective d'
    have h1 : A.curve (A.comp (e d)) (A.par (e d)) = A.curve i (t₀ + s * θ₀) :=
      ((hpoint d).symm.trans (B.curve_eq_of_sameParam hd')).trans heq
    exact A.not_isSimple_par (e d)
      ((h.isSimple θ₀ hθ₀).of_sameParam (h.isSimple θ₀ hθ₀ _ _ h1))
  · rw [hso, ← hs, B.curve_eq_of_sameParam (hshift θ)]
    obtain ⟨θ₀, hθ₀, heq, -⟩ := hinterior θ hθ
    rw [heq]
    exact h.notMem θ₀ hθ₀
  · rw [B.curve_eq_of_sameParam (hshift θ), B.velocity_eq_of_sameParam (hshift θ)]
    exact hinterior θ hθ

end Follows

/-- The markers of a drawing with two arcs in a set, the arcs given by the next markers. -/
def IsNext.markers {next : Fin 4 ⊕ D → Fin 4 ⊕ D} {dist : Fin 4 ⊕ D → ℝ}
    (h : ∀ z, IsNext S e z (next z) (dist z)) (hK : IsClosed K) (hp : ∀ q, p q ∈ frontier K)
    (hinj : Function.Injective p) (hτ : Function.Involutive τ) :
    Markers A next (Sum.map τ id) where
  comp := markComp S e
  par := markPar S e
  out := markOut out o e
  len := dist
  back := Sum.elim S.len fun _ => 0
  dart d := .inr (e.symm d)
  involutive_arc z := (IsNext.unique S e hK hp hinj (h (next z)) ((h z).symm)).1
  involutive_seam := by rintro (q | d); exacts [congrArg Sum.inl (hτ q), rfl]
  len_pos z := (h z).pos
  len_arc z := (IsNext.unique S e hK hp hinj (h (next z)) ((h z).symm)).2
  out_arc z := (h z).out_eq
  sameParam_arc z := (h z).sameParam
  isSimple_arc z := (h z).isSimple
  back_pos := by
    rintro (q | d) hz
    exacts [S.len_pos q, absurd rfl hz]
  out_seam := by
    rintro (q | d) hz
    exacts [S.out_pair q, absurd rfl hz]
  sameParam_seam := by
    rintro (q | d) hz
    exacts [S.sameParam_pair q, absurd rfl hz]
  isSimple_seam := by
    rintro (q | d) hz θ hθ
    exacts [S.isSimple q θ hθ, absurd rfl hz]
  seam_dart _ := rfl
  exists_dart := by
    rintro (q | d) hz
    · refine absurd (S.out_pair q) ?_
      rw [show τ q = q from Sum.inl_injective hz]
      exact (Bool.not_ne_self _).symm
    · exact ⟨e d, congrArg Sum.inr (e.symm_apply_apply d)⟩
  comp_dart d := congrArg A.comp (e.apply_symm_apply d)
  par_dart d := congrArg A.par (e.apply_symm_apply d)
  out_dart d := congrArg o.out (e.apply_symm_apply d)
  eq_of_mem_arc := by
    rintro z (q | d) hw θ hθ hs
    swap
    · exact absurd rfl hw
    rcases hθ.1.eq_or_lt with rfl | h0
    · rw [mul_zero, add_zero] at hs
      exact .inl (eq_inl_of_sameParam S e hinj hs.symm).symm
    rcases hθ.2.eq_or_lt with rfl | h1
    · exact .inr (eq_inl_of_sameParam S e hinj ((h z).sameParam.trans hs.symm)).symm
    refine absurd ?_ ((h z).notMem θ ⟨h0, h1⟩)
    rw [← A.curve_eq_of_sameParam hs]
    exact (S.point q).symm ▸ hK.frontier_subset (hp q)
  eq_of_mem_seam := by
    rintro (q₀ | d) (q | d') hz hw θ hθ hs
    all_goals first | exact absurd rfl hz | exact absurd rfl hw | skip
    rcases hθ.1.eq_or_lt with rfl | h0
    · rw [mul_zero, sub_zero] at hs
      exact .inl (eq_inl_of_sameParam S e hinj hs.symm).symm
    rcases hθ.2.eq_or_lt with rfl | h1
    · exact .inr (eq_inl_of_sameParam S e hinj (z := Sum.inl (τ q₀))
        ((S.sameParam_pair q₀).trans hs.symm)).symm
    exact absurd hs (not_sameParam_mem_arc S e hp (.inl q) ⟨h0, h1⟩)

end BarNatan

end
