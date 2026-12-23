/-
A face of a drawing with all its sides in a compact set.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace

/-!
# A face enclosed by arcs in a compact set

Let the arcs along the sides of a face lie in a compact set that does not separate the plane.  The
flow that jumps at these sides winds about no point outside the set.  So when the face has a side
with another face beyond it and the next dart leads out of the set, the region of the face is
different from the outer one and from every region next to the drawing at a point outside the set.

## Main results

* `Diagram.RawPD.ComplexDrawing.PartData.sideValue_ne_of_enclosed`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

theorem arcSet_subset_edgeSet {d : P.Dart} (hd : o.out d = true) :
    A.arcSet d ⊆ A.edgeSet d := by
  rintro _ ⟨t, ht, rfl⟩
  rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d hd).le)] at ht
  refine ⟨t - A.par d, ⟨sub_nonneg.2 ht.1, ?_⟩, by simp [arcPoint, o.sgn_of_out hd]⟩
  rw [len, if_pos hd]
  exact sub_le_iff_le_add'.2 ht.2

theorem edgeSet_edge_subset (d : P.Dart) : A.edgeSet (P.edge d) ⊆ A.edgeSet d := by
  rintro _ ⟨θ, hθ, rfl⟩
  rw [A.len_edge] at hθ
  refine ⟨A.len d - θ, ⟨sub_nonneg.2 hθ.2, sub_le_self _ hθ.1⟩, ?_⟩
  have h := A.arcPoint_edge d (A.len d - θ)
  rw [sub_sub_cancel] at h
  exact h.symm

namespace PartData

variable {ι : Type} [DecidableEq ι] [Finite ι] {L : ℕ} (M : A.PartData ι L)

/-- **A face enclosed by arcs in a compact set has a region of its own.** -/
theorem sideValue_ne_of_enclosed {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    (face : P.Dart → Prop) (hface : ∀ e, face (P.rot (P.edge e)) ↔ face e)
    (hpiece : ∀ e e', face e → face e' → M.piece e.1 = M.piece e'.1)
    (hin : ∀ e, face e → A.edgeSet e ⊆ K) {d : P.Dart} (hd : face d) (hne : ¬ face (P.edge d))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len (P.rot d))) (hout : A.arcPoint (P.rot d) θ ∉ K) :
    M.sideValue d ≠ 0 ∧
      (∀ x, (∃ θ ∈ Ioo 0 (A.len x), A.arcPoint x θ ∉ K) → M.sideValue x ≠ M.sideValue d) ∧
      ∀ j, (∃ t, A.curve (M.free j) t ∉ K) →
        M.innerValue j ≠ M.sideValue d ∧ M.outerValue j ≠ M.sideValue d := by
  classical
  set φ : P.Dart → ℤ := fun e => if face e then 1 else 0 with hφ
  set z : P.Dart → ℤ := fun e => φ (P.edge e) - φ e with hzdef
  set i := M.piece d.1
  have hφface : ∀ e, φ (P.rot (P.edge e)) = φ e := fun e => if_congr (hface e) rfl rfl
  have hsupp : ∀ e, z e ≠ 0 → face e ∨ face (P.edge e) := fun e he => by
    by_contra h
    obtain ⟨h₁, h₂⟩ := not_or.1 h
    exact he (by simp [hzdef, hφ, h₁, h₂])
  have hz : P.IsFlowOn M.piece i z := by
    refine ⟨fun e => by simp [hzdef, P.edge_edge], fun c => ?_, fun e he => ?_⟩
    · simp only [hzdef, Finset.sum_sub_distrib]
      rw [sub_eq_zero, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun s => φ (c, s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 := hφface (P.edge (c, s))
      rw [P.edge_edge] at h1
      exact h1.symm
    · rcases hsupp e he with h | h
      · exact hpiece e d h hd
      · exact (M.isPieceMap.edge e).symm.trans (hpiece _ d h hd)
  -- no winding about a point outside
  have hzero : ∀ q, q ∉ K → M.partWinding (.inl i) q z = 0 := by
    intro q hq
    have hfar : ∀ᶠ y in Bornology.cobounded ℂ, y ∉ K ∧ A.windingNumber z y = 0 :=
      (show ∀ᶠ y in Bornology.cobounded ℂ, y ∉ K from hK.isBounded).and
        (A.eventually_windingNumber_eq_zero.mono fun y hy => hy z hz.1 hz.2.1)
    obtain ⟨y, hy, hy0⟩ := hfar.exists
    show A.pieceWinding M.piece i q z = 0
    rw [pieceWinding, if_pos hz, windingNumber_eq_of_isPreconnected hz.1 hz.2.1 hKc
      (fun e he hze => disjoint_left.2 fun p hp hpe => hp ?_) hq hy, hy0]
    rcases hsupp e hze with h | h
    · exact hin e h (arcSet_subset_edgeSet he hpe)
    · refine hin _ h ?_
      have := edgeSet_edge_subset (A := A) (P.edge e)
      rw [P.edge_edge] at this
      exact this (arcSet_subset_edgeSet he hpe)
  have hside : ∀ x, (∃ θ ∈ Ioo 0 (A.len x), A.arcPoint x θ ∉ K) →
      M.sideValue x (.inl i) z = 0 := by
    rintro x ⟨θ, hθ, hx⟩
    set v : ℂ := o.sgn x * A.velocity (A.comp x) (A.par x + o.sgn x * θ)
    have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => by
      rcases o.sgn_eq_or x with h | h <;> rw [h] at h0 <;> norm_num at h0) (A.velocity_ne_zero _ _)
    have hw : cross v (-(v * Complex.I)) < 0 := by
      rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
      exact Complex.normSq_pos.2 hv
    have hlim : Tendsto (fun ε : ℝ => A.arcPoint x θ + ε * (-(v * Complex.I))) (𝓝[>] 0)
        (𝓝 (A.arcPoint x θ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    obtain ⟨ε, hε, hεK⟩ := ((M.eventually_partWinding_eq_sideValue hθ hw).and
      (hlim.eventually (hK.isClosed.isOpen_compl.mem_nhds hx))).exists
    rw [← hε.2]
    exact hzero _ hεK
  -- the jump at the side
  have hd' : M.sideValue d (.inl i) z ≠ 0 := by
    have h := rightWinding_spec (A := A) hz M.isPieceMap (d := d) rfl
    have h0 : A.rightWinding M.piece (P.rot d) z = 0 := by
      have := hside _ ⟨θ, hθ, hout⟩
      rwa [sideValue, show M.piece (P.rot d).1 = i from rfl, PlaneMap.nestedValue,
        Function.update_self] at this
    rw [sideValue, PlaneMap.nestedValue, Function.update_self]
    intro h1
    rw [h.2] at h0
    have h2 := h.1
    rw [h0, h1] at h2
    simp [hzdef, hφ, hd, hne] at h2
  refine ⟨fun h => hd' (by rw [h]; rfl), fun x hx h => hd' (h ▸ hside x hx), fun j ⟨t, ht⟩ => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ ht
  constructor
  · obtain ⟨q, hq, -, -, hv⟩ := M.exists_dist_lt_partWinding_eq_innerValue j t hδ
    intro h
    rw [← h, ← hv] at hd'
    exact hd' (hzero q (hball hq))
  · obtain ⟨q, hq, -, -, hv⟩ := M.exists_dist_lt_partWinding_eq_outerValue j t hδ
    intro h
    rw [← h, ← hv] at hd'
    exact hd' (hzero q (hball hq))

end PartData

end Diagram.RawPD.ComplexDrawing

end
