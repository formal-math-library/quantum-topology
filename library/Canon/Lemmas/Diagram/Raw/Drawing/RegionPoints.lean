/-
Points of the plane in the regions of a drawing.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Component

/-!
# Points in the regions of a drawing

Next to a dart, on its right, the winding numbers about all parts are the values of the region
there; close to every point of a free curve there are points on either side.  So the values
describe the components of the complement of a drawing.

## Main results

* `Diagram.RawPD.ComplexDrawing.PartData.eventually_partWinding_eq_sideValue`;
* `Diagram.RawPD.ComplexDrawing.PartData.exists_dist_lt_partWinding_eq_innerValue`,
  `..._outerValue`;
* `Diagram.RawPD.ComplexDrawing.eventually_mem_iff_of_simple`: one side of a simple stretch of a
  curve lies on one side of any set off the drawing.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- The points next to a dart on its right are off the drawing. -/
theorem eventually_notMem_support {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) {w : ℂ}
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w ∉ A.support := by
  obtain ⟨r, hr, -⟩ := A.exists_rightPotential (fun _ => 0) (by simp) (by simp)
  exact (hr d θ hθ w hw).mono fun ε h => h.1

namespace PartData

variable {ι : Type} [DecidableEq ι] [Finite ι] {L : ℕ} (M : A.PartData ι L)

omit [DecidableEq ι] [Finite ι] in
/-- The parts lie on the curves. -/
theorem partSet_subset_support (i : ι ⊕ Fin L) : M.partSet i ⊆ A.support := by
  rcases i with i | j
  · intro y hy
    obtain ⟨d, -, t, -, rfl⟩ := mem_iUnion₂.1 hy
    exact A.curve_mem_support _ _
  · rintro _ ⟨t, rfl⟩
    exact A.curve_mem_support _ _

omit [DecidableEq ι] in
/-- Near a point of one part, the other parts wind as about the point of that part. -/
theorem eventually_partWinding_eq {i : ι ⊕ Fin L} {p : ℂ} (hp : p ∈ M.partSet i) :
    ∀ᶠ q in 𝓝 p, ∀ j ≠ i, M.partWinding j q = M.partWinding j (M.partPoint i) := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : j = i
  · exact .of_forall fun q h => absurd hj h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isPieceFamily.isCompact j).isClosed.isOpen_compl
    p fun h => (M.isPieceFamily.disjoint j i hj).le_bot ⟨h, hp⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq _
  exact (M.isPieceFamily.eq_of_isPreconnected j _ (convex_ball p r).isPreconnected
      (disjoint_left.2 fun y hy => hball hy) q hq p (Metric.mem_ball_self hr)).trans
    (M.isPieceFamily.eq_of_mem_of_ne hj hp (M.partPoint_mem i))

omit [DecidableEq ι] [Finite ι] in
/-- Next to a dart, on its right, all flows of its piece wind as on its right. -/
private theorem eventually_pieceWinding_right {d : P.Dart} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (A.len d)) {w : ℂ}
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, A.pieceWinding M.piece (M.piece d.1)
      (A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w) = A.rightWinding M.piece d := by
  obtain ⟨δ, hδ, hoff⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_notMem_support hθ hw)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  funext z
  obtain ⟨ε', hε', hεI⟩ := ((eventually_pieceWinding_eq_rightWinding (π := M.piece) hθ hw z).and
    (Ioo_mem_nhdsGT hδ)).exists
  rw [← hε']
  refine congrFun (pieceWinding_eq_of_isPreconnected _
    ((fun s : ℝ => A.curve (A.comp d) (A.par d + o.sgn d * θ) + s * w) '' Ioo 0 δ)
    (isPreconnected_Ioo.image _ (by fun_prop)) (disjoint_left.2 ?_) _ ⟨ε, hε, rfl⟩ _
    ⟨ε', hεI, rfl⟩) z
  rintro _ ⟨s, hs, rfl⟩ h
  exact hoff hs (M.partSet_subset_support (.inl (M.piece d.1)) h)

/-- **Next to a dart, on its right, one is in the region of its side.** -/
theorem eventually_partWinding_eq_sideValue {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d))
    {w : ℂ} (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ i, A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w ∉ M.partSet i) ∧
      ∀ i, M.partWinding i (A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w) =
        M.sideValue d i := by
  classical
  set p := A.curve (A.comp d) (A.par d + o.sgn d * θ)
  have hp : p ∈ M.partSet (.inl (M.piece d.1)) :=
    curve_mem_pieceSet M.isPieceMap d (Ioo_subset_Icc_self hθ)
  have hlim : Tendsto (fun ε : ℝ => p + ε * w) (𝓝[>] 0) (𝓝 p) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_))
    simp
  filter_upwards [eventually_notMem_support hθ hw, hlim.eventually (M.eventually_partWinding_eq hp),
    M.eventually_pieceWinding_right hθ hw] with ε hoff hoth hown
  refine ⟨fun i h => hoff (M.partSet_subset_support i h), fun i => ?_⟩
  unfold sideValue PlaneMap.nestedValue
  by_cases hi : i = .inl (M.piece d.1)
  · subst hi
    rw [Function.update_self]
    exact hown
  · rw [Function.update_of_ne hi]
    exact hoth i hi

omit [Finite ι] in
private theorem loopValue_eq (j : Fin L) (b : (P.Dart → ℤ) → ℤ) {q : ℂ}
    (hown : M.partWinding (.inr j) q = b)
    (hoth : ∀ i ≠ .inr j, M.partWinding i q = M.partWinding i (M.partPoint (.inr j)))
    (i : ι ⊕ Fin L) : M.partWinding i q = PlaneMap.nestedValue
      (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint (.inr j) b i := by
  unfold PlaneMap.nestedValue
  by_cases hi : i = .inr j
  · subst hi
    rw [Function.update_self]
    exact hown
  · rw [Function.update_of_ne hi]
    exact hoth i hi

omit [DecidableEq ι] in
private theorem eventually_notMem_other (j : Fin L) (t : ℝ) :
    ∀ᶠ q in 𝓝 (A.curve (M.free j) t), ∀ i ≠ .inr j, q ∉ M.partSet i := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : i = .inr j
  · exact .of_forall fun q h => absurd hi h
  filter_upwards [(M.isPieceFamily.isCompact i).isClosed.isOpen_compl.mem_nhds
    fun h => (M.isPieceFamily.disjoint i (.inr j) hi).le_bot ⟨h, mem_range_self t⟩] with q hq _
  exact hq

/-- Close to every point of a free curve there are points in the region just inside it. -/
theorem exists_dist_lt_partWinding_eq_innerValue (j : Fin L) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, dist q (A.curve (M.free j) t) < δ ∧ q ∈ Jordan.inside (M.loopSet j) ∧
      (∀ i, q ∉ M.partSet i) ∧ ∀ i, M.partWinding i q = M.innerValue j i := by
  classical
  obtain ⟨γ, hγ, hinj, hr⟩ := M.exists_loop j
  have hmem : A.curve (M.free j) t ∈ closure (Jordan.inside (M.loopSet j)) := by
    rw [← hr]
    refine frontier_subset_closure ?_
    rw [Jordan.frontier_inside_range hγ hinj, hr]
    exact mem_range_self t
  obtain ⟨q, ⟨⟨hd, hoth⟩, hoff⟩, hq⟩ := mem_closure_iff_nhds.1 hmem _
    (inter_mem (inter_mem (Metric.ball_mem_nhds _ hδ)
      (M.eventually_partWinding_eq (i := .inr j) (mem_range_self t)))
      (M.eventually_notMem_other j t))
  refine ⟨q, hd, hq, fun i => ?_, M.loopValue_eq j 1 (if_pos hq) hoth⟩
  by_cases hi : i = .inr j
  · subst hi
    exact hq.1
  · exact hoff i hi

/-- Close to every point of a free curve there are points in the region just outside it. -/
theorem exists_dist_lt_partWinding_eq_outerValue (j : Fin L) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, dist q (A.curve (M.free j) t) < δ ∧ q ∈ Jordan.outside (M.loopSet j) ∧
      (∀ i, q ∉ M.partSet i) ∧ ∀ i, M.partWinding i q = M.outerValue j i := by
  classical
  obtain ⟨γ, hγ, hinj, hr⟩ := M.exists_loop j
  have hmem : A.curve (M.free j) t ∈ closure (Jordan.outside (M.loopSet j)) := by
    rw [← hr]
    refine frontier_subset_closure ?_
    rw [Jordan.frontier_outside_range hγ hinj, hr]
    exact mem_range_self t
  obtain ⟨q, ⟨⟨hd, hoth⟩, hoff⟩, hq⟩ := mem_closure_iff_nhds.1 hmem _
    (inter_mem (inter_mem (Metric.ball_mem_nhds _ hδ)
      (M.eventually_partWinding_eq (i := .inr j) (mem_range_self t)))
      (M.eventually_notMem_other j t))
  refine ⟨q, hd, hq, fun i => ?_, M.loopValue_eq j 0
    (if_neg fun h => (Jordan.disjoint_inside_outside _).le_bot ⟨h, hq⟩) hoth⟩
  by_cases hi : i = .inr j
  · subst hi
    exact hq.1
  · exact hoff i hi

omit [DecidableEq ι] in
/-- The winding numbers about the parts at a point off them are those of a region. -/
theorem partWinding_mem_values [DecidableEq ι] {x : ℂ} (hx : ∀ i, x ∉ M.partSet i) :
    (fun i => M.partWinding i x) ∈ M.values := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : ∃ i, M.partWinding i x ≠ 0
  · obtain ⟨i, hi, he⟩ := M.isPieceFamily.exists_eq_nestedValue hx M.partPoint_mem hne
    rw [he]
    rcases i with i | j
    · obtain ⟨c, rfl⟩ := M.piece_surjective i
      obtain ⟨d, hd, hw⟩ := exists_rightWinding_eq M.isPieceMap c (hx (.inl (M.piece c)))
      refine .inr (.inl (.inl ⟨d, ?_⟩))
      rw [sideValue, hd]
      exact congrArg _ hw.symm
    · refine .inr (.inl (.inr ⟨j, ?_⟩))
      show PlaneMap.nestedValue _ _ _ 1 = _
      exact congrArg _ ((show (if x ∈ Jordan.inside (M.loopSet j) then (1 : (P.Dart → ℤ) → ℤ)
        else 0) = 1 from if_pos (by_contra fun h => hi (if_neg h))).symm)
  · exact .inl (funext fun i => not_not.1 fun h => hne ⟨i, h⟩)

end PartData

/-- **One side of a simple stretch of a curve.**  Let `s` be a set of the points off the drawing
that contains with a point its component there.  Next to the curve, on one side, either all
points belong to `s` or none does. -/
theorem eventually_mem_iff_of_simple {i : Fin k} {a b : ℝ} (hs : ∀ t ∈ Ioo a b, A.IsSimple i t)
    {s : Set ℂ} (hcomp : ∀ S : Set ℂ, IsPreconnected S → S ⊆ A.supportᶜ →
      ∀ x ∈ S, ∀ y ∈ S, x ∈ s → y ∈ s) {σ : ℝ} {t t' : ℝ} {w w' : ℂ} (ht : t ∈ Ioo a b)
    (ht' : t' ∈ Ioo a b) (hw : 0 < σ * cross (A.velocity i t) w)
    (hw' : 0 < σ * cross (A.velocity i t') w')
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * w ∈ s) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t' + ε * w' ∈ s := by
  set S : Set (ℝ × ℂ) := {p | p.1 ∈ Ioo a b ∧ 0 < σ * cross (A.velocity i p.1) p.2}
  -- the pairs of a parameter and a direction on the given side form a connected set
  have hSpre : IsPreconnected S := by
    have himg : S = (fun p : ℝ × ℂ => (p.1, A.velocity i p.1 * p.2)) ''
        (Ioo a b ×ˢ {u : ℂ | 0 < σ * u.im}) := by
      ext ⟨u, x⟩
      constructor
      · rintro ⟨hu, hx⟩
        have hv := A.velocity_ne_zero i u
        refine ⟨(u, x / A.velocity i u), ⟨hu, ?_⟩, ?_⟩
        swap
        · simp only [Prod.mk.injEq, true_and]
          field_simp
        dsimp only at hx
        have h1 : x = A.velocity i u * (x / A.velocity i u) := by field_simp
        rw [h1, cross_mul_self_left, mul_left_comm] at hx
        exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.2 hv)).1 hx
      · rintro ⟨⟨u', x'⟩, ⟨hu, hx⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        refine ⟨hu, ?_⟩
        show 0 < σ * cross (A.velocity i u') (A.velocity i u' * x')
        rw [cross_mul_self_left, mul_left_comm]
        exact mul_pos (Complex.normSq_pos.2 (A.velocity_ne_zero i u')) hx
    rw [himg]
    refine (isPreconnected_Ioo.prod (Convex.isPreconnected ?_)).image _
      (Continuous.continuousOn (continuous_fst.prodMk
        (((A.continuous_velocity i).comp continuous_fst).mul continuous_snd)))
    exact (convex_Ioi (0 : ℝ)).linear_preimage
      (σ • Complex.imLm : ℂ →ₗ[ℝ] ℝ)
  let f : ℝ × ℂ → Prop := fun p => ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i p.1 + ε * p.2 ∈ s
  suffices ∀ x ∈ S, ∀ y ∈ S, (f x ↔ f y) from (this (t, w) ⟨ht, hw⟩ (t', w') ⟨ht', hw'⟩).1 h
  intro x hx y hy
  refine hSpre.induction₂ (fun x y => f x ↔ f y) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy
  rintro ⟨t₁, w₁⟩ ⟨ht₁, hw₁⟩
  have hne : cross (A.velocity i t₁) w₁ ≠ 0 := fun h0 => by simp [h0] at hw₁
  obtain ⟨η, hη, R, hR, T, hTpre, hTsub, hT⟩ := A.exists_thin_region (hs t₁ ht₁) hne
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t₁, w₁) hη)] with p hp
  rw [← ball_prod_same] at hp
  have key : ∀ q ∈ Metric.ball t₁ η ×ˢ Metric.ball w₁ η, ∀ ε : ℝ, ε ∈ Ioo 0 R →
      A.curve i q.1 + ε * q.2 ∈ T := fun q hq => hT q.1
    (by simpa [Real.dist_eq] using hq.1) q.2 (by simpa [dist_eq_norm] using hq.2)
  have key₁ := key (t₁, w₁) ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩
  constructor <;> intro hf <;> obtain ⟨ε₀, hε₀, hεI⟩ := (hf.and (Ioo_mem_nhdsGT hR)).exists <;>
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  · exact hcomp T hTpre hTsub _ (key₁ ε₀ hεI) _ (key p hp ε hε) hε₀
  · exact hcomp T hTpre hTsub _ (key p hp ε₀ hεI) _ (key₁ ε hε) hε₀

end Diagram.RawPD.ComplexDrawing

end
