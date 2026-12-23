/-
The winding numbers on the sides of the parts of a framed diagram.
-/
import Canon.Lemmas.BarNatan.FrameDrawing
import Canon.Lemmas.BarNatan.Realization.Sides
import Canon.Lemmas.Diagram.Raw.Drawing.RightValue

/-!
# The winding numbers on the sides of a framed diagram

A frame draws the parts of a link diagram in the plane.  On each side of a part the winding numbers
about all parts have one value.

## Main definitions and results

* `AdditionalLemmas.IsOn`: a component of the frame lies on a part; with `AdditionalLemmas.mem_partSet_iff`.
* `AdditionalLemmas.foot`: the place of a side.
* `AdditionalLemmas.sideValue`: the winding numbers on a side, with
  `AdditionalLemmas.eventually_eq_sideValue`.
* `AdditionalLemmas.near`: the points next to a side, with `AdditionalLemmas.eventually_near`.
-/

open BarNatan OrientedTangleDiagram Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace AdditionalLemmas

variable {X : OrientedTangleDiagram []} (F : Knot.Frame X.toCode)

/-- The component `n` of the frame lies on the part `j`. -/
def IsOn (n : Fin F.n) : Part X → Prop
  | Sum.inl P => ∃ d : X.toCode.1.Dart, F.comp d = n ∧ Knot.Frame.pieceOf d.1 = P
  | Sum.inr l => (F.loop l).1 = n

variable {F}

/-- A component of the frame with a point on a part lies on it. -/
theorem curve_mem_partSet {n : Fin F.n} {j : Part X} {s : ℝ}
    (h : F.complexDrawing.curve n s ∈ F.partData.partSet j) (t : ℝ) :
    F.complexDrawing.curve n t ∈ F.partData.partSet j := by
  by_contra ht
  have hcl : ∀ i, IsClosed (F.partData.partSet i) := fun i =>
    (F.partData.isPieceFamily.isCompact i).isClosed
  obtain ⟨i, hi⟩ := F.exists_partSet (F.complexDrawing.curve_mem_support n t)
  obtain ⟨x, -, hxj, hx⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range (F.complexDrawing.continuous_curve n)) (F.partData.partSet j)
    (⋃ i ∈ {i | i ≠ j}, F.partData.partSet i) (hcl j)
    ((toFinite _).isClosed_biUnion fun i _ => hcl i) (fun x hx => by
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨i, hi⟩ := F.exists_partSet (F.complexDrawing.curve_mem_support n u)
      by_cases hij : i = j
      · exact .inl (hij ▸ hi)
      · exact .inr (mem_biUnion (show i ∈ {i | i ≠ j} from hij) hi))
    ⟨_, mem_range_self s, h⟩
    ⟨_, mem_range_self t, mem_biUnion (show i ∈ {i | i ≠ j} from fun h' => ht (h' ▸ hi)) hi⟩
  obtain ⟨i, hij, hxi⟩ := mem_iUnion₂.1 hx
  exact (F.partData.isPieceFamily.disjoint i j hij).le_bot ⟨hxi, hxj⟩

/-- A component that lies on a part is drawn there. -/
theorem IsOn.curve_mem {n : Fin F.n} {j : Part X} (h : IsOn F n j) (t : ℝ) :
    F.complexDrawing.curve n t ∈ F.partData.partSet j := by
  rcases j with P | l
  · obtain ⟨d, rfl, rfl⟩ := h
    refine curve_mem_partSet (s := F.complexDrawing.par d) ?_ t
    rw [← F.complexDrawing_comp]
    exact Diagram.RawPD.ComplexDrawing.point_mem_pieceSet (A := F.complexDrawing)
      F.partData.isPieceMap d
  · subst h
    exact mem_range_self t

/-- A component lies on one part only. -/
theorem IsOn.eq {n : Fin F.n} {i j : Part X} (hi : IsOn F n i) (hj : IsOn F n j) : i = j := by
  by_contra hij
  exact (F.partData.isPieceFamily.disjoint i j hij).le_bot ⟨hi.curve_mem 0, hj.curve_mem 0⟩

/-- A component lies on a part exactly when one of its points does. -/
theorem isOn_iff_curve_mem {n : Fin F.n} {j : Part X} (t : ℝ) :
    IsOn F n j ↔ F.complexDrawing.curve n t ∈ F.partData.partSet j := by
  refine ⟨fun h => h.curve_mem t, fun h => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, IsOn F n i := by
    by_cases hn : ∀ d, F.complexDrawing.comp d ≠ n
    · obtain ⟨l, hl⟩ := F.exists_free n hn
      exact ⟨Sum.inr l, hl⟩
    · push Not at hn
      obtain ⟨d, hd⟩ := hn
      rw [F.complexDrawing_comp] at hd
      exact ⟨Sum.inl (Knot.Frame.pieceOf d.1), d, hd, rfl⟩
  by_contra hj
  exact (F.partData.isPieceFamily.disjoint i j fun h' => hj (h' ▸ hi)).le_bot ⟨hi.curve_mem t, h⟩

/-- **The drawing of a part** consists of the components that lie on it. -/
theorem mem_partSet_iff {x : ℂ} {j : Part X} :
    x ∈ F.partData.partSet j ↔ ∃ n t, IsOn F n j ∧ F.complexDrawing.curve n t = x := by
  constructor
  · intro hx
    rcases j with P | l
    · obtain ⟨d, ⟨-, hd⟩, t, -, rfl⟩ := mem_iUnion₂.1 hx
      refine ⟨_, t, ⟨d, rfl, hd⟩, ?_⟩
      rw [F.complexDrawing_comp]
    · obtain ⟨t, rfl⟩ := hx
      exact ⟨_, t, rfl, rfl⟩
  · rintro ⟨n, t, h, rfl⟩
    exact h.curve_mem t

/-! ### Sides -/

variable (F) in
/-- The place of a side: a component, a parameter and the sign with which the component is run
through from there, the side lying on the right. -/
def foot : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool → Fin F.n × ℝ × ℝ
  | Sum.inl d => (F.comp d, F.par d, X.toCode.2.toRaw.sgn d)
  | Sum.inr (l, b) => ((F.loop l).1, 0, bif b then -1 else 1)

variable (F) in
/-- The winding numbers about all parts on a side. -/
def sideValue : Side X → Part X → (X.toCode.1.toRaw.Dart → ℤ) → ℤ
  | none => 0
  | some (Sum.inl d) => F.partData.sideValue d
  | some (Sum.inr (l, b)) => F.partData.rightValue (F.partData.free l) 0 (bif b then -1 else 1)

theorem foot_isOn (a) : IsOn F (foot F a).1 (part a) := by
  rcases a with d | ⟨l, b⟩
  · exact ⟨d, rfl, rfl⟩
  · rfl

theorem foot_mul_self (a) : (foot F a).2.2 * (foot F a).2.2 = 1 := by
  rcases a with d | ⟨l, _ | _⟩
  · exact X.toCode.2.toRaw.sgn_mul_self d
  · exact one_mul 1
  · exact neg_one_mul (-1 : ℝ) |>.trans (neg_neg 1)

/-- Next to its place a component passes through no crossing. -/
theorem exists_isSimple (a) : ∃ Θ > 0, ∀ u ∈ Ioo 0 Θ,
    F.complexDrawing.IsSimple (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * u) := by
  rcases a with d | ⟨l, b⟩
  · refine ⟨_, F.complexDrawing.len_pos d, fun u hu => ?_⟩
    have h := F.complexDrawing.isSimple_arc d hu
    rw [F.complexDrawing_comp, F.complexDrawing_par] at h
    exact h
  · exact ⟨1, one_pos, fun u _ => F.partData.isSimple_free l _⟩

/-- **The winding numbers on a side** are those at the points next to the component there. -/
theorem eventually_eq_sideValue (a) {θ Θ : ℝ} (hθ : θ ∈ Ioo 0 Θ) (hs : ∀ u ∈ Ioo 0 Θ,
    F.complexDrawing.IsSimple (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * u)) {w : ℂ}
    (hw : cross ((foot F a).2.2 * F.complexDrawing.velocity (foot F a).1
      ((foot F a).2.1 + (foot F a).2.2 * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ i, F.complexDrawing.curve (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * θ) + ε * w ∉
        F.partData.partSet i) ∧
      (fun i => F.partData.partWinding i (F.complexDrawing.curve (foot F a).1
        ((foot F a).2.1 + (foot F a).2.2 * θ) + ε * w)) = sideValue F (some a) := by
  rcases a with d | ⟨l, b⟩
  · have h := F.partData.eventually_eq_sideValue_of_isSimple d hθ (w := w)
    rw [F.complexDrawing_comp, F.complexDrawing_par] at h
    exact h hs hw
  · refine F.partData.eventually_eq_rightValue (a := -(1 + |0 + (bif b then -1 else 1) * θ|))
      (b := 1 + |0 + (bif b then -1 else 1) * θ|) (fun u _ => F.partData.isSimple_free l u)
      (t' := 0 + (bif b then -1 else 1) * θ) ?_ ?_ ?_ hw
    · exact ⟨neg_neg_of_pos (by positivity), by positivity⟩
    · exact abs_lt.1 (lt_one_add _)
    · rcases b with _ | _ <;> norm_num

variable (F) in
/-- The points next to a side; those next to the outside are far away. -/
def near : Side X → Filter ℂ
  | none => Bornology.cobounded ℂ
  | some a => (𝓝[>] (0 : ℝ)).bind fun θ => (𝓝[>] (0 : ℝ)).map fun ε : ℝ =>
      F.complexDrawing.curve (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * θ) +
        ε * -((foot F a).2.2 * F.complexDrawing.velocity (foot F a).1
          ((foot F a).2.1 + (foot F a).2.2 * θ) * Complex.I)

instance (σ : Side X) : (near F σ).NeBot := by
  rcases σ with _ | a
  · exact inferInstanceAs (Bornology.cobounded ℂ).NeBot
  · refine ⟨fun h => ?_⟩
    rw [near, ← eventually_false_iff_eq_bot, eventually_bind] at h
    obtain ⟨θ, hθ⟩ := h.exists
    exact hθ.exists.choose_spec

theorem cross_right_neg (a) (t : ℝ) :
    cross ((foot F a).2.2 * F.complexDrawing.velocity (foot F a).1 t)
      (-((foot F a).2.2 * F.complexDrawing.velocity (foot F a).1 t * Complex.I)) < 0 := by
  rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
  refine Complex.normSq_pos.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 fun h => ?_)
    (F.complexDrawing.velocity_ne_zero _ _))
  have := foot_mul_self (F := F) a
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- The points next to a side are off the drawing, with the winding numbers of the side. -/
theorem eventually_near (σ : Side X) : ∀ᶠ x in near F σ, (∀ i, x ∉ F.partData.partSet i) ∧
    (fun i => F.partData.partWinding i x) = sideValue F σ := by
  rcases σ with _ | a
  · exact (eventually_all.2 fun i => (F.partData.isPieceFamily.isCompact i).isBounded).and
      ((eventually_all.2 fun i => F.partData.isPieceFamily.eventually_eq_zero i).mono
        fun x hx => funext hx)
  · obtain ⟨Θ, hΘ, hs⟩ := exists_isSimple (F := F) a
    refine eventually_bind.2 ?_
    filter_upwards [Ioo_mem_nhdsGT hΘ] with θ hθ
    exact eventually_eq_sideValue a hθ hs (cross_right_neg a _)

/-- The points next to a side of a part lie in every neighbourhood of the part. -/
theorem eventually_near_mem (a) {U : Set ℂ} (hU : IsOpen U)
    (ha : F.partData.partSet (part a) ⊆ U) : ∀ᶠ x in near F (some a), x ∈ U := by
  refine eventually_bind.2 (.of_forall fun θ => ?_)
  refine ((by fun_prop : Continuous fun ε : ℝ => F.complexDrawing.curve (foot F a).1
    ((foot F a).2.1 + (foot F a).2.2 * θ) + ε * -((foot F a).2.2 * F.complexDrawing.velocity
      (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * θ) * Complex.I)).tendsto' 0
      (F.complexDrawing.curve (foot F a).1 ((foot F a).2.1 + (foot F a).2.2 * θ)) (by simp)
    |>.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds (ha ((foot_isOn a).curve_mem _)))

/-- On two sides of one part with the same region the winding numbers agree. -/
theorem sideValue_eq_of_region_eq {a b : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool}
    (hab : part a = part b) (h : region (some a) = region (some b)) :
    sideValue F (some a) = sideValue F (some b) := by
  rcases a with d | ⟨l, s⟩ <;> rcases b with d' | ⟨l', s'⟩
  · have h1 := (arcCode X).sameCycle_of_region_eq (x := point d) (y := point d')
      (congrArg Subtype.val (Sum.inl_injective hab)) h
    have h2 := (arcCode (X.ofFrame F)).region_eq_of_sameCycle (x := point d) (y := point d') h1
    exact congrArg Subtype.val ((X.frameRegionEquiv F).injective h2)
  · exact nomatch hab
  · exact nomatch hab
  · obtain rfl : l = l' := Sum.inr_injective hab
    have hne : region (X := X) (some (Sum.inr (l, true))) ≠ region (some (Sum.inr (l, false))) :=
      fun h' => (arcCode X).not_isDiag_sides l (by
        show (X.sides l).IsDiag
        rw [← mk_left_other, h']
        exact Sym2.mk_isDiag_iff.2 rfl)
    rcases s with _ | _ <;> rcases s' with _ | _
    exacts [rfl, absurd h.symm hne, absurd h hne, rfl]

end AdditionalLemmas

end
