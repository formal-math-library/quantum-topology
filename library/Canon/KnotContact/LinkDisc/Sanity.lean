/-
Tests of discs on the cone over a conormal torus and a fibre sphere.
-/
import Canon.KnotContact.LinkDisc
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.Lemmas.ContactCurves.EnhancedRegularity.BranchedStrip
import Canon.Lemmas.KnotContact.DiscTranslate
import Canon.Lemmas.KnotContact.LinkStripDisc
import Canon.Lemmas.KnotContact.MirrorStrip
import Canon.Lemmas.KnotContact.MixedStrip
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.KnotContact.RisingDisc
import Canon.Lemmas.KnotContact.ShiftedStrip
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Order.IntermediateValue
import Canon.Lemmas.ComplementaryLemmas.KnotContact.RisingStrip

/-!
# Tests of discs on the link

The strips over pure and mixed chords are discs, and so are two successive chords under their union;
the two kinds of finite puncture seen through limits along the boundary; discs with one positive
puncture and pure chords are the discs of the conormal torus; when two discs are the same.
-/

noncomputable section

namespace KnotContact.LinkDiscSanity

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter
open StructureModels (standard)

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-! ### Cylinders -/

/-- At the lower edge a cylinder is at the beginning of the chord and at the upper one at its end;
turned about, the other way round. -/
theorem cylinder_edges (c : LinkChord K p) (r : ℝ) :
    (c.cylinder false (r : ℂ)).1 = c.start.1 ∧
      (c.cylinder false ((r : ℂ) + Real.pi * I)).1 = c.finish.1 ∧
      (c.cylinder true (r : ℂ)).1 = c.finish.1 ∧
      (c.cylinder true ((r : ℂ) + Real.pi * I)).1 = c.start.1 := by
  simp [LinkChord.cylinder, flowCylinder, LinkChord.finish, reebFlow, Real.pi_ne_zero]

/-- The covector of a cylinder grows with `re w`, of one turned about it decreases. -/
theorem norm_cylinder (c : LinkChord K p) (w : ℂ) :
    ‖(c.cylinder false w).2‖ = Real.exp (c.length / Real.pi * w.re) ∧
      ‖(c.cylinder true w).2‖ = Real.exp (-(c.length / Real.pi * w.re)) := by
  simp [LinkChord.cylinder, flowCylinder, norm_smul, norm_start]

/-! ### Strips -/

/-- Strips have formal dimension zero, the shape of the differential and not that of the
product. -/
theorem trivialStrip_shape (hJ : IsCylindrical J) (c : LinkChord K p) :
    (trivialStrip hJ c one_pos).dimension = 0 ∧
      (trivialStrip hJ c one_pos).IsDifferentialShape ∧
      ¬ (trivialStrip hJ c one_pos).IsProductShape := by
  refine ⟨?_, fun _ => rfl, fun h => ?_⟩
  · show (c.degree : ℤ) + ∑ _ : Fin 1, -(c.degree : ℤ) = 0
    simp
  · obtain ⟨_, _, h, _⟩ := h
    exact Bool.false_ne_true h

/-- Every disc has one positive puncture and the shape that the differential counts, or two and the
shape that the product counts. -/
theorem isDifferentialShape_or (D : LinkDisc K p J) :
    D.IsDifferentialShape ∨ D.IsProductShape := by
  refine D.shape.imp id ?_
  rintro ⟨hK, i, hi, hpos, hfrom, h⟩
  have e : (⟨D.arity - 1, by omega⟩ : Fin D.arity) = i := Fin.ext (by dsimp only; omega)
  exact ⟨hK, by omega, e ▸ hpos, e ▸ hfrom, fun j hj => (h j fun e => by omega).1⟩

/-- A positive finite puncture tells the shape of the product: the chords at infinity and at the last
puncture are then mixed by themselves. -/
theorem isProductShape_iff (D : LinkDisc K p J) :
    D.IsProductShape ↔ ∃ i, D.isPositive i = true :=
  ⟨fun h => ⟨_, h.2.choose_spec.1⟩, fun ⟨i, hi⟩ =>
    (isDifferentialShape_or D).resolve_left fun h => Bool.false_ne_true ((h i).symm.trans hi)⟩

/-- For a point on the axis of the ellipse there is a disc at a mixed chord. -/
theorem exists_disc_mixed :
    ∃ D : LinkDisc ellipse !₂[0, 0, 1] standard, D.top.IsToKnot ∧ D.arity = 1 := by
  have hd : (!₂[2, 0, -1] : Space) ≠ 0 := fun h => by
    simpa using congrArg (fun v : Space => v 0) h
  have h0 : ‖(!₂[2, 0, -1] : Space)‖ ≠ 0 := norm_ne_zero_iff.2 hd
  set v := ‖(!₂[2, 0, -1] : Space)‖⁻¹ • (!₂[2, 0, -1] : Space) with hv
  have hn : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hF : reebFlow ‖(!₂[2, 0, -1] : Space)‖ ((!₂[0, 0, 1], v) : Phase) = (!₂[2, 0, 0], v) := by
    refine Prod.ext ?_ rfl
    simp only [reebFlow, hv, smul_smul, mul_inv_cancel₀ h0, one_smul]
    ext i
    fin_cases i <;> simp
  have hK : ((!₂[2, 0, 0], v) : Phase) ∈ unitConormal ellipse :=
    ⟨0, by simp [ellipse_apply], hn, by
      rw [hv, real_inner_smul_left, deriv_ellipse, inner_vec]; simp⟩
  exact ⟨trivialStrip CylindricalStructureSanity.isCylindrical_standard
    ⟨(!₂[0, 0, 1], v), _, lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0), Or.inr ⟨rfl, hn⟩,
      by rw [hF]; exact Or.inl hK⟩ one_pos,
    ⟨⟨rfl, hn⟩,
      show reebFlow ‖(!₂[2, 0, -1] : Space)‖ (!₂[0, 0, 1], v) ∈ _ by rw [hF]; exact hK⟩, rfl⟩

open ContactCurves.EnhancedRegularity in
/-- **The chords at the finite punctures are listed along the boundary**, which is counterclockwise:
for the centre of the ellipse there is a disc whose first negative chord goes from the centre to the
ellipse and whose second one goes from the ellipse to the centre. -/
theorem exists_disc_two_negative (hJ : IsCylindrical J) :
    ∃ D : LinkDisc ellipse 0 J, D.IsDifferentialShape ∧ D.top.IsPure ∧ ∃ h : D.arity = 2,
      (D.chord (Fin.cast h.symm 0)).IsToKnot ∧ (D.chord (Fin.cast h.symm 1)).IsFromKnot := by
  refine ⟨branchedStrip hJ, isDifferentialShape_branchedStrip hJ,
    ⟨longAxis.start_mem, longAxis.finish_mem⟩, rfl,
    ⟨axis_mem_fibre, toFarVertex.finish_mem.resolve_right fun h => ?_⟩,
    longAxis.start_mem, ?_, norm_chord_covector longAxis⟩
  · have := congrArg (fun v : Space => v 0) h.1
    simp [reebFlow, toFarVertex, axis] at this
  · ext i
    fin_cases i <;> simp [reebFlow, longAxis, fromNearVertex, LinkChord.finish, branchedStrip]

/-- For the standard structure there is a disc with a positive puncture on the real line: its two
positive chords join the vertex of the ellipse and the point, and it has dimension one. -/
theorem exists_disc_product : ∃ D : LinkDisc ellipse !₂[0, 2, 0] standard,
    D.IsProductShape ∧ D.dimension = 1 ∧ D.arity = 1 ∧ D.top.finish.1 = !₂[0, 1, 0] ∧
      ∀ i, (D.chord i).start.1 = !₂[0, 1, 0] :=
  ⟨mixedStrip, isProductShape_mixedStrip.1, isProductShape_mixedStrip.2, rfl, by
    ext i
    fin_cases i <;> norm_num [LinkChord.finish, reebFlow, mixedStrip, toVertex, axisPoint, vertex],
    fun _ => rfl⟩

/-- Discs that the product counts may have negative punctures: on the ellipse and the fibre over its
centre there is one at the chord along the long axis. -/
theorem exists_disc_product_negative (hJ : IsCylindrical J) :
    ∃ D : LinkDisc ellipse 0 J, D.IsProductShape ∧ D.arity = 2 ∧
      ∃ i, D.isPositive i = false ∧ (D.chord i).IsPure :=
  ⟨RisingDisc.risingDisc hJ, RisingDisc.isProductShape_risingDisc hJ, rfl, (0 : Fin 2), rfl,
    longAxis.start_mem, longAxis.finish_mem⟩

/-- There are no discs for a field of zero maps. -/
theorem isEmpty_zero (K : SpaceKnot) (p : Space) : IsEmpty (LinkDisc K p fun _ => 0) :=
  ⟨fun D => CylindricalStructureSanity.not_isCylindrical_zero D.cylindrical⟩

/-- A strip passes from the beginning of the chord on the right to its end on the left. -/
theorem trivialStrip_apply (hJ : IsCylindrical J) (c : LinkChord K p) :
    ((trivialStrip hJ c one_pos).toFun (1 : ℝ)).1 = c.start.1 ∧
      ((trivialStrip hJ c one_pos).toFun (-1 : ℝ)).1 = c.finish.1 :=
  ⟨flowStrip_fst_right one_pos, flowStrip_fst_left (by norm_num)⟩

/-- A disc of the shape of the product whose negative chords have degree zero has as dimension
the sum of the degrees of its two positive chords, and is not of the shape of the differential. -/
theorem productShape_dimension (D : LinkDisc K p J) (h : D.IsProductShape)
    (h0 : ∀ i : Fin D.arity, (i : ℕ) < D.arity - 1 → (D.chord i).degree = 0) :
    ¬ D.IsDifferentialShape ∧
      ∀ i : Fin D.arity, (i : ℕ) = D.arity - 1 →
        D.dimension = (D.top.degree : ℤ) + (D.chord i).degree := by
  obtain ⟨-, hn, hl, -, hneg⟩ := h
  refine ⟨fun hd => by simp [hd _] at hl, fun i hi => ?_⟩
  have hi' : i = ⟨D.arity - 1, by omega⟩ := Fin.ext hi
  rw [LinkDisc.dimension, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), hi', if_pos hl]
  have hj' : (j : ℕ) < D.arity - 1 :=
    lt_of_le_of_ne (by omega) fun e => hj (Fin.ext (e.trans hi.symm))
  simp [hneg j hj', h0 j hj']

/-- The dimension of a disc that the product counts, whatever the degrees of its chords: the degree
at infinity and that at the last puncture less those at the others. -/
theorem productShape_dimension_eq (D : LinkDisc K p J) (h : D.IsProductShape) (i : Fin D.arity)
    (hi : (i : ℕ) = D.arity - 1) :
    D.dimension = (D.top.degree : ℤ) + (D.chord i).degree -
      ∑ j ∈ Finset.univ.erase i, ((D.chord j).degree : ℤ) := by
  classical
  obtain ⟨-, hn, hl, -, hneg⟩ := h
  have hi' : i = ⟨D.arity - 1, by omega⟩ := Fin.ext hi
  rw [LinkDisc.dimension, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi', if_pos hl,
    Finset.sum_congr rfl fun j hj => if_neg (by
      have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
      dsimp only at this
      simp [hneg j (by omega)]), Finset.sum_neg_distrib]
  ring

/-! ### The ends -/

/-- Zeroth order consequence of exponential decay at a finite end, along a horizontal line. -/
theorem tendsto_of_decay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℂ → F}
    (h : IsExpDecaying (-1) g) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Tendsto (fun r : ℝ => g ((r : ℂ) + θ * I)) atBot (𝓝 0) := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h 0
  refine squeeze_zero_norm' (a := fun r => C * Real.exp (δ * r)) ?_ ?_
  · filter_upwards [eventually_le_atBot (-R)] with r hr
    have := hC ((r : ℂ) + θ * I) ⟨by simpa, by simpa⟩ (by simp; linarith)
    rw [norm_iteratedFDerivWithin_zero] at this
    simpa using this
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hδ)).const_mul C

/-- The logarithmic coordinate to the right of a puncture. -/
theorem tendsto_log_right (x : ℝ) :
    Tendsto (fun s => Real.log (s - x)) (𝓝[>] x) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x) |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s (hs : x < s) => sub_pos.2 hs))

/-- To the right of a negative puncture the boundary tends to the beginning of its chord, and to
the right of a positive one to its end. -/
theorem tendsto_right (D : LinkDisc K p J) (i : Fin D.arity) :
    Tendsto (fun s : ℝ => (D.toFun s).1) (𝓝[>] D.puncture i)
      (𝓝 (bif D.isPositive i then (D.chord i).finish.1 else (D.chord i).start.1)) := by
  obtain ⟨a, -, hd⟩ := D.asymptotic i
  have hr := ((continuous_fst.tendsto _).comp
    ((tendsto_of_decay hd le_rfl Real.pi_pos.le).comp (tendsto_log_right (D.puncture i))))
  have hc : ∀ r : ℝ, ((D.chord i).cylinder (D.isPositive i) (r : ℂ)).1 =
      bif D.isPositive i then (D.chord i).finish.1 else (D.chord i).start.1 := fun r => by
    cases D.isPositive i
    · exact (cylinder_edges _ r).1
    · exact (cylinder_edges _ r).2.2.1
  have := hr.add_const (bif D.isPositive i then (D.chord i).finish.1 else (D.chord i).start.1)
  simp only [Prod.fst_zero, zero_add] at this
  refine this.congr' (eventually_nhdsWithin_of_forall fun s (hs : D.puncture i < s) => ?_)
  simp [hc, ← Complex.ofReal_exp, Real.exp_log (sub_pos.2 hs)]

/-- Into a negative puncture the covector shrinks, into a positive one it grows without bound. -/
theorem tendsto_norm_right (D : LinkDisc K p J) (i : Fin D.arity) :
    Tendsto (fun s : ℝ => ‖(D.toFun s).2‖) (𝓝[>] D.puncture i)
      (bif D.isPositive i then atTop else 𝓝 0) := by
  obtain ⟨a, ha, hd⟩ := D.asymptotic i
  have hl := tendsto_log_right (D.puncture i)
  have hr := ((continuous_snd.tendsto _).comp
    ((tendsto_of_decay hd le_rfl Real.pi_pos.le).comp hl)).norm
  simp only [Prod.snd_zero, norm_zero] at hr
  set k := (D.chord i).length / Real.pi with hk
  have hkpos : 0 < k := div_pos (D.chord i).length_pos Real.pi_pos
  set U := fun s : ℝ =>
    ((D.chord i).cylinder (D.isPositive i) (Real.log (s - D.puncture i) : ℝ)).2 with hU
  have hne : ∀ s, 0 < ‖U s‖ := fun s => by
    rw [hU]
    cases D.isPositive i <;> simp [norm_cylinder, Real.exp_pos]
  have key : ∀ᶠ s : ℝ in 𝓝[>] D.puncture i,
      |‖(D.toFun s).2‖ - a * ‖U s‖| ≤ a / 2 * ‖U s‖ := by
    filter_upwards [(tendsto_order.1 hr).2 (a / 2) (by positivity), self_mem_nhdsWithin]
      with s hs hgt
    simp only [Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero,
      ← Complex.ofReal_exp, Real.exp_log (sub_pos.2 (Set.mem_Ioi.1 hgt)), Complex.ofReal_sub,
      add_sub_cancel] at hs
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div, div_lt_iff₀ (hne s)] at hs
    have := abs_norm_sub_norm_le (D.toFun s).2 (a • U s)
    rw [norm_smul, Real.norm_of_nonneg ha.le] at this
    exact this.trans hs.le
  cases h : D.isPositive i
  · have hz : Tendsto (fun s => 3 / 2 * a * ‖U s‖) (𝓝[>] D.puncture i) (𝓝 0) := by
      simpa [hU, h, norm_cylinder] using (Real.tendsto_exp_atBot.comp
        (hl.const_mul_atBot hkpos)).const_mul (3 / 2 * a)
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hz
    filter_upwards [key] with s hs
    linarith [(abs_le.1 hs).2]
  · have hz : Tendsto (fun s => a / 2 * ‖U s‖) (𝓝[>] D.puncture i) atTop := by
      simpa [hU, h, norm_cylinder] using Tendsto.const_mul_atTop (by positivity : 0 < a / 2)
        (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (hl.const_mul_atBot hkpos)))
    refine tendsto_atTop_mono' _ ?_ hz
    filter_upwards [key] with s hs
    linarith [(abs_le.1 hs).1]

/-- To the left of a negative puncture the boundary tends to the end of its chord, and to the
left of a positive one to its beginning. -/
theorem tendsto_left (D : LinkDisc K p J) (i : Fin D.arity) :
    Tendsto (fun s : ℝ => (D.toFun s).1) (𝓝[<] D.puncture i)
      (𝓝 (bif D.isPositive i then (D.chord i).start.1 else (D.chord i).finish.1)) := by
  obtain ⟨a, -, hd⟩ := D.asymptotic i
  have hl : Tendsto (fun s => Real.log (D.puncture i - s)) (𝓝[<] D.puncture i) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).tendsto' _ 0 (sub_self _) |>.mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s (hs : s < D.puncture i) => sub_pos.2 hs))
  have hr := (continuous_fst.tendsto _).comp
    ((tendsto_of_decay hd Real.pi_pos.le le_rfl).comp hl)
  have hc : ∀ r : ℝ, ((D.chord i).cylinder (D.isPositive i) ((r : ℂ) + Real.pi * I)).1 =
      bif D.isPositive i then (D.chord i).start.1 else (D.chord i).finish.1 := fun r => by
    cases D.isPositive i
    · exact (cylinder_edges _ r).2.1
    · exact (cylinder_edges _ r).2.2.2
  have := hr.add_const (bif D.isPositive i then (D.chord i).start.1 else (D.chord i).finish.1)
  simp only [Prod.fst_zero, zero_add] at this
  refine this.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < D.puncture i) => ?_)
  have he : ((D.puncture i : ℝ) : ℂ) + Complex.exp
      ((Real.log (D.puncture i - s) : ℝ) + Real.pi * I) = (s : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.exp_log (sub_pos.2 hs)]
    simp
  simp only [Function.comp_apply, he, hc, sub_add_cancel]

/-- Along an arc of the boundary that meets the fibre over a point off the knot the base point
stays at that point. -/
theorem fst_eq_of_preconnected (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) {T : Set ℝ}
    (hT : IsPreconnected T) (hT' : ∀ r ∈ T, ∀ i, r ≠ D.puncture i) {r₀ : ℝ} (h0 : r₀ ∈ T)
    (he : (D.toFun r₀).1 = p) {s : ℝ} (hs : s ∈ T) : (D.toFun s).1 = p := by
  have hclosed : IsClosed (Set.range (K 0)) :=
    ((K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous).isClosed
  have hcont : ContinuousOn (fun r : ℝ => (D.toFun r).1) T :=
    continuous_fst.comp_continuousOn (D.contDiffOn.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun r hr =>
        ⟨by simp, fun i => Complex.ofReal_injective.ne (hT' r hr i)⟩)
  by_contra hne
  obtain ⟨z, -, h1, h2⟩ := isPreconnected_closed_iff.1 (hT.image _ hcont) _ _
    isClosed_singleton hclosed
    (by
      rintro _ ⟨r, hr, rfl⟩
      rcases D.boundary r (hT' r hr) with ⟨-, t, ht, -⟩ | ⟨h, -⟩
      exacts [Or.inr ⟨t, ht⟩, Or.inl h])
    ⟨p, ⟨r₀, h0, he⟩, rfl⟩
    ⟨_, ⟨s, hs, rfl⟩, by
      rcases D.boundary s (hT' s hs) with ⟨-, t, ht, -⟩ | ⟨h, -⟩
      exacts [⟨t, ht⟩, (hne h).elim]⟩
  obtain ⟨t, ht⟩ := h2
  exact hp t (ht.trans h1)

/-- With the point off the knot, a disc of the shape of the product has its arc between the two
positive punctures on the fibre and all others on the conormal. -/
theorem productShape_arcs (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) (h : D.IsProductShape)
    (i : Fin D.arity) (hi : (i : ℕ) + 1 = D.arity) (s : ℝ) (hs : ∀ j, s ≠ D.puncture j) :
    (D.puncture i < s → D.toFun s ∈ fibreCone p) ∧
      (s < D.puncture i → D.toFun s ∈ conormalCone K) := by
  have hclosed : IsClosed (Set.range (K 0)) :=
    ((K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous).isClosed
  obtain ⟨-, h0, hpos, hfrom, -⟩ := h
  rw [show (⟨D.arity - 1, by omega⟩ : Fin D.arity) = i from Fin.ext (by dsimp only; omega)]
    at hpos hfrom
  have hle : ∀ j, D.puncture j ≤ D.puncture i := fun j =>
    D.puncture_strictMono.monotone (Fin.le_def.2 (by omega))
  refine ⟨fun hlt => (D.boundary s hs).resolve_left fun hK => ?_,
    fun hlt => (D.boundary s hs).resolve_right fun hf => ?_⟩
  · -- the arc to infinity begins at the end of the chord to the point
    have hlim := tendsto_right D i
    rw [hpos, cond_true, hfrom.2.1] at hlim
    obtain ⟨-, t, ht, -⟩ := hK
    have hne : ∀ r ∈ Set.Ioi (D.puncture i), ∀ j, r ≠ D.puncture j :=
      fun r hr j e => absurd (Set.mem_Ioi.1 hr) (not_lt.2 (e ▸ hle j))
    obtain ⟨t', ht'⟩ := hclosed.mem_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rcases D.boundary r (hne r hr) with ⟨-, t', ht', -⟩ | ⟨he, -⟩
      · exact ⟨t', ht'⟩
      · exact absurd (ht.trans (fst_eq_of_preconnected hp D isPreconnected_Ioi hne hr he hlt))
          (hp t))
    exact hp t' ht'
  · -- the arc to the next puncture ends on the knot
    obtain ⟨j, hj, hmin⟩ : ∃ j, s < D.puncture j ∧
        ∀ k, s < D.puncture k → D.puncture j ≤ D.puncture k := by
      obtain ⟨j, hj, hmin⟩ := ((Finset.univ.filter fun k => s < D.puncture k)).exists_min_image
        D.puncture ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩
      exact ⟨j, (Finset.mem_filter.1 hj).2, fun k hk => hmin k (by simp [hk])⟩
    obtain ⟨t, ht⟩ : ∃ t, K 0 t =
        bif D.isPositive j then (D.chord j).start.1 else (D.chord j).finish.1 := by
      by_cases hj' : (j : ℕ) + 1 = D.arity
      · rw [show j = i from Fin.ext (by omega), hpos, cond_true]
        exact ⟨hfrom.1.choose, hfrom.1.choose_spec.1⟩
      · have hjp : (D.chord j).IsPure := by
          obtain ⟨-, k, hk, -, -, h⟩ := D.shape.resolve_left fun h =>
            Bool.false_ne_true ((h i).symm.trans hpos)
          exact (h j fun e => hj' (e ▸ hk)).2
        cases D.isPositive j
        exacts [⟨hjp.2.choose, hjp.2.choose_spec.1⟩, ⟨hjp.1.choose, hjp.1.choose_spec.1⟩]
    refine hp t (ht.trans (tendsto_nhds_unique (tendsto_left D j) ?_))
    refine (tendsto_const_nhds (x := p)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hj] with r hr
    refine (fst_eq_of_preconnected hp D isPreconnected_Ico (fun q hq k e => ?_)
      ⟨le_rfl, hj⟩ hf.1 ⟨hr.1.le, hr.2⟩).symm
    subst e
    rcases hq.1.eq_or_lt with e | e
    · exact hs k e
    · exact (hmin k e).not_gt hq.2

/-! ### Discs of the conormal torus -/

/-- The two forms of convergence to a pure chord agree. -/
theorem isAsymptotic_iff (u : ℂ → Phase) (x σ : ℝ) (c : LinkChord K p) (h : c.IsPure) :
    IsAsymptoticToCylinder u x σ (c.cylinder false) ↔ IsAsymptoticTo u x σ (c.toReebChord h) := by
  have e : ∀ a : ℝ, (fun w => ((u (x + Complex.exp w)).1 - (c.cylinder false w).1,
      ‖(c.cylinder false w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (c.cylinder false w).2))) =
      fun w => ((u (x + Complex.exp w)).1 - (chordCylinder (c.toReebChord h) w).1,
        (Real.exp ((c.toReebChord h).length / Real.pi * w.re))⁻¹ • (u (x + Complex.exp w)).2 -
          a • (c.toReebChord h).start.2) := fun a => funext fun w => by
    refine Prod.ext (by simp [LinkChord.cylinder, flowCylinder, chordCylinder,
      LinkChord.toReebChord]) ?_
    simp only [(norm_cylinder c w).1, smul_sub]
    simp [LinkChord.cylinder, flowCylinder, LinkChord.toReebChord, smul_smul, mul_comm a,
      Real.exp_ne_zero]
  simp only [IsAsymptoticToCylinder, IsAsymptoticTo, e]

/-- A disc of the conormal torus is a disc of the link of the shape of the differential. -/
theorem exists_linkDisc_of_punctured (p : Space) (D : ConeDisc K J) :
    ∃ E : LinkDisc K p J, E.IsDifferentialShape ∧ E.toFun = D.toFun ∧ E.top.IsPure ∧
      E.arity = D.arity := by
  let f : ReebChord K → LinkChord K p := fun c =>
    ⟨c.start, c.length, c.length_pos, Or.inl c.start_mem, Or.inl c.finish_mem⟩
  have hf : ∀ c, (f c).IsPure := fun c => ⟨c.start_mem, c.finish_mem⟩
  exact ⟨
    { arity := D.arity, puncture := D.puncture, puncture_strictMono := D.puncture_strictMono
      isPositive := fun _ => false, toFun := D.toFun, top := f D.positive
      chord := fun i => f (D.negative i), shape := .inl fun _ => rfl, contDiffOn := D.contDiffOn
      fibre_ne_zero := D.fibre_ne_zero, holomorphic := D.holomorphic
      boundary := fun s hs => Or.inl (D.boundary s hs)
      asymptotic_top := (isAsymptotic_iff _ _ _ _ (hf _)).2 D.asymptotic_positive
      asymptotic := fun i => (isAsymptotic_iff _ _ _ _ (hf _)).2 (D.asymptotic_negative i)
      cylindrical := D.cylindrical },
    fun _ => rfl, rfl, hf _, rfl⟩

/-- Conversely, with the point off the knot, a disc of the shape of the differential with pure
chords is a disc of the conormal torus: none of its boundary reaches the fibre. -/
theorem exists_punctured_of_linkDisc (hp : ∀ s, K 0 s ≠ p)
    (D : LinkDisc K p J)
    (hD : D.IsDifferentialShape) (ht : D.top.IsPure) (hc : ∀ i, (D.chord i).IsPure) :
    ∃ E : ConeDisc K J, E.toFun = D.toFun ∧ E.positive = D.top.toReebChord ht ∧
      E.arity = D.arity := by
  have hclosed : IsClosed (Set.range (K 0)) :=
    ((K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous).isClosed
  have hb : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → D.toFun s ∈ conormalCone K := by
    intro s₀ hs₀
    refine (D.boundary s₀ hs₀).resolve_right fun hf => ?_
    -- on the interval from `s₀` to the next puncture the point stays at `p`
    have stay : ∀ T : Set ℝ, IsPreconnected T → s₀ ∈ T → (∀ s ∈ T, ∀ i, s ≠ D.puncture i) →
        ∀ s ∈ T, (D.toFun s).1 = p :=
      fun T hT h0 hT' s hs => fst_eq_of_preconnected hp D hT hT' h0 hf.1 hs
    by_cases hex : ∃ i, s₀ < D.puncture i
    · -- to the left of the next puncture
      obtain ⟨i, hi, hmin⟩ : ∃ i, s₀ < D.puncture i ∧
          ∀ j, s₀ < D.puncture j → D.puncture i ≤ D.puncture j := by
        obtain ⟨i, hi, hmin⟩ := ((Finset.univ.filter fun i => s₀ < D.puncture i)).exists_min_image
          D.puncture (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
        exact ⟨i, (Finset.mem_filter.1 hi).2, fun j hj => hmin j (by simp [hj])⟩
      have hlim : Tendsto (fun _ : ℝ => p) (𝓝[<] D.puncture i) (𝓝 (D.chord i).finish.1) := by
        have := tendsto_left D i
        rw [hD i, cond_false] at this
        refine this.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hi] with s hs
        refine stay _ isPreconnected_Ico ⟨le_rfl, hi⟩ (fun r hr j e => ?_) s ⟨hs.1.le, hs.2⟩
        subst e
        rcases hr.1.eq_or_lt with e | e
        · exact hs₀ j e
        · exact (hmin j e).not_gt hr.2
      obtain ⟨t, ht, -⟩ := (hc i).2
      exact hp t (ht.trans (tendsto_nhds_unique hlim tendsto_const_nhds))
    · -- to infinity
      simp only [not_exists, not_lt] at hex
      obtain ⟨a, -, hd⟩ := D.asymptotic_top
      obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
      have hlim : Tendsto (fun _ : ℝ => p) atTop (𝓝 D.top.start.1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (show Tendsto (fun r => C * Real.exp (-δ * r)) atTop (𝓝 0) by
            simpa using (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
        filter_upwards [eventually_ge_atTop R,
          Real.tendsto_exp_atTop.eventually (eventually_ge_atTop s₀)] with r hr hs
        have := hC (r : ℂ) ⟨by simp, by simp [Real.pi_pos.le]⟩ (by simpa using hr)
        rw [norm_iteratedFDerivWithin_zero] at this
        have e := stay (Set.Ici s₀) isPreconnected_Ici Set.self_mem_Ici
          (fun q hq j e => hs₀ j (le_antisymm (le_of_le_of_eq hq e) (hex j))) _ hs
        simp only [Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp, (cylinder_edges _ _).1, e,
          Prod.norm_def, max_le_iff, Complex.ofReal_re, one_mul] at this
        exact this.1
      obtain ⟨t, ht', -⟩ := ht.1
      exact hp t (ht'.trans (tendsto_nhds_unique hlim tendsto_const_nhds))
  exact ⟨
    { arity := D.arity, puncture := D.puncture, puncture_strictMono := D.puncture_strictMono
      toFun := D.toFun, positive := D.top.toReebChord ht
      negative := fun i => (D.chord i).toReebChord (hc i), contDiffOn := D.contDiffOn
      fibre_ne_zero := D.fibre_ne_zero, holomorphic := D.holomorphic, boundary := hb
      asymptotic_positive := (isAsymptotic_iff _ _ _ _ ht).1 D.asymptotic_top
      asymptotic_negative := fun i =>
        (isAsymptotic_iff _ _ _ _ (hc i)).1 (hD i ▸ D.asymptotic i)
      cylindrical := D.cylindrical }, rfl, rfl, rfl⟩

/-- Convergence is to a positive multiple of the cylinder: the strip with the covectors turned
round does not converge to it. -/
theorem not_isAsymptotic_opposite (c : LinkChord K p) :
    ¬ IsAsymptoticToCylinder (flowStrip c.start c.length (-1) 0) 0 1 (c.cylinder false) := by
  rintro ⟨a, ha, hd⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  have key : ∀ᶠ r : ℝ in atTop, 1 + a ≤ C * Real.exp (-δ * r) := by
    filter_upwards [eventually_ge_atTop R] with r hr
    have := hC (r : ℂ) ⟨by simp, by simp [Real.pi_pos.le]⟩ (by simpa using hr)
    rw [norm_iteratedFDerivWithin_zero] at this
    simp only [Complex.ofReal_zero, zero_add, Prod.norm_def, max_le_iff, Complex.ofReal_re,
      one_mul] at this
    have h2 := this.2
    rw [flowStrip_exp_zero (by simp) (by simp [Real.pi_pos.le])] at h2
    simp only [(norm_cylinder _ _).1] at h2
    simp only [LinkChord.cylinder, flowCylinder, cond_false, Complex.ofReal_re, smul_smul] at h2
    rw [← sub_smul, smul_smul, norm_smul, norm_start, mul_one] at h2
    have e : (Real.exp (c.length / Real.pi * r))⁻¹ * ((-1) * Real.exp (c.length / Real.pi * r) -
        a * Real.exp (c.length / Real.pi * r)) = -(1 + a) := by
      have := Real.exp_ne_zero (c.length / Real.pi * r)
      field_simp
      ring
    rw [e, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)] at h2
    exact h2
  have l : Tendsto (fun r : ℝ => C * Real.exp (-δ * r)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  have := ge_of_tendsto l key
  linarith

/-! ### Equality of discs -/

/-- A disc is the same as itself. -/
theorem isSame_refl (D : LinkDisc K p J) : D.IsSame D :=
  ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, rfl, by simp⟩, fun z _ => by simp⟩

/-- Being the same is symmetric. -/
theorem isSame_symm {D E : LinkDisc K p J} (h : D.IsSame E) : E.IsSame D := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  refine ⟨a⁻¹, inv_pos.2 ha, -(b / a), c⁻¹, inv_pos.2 hc, e.symm, ht.symm, fun i => ?_,
    fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hi (Fin.cast e.symm i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1 h2 h3
    exact ⟨h1.symm, h2.symm, by rw [h3]; field_simp; ring⟩
  · have hm : ((a⁻¹ : ℝ) : ℂ) * z + ((-(b / a) : ℝ) : ℂ) ∈ puncturedHalf E.puncture := by
      refine ⟨by simpa using mul_nonneg (inv_pos.2 ha).le hz.1, fun i he => ?_⟩
      refine hz.2 (Fin.cast e.symm i) ?_
      obtain ⟨-, -, h3⟩ := hi (Fin.cast e.symm i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h3
      rw [h3]
      have : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z + ((-(b / a) : ℝ) : ℂ)) = a * (E.puncture i : ℂ) :=
        by rw [he]
      push_cast at this ⊢
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp at this ⊢
      linear_combination this
    rw [hf _ hm]
    have : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z + ((-(b / a) : ℝ) : ℂ)) + b = z := by
      push_cast
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp
      ring
    rw [this]
    simp [smul_smul, hc.ne']

/-- Being the same is transitive. -/
theorem isSame_trans {D E F : LinkDisc K p J} (h : D.IsSame E) (h' : E.IsSame F) : D.IsSame F := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  obtain ⟨a', ha', b', c', hc', e', ht', hi', hf'⟩ := h'
  refine ⟨a * a', mul_pos ha ha', a * b' + b, c' * c, mul_pos hc' hc, e.trans e', ht.trans ht',
    fun i => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hi i
    obtain ⟨g1, g2, g3⟩ := hi' (Fin.cast e i)
    exact ⟨g1.trans h1, g2.trans h2, by rw [h3, g3]; simp only [Fin.cast_cast]; ring⟩
  · have hm : ((a' : ℝ) : ℂ) * z + (b' : ℂ) ∈ puncturedHalf E.puncture := by
      refine ⟨by simpa using mul_nonneg ha'.le hz.1, fun i he => ?_⟩
      refine hz.2 (Fin.cast e' i) ?_
      rw [(hi' i).2.2] at he
      push_cast at he
      have hne : (a' : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
      exact mul_left_cancel₀ hne (add_right_cancel he)
    rw [hf' z hz, hf _ hm]
    simp only [smul_smul]
    push_cast
    ring_nf

/-- The same discs have the same dimension. -/
theorem dimension_eq_of_isSame {D E : LinkDisc K p J} (h : D.IsSame E) :
    D.dimension = E.dimension := by
  obtain ⟨a, -, b, c, -, e, ht, hi, -⟩ := h
  rw [LinkDisc.dimension, LinkDisc.dimension, ht]
  congr 1
  refine Fintype.sum_equiv (finCongr e) _ _ fun i => ?_
  simp [(hi i).1, (hi i).2.1]

/-- Translates of a strip in the symplectisation are the same disc. -/
theorem isSame_translate (hJ : IsCylindrical J) (c : LinkChord K p) {a : ℝ} (ha : 0 < a) :
    (trivialStrip hJ c one_pos).IsSame (trivialStrip hJ c ha) :=
  ⟨1, one_pos, 0, a, ha, rfl, rfl, fun i => ⟨rfl, rfl, by simp [trivialStrip]⟩, fun z _ => by
    simp [trivialStrip, flowStrip, flowLine, smul_smul]⟩

/-- Every translate of a disc in the symplectisation, not only of a strip, is the same disc. -/
theorem exists_isSame_translated (D : LinkDisc K p J) {c : ℝ} (hc : 0 < c) :
    ∃ E : LinkDisc K p J, D.IsSame E ∧
      ∀ z, E.toFun z = ((D.toFun z).1, c • (D.toFun z).2) :=
  ⟨translateDisc D hc, ⟨1, one_pos, 0, c, hc, rfl, rfl,
    fun i => ⟨rfl, rfl, by simp [translateDisc]⟩,
    fun z _ => by simp [translateDisc, covectorScale_apply]⟩,
    fun _ => covectorScale_apply _ _⟩

/-- A disc composed with an automorphism of the half plane that fixes the origin and infinity is
the same disc. -/
theorem exists_isSame_rescaled (D : LinkDisc K p J) {a : ℝ} (ha : 0 < a) :
    ∃ E : LinkDisc K p J, D.IsSame E ∧ ∀ z, E.toFun z = D.toFun (a * z) :=
  ⟨rescaleDisc D ha, ⟨a, ha, 0, 1, one_pos, rfl, rfl,
    fun i => ⟨rfl, rfl, by
      show D.puncture i = a * (D.puncture i / a) + 0
      rw [add_zero, mul_div_cancel₀ _ ha.ne']⟩,
    fun z _ => by simp [rescaleDisc]⟩,
    fun _ => rfl⟩

/-- A strip moved along the boundary is the same disc. -/
theorem exists_isSame_moved : ∃ D E : LinkDisc ellipse !₂[0, 2, 0] standard,
    D.IsSame E ∧ D.arity = 1 ∧ (∀ i, D.puncture i = 0) ∧ (∀ j, E.puncture j = 1) ∧
      ∀ z, E.toFun z = D.toFun (z - 1) :=
  ⟨trivialStrip StructureModels.isCylindrical_standard toVertex one_pos,
    shiftedStrip StructureModels.isCylindrical_standard toVertex 1,
    ⟨1, one_pos, -1, 1, one_pos, rfl, rfl,
      fun i => ⟨rfl, rfl, by simp [trivialStrip, shiftedStrip]⟩,
      fun z _ => by simp [trivialStrip, shiftedStrip, ← sub_eq_add_neg]⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun z => by simp [trivialStrip, shiftedStrip]⟩

/-- Discs with the same punctures and chords may differ: a disc with two positive punctures and
its mirror image in the plane of the ellipse. -/
theorem exists_sameChords_not_isSame : ∃ D E : LinkDisc ellipse !₂[0, 2, 0] standard,
    ∃ h : D.arity = E.arity, D.top = E.top ∧
      (∀ i, E.chord (Fin.cast h i) = D.chord i ∧
        E.isPositive (Fin.cast h i) = D.isPositive i ∧
        D.puncture i = E.puncture (Fin.cast h i)) ∧ ¬ D.IsSame E := by
  refine ⟨mixedStrip, mirrorStrip, rfl, rfl, fun i => ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨a, -, b, c, hc, e, -, -, hf⟩
  have hI : I ∈ puncturedHalf mirrorStrip.puncture :=
    ⟨by simp, fun i he => by simpa [mirrorStrip, mixedStrip] using congrArg Complex.im he⟩
  have h := congrArg (fun v : Phase => v.2 2) (hf I hI)
  simp [mirrorStrip, mixedStrip, mirror_apply, mixedMap, mixedLine, vertex, upward] at h
  linarith

/-- Strips over different chords are different discs. -/
theorem not_isSame_of_ne (hJ : IsCylindrical J) {c d : LinkChord K p} (h : c ≠ d) :
    ¬ (trivialStrip hJ c one_pos).IsSame (trivialStrip hJ d one_pos) := by
  rintro ⟨-, -, -, -, -, -, e, -, -⟩
  exact h e

/-- In the interior a disc solves the Cauchy-Riemann equation and avoids the zero section. -/
theorem interior (D : LinkDisc K p J) {z : ℂ} (hz : 0 < z.im) :
    fderiv ℝ D.toFun z 1 + J (D.toFun z) (fderiv ℝ D.toFun z I) = 0 ∧ (D.toFun z).2 ≠ 0 := by
  have hn : upperHalf ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun w (hw : 0 < w.im) => hw.le
  have hm : z ∈ puncturedHalf D.puncture := ⟨hz.le, fun i e => by simp [e] at hz⟩
  refine ⟨?_, D.fibre_ne_zero z hm⟩
  rw [← fderivWithin_of_mem_nhds hn]
  exact D.holomorphic z hm

/-- **A disc solves the Cauchy-Riemann equation**: the strip over a chord can be changed near one
point of the interior so that it is a disc for no structure. -/
theorem exists_changed_strip (c : LinkChord K p) :
    ∃ u : ℂ → Phase, ContDiffOn ℝ ∞ u {z | 0 ≤ z.im ∧ z ≠ 0} ∧ (∀ z, (u z).2 ≠ 0) ∧
      (∀ z, 1 ≤ ‖z - 2 * I‖ → u z = flowStrip c.start c.length 1 0 z) ∧
      ∀ (J : Phase → Phase →L[ℝ] Phase) (D : LinkDisc K p J), D.toFun ≠ u := by
  let β : ContDiffBump (2 * I : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  -- near `2 * I` this map forgets the height
  let φ : ℂ → ℂ := fun z => z - ((β z * (z.im - 2) : ℝ) : ℂ) * I
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_id.sub ((Complex.ofRealCLM.contDiff.comp
      (β.contDiff.mul (Complex.imCLM.contDiff.sub contDiff_const))).mul contDiff_const)
  have him : ∀ z, (φ z).im = (1 - β z) * z.im + β z * 2 := fun z => by simp [φ]; ring
  have hout : ∀ z, 1 ≤ ‖z - 2 * I‖ → φ z = z := fun z hz => by
    simp [φ, β.zero_of_le_dist (by simpa [dist_eq_norm] using hz)]
  have hmap : ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → 0 ≤ (φ z).im ∧ φ z ≠ ((0 : ℝ) : ℂ) := fun z hz h0 => by
    have h1 := mul_nonneg (sub_nonneg.2 (β.le_one (x := z))) hz
    have h2 := β.nonneg' z
    refine ⟨by rw [him]; linarith, fun e => h0 ?_⟩
    have e' : (1 - β z) * z.im + β z * 2 = 0 := by rw [← him, e]; simp
    simpa [φ, show β z = 0 by linarith] using e
  refine ⟨fun z => flowStrip c.start c.length 1 0 (φ z), fun z hz =>
    ((contDiffAt_flowStrip (hmap z hz.1 hz.2).1 (hmap z hz.1 hz.2).2).comp z
      hφ.contDiffAt).contDiffWithinAt,
    fun z => flowStrip_snd_ne_zero (norm_start c) one_ne_zero _,
    fun z hz => congrArg _ (hout z hz), fun J D hD => ?_⟩
  have h0 : (2 * I : ℂ) - (0 : ℝ) ≠ 0 := by simp
  have e : D.toFun =ᶠ[𝓝 (2 * I)] fun z =>
      flowStrip c.start c.length 1 0 (Complex.reCLM.smulRight (1 : ℂ) z + 2 * I) := by
    rw [hD]
    filter_upwards [β.eventuallyEq_one] with z hz
    refine congrArg _ (Complex.ext ?_ ?_) <;> simp [φ, hz]
  have hG := (hasFDerivAt_flowLine (x := c.start) (L := c.length) (a := 1) _).comp (2 * I)
    (((hasDerivAt_halfLog (by simp) h0).comp_sub_const (2 * I)
      ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ)
  have hd := (HasFDerivAt.comp (2 * I) (g := flowStrip c.start c.length 1 0)
    (by rw [show Complex.reCLM.smulRight (1 : ℂ) (2 * I) + 2 * I = 2 * I by simp]; exact hG)
    ((Complex.reCLM.smulRight (1 : ℂ)).hasFDerivAt.add_const _)).congr_of_eventuallyEq e
  have h := D.holomorphic (2 * I) ⟨by simp, fun i e => by simpa using congrArg Complex.im e⟩
  rw [show upperHalf = {w : ℂ | 0 ≤ w.im} from rfl,
    fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper (by simp)) hd.differentiableAt, hd.fderiv] at h
  simpa [flowLineDeriv, c.length_pos.ne', unit_ne_zero (norm_start c)] using congrArg Prod.fst h

/-- A constant map is no disc. -/
theorem not_constant (D : LinkDisc K p J) (x : Phase) :
    ¬ ∀ z ∈ puncturedHalf D.puncture, D.toFun z = x := by
  intro h
  obtain ⟨a, ha, hd⟩ := D.asymptotic_top
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  have hk : 0 < D.top.length / Real.pi := div_pos D.top.length_pos Real.pi_pos
  have key : ∀ᶠ r : ℝ in atTop, a ≤ C * Real.exp (-δ * r) +
      (Real.exp (D.top.length / Real.pi * r))⁻¹ * ‖x.2‖ := by
    filter_upwards [eventually_ge_atTop R, eventually_all.2 fun i =>
      Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (D.puncture i))] with r hr hi
    have := hC (r : ℂ) ⟨by simp, by simp [Real.pi_pos.le]⟩ (by simpa using hr)
    rw [norm_iteratedFDerivWithin_zero] at this
    have hm : ((0 : ℝ) : ℂ) + Complex.exp (r : ℂ) ∈ puncturedHalf D.puncture := by
      rw [Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp]
      exact ⟨by simp, fun i => by exact_mod_cast (hi i).ne'⟩
    rw [h _ hm] at this
    simp only [Prod.norm_def, max_le_iff, Complex.ofReal_re, one_mul, norm_smul, norm_inv,
      (norm_cylinder _ _).1] at this
    have e : ‖a • (D.top.cylinder false (r : ℂ)).2‖ =
        a * Real.exp (D.top.length / Real.pi * r) := by
      simp [norm_smul, (norm_cylinder _ _).1, ha.le]
    have hx := norm_le_norm_add_norm_sub' (a • (D.top.cylinder false (r : ℂ)).2) x.2
    rw [e] at hx
    have he := Real.exp_pos (D.top.length / Real.pi * r)
    have h2 := this.2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, inv_mul_le_iff₀ he, norm_sub_rev] at h2
    refine le_of_mul_le_mul_right ?_ he
    rw [add_mul, mul_right_comm _ ‖x.2‖, inv_mul_cancel₀ he.ne', one_mul]
    linarith
  have l : Tendsto (fun r : ℝ => C * Real.exp (-δ * r) +
      (Real.exp (D.top.length / Real.pi * r))⁻¹ * ‖x.2‖) atTop (𝓝 (C * 0 + 0 * ‖x.2‖)) :=
    ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).add
    (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).inv_tendsto_atTop).mul_const _)
  have := ge_of_tendsto l key
  linarith

end KnotContact.LinkDiscSanity

end
