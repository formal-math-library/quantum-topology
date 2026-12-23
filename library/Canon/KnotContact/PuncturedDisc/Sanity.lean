/-
Tests of punctured discs on conormal cones.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.KnotContact.Conormal.Sanity
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.KnotContact.PuncturedDisc.Witnesses.WidthStrip
import Canon.Lemmas.ContactCurves.ConormalDGA.Action
import Canon.Lemmas.KnotContact.PuncturedDisc.ChainDisc
import Canon.Lemmas.KnotContact.PuncturedDisc.CollinearDisc
import Canon.Lemmas.KnotContact.PuncturedDisc.EndPoints
import Canon.Lemmas.KnotContact.StripMap

/-!
# Tests of punctured discs

The cylinder over a chord is a disc with one negative puncture and is not rigid.  There are rigid
discs with one negative puncture and with two: a strip from the short axis of an oval to the long
one, and a disc over a chord made up of two others.  A constant map is no disc; in the interior of
the half plane a disc is holomorphic and off the zero section; it is continuous up to the boundary,
which is over the knot and runs between the ends of the chords; its negative chords are together no
longer than the positive one.

A chord made up of others has a disc with these at any given punctures.  Two of these discs are the
same if and only if an automorphism of the half plane carries the punctures of one to those of the
other, so that there are discs with the same chords that are not the same.
-/

noncomputable section

namespace KnotContact.PuncturedDiscSanity

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter (Tendsto atTop atBot)
open StructureModels (standard)
open CylindricalStructureSanity (isCylindrical_standard)
open RigidDiscs

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The cylinder over a chord, translated by `T` in the logarithm, is a disc with one negative
puncture, at the same chord. -/
def trivialCylinder (hJ : IsCylindrical J) (c : ReebChord K) (T : ℝ) : ConeDisc K J where
  arity := 1
  puncture := fun _ => 0
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  toFun := stripMap c T
  positive := c
  negative _ := c
  contDiffOn z hz :=
    (contDiffAt_stripMap c T hz.1 (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := stripMap_snd_ne_zero c T z
  holomorphic z hz := fderivWithin_stripMap hJ c T hz.1 (by simpa using hz.2 0)
  boundary s hs := stripMap_mem_cone c T (hs 0)
  asymptotic_positive := ⟨Real.exp (c.length / Real.pi * T), Real.exp_pos _, fun n =>
    ⟨1, one_pos, 0, 0, fun w hw _ => by
      rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
        (fun v hv => by
          simp [stripMap_exp c T hv.1 hv.2, chordCylinder, smul_smul,
            mul_comm (Real.exp (c.length / Real.pi * T))]) hw n]
      simp⟩⟩
  asymptotic_negative i := ⟨Real.exp (c.length / Real.pi * T), Real.exp_pos _, fun n =>
    ⟨1, one_pos, 0, 0, fun w hw _ => by
      rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
        (fun v hv => by
          simp [stripMap_exp c T hv.1 hv.2, chordCylinder, smul_smul,
            mul_comm (Real.exp (c.length / Real.pi * T))]) hw n]
      simp⟩⟩
  cylindrical := hJ

/-- Every chord has a disc with it at the positive and at the one negative puncture, which is at
the origin, whose map is the cylinder over the chord. -/
theorem exists_trivialCylinder (hJ : IsCylindrical J) (c : ReebChord K) :
    ∃ D : ConeDisc K J, D.positive = c ∧ D.arity = 1 ∧
      (∀ i, D.negative i = c ∧ D.puncture i = 0) ∧
      ∀ w : ℂ, 0 ≤ w.im → w.im ≤ Real.pi → D.toFun (Complex.exp w) =
        (c.start.1 + (w.im / Real.pi * c.length) • c.start.2,
          Real.exp (c.length / Real.pi * w.re) • c.start.2) :=
  ⟨trivialCylinder hJ c 0, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun w h0 hπ => by
    simp [trivialCylinder, stripMap_exp c 0 h0 hπ]⟩

/-- An ellipse with its long axis has such a disc for a standard structure. -/
theorem exists_disc_ellipse : ∃ D : ConeDisc ellipse standard,
    D.positive.start.1 = !₂[2, 0, 0] ∧ D.arity = 1 := by
  obtain ⟨c, hc⟩ := ConormalSanity.exists_axes.1
  exact ⟨trivialCylinder isCylindrical_standard c 0, hc, rfl⟩

/-- It runs from the start of the chord on the positive boundary ray to its end on the other. -/
theorem trivialCylinder_apply (hJ : IsCylindrical J) (c : ReebChord K) :
    ((trivialCylinder hJ c 0).toFun (1 : ℝ)).1 = c.start.1 ∧
      ((trivialCylinder hJ c 0).toFun (-1 : ℝ)).1 = c.finish.1 :=
  ⟨stripMap_fst_pos c 0 one_pos, stripMap_fst_neg c 0 (by norm_num)⟩

/-- In the interior of the half plane a disc solves the Cauchy-Riemann equation. -/
theorem holomorphic_interior (D : ConeDisc K J) {z : ℂ} (hz : 0 < z.im) :
    fderiv ℝ D.toFun z 1 + J (D.toFun z) (fderiv ℝ D.toFun z I) = 0 := by
  have hn : upperHalf ∈ nhds z :=
    Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun w (hw : 0 < w.im) => hw.le
  rw [← fderivWithin_of_mem_nhds hn]
  exact D.holomorphic z ⟨hz.le, fun i e => by simp [e] at hz⟩

/-- In the interior of the half plane a disc avoids the zero section. -/
theorem fibre_ne_zero_interior (D : ConeDisc K J) {z : ℂ} (hz : 0 < z.im) :
    (D.toFun z).2 ≠ 0 :=
  D.fibre_ne_zero z ⟨hz.le, fun i e => by simp [e] at hz⟩

/-- The boundary of a disc on the ellipse misses the centre, through which the cylinders over the two
axes pass. -/
theorem apply_ofReal_fst_ne_zero (D : ConeDisc ellipse J) {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) :
    (D.toFun s).1 ≠ 0 := fun h => by
  obtain ⟨-, t, ht, -⟩ := D.boundary s hs
  rw [h, ellipse_apply] at ht
  have h0 : 2 * Real.cos t = 0 := congrArg (fun v : Space => v 0) ht
  have h1 : Real.sin t = 0 := congrArg (fun v : Space => v 1) ht
  nlinarith [Real.cos_sq_add_sin_sq t]

/-- On the ellipse the covector at a boundary point vanishes on the tangent line. -/
theorem apply_ofReal_normal (D : ConeDisc ellipse J) {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) :
    (D.toFun s).1 0 * (D.toFun s).2 1 = 4 * ((D.toFun s).1 1 * (D.toFun s).2 0) := by
  obtain ⟨-, t, ht, h⟩ := D.boundary s hs
  rw [deriv_ellipse, EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← ht, ellipse_apply]
  simp [Matrix.vecHead, Matrix.vecTail] at h ⊢
  linarith

/-- A disc is continuous up to the boundary, also at the boundary points. -/
theorem continuousWithinAt_boundary (D : ConeDisc K J) {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) :
    ContinuousWithinAt D.toFun {z | 0 ≤ z.im} s :=
  D.continuousWithinAt_upperHalf ⟨by simp, fun i => by exact_mod_cast hs i⟩

/-- **The boundary arcs run between the ends of the chords**: from the start of the positive chord
at `+∞` to its finish at `-∞`, and at a negative puncture from the start of its chord on the right
to the finish on the left. -/
theorem tendsto_boundary (D : ConeDisc K J) :
    Tendsto (fun s : ℝ => (D.toFun s).1) atTop (𝓝 D.positive.start.1) ∧
      Tendsto (fun s : ℝ => (D.toFun s).1) atBot (𝓝 D.positive.finish.1) ∧
      ∀ i, Tendsto (fun s : ℝ => (D.toFun s).1) (𝓝[>] D.puncture i)
          (𝓝 (D.negative i).start.1) ∧
        Tendsto (fun s : ℝ => (D.toFun s).1) (𝓝[<] D.puncture i)
          (𝓝 (D.negative i).finish.1) :=
  D.tendsto_boundary

/-- The trivial cylinder is not rigid. -/
theorem not_isRigid_trivialCylinder (hJ : IsCylindrical J) (c : ReebChord K) :
    ¬ (trivialCylinder hJ c 0).IsRigid := by
  show ¬ c.degree = ∑ _ : Fin 1, c.degree + 1
  simp

/-- A rigid disc never has a chord of degree zero at its positive puncture. -/
theorem degree_ne_zero_of_isRigid (D : ConeDisc K J) (h : D.IsRigid) :
    D.positive.degree ≠ 0 := by
  rw [h]
  exact Nat.succ_ne_zero _

/-- A rigid disc with one negative puncture lowers the degree by one. -/
theorem isRigid_iff_of_arity_one (D : ConeDisc K J) (h : D.arity = 1) :
    D.IsRigid ↔ ∀ i, D.positive.degree = (D.negative i).degree + 1 := by
  have hu : ∀ i j : Fin D.arity, i = j := fun i j => by
    apply Fin.ext
    omega
  have i₀ : Fin D.arity := ⟨0, by omega⟩
  have e : ∑ i, (D.negative i).degree = (D.negative i₀).degree :=
    Finset.sum_eq_single i₀ (fun j _ hj => absurd (hu j i₀) hj) (by simp)
  rw [ConeDisc.IsRigid, e]
  exact ⟨fun h i => hu i₀ i ▸ h, fun h => h i₀⟩

/-- The strip between the axes of an oval is rigid: its positive puncture is at a chord of degree
two and its one negative puncture at a chord of degree one. -/
theorem exists_isRigid_one : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (D : ConeDisc K J), D.positive.degree = 2 ∧
      List.ofFn (fun i => (D.negative i).degree) = [1] ∧ D.IsRigid :=
  ⟨_, _, widthStrip, degree_longWidth,
    congrArg (fun d => [d]) degree_shortWidth, isRigid_widthStrip⟩

/-- A rigid disc with two negative punctures, for every structure: the negative chords, in the order
of the boundary, have the degrees one and zero. -/
theorem exists_isRigid_two (hJ : IsCylindrical J) : ∃ (K : SpaceKnot) (D : ConeDisc K J),
    D.positive.degree = 2 ∧ List.ofFn (fun i => (D.negative i).degree) = [1, 0] ∧ D.IsRigid :=
  ⟨_, collinearDisc hJ, degree_wholeChord,
    congrArg₂ (fun d e => [d, e]) degree_farChord degree_nearChord,
    isRigid_collinearDisc hJ⟩

/-- The negative chords of a disc are together no longer than the positive one. -/
theorem sum_length_le (D : ConeDisc K J) :
    ∑ i, (D.negative i).length ≤ D.positive.length :=
  ContactCurves.ConormalDGA.sum_length_le D

/-- A constant map is no disc. -/
theorem not_constant (D : ConeDisc K J) (x : Phase) :
    ¬ ∀ z ∈ puncturedHalf D.puncture, D.toFun z = x := by
  intro h
  obtain ⟨a, ha, hd⟩ := D.asymptotic_positive
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  have hpos : 0 < D.positive.length / Real.pi := div_pos D.positive.length_pos Real.pi_pos
  have key : ∀ᶠ r : ℝ in Filter.atTop,
      ‖(Real.exp (D.positive.length / Real.pi * r))⁻¹ • x.2 - a • D.positive.start.2‖ ≤
        C * Real.exp (-δ * r) := by
    have hbig : ∀ᶠ r : ℝ in Filter.atTop, ∀ i, D.puncture i < Real.exp r :=
      Filter.eventually_all.2 fun i =>
        Real.tendsto_exp_atTop.eventually (Filter.eventually_gt_atTop _)
    filter_upwards [Filter.eventually_ge_atTop R, hbig] with r hr hi
    have hw : ((r : ℂ)) ∈ endStrip := ⟨by simp, by simp [Real.pi_pos.le]⟩
    have := hC r hw (by simpa using hr)
    rw [norm_iteratedFDerivWithin_zero] at this
    have hm : ((0 : ℝ) : ℂ) + Complex.exp (r : ℂ) ∈ puncturedHalf D.puncture := by
      rw [Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp]
      exact ⟨by simp, fun i => by exact_mod_cast (hi i).ne'⟩
    rw [h _ hm] at this
    simp only [Prod.norm_def, max_le_iff, Complex.ofReal_re, one_mul] at this
    exact this.2
  have l1 : Filter.Tendsto (fun r : ℝ =>
      (Real.exp (D.positive.length / Real.pi * r))⁻¹ • x.2 - a • D.positive.start.2)
      Filter.atTop (nhds ((0 : ℝ) • x.2 - a • D.positive.start.2)) :=
    (((Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hpos)).inv_tendsto_atTop
      ).smul_const x.2).sub tendsto_const_nhds
  have l2 : Filter.Tendsto (fun r : ℝ => C * Real.exp (-δ * r)) Filter.atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  have := le_of_tendsto_of_tendsto l1.norm l2 key
  rw [zero_smul, zero_sub, norm_neg, mul_zero, norm_le_zero_iff, smul_eq_zero] at this
  exact this.elim ha.ne' (chord_covector_ne_zero _)

/-- A constant that is not zero does not decay at the end of the strip. -/
theorem not_isExpDecaying_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F)
    (hv : v ≠ 0) : ¬ IsExpDecaying 1 fun _ : ℂ => v := by
  intro h
  obtain ⟨δ, hδ, C, R, hC⟩ := h 0
  have key : ∀ᶠ r : ℝ in Filter.atTop, ‖v‖ ≤ C * Real.exp (-δ * r) := by
    filter_upwards [Filter.eventually_ge_atTop R] with r hr
    have := hC r ⟨by simp, by simp [Real.pi_pos.le]⟩ (by simpa using hr)
    simpa [norm_iteratedFDerivWithin_zero] using this
  have l : Filter.Tendsto (fun r : ℝ => C * Real.exp (-δ * r)) Filter.atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  have := le_of_tendsto_of_tendsto tendsto_const_nhds l key
  rw [mul_zero, norm_le_zero_iff] at this
  exact hv this

/-- There are no discs for a field that is a standard structure over the plane of the first two axes
and zero elsewhere, not even in this plane. -/
theorem isEmpty_indicator (K : SpaceKnot) :
    IsEmpty (ConeDisc K ({x : Phase | x.1 2 = 0}.indicator standard)) := by
  refine ⟨fun D => ?_⟩
  have h := D.cylindrical.apply_apply (!₂[0, 0, 1], !₂[1, 0, 0])
    (fun e => by simpa using congrArg (fun v : Space => v 0) e) (!₂[1, 0, 0], 0)
  rw [Set.indicator_of_notMem (by simp)] at h
  simpa using congrArg (fun v : Phase => v.1 0) h

/-- A disc is the same as itself. -/
theorem isSame_refl (D : ConeDisc K J) : D.IsSame D :=
  ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, by simp⟩, fun z _ => by simp⟩

/-- Being the same is symmetric. -/
theorem isSame_symm {D E : ConeDisc K J} (h : D.IsSame E) : E.IsSame D := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  refine ⟨a⁻¹, inv_pos.2 ha, -(b / a), c⁻¹, inv_pos.2 hc, e.symm, ht.symm, fun i => ?_,
    fun z hz => ?_⟩
  · obtain ⟨h1, h3⟩ := hi (Fin.cast e.symm i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1 h3
    exact ⟨h1.symm, by rw [h3]; field_simp; ring⟩
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hm : ((a⁻¹ : ℝ) : ℂ) * z + ((-(b / a) : ℝ) : ℂ) ∈ puncturedHalf E.puncture := by
      refine ⟨by simpa using mul_nonneg (inv_pos.2 ha).le hz.1, fun i he => ?_⟩
      refine hz.2 (Fin.cast e.symm i) ?_
      obtain ⟨-, h3⟩ := hi (Fin.cast e.symm i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h3
      rw [h3]
      push_cast at he ⊢
      field_simp at he ⊢
      linear_combination he
    rw [hf _ hm]
    have : (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z + ((-(b / a) : ℝ) : ℂ)) + b = z := by
      push_cast
      field_simp
      ring
    rw [this]
    simp [smul_smul, hc.ne']

/-- Being the same is transitive. -/
theorem isSame_trans {D E F : ConeDisc K J} (h : D.IsSame E) (h' : E.IsSame F) :
    D.IsSame F := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  obtain ⟨a', ha', b', c', hc', e', ht', hi', hf'⟩ := h'
  refine ⟨a * a', mul_pos ha ha', a * b' + b, c' * c, mul_pos hc' hc, e.trans e', ht.trans ht',
    fun i => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h3⟩ := hi i
    obtain ⟨g1, g3⟩ := hi' (Fin.cast e i)
    exact ⟨g1.trans h1, by rw [h3, g3]; simp only [Fin.cast_cast]; ring⟩
  · have hm : ((a' : ℝ) : ℂ) * z + (b' : ℂ) ∈ puncturedHalf E.puncture := by
      refine ⟨by simpa using mul_nonneg ha'.le hz.1, fun i he => ?_⟩
      refine hz.2 (Fin.cast e' i) ?_
      rw [(hi' i).2] at he
      push_cast at he
      have hne : (a' : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
      exact mul_left_cancel₀ hne (add_right_cancel he)
    rw [hf' z hz, hf _ hm]
    simp only [smul_smul]
    push_cast
    ring_nf

/-- Translates of a cylinder in the symplectisation are the same disc. -/
theorem isSame_translate (hJ : IsCylindrical J) (c : ReebChord K) (T : ℝ) :
    (trivialCylinder hJ c 0).IsSame (trivialCylinder hJ c T) := by
  refine ⟨1, one_pos, 0, Real.exp (c.length / Real.pi * T), Real.exp_pos _, rfl, rfl,
    fun i => ⟨rfl, by simp [trivialCylinder]⟩, fun z _ => ?_⟩
  simp [trivialCylinder, stripMap, stripLine, smul_smul, mul_add, Real.exp_add, mul_comm]

/-- A chord made up of others has a disc with these at any given punctures. -/
theorem exists_disc_of_isChain (hJ : IsCylindrical J) {k : ℕ} {c : ReebChord K}
    {d : Fin k → ReebChord K} (h : IsChain c d) {x : Fin k → ℝ} (hx : StrictMono x) :
    ∃ D : ConeDisc K J, D.positive = c ∧ List.ofFn D.negative = List.ofFn d ∧
      List.ofFn D.puncture = List.ofFn x :=
  ⟨chainDisc hJ h hx 0, rfl, rfl, rfl⟩

/-- Two discs over the same chain of chords are the same if and only if an automorphism of the half
plane carries the punctures of one to those of the other. -/
theorem isSame_chainDisc_iff (hJ : IsCylindrical J) {k : ℕ} {c : ReebChord K}
    {d : Fin k → ReebChord K} (h : IsChain c d) {x x' : Fin k → ℝ} (hx : StrictMono x)
    (hx' : StrictMono x') (T T' : ℝ) :
    (chainDisc hJ h hx T).IsSame (chainDisc hJ h hx' T') ↔
      ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ i, x i = a * x' i + b := by
  constructor
  · rintro ⟨a, ha, b, _, _, _, _, hi, _⟩
    exact ⟨a, ha, b, fun i => (hi i).2⟩
  · rintro ⟨a, ha, b, hi⟩
    refine ⟨a, ha, b, Real.exp ((T' - T - c.length * Real.log a) / Real.pi), Real.exp_pos _, rfl,
      rfl, fun i => ⟨rfl, hi i⟩, fun z (hz : z ∈ puncturedHalf x') => ?_⟩
    have e : chainLog d x T (a * z + b) =
        chainLog d x' T' z + (T - T' + c.length * Real.log a : ℝ) := by
      have h0 : ∑ i, ((d i).length : ℂ) * halfLog (a * z + b - x i) =
          ∑ i, (d i).length * halfLog (z - x' i) + (c.length * Real.log a : ℝ) := by
        rw [← h.2, Finset.sum_mul, Complex.ofReal_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : a * z + b - x i = a * (z - x' i) := by
          rw [hi i]
          push_cast
          ring
        rw [h1, halfLog_mul ha (by simpa using hz.1) (sub_ne_zero.2 (hz.2 i))]
        push_cast
        ring
      rw [chainLog, chainLog, h0]
      push_cast
      ring
    show chordPlane c.start (chainLog d x' T' z) =
      ((chordPlane c.start (chainLog d x T (a * z + b))).1,
        _ • (chordPlane c.start (chainLog d x T (a * z + b))).2)
    rw [e]
    refine Prod.ext ?_ ?_
    · simp [chordPlane]
    · simp only [chordPlane, Complex.add_re, Complex.ofReal_re, smul_smul, ← Real.exp_add]
      ring_nf

/-- A disc precomposed with a translation of the half plane is the same disc, though its puncture
is another. -/
theorem exists_isSame_shift : ∃ D D' : ConeDisc ellipse standard,
    D.IsSame D' ∧ (∃ i, D.puncture i = 0) ∧ (∀ i, D'.puncture i = 1) := by
  obtain ⟨c, -⟩ := ConormalSanity.exists_axes.1
  have h (b : ℝ) : StrictMono fun _ : Fin 1 => b := Subsingleton.strictMono _
  exact ⟨chainDisc isCylindrical_standard (isChain_self c) (h 0) 0,
    chainDisc isCylindrical_standard (isChain_self c) (h 1) 0,
    (isSame_chainDisc_iff _ _ _ _ _ _).2 ⟨1, one_pos, -1, by simp⟩, ⟨(0 : Fin 1), rfl⟩,
    fun _ => rfl⟩

/-- A disc precomposed with a dilation of the half plane is the same disc, though the distance of
its punctures is another. -/
theorem exists_isSame_dilate (hJ : IsCylindrical J) : ∃ (K : SpaceKnot) (D D' : ConeDisc K J),
    D.IsSame D' ∧ List.ofFn D.puncture = [0, 2] ∧ List.ofFn D'.puncture = [0, 1] := by
  have h (b : ℝ) (hb : 0 < b) : StrictMono ![0, b] := by simp [Fin.strictMono_iff_lt_succ, hb]
  exact ⟨_, chainDisc hJ isChain_wholeChord (h 2 two_pos) 0,
    chainDisc hJ isChain_wholeChord (h 1 one_pos) 0,
    (isSame_chainDisc_iff _ _ _ _ _ _).2 ⟨2, two_pos, 0, by simp [Fin.forall_fin_two]⟩, rfl, rfl⟩

/-- A disc translated in the symplectisation is the same disc, though its covectors are twice as
long. -/
theorem exists_isSame_double (hJ : IsCylindrical J) : ∃ (K : SpaceKnot) (D D' : ConeDisc K J),
    D.IsSame D' ∧ List.ofFn D.puncture = [0, 1] ∧ List.ofFn D'.puncture = [0, 1] ∧
      ∀ z, (D'.toFun z).2 = (2 : ℝ) • (D.toFun z).2 := by
  have h : StrictMono ![(0 : ℝ), 1] := by simp [Fin.strictMono_iff_lt_succ]
  refine ⟨_, chainDisc hJ isChain_wholeChord h 0,
    chainDisc hJ isChain_wholeChord h (Real.pi * Real.log 2),
    (isSame_chainDisc_iff _ _ _ _ _ _).2 ⟨1, one_pos, 0, by simp⟩, rfl, rfl, fun z => ?_⟩
  simp only [chainDisc, chainLog, chordPlane, Complex.add_re, Complex.ofReal_re, add_div,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.exp_add, Real.exp_log two_pos, smul_smul]
  simp [mul_comm]

/-- **The order of the punctures.**  For every structure there is a disc with the negative punctures
`0` and `1`, and each such disc has them in the order of the boundary. -/
theorem exists_punctures_in_order (hJ : IsCylindrical J) : ∃ K : SpaceKnot,
    (∃ D : ConeDisc K J, Set.range D.puncture = {0, 1}) ∧
      ∀ D : ConeDisc K J, Set.range D.puncture = {0, 1} → List.ofFn D.puncture = [0, 1] := by
  obtain ⟨K, D, -, -, hD, -⟩ := exists_isSame_double hJ
  refine ⟨K, ⟨D, Set.ext fun x => ?_⟩, fun D h => ?_⟩
  · rw [← List.mem_ofFn', hD]
    simp
  · refine (List.sortedLT_ofFn_iff.2 D.puncture_strictMono).eq_of_mem_iff
      (List.sortedLT_iff_pairwise.2 (by simp)) fun x => ?_
    rw [List.mem_ofFn', h]
    simp

/-- A knot with discs that are not the same although their chords are, for every structure: the
ratio of the distances of their punctures differs. -/
theorem exists_not_isSame_of_chords (hJ : IsCylindrical J) : ∃ (K : SpaceKnot)
    (D D' : ConeDisc K J), D.positive = D'.positive ∧
      List.ofFn D.negative = List.ofFn D'.negative ∧ ¬ D.IsSame D' := by
  have h (t : ℝ) (ht : 1 < t) : StrictMono ![0, 1, t] := by
    simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two, ht]
  refine ⟨_, chainDisc hJ isChain_fullChord (h 2 (by norm_num)) 0,
    chainDisc hJ isChain_fullChord (h 3 (by norm_num)) 0, rfl, rfl, fun hs => ?_⟩
  obtain ⟨a, -, b, hi⟩ := (isSame_chainDisc_iff hJ _ _ _ _ _).1 hs
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp at h0 h1 h2
  linarith

/-- The same discs have the same positive chord. -/
theorem positive_eq_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D') :
    D.positive = D'.positive := by
  obtain ⟨a, -, b, c, -, -, h, -⟩ := h
  exact h

/-- Of two discs that are the same both are rigid or neither is. -/
theorem isRigid_iff_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D') :
    D.IsRigid ↔ D'.IsRigid := by
  obtain ⟨a, -, b, c, -, e, ht, hi, -⟩ := h
  have hs : ∑ i, (D'.negative i).degree = ∑ i, (D.negative i).degree :=
    (Fintype.sum_equiv (finCongr e) _ _ fun i => by rw [← (hi i).1]; rfl).symm
  rw [ConeDisc.IsRigid, ConeDisc.IsRigid, hs, ht]

/-- The cylinders over the two axes of an ellipse are different discs. -/
theorem exists_not_isSame : ∃ D D' : ConeDisc ellipse standard, ¬ D.IsSame D' := by
  obtain ⟨⟨c, hc⟩, c', hc'⟩ := ConormalSanity.exists_axes
  refine ⟨trivialCylinder isCylindrical_standard c 0, trivialCylinder isCylindrical_standard c' 0,
    fun h => ?_⟩
  have e : c = c' := positive_eq_of_isSame h
  rw [e, hc'] at hc
  simpa using congrArg (fun v : Space => v 1) hc

/-- The same discs pass through the same points of three-space over the interior. -/
theorem interior_image_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D') {z : ℂ}
    (hz : 0 < z.im) : ∃ z', 0 < z'.im ∧ (D'.toFun z).1 = (D.toFun z').1 := by
  obtain ⟨a, ha, b, c, -, -, -, -, he⟩ := h
  refine ⟨a * z + b, by simpa using mul_pos ha hz, ?_⟩
  rw [he z ⟨hz.le, fun i e => by simp [e] at hz⟩]

end KnotContact.PuncturedDiscSanity

end
