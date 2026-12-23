/-
The labels of a function at four points of the torus of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxOctagon
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps

/-!
# The labels at four points

Two points next to the middle line and two next to the auxiliary line give a function the label
`(k, l)`: `k` is its increase across the middle line, `l` the increase across the auxiliary one.
For a function that is constant on the regions of some of the four families, short segments that
miss these families relate the two entries: without the auxiliary family `l = 0`, without the
middle one `k = 0`, without the longitude `k = l`, and without the meridian `k + l` is the change
of the jump along the auxiliary curve between two of its points.

## Main definitions

* `FloerAnalysis.Surgery.labelCoord`, `FloerAnalysis.Surgery.labelStep`: the points and steps.
* `FloerAnalysis.Surgery.auxAngle`, `FloerAnalysis.Surgery.auxWindow`: the angles on the curve.
* `FloerAnalysis.Surgery.TriangleFrame.label`: the label.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.label_snd_eq_zero`, `label_fst_eq_zero`,
  `label_fst_eq_snd`, `label_fst_add_snd`: the identities.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The two points next to the middle line and the two next to the auxiliary line. -/
def labelCoord : Fin 4 → ℝ × ℝ :=
  ![(3 / 20, 7 / 50), (3 / 20, 4 / 25), (3 / 20, -(21 / 100)), (3 / 20, -(19 / 100))]

/-- The coordinates of the four points. -/
theorem labelCoord_values : labelCoord 0 = (3 / 20, 7 / 50) ∧ labelCoord 1 = (3 / 20, 4 / 25) ∧
    labelCoord 2 = (3 / 20, -(21 / 100)) ∧ labelCoord 3 = (3 / 20, -(19 / 100)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The steps of the four points. -/
def labelStep : Fin 4 → ℤ × ℤ :=
  ![(1, 0), (-1, 0), (0, -1), (0, 1)]

/-- The angle on the auxiliary curve of the point with first coordinate `u`. -/
def auxAngle (ε u : ℝ) : ℝ :=
  2 * π * squeeze (1 / 8) ε u

/-- The window of angles between the two points where the labels read the jump. -/
def auxWindow (ε θ : ℝ) : ℤ :=
  HS.windowCount (auxAngle ε (3 / 20)) (auxAngle ε (1 / 2)) θ

/-- A number between `d + n` and the next translate of `d` is no translate of `d`. -/
theorem ne_add_intCast_of_mem_Ioo {a d : ℝ} (n : ℤ) (h : a ∈ Ioo (d + n) (d + n + 1)) (m : ℤ) :
    a ≠ d + m := by
  rintro rfl
  obtain ⟨h1, h2⟩ := h
  have h1' : (n : ℝ) < m := by linarith
  have h2' : (m : ℝ) < n + 1 := by linarith
  have e1 : n < m := by exact_mod_cast h1'
  have e2 : m < n + 1 := by exact_mod_cast h2'
  omega

/-- The points of the torus lines next to the labels are in the bands. -/
theorem mem_bands_of_coord {p : ℝ × ℝ} (h : p.1 = 3 / 20 ∨ p.2 = 3 / 20) :
    p ∈ TorusModel.bands (1 / 8) := by
  rcases h with h | h
  · exact Or.inl ⟨0, by rw [h]; norm_num [abs_lt]⟩
  · exact Or.inr ⟨0, by rw [h]; norm_num [abs_lt]⟩

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The four points. -/
def labelPoint (ε : ℝ) (j : Fin 4) : S :=
  F.squeezedTorus ε (labelCoord j)

/-- The label of a function: the steps of the points with its values. -/
def label (ε : ℝ) (f : S → ℤ) : ℤ × ℤ :=
  ∑ j, f (F.labelPoint ε j) • labelStep j

/-- The two entries of the label. -/
theorem label_fst_snd (f : S → ℤ) :
    (F.label ε f).1 = f (F.labelPoint ε 0) - f (F.labelPoint ε 1) ∧
      (F.label ε f).2 = f (F.labelPoint ε 3) - f (F.labelPoint ε 2) := by
  simp only [label, labelStep, Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  constructor <;> ring

/-- The auxiliary quadruple consists of curve families. -/
theorem isCurveFamily_auxFamilies [RiemannSurface S] (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) (a : Fin 4) : IsCurveFamily (F.auxFamilies hε hε' a) := by
  fin_cases a
  exacts [Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_auxSystem hε (by linarith) hr)
      (F.disjoint_auxSystem hε (by linarith) hr),
    F.isCurveFamily_meridianSystem,
    Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
      (F.disjoint_middleSystem hε (by linarith) hr),
    Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_longitudeSystem hε hε2)
      (F.disjoint_longitudeSystem hε hε2)]

/-- Off the lines of the families of `A` a point of the bands is off these families. -/
theorem squeezedTorus_notMem_of_lines (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) {A : Set (Fin 4)} {p : ℝ × ℝ} (hp : p ∈ TorusModel.bands (1 / 8))
    (h : ∀ a ∈ A, ∀ m : ℤ, auxAlong a * p.1 + auxAcross a * p.2 ≠ auxOffset a + m) :
    F.squeezedTorus ε p ∉ ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a) := by
  intro hm
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hm
  obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr
    (squeezePair_mem_cross hε (by linarith) hp) a).1 hpa
  exact h a ha m hm

variable {C : Set S} {f : S → ℤ}
  (hf : ∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u)
include hf

/-- A function takes one value along a connected piece of the bands off the lines of its
families. -/
theorem eq_of_lines (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    {A : Set (Fin 4)} (hC : C ⊆ ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a)) {T : Set (ℝ × ℝ)}
    (hT : IsPreconnected T) (hb : ∀ z ∈ T, z ∈ TorusModel.bands (1 / 8))
    (h : ∀ z ∈ T, ∀ a ∈ A, ∀ m : ℤ, auxAlong a * z.1 + auxAcross a * z.2 ≠ auxOffset a + m)
    {p q : ℝ × ℝ} (hp : p ∈ T) (hq : q ∈ T) :
    f (F.squeezedTorus ε p) = f (F.squeezedTorus ε q) :=
  Plus.eq_of_isPreconnected hf (hT.image _ fun z hz =>
      (F.squeezedTorus_pos hε hε'
        (squeezePair_mem_cross hε (by linarith) (hb z hz))).1.contMDiffAt.continuousAt.continuousWithinAt)
    (by
      rintro _ ⟨z, hz, rfl⟩ hzC
      exact F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (hb z hz) (h z hz) (hC hzC))
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)

/-- Without the auxiliary family the second entry vanishes. -/
theorem label_snd_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hC : C ⊆ ⋃ a ∈ ({0}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) :
    (F.label ε f).2 = 0 := by
  rw [(F.label_fst_snd f).2, sub_eq_zero]
  refine F.eq_of_lines hf hε hε' hε2 hr hC
    (T := {(3 / 20 : ℝ)} ×ˢ Icc (-(21 / 100) : ℝ) (-(19 / 100)))
    (isPreconnected_singleton.prod isPreconnected_Icc) (fun z hz => mem_bands_of_coord (Or.inl hz.1))
    ?_ ?_ ?_
  · rintro ⟨u, v⟩ ⟨rfl, hv0, hv1⟩ a ha
    fin_cases a
    · exact absurd rfl ha
    · exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset])
    all_goals
      refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
  all_goals norm_num [labelCoord_values]

/-- Without the middle family the first entry vanishes. -/
theorem label_fst_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hC : C ⊆ ⋃ a ∈ ({2}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) :
    (F.label ε f).1 = 0 := by
  rw [(F.label_fst_snd f).1, sub_eq_zero]
  refine F.eq_of_lines hf hε hε' hε2 hr hC
    (T := {(3 / 20 : ℝ)} ×ˢ Icc (7 / 50 : ℝ) (4 / 25))
    (isPreconnected_singleton.prod isPreconnected_Icc) (fun z hz => mem_bands_of_coord (Or.inl hz.1))
    ?_ ?_ ?_
  · rintro ⟨u, v⟩ ⟨rfl, hv0, hv1⟩ a ha
    fin_cases a
    · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset])
    · exact absurd rfl ha
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
  all_goals norm_num [labelCoord_values]

/-- The points next to the middle line are joined to those on the horizontal through it. -/
theorem eq_labelPoint_horizontal (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    {A : Set (Fin 4)} (hC : C ⊆ ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a)) :
    f (F.labelPoint ε 0) = f (F.squeezedTorus ε (7 / 50, 3 / 20)) ∧
      f (F.labelPoint ε 1) = f (F.squeezedTorus ε (4 / 25, 3 / 20)) := by
  constructor
  · refine F.eq_of_lines hf hε hε' hε2 hr hC
      (T := (fun u : ℝ => (u, 29 / 100 - u)) '' Icc (7 / 50) (3 / 20))
      (isPreconnected_Icc.image _ (by fun_prop))
      (fun z ⟨u, hu, hz⟩ => Or.inl ⟨0, by
        subst hz
        rw [abs_lt]; constructor <;> norm_num <;> linarith [hu.1, hu.2]⟩) ?_
      ⟨3 / 20, by norm_num, by norm_num [labelCoord_values]⟩
      ⟨7 / 50, by norm_num, by norm_num⟩
    rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩ a -
    fin_cases a
    · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset]
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
  · refine F.eq_of_lines hf hε hε' hε2 hr hC
      (T := (fun u : ℝ => (u, 31 / 100 - u)) '' Icc (3 / 20) (4 / 25))
      (isPreconnected_Icc.image _ (by fun_prop))
      (fun z ⟨u, hu, hz⟩ => Or.inl ⟨0, by
        subst hz
        rw [abs_lt]; constructor <;> norm_num <;> linarith [hu.1, hu.2]⟩) ?_
      ⟨3 / 20, by norm_num, by norm_num [labelCoord_values]⟩
      ⟨4 / 25, by norm_num, by norm_num⟩
    rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩ a -
    fin_cases a
    · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset]
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith

/-- Without the meridian and the auxiliary family the first entry vanishes, round the longitude. -/
theorem label_fst_eq_zero_of_longitude (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius)
    (hC : C ⊆ ⋃ a ∈ ({0, 1}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) :
    (F.label ε f).1 = 0 := by
  obtain ⟨h₀, h₁⟩ := F.eq_labelPoint_horizontal hf hε hε' hε2 hr hC
  rw [(F.label_fst_snd f).1, sub_eq_zero, h₀, h₁,
    ← F.squeezedTorus_periodic (ε := ε) (7 / 50, 3 / 20) 1 0]
  refine F.eq_of_lines hf hε hε' hε2 hr hC
    (T := Icc (4 / 25 : ℝ) (57 / 50) ×ˢ {(3 / 20 : ℝ)})
    (isPreconnected_Icc.prod isPreconnected_singleton)
    (fun z hz => mem_bands_of_coord (Or.inr hz.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, rfl⟩ a ha
    fin_cases a
    · exact absurd (Or.inl rfl) ha
    · exact absurd (Or.inr rfl) ha
    all_goals
      refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
  all_goals norm_num

/-- Without the longitude the two entries agree. -/
theorem label_fst_eq_snd (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hC : C ⊆ ⋃ a ∈ ({3}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) :
    (F.label ε f).1 = (F.label ε f).2 := by
  rw [(F.label_fst_snd f).1, (F.label_fst_snd f).2]
  have h₁ : f (F.labelPoint ε 3) = f (F.labelPoint ε 0) := by
    refine F.eq_of_lines hf hε hε' hε2 hr hC
      (T := {(3 / 20 : ℝ)} ×ˢ Icc (-(19 / 100) : ℝ) (7 / 50))
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (fun z hz => mem_bands_of_coord (Or.inl hz.1)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ ⟨rfl, hv0, hv1⟩ a ha
      fin_cases a
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset])
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · exact absurd rfl ha
    all_goals norm_num [labelCoord_values]
  have h₂ : f (F.labelPoint ε 1) = f (F.labelPoint ε 2) := by
    rw [labelPoint, labelPoint, ← F.squeezedTorus_periodic (ε := ε) (labelCoord 2) 0 1]
    refine F.eq_of_lines hf hε hε' hε2 hr hC
      (T := {(3 / 20 : ℝ)} ×ˢ Icc (4 / 25 : ℝ) (79 / 100))
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (fun z hz => mem_bands_of_coord (Or.inl hz.1)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ ⟨rfl, hv0, hv1⟩ a ha
      fin_cases a
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset])
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · exact absurd rfl ha
    all_goals norm_num [labelCoord_values]
  rw [h₁, h₂]

omit hf in
/-- The auxiliary circle of the torus over the squeezed coordinates. -/
theorem auxSystem_last_exp (hε : 0 < ε) (hε' : ε ≤ 1) (φ : ℝ) :
    F.auxSystem hε hε' (Fin.last t) (Circle.exp φ) = F.squeezedTorus ε
      ((squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').symm (φ / (2 * π)),
        (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').symm (φ / (2 * π)) -
          7 / 20) := by
  simp only [auxSystem, Fin.snoc_last, graphCircle]
  refine (circleDescent_exp (F.periodic_longitudeChart (exists_auxHeight_add_one hε hε' _)) φ).trans
    (congrArg F.torus (Prod.ext ?_ rfl))
  exact ((squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε hε').apply_symm_apply _).symm

omit hf in
/-- The point of the auxiliary circle at the angle of `u`. -/
theorem auxSystem_last_auxAngle (hε : 0 < ε) (hε' : ε ≤ 1) (u : ℝ) :
    F.auxSystem hε hε' (Fin.last t) (Circle.exp (auxAngle ε u)) =
      F.squeezedTorus ε (u, u - 7 / 20) := by
  rw [auxSystem_last_exp, auxAngle, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
    ← squeezeHomeo_apply (η := 1 / 8) (by norm_num) (by norm_num) hε hε' u,
    Homeomorph.symm_apply_apply]

variable [RiemannSurface S]

/-- A segment across the auxiliary line, otherwise off the four lines, finds the jump. -/
theorem sub_eq_of_hasJump_aux (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hCc : IsClosed C) {A : Set (Fin 4)}
    (hC : C ⊆ ⋃ a ∈ A, circleSet (F.auxFamilies hε hε' a)) {u : ℝ} {n : ℤ}
    (hn : HasJump f (F.auxSystem hε hε' (Fin.last t)) (auxAngle ε u) n) {e : ℝ × ℝ}
    (he : e.1 < e.2) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ * (e.2 - e.1) < 1)
    (hb : ∀ r ∈ Icc (-τ) τ, (u, u - 7 / 20) + r • e ∈ TorusModel.bands (1 / 8))
    (ho : ∀ r ∈ Icc (-τ) τ, ∀ a ∈ A, a ≠ 0 → ∀ m : ℤ,
      auxAlong a * (u + r * e.1) + auxAcross a * (u - 7 / 20 + r * e.2) ≠ auxOffset a + m) :
    f (F.squeezedTorus ε ((u, u - 7 / 20) + τ • e)) -
      f (F.squeezedTorus ε ((u, u - 7 / 20) + (-τ) • e)) = n := by
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  have hd := F.isCurveFamily_auxFamilies hε hε' hε2 hr 0
  have hp : ∀ r ∈ Icc (-τ) τ, squeezePair ε ((u, u - 7 / 20) + r • e) ∈ cross F.radius :=
    fun r hr' => squeezePair_mem_cross hε (by linarith) (hb r hr')
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  set g := (squeezeHomeo (η := 1 / 8) hη hη' hε hε').symm with hg
  set θ := auxAngle ε u with hθdef
  have hgu : g (θ / (2 * π)) = u := by
    rw [hθdef, auxAngle, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      ← squeezeHomeo_apply hη hη' hε hε' u, hg, Homeomorph.symm_apply_apply]
  -- the inverse of the squeeze rises
  have hgd : HasDerivAt g (deriv g (θ / (2 * π))) (θ / (2 * π)) :=
    ((contDiff_squeezeHomeo_symm hη hη' hε hε').differentiable (by simp) _).hasDerivAt
  have hgpos : 0 < deriv g (θ / (2 * π)) := by
    have h := (((contDiff_squeeze hη hη').differentiable (by simp) _).hasDerivAt.comp _ hgd).unique
      ((hasDerivAt_id' (θ / (2 * π))).congr_of_eventuallyEq (Eventually.of_forall fun v =>
        (squeezeHomeo (η := 1 / 8) hη hη' hε hε').apply_symm_apply v))
    exact pos_of_mul_pos_right (h ▸ one_pos)
      (hε.trans_le (le_deriv_squeeze hη hη' hε' _)).le
  have hγd : HasDerivAt (fun φ : ℝ => g (φ / (2 * π)))
      (deriv g (θ / (2 * π)) * (1 / (2 * π))) θ :=
    hgd.comp θ (by simpa using (hasDerivAt_id' θ).div_const (2 * π))
  -- near the point only the auxiliary circle of the torus
  set K := (⋃ a ∈ {a | a ∈ A ∧ a ≠ 0}, circleSet (F.auxFamilies hε hε' a)) ∪
    ⋃ k ∈ {k | k ≠ Fin.last t}, range (F.auxFamilies hε hε' 0 k) with hK
  have hKc : IsClosed K :=
    ((Set.toFinite _).isClosed_biUnion fun a _ => isClosed_iUnion_of_finite fun k =>
        (isCompact_range ((F.isCurveFamily_auxFamilies hε hε' hε2 hr a).continuous k)).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun k _ => (isCompact_range (hd.continuous k)).isClosed)
  have hpt : F.auxSystem hε hε' (Fin.last t) (Circle.exp θ) ∉ K := by
    rintro (h | h)
    · rw [hθdef, F.auxSystem_last_auxAngle hε hε' u] at h
      exact F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := {a | a ∈ A ∧ a ≠ 0})
        (by simpa using hb 0 h0)
        (fun a ⟨ha, ha0⟩ m => by simpa using ho 0 h0 a ha ha0 m) h
    · obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hd.disjoint hk) hkm (mem_range_self _)
  have hloc : ∀ᶠ y in 𝓝 (F.auxSystem hε hε' (Fin.last t) (Circle.exp θ)),
      y ∈ C → y ∈ range (F.auxSystem hε hε' (Fin.last t)) := by
    filter_upwards [hKc.isOpen_compl.mem_nhds hpt] with y hy hyC
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hC hyC)
    obtain rfl : a = 0 := by_contra fun ha0 => hy (Or.inl (mem_iUnion₂.2 ⟨a, ⟨ha, ha0⟩, hya⟩))
    obtain ⟨k, hk⟩ := mem_iUnion.1 hya
    obtain rfl : k = Fin.last t := by_contra fun hne => hy (Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩))
    exact hk
  have key := Plus.sub_eq_of_hasJump_coords (P := F.squeezedTorus ε) hCc hf (hd.injective _)
    (hd.contMDiff _) (hd.velocity_ne_zero _) hn hloc
    (γ := fun φ => (g (φ / (2 * π)), g (φ / (2 * π)) - 7 / 20))
    (hγd.prodMk (hγd.sub_const _)) (F.auxSystem_last_exp hε hε') (e := e) (τ := τ)
  rw [hgu] at key
  refine key ((F.squeezedTorus_pos hε hε' (by simpa using hp 0 h0)).1.mdifferentiableAt (by simp))
    (F.squeezedTorus_pos hε hε' (by simpa using hp 0 h0)).2
    (by rw [← mul_sub]; exact mul_pos (by positivity) (sub_pos.2 he)) hτ ?_ ?_
  · exact fun r hr' => ((F.squeezedTorus_pos hε hε' (hp r hr')).1.contMDiffAt.continuousAt.comp
      (f := fun r : ℝ => ((u, u - 7 / 20) : ℝ × ℝ) + r • e) (by fun_prop)).continuousWithinAt
  · intro r hr' hr0 hrC
    refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := A) (hb r hr') ?_ (hC hrC)
    intro a ha m
    rcases eq_or_ne a 0 with rfl | ha0
    · intro h
      have h' : r * (e.1 - e.2) = (m : ℝ) := by
        simp [auxAlong, auxAcross, auxOffset] at h
        linarith
      have hlt : |r * (e.1 - e.2)| < 1 := by
        rw [abs_mul, abs_sub_comm, abs_of_pos (sub_pos.2 he)]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_le.2 hr') (sub_pos.2 he).le) hτ1
      rw [h', ← Int.cast_abs] at hlt
      have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      rw [hm, Int.cast_zero] at h'
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact hr0 h''
      · linarith
    · exact ho r hr' a ha ha0 m

/-- **Without the meridian** the entries add up to the change of the jump along the auxiliary
circle between its two points. -/
theorem label_fst_add_snd (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
    (hCc : IsClosed C)
    (hC : C ⊆ ⋃ a ∈ ({1}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) {s r : ℝ}
    (hj : ∀ θ, F.auxSystem hε hε' (Fin.last t) (Circle.exp θ) ∉
        (⋃ a ∈ ({0, 1}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) →
      HasJump f (F.auxSystem hε hε' (Fin.last t)) θ (crossCount θ s r)) :
    (F.label ε f).1 + (F.label ε f).2 = auxWindow ε r - auxWindow ε s := by
  have hlines : ∀ u : ℝ, u = 3 / 20 ∨ u = 1 / 2 → ∀ a : Fin 4, a ∈ ({0, 1}ᶜ : Set (Fin 4)) →
      ∀ m : ℤ, auxAlong a * u + auxAcross a * (u - 7 / 20) ≠ auxOffset a + m := by
    intro u hu a ha
    fin_cases a
    · exact absurd (Or.inl rfl) ha
    · exact absurd (Or.inr rfl) ha
    all_goals
      rcases hu with rfl | rfl
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset]
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset]
  have hband : ∀ u : ℝ, u = 3 / 20 ∨ u = 1 / 2 →
      ((u, u - 7 / 20) : ℝ × ℝ) ∈ TorusModel.bands (1 / 8) := by
    rintro u (rfl | rfl)
    · exact mem_bands_of_coord (Or.inl rfl)
    · exact mem_bands_of_coord (Or.inr (by norm_num))
  have hjump : ∀ u : ℝ, u = 3 / 20 ∨ u = 1 / 2 → HasJump f (F.auxSystem hε hε' (Fin.last t))
      (auxAngle ε u) (crossCount (auxAngle ε u) s r) := fun u hu => hj _ (by
    rw [F.auxSystem_last_auxAngle hε hε' u]
    exact F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (hband u hu) (hlines u hu))
  have h15 := F.sub_eq_of_hasJump_aux hf hε hε' hε2 hr hCc hC (hjump _ (Or.inl rfl))
    (e := (0, 1)) (by norm_num) (τ := 1 / 100) (by norm_num) (by norm_num)
    (fun v _ => mem_bands_of_coord (Or.inl (by simp))) (by
      intro v hv a ha ha0
      obtain ⟨hv0, hv1⟩ := hv
      fin_cases a
      · exact absurd rfl ha0
      · exact absurd rfl ha
      all_goals
        refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith)
  have h50 := F.sub_eq_of_hasJump_aux hf hε hε' hε2 hr hCc hC (hjump _ (Or.inr rfl))
    (e := (-1, 0)) (by norm_num) (τ := 1 / 100) (by norm_num) (by norm_num)
    (fun v _ => mem_bands_of_coord (Or.inr (by norm_num))) (by
      intro v hv a ha ha0
      obtain ⟨hv0, hv1⟩ := hv
      fin_cases a
      · exact absurd rfl ha0
      · exact absurd rfl ha
      all_goals
        refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith)
  have hhor : ∀ u₀ u₁ : ℝ, (4 / 25 ≤ u₀ ∧ u₁ ≤ 49 / 100 ∨ 51 / 100 ≤ u₀ ∧ u₁ ≤ 57 / 50) →
      u₀ ≤ u₁ → f (F.squeezedTorus ε (u₀, 3 / 20)) = f (F.squeezedTorus ε (u₁, 3 / 20)) := by
    intro u₀ u₁ hu h01
    refine F.eq_of_lines hf hε hε' hε2 hr hC (T := Icc u₀ u₁ ×ˢ {(3 / 20 : ℝ)})
      (isPreconnected_Icc.prod isPreconnected_singleton)
      (fun z hz => mem_bands_of_coord (Or.inr hz.2)) ?_ ⟨left_mem_Icc.2 h01, rfl⟩
      ⟨right_mem_Icc.2 h01, rfl⟩
    rintro ⟨v, w⟩ ⟨⟨hv0, hv1⟩, rfl⟩ a ha
    fin_cases a
    · rcases hu with ⟨a0, a1⟩ | ⟨a0, a1⟩
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · exact absurd rfl ha
    all_goals
      refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> rcases hu with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
        linarith
  obtain ⟨hA, hA'⟩ := F.eq_labelPoint_horizontal hf hε hε' hε2 hr hC
  have hper : f (F.squeezedTorus ε (7 / 50, 3 / 20)) = f (F.squeezedTorus ε (57 / 50, 3 / 20)) := by
    rw [← F.squeezedTorus_periodic (ε := ε) (7 / 50, 3 / 20) 1 0]
    norm_num
  have hwin := HS.crossCount_sub_crossCount (auxAngle ε (1 / 2)) (auxAngle ε (3 / 20)) s r
  rw [(F.label_fst_snd f).1, (F.label_fst_snd f).2, hA, hA', hper,
    hhor (4 / 25) (49 / 100) (Or.inl ⟨le_rfl, le_rfl⟩) (by norm_num),
    ← hhor (51 / 100) (57 / 50) (Or.inr ⟨le_rfl, le_rfl⟩) (by norm_num)]
  norm_num [labelPoint, labelCoord_values] at h15 h50 ⊢
  simp only [auxWindow, HS.windowCount] at hwin ⊢
  omega

end TriangleFrame

end FloerAnalysis.Surgery

end
