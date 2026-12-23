/-
The charts of a flag complex change into one another regularly.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing.Formulas

/-!
# The smooth family of charts of a flag complex

Every point has a chart of its own: that of its triangle, of its edge or of its vertex.  All
charts containing the point are regular functions of it, so the changes of charts are regular.

## Main definitions

* `FieldTheoryResults.Orbifold.FlagComplex.IsFanChart`: charts by one of the three kinds of formulas.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.exists_baseChart`: the chart of a point's own.
* `FieldTheoryResults.Orbifold.FlagComplex.isRegularAt_change`: changes of charts are regular.
-/

open Set Function Filter
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Multiplication by a number other than zero is regular. -/
theorem isRegularAt_mul_left {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    Port.IsRegularAt (fun z => c * z) w :=
  .of_hasFDerivAt (contDiff_const.mul contDiff_id).contDiffAt
    ((hasFDerivAt_id w).const_mul c) (by
      exact (Equiv.mulLeft₀ c hc).bijective)

/-- The two coordinates of a number are regular functions of it. -/
theorem isRegularAt_reIm (w : ℂ) : Port.IsRegularAt (fun z : ℂ => (z.re, z.im)) w :=
  .of_hasFDerivAt Complex.equivRealProdCLM.contDiff.contDiffAt
    Complex.equivRealProdCLM.hasFDerivAt Complex.equivRealProdCLM.bijective

/-- The same with the first coordinate counted back from one. -/
theorem isRegularAt_oneSubReIm (w : ℂ) :
    Port.IsRegularAt (fun z : ℂ => (1 - z.re, z.im)) w := by
  refine .of_hasFDerivAt
    ((contDiff_const.sub Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff).contDiffAt
    (((Complex.reCLM.hasFDerivAt).const_sub 1).prodMk Complex.imCLM.hasFDerivAt) ?_
  have he : ⇑((-Complex.reCLM).prod Complex.imCLM) = fun v : ℂ => (-v.re, v.im) := rfl
  rw [he]
  exact bijective_iff_has_inverse.2 ⟨fun p => ⟨-p.1, p.2⟩, fun v => by simp, fun p => by simp⟩

/-- The value of a formula as a function of the weights at the colours `1` and `2`. -/
def SideFormula.germ {F : Type} (D : SideFormula F) (f : F) (z : ℝ × ℝ) : ℂ :=
  D.value f (fanWeights z)

/-- A point of a triangle lies inside it, on one open edge, or is a corner. -/
theorem inner_or_edge_or_corner (y : stdSimplex ℝ (Fin 3)) :
    (∀ l, 0 < y l) ∨ (∃ a, y (a + 2) = 0 ∧ 0 < y a ∧ 0 < y (a + 1)) ∨
      ∃ a, y = stdSimplex.vertex a := by
  by_cases h : ∀ l, 0 < y l
  · exact .inl h
  push Not at h
  obtain ⟨l, hl⟩ := h
  obtain ⟨a, rfl⟩ : ∃ a : Fin 3, a + 2 = l :=
    ⟨l + 1, (show ∀ l : Fin 3, l + 1 + 2 = l by decide) l⟩
  have hl0 : y (a + 2) = 0 := le_antisymm hl (y.2.1 _)
  have hsum := sum_sideCoord a y
  simp only [sideCoord, hl0, add_zero] at hsum
  rcases (y.2.1 a).eq_or_lt with ha | ha
  · have hb : y (a + 1) = 1 := by rwa [show y a = 0 from ha.symm, zero_add] at hsum
    refine .inr (.inr ⟨a + 1, eq_of_sideCoord_eq (a := a) (Prod.ext ?_ ?_)⟩)
    · simpa [sideCoord, stdSimplex.vertex] using hb
    · simp [sideCoord, stdSimplex.vertex, hl0,
        (show ∀ a : Fin 3, a + 2 ≠ a + 1 by decide) a]
  rcases (y.2.1 (a + 1)).eq_or_lt with hb | hb
  · have hb0 : y (a + 1) = 0 := hb.symm
    refine .inr (.inr ⟨a, eq_of_sideCoord_eq (a := a) (Prod.ext ?_ ?_)⟩)
    · simp [sideCoord, stdSimplex.vertex, hb0, (show ∀ a : Fin 3, a + 1 ≠ a by decide) a]
    · simp [sideCoord, stdSimplex.vertex, hl0, (show ∀ a : Fin 3, a + 2 ≠ a by decide) a]
  · exact .inr (.inl ⟨a, hl0, ha, hb⟩)

namespace FlagComplex

variable {X : Type} [TopologicalSpace X] {F : Type} {K : FlagComplex X F}

/-- A formula is regular in the weights where it holds. -/
theorem IsSideChart.isRegularAt_germ {D : SideFormula F} {χ : OpenPartialHomeomorph X ℂ}
    (h : K.IsSideChart D χ) {f : F} {y : stdSimplex ℝ (Fin 3)} (hy : y ∈ D.domain f) :
    Port.IsRegularAt (D.germ f) (y 1, y 2) := by
  have h1 := isRegularAt_sideCoord D.colour (y 1, y 2)
  have h2 : Port.IsRegularAt (edgeForm D.profile (D.slope f))
      (sideCoord D.colour (fanWeights (y 1, y 2))) := by
    refine isRegularAt_edgeForm h.contDiff_profile (h.slope_ne f) ?_
    rw [fanWeights_eq]
    exact h.grows f y hy
  exact (isRegularAt_mul_left (h.factor_ne f) _).comp
    (Port.IsRegularAt.comp (f := fun w => sideCoord D.colour (fanWeights w)) h2 h1)

/-- A regular map between two formulas where both hold makes the change of charts regular. -/
theorem IsSideChart.isRegularAt_of_value_eq {D E : SideFormula F}
    {B χ : OpenPartialHomeomorph X ℂ} (hB : K.IsSideChart D B) (hχ : K.IsSideChart E χ)
    {x : X} (hxB : x ∈ B.source) (hxχ : x ∈ χ.source) {L : ℂ → ℂ}
    (hL : Port.IsRegularAt L (B x))
    (heq : ∀ g (y : stdSimplex ℝ (Fin 3)), y ∈ D.domain g → y ∈ E.domain g →
      E.value g y = L (D.value g y)) :
    Port.IsRegularAt (χ ∘ B.symm) (B x) := by
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [B.open_target.mem_nhds (B.map_source hxB),
    (B.continuousAt_symm (B.map_source hxB)).eventually_mem
      (by rw [B.left_inv hxB]; exact χ.open_source.mem_nhds hxχ)] with w hw hwχ
  obtain ⟨g, y, hgy⟩ := K.surjective (B.symm w)
  have hyD : y ∈ D.domain g := (hB.mem_source g y).1 (hgy ▸ B.map_target hw)
  have hyE : y ∈ E.domain g := (hχ.mem_source g y).1 (hgy ▸ hwχ)
  rw [comp_apply, ← hgy, hχ.apply_eq g y hyE, heq g y hyD hyE, ← hB.apply_eq g y hyD, hgy,
    B.right_inv hw]

variable [Finite F]

variable (K) in
/-- A chart by the formula inside a triangle, along an edge or round a vertex. -/
def IsFanChart (χ : OpenPartialHomeomorph X ℂ) : Prop :=
  (∃ f, K.IsSideChart (faceFormula f) χ) ∨ (∃ f a, K.IsSideChart (K.edgeFormula f a) χ) ∨
    ∃ a x hx, K.IsSideChart (K.vertexFormula a x hx) χ

/-- Fan charts are given by formulas. -/
theorem IsFanChart.exists_formula {χ : OpenPartialHomeomorph X ℂ} (h : K.IsFanChart χ) :
    ∃ D, K.IsSideChart D χ := by
  rcases h with ⟨f, h⟩ | ⟨f, a, h⟩ | ⟨a, x, hx, h⟩ <;> exact ⟨_, h⟩

variable (K) in
omit [Finite F] in
/-- Every point of an edge formula's strip has both ends in common with the edge's triangle. -/
theorem tri_vertex_of_mem_pair {f g : F} {a l : Fin 3} (hg : g = f ∨ g = K.adj (a + 2) f)
    (hl : l ≠ a + 2) : K.tri g (stdSimplex.vertex l) = K.tri f (stdSimplex.vertex l) := by
  rcases hg with rfl | rfl
  · rfl
  · exact K.tri_adj_vertex hl.symm

variable (K) in
/-- At the first end of an edge the fan of the vertex is the strip turned. -/
theorem vertexFormula_value_left (f : F) (a : Fin 3) (x : X)
    (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x) (hf : K.tri f (stdSimplex.vertex a) = x)
    {g : F} {y : stdSimplex ℝ (Fin 3)} (hg : g = f ∨ g = K.adj (a + 2) f) (hy : 3 / 4 < y a) :
    (K.vertexFormula a x hx).value g y =
      (K.vertexFormula a x hx).factor f * (K.edgeFormula f a).value g y := by
  subst hf
  have hu : y (a + 1) ≤ 1 / 4 := by
    have := sum_sideCoord a y
    have h2 : 0 ≤ y (a + 2) := y.2.1 _
    simp only [sideCoord] at this
    linarith
  have hfac : (K.vertexFormula a _ hx).factor g = (K.vertexFormula a _ hx).factor f := by
    rcases hg with rfl | rfl
    · rfl
    · have h := K.vertexFormula_value_adj a _ hx (g := f) rfl (j := a + 2)
        ((show ∀ a : Fin 3, a + 2 ≠ a by decide) a)
        (y := Pi.single (a + 1) 1)
        (Pi.single_eq_of_ne ((show ∀ a : Fin 3, a + 2 ≠ a + 1 by decide) a) _)
      simpa [SideFormula.value, edgeForm, sideCoord, vertexFormula,
        (show ∀ a : Fin 3, a + 2 ≠ a + 1 by decide) a] using h
  have hang : Real.pi / (K.vertexTurns a _ hx).number = K.fanAngle a f := rfl
  obtain ⟨-, hk, -⟩ :=
    profileOf_spec (Real.cos (K.fanAngle a f)) (1 - Real.cos (K.fanAngle (a + 1) f))
  have hks : edgeForm (K.edgeFormula f a).profile ((K.edgeFormula f a).slope g) (sideCoord a y) =
      edgeForm (K.vertexFormula a _ hx).profile ((K.vertexFormula a _ hx).slope g)
        (sideCoord a y) := by
    simp only [edgeForm, edgeFormula, vertexFormula, sideCoord, hk _ hu, hang]
  show _ * edgeForm _ _ _ = _ * ((1 : ℂ) * edgeForm _ _ _)
  rw [one_mul, hfac]
  exact congrArg _ hks.symm

variable (K) in
/-- At the second end of an edge the fan of the vertex is an affine image of the strip. -/
theorem exists_vertexFormula_value_right (f : F) (a : Fin 3) (x : X)
    (hx : ∃ f, K.tri f (stdSimplex.vertex (a + 1)) = x)
    (hf : K.tri f (stdSimplex.vertex (a + 1)) = x) :
    ∃ L : ℂ → ℂ, (∀ w, Port.IsRegularAt L w) ∧ ∀ g (y : stdSimplex ℝ (Fin 3)),
      (g = f ∨ g = K.adj (a + 2) f) → 3 / 4 < y (a + 1) →
        (K.vertexFormula (a + 1) x hx).value g y = L ((K.edgeFormula f a).value g y) := by
  subst hf
  set D := K.vertexFormula (a + 1) _ hx
  set η := D.value f (Pi.single a 1)
  set sa := Real.sin (K.fanAngle a f)
  set cb := Real.cos (K.fanAngle (a + 1) f)
  set sb := Real.sin (K.fanAngle (a + 1) f)
  have hsa : sa ≠ 0 := (K.sin_angle_pos a f).ne'
  have hsb : sb ≠ 0 := (K.sin_angle_pos (a + 1) f).ne'
  have hc : ∀ a : Fin 3, a + 1 + 1 = a + 2 ∧ a + 1 + 2 = a ∧ a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by
    decide
  obtain ⟨e1, e2, n1, n2⟩ := hc a
  have hη : ∀ g, η = D.value g (Pi.single a 1) → η =
      D.factor g * ((cb : ℂ) + ((K.signValue g * sb : ℝ) : ℂ) * Complex.I) := fun g h => by
    rw [h]
    simp [SideFormula.value, D, vertexFormula, edgeForm, sideCoord, e1, e2, n1, cb, sb, fanAngle]
  have hη0 : η ≠ 0 := by
    rw [hη f rfl]
    refine mul_ne_zero (pow_ne_zero _ (fanRoot_ne_zero _)) fun h => ?_
    exact mul_ne_zero (K.signValue_ne_zero f) hsb (by simpa using congrArg Complex.im h)
  refine ⟨fun w => η * edgeForm (fun _ => 0) (-(sb / sa)) (1 - w.re, w.im), fun w => ?_,
    fun g y hg hy => ?_⟩
  · exact (isRegularAt_mul_left hη0 _).comp
      ((isRegularAt_edgeForm contDiff_const (neg_ne_zero.2 (div_ne_zero hsb hsa))
        (by simp)).comp (isRegularAt_oneSubReIm w))
  obtain ⟨-, -, hk, -⟩ :=
    profileOf_spec (Real.cos (K.fanAngle a f)) (1 - Real.cos (K.fanAngle (a + 1) f))
  have hgη : η = D.factor g * ((cb : ℂ) + ((K.signValue g * sb : ℝ) : ℂ) * Complex.I) := by
    refine hη g ?_
    rcases hg with rfl | rfl
    · rfl
    · exact (K.vertexFormula_value_adj (a + 1) _ hx rfl n2
        (Pi.single_eq_of_ne n1 _)).symm
  have hsum := sum_sideCoord a y
  simp only [sideCoord] at hsum
  have hs2 : (K.signValue g : ℂ) ^ 2 = 1 := by
    rw [signValue]
    split <;> simp
  have hsq : (cb : ℂ) ^ 2 + (sb : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (K.fanAngle (a + 1) f)
  have hB : (K.edgeFormula f a).value g y =
      edgeForm (fun _ => 1 - cb) (K.signValue g * sa) (sideCoord a y) := by
    simp only [SideFormula.value, edgeFormula, edgeForm, sideCoord, one_mul, hk _ hy.le, sa, cb]
  have hre := congrArg Complex.re hB
  have him := congrArg Complex.im hB
  rw [edgeForm_re] at hre
  rw [edgeForm_im] at him
  have him' : -(sb / sa) * ((K.edgeFormula f a).value g y).im =
      -(K.signValue g * sb * y (a + 2)) := by
    rw [him]
    simp only [sideCoord]
    field_simp
  have hre' : 1 - ((K.edgeFormula f a).value g y).re = y a + y (a + 2) * cb := by
    rw [hre]
    simp only [sideCoord]
    linear_combination -hsum
  show D.value g y = η * edgeForm _ _ _
  have hR : edgeForm (fun _ => 0) (-(sb / sa))
      (1 - ((K.edgeFormula f a).value g y).re, ((K.edgeFormula f a).value g y).im) =
      ((y a + y (a + 2) * cb : ℝ) : ℂ) +
        ((-(K.signValue g * sb * y (a + 2)) : ℝ) : ℂ) * Complex.I := by
    rw [edgeForm, mul_zero, add_zero, hre', him']
  rw [hgη, hR]
  simp only [SideFormula.value, D, vertexFormula, edgeForm, sideCoord, e1, e2]
  have hang : Real.pi / (K.vertexTurns (a + 1) _ hx).number = K.fanAngle (a + 1) f := rfl
  rw [hang, mul_assoc (_ ^ _ : ℂ)]
  congr 1
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [cb, sb] at hsq ⊢
  linear_combination (-(y (a + 2) : ℂ)) * hsq +
    (-(y (a + 2) : ℂ) * (Real.sin (K.fanAngle (a + 1) f) : ℂ) ^ 2) * hs2 +
    ((y (a + 2) : ℂ) * (K.signValue g : ℂ) ^ 2 *
      (Real.sin (K.fanAngle (a + 1) f) : ℂ) ^ 2) * Complex.I_sq

variable [T2Space X] [Nonempty X]

variable (K) in
/-- Every point has a chart from which every chart containing it is regular. -/
theorem exists_baseChart (hX : Port.HasPlaneCharts X) (f : F) (y : stdSimplex ℝ (Fin 3)) :
    ∃ B, K.IsFanChart B ∧ K.tri f y ∈ B.source ∧
      ∀ χ, K.IsFanChart χ → K.tri f y ∈ χ.source →
        Port.IsRegularAt (χ ∘ B.symm) (B (K.tri f y)) := by
  rcases inner_or_edge_or_corner y with hpos | ⟨a, hc, ha, hb⟩ | ⟨a, rfl⟩
  · -- inside a triangle every formula is a function of the weights
    obtain ⟨B, hB⟩ := K.exists_faceChart hX f
    have hyB : y ∈ (faceFormula f).domain f := ⟨rfl, hpos⟩
    refine ⟨B, .inl ⟨f, hB⟩, (hB.mem_source f y).2 hyB, fun χ hχ hxχ => ?_⟩
    obtain ⟨D, hD⟩ := hχ.exists_formula
    have hyD := (hD.mem_source f y).1 hxχ
    have hread : ∀ z : stdSimplex ℝ (Fin 3),
        (((faceFormula f).value f z).re, ((faceFormula f).value f z).im) = (z 1, z 2) := fun z => by
      simp [SideFormula.value, faceFormula, edgeForm, sideCoord]
    refine hB.isRegularAt_of_value_eq hD ((hB.mem_source f y).2 hyB) hxχ
      (L := fun w => D.germ f (w.re, w.im)) ?_ fun g z hg _ => ?_
    · refine Port.IsRegularAt.comp (g := D.germ f) (f := fun w : ℂ => (w.re, w.im)) ?_
        (isRegularAt_reIm _)
      rw [hB.apply_eq f y hyB, hread]
      exact hD.isRegularAt_germ hyD
    · obtain ⟨rfl, -⟩ := hg
      rw [SideFormula.germ, hread, fanWeights_eq]
  · -- on an edge every formula is affine in that of the edge
    obtain ⟨B, hB⟩ := K.exists_edgeChart hX f a
    have hyB : y ∈ (K.edgeFormula f a).domain f :=
      ⟨.inl rfl, ha, hb, hc.trans_lt (profileOf_spec _ _).2.2.2.1⟩
    refine ⟨B, .inr (.inl ⟨f, a, hB⟩), (hB.mem_source f y).2 hyB, ?_⟩
    rintro χ (⟨g, hχ⟩ | ⟨g, b, hχ⟩ | ⟨b, x, hx, hχ⟩) hxχ
    · exact absurd hc (((hχ.mem_source f y).1 hxχ).2 _).ne'
    · have hyχ := (hχ.mem_source f y).1 hxχ
      obtain rfl : b = a := by
        rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 2 ∨ b + 1 = a + 2 by decide) a b with h | h | h
        · exact h
        · exact absurd (h ▸ hc) hyχ.2.1.ne'
        · exact absurd hc (h ▸ hyχ.2.2.1).ne'
      have hb2 : ∀ a : Fin 3, a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide
      have hA := K.fanAngle_congr (K.tri_vertex_of_mem_pair hyχ.1 (hb2 b).1)
      have hA' := K.fanAngle_congr (K.tri_vertex_of_mem_pair hyχ.1 (hb2 b).2)
      exact hB.isRegularAt_of_value_eq hχ ((hB.mem_source f y).2 hyB) hxχ (L := id) .id
        fun h z _ _ => by simp [SideFormula.value, edgeFormula, hA, hA']
    · have hyχ := (hχ.mem_source f y).1 hxχ
      rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 by decide) a b with rfl | rfl | rfl
      · exact hB.isRegularAt_of_value_eq hχ ((hB.mem_source f y).2 hyB) hxχ
          (isRegularAt_mul_left (hχ.factor_ne f) _)
          fun g z hg hz => K.vertexFormula_value_left f b x hx hyχ.1 hg.1 hz.2
      · obtain ⟨L, hL, heq⟩ := K.exists_vertexFormula_value_right f a x hx hyχ.1
        exact hB.isRegularAt_of_value_eq hχ ((hB.mem_source f y).2 hyB) hxχ (hL _)
          fun g z hg hz => heq g z hg.1 hz.2
      · linarith [hyχ.2]
  · -- at a vertex there is only the chart of the vertex
    have hx : ∃ g, K.tri g (stdSimplex.vertex a) = K.tri f (stdSimplex.vertex a) := ⟨f, rfl⟩
    obtain ⟨B, hB⟩ := K.exists_vertexChart hX a _ hx
    have hyB : stdSimplex.vertex a ∈ (K.vertexFormula a _ hx).domain f :=
      ⟨rfl, by simp [stdSimplex.vertex]; norm_num⟩
    refine ⟨B, .inr (.inr ⟨a, _, hx, hB⟩), (hB.mem_source f _).2 hyB, ?_⟩
    rintro χ (⟨g, hχ⟩ | ⟨g, b, hχ⟩ | ⟨b, x, hx', hχ⟩) hxχ
    · have hyχ := (hχ.mem_source f _).1 hxχ
      exact absurd (hyχ.2 (a + 1))
        (by simp [stdSimplex.vertex, (show ∀ a : Fin 3, a + 1 ≠ a by decide) a])
    · obtain ⟨-, h1, h2, -⟩ := (hχ.mem_source f _).1 hxχ
      exfalso
      by_cases hba : b = a
      · subst hba
        simp [stdSimplex.vertex, (show ∀ a : Fin 3, a + 1 ≠ a by decide) b] at h2
      · simp [stdSimplex.vertex, hba] at h1
    · obtain ⟨h1, h2⟩ := (hχ.mem_source f _).1 hxχ
      obtain rfl : b = a := by
        by_contra hba
        simp [stdSimplex.vertex, hba] at h2
        norm_num at h2
      subst h1
      exact hB.isRegularAt_of_value_eq hχ ((hB.mem_source f _).2 hyB) hxχ (L := id) .id
        fun g z _ _ => rfl

/-- The changes of fan charts are regular. -/
theorem isRegularAt_change (hX : Port.HasPlaneCharts X) {χ e : OpenPartialHomeomorph X ℂ}
    (hχ : K.IsFanChart χ) (he : K.IsFanChart e) {x : X} (hx : x ∈ χ.source)
    (hxe : x ∈ e.source) : Port.IsRegularAt (e ∘ χ.symm) (χ x) := by
  obtain ⟨f, y, rfl⟩ := K.surjective x
  obtain ⟨B, -, hxB, hreg⟩ := K.exists_baseChart hX f y
  obtain ⟨ψ, hψ, hψx, -, hr⟩ := (hreg χ hχ hx).exists_inverse
  have hχx : (χ ∘ B.symm) (B (K.tri f y)) = χ (K.tri f y) := by rw [comp_apply, B.left_inv hxB]
  rw [hχx] at hψ hψx hr
  have h := (hψx.symm ▸ hreg e he hxe).comp hψ
  refine h.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (B.symm ∘ ψ) (χ (K.tri f y)) :=
    (hψx.symm ▸ B.continuousAt_symm (B.map_source hxB) :
      ContinuousAt B.symm (ψ (χ (K.tri f y)))).comp hψ.continuousAt
  filter_upwards [hr, hc.eventually_mem (χ.open_source.mem_nhds
    (show (B.symm ∘ ψ) (χ (K.tri f y)) ∈ χ.source by
      rwa [comp_apply, hψx, B.left_inv hxB]))] with w hw hwχ
  rw [comp_apply, comp_apply, comp_apply]
  conv_lhs => rw [← hw]
  exact congrArg e (χ.left_inv hwχ)

end FlagComplex

end FieldTheoryResults.Orbifold
