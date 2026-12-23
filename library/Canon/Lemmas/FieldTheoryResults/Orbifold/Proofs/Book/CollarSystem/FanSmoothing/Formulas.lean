/-
The formulas of the charts round vertices, along edges and inside triangles of a flag complex.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing.Charts
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing.Sectors
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing.Turns

/-!
# Charts of a flag complex

Round a vertex the triangles are the sectors of a regular fan.  Along an edge two triangles are
reflected in a line, with coordinates that agree up to a real affine map with the fans at both ends
(smooth, not conformal).  Inside a triangle the weights are coordinates.  All have one shape.

## Main definitions

* `FieldTheoryResults.Orbifold.SideFormula`: formulas of that shape, one for each triangle.
* `FieldTheoryResults.Orbifold.FlagComplex.IsSideChart`: charts given by such formulas.
* `FieldTheoryResults.Orbifold.faceFormula`, `FieldTheoryResults.Orbifold.FlagComplex.edgeFormula`,
  `FieldTheoryResults.Orbifold.FlagComplex.vertexFormula`: the three kinds.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.exists_faceChart`, `exists_edgeChart`, `exists_vertexChart`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Formulas on parts of triangles: a factor times coordinates along an edge in two weights. -/
structure SideFormula (F : Type) where
  /-- The colour whose weight is left out. -/
  colour : Fin 3
  /-- The part of a triangle on which the formula holds. -/
  domain : F → Set (stdSimplex ℝ (Fin 3))
  /-- The factor. -/
  factor : F → ℂ
  /-- The profile of the abscissa. -/
  profile : ℝ → ℝ
  /-- The slope of the ordinate. -/
  slope : F → ℝ

/-- The value of a formula. -/
def SideFormula.value {F : Type} (D : SideFormula F) (f : F) (y : Fin 3 → ℝ) : ℂ :=
  D.factor f * edgeForm D.profile (D.slope f) (sideCoord D.colour y)

/-- Values depend continuously on the point. -/
theorem SideFormula.continuous_value {F : Type} (D : SideFormula F)
    (hk : ContDiff ℝ ∞ D.profile) (f : F) :
    Continuous fun y : stdSimplex ℝ (Fin 3) => D.value f y :=
  continuous_const.mul ((contDiff_edgeForm hk _).continuous.comp
    ((((continuous_apply _).prodMk (continuous_apply _))).comp continuous_subtype_val))

/-- A chosen profile of an edge with the given values near its ends. -/
def profileOf (c₁ c₂ : ℝ) : ℝ → ℝ :=
  (exists_edgeProfile c₁ c₂).choose

/-- A chosen width of a strip along an edge with that profile. -/
def marginOf (c₁ c₂ : ℝ) : ℝ :=
  (exists_edgeProfile c₁ c₂).choose_spec.choose

/-- The properties of the chosen profile. -/
theorem profileOf_spec (c₁ c₂ : ℝ) :
    ContDiff ℝ ∞ (profileOf c₁ c₂) ∧ (∀ u ≤ 1 / 4, profileOf c₁ c₂ u = c₁) ∧
      (∀ u, 3 / 4 ≤ u → profileOf c₁ c₂ u = c₂) ∧ 0 < marginOf c₁ c₂ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ h ∈ Icc 0 (marginOf c₁ c₂),
        0 < 1 + h * deriv (profileOf c₁ c₂) u :=
  (exists_edgeProfile c₁ c₂).choose_spec.choose_spec

/-- The formula inside the triangle `f`. -/
def faceFormula {F : Type} (f : F) : SideFormula F where
  colour := 0
  domain g := {y | g = f ∧ ∀ l, 0 < y l}
  factor _ := 1
  profile _ := 0
  slope _ := 1

namespace FlagComplex

variable {X : Type} [TopologicalSpace X] {F : Type} (K : FlagComplex X F)

/-- The sign of a triangle as a number. -/
def signValue (f : F) : ℝ :=
  if K.positive f then 1 else -1

/-- Neighbours have opposite signs. -/
theorem signValue_adj (j : Fin 3) (f : F) : K.signValue (K.adj j f) = -K.signValue f := by
  rw [signValue, signValue, K.positive_adj]
  cases K.positive f <;> simp

/-- Signs are not zero. -/
theorem signValue_ne_zero (f : F) : K.signValue f ≠ 0 := by
  rw [signValue]
  split <;> norm_num

/-- A chart given on the parts of triangles by formulas, regular in the weights. -/
structure IsSideChart (D : SideFormula F) (χ : OpenPartialHomeomorph X ℂ) : Prop where
  /-- The source consists of the given parts. -/
  mem_source : ∀ f y, K.tri f y ∈ χ.source ↔ y ∈ D.domain f
  /-- The chart is given by the formulas. -/
  apply_eq : ∀ f y, y ∈ D.domain f → χ (K.tri f y) = D.value f y
  /-- The parts are open. -/
  isOpen_domain : ∀ f, IsOpen (D.domain f)
  /-- The profile is smooth. -/
  contDiff_profile : ContDiff ℝ ∞ D.profile
  /-- The factors are not zero. -/
  factor_ne : ∀ f, D.factor f ≠ 0
  /-- The slopes are not zero. -/
  slope_ne : ∀ f, D.slope f ≠ 0
  /-- The abscissa grows. -/
  grows : ∀ f (y : stdSimplex ℝ (Fin 3)), y ∈ D.domain f →
    1 + (sideCoord D.colour y).2 * deriv D.profile (sideCoord D.colour y).1 ≠ 0

section

variable [Finite F]

/-- Chosen places of the triangles round a vertex. -/
def vertexTurns (a : Fin 3) (x : X) (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x) :
    K.Turns a x :=
  (K.nonempty_turns a hx).some

/-- The angle of a triangle at its vertex of colour `a`. -/
def fanAngle (a : Fin 3) (f : F) : ℝ :=
  Real.pi / (K.vertexTurns a _ ⟨f, rfl⟩).number

/-- Triangles with a common vertex have equal angles there. -/
theorem fanAngle_congr {a : Fin 3} {f g : F}
    (h : K.tri g (stdSimplex.vertex a) = K.tri f (stdSimplex.vertex a)) :
    K.fanAngle a g = K.fanAngle a f := by
  have key : ∀ (x x' : X) (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x)
      (hx' : ∃ f, K.tri f (stdSimplex.vertex a) = x'), x = x' →
      (K.vertexTurns a x hx).number = (K.vertexTurns a x' hx').number := fun x x' _ _ e => by
    subst e
    rfl
  rw [fanAngle, fanAngle, key _ _ _ _ h]

/-- The sine of an angle of a triangle is positive. -/
theorem sin_angle_pos (a : Fin 3) (f : F) : 0 < Real.sin (K.fanAngle a f) :=
  sin_fanAngle_pos (K.vertexTurns a _ ⟨f, rfl⟩).two_le

/-- The formula along the edge of `f` after the colour `a`, with the slope of its first end. -/
def edgeFormula (f : F) (a : Fin 3) : SideFormula F where
  colour := a
  domain g := {y | (g = f ∨ g = K.adj (a + 2) f) ∧ 0 < y a ∧ 0 < y (a + 1) ∧
    y (a + 2) < marginOf (Real.cos (K.fanAngle a f)) (1 - Real.cos (K.fanAngle (a + 1) f))}
  factor _ := 1
  profile := profileOf (Real.cos (K.fanAngle a f)) (1 - Real.cos (K.fanAngle (a + 1) f))
  slope g := K.signValue g * Real.sin (K.fanAngle a f)

/-- The formula round the vertex `x` of colour `a`. -/
def vertexFormula (a : Fin 3) (x : X) (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x) :
    SideFormula F where
  colour := a
  domain g := {y | K.tri g (stdSimplex.vertex a) = x ∧ 3 / 4 < y a}
  factor g := fanRoot (K.vertexTurns a x hx).number ^
    ((K.vertexTurns a x hx).place g + if K.positive g then 0 else 1)
  profile _ := Real.cos (Real.pi / (K.vertexTurns a x hx).number)
  slope g := K.signValue g * Real.sin (Real.pi / (K.vertexTurns a x hx).number)

/-- Round a vertex the formula gives the point of the sector with the two weights. -/
theorem vertexFormula_value (a : Fin 3) (x : X) (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x)
    (g : F) (y : Fin 3 → ℝ) :
    (K.vertexFormula a x hx).value g y =
      fanRoot (K.vertexTurns a x hx).number ^ (K.vertexTurns a x hx).place g *
        if K.positive g then
          ((y (a + 1) : ℂ) + y (a + 2) * fanRoot (K.vertexTurns a x hx).number)
        else (y (a + 2) : ℂ) + y (a + 1) * fanRoot (K.vertexTurns a x hx).number := by
  set p := (K.vertexTurns a x hx).number
  have hE := fanRoot_pow p 1
  rw [pow_one, Nat.cast_one, one_mul] at hE
  have hsq : (Real.cos (Real.pi / p) : ℂ) ^ 2 + (Real.sin (Real.pi / p) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / p)
  simp only [SideFormula.value, vertexFormula, edgeForm, sideCoord, signValue]
  cases K.positive g
  · simp only [Bool.false_eq_true, if_false, pow_succ, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination (fanRoot p ^ (K.vertexTurns a x hx).place g * (y (a + 2) : ℂ) *
      ((Real.cos (Real.pi / p) : ℂ) - (Real.sin (Real.pi / p) : ℂ) * Complex.I)) * hE +
      (fanRoot p ^ (K.vertexTurns a x hx).place g * (y (a + 2) : ℂ)) * hsq -
      (fanRoot p ^ (K.vertexTurns a x hx).place g * (y (a + 2) : ℂ) *
        (Real.sin (Real.pi / p) : ℂ) ^ 2) * Complex.I_sq
  · simp only [if_true, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    linear_combination (-(fanRoot p ^ (K.vertexTurns a x hx).place g * (y (a + 2) : ℂ))) * hE

/-- Across the edges at the vertex the formula does not jump. -/
theorem vertexFormula_value_adj (a : Fin 3) (x : X)
    (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x) {g : F}
    (hg : K.tri g (stdSimplex.vertex a) = x) {j : Fin 3} (hj : j ≠ a) {y : Fin 3 → ℝ}
    (hy : y j = 0) :
    (K.vertexFormula a x hx).value (K.adj j g) y = (K.vertexFormula a x hx).value g y := by
  set T := K.vertexTurns a x hx
  have h0 : T.number ≠ 0 := by have := T.two_le; omega
  rw [vertexFormula_value, vertexFormula_value, K.positive_adj]
  by_cases hd : j = if K.positive g then a + 1 else a + 2
  · have e : T.place (K.adj j g) = (T.place g + 1) % (2 * T.number) := by
      rw [hd]
      exact T.place_turnStep g hg
    rw [e, fanRoot_pow_mod h0, pow_succ]
    cases hp : K.positive g <;> rw [hp] at hd <;> simp at hd <;> subst hd <;> simp [hy, T] <;> ring
  · set g' := K.adj j g with hg'_def
    have hg' : K.tri g' (stdSimplex.vertex a) = x := (K.tri_adj_vertex hj).trans hg
    have hd' : j = if K.positive g' then a + 1 else a + 2 := by
      rw [hg'_def, K.positive_adj]
      exact (show ∀ (b : Bool) (a j : Fin 3), j ≠ a →
        ¬(j = if b then a + 1 else a + 2) → j = if !b then a + 1 else a + 2 by decide) _ a j hj hd
    have e : T.place g = (T.place g' + 1) % (2 * T.number) := by
      rw [← T.place_turnStep g' hg', turnStep, ← hd', hg'_def, K.adj_adj]
    rw [e, fanRoot_pow_mod h0, pow_succ]
    rw [hg'_def, K.positive_adj] at hd'
    cases hp : K.positive g <;> rw [hp] at hd' <;> simp at hd' <;> subst hd' <;>
      simp [hy, T] <;> ring

variable [T2Space X] [Nonempty X]

/-- The inside of a triangle is the source of a chart. -/
theorem exists_faceChart (hX : Port.HasPlaneCharts X) (f : F) :
    ∃ χ, K.IsSideChart (faceFormula f) χ := by
  have hopen : ∀ g, IsOpen ((FieldTheoryResults.Orbifold.faceFormula f).domain g) := fun g => by
    have hpos : IsOpen {y : stdSimplex ℝ (Fin 3) | ∀ l, 0 < y l} := by
      rw [show {y : stdSimplex ℝ (Fin 3) | ∀ l, 0 < y l} = ⋂ l, {y | 0 < y l} by ext; simp]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt continuous_const ((continuous_apply l).comp continuous_subtype_val)
    exact isOpen_const.and hpos
  obtain ⟨χ, h1, h2⟩ := K.exists_chart hX (FieldTheoryResults.Orbifold.faceFormula f).domain
    (fun g y => (FieldTheoryResults.Orbifold.faceFormula f).value g y) hopen
    (fun g => (FieldTheoryResults.Orbifold.faceFormula f).continuous_value contDiff_const g)
    (fun g j y hy hj => absurd hj (hy.2 j).ne') fun g g' y y' hy hy' h => by
      obtain ⟨rfl, -⟩ := hy
      obtain ⟨rfl, -⟩ := hy'
      have h' : edgeForm (fun _ => 0) 1 (sideCoord 0 y) =
          edgeForm (fun _ => 0) 1 (sideCoord 0 y') :=
        mul_left_cancel₀ one_ne_zero h
      have hre := congrArg Complex.re h'
      have him := congrArg Complex.im h'
      simp only [edgeForm_re, edgeForm_im, mul_zero, add_zero, one_mul] at hre him
      rw [eq_of_sideCoord_eq (Prod.ext hre him)]
  exact ⟨χ, h1, h2, hopen, contDiff_const, fun _ => one_ne_zero, fun _ => one_ne_zero,
    fun g y _ => by simp [faceFormula]⟩

/-- A strip along an edge is the source of a chart. -/
theorem exists_edgeChart (hX : Port.HasPlaneCharts X) (f : F) (a : Fin 3) :
    ∃ χ, K.IsSideChart (K.edgeFormula f a) χ := by
  obtain ⟨hk, -, -, -, hgrow⟩ :=
    profileOf_spec (Real.cos (K.fanAngle a f)) (1 - Real.cos (K.fanAngle (a + 1) f))
  have hopen : ∀ g, IsOpen ((K.edgeFormula f a).domain g) := fun g => by
    have hc : ∀ l : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y l := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    exact isOpen_const.and ((isOpen_lt continuous_const (hc a)).and
      ((isOpen_lt continuous_const (hc (a + 1))).and (isOpen_lt (hc (a + 2)) continuous_const)))
  have hbox : ∀ g (y : stdSimplex ℝ (Fin 3)), y ∈ (K.edgeFormula f a).domain g →
      sideCoord a y ∈ Icc (0 : ℝ) 1 ×ˢ
        Icc 0 (marginOf (Real.cos (K.fanAngle a f)) (1 - Real.cos (K.fanAngle (a + 1) f))) :=
    fun g y hy => ⟨⟨y.2.1 _, stdSimplex.le_one y _⟩, y.2.1 _, hy.2.2.2.le⟩
  have hs : ∀ g, (K.edgeFormula f a).slope g ≠ 0 := fun g =>
    mul_ne_zero (K.signValue_ne_zero g) (K.sin_angle_pos a f).ne'
  obtain ⟨χ, h1, h2⟩ := K.exists_chart hX (K.edgeFormula f a).domain
    (fun g y => (K.edgeFormula f a).value g y) hopen
    (fun g => (K.edgeFormula f a).continuous_value hk g)
    (fun g j y hy hj => by
      obtain ⟨hg, ha, hb, hc⟩ := hy
      obtain rfl : j = a + 2 := by
        rcases (show ∀ a j : Fin 3, j = a ∨ j = a + 1 ∨ j = a + 2 by decide) a j with h | h | h
        · exact absurd (h ▸ hj) ha.ne'
        · exact absurd (h ▸ hj) hb.ne'
        · exact h
      refine ⟨⟨?_, ha, hb, hc⟩, ?_⟩
      · rcases hg with rfl | rfl
        · exact .inr rfl
        · exact .inl (K.adj_adj _ _)
      · simp [SideFormula.value, edgeFormula, edgeForm, sideCoord, hj])
    fun g g' y y' hy hy' h => by
      have hgg : g' = g ∨ g' = K.adj (a + 2) g := by
        rcases hy.1 with rfl | rfl <;> rcases hy'.1 with rfl | rfl <;> simp [K.adj_adj]
      have hsl : (K.edgeFormula f a).slope g' = (K.edgeFormula f a).slope g ∨
          (K.edgeFormula f a).slope g' = -(K.edgeFormula f a).slope g := by
        rcases hgg with rfl | rfl
        · exact .inl rfl
        · exact .inr (by simp [edgeFormula, K.signValue_adj])
      obtain ⟨hz, hz0⟩ := edgeForm_injective_on_strip hk hgrow (hs g) hsl (hbox g y hy)
        (hbox g' y' hy') (mul_left_cancel₀ one_ne_zero h)
      obtain rfl := eq_of_sideCoord_eq hz
      rcases hgg with rfl | rfl
      · rfl
      · rcases hz0 with h0 | h0
        · have hn : (K.edgeFormula f a).slope (K.adj (a + 2) g) =
              -(K.edgeFormula f a).slope g := by simp [edgeFormula, K.signValue_adj]
          exact absurd (self_eq_neg.1 (h0.symm.trans hn)) (hs g)
        · exact (K.tri_adj h0).symm
  exact ⟨χ, h1, h2, hopen, hk, fun _ => one_ne_zero, hs, fun g y hy =>
    (hgrow _ (hbox g y hy).1 _ (hbox g y hy).2).ne'⟩

/-- The part of the star of a vertex near it is the source of a chart. -/
theorem exists_vertexChart (hX : Port.HasPlaneCharts X) (a : Fin 3) (x : X)
    (hx : ∃ f, K.tri f (stdSimplex.vertex a) = x) :
    ∃ χ, K.IsSideChart (K.vertexFormula a x hx) χ := by
  set T := K.vertexTurns a x hx
  have hopen : ∀ g, IsOpen ((K.vertexFormula a x hx).domain g) := fun g => by
    exact isOpen_const.and
      (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val))
  obtain ⟨χ, h1, h2⟩ := K.exists_chart hX (K.vertexFormula a x hx).domain
    (fun g y => (K.vertexFormula a x hx).value g y) hopen
    (fun g => (K.vertexFormula a x hx).continuous_value contDiff_const g)
    (fun g j y hy hj => by
      have hja : j ≠ a := by
        rintro rfl
        linarith [hy.2]
      exact ⟨⟨(K.tri_adj_vertex hja).trans hy.1, hy.2⟩,
        K.vertexFormula_value_adj a x hx hy.1 hja hj⟩)
    fun g g' y y' hy hy' h => by
      have key : ∀ (f f' : F) (z z' : stdSimplex ℝ (Fin 3)),
          K.tri f (stdSimplex.vertex a) = x → K.tri f' (stdSimplex.vertex a) = x →
          T.place f' = (T.place f + 1) % (2 * T.number) →
          (if K.positive f then z (a + 1) = 0 ∧ z' (a + 1) = 0 ∧ z (a + 2) = z' (a + 2)
            else z (a + 2) = 0 ∧ z' (a + 2) = 0 ∧ z (a + 1) = z' (a + 1)) →
          K.tri f z = K.tri f' z' := by
        intro f f' z z' hf hf' hp hzz
        obtain rfl : f' = K.turnStep a f :=
          T.place_inj _ _ hf' ((K.tri_turnStep_vertex a f).trans hf)
            (hp.trans (T.place_turnStep f hf).symm)
        cases hpf : K.positive f <;> simp [hpf] at hzz
        · obtain rfl : z = z' := eq_of_sideCoord_eq (a := a)
            (Prod.ext hzz.2.2 (hzz.1.trans hzz.2.1.symm))
          exact (K.tri_adj (by simp [hpf, hzz.1])).symm
        · obtain rfl : z = z' := eq_of_sideCoord_eq (a := a)
            (Prod.ext (hzz.1.trans hzz.2.1.symm) hzz.2.2)
          exact (K.tri_adj (by simp [hpf, hzz.1])).symm
      have hval : ∀ (f : F) (z : Fin 3 → ℝ), (K.vertexFormula a x hx).value f z =
          fanRoot T.number ^ T.place f *
            (((if K.positive f then z (a + 1) else z (a + 2) : ℝ) : ℂ) +
              ((if K.positive f then z (a + 2) else z (a + 1) : ℝ) : ℂ) * fanRoot T.number) :=
        fun f z => by rw [vertexFormula_value]; cases K.positive f <;> simp [T]
      rw [hval, hval] at h
      have hsign : ∀ f f', K.tri f (stdSimplex.vertex a) = x →
          K.tri f' (stdSimplex.vertex a) = x → T.place f' = (T.place f + 1) % (2 * T.number) →
          K.positive f' = !K.positive f := fun f f' hf hf' hp => by
        rw [T.place_inj _ _ hf' ((K.tri_turnStep_vertex a f).trans hf)
          (hp.trans (T.place_turnStep f hf).symm), K.positive_turnStep]
      have h0 : ∀ (z : stdSimplex ℝ (Fin 3)), z (a + 1) = 0 → z (a + 2) = 0 →
          z = stdSimplex.vertex a := fun z hz hz' => eq_of_sideCoord_eq (a := a) (Prod.ext
            (by simp [sideCoord, hz, stdSimplex.vertex,
              (show ∀ a : Fin 3, a + 1 ≠ a by decide) a])
            (by simp [sideCoord, hz', stdSimplex.vertex,
              (show ∀ a : Fin 3, a + 2 ≠ a by decide) a]))
      have hnn : ∀ (f : F) (z : stdSimplex ℝ (Fin 3)) (i j : Fin 3),
          0 ≤ if K.positive f then z i else z j := fun f z i j => by
        split <;> exact z.2.1 _
      rcases sector_cases T.two_le (T.place_lt g hy.1) (T.place_lt g' hy'.1) (hnn g y _ _)
          (hnn g y _ _) (hnn g' y' _ _) (hnn g' y' _ _) h with
          ⟨e, e1, e2⟩ | ⟨e, e1, e2, e3⟩ | ⟨e, e1, e2, e3⟩ | ⟨e1, e2, e3, e4⟩
      · obtain rfl := T.place_inj g g' hy.1 hy'.1 e
        obtain rfl : y = y' := eq_of_sideCoord_eq (a := a) (by
          cases hp : K.positive g <;> simp [hp] at e1 e2 <;> simp [sideCoord, e1, e2])
        rfl
      · have hs := hsign g g' hy.1 hy'.1 e
        refine key g g' y y' hy.1 hy'.1 e ?_
        rw [hs] at e2 e3
        cases hp : K.positive g <;> simp [hp] at e1 e2 e3 <;> simp [e1, e2, e3]
      · have hs := hsign g' g hy'.1 hy.1 e
        refine (key g' g y' y hy'.1 hy.1 e ?_).symm
        rw [hs] at e2 e3
        cases hp : K.positive g' <;> simp [hp] at e1 e2 e3 <;> simp [e1, e2, e3]
      · obtain rfl : y = stdSimplex.vertex a := by
          cases hp : K.positive g <;> simp [hp] at e1 e2
          · exact h0 y e2 e1
          · exact h0 y e1 e2
        obtain rfl : y' = stdSimplex.vertex a := by
          cases hp : K.positive g' <;> simp [hp] at e3 e4
          · exact h0 y' e4 e3
          · exact h0 y' e3 e4
        exact hy.1.trans hy'.1.symm
  exact ⟨χ, h1, h2, hopen, contDiff_const, fun g => pow_ne_zero _ (fanRoot_ne_zero _),
    fun g => mul_ne_zero (K.signValue_ne_zero g) (sin_fanAngle_pos T.two_le).ne',
    fun g y _ => by simp [vertexFormula]⟩

end

end FlagComplex

end FieldTheoryResults.Orbifold
