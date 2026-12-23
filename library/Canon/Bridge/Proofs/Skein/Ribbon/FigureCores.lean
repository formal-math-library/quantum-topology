import Canon.RibbonDiagram.Figure
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# The cores of figures of expressions

The cores of a figure in the cube are its points with their directions and colours. The cores of
the figures of slices are finitely many arcs, most of them graphs over the height. Their
coordinates are flat paths, that is smooth functions that rest outside the unit interval, so that
the coordinates of a stack are glued by a formula.

## Main definitions

* `RibbonSkein.OtherBridge.figureCores`, `RibbonSkein.OtherBridge.arcCores`.
* `RibbonSkein.OtherBridge.IsFlatPath`, `gluePath`, `slidePath`, `wrapPath`.
* `RibbonSkein.OtherBridge.IsFramedByFirst`: the normals point, modulo the direction, along the
  first coordinate.
-/

noncomputable section

open Set Function CategoryTheory RibbonGraphB
open scoped ContDiff Topology

namespace RibbonSkein.OtherBridge

universe u v

/-! ### Paths -/

/-- A smooth function of the height that rests below `0` and above `1`. -/
structure IsFlatPath (P : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ P
  low : ∀ t ≤ 0, P t = P 0
  high : ∀ t, 1 ≤ t → P t = P 1

/-- One path in the lower half of the unit interval and the next in the upper half. -/
def gluePath (P Q : ℝ → ℝ) (t : ℝ) : ℝ := P (2 * t) + Q (2 * t - 1) - P 1

/-- The coordinate of a strand sliding straight from `c` to `c'`. -/
def slidePath (c c' t : ℝ) : ℝ := c + smoothStep (1 / 3) (2 / 3) t * (c' - c)

/-- A path between two slides, from `c` and to `c'`. -/
def wrapPath (c : ℝ) (P : ℝ → ℝ) (c' : ℝ) : ℝ → ℝ :=
  gluePath (slidePath c (P 0)) (gluePath P (slidePath (P 1) c'))

theorem isFlatPath_const (c : ℝ) : IsFlatPath fun _ => c :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

theorem slidePath_of_le {c c' t : ℝ} (h : t ≤ 1 / 3) : slidePath c c' t = c := by
  rw [slidePath, smoothStep_of_le (by norm_num) h, zero_mul, add_zero]

theorem slidePath_of_ge {c c' t : ℝ} (h : 2 / 3 ≤ t) : slidePath c c' t = c' := by
  rw [slidePath, smoothStep_of_ge (by norm_num) h, one_mul, add_sub_cancel]

theorem isFlatPath_slidePath (c c' : ℝ) : IsFlatPath (slidePath c c') where
  contDiff := contDiff_const.add ((contDiff_smoothStep _ _).mul contDiff_const)
  low t ht := by rw [slidePath_of_le (by linarith), slidePath_of_le (by norm_num)]
  high t ht := by rw [slidePath_of_ge (by linarith), slidePath_of_ge (by norm_num)]

theorem slidePath_zero (c c' : ℝ) : slidePath c c' 0 = c := slidePath_of_le (by norm_num)

theorem slidePath_one (c c' : ℝ) : slidePath c c' 1 = c' := slidePath_of_ge (by norm_num)

theorem slidePath_self (c t : ℝ) : slidePath c c t = c := by simp [slidePath]

/-- Slides keep strict order. -/
theorem slidePath_lt {c c' d d' : ℝ} (h : c < d) (h' : c' < d') (t : ℝ) :
    slidePath c c' t < slidePath d d' t := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) t
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) t
  simp only [slidePath]
  rcases h0.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [mul_pos e (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 h).le]

theorem IsFlatPath.comp_affine {P : ℝ → ℝ} (hP : IsFlatPath P) (b k : ℝ) :
    IsFlatPath fun t => b + k * P t :=
  ⟨contDiff_const.add (contDiff_const.mul hP.contDiff),
    fun t ht => by simp [hP.low t ht], fun t ht => by simp [hP.high t ht]⟩

variable {P Q : ℝ → ℝ}

theorem gluePath_of_le (hQ : IsFlatPath Q) (h : Q 0 = P 1) {t : ℝ} (ht : t ≤ 1 / 2) :
    gluePath P Q t = P (2 * t) := by
  rw [gluePath, hQ.low (2 * t - 1) (by linarith), h, add_sub_cancel_right]

theorem gluePath_of_ge (hP : IsFlatPath P) {t : ℝ} (ht : 1 / 2 ≤ t) :
    gluePath P Q t = Q (2 * t - 1) := by
  rw [gluePath, hP.high (2 * t) (by linarith), add_sub_cancel_left]

theorem IsFlatPath.glue (hP : IsFlatPath P) (hQ : IsFlatPath Q) : IsFlatPath (gluePath P Q) where
  contDiff :=
    ((hP.contDiff.comp (contDiff_const.mul contDiff_id)).add
      (hQ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const
  low t ht := by
    simp only [gluePath]
    rw [hP.low (2 * t) (by linarith), hQ.low (2 * t - 1) (by linarith),
      hP.low (2 * 0) (by linarith), hQ.low (2 * 0 - 1) (by linarith)]
  high t ht := by
    simp only [gluePath]
    rw [hP.high (2 * t) (by linarith), hQ.high (2 * t - 1) (by linarith),
      hP.high (2 * 1) (by linarith), hQ.high (2 * 1 - 1) (by linarith)]

theorem gluePath_zero (hQ : IsFlatPath Q) (h : Q 0 = P 1) : gluePath P Q 0 = P 0 := by
  rw [gluePath_of_le hQ h (by norm_num), mul_zero]

theorem IsFlatPath.wrap (hP : IsFlatPath P) (c c' : ℝ) : IsFlatPath (wrapPath c P c') :=
  (isFlatPath_slidePath _ _).glue (hP.glue (isFlatPath_slidePath _ _))

/-- A wrapped path in the lower half is the first slide. -/
theorem wrapPath_of_le (hP : IsFlatPath P) {c c' t : ℝ} (ht : t ≤ 1 / 2) :
    wrapPath c P c' t = slidePath c (P 0) (2 * t) := by
  refine gluePath_of_le (hP.glue (isFlatPath_slidePath _ _)) ?_ ht
  rw [gluePath_zero (isFlatPath_slidePath _ _) (slidePath_zero _ _), slidePath_one]

/-- A wrapped path in the third quarter is the path. -/
theorem wrapPath_of_mem {c c' t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    wrapPath c P c' t = P (4 * t - 2) := by
  rw [wrapPath, gluePath_of_ge (isFlatPath_slidePath _ _) ht.1,
    gluePath_of_le (isFlatPath_slidePath _ _) (slidePath_zero _ _) (by linarith [ht.2])]
  ring_nf

/-- A wrapped path in the last quarter is the second slide. -/
theorem wrapPath_of_ge (hP : IsFlatPath P) {c c' t : ℝ} (ht : 3 / 4 ≤ t) :
    wrapPath c P c' t = slidePath (P 1) c' (4 * t - 3) := by
  rw [wrapPath, gluePath_of_ge (isFlatPath_slidePath _ _) (by linarith),
    gluePath_of_ge hP (by linarith)]
  ring_nf

theorem wrapPath_zero (hP : IsFlatPath P) (c c' : ℝ) : wrapPath c P c' 0 = c := by
  rw [wrapPath_of_le hP (by norm_num), mul_zero, slidePath_zero]

theorem wrapPath_one (hP : IsFlatPath P) (c c' : ℝ) : wrapPath c P c' 1 = c' := by
  rw [wrapPath_of_ge hP (by norm_num)]
  norm_num [slidePath_one]

/-- Wrapping keeps strict order. -/
theorem wrapPath_lt (hP : IsFlatPath P) (hQ : IsFlatPath Q) {c c' d d' : ℝ} (h : c < d)
    (hPQ : ∀ t ∈ Icc (0 : ℝ) 1, P t < Q t) (h' : c' < d') (t : ℝ) :
    wrapPath c P c' t < wrapPath d Q d' t := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [wrapPath_of_le hP ht, wrapPath_of_le hQ ht]
    exact slidePath_lt h (hPQ 0 (left_mem_Icc.2 zero_le_one)) _
  rcases le_or_gt t (3 / 4) with ht' | ht'
  · rw [wrapPath_of_mem ⟨ht.le, ht'⟩, wrapPath_of_mem ⟨ht.le, ht'⟩]
    exact hPQ _ ⟨by linarith, by linarith⟩
  · rw [wrapPath_of_ge hP ht'.le, wrapPath_of_ge hQ ht'.le]
    exact slidePath_lt (hPQ 1 (right_mem_Icc.2 zero_le_one)) h' _

theorem wrapPath_const (c t : ℝ) : wrapPath c (fun _ => c) c t = c := by
  simp [wrapPath, gluePath, slidePath_self]

/-- Two functions that agree on a half line have there the same derivative. -/
theorem deriv_eq_of_eqOn_Iic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    {c t : ℝ} (h : EqOn f g (Iic c)) (ht : t ≤ c) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) : deriv f t = deriv g t :=
  (uniqueDiffOn_Iic c t ht).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivAt.hasDerivWithinAt.congr h (h ht))

/-- Two functions that agree on a half line have there the same derivative. -/
theorem deriv_eq_of_eqOn_Ici {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    {c t : ℝ} (h : EqOn f g (Ici c)) (ht : c ≤ t) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) : deriv f t = deriv g t :=
  (uniqueDiffOn_Ici c t ht).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivAt.hasDerivWithinAt.congr h (h ht))

/-! ### Cores -/

variable {C : Type u}

/-- A point of the cube with a direction and a colour. -/
abbrev Core (C : Type u) : Type u := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C

/-- The cores of the arc `γ` over the parameters `J`, directed with the sign `σ`. -/
def arcCores (γ : ℝ → ℝ × ℝ × ℝ) (J : Set ℝ) (σ : ℝ) (V : C) : Set (Core C) :=
  {w | ∃ t ∈ J, ∃ r : ℝ, 0 < r ∧ w = (γ t, (r * σ) • deriv γ t, V)}

/-- The curve over the height with the first two coordinates `X` and `Y`. -/
def graphCurve (X Y : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (X t, Y t, t)

/-- A core moved by a map of space. -/
def mapCore (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (w : Core C) : Core C :=
  (f w.1, fderiv ℝ f w.1 w.2.1, w.2.2)

theorem arcCores_union (γ : ℝ → ℝ × ℝ × ℝ) (J J' : Set ℝ) (σ : ℝ) (V : C) :
    arcCores γ (J ∪ J') σ V = arcCores γ J σ V ∪ arcCores γ J' σ V := by
  ext w
  simp only [arcCores, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- A map of space carries the cores of an arc to those of the composite arc. -/
theorem image_mapCore_arcCores {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (J : Set ℝ) (σ : ℝ) (V : C) :
    mapCore f '' arcCores γ J σ V = arcCores (f ∘ γ) J σ V := by
  have e : ∀ t r : ℝ, mapCore f (γ t, (r * σ) • deriv γ t, V) =
      ((f ∘ γ) t, (r * σ) • deriv (f ∘ γ) t, V) := fun t r => by
    simp only [mapCore, map_smul, comp_apply]
    rw [fderiv_comp_deriv t (hf _) (hγ t)]
  ext w
  constructor
  · rintro ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩
    exact ⟨t, ht, r, hr, e t r⟩
  · rintro ⟨t, ht, r, hr, rfl⟩
    exact ⟨_, ⟨t, ht, r, hr, rfl⟩, e t r⟩

/-- Parameters changed with velocities changed by factors of the sign `ε`. -/
theorem arcCores_reparam {γ η : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} {φ : ℝ → ℝ} {ε : ℝ}
    (h : ∀ t ∈ J, γ t = η (φ t) ∧ ∃ c > 0, deriv γ t = (c * ε) • deriv η (φ t)) (σ : ℝ) (V : C) :
    arcCores γ J σ V = arcCores η (φ '' J) (σ * ε) V := by
  ext w
  constructor
  · rintro ⟨t, ht, r, hr, rfl⟩
    obtain ⟨he, c, hc, hd⟩ := h t ht
    refine ⟨φ t, mem_image_of_mem φ ht, r * c, mul_pos hr hc, ?_⟩
    rw [he, hd, smul_smul, show r * σ * (c * ε) = r * c * (σ * ε) by ring]
  · rintro ⟨_, ⟨t, ht, rfl⟩, r, hr, rfl⟩
    obtain ⟨he, c, hc, hd⟩ := h t ht
    refine ⟨t, ht, r / c, div_pos hr hc, ?_⟩
    rw [he, hd, smul_smul, show r / c * σ * (c * ε) = r / c * c * (σ * ε) by ring,
      div_mul_cancel₀ _ hc.ne']

theorem contDiff_graphCurve {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (graphCurve X Y) :=
  hX.prodMk (hY.prodMk contDiff_id)

theorem hasDerivAt_graphCurve {X Y : ℝ → ℝ} {t : ℝ} (hX : DifferentiableAt ℝ X t)
    (hY : DifferentiableAt ℝ Y t) :
    HasDerivAt (graphCurve X Y) (deriv X t, deriv Y t, 1) t :=
  hX.hasDerivAt.prodMk (hY.hasDerivAt.prodMk (hasDerivAt_id t))

/-- The lower half of a stack is the stacked graph over the lower half. -/
theorem image_squeeze_false_graph {X X' Y Y' : ℝ → ℝ} (hX : IsFlatPath X) (hX' : IsFlatPath X')
    (hY : IsFlatPath Y) (hY' : IsFlatPath Y') (hx : X' 0 = X 1) (hy : Y' 0 = Y 1) {J : Set ℝ}
    (hJ : J ⊆ Iic 1) (σ : ℝ) (V : C) :
    mapCore (squeeze false) '' arcCores (graphCurve X Y) J σ V =
      arcCores (graphCurve (gluePath X X') (gluePath Y Y')) ((· / 2) '' J) σ V := by
  have hs : Differentiable ℝ (squeeze false) := by
    unfold squeeze; fun_prop
  have hγ := (contDiff_graphCurve hX.contDiff hY.contDiff).differentiable (by simp)
  have hη := (contDiff_graphCurve (hX.glue hX').contDiff (hY.glue hY').contDiff).differentiable
    (by simp)
  rw [image_mapCore_arcCores hs hγ, arcCores_reparam (η := graphCurve (gluePath X X')
    (gluePath Y Y')) (φ := (· / 2)) (ε := 1) fun t ht => ?_, mul_one]
  have he : EqOn (squeeze false ∘ graphCurve X Y)
      (fun t => graphCurve (gluePath X X') (gluePath Y Y') (t / 2)) (Iic 1) :=
      fun t (ht : t ≤ 1) => by
    simp only [comp_apply, squeeze, graphCurve,
        gluePath_of_le hX' hx (show t / 2 ≤ 1 / 2 by linarith),
      gluePath_of_le hY' hy (show t / 2 ≤ 1 / 2 by linarith), level, zero_add,
      mul_div_cancel₀ t (two_ne_zero' ℝ), Bool.false_eq_true, if_false]
  refine ⟨he (hJ ht), 1 / 2, by norm_num, ?_⟩
  have h2 : HasDerivAt (fun t => graphCurve (gluePath X X') (gluePath Y Y') (t / 2))
      ((1 / 2 : ℝ) • deriv (graphCurve (gluePath X X') (gluePath Y Y')) (t / 2)) t :=
    HasDerivAt.scomp (g₁ := graphCurve (gluePath X X') (gluePath Y Y')) (h := (· / 2)) t
      (hη (t / 2)).hasDerivAt ((hasDerivAt_id' t).div_const 2)
  rw [deriv_eq_of_eqOn_Iic he (hJ ht) ((hs _).comp t (hγ t)) h2.differentiableAt, h2.deriv,
    mul_one]

/-- The upper half of a stack is the stacked graph over the upper half. -/
theorem image_squeeze_true_graph {X X' Y Y' : ℝ → ℝ} (hX : IsFlatPath X) (hX' : IsFlatPath X')
    (hY : IsFlatPath Y) (hY' : IsFlatPath Y') {J : Set ℝ} (hJ : J ⊆ Ici 0) (σ : ℝ) (V : C) :
    mapCore (squeeze true) '' arcCores (graphCurve X' Y') J σ V =
      arcCores (graphCurve (gluePath X X') (gluePath Y Y')) ((fun t => (1 + t) / 2) '' J) σ V := by
  have hs : Differentiable ℝ (squeeze true) := by
    unfold squeeze; fun_prop
  have hγ := (contDiff_graphCurve hX'.contDiff hY'.contDiff).differentiable (by simp)
  have hη := (contDiff_graphCurve (hX.glue hX').contDiff (hY.glue hY').contDiff).differentiable
    (by simp)
  rw [image_mapCore_arcCores hs hγ, arcCores_reparam (η := graphCurve (gluePath X X')
    (gluePath Y Y')) (φ := fun t => (1 + t) / 2) (ε := 1) fun t ht => ?_, mul_one]
  have he : EqOn (squeeze true ∘ graphCurve X' Y')
      (fun t => graphCurve (gluePath X X') (gluePath Y Y') ((1 + t) / 2)) (Ici 0) :=
    fun t (ht : 0 ≤ t) => by
      simp only [comp_apply, squeeze, graphCurve,
        gluePath_of_ge hX (show 1 / 2 ≤ (1 + t) / 2 by linarith),
        gluePath_of_ge hY (show 1 / 2 ≤ (1 + t) / 2 by linarith), level,
        show 2 * ((1 + t) / 2) - 1 = t by ring, if_true]
  refine ⟨he (hJ ht), 1 / 2, by norm_num, ?_⟩
  have h2 : HasDerivAt (fun t => graphCurve (gluePath X X') (gluePath Y Y') ((1 + t) / 2))
      ((1 / 2 : ℝ) • deriv (graphCurve (gluePath X X') (gluePath Y Y')) ((1 + t) / 2)) t :=
    HasDerivAt.scomp (g₁ := graphCurve (gluePath X X') (gluePath Y Y'))
      (h := fun t => (1 + t) / 2) t (hη _).hasDerivAt
      (((hasDerivAt_id' t).const_add 1).div_const 2)
  rw [deriv_eq_of_eqOn_Ici he (hJ ht) ((hs _).comp t (hγ t)) h2.differentiableAt, h2.deriv,
    mul_one]

variable [Category.{v} C]

/-- The points of a figure with their directions and colours. -/
def figureCores (F : Figure C) : Set (Core C) := (fun z => (z.1, z.2.1, z.2.2.2)) '' F.1

theorem figureCores_sup (F G : Figure C) : figureCores (F ⊔ G) = figureCores F ∪ figureCores G :=
  image_union ..

theorem figureCores_bot : figureCores (⊥ : Figure C) = ∅ :=
  image_empty _

theorem figureCores_iSup {ι : Sort*} (F : ι → Figure C) :
    figureCores (⨆ i, F i) = ⋃ i, figureCores (F i) := by
  rw [figureCores, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  rfl

theorem figureCores_map (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C) :
    figureCores (F.map f) = mapCore f '' figureCores F := by
  simp only [figureCores, Figure.map, image_image]
  rfl

/-- The normals point, up to positive factors and multiples of the directions, along the first
coordinate. -/
def IsFramedByFirst (F : Figure C) : Prop :=
  ∀ z ∈ F.1, ∃ c > (0 : ℝ), ∃ w : ℝ, z.2.2.1 = c • (1, 0, 0) + w • z.2.1

theorem IsFramedByFirst.sup {F G : Figure C} (hF : IsFramedByFirst F) (hG : IsFramedByFirst G) :
    IsFramedByFirst (F ⊔ G) := fun z hz => hz.elim (hF z) (hG z)

theorem isFramedByFirst_bot : IsFramedByFirst (⊥ : Figure C) := fun _ hz => hz.elim

theorem IsFramedByFirst.iSup {ι : Sort*} {F : ι → Figure C} (hF : ∀ i, IsFramedByFirst (F i)) :
    IsFramedByFirst (⨆ i, F i) := fun z hz => by
  rw [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  exact hz.elim fun i hi => hF i z hi

/-- A map whose differential stretches the first coordinate direction keeps such normals. -/
theorem IsFramedByFirst.map {F : Figure C} (hF : IsFramedByFirst F)
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ p, ∃ a > (0 : ℝ), fderiv ℝ f p (1, 0, 0) = a • (1, 0, 0)) :
    IsFramedByFirst (F.map f) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc, w, e⟩ := hF z hz
  obtain ⟨a, ha, ha'⟩ := hf z.1
  refine ⟨c * a, mul_pos hc ha, w, ?_⟩
  show fderiv ℝ f z.1 z.2.2.1 = _ • (1, 0, 0) + w • fderiv ℝ f z.1 z.2.1
  rw [e, map_add, map_smul, map_smul, ha', smul_smul]

/-- The retractions onto halves of heights keep such normals. -/
theorem IsFramedByFirst.squeeze {F : Figure C} (hF : IsFramedByFirst F) (top : Bool) :
    IsFramedByFirst (F.map (RibbonGraphB.squeeze top)) := by
  intro z hz
  rw [Figure.map_squeeze] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨c, hc, w, e⟩ := hF y hy
  refine ⟨c, hc, w, ?_⟩
  show squeezeL y.2.2.1 = _ + w • squeezeL y.2.1
  rw [e, map_add, map_smul, map_smul]
  simp [squeezeL_apply]

end RibbonSkein.OtherBridge
