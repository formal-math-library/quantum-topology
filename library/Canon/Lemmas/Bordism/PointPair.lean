import Canon.Lemmas.Bordism.NormalFrames

/-!
# Two points on the axis of the plane

The ends `0` and `1` of the unit interval, as a manifold embedded in the line and in the plane. Each
of the two points is cooriented by a frame of its own.
-/

open Set Manifold Topology TopologicalSpace Module SmoothManifoldCat
open HaloedBordism.PointInterval
open scoped ContDiff

noncomputable section

namespace HaloedBordism.Elbow

/-- Two points, charted on the point. -/
abbrev pairCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin 2) :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] pairCharts

/-- Two points are a smooth manifold. -/
theorem pairSmooth : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Fin 2) :=
  IsManifold.of_discreteTopology _

attribute [local instance] pairSmooth

/-- Two points as a manifold. -/
abbrev pairCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := Fin 2

/-- The place of each point in the line: `0` and `1`. -/
def pos (i : Fin 2) : ℝ := (i : ℕ)

/-- The direction into `[0, 1]` at each point: `+1` and `-1`. -/
def dir (i : Fin 2) : ℝˣ := if i = 0 then 1 else -1

/-- The places of the points in the interval. -/
def posIcc (i : Fin 2) : Icc (0 : ℝ) 1 :=
  ⟨pos i, by fin_cases i <;> simp [pos]⟩

/-- The two places differ. -/
theorem pos_injective : Function.Injective pos := fun _ _ h =>
  Fin.ext (Nat.cast_injective h)

/-- An injective map of the two points into a vector space is a smooth embedding. -/
theorem isSmoothEmbedding_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : pairCat.M → E) (hf : Function.Injective f) :
    IsSmoothEmbedding pairCat.I 𝓘(ℝ, E) ∞ f := by
  refine ⟨⟨E, inferInstance, inferInstance, fun x => ?_⟩,
    (continuous_of_discreteTopology.isClosedEmbedding hf).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × E) E
      (by simp [finrank_prod])).toContinuousLinearEquiv
    (chartAt _ x) ((Homeomorph.addRight (-f x)).toOpenPartialHomeomorph) (mem_chart_source _ x)
    (by simp) (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-f x))
    (fun y hy => by simp) ?_
  intro u hu
  have h0 : ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) x).source, y = x := fun y hy =>
    (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
      (Subsingleton.elim _ _)
  have hy := ((chartAt (EuclideanSpace ℝ (Fin 0)) x).extend pairCat.I).map_target hu
  rw [OpenPartialHomeomorph.extend_source] at hy
  obtain rfl : u = 0 := Subsingleton.elim _ _
  simp only [Function.comp_apply, h0 _ hy]
  simp [Prod.mk_zero_zero]

/-- The two points in the line. -/
def pairLowEmb : InteriorEmbedding pairCat (vecCat ℝ) :=
  ⟨pos, isSmoothEmbedding_pair pos pos_injective,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The two points on the axis of the plane. -/
def pairTopEmb : InteriorEmbedding pairCat (vecCat (ℝ × ℝ)) :=
  ⟨fun i => (pos i, 0),
    isSmoothEmbedding_pair _ fun i j h =>
      pos_injective (congrArg Prod.fst (h : (pos i, (0 : ℝ)) = (pos j, 0))),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The two points have codimension `1` in the line. -/
theorem pairLowEmb_codim : pairLowEmb.codim = 1 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The two points have codimension `2` in the plane. -/
theorem pairTopEmb_codim : pairTopEmb.codim = 2 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod]

/-- Either direction of the line is a normal frame of the two points. -/
theorem pairLow_frame (r : ℝˣ) : IsNormalFrame pairLowEmb ![(r : ℝ)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v / r], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton pairCat] at hu
    ext i
    fin_cases i
    simpa [r.ne_zero] using hu
  · rw [mfderiv_apply_of_subsingleton pairCat]
    simp [div_mul_cancel₀ _ r.ne_zero]

/-- `(± e₁, e₂)` is a normal frame of the two points in the plane. -/
theorem pairTop_frame (r : ℝˣ) :
    IsNormalFrame pairTopEmb ![((r : ℝ), (0 : ℝ)), (0, 1)] := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v.1 / r, v.2], 0, ?_⟩)
  · rw [mfderiv_apply_of_subsingleton pairCat] at hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
      smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
    ext i
    fin_cases i
    · simpa [r.ne_zero] using (congrArg Prod.fst hu).symm
    · exact (congrArg Prod.snd hu).symm
  · rw [mfderiv_apply_of_subsingleton pairCat]
    simp [Fin.sum_univ_two, div_mul_cancel₀ _ r.ne_zero]

/-- A coorientation of the two points in a vector space by a frame at each of them. -/
def pairCoorientation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : InteriorEmbedding pairCat (vecCat E)) {k : ℕ} (hk : e.codim = k)
    (w : Fin 2 → Fin k → E) (hw : ∀ i, IsNormalFrame e (w i)) : e.Coorientation where
  orientation i := (frameBasis e hk (w i) (hw i) i).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun j i => ⟨e.toFun i, w i (finCongr hk j)⟩,
    fun _ => continuous_of_discreteTopology, fun _ _ => rfl,
    fun i _ => ⟨_, frameBasis_apply e hk (w i) (hw i) i, rfl⟩⟩

end HaloedBordism.Elbow
