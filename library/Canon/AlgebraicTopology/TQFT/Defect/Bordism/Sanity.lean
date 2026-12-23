import Canon.AlgebraicTopology.TQFT.Defect.Bordism
import Canon.Geometry.Manifold.Bordism.Higher
import Canon.Geometry.Manifold.Bordism.OneDimensional.Oriented
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import Canon.Lemmas.Manifold.FlatCylinder
import Canon.Models.ProductInterval
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction

/-!
# Tests for the strata and the local models of defect bordisms

* `OrientedStratification.IsPreservedBy`: the identity preserves every stratification, the
  reflection of the line does not preserve its orientation.
* `OrientedStratification.stratum`: the stratum of a point is the connected component of the
  point among the points of its dimension. Strata are connected, maximal and partition the space;
  on the line with a point defect at the origin they are the origin and the two open half-lines.
* `OrientedStratification.IsStratified`: all the points of a stratum have one label, and every
  stratum is oriented. A plane whose points each have a label of their own, of dimension `0`, is not
  stratified.
* `OrientedStratification.IsCollarMap`: the half-line is collared at its end by the path that runs
  with speed one, and not by the path `t ↦ t ^ 2`, which leaves the end with speed zero.
* `OrientedStratification.prodReal`: the cylinder over a stratification. Its strata are the
  cylinders over the strata, of one dimension more, oriented by the orientation of the stratum
  followed by the positive direction of the real line.
* `StratifiedModel.snocZero`: the linear map `ℝⁿ → ℝⁿ⁺¹` that the cylinder `X × (-1, 1)` over a
  local model uses to carry the orientations of `X`: it appends a last coordinate `0`, so it is
  the inclusion of `ℝⁿ` as the hyperplane `yₙ = 0`, and it places `X` in the cylinder over `X` as
  the slice at the height `0`.
* `StratifiedClosedManifold`: the circle with a marked point. A point of either orientation carries
  a `0`-stratum of either sign, so a top stratum need not have the orientation of the manifold; a
  stratum without an orientation is no stratification.
* `StratifiedCobordism`: the cylinder `Y × [0, 1]` over a closed stratified manifold `Y`, for the
  circle with a marked point an annulus with a line from one end to the other. The strata of a
  bordism at its ends have the labels of the strata of the ends.
* `localNeighbourhoods`: in dimension one there are three local models, the interval and the
  intervals with a point of either sign.  In every dimension they are open.
* `OrientedStratification.SphereIso`: isomorphisms of stratified spheres. They form an equivalence
  relation; the signs and labels of the points of a `0`-sphere are kept; on the `2`-sphere the angles
  at which half-meridians meet in the poles play no part.
* `DefectLevel`: in every dimension each class of defect spheres has a representative, no sphere
  represents two classes, two spheres have the same class exactly when they are isomorphic, and no
  class has two duals. Of a negative point defect the two line labels
  are exchanged.
-/

namespace OrientedStratification

section Preserved

open Set Topology Manifold

variable {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The identity preserves every stratification. -/
theorem isPreservedBy_id (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M)
    (U : Set M) : s.IsPreservedBy I I s id U := by
  refine fun x _ => ⟨rfl, 1, one_pos, ?_⟩
  erw [mfderiv_id, one_smul]
  exact (AlgHom.congr_fun ExteriorAlgebra.map_id (s.orient x)).symm

/-- The reflection of the line does not preserve its orientation. -/
theorem not_isPreservedBy_neg :
    ¬ (⟨fun _ => ⟨1, ()⟩, fun _ => ExteriorAlgebra.ι ℝ 1⟩ :
      OrientedStratification (fun _ => Unit) ℝ ℝ).IsPreservedBy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        ⟨fun _ => ⟨1, ()⟩, fun _ => ExteriorAlgebra.ι ℝ 1⟩ (fun t => -t) univ := by
  intro h
  obtain ⟨-, c, hc, heq⟩ := h 0 (mem_univ _)
  erw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id] at heq
  simp only [ExteriorAlgebra.map_apply_ι, ← map_smul] at heq
  have h1 : (1 : ℝ) = -(c • (1 : ℝ)) := (ExteriorAlgebra.ι_inj ℝ _ _).1 heq
  rw [smul_eq_mul] at h1
  linarith

end Preserved

section Stratum

open Set

variable {L : ℕ → Type*} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (s : OrientedStratification L E M)

/-- Every point lies in its own stratum. -/
theorem mem_stratum_self (x : M) : x ∈ s.stratum x :=
  mem_connectedComponentIn rfl

/-- The points of the stratum of `x` have labels of the dimension of the label of `x`. -/
theorem stratum_subset (x : M) : s.stratum x ⊆ {y | (s.label y).1 = (s.label x).1} :=
  connectedComponentIn_subset _ _

/-- Strata are connected. -/
theorem isConnected_stratum (x : M) : IsConnected (s.stratum x) :=
  isConnected_connectedComponentIn_iff.2 rfl

/-- Strata are maximal: a connected set of points of one dimension lies in the stratum of each
of its points. -/
theorem subset_stratum {S : Set M} {x : M} (hS : IsPreconnected S) (hx : x ∈ S)
    (h : ∀ y ∈ S, (s.label y).1 = (s.label x).1) : S ⊆ s.stratum x :=
  hS.subset_connectedComponentIn hx h

/-- The stratum of a point of the stratum of `x` is the stratum of `x`: the strata partition the
space. -/
theorem stratum_eq_of_mem {x y : M} (h : y ∈ s.stratum x) : s.stratum y = s.stratum x := by
  have hy : (s.label y).1 = (s.label x).1 := s.stratum_subset x h
  unfold stratum
  rw [hy]
  exact (connectedComponentIn_eq h).symm

/-- The line with a point defect at the origin: the origin has dimension `0` and is positively
oriented, every other point has dimension `1` and is oriented by the positive direction. -/
noncomputable def pointDefectLine : OrientedStratification (fun _ => Unit) ℝ ℝ :=
  ⟨fun x => if x = 0 then ⟨0, ()⟩ else ⟨1, ()⟩, fun x => if x = 0 then 1 else ExteriorAlgebra.ι ℝ 1⟩

/-- On the line with a point defect, the points of the dimension of `x ≠ 0` are the non-zero
ones. -/
theorem pointDefectLine_label_fst_eq_iff {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (pointDefectLine.label y).1 = (pointDefectLine.label x).1 ↔ y ≠ 0 := by
  by_cases hy : y = 0 <;> simp [pointDefectLine, hx, hy]

/-- The origin is a stratum of the line with a point defect. -/
theorem stratum_pointDefectLine_zero : pointDefectLine.stratum 0 = {0} := by
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (mem_stratum_self _ _))
  have h : (pointDefectLine.label y).1 = (pointDefectLine.label 0).1 := stratum_subset _ _ hy
  by_contra hy0
  simp [pointDefectLine, show y ≠ 0 from hy0] at h

/-- The positive half-line is a stratum of the line with a point defect: the stratum of a point
`x > 0` stops at the defect. -/
theorem stratum_pointDefectLine_of_pos {x : ℝ} (hx : 0 < x) :
    pointDefectLine.stratum x = Ioi 0 := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · by_contra hy0
    have h0 : (0 : ℝ) ∈ pointDefectLine.stratum x :=
      (isConnected_stratum _ x).isPreconnected.Icc_subset hy (mem_stratum_self _ x)
        ⟨not_lt.1 hy0, hx.le⟩
    exact (pointDefectLine_label_fst_eq_iff hx.ne' 0).1 (stratum_subset _ _ h0) rfl
  · exact subset_stratum _ isPreconnected_Ioi hx
      fun y hy => (pointDefectLine_label_fst_eq_iff hx.ne' y).2 (ne_of_gt hy)

/-- The negative half-line is another stratum of the line with a point defect, of the same
dimension as the positive half-line. -/
theorem stratum_pointDefectLine_of_neg {x : ℝ} (hx : x < 0) :
    pointDefectLine.stratum x = Iio 0 := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · by_contra hy0
    have h0 : (0 : ℝ) ∈ pointDefectLine.stratum x :=
      (isConnected_stratum _ x).isPreconnected.Icc_subset (mem_stratum_self _ x) hy
        ⟨hx.le, not_lt.1 hy0⟩
    exact (pointDefectLine_label_fst_eq_iff hx.ne 0).1 (stratum_subset _ _ h0) rfl
  · exact subset_stratum _ isPreconnected_Iio hx
      fun y hy => (pointDefectLine_label_fst_eq_iff hx.ne y).2 (ne_of_lt hy)

end Stratum

section Label

open Set Topology Manifold

variable {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- On a stratified manifold without boundary all the points of a stratum have the same label. -/
theorem label_eq_of_mem_stratum [BoundarylessManifold I M] {s : OrientedStratification L E M}
    (h : s.IsStratified I) {x y : M} (hy : y ∈ s.stratum x) : s.label y = s.label x := by
  let _ : TopologicalSpace (Σ j, L j) := ⊥
  have : DiscreteTopology (Σ j, L j) := ⟨rfl⟩
  refine isPreconnected_connectedComponentIn.constant (f := s.label) (fun z hz => ?_) hy
    (mem_connectedComponentIn rfl)
  obtain ⟨X, ⟨ε, rfl⟩, φ, -, -, -, hφ, -, -, hpres⟩ :=
    h.2.2.2 z (I.interior_eq_univ (M := M) ▸ mem_univ z)
  have hsub := connectedComponentIn_subset {y | (s.label y).1 = (s.label x).1} x
  refine (continuousWithinAt_const (b := s.label z)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_mono z (fun w hw => (hsub hw).trans (hsub hz).symm) hφ]
  rintro _ ⟨v, hv, rfl⟩
  exact (hpres v hv).1

/-- The product of the standard basis vectors of `ℝʲ` is not zero in the exterior algebra: its
determinant is `1`. -/
theorem ιMulti_single_ne_zero (j : ℕ) :
    ExteriorAlgebra.ιMulti ℝ j (fun i : Fin j => Pi.single (M := fun _ => ℝ) i 1) ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (ExteriorAlgebra.liftAlternating (R := ℝ) (M := Fin j → ℝ) (N := ℝ)
    fun i => if hi : i = j then hi ▸ Matrix.detRowAlternating else 0) h
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, map_zero, dif_pos rfl] at h1
  have h2 : Matrix.det (fun i k : Fin j => Pi.single (M := fun _ => ℝ) i 1 k) = 0 := h1
  have h3 : (fun i k => Pi.single (M := fun _ => ℝ) i 1 k) = (1 : Matrix (Fin j) (Fin j) ℝ) :=
    Matrix.ext fun i k => by rw [Matrix.one_apply, Pi.single_apply]; simp [eq_comm]
  rw [h3, Matrix.det_one] at h2
  exact one_ne_zero h2

/-- Every stratum of a stratified manifold is oriented: the orientation does not vanish at any
interior point. -/
theorem orient_ne_zero {s : OrientedStratification L E M} (h : s.IsStratified I) {x : M}
    (hx : x ∈ I.interior M) : s.orient x ≠ 0 := by
  obtain ⟨X, ⟨ε, rfl⟩, φ, -, -, -, hφ, -, hinj, hpres⟩ := h.2.2.2 x hx
  obtain ⟨v, -, hv⟩ := mem_of_mem_nhdsWithin
    (show x ∈ {y | (s.label y).1 = (s.label x).1} from rfl) hφ
  obtain ⟨-, c, hc, heq⟩ := hpres v (mem_univ v)
  intro h0
  rw [hv, h0] at heq
  have h1 := (smul_eq_zero.1 heq.symm).resolve_left hc.ne'
  have h2 := ExteriorAlgebra.map_injective_field (LinearMap.ker_eq_bot.2 (hinj v (mem_univ v)))
    (h1.trans (map_zero _).symm)
  refine ιMulti_single_ne_zero (s.label x).1 ((smul_eq_zero.1 h2).resolve_left ?_)
  exact_mod_cast ε.ne_zero

/-- The plane whose points each carry a label of their own, of dimension `0`, is not stratified:
the plane would be a single stratum, of dimension `0` and with more than one label. -/
theorem not_isStratified_of_own_labels :
    ¬ (⟨fun x => ⟨0, x⟩, fun _ => 1⟩ : OrientedStratification (fun _ => EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).IsStratified (𝓡 2) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have h1 := label_eq_of_mem_stratum h (x := 0) (y := x)
    (isPreconnected_univ.subset_connectedComponentIn (mem_univ _) (fun _ _ => rfl) (mem_univ _))
  exact hx (eq_of_heq (Sigma.mk.inj h1).2)

end Label

section ProdReal

open Set

variable {L : ℕ → Type*} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : OrientedStratification (fun j => L (j + 1)) E M)

/-- The strata of the cylinder have one dimension more: the label of `(x, t)` has the dimension
of the label of `x`, plus one. -/
theorem prodReal_label_fst (x : M) (t : ℝ) :
    (s.prodReal.label (x, t)).1 = (s.label x).1 + 1 :=
  rfl

/-- The cylinder over a positively oriented point `x` is the line `{x} × ℝ` with the
orientation of the positive direction `(0, 1)` of `ℝ`. -/
theorem prodReal_orient_of_orient_eq_one {x : M} (h : s.orient x = 1) (t : ℝ) :
    s.prodReal.orient (x, t) = ExteriorAlgebra.ι ℝ ((0 : E), (1 : ℝ)) := by
  simp [prodReal, h]

/-- The cylinder over a stratum oriented by the vector `v` is oriented by `(v, 0) ∧ (0, 1)`:
the direction of the stratum first, the positive direction of `ℝ` last. -/
theorem prodReal_orient_of_orient_eq_ι {x : M} {v : E} (h : s.orient x = ExteriorAlgebra.ι ℝ v)
    (t : ℝ) : s.prodReal.orient (x, t) =
      ExteriorAlgebra.ι ℝ (v, (0 : ℝ)) * ExteriorAlgebra.ι ℝ ((0 : E), (1 : ℝ)) := by
  simp [prodReal, h]

/-- The strata of the product with a connected space are the products with it, if the dimensions of
the labels are those of the first factor plus one. -/
theorem stratum_prod {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] [PreconnectedSpace T]
    {L₁ L₂ : ℕ → Type*} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {s₁ : OrientedStratification L₁ E₁ M} {s₂ : OrientedStratification L₂ E₂ (M × T)}
    (h : ∀ x, (s₂.label x).1 = (s₁.label x.1).1 + 1) (x : M × T) :
    s₂.stratum x = s₁.stratum x.1 ×ˢ univ := by
  have hset : {y : M × T | (s₂.label y).1 = (s₂.label x).1} =
      {z | (s₁.label z).1 = (s₁.label x.1).1} ×ˢ univ := by
    ext y
    simp [h]
  unfold stratum
  rw [hset]
  refine Subset.antisymm (fun y hy => ⟨?_, mem_univ _⟩) ?_
  · have hx : x ∈ {z | (s₁.label z).1 = (s₁.label x.1).1} ×ˢ (univ : Set T) := ⟨rfl, mem_univ _⟩
    refine (isPreconnected_connectedComponentIn.image Prod.fst
      continuous_fst.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (connectedComponentIn_subset _ _ hz).1
  · exact (isPreconnected_connectedComponentIn.prod
      isPreconnected_univ).subset_connectedComponentIn
        ⟨mem_connectedComponentIn rfl, mem_univ _⟩
          (prod_mono_left (connectedComponentIn_subset _ _))

/-- The strata of the cylinder are the cylinders over the strata. -/
theorem stratum_prodReal [TopologicalSpace M] (x : M) (t : ℝ) :
    s.prodReal.stratum (x, t) = s.stratum x ×ˢ univ :=
  stratum_prod (fun _ => rfl) (x, t)

/-- The cylinder over a negatively oriented point `x` is the line `{x} × ℝ` with the orientation
of the negative direction of `ℝ`: the sign of the point is kept. -/
theorem prodReal_orient_of_orient_eq_neg_one {x : M} (h : s.orient x = -1) (t : ℝ) :
    s.prodReal.orient (x, t) = -ExteriorAlgebra.ι ℝ ((0 : E), (1 : ℝ)) := by
  simp [prodReal, h]

/-- The cylinders over a positively and over a negatively oriented point are oriented
differently. -/
theorem prodReal_orient_ne_of_orient_eq_neg_one {x y : M} (hx : s.orient x = 1)
    (hy : s.orient y = -1) (t u : ℝ) : s.prodReal.orient (x, t) ≠ s.prodReal.orient (y, u) := by
  rw [prodReal_orient_of_orient_eq_one s hx, prodReal_orient_of_orient_eq_neg_one s hy,
    ← map_neg]
  intro h
  have h1 := congrArg Prod.snd ((ExteriorAlgebra.ι_inj ℝ _ _).1 h)
  norm_num at h1

end ProdReal

section Collar

open Set Topology Manifold
open scoped Manifold ContDiff

/-- The space `ℝ⁰`, a single point. -/
abbrev E₀ : Type := EuclideanSpace ℝ (Fin 0)

/-- The space `ℝ¹`. -/
abbrev E₁ : Type := EuclideanSpace ℝ (Fin 1)

/-- The model of the half-line `[0, ∞)`, a manifold with boundary of dimension `0 + 1`. -/
noncomputable abbrev J : ModelWithCorners ℝ (E₀ × E₁) (ModelProd E₀ (EuclideanHalfSpace 1)) :=
  (𝓡 0).prod (𝓡∂ 1)

/-- The half-line `[0, ∞)` near its end: one stratum, of dimension `1`, oriented away from the
end. -/
noncomputable def halfLine : OrientedStratification (fun _ => Unit) (E₀ × E₁)
    (ModelProd E₀ (EuclideanHalfSpace 1)) :=
  ⟨fun _ => ⟨1, ()⟩, fun _ => ExteriorAlgebra.ι ℝ (0, EuclideanSpace.single 0 1)⟩

/-- The end of the half-line: a positive point. -/
noncomputable def halfLineEnd : OrientedStratification (fun _ => Unit) E₀ E₀ :=
  ⟨fun _ => ⟨0, ()⟩, fun _ => 1⟩

/-- The path in the half-line that is at `g t` at the time `t`, when `0 ≤ g t`. -/
noncomputable def halfLinePath (g : ℝ → ℝ) (p : E₀ × ℝ) :
    ModelProd E₀ (EuclideanHalfSpace 1) :=
  J.symm (p.1, g p.2 • EuclideanSpace.single 0 1)

/-- The points at a distance `a ≥ 0` from the end lie on the half-line. -/
theorem mem_range_halfLine {a : ℝ} (ha : 0 ≤ a) (y : E₀) :
    (y, a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈ range J :=
  ⟨(y, ⟨a • EuclideanSpace.single 0 1, by simpa using ha⟩), rfl⟩

/-- For `σ = 1` the times of a collar of length `ε` run from `0` on, up to `ε`. -/
theorem collarStrip_one (Y : Type*) (ε : ℝ) : collarStrip Y 1 ε = univ ×ˢ Ico 0 ε := by
  simp [collarStrip, Ico]

/-- The derivative of a path in the half-line, one-sided at the time `0`. -/
theorem mfderivWithin_halfLinePath {g : ℝ → ℝ} {ε g' : ℝ} (hg : ∀ t ∈ Ico 0 ε, 0 ≤ g t)
    {x : E₀ × ℝ} (hx : x ∈ collarStrip E₀ 1 ε) (hd : HasDerivAt g g' x.2) :
    mfderivWithin ((𝓡 0).prod 𝓘(ℝ, ℝ)) J (halfLinePath g) (collarStrip E₀ 1 ε) x =
      (ContinuousLinearMap.fst ℝ E₀ ℝ).prod
        ((ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (g' • EuclideanSpace.single 0 1)) := by
  have hmaps : MapsTo (fun p : E₀ × ℝ => (p.1, g p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (collarStrip E₀ 1 ε) (range J) := fun p hp => by
    rw [collarStrip_one] at hp
    exact mem_range_halfLine (hg _ hp.2) _
  have hG : HasFDerivAt
      (fun p : E₀ × ℝ => (p.1, g p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      ((ContinuousLinearMap.fst ℝ E₀ ℝ).prod
        ((ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (g' • EuclideanSpace.single 0 1))) x := by
    refine hasFDerivAt_fst.prodMk ?_
    have h : HasFDerivAt
        (fun p : E₀ × ℝ => g p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) _ x :=
      (HasDerivAt.smul_const hd _).hasFDerivAt.comp x hasFDerivAt_snd
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hu : UniqueMDiffWithinAt ((𝓡 0).prod 𝓘(ℝ, ℝ)) (collarStrip E₀ 1 ε) x := by
    rw [collarStrip_one] at hx ⊢
    exact uniqueMDiffOn_univ.prod (uniqueDiffOn_Ico 0 ε).uniqueMDiffOn x hx
  have h1 : HasMFDerivWithinAt ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E₀ × E₁)
      (fun p : E₀ × ℝ => (p.1, g p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (collarStrip E₀ 1 ε) x ((ContinuousLinearMap.fst ℝ E₀ ℝ).prod
        ((ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (g' • EuclideanSpace.single 0 1))) := by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hG.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := J.hasMFDerivWithinAt_symm (hmaps hx)
  have h3 := HasMFDerivWithinAt.comp (I' := 𝓘(ℝ, E₀ × E₁)) (u := range J)
    (g := J.symm) x h2 h1 hmaps
  exact HasMFDerivWithinAt.mfderivWithin h3 hu

/-- The coordinate of the path at the time `t` is `g t`. -/
theorem coe_halfLinePath {g : ℝ → ℝ} {p : E₀ × ℝ} (h : 0 ≤ g p.2) :
    J (halfLinePath g p) = (p.1, g p.2 • EuclideanSpace.single 0 1) :=
  J.right_inv (mem_range_halfLine h _)

/-- A smooth function gives a smooth path in the half-line. -/
theorem contMDiffOn_halfLinePath {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {ε : ℝ}
    (h : ∀ t ∈ Ico 0 ε, 0 ≤ g t) :
    ContMDiffOn ((𝓡 0).prod 𝓘(ℝ, ℝ)) J ∞ (halfLinePath g) (collarStrip E₀ 1 ε) := by
  have h1 : ContMDiff ((𝓡 0).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E₀ × E₁) ∞
      fun p : E₀ × ℝ => (p.1, g p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    exact contMDiff_fst.prodMk_space ((hg.smul contDiff_const).contMDiff.comp contMDiff_snd)
  refine J.contMDiffOn_symm.comp h1.contMDiffOn fun x hx => ?_
  rw [collarStrip_one] at hx
  exact mem_range_halfLine (h _ hx.2) x.1

/-- The half-line is collared at its end by the path that is at the distance `t` from the end at
the time `t`. -/
theorem isCollarMap_halfLinePath_id :
    halfLine.IsCollarMap halfLineEnd (fun y => halfLinePath id (y, 0)) 1 (halfLinePath id) := by
  have hpos : ∀ x ∈ collarStrip E₀ 1 1, 0 ≤ id x.2 := fun x hx => by
    rw [collarStrip_one] at hx
    exact hx.2.1
  refine ⟨1, one_pos, contMDiffOn_halfLinePath contDiff_id fun _ h => h.1,
    fun p hp q hq h => ?_, ?_, fun _ => rfl, fun x hx => ?_⟩
  · have h' := congrArg J h
    rw [coe_halfLinePath (hpos p hp), coe_halfLinePath (hpos q hq)] at h'
    have h1 : p.2 = q.2 := by simpa using congrArg (fun v : E₀ × E₁ => v.2 0) h'
    exact Prod.ext (Subsingleton.elim _ _) h1
  · have hr : range (fun y : E₀ => halfLinePath id (y, 0)) = {halfLinePath id (0, 0)} :=
      Set.ext fun q => ⟨fun ⟨y, hy⟩ => by rw [← hy, Subsingleton.elim y 0]; rfl,
        fun hq => ⟨0, hq.symm⟩⟩
    have hc : Continuous fun q : ModelProd E₀ (EuclideanHalfSpace 1) => (J q).2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_snd.comp J.continuous)
    have h0 : (J (halfLinePath id (0, 0))).2 0 < 1 := by
      rw [coe_halfLinePath le_rfl]
      simp
    rw [hr, nhdsSet_singleton]
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with q hq
    have hq0 : 0 ≤ (J q).2 0 := q.2.2
    refine ⟨(q.1, (J q).2 0), ?_, J.injective ?_⟩
    · rw [collarStrip_one]
      exact ⟨mem_univ _, hq0, hq⟩
    · rw [coe_halfLinePath hq0]
      refine Prod.ext rfl (PiLp.ext fun i => ?_)
      rw [Subsingleton.elim i 0]
      simp
  · have hd := mfderivWithin_halfLinePath (g := id) (fun t ht => ht.1) hx (hasDerivAt_id x.2)
    refine ⟨?_, rfl, 1, one_pos, ?_⟩
    · rw [hd]
      intro v w hvw
      have h1 : v.2 • (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        w.2 • (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := congrArg Prod.snd hvw
      exact Prod.ext (Subsingleton.elim (α := E₀) _ _) (by simpa using congrArg (· 0) h1)
    · erw [hd]
      simp [halfLine, halfLineEnd, prodReal]

/-- The path that is at the distance `t ^ 2` from the end at the time `t` is no collar: it is smooth
and injective and fills the half-line, but it leaves the end with speed zero. -/
theorem not_isCollarMap_halfLinePath_sq :
    ¬ halfLine.IsCollarMap halfLineEnd (fun y => halfLinePath id (y, 0)) 1
      (halfLinePath fun t => t ^ 2) := by
  rintro ⟨ε, hε, -, -, -, -, h⟩
  have h0 : ((0 : E₀), (0 : ℝ)) ∈ collarStrip E₀ 1 ε := by
    rw [collarStrip_one]
    exact ⟨mem_univ _, le_rfl, hε⟩
  have hd := mfderivWithin_halfLinePath (g := fun t => t ^ 2) (g' := 0) (fun t _ => sq_nonneg t) h0
    (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  have hi := (h _ h0).1
  rw [hd] at hi
  have h1 : (1 : ℝ) • (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
    (0 : ℝ) • (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by simp
  have h2 := hi (a₁ := ((0 : E₀), (1 : ℝ))) (a₂ := 0) (Prod.ext rfl h1)
  exact one_ne_zero (congrArg Prod.snd h2)

end Collar

section Cylinder

universe u v

open Set Topology Manifold
open scoped Manifold ContDiff

variable {L : ℕ → Type*} {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]

attribute [local instance] BordismConstruction.cyl_fact

/-- The positive direction of the interval at the height `u`, read in the chart at `u`. -/
noncomputable def up (u : Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) :=
  (1 : TangentSpace (𝓡∂ 1) u)

/-- The positive direction of the interval is not zero. -/
theorem up_ne_zero (u : Icc (0 : ℝ) 1) : up u ≠ 0 := by
  intro h
  have h1 := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) u) h
  erw [mfderiv_subtypeVal_Icc_one, map_zero] at h1
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h1

/-- The derivative of the projection of the line onto the interval. -/
theorem hasMFDerivWithinAt_projIcc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (up (projIcc 0 1 zero_le_one t))) := by
  have h := ((contMDiffOn_projIcc (x := 0) (y := 1) (n := 1)) t ht).mdifferentiableWithinAt
    one_ne_zero |>.hasMFDerivWithinAt
  have hD (D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (r : ℝ) : D r = r • D 1 := by
    rw [← D.map_smul, smul_eq_mul, mul_one]
  exact h.congr_mfderiv (ContinuousLinearMap.ext fun r =>
    (hD (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t) _).trans
        (congrArg (fun w : EuclideanSpace ℝ (Fin 1) => (show ℝ from r) • w)
          (mfderivWithin_projIcc_one ht)))

/-- The cylinder `Y × [0, 1]` over a stratified manifold: the strata are the products of the strata
of `Y` with the interval, with the positive direction of the interval last in the orientation. -/
noncomputable def prodIcc
    (s : OrientedStratification (fun j => L (j + 1)) (EuclideanSpace ℝ (Fin n)) Y) :
    OrientedStratification L (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (Y × Icc (0 : ℝ) 1) where
  label p := ⟨(s.label p.1).1 + 1, (s.label p.1).2⟩
  orient p := ExteriorAlgebra.map (LinearMap.inl ℝ _ (EuclideanSpace ℝ (Fin 1))) (s.orient p.1) *
    ExteriorAlgebra.ι ℝ (0, up p.2)

/-- The point of the cylinder over `y` at the height `a + t`. -/
noncomputable def slide (a : ℝ) (p : Y × ℝ) : Y × Icc (0 : ℝ) 1 :=
  (p.1, projIcc 0 1 zero_le_one (a + p.2))

/-- The derivative of the motion along the cylinder: the direction of the line goes to the positive
direction of the interval. -/
theorem hasMFDerivWithinAt_slide {a : ℝ} {S : Set ℝ} (hS : ∀ t ∈ S, a + t ∈ Icc (0 : ℝ) 1)
    {x : Y × ℝ} (hx : x.2 ∈ S) :
    HasMFDerivWithinAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡∂ 1)) (slide a) (univ ×ˢ S) x
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight
          (up (slide a x).2))) := by
  have h1 : HasMFDerivWithinAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : Y × ℝ => a + p.2)
      (univ ×ˢ S) x (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x.2).const_add a
    exact (h.hasMFDerivAt.comp x (hasMFDerivAt_snd x)).hasMFDerivWithinAt
  exact (hasMFDerivAt_fst x).hasMFDerivWithinAt.prodMk
    (HasMFDerivWithinAt.comp (u := Icc 0 1) x (hasMFDerivWithinAt_projIcc (hS _ hx)) h1
      fun p hp => hS _ hp.2)

/-- The motion along the cylinder from one of its ends is a collar of that end. -/
theorem isCollarMap_slide
    (s : OrientedStratification (fun j => L (j + 1)) (EuclideanSpace ℝ (Fin n)) Y) {a σ : ℝ}
    (hσ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (u - a))
    (hS : ∀ t ∈ {t | 0 ≤ σ * t ∧ σ * t < 1}, a + t ∈ Icc (0 : ℝ) 1)
    (hu : UniqueDiffOn ℝ {t | 0 ≤ σ * t ∧ σ * t < 1}) :
    s.prodIcc.IsCollarMap s (fun y => slide a (y, 0)) σ (slide a) := by
  refine ⟨1, one_pos, ?_, ?_, ?_, fun _ => rfl, fun x hx => ?_⟩
  · have h1 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : Y × ℝ => a + p.2 :=
      (contDiff_const.add contDiff_id).contMDiff.comp contMDiff_snd
    exact contMDiff_fst.contMDiffOn.prodMk
      (contMDiffOn_projIcc.comp h1.contMDiffOn fun p hp => hS _ hp.2)
  · intro p hp q hq h
    have h1 := congrArg (fun z : Y × Icc (0 : ℝ) 1 => (z.2 : ℝ)) h
    simp only [slide, projIcc_of_mem _ (hS _ hp.2), projIcc_of_mem _ (hS _ hq.2)] at h1
    exact Prod.ext (congrArg (fun z : Y × Icc (0 : ℝ) 1 => z.1) h) (add_left_cancel h1)
  · have ho : IsOpen {p : Y × Icc (0 : ℝ) 1 | σ * ((p.2 : ℝ) - a) < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine Filter.mem_of_superset (ho.mem_nhdsSet.2 ?_) fun p hp => ?_
    · rintro _ ⟨y, rfl⟩
      have h0 : a ∈ Icc (0 : ℝ) 1 := by simpa using hS 0 (by simp)
      simp [slide, projIcc_of_mem _ h0]
    · refine ⟨(p.1, p.2 - a), ⟨mem_univ _, hσ _ p.2.2, hp⟩, ?_⟩
      simp [slide]
  · have hd := (hasMFDerivWithinAt_slide (n := n) hS hx.2).mfderivWithin
      (uniqueMDiffOn_univ.prod hu.uniqueMDiffOn x hx)
    refine ⟨?_, rfl, 1, one_pos, ?_⟩
    · erw [hd]
      intro v w hvw
      refine Prod.ext (congrArg (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => z.1)
        hvw) (smul_left_injective ℝ (up_ne_zero _)
          (congrArg (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => z.2) hvw))
    · erw [hd]
      rw [one_smul]
      simp only [prodIcc, prodReal, map_mul, ExteriorAlgebra.map_apply_ι]
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      refine congrArg₂ (· * ·) (congrArg (fun A => ExteriorAlgebra.map A (s.orient x.1))
        (LinearMap.ext fun v => Prod.ext rfl ?_)) (congrArg _ (Prod.ext rfl ?_))
      · exact (zero_smul ℝ _).symm
      · exact (one_smul ℝ _).symm


/-- A product of vectors is the product of all but the last one with the last one. -/
theorem ιMulti_succ_last {V : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ} (w : Fin (j + 1) → V) :
    ExteriorAlgebra.ιMulti ℝ (j + 1) w = ExteriorAlgebra.ιMulti ℝ j (fun i => w i.castSucc) *
      ExteriorAlgebra.ι ℝ (w (Fin.last j)) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ',
    List.concat_eq_append, List.prod_append, List.prod_singleton]

/-- The image of the standard orientation of `ℝʲ⁺¹` under a linear map `A` that extends a map `D` of
`ℝʲ` by a multiple of a vector `u`: the image of the orientation of `ℝʲ` first, `u` last. -/
theorem map_inl_mul_ι_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {j : ℕ} {A : (Fin (j + 1) → ℝ) →ₗ[ℝ] V × W} {D : (Fin j → ℝ) →ₗ[ℝ] V} {c k ε : ℝ} {u : W}
    {o : ExteriorAlgebra ℝ V} (hk : k ≠ 0)
    (ho : o = c • ExteriorAlgebra.map D (ε • ExteriorAlgebra.ιMulti ℝ j fun i => Pi.single i 1))
    (hA : ∀ w, A w = (D (Fin.init w), w (Fin.last j) • k • u)) :
    ExteriorAlgebra.map (LinearMap.inl ℝ V W) o * ExteriorAlgebra.ι ℝ (0, u) = (c / k) •
      ExteriorAlgebra.map A (ε • ExteriorAlgebra.ιMulti ℝ (j + 1) fun i => Pi.single i 1) := by
  have h1 (i : Fin j) : A (Pi.single i.castSucc 1) = LinearMap.inl ℝ V W (D (Pi.single i 1)) := by
    rw [hA, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_smul]
    refine Prod.ext (congrArg D (funext fun i' => ?_)) rfl
    simp [Fin.init, Pi.single_apply]
  have h2 : A (Pi.single (Fin.last j) 1) = k • ((0 : V), u) := by
    have h0 : Fin.init (α := fun _ => ℝ) (Pi.single (Fin.last j) (1 : ℝ)) = 0 :=
      funext fun i => Pi.single_eq_of_ne (Fin.castSucc_ne_last i) _
    rw [hA, Pi.single_eq_same, one_smul, h0, map_zero, Prod.smul_mk, smul_zero]
  rw [ho]
  simp only [map_smul, ExteriorAlgebra.map_apply_ιMulti]
  rw [ιMulti_succ_last]
  simp only [Function.comp_def, h1, h2, map_smul, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  field_simp

/-- The derivative of the embedding of the line onto the open interval: its speed is positive. -/
theorem hasMFDerivAt_sigmoid (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) unitInterval.sigmoid t ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((Real.sigmoid t * (1 - Real.sigmoid t)) • up (unitInterval.sigmoid t))) := by
  have hmem (r : ℝ) : Real.sigmoid r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sigmoid_nonneg r, Real.sigmoid_le_one r⟩
  have he : unitInterval.sigmoid = projIcc 0 1 zero_le_one ∘ Real.sigmoid :=
    funext fun r => (projIcc_of_mem _ (hmem r)).symm
  have h1 := HasMFDerivWithinAt.comp (u := Icc 0 1) t (hasMFDerivWithinAt_projIcc (hmem t))
    (Real.hasDerivAt_sigmoid t).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := univ)
      fun r _ => hmem r
  rw [← he] at h1
  refine (hasMFDerivWithinAt_univ.1 h1).congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
  change ((show ℝ from r) * _) • up (projIcc 0 1 zero_le_one (Real.sigmoid t)) =
    (show ℝ from r) • _ • up (unitInterval.sigmoid t)
  rw [projIcc_of_mem _ (hmem t), mul_smul]
  rfl

/-- The interior points of the cylinder are those at the heights between `0` and `1`. -/
theorem mem_Ioo_of_mem_interior {p : Y × Icc (0 : ℝ) 1}
    (hp : p ∈ ((𝓡 n).prod (𝓡∂ 1)).interior (Y × Icc (0 : ℝ) 1)) :
    p.2 ∈ Ioo (0 : Icc (0 : ℝ) 1) 1 := by
  rw [ModelWithCorners.interior_prod] at hp
  have h : p.2 ∉ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun hb =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 1)).le_bot ⟨hp.2, hb⟩
  rw [boundary_Icc] at h
  exact ⟨bot_lt_iff_ne_bot.2 fun h' => h (Or.inl h'), lt_top_iff_ne_top.2 fun h' => h (Or.inr h')⟩

/-- A space `ℝʲ⁺¹` is the product of `ℝʲ` with the last coordinate. -/
def initLast (j : ℕ) : (Fin (j + 1) → ℝ) ≃ₜ (Fin j → ℝ) × ℝ where
  toFun v := (Fin.init v, v (Fin.last j))
  invFun p := Fin.snoc p.1 p.2
  left_inv v := Fin.snoc_init_self v
  right_inv p := by simp
  continuous_toFun := continuous_id.finInit.prodMk (continuous_apply _)
  continuous_invFun := Continuous.finSnoc (A := fun _ => ℝ) continuous_fst continuous_snd

/-- The projection of `ℝʲ⁺¹` to the first `j` coordinates. -/
noncomputable def initL (j : ℕ) : (Fin (j + 1) → ℝ) →L[ℝ] (Fin j → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

/-- The projection of `ℝʲ⁺¹` to the last coordinate. -/
noncomputable def lastL (j : ℕ) : (Fin (j + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 1) => ℝ) (Fin.last j)

/-- The extension of a map `φ : ℝʲ → Y` to a map `ℝʲ⁺¹ → Y × [0, 1]`, in which the last coordinate
runs through the open interval. -/
noncomputable def thicken {j : ℕ} (φ : (Fin j → ℝ) → Y) (v : Fin (j + 1) → ℝ) : Y × Icc (0 : ℝ) 1 :=
  (φ (Fin.init v), unitInterval.sigmoid (v (Fin.last j)))

/-- The derivative of the extension is the derivative of the map, with a positive multiple of the
direction of the interval in the last place. -/
theorem hasMFDerivAt_thicken {j : ℕ} {φ : (Fin j → ℝ) → Y} {v : Fin (j + 1) → ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, Fin j → ℝ) (𝓡 n) φ (Fin.init v)) :
    HasMFDerivAt 𝓘(ℝ, Fin (j + 1) → ℝ) ((𝓡 n).prod (𝓡∂ 1)) (thicken φ) v
      (((show (Fin j → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, Fin j → ℝ) (𝓡 n) φ (Fin.init v)).comp (initL j)).prod
          ((lastL j).smulRight ((Real.sigmoid (v (Fin.last j)) *
            (1 - Real.sigmoid (v (Fin.last j)))) • up (unitInterval.sigmoid (v (Fin.last j)))))) :=
  (h.hasMFDerivAt.comp v (initL j).hasFDerivAt.hasMFDerivAt).prodMk
    ((hasMFDerivAt_sigmoid _).comp v (lastL j).hasFDerivAt.hasMFDerivAt)

/-- The cylinder over a stratified closed manifold is stratified. -/
theorem isStratified_prodIcc [BoundarylessManifold (𝓡 n) Y]
    {s : OrientedStratification (fun j => L (j + 1)) (EuclideanSpace ℝ (Fin n)) Y}
    (h : s.IsStratified (𝓡 n)) : s.prodIcc.IsStratified ((𝓡 n).prod (𝓡∂ 1)) := by
  have hst : ∀ p, s.prodIcc.stratum p = s.stratum p.1 ×ˢ univ := stratum_prod fun _ => rfl
  refine ⟨fun j => ?_, fun j => ?_, fun p q hpq => ?_, fun p hp => ?_⟩
  · cases j with
    | zero =>
      convert isClosed_empty (X := Y × Icc (0 : ℝ) 1)
      exact eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_zero _ hp
    | succ k =>
      convert (h.1 k).preimage (continuous_fst (X := Y) (Y := Icc (0 : ℝ) 1)) using 1
      ext p
      exact Nat.succ_le_succ_iff
  · refine ((h.2.1 (j - 1)).image (· ×ˢ (univ : Set (Icc (0 : ℝ) 1)))).subset ?_
    rintro _ ⟨p, rfl, rfl⟩
    exact ⟨_, ⟨p.1, rfl, rfl⟩, (hst p).symm⟩
  · rw [hst, hst, closure_prod_eq, closure_univ] at *
    obtain ⟨z, hz, hz'⟩ := hpq
    exact prod_mono_left (h.2.2.1 _ _ ⟨z.1, hz.1, hz'.1⟩)
  · obtain ⟨X, ⟨ε, rfl⟩, φ, hmaps, hinj, hemb, hnhds, hsm, hder, hpres⟩ :=
      h.2.2.2 p.1 ((𝓡 n).interior_eq_univ (M := Y) ▸ mem_univ p.1)
    have hφ : IsEmbedding φ := by
      have := hemb.comp (Homeomorph.Set.univ (Fin (s.label p.1).1 → ℝ)).symm.isEmbedding
      exact this
    have hd (v : Fin ((s.label p.1).1 + 1) → ℝ) := hasMFDerivAt_thicken (v := v)
      ((contMDiffOn_univ.1 hsm (Fin.init v)).mdifferentiableAt (by simp))
    have he : IsEmbedding (thicken φ) :=
      (hφ.prodMap isEmbedding_sigmoid).comp (initLast (s.label p.1).1).isEmbedding
    have hpos (t : ℝ) : 0 < Real.sigmoid t * (1 - Real.sigmoid t) :=
      mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
    refine ⟨_, ⟨ε, rfl⟩, thicken φ, fun v _ => congrArg (· + 1) (hmaps (mem_univ (Fin.init v))),
      he.injective.injOn, he.comp IsEmbedding.subtypeVal, ?_, ?_, fun v _ => ?_,
      fun v _ => ⟨congrArg (fun l : Σ j, L (j + 1) => (⟨l.1 + 1, l.2⟩ : Σ j, L j))
        (hpres (Fin.init v) (mem_univ _)).1, ?_⟩⟩
    · have hset : {q | (s.prodIcc.label q).1 = (s.prodIcc.label p).1} =
          {y | (s.label y).1 = (s.label p.1).1} ×ˢ univ := by
        ext q
        exact ⟨fun hq => ⟨Nat.succ_injective hq, mem_univ _⟩, fun hq => congrArg (· + 1) hq.1⟩
      rw [hset, nhdsWithin_prod_eq, nhdsWithin_univ]
      refine Filter.mem_of_superset (Filter.prod_mem_prod hnhds
        (isOpen_Ioo.mem_nhds (mem_Ioo_of_mem_interior hp))) ?_
      rintro ⟨_, r⟩ ⟨⟨u, -, rfl⟩, hr⟩
      rw [← unitInterval.range_sigmoid] at hr
      obtain ⟨t, rfl⟩ := hr
      exact ⟨(initLast _).symm (u, t), mem_univ _, congrArg (Prod.map φ unitInterval.sigmoid)
        ((initLast _).apply_symm_apply (u, t))⟩
    · have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ unitInterval.sigmoid :=
        contMDiff_iff_comp_subtypeVal_Icc.2 ⟨unitInterval.continuous_sigmoid,
          (contDiff_sigmoid.of_le le_top).contMDiff⟩
      have h2 : ContDiff ℝ ∞ fun v : Fin ((s.label p.1).1 + 1) → ℝ => Fin.init v :=
        contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.castSucc
      exact (((contMDiffOn_univ.1 hsm).comp h2.contMDiff).prodMk
        (h1.comp (contDiff_apply ℝ ℝ (Fin.last _)).contMDiff)).contMDiffOn
    · erw [(hd v).mfderiv]
      intro w w' hw
      have h1 := hder (Fin.init v) (mem_univ _)
        (congrArg (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => z.1) hw)
      have h2 := smul_left_injective ℝ (smul_ne_zero (hpos _).ne' (up_ne_zero _))
        (congrArg (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => z.2) hw)
      exact (initLast _).injective (Prod.ext h1 h2)
    · obtain ⟨-, c, hc, heq⟩ := hpres (Fin.init v) (mem_univ _)
      have hk := hpos (v (Fin.last (s.label p.1).1))
      refine ⟨_, div_pos hc hk, ?_⟩
      erw [(hd v).mfderiv]
      exact map_inl_mul_ι_eq hk.ne' heq fun w => rfl


/-- The cylinder over a closed stratified manifold, with the motions along the interval as collars:
the bordism that represents the identity. -/
noncomputable def _root_.StratifiedCobordism.cylinder {L : ℕ → Type u} {n : ℕ}
    (Y : StratifiedClosedManifold.{u, v} (fun j => L (j + 1)) n) : StratifiedCobordism Y Y where
  toCobordism := BordismConstruction.cyl_cyl Y.base (BordismConstruction.cylOr_orient _)
    (BordismConstruction.cylOr_hi _) (BordismConstruction.cylOr_ho _)
  strat := Y.strat.prodIcc
  isStratified := isStratified_prodIcc Y.isStratified
  collarIn := slide 0
  collarOut := slide 1
  isCollarMap_in := by
    have h := Y.strat.isCollarMap_slide (a := 0) (σ := 1) (fun u hu => by simpa using hu.1)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by convert uniqueDiffOn_Ico (0 : ℝ) 1 using 1; ext t; simp)
    rwa [show (fun y : Y.base => slide 0 (y, 0)) = fun y => (y, ⊥) from
      funext fun y => Prod.ext rfl (by simp [slide]; rfl)] at h
  isCollarMap_out := by
    have h := Y.strat.isCollarMap_slide (a := 1) (σ := -1) (fun u hu => by linarith [hu.2])
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by
        convert uniqueDiffOn_Ioc (-1 : ℝ) 0 using 1
        ext t
        exact ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩)
    rwa [show (fun y : Y.base => slide 1 (y, 0)) = fun y => (y, ⊤) from
      funext fun y => Prod.ext rfl (by simp [slide]; rfl)] at h

end Cylinder

end OrientedStratification

namespace StratifiedModel

section SnocZero

open Set

variable {n : ℕ}

/-- The first `n` coordinates of `snocZero n x` are those of `x`. -/
theorem snocZero_castSucc (x : Fin n → ℝ) (i : Fin n) : snocZero n x i.castSucc = x i := by
  simp [snocZero]

/-- The last coordinate of `snocZero n x` is `0`. -/
theorem snocZero_last (x : Fin n → ℝ) : snocZero n x (Fin.last n) = 0 := by
  simp [snocZero]

/-- `snocZero n` appends the coordinate `0` at the end. -/
theorem snocZero_eq_snoc (x : Fin n → ℝ) : snocZero n x = Fin.snoc x (0 : ℝ) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snocZero_last, Fin.snoc_last]
  · rw [snocZero_castSucc, Fin.snoc_castSucc]

/-- `snocZero n` is the linear map of the same name used for the higher bordism categories. -/
theorem snocZero_eq_bordism_snocZero (n : ℕ) : snocZero n = Bordism.snocZero n := by
  refine LinearMap.ext fun x => funext fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocZero, Bordism.snocZero]
  · simp [snocZero, Bordism.snocZero]

/-- In the plane: `(a, b)` goes to `(a, b, 0)`. -/
theorem snocZero_two (a b : ℝ) : snocZero 2 ![a, b] = ![a, b, 0] := by
  ext i
  fin_cases i <;> simp [snocZero]

/-- Forgetting the last coordinate undoes `snocZero`. -/
theorem init_snocZero (x : Fin n → ℝ) : Fin.init (snocZero n x) = x := by
  rw [snocZero_eq_snoc, Fin.init_snoc]

/-- `snocZero n` is injective. -/
theorem snocZero_injective : Function.Injective (snocZero n) := fun x y h => by
  rw [← init_snocZero x, h, init_snocZero]

/-- The image of `snocZero n` is the hyperplane of the vectors with last coordinate `0`. -/
theorem range_snocZero :
    (LinearMap.range (snocZero n) : Set (Fin (n + 1) → ℝ)) = {y | y (Fin.last n) = 0} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact snocZero_last x
  · intro hy
    refine ⟨Fin.init y, ?_⟩
    rw [snocZero_eq_snoc]
    have h := Fin.snoc_init_self y
    rw [show y (Fin.last n) = 0 from hy] at h
    exact h

/-- `snocZero n` places a local model `X` in the cylinder `X × (-1, 1)` over it, as the slice at
the height `0`: `snocZero n x` lies in the cylinder exactly when `x` lies in `X`. -/
theorem snocZero_mem_cylinder_iff {L : ℕ → Type*} (X : StratifiedModel (fun j => L (j + 1)) n)
    (x : Fin n → ℝ) : snocZero n x ∈ (cylinder X).carrier ↔ x ∈ X.carrier := by
  change Fin.init (snocZero n x) ∈ X.carrier ∧ snocZero n x (Fin.last n) ∈ Ioo (-1 : ℝ) 1 ↔ _
  rw [init_snocZero, snocZero_last]
  exact ⟨fun h => h.1, fun h => ⟨h, by norm_num, by norm_num⟩⟩

end SnocZero

section Cylinder

open Set

variable {L : ℕ → Type*} {n : ℕ}

/-- The cylinder over a local model `X` is `X × (-1, 1)`: the point `(x, t)` lies in it exactly
when `x` lies in `X` and `-1 < t < 1`. -/
theorem snoc_mem_cylinder_iff (X : StratifiedModel (fun j => L (j + 1)) n) (x : Fin n → ℝ)
    (t : ℝ) : (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ (cylinder X).carrier ↔
      x ∈ X.carrier ∧ -1 < t ∧ t < 1 := by
  change Fin.init (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ X.carrier ∧
    (Fin.snoc x t : Fin (n + 1) → ℝ) (Fin.last n) ∈ Ioo (-1 : ℝ) 1 ↔ _
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

/-- The points at the heights `1` and `-1` are not in the cylinder: the interval is open. -/
theorem snoc_one_notMem_cylinder (X : StratifiedModel (fun j => L (j + 1)) n) (x : Fin n → ℝ) :
    (Fin.snoc x 1 : Fin (n + 1) → ℝ) ∉ (cylinder X).carrier ∧
      (Fin.snoc x (-1) : Fin (n + 1) → ℝ) ∉ (cylinder X).carrier := by
  constructor <;> rw [snoc_mem_cylinder_iff] <;> norm_num

/-- The strata of the cylinder have one dimension more than those of `X`. -/
theorem cylinder_label_fst (X : StratifiedModel (fun j => L (j + 1)) n) (x : Fin n → ℝ) (t : ℝ) :
    ((cylinder X).strat.label (Fin.snoc x t)).1 = (X.strat.label x).1 + 1 := by
  change (X.strat.label (Fin.init (Fin.snoc x t : Fin (n + 1) → ℝ))).1 + 1 = _
  rw [Fin.init_snoc]

/-- The cylinder over the point of sign `ε` is the interval `(-1, 1)`, a stratum of dimension
one oriented by `ε` times the positive direction: a negative point reverses the interval. -/
theorem cylinder_point_orient (x : L 1) (ε : ℤˣ) (y : Fin 1 → ℝ) :
    (cylinder (point (L := fun j => L (j + 1)) x ε)).strat.orient y =
      ((ε : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 0) (1 : ℝ)) := by
  simp [cylinder, point, Algebra.smul_def]

/-- The carrier of the cylinder over a point is the open interval `(-1, 1)`. -/
theorem mem_cylinder_point_iff (x : L 1) (ε : ℤˣ) (y : Fin 1 → ℝ) :
    y ∈ (cylinder (point (L := fun j => L (j + 1)) x ε)).carrier ↔ -1 < y 0 ∧ y 0 < 1 := by
  simp [cylinder, point]

/-- The cylinders over the positive and the negative point carry opposite orientations. -/
theorem cylinder_point_orient_neg (x : L 1) (y : Fin 1 → ℝ) :
    (cylinder (point (L := fun j => L (j + 1)) x (-1))).strat.orient y =
      -(cylinder (point (L := fun j => L (j + 1)) x 1)).strat.orient y := by
  rw [cylinder_point_orient, cylinder_point_orient]
  simp

/-- The orientation of the cylinder is that of the product with the line
(`OrientedStratification.prodReal`), carried along the linear isomorphism `(x, t) ↦ (x, t)` of
`ℝⁿ × ℝ` onto `ℝⁿ⁺¹`: the orientation of the stratum of `X` first, the direction of the interval
last. -/
theorem cylinder_orient_eq_map_prodReal (X : StratifiedModel (fun j => L (j + 1)) n)
    (y : Fin (n + 1) → ℝ) :
    (cylinder X).strat.orient y = ExteriorAlgebra.map
      ((snocZero n).coprod (LinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n)))
      (X.strat.prodReal.orient (Fin.init y, y (Fin.last n))) := by
  simp only [cylinder, OrientedStratification.prodReal, map_mul, ExteriorAlgebra.map_apply_ι]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.coprod_inl]
  simp

end Cylinder

section Neighbourhoods

open Set

/-- In dimension one there are three local neighbourhoods: the interval without a marked point, and
the interval with a positive or a negative point at its centre. -/
theorem ncard_localNeighbourhoods_zero : (localNeighbourhoods 0).ncard = 3 := by
  have h1 : ∀ {X Y : StratifiedModel (fun _ => PUnit.{1}) 1}, X = Y → (X.strat.label 0).1 =
      (Y.strat.label 0).1 := fun h => by rw [h]
  refine ncard_eq_three.2 ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩
  · simpa [StratifiedModel.cylinder, StratifiedModel.cone, StratifiedModel.point] using h1 h
  · simpa [StratifiedModel.cylinder, StratifiedModel.cone, StratifiedModel.point] using h1 h
  · have h2 := congrArg (fun X : StratifiedModel (fun _ => PUnit.{1}) 1 => X.strat.orient 0) h
    have h3 := ((if_pos rfl).symm.trans h2).trans (if_pos rfl)
    have h4 := (ExteriorAlgebra.algebraMap_inj (Fin 1 → ℝ) _ _).1 h3
    norm_num at h4

end Neighbourhoods

end StratifiedModel

namespace DefectData

/-- Defect data of dimension one with two phases, `false` and `true`, and one point defect, which
leads from the phase `false` to the phase `true`. -/
def twoPhases : DefectData.{0} 1 :=
  ⟨⟨Bool, ⟨true⟩⟩, Unit, fun _ ε => if ε = 1 then (false, true) else (true, false), fun _ => rfl⟩

theorem source_twoPhases : twoPhases.source () = false := rfl

theorem target_twoPhases : twoPhases.target () = true := rfl

universe u

variable (D : DefectData.{u} 1)

/-- A negative point defect leads from its target to its source. -/
theorem adjacencyMap_neg_one (x : D.labels 0) :
    D.adjacencyMap x (-1) = (D.target x, D.source x) :=
  (show (defectLevel 0).NextData from D).2.2.2 x

/-- On a neighbourhood of a positive point defect `x` of dimension one, the points on the positive
side carry the target of `x` and those on the negative side its source. -/
theorem label_models_of_orient_eq_one {X : StratifiedModel D.labels 1}
    (hX : X ∈ (defectLevel 1).models D) {x : D.labels 0} (hx : X.strat.label 0 = ⟨0, x⟩)
    (ho : X.strat.orient 0 = 1) (y : Fin 1 → ℝ) :
    (0 < y 0 → X.strat.label y = ⟨1, D.target x⟩) ∧
      (y 0 < 0 → X.strat.label y = ⟨1, D.source x⟩) := by
  rcases hX with ⟨Z, -, rfl⟩ | ⟨x', ε, S, hS, rfl⟩
  · exact absurd (congrArg Sigma.fst hx) (Nat.succ_ne_zero _)
  · have h1 : (⟨0, x'⟩ : Σ j, D.labels j) = ⟨0, x⟩ := (if_pos rfl).symm.trans hx
    obtain rfl : x' = x := eq_of_heq (Sigma.mk.inj h1).2
    have h2 := (if_pos rfl).symm.trans ho
    rw [← map_one (algebraMap ℝ (ExteriorAlgebra ℝ (Fin 1 → ℝ)))] at h2
    have h3 : ((ε : ℤ) : ℝ) = ((1 : ℤ) : ℝ) :=
      ((ExteriorAlgebra.algebraMap_inj (Fin 1 → ℝ) _ _).1 h2).trans Int.cast_one.symm
    obtain rfl : ε = 1 := Units.ext (Int.cast_injective h3)
    obtain rfl : S = orientedSphereZero (D.source x') (D.target x') := hS
    have hn : ∀ {y : Fin 1 → ℝ}, y 0 ≠ 0 →
        0 < ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 1))‖⁻¹ := fun {y} hy => by
      have hy0 : y ≠ 0 := fun h => hy (by rw [h]; rfl)
      simpa using hy0
    have hl : ∀ {l : Σ j, D.labels (j + 1)}, y 0 ≠ 0 →
        (orientedSphereZero (D.source x') (D.target x')).label
          (‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 1))‖⁻¹ • y) = l →
        (StratifiedModel.cone (L := D.labels) (orientedSphereZero (D.source x') (D.target x')) x'
          1).strat.label y = ⟨l.1 + 1, l.2⟩ := fun {l} hy h => by
      rw [← h]
      exact if_neg fun h => hy (by rw [h]; rfl)
    exact ⟨fun hy => hl hy.ne' (if_pos (mul_pos (hn hy.ne') hy)),
      fun hy => hl hy.ne (if_neg (mul_neg_of_pos_of_neg (hn hy.ne) hy).not_gt)⟩

end DefectData

namespace StratifiedClosedManifold

section Point

open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

/-- The filtration and orientation of a point whose `0`-stratum has the sign `ε`. -/
noncomputable def pointStrat (s : Bool) (ε : ℝ) :
    OrientedStratification (fun _ => Unit) (EuclideanSpace ℝ (Fin 0)) (signedOrientedPoint s) :=
  ⟨fun _ => ⟨0, ()⟩, fun _ => algebraMap ℝ _ ε⟩

instance (s : Bool) : Subsingleton (signedOrientedPoint s : Type) :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))

/-- The orientation `ε` of a point stays the scalar `ε` under every linear map. -/
theorem map_smul_ιMulti_zero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (A : V →ₗ[ℝ] W) (ε : ℝ) (v : Fin 0 → V) :
    ExteriorAlgebra.map A (ε • ExteriorAlgebra.ιMulti ℝ 0 v) = algebraMap ℝ _ ε := by
  simp [ExteriorAlgebra.ιMulti_apply, Algebra.algebraMap_eq_smul_one]

/-- A point with a sign is stratified, whatever the orientation of the point. -/
theorem isStratified_pointStrat (s : Bool) (ε : ℤˣ) :
    (pointStrat s ((ε : ℤ) : ℝ)).IsStratified (𝓡 0) := by
  refine ⟨fun j => ?_, fun j => Set.toFinite _, fun x y _ z hz => ?_, fun x _ => ?_⟩
  · exact Set.Subsingleton.isClosed fun a _ b _ => Subsingleton.elim a b
  · exact subset_closure (Subsingleton.elim y z ▸ mem_connectedComponentIn rfl)
  · have : Subsingleton (Fin ((pointStrat s ((ε : ℤ) : ℝ)).label x).1 → ℝ) :=
      inferInstanceAs (Subsingleton (Fin 0 → ℝ))
    refine ⟨_, ⟨ε, rfl⟩, fun v => WithLp.toLp 2 v, fun v _ => rfl,
      fun a _ b _ _ => Subsingleton.elim a b, IsEmbedding.of_subsingleton _,
      ?_, contMDiffOn_of_subsingleton, fun v _ a b _ => Subsingleton.elim (α := Fin 0 → ℝ) a b, ?_⟩
    · refine Filter.mem_of_superset self_mem_nhdsWithin ?_
      exact fun z _ => ⟨fun i => i.elim0, mem_univ _, Subsingleton.elim _ _⟩
    · refine fun v _ => ⟨rfl, 1, one_pos, ?_⟩
      change algebraMap ℝ _ ((ε : ℤ) : ℝ) = (1 : ℝ) • ExteriorAlgebra.map _
        (((ε : ℤ) : ℝ) • ExteriorAlgebra.ιMulti ℝ 0 _)
      rw [one_smul]
      exact (map_smul_ιMulti_zero _ _ _).symm

/-- The point of orientation `s` with a stratum of sign `ε`. -/
noncomputable def signedPoint (s : Bool) (ε : ℤˣ) :
    StratifiedClosedManifold.{0, 0} (fun _ => Unit) 0 where
  base := signedOrientedPoint s
  strat := pointStrat s ((ε : ℤ) : ℝ)
  isStratified := isStratified_pointStrat s ε

/-- On the positively and on the negatively oriented point alike both signs of the top stratum
occur, and they are different. -/
theorem signedPoint_orient_ne (s : Bool) (x : (signedOrientedPoint s : Type)) :
    (signedPoint s 1).strat.orient x ≠ (signedPoint s (-1)).strat.orient x := by
  intro h
  have h' := (ExteriorAlgebra.algebraMap_leftInverse (R := ℝ) _).injective h
  norm_num at h'

/-- A point whose stratum has no orientation is not stratified. -/
theorem not_isStratified_pointStrat_zero (s : Bool) :
    ¬ (pointStrat s 0).IsStratified (𝓡 0) := by
  intro h
  let x : (signedOrientedPoint s : Type) := (0 : EuclideanSpace ℝ (Fin 0))
  have hx : x ∈ (𝓡 0).interior (signedOrientedPoint s : Type) := by
    simp [ModelWithCorners.interior_eq_univ]
  obtain ⟨X, ⟨ε, rfl⟩, φ, -, -, -, -, -, -, hpres⟩ := h.2.2.2 x hx
  obtain ⟨-, c, hc, heq⟩ := hpres (fun i => 0) (mem_univ _)
  change algebraMap ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 0))) 0 = c •
    ExteriorAlgebra.map _ (((ε : ℤ) : ℝ) • ExteriorAlgebra.ιMulti ℝ 0 _) at heq
  replace heq := heq.trans (congrArg (c • ·) (map_smul_ιMulti_zero _ _ _))
  rw [Algebra.algebraMap_eq_smul_one ((ε : ℤ) : ℝ), smul_smul,
    ← Algebra.algebraMap_eq_smul_one] at heq
  have := (ExteriorAlgebra.algebraMap_leftInverse (R := ℝ) _).injective heq
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at this <;> linarith

end Point

section Circle

open Set Topology Manifold
open scoped Manifold ContDiff

open Manifold Manifold.FlatTorus

/-- The direction of increasing coordinate of the circle `ℝ / ℤ`. -/
noncomputable def increasing : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The direction is not zero. -/
theorem increasing_ne_zero : increasing ≠ 0 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
  simp [increasing] at this

open scoped Classical in
/-- The circle `ℝ / ℤ` with the marked point `0`, positively oriented, and its complement, oriented
by the direction of increasing coordinate. -/
noncomputable def markedCircleStrat :
    OrientedStratification (fun _ => Unit) (EuclideanSpace ℝ (Fin 1)) (FlatTorus 1) :=
  ⟨fun q => if q = 0 then ⟨0, ()⟩ else ⟨1, ()⟩,
    fun q => if q = 0 then 1 else ExteriorAlgebra.ι ℝ increasing⟩

/-- The point of the circle with the coordinate `t`. -/
noncomputable def circlePoint (t : ℝ) : FlatTorus 1 := proj (t • increasing)

/-- The marked point has the coordinate `0`. -/
theorem circlePoint_zero : circlePoint 0 = 0 := by
  rw [circlePoint, zero_smul, proj_zero]

/-- Two coordinates between `0` and `1` give different points. -/
theorem injOn_circlePoint : InjOn circlePoint (Ico 0 1) := by
  intro t ht u hu h
  obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 h 0
  simp only [increasing, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at hk
  have h1 : (-1 : ℝ) < k := by rw [← hk]; linarith [ht.2, hu.1]
  have h2 : (k : ℝ) < 1 := by rw [← hk]; linarith [ht.1, hu.2]
  have h3 : k = 0 := by
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [h3, Int.cast_zero] at hk
  exact (sub_eq_zero.1 hk).symm

/-- The points of the circle other than the marked one are those with a coordinate between `0` and
`1`. -/
theorem image_circlePoint : circlePoint '' Ioo 0 1 = {0}ᶜ := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩ h
    exact ht.1.ne (injOn_circlePoint ⟨le_rfl, one_pos⟩ ⟨ht.1.le, ht.2⟩
      (circlePoint_zero.trans (mem_singleton_iff.1 h).symm))
  · intro hq
    have h1 : circlePoint (lift q 0) = q := by
      refine Eq.trans (congrArg proj (PiLp.ext fun i => ?_)) (proj_lift q)
      rw [Subsingleton.elim i 0]
      simp [increasing]
    have h2 := (AddCircle.equivIco (1 : ℝ) 0 (q 0)).2
    refine ⟨lift q 0, ⟨lt_of_le_of_ne h2.1 fun h => hq ?_, h2.2.trans_eq (zero_add 1)⟩, h1⟩
    rw [mem_singleton_iff, ← h1, ← h, circlePoint_zero]

/-- The embedding of the line onto the complement of the marked point. -/
noncomputable def openArc (v : Fin 1 → ℝ) : FlatTorus 1 := circlePoint (Real.sigmoid (v 0))

/-- The derivative of the embedding: the direction of the line goes to a positive multiple of the
direction of increasing coordinate. -/
theorem hasMFDerivAt_openArc (v : Fin 1 → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin 1 → ℝ) (𝓡 1) openArc v
      (((Real.sigmoid (v 0) * (1 - Real.sigmoid (v 0))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight increasing) := by
  have h0 : HasFDerivAt (fun v : Fin 1 → ℝ => v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) v := hasFDerivAt_apply 0 v
  have h1 := ((Real.hasDerivAt_sigmoid (v 0)).comp_hasFDerivAt v h0).smul_const increasing
  have h2 := ((contMDiff_proj 1 (Real.sigmoid (v 0) • increasing)).mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  rw [mfderiv_proj] at h2
  exact h2.comp v h1.hasMFDerivAt

/-- The embedding of the line is one onto an open set. -/
theorem isEmbedding_openArc : IsEmbedding openArc := by
  have h1 : IsOpenEmbedding Real.sigmoid :=
    ⟨IsEmbedding.subtypeVal.comp isEmbedding_sigmoid, by rw [Real.range_sigmoid]; exact isOpen_Ioo⟩
  let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t => t • increasing
      invFun := fun x => x 0
      left_inv := fun t => by simp [increasing]
      right_inv := fun x => PiLp.ext fun i => by rw [Subsingleton.elim i 0]; simp [increasing]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 : IsOpenMap openArc := isOpenMap_proj.comp (e.isOpenMap.comp
    (h1.isOpenMap.comp (Homeomorph.funUnique (Fin 1) ℝ).isOpenMap))
  have h3 : Continuous openArc := continuous_proj.comp (e.continuous.comp
    (h1.continuous.comp (continuous_apply 0)))
  refine (IsOpenEmbedding.of_continuous_injective_isOpenMap h3 (fun v w h => ?_) h2).isEmbedding
  have h4 := injOn_circlePoint ⟨(Real.sigmoid_pos _).le, Real.sigmoid_lt_one _⟩
    ⟨(Real.sigmoid_pos _).le, Real.sigmoid_lt_one _⟩ h
  exact funext fun i => by rw [Subsingleton.elim i 0]; exact Real.sigmoid_injective h4

/-- The image of the standard orientation of the line under a multiple of the embedding. -/
theorem map_smulRight_increasing (k : ℝ) :
    ExteriorAlgebra.map ((k • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 => ℝ) 0).smulRight increasing).toLinearMap
        ((((1 : ℤˣ) : ℤ) : ℝ) • ExteriorAlgebra.ιMulti ℝ 1 fun i => Pi.single i 1) =
      k • ExteriorAlgebra.ι ℝ increasing := by
  simp [ExteriorAlgebra.ιMulti_apply]

/-- The marked point is a stratum of dimension `0`. -/
theorem markedCircleStrat_label_zero : markedCircleStrat.label 0 = ⟨0, ()⟩ := by
  simp [markedCircleStrat]

/-- The other points have dimension `1`. -/
theorem markedCircleStrat_label_of_ne {q : FlatTorus 1} (hq : q ≠ 0) :
    markedCircleStrat.label q = ⟨1, ()⟩ := by
  simp [markedCircleStrat, hq]

/-- The points of the dimension of the marked point are the marked point alone. -/
theorem setOf_label_fst_eq_zero :
    {q | (markedCircleStrat.label q).1 = (markedCircleStrat.label 0).1} = {0} := by
  ext q
  by_cases hq : q = 0
  · simp [hq]
  · simp [hq, markedCircleStrat_label_zero, markedCircleStrat_label_of_ne hq]

/-- The points of the dimension of another point are those that are not marked. -/
theorem setOf_label_fst_eq_of_ne {q : FlatTorus 1} (hq : q ≠ 0) :
    {r | (markedCircleStrat.label r).1 = (markedCircleStrat.label q).1} = {0}ᶜ := by
  ext r
  by_cases hr : r = 0
  · simp [hr, markedCircleStrat_label_zero, markedCircleStrat_label_of_ne hq]
  · simp [hr, markedCircleStrat_label_of_ne hq, markedCircleStrat_label_of_ne hr]

/-- The marked point is a stratum. -/
theorem stratum_markedCircleStrat_zero : markedCircleStrat.stratum 0 = {0} := by
  unfold OrientedStratification.stratum
  rw [setOf_label_fst_eq_zero]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (singleton_subset_iff.2 (mem_connectedComponentIn rfl))

/-- The complement of the marked point is the other stratum. -/
theorem stratum_markedCircleStrat_of_ne {q : FlatTorus 1} (hq : q ≠ 0) :
    markedCircleStrat.stratum q = {0}ᶜ := by
  unfold OrientedStratification.stratum
  rw [setOf_label_fst_eq_of_ne hq]
  have hc : IsPreconnected ({0}ᶜ : Set (FlatTorus 1)) := by
    rw [← image_circlePoint]
    exact isPreconnected_Ioo.image _
      (continuous_proj.comp (continuous_id.smul continuous_const)).continuousOn
  exact hc.connectedComponentIn hq

/-- The local model of a stratum at a point whose label is known. -/
theorem isModelledAt_of_label_eq {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {s : OrientedStratification L E M} {x : M} {l : Σ j, L j}
    (hl : s.label x = l) (h : s.IsModelledAt {X : StratifiedModel L l.1 | ∃ ε : ℤˣ,
      X = ⟨univ, ⟨fun _ => l,
        fun _ => ((ε : ℤ) : ℝ) • ExteriorAlgebra.ιMulti ℝ l.1 fun i => Pi.single i 1⟩⟩}
      I {y | (s.label y).1 = l.1} x) :
    s.IsModelledAt {X : StratifiedModel L (s.label x).1 | ∃ ε : ℤˣ, X = ⟨univ, ⟨fun _ => s.label x,
      fun _ => ((ε : ℤ) : ℝ) • ExteriorAlgebra.ιMulti ℝ (s.label x).1 fun i => Pi.single i 1⟩⟩}
      I {y | (s.label y).1 = (s.label x).1} x := by
  subst hl
  exact h

/-- The circle with a marked point is stratified. -/
theorem isStratified_markedCircleStrat : markedCircleStrat.IsStratified (𝓡 1) := by
  refine ⟨fun j => ?_, fun j => ?_, fun x y hxy => ?_, fun x _ => ?_⟩
  · cases j with
    | zero =>
      convert isClosed_singleton (x := (0 : FlatTorus 1))
      rw [← setOf_label_fst_eq_zero, markedCircleStrat_label_zero]
      simp
    | succ k =>
      convert isClosed_univ (X := FlatTorus 1)
      refine eq_univ_of_forall fun q => ?_
      by_cases hq : q = 0
      · simp [hq, markedCircleStrat_label_zero]
      · simp [markedCircleStrat_label_of_ne hq]
  · refine (toFinite {{0}, {0}ᶜ}).subset ?_
    rintro _ ⟨q, -, rfl⟩
    by_cases hq : q = 0
    · exact Or.inl (hq ▸ stratum_markedCircleStrat_zero)
    · exact Or.inr (stratum_markedCircleStrat_of_ne hq)
  · by_cases hx : x = 0
    · rw [hx, stratum_markedCircleStrat_zero] at hxy ⊢
      obtain ⟨z, hz, hz'⟩ := hxy
      exact singleton_subset_iff.2 (mem_singleton_iff.1 hz ▸ hz')
    · rw [stratum_markedCircleStrat_of_ne hx] at hxy ⊢
      by_cases hy : y = 0
      · rw [hy, stratum_markedCircleStrat_zero, closure_singleton] at hxy
        obtain ⟨z, hz, hz'⟩ := hxy
        exact absurd hz' hz
      · rw [stratum_markedCircleStrat_of_ne hy]
        exact subset_closure
  · by_cases hx : x = 0
    · subst hx
      refine isModelledAt_of_label_eq markedCircleStrat_label_zero ⟨_, ⟨1, rfl⟩, fun _ => 0,
        fun _ _ => congrArg Sigma.fst markedCircleStrat_label_zero,
        fun a _ b _ _ => Subsingleton.elim (α := Fin 0 → ℝ) a b, ?_, ?_, contMDiffOn_const,
        fun _ _ a b _ => Subsingleton.elim (α := Fin 0 → ℝ) a b,
        fun v _ => ⟨markedCircleStrat_label_zero, 1, one_pos, ?_⟩⟩
      · have : Subsingleton (Fin 0 → ℝ) := inferInstance
        exact IsEmbedding.of_subsingleton _
      · refine Filter.mem_of_superset self_mem_nhdsWithin fun q hq =>
          ⟨fun i => i.elim0, mem_univ _, ?_⟩
        by_contra h
        have h1 : (markedCircleStrat.label q).1 = 0 := hq
        rw [markedCircleStrat_label_of_ne (Ne.symm h)] at h1
        exact one_ne_zero h1
      · simp [markedCircleStrat, ExteriorAlgebra.ιMulti_apply]
    · have hpos (t : ℝ) : 0 < Real.sigmoid t * (1 - Real.sigmoid t) :=
        mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
      have hne (v : Fin 1 → ℝ) : openArc v ≠ 0 := by
        have : openArc v ∈ circlePoint '' Ioo 0 1 :=
          ⟨_, ⟨Real.sigmoid_pos (v 0), Real.sigmoid_lt_one (v 0)⟩, rfl⟩
        rwa [image_circlePoint] at this
      refine isModelledAt_of_label_eq (markedCircleStrat_label_of_ne hx) ⟨_, ⟨1, rfl⟩, openArc,
        fun v _ => congrArg Sigma.fst (markedCircleStrat_label_of_ne (hne v)),
        isEmbedding_openArc.injective.injOn, isEmbedding_openArc.comp IsEmbedding.subtypeVal, ?_,
        ?_, fun v _ => ?_, fun v _ => ⟨markedCircleStrat_label_of_ne (hne v), (Real.sigmoid (v 0) *
          (1 - Real.sigmoid (v 0)))⁻¹, inv_pos.2 (hpos _), ?_⟩⟩
      · refine Filter.mem_of_superset self_mem_nhdsWithin fun q hq => ?_
        have hq0 : q ∈ ({0}ᶜ : Set (FlatTorus 1)) := by
          rintro rfl
          have h1 : (markedCircleStrat.label 0).1 = 1 := hq
          rw [markedCircleStrat_label_zero] at h1
          exact zero_ne_one h1
        rw [← image_circlePoint, ← Real.range_sigmoid] at hq0
        obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hq0
        exact ⟨fun _ => r, mem_univ _, rfl⟩
      · have h1 : ContDiff ℝ ∞ fun v : Fin 1 → ℝ => Real.sigmoid (v 0) • increasing :=
          ((contDiff_sigmoid.of_le le_top).comp (contDiff_apply ℝ ℝ 0)).smul contDiff_const
        exact ((contMDiff_proj ∞).comp h1.contMDiff).contMDiffOn
      · erw [(hasMFDerivAt_openArc v).mfderiv]
        intro w w' h
        have h1 : (Real.sigmoid (v 0) * (1 - Real.sigmoid (v 0))) * w 0 =
            (Real.sigmoid (v 0) * (1 - Real.sigmoid (v 0))) * w' 0 :=
          smul_left_injective ℝ increasing_ne_zero h
        exact funext fun i => by
          rw [Subsingleton.elim i 0]
          exact mul_left_cancel₀ (hpos _).ne' h1
      · erw [(hasMFDerivAt_openArc v).mfderiv]
        refine Eq.trans ?_ (congrArg (_ • ·) (map_smulRight_increasing _).symm)
        rw [smul_smul, inv_mul_cancel₀ (hpos _).ne', one_smul]
        simp [markedCircleStrat, hne v]

/-- The circle with a marked point, a closed stratified manifold of dimension one. -/
noncomputable def markedCircle : StratifiedClosedManifold.{0, 0} (fun _ => Unit) 1 where
  base := closedOriented 1
  strat := markedCircleStrat
  isStratified := isStratified_markedCircleStrat

end Circle

end StratifiedClosedManifold

section Structures

universe u v

open Set Topology Manifold
open scoped Manifold ContDiff

variable {L : ℕ → Type u} {n : ℕ}

/-- Every stratum of a closed stratified manifold is oriented. -/
theorem StratifiedClosedManifold.orient_ne_zero (X : StratifiedClosedManifold.{u, v} L n)
    (x : X.base) : X.strat.orient x ≠ 0 :=
  OrientedStratification.orient_ne_zero X.isStratified
    ((𝓡 n).interior_eq_univ (M := X.base) ▸ mem_univ x)

variable {Y₀ Y₁ : StratifiedClosedManifold.{u, v} (fun j => L (j + 1)) n}

/-- Every stratum of a stratified bordism is oriented. -/
theorem StratifiedCobordism.orient_ne_zero (W : StratifiedCobordism Y₀ Y₁) {x : W.toCobordism.W}
    (hx : x ∈ ((𝓡 n).prod (𝓡∂ 1)).interior W.toCobordism.W) : W.strat.orient x ≠ 0 :=
  OrientedStratification.orient_ne_zero W.isStratified hx

/-- The strata of a bordism that meet its incoming end do so in the strata of that end, which have
the same labels and one dimension less. -/
theorem StratifiedCobordism.label_inclIn (W : StratifiedCobordism Y₀ Y₁) (y : Y₀.base) :
    W.strat.label (W.toCobordism.inclIn y) = ⟨(Y₀.strat.label y).1 + 1, (Y₀.strat.label y).2⟩ := by
  obtain ⟨ε, hε, -, -, -, h0, h⟩ := W.isCollarMap_in
  rw [← h0 y]
  exact (h (y, 0) ⟨mem_univ _, by simp, by simpa⟩).2.1

/-- The strata of a bordism that meet its outgoing end do so in the strata of that end. -/
theorem StratifiedCobordism.label_inclOut (W : StratifiedCobordism Y₀ Y₁) (y : Y₁.base) :
    W.strat.label (W.toCobordism.inclOut y) = ⟨(Y₁.strat.label y).1 + 1, (Y₁.strat.label y).2⟩ := by
  obtain ⟨ε, hε, -, -, -, h0, h⟩ := W.isCollarMap_out
  rw [← h0 y]
  exact (h (y, 0) ⟨mem_univ _, by simp, by simpa⟩).2.1

/-- The cylinder over the circle with a marked point has a line over that point and is a surface
elsewhere. -/
theorem StratifiedCobordism.cylinder_markedCircle_label_fst (q : Manifold.FlatTorus 1)
    (t : Icc (0 : ℝ) 1) :
    ((cylinder (L := fun _ => Unit) .markedCircle).strat.label (q, t)).1 = 1 ↔ q = 0 := by
  change (StratifiedClosedManifold.markedCircleStrat.label q).1 + 1 = 1 ↔ q = 0
  by_cases hq : q = 0
  · simp [hq, StratifiedClosedManifold.markedCircleStrat_label_zero]
  · simp [hq, StratifiedClosedManifold.markedCircleStrat_label_of_ne hq]

end Structures

namespace OrientedStratification

section SphereIso

open Set Topology
open scoped ContDiff

variable {L : ℕ → Type*} {n : ℕ}

/-- The identity is a morphism of stratified spheres. -/
theorem isSphereMap_id (S : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)) :
    S.IsSphereMap S id :=
  ⟨continuousOn_id, mapsTo_id _, fun p _ => ⟨rfl, contDiffWithinAt_id, .id ℝ _,
    hasFDerivWithinAt_id p _, 1, one_pos, by
      rw [one_smul]
      exact (AlgHom.congr_fun ExteriorAlgebra.map_id (S.orient p)).symm⟩⟩

/-- Morphisms of stratified spheres can be composed. -/
theorem IsSphereMap.comp {S T U : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)}
    {g h : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hh : T.IsSphereMap U h)
    (hg : S.IsSphereMap T g) : S.IsSphereMap U (h ∘ g) := by
  refine ⟨hh.1.comp hg.1 hg.2.1, hh.2.1.comp hg.2.1, fun p hp => ?_⟩
  obtain ⟨hl, hs, A, hA, c, hc, ho⟩ := hg.2.2 p hp
  obtain ⟨hl', hs', A', hA', c', hc', ho'⟩ := hh.2.2 (g p) (hg.2.1 hp)
  have hmaps : MapsTo g {q ∈ unitSphere n | (S.label q).1 = (S.label p).1}
      {q ∈ unitSphere n | (T.label q).1 = (T.label (g p)).1} := fun q hq =>
    ⟨hg.2.1 hq.1, by rw [(hg.2.2 q hq.1).1, hl]; exact hq.2⟩
  refine ⟨hl'.trans hl, hs'.comp p hs hmaps, A'.comp A, hA'.comp p hA hmaps, c' * c,
    mul_pos hc' hc, ?_⟩
  rw [Function.comp_apply, ho', ho, map_smul, smul_smul]
  exact congrArg _ (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map A.toLinearMap A'.toLinearMap) _)

/-- Being isomorphic is an equivalence relation on the stratified spheres. -/
theorem equivalence_sphereIso : Equivalence (SphereIso (L := L) (n := n)) where
  refl S := ⟨id, id, isSphereMap_id S, isSphereMap_id S, fun _ _ => rfl, fun _ _ => rfl⟩
  symm := fun ⟨g, g', h, h', hi⟩ => ⟨g', g, h', h, hi.symm⟩
  trans := fun ⟨g, g', h, h', hi⟩ ⟨k, k', e, e', ei⟩ =>
    ⟨k ∘ g, g' ∘ k', e.comp h, h'.comp e', hi.comp ei h.2.1 e'.2.1⟩

/-- Isomorphic `0`-spheres have the same label at the negative point and the same label at the
positive point: the signs of the points are kept. -/
theorem sphereIso_orientedSphereZero_iff {a b a' b' : L 0} :
    (orientedSphereZero a b).SphereIso (orientedSphereZero a' b') ↔ a = a' ∧ b = b' := by
  refine ⟨fun ⟨g, _, hg, _⟩ => ?_, fun ⟨ha, hb⟩ => ha ▸ hb ▸ equivalence_sphereIso.refl _⟩
  have h : ∀ t : ℝ, |t| = 1 → (orientedSphereZero a' b').label (g fun _ => t) =
      (orientedSphereZero a b).label (fun _ => t) ∧ ∃ c : ℝ, 0 < c ∧
        (orientedSphereZero a' b').orient (g fun _ => t) =
          algebraMap ℝ _ (if 0 < t then c else -c) := fun t ht => by
    obtain ⟨hl, -, A, -, c, hc, ho⟩ := hg.2.2 (fun _ => t)
      (by simpa [unitSphere, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using ht)
    refine ⟨hl, c, hc, ho.trans ?_⟩
    by_cases h0 : 0 < t
    · simp [orientedSphereZero, h0, Algebra.algebraMap_eq_smul_one]
    · simp [orientedSphereZero, h0, Algebra.algebraMap_eq_smul_one]
  have hs : ∀ (y : Fin 1 → ℝ) (r : ℝ), (orientedSphereZero a' b').orient y = algebraMap ℝ _ r →
      (if 0 < y 0 then (1 : ℝ) else -1) = r := fun y r hr => by
    refine (ExteriorAlgebra.algebraMap_inj (Fin 1 → ℝ) _ _).1 (Eq.trans ?_ hr)
    by_cases h0 : 0 < y 0 <;> simp [orientedSphereZero, h0]
  obtain ⟨hl, c, hc, ho⟩ := h 1 (by simp)
  obtain ⟨hl', c', hc', ho'⟩ := h (-1) (by simp)
  have h1 := hs _ _ ho
  have h2 := hs _ _ ho'
  have h3 : 0 < g (fun _ => 1) 0 := by
    by_contra h3
    rw [if_neg h3, if_pos one_pos] at h1
    linarith
  have h4 : ¬ 0 < g (fun _ => -1) 0 := fun h4 => by
    rw [if_pos h4, if_neg (by norm_num)] at h2
    linarith
  constructor
  · simpa [orientedSphereZero, h4, show ¬(0 : ℝ) < -1 by norm_num, eq_comm] using hl'
  · simpa [orientedSphereZero, h3, eq_comm] using hl

end SphereIso

section Angles

open Set Topology
open scoped ContDiff

/-- A morphism of stratified spheres may be given by smooth maps, one for each point `p`, that agree
with it near `p` on the points of the dimension of `p`. -/
theorem isSphereMap_of_locally {L : ℕ → Type*} {n : ℕ}
    {S T : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)}
    {g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hg : ContinuousOn g (unitSphere n))
    (hm : MapsTo g (unitSphere n) (unitSphere n))
    (h : ∀ p ∈ unitSphere n, T.label (g p) = S.label p ∧ ∃ ψ, ContDiffAt ℝ ∞ ψ p ∧
      (∀ᶠ q in 𝓝 p, q ∈ unitSphere n → (S.label q).1 = (S.label p).1 → g q = ψ q) ∧
      T.orient (g p) = ExteriorAlgebra.map (fderiv ℝ ψ p).toLinearMap (S.orient p)) :
    S.IsSphereMap T g := by
  refine ⟨hg, hm, fun p hp => ?_⟩
  obtain ⟨hl, ψ, hψ, he, ho⟩ := h p hp
  have he' : g =ᶠ[𝓝[{q ∈ unitSphere n | (S.label q).1 = (S.label p).1}] p] ψ :=
    eventually_nhdsWithin_iff.2 (he.mono fun q hq hq' => hq hq'.1 hq'.2)
  have hpe : g p = ψ p := he.self_of_nhds hp rfl
  exact ⟨hl, hψ.contDiffWithinAt.congr_of_eventuallyEq he' hpe, fderiv ℝ ψ p,
    ((hψ.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq he' hpe,
    1, one_pos, by rw [ho, one_smul]⟩

/-- The Euclidean length of a vector. -/
noncomputable def len (p : Fin 3 → ℝ) : ℝ := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3))‖

theorem len_pos {p : Fin 3 → ℝ} (hp : p ≠ 0) : 0 < len p :=
  norm_pos_iff.2 fun h => hp (by simpa using h)

theorem len_smul {r : ℝ} (hr : 0 ≤ r) (p : Fin 3 → ℝ) : len (r • p) = r * len p := by
  rw [len, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hr, len]

theorem contDiffAt_len {p : Fin 3 → ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ len p :=
  (contDiffAt_norm ℝ fun h => hp (by simpa using h)).comp p (PiLp.contDiff_toLp (p := 2)).contDiffAt

/-- The map of the sphere that a linear isomorphism `A` of the space induces on the rays from the
origin, extended to the space so that it keeps all lengths. -/
noncomputable def onRays (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (len p / len (A p)) • A p

variable (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {p : Fin 3 → ℝ}

theorem ne_zero_image (hp : p ≠ 0) : A p ≠ 0 := fun h => hp (A.injective (h.trans (map_zero A).symm))

theorem len_onRays (hp : p ≠ 0) : len (onRays A p) = len p := by
  rw [onRays, len_smul (div_pos (len_pos hp) (len_pos (ne_zero_image A hp))).le,
    div_mul_cancel₀ _ (len_pos (ne_zero_image A hp)).ne']

theorem onRays_symm_onRays (hp : p ≠ 0) : onRays A.symm (onRays A p) = p := by
  have h1 := len_pos hp
  have h2 := len_pos (ne_zero_image A hp)
  rw [onRays, len_onRays A hp, onRays, map_smul, A.symm_apply_apply, len_smul (div_pos h1 h2).le,
    smul_smul]
  have : len p / (len p / len (A p) * len p) * (len p / len (A p)) = 1 := by field_simp
  rw [this, one_smul]

theorem contDiffAt_onRays (hp : p ≠ 0) : ContDiffAt ℝ ∞ (onRays A) p :=
  ((contDiffAt_len hp).div ((contDiffAt_len (ne_zero_image A hp)).comp p A.contDiff.contDiffAt)
    (len_pos (ne_zero_image A hp)).ne').smul A.contDiff.contDiffAt


/-- The linear map that moves each vector parallel to the first axis, by `-c` times its second
coordinate. -/
noncomputable def shear (c : ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (.id ℝ _ - (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight
      (Pi.single 0 1))
    (.id ℝ _ + (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight
      (Pi.single 0 1))
    (fun p => by ext i; fin_cases i <;> simp) (fun p => by ext i; fin_cases i <;> simp)

theorem shear_apply (c : ℝ) (p : Fin 3 → ℝ) : shear c p = ![p 0 - c * p 1, p 1, p 2] := by
  ext i
  fin_cases i <;> simp [shear]

theorem shear_symm (c : ℝ) : (shear c).symm = shear (-c) := by
  ext p i
  fin_cases i <;> simp [shear]

/-- The homeomorphism of the sphere that shears the half with negative second coordinate and fixes
the other half. -/
noncomputable def bend (c : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if p 1 < 0 then onRays (shear c) p else p

/-- Two poles, four half-meridians and four faces on the sphere `S²`: the half-meridians run in the
directions `(1, 0)`, `(0, 1)`, `(-1, 0)` and `(a, -1)` from pole to pole. -/
noncomputable def fourMeridians (a : ℝ) (p : Fin 3 → ℝ) : Σ _ : ℕ, Unit :=
  if p 0 = 0 ∧ p 1 = 0 then ⟨0, ()⟩ else
    if p 1 = 0 ∨ p 0 = if p 1 < 0 then -(a * p 1) else 0 then ⟨1, ()⟩ else ⟨2, ()⟩


theorem onRays_shear_apply (c : ℝ) (p : Fin 3 → ℝ) : onRays (shear c) p =
    (len p / len (shear c p)) • ![p 0 - c * p 1, p 1, p 2] := by
  rw [onRays, shear_apply]

/-- The bent sphere has the same half with negative second coordinate. -/
theorem bend_one_neg_iff (c : ℝ) (hp : p ≠ 0) : bend c p 1 < 0 ↔ p 1 < 0 := by
  by_cases h : p 1 < 0
  · rw [bend, if_pos h, onRays_shear_apply]
    exact iff_of_true (mul_neg_of_pos_of_neg
      (div_pos (len_pos hp) (len_pos (ne_zero_image (shear c) hp))) h) h
  · rw [bend, if_neg h]

/-- The bending by `-c` undoes the bending by `c`. -/
theorem bend_neg_bend (c : ℝ) (hp : p ≠ 0) : bend (-c) (bend c p) = p := by
  by_cases h : p 1 < 0
  · rw [bend, if_pos ((bend_one_neg_iff c hp).2 h), bend, if_pos h, ← shear_symm,
      onRays_symm_onRays _ hp]
  · rw [bend, if_neg (mt (bend_one_neg_iff c hp).1 h), bend, if_neg h]

theorem ne_zero_of_mem_unitSphere (hp : p ∈ unitSphere 2) : p ≠ 0 := by
  rintro rfl
  simp [unitSphere] at hp

theorem mapsTo_bend (c : ℝ) : MapsTo (bend c) (unitSphere 2) (unitSphere 2) := fun p hp => by
  change len (bend c p) = 1
  rw [bend]
  split_ifs
  · rw [len_onRays _ (ne_zero_of_mem_unitSphere hp)]
    exact hp
  · exact hp

theorem continuousOn_bend (c : ℝ) : ContinuousOn (bend c) (unitSphere 2) := by
  refine ContinuousOn.if (fun p hp => ?_) (fun p hp => ?_) continuousOn_id
  · have h1 : p 1 = 0 := frontier_lt_subset_eq (continuous_apply 1) continuous_const hp.2
    have h2 : shear c p = p := by
      rw [shear_apply]
      ext i
      fin_cases i <;> simp [h1]
    rw [onRays, h2, div_self (len_pos (ne_zero_of_mem_unitSphere hp.1)).ne', one_smul]
  · exact (contDiffAt_onRays _ (ne_zero_of_mem_unitSphere hp.1)).continuousAt.continuousWithinAt

/-- Bending by `c` turns the last half-meridian from the direction `(a, -1)` to `(a + c, -1)`. -/
theorem fourMeridians_bend (a c : ℝ) (hp : p ≠ 0) :
    fourMeridians (a + c) (bend c p) = fourMeridians a p := by
  by_cases h : p 1 < 0
  · have hr := div_pos (len_pos hp) (len_pos (ne_zero_image (shear c) hp))
    have e : ∀ r : ℝ, 0 < r → fourMeridians (a + c) (r • ![p 0 - c * p 1, p 1, p 2]) =
        fourMeridians a p := fun r hr => by
      have h1 : r * p 1 < 0 := mul_neg_of_pos_of_neg hr h
      have h2 : r * (p 0 - c * p 1) = -((a + c) * (r * p 1)) ↔ p 0 = -(a * p 1) := by
        rw [← mul_right_inj' hr.ne' (b := p 0)]
        constructor <;> intro e <;> linear_combination e
      simp only [fourMeridians, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, h1, h1.ne, h, h.ne, if_true, and_false, if_false, false_or, h2]
    rw [bend, if_pos h, onRays_shear_apply, e _ hr]
  · rw [bend, if_neg h]
    simp only [fourMeridians, h, if_false]

/-- The smooth map that agrees with the bending near `p` on the points of the dimension of `p`. -/
noncomputable def bendNear (c : ℝ) (p : Fin 3 → ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  if p 1 < 0 then onRays (shear c) else id

theorem contDiffAt_bendNear (c : ℝ) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (bendNear c p) p := by
  rw [bendNear]
  split_ifs
  · exact contDiffAt_onRays _ hp
  · exact contDiffAt_id

theorem eventually_bend_eq (a c : ℝ) (p : Fin 3 → ℝ) : ∀ᶠ q in 𝓝 p,
    (fourMeridians a q).1 = (fourMeridians a p).1 → bend c q = bendNear c p q := by
  rcases lt_trichotomy (p 1) 0 with h | h | h
  · filter_upwards [(continuous_apply 1).continuousAt.eventually_lt_const h] with q hq _
    rw [bend, if_pos hq, bendNear, if_pos h]
  · have h0 : ∀ᶠ q in 𝓝 p, (fourMeridians a q).1 = (fourMeridians a p).1 → q 1 = 0 := by
      by_cases h1 : p 0 = 0
      · refine .of_forall fun q hq => ?_
        by_contra h2
        have h3 : (fourMeridians a p).1 = 0 := by simp [fourMeridians, h, h1]
        rw [h3, fourMeridians, if_neg fun h => h2 h.2] at hq
        split_ifs at hq
      · have hc : Continuous fun q : Fin 3 → ℝ => q 0 - if q 1 < 0 then -(a * q 1) else 0 := by
          refine (continuous_apply 0).sub (Continuous.if (fun q hq => ?_) (by fun_prop)
            continuous_const)
          have : q 1 = 0 := frontier_lt_subset_eq (continuous_apply 1) continuous_const hq
          rw [this, mul_zero, neg_zero]
        have h3 : (fourMeridians a p).1 = 1 := by simp [fourMeridians, h, h1]
        filter_upwards [hc.continuousAt.eventually_ne (x := p) (y := 0) (by simpa [h] using h1)]
          with q hq hq'
        by_contra h2
        rw [h3, fourMeridians, if_neg fun h => h2 h.2,
          if_neg fun h => h.elim h2 fun h => hq (sub_eq_zero.2 h)] at hq'
        exact absurd hq' (by norm_num)
    filter_upwards [h0] with q hq hq'
    rw [bend, if_neg (hq hq').not_lt, bendNear, if_neg h.not_lt, id]
  · filter_upwards [(continuous_apply 1).continuousAt.eventually_const_lt h] with q hq _
    rw [bend, if_neg hq.not_gt, bendNear, if_neg h.not_gt, id]

/-- The derivatives of the bendings by `c` and `-c` at corresponding points are inverse to each
other. -/
theorem fderiv_bendNear (c : ℝ) (hp : p ≠ 0) :
    (fderiv ℝ (bendNear (-c) (bend c p)) (bend c p)).comp (fderiv ℝ (bendNear c p) p) =
      .id ℝ _ := by
  by_cases h : p 1 < 0
  · have hb : bend c p = onRays (shear c) p := if_pos h
    have hp' : onRays (shear c) p ≠ 0 := fun h0 => by
      have := len_onRays (shear c) hp
      rw [h0] at this
      exact (len_pos hp).ne' (this.symm.trans (by simp [len]))
    have h1 := ((contDiffAt_onRays (shear (-c)) hp').differentiableAt (by simp)).hasFDerivAt.comp p
      ((contDiffAt_onRays (shear c) hp).differentiableAt (by simp)).hasFDerivAt
    have h2 : onRays (shear (-c)) ∘ onRays (shear c) =ᶠ[𝓝 p] id := by
      filter_upwards [isOpen_ne.mem_nhds hp] with q hq
      rw [Function.comp_apply, ← shear_symm, onRays_symm_onRays _ hq, id]
    rw [bendNear, if_pos ((bend_one_neg_iff c hp).2 h), bendNear, if_pos h, hb]
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id p)
  · rw [bendNear, if_neg (mt (bend_one_neg_iff c hp).1 h), bendNear, if_neg h, fderiv_id, fderiv_id]
    rfl

/-- The angles at which half-meridians meet in the poles play no part: whatever the orientations of
the strata, a sphere with four half-meridians is isomorphic to one whose last half-meridian has any
other direction between its neighbours. -/
theorem exists_sphereIso_fourMeridians (a b : ℝ)
    (S : OrientedStratification (fun _ => Unit) (Fin 3 → ℝ) (Fin 3 → ℝ))
    (hS : S.label = fourMeridians a) :
    ∃ T : OrientedStratification (fun _ => Unit) (Fin 3 → ℝ) (Fin 3 → ℝ),
      T.label = fourMeridians b ∧ S.SphereIso T := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by ring⟩
  have hc : ∀ p : Fin 3 → ℝ, p ≠ 0 → bend c (bend (-c) p) = p := fun p hp => by
    simpa using bend_neg_bend (-c) hp
  refine ⟨⟨fourMeridians (a + c), fun q => ExteriorAlgebra.map
    (fderiv ℝ (bendNear c (bend (-c) q)) (bend (-c) q)).toLinearMap (S.orient (bend (-c) q))⟩, rfl,
    bend c, bend (-c), isSphereMap_of_locally (continuousOn_bend c) (mapsTo_bend c) fun p hp => ?_,
    isSphereMap_of_locally (continuousOn_bend (-c)) (mapsTo_bend (-c)) fun p hp => ?_,
    fun p hp => bend_neg_bend c (ne_zero_of_mem_unitSphere hp),
    fun p hp => hc p (ne_zero_of_mem_unitSphere hp)⟩
  · have hp0 := ne_zero_of_mem_unitSphere hp
    refine ⟨by rw [hS]; exact fourMeridians_bend a c hp0, bendNear c p, contDiffAt_bendNear c hp0,
      ?_, ?_⟩
    · rw [hS]
      exact (eventually_bend_eq a c p).mono fun q hq _ => hq
    · dsimp only
      rw [bend_neg_bend c hp0]
  · have hp0 := ne_zero_of_mem_unitSphere hp
    have hb0 := ne_zero_of_mem_unitSphere (mapsTo_bend (-c) hp)
    refine ⟨?_, bendNear (-c) p, contDiffAt_bendNear (-c) hp0,
      (eventually_bend_eq (a + c) (-c) p).mono fun q hq _ => hq, ?_⟩
    · rw [hS]
      simpa using fourMeridians_bend (a + c) (-c) hp0
    · have h1 := fderiv_bendNear c hb0
      rw [hc p hp0] at h1
      have h2 := AlgHom.congr_fun (ExteriorAlgebra.map_comp_map
        (fderiv ℝ (bendNear c (bend (-c) p)) (bend (-c) p)).toLinearMap
        (fderiv ℝ (bendNear (-c) p) p).toLinearMap) (S.orient (bend (-c) p))
      have h3 : (fderiv ℝ (bendNear (-c) p) p).toLinearMap ∘ₗ
          (fderiv ℝ (bendNear c (bend (-c) p)) (bend (-c) p)).toLinearMap = LinearMap.id :=
        congrArg ContinuousLinearMap.toLinearMap h1
      rw [h3, ExteriorAlgebra.map_id] at h2
      exact h2.symm

end Angles

end OrientedStratification

section Models

open Set

/-- The positive point of the sphere `S⁰` has the second label, the negative point the first. -/
theorem orientedSphereZero_label {L : ℕ → Type*} (a b : L 0) :
    (orientedSphereZero a b).label (fun _ => 1) = ⟨0, b⟩ ∧
      (orientedSphereZero a b).label (fun _ => -1) = ⟨0, a⟩ := by
  constructor <;> simp [orientedSphereZero]

/-- The two points of the sphere `S⁰` have the signs of their coordinates. -/
theorem orientedSphereZero_orient {L : ℕ → Type*} (a b : L 0) :
    (orientedSphereZero a b).orient (fun _ => 1) = 1 ∧
      (orientedSphereZero a b).orient (fun _ => -1) = -1 := by
  constructor <;> simp [orientedSphereZero]

/-- The sphere `S⁰` determines the labels of its two points. -/
theorem orientedSphereZero_inj {L : ℕ → Type*} {a b a' b' : L 0}
    (h : orientedSphereZero a b = orientedSphereZero a' b') : a = a' ∧ b = b' := by
  have e y := congrArg (·.label y) h
  exact ⟨by simpa [orientedSphereZero, show ¬(0 : ℝ) < -1 by norm_num] using e fun _ => -1,
    by simpa [orientedSphereZero] using e fun _ => 1⟩

/-- In dimension one there are three local models: the interval without a point defect, and the
intervals with a positive and with a negative point defect. -/
theorem ncard_localNeighbourhoods_zero : (localNeighbourhoods 0).ncard = 3 := by
  have h (X Y : StratifiedModel (fun _ => PUnit) 1)
      (hXY : X.strat.label 0 ≠ Y.strat.label 0 ∨ X.strat.orient 0 ≠ Y.strat.orient 0) : X ≠ Y :=
    fun e => hXY.elim (fun h => h (e ▸ rfl)) fun h => h (e ▸ rfl)
  refine ncard_eq_three.2 ⟨_, _, _, h _ _ (Or.inl ?_), h _ _ (Or.inl ?_), h _ _ (Or.inr ?_), rfl⟩
  · simp [StratifiedModel.cylinder, StratifiedModel.cone, StratifiedModel.point]
  · simp [StratifiedModel.cylinder, StratifiedModel.cone, StratifiedModel.point]
  · simp only [StratifiedModel.cone, if_true]
    intro h1
    have h2 := (ExteriorAlgebra.algebraMap_leftInverse (R := ℝ) _).injective h1
    norm_num at h2

/-- A cylinder over an open local model is open. -/
theorem StratifiedModel.isOpen_cylinder {L : ℕ → Type*} {n : ℕ}
    {X : StratifiedModel (fun j => L (j + 1)) n} (h : IsOpen X.carrier) :
    IsOpen (cylinder X).carrier :=
  (h.preimage (continuous_pi fun i => continuous_apply i.castSucc)).inter
    (isOpen_Ioo.preimage (continuous_apply (Fin.last n)))

/-- A cone is open. -/
theorem StratifiedModel.isOpen_cone {L : ℕ → Type*} {n : ℕ}
    (S : OrientedStratification (fun j => L (j + 1)) (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)) (c : L 0)
    (ε : ℤˣ) : IsOpen (cone S c ε).carrier :=
  isOpen_lt (PiLp.continuous_toLp 2 _).norm continuous_const

/-- Every local neighbourhood is an open subset of its space. -/
theorem isOpen_carrier_of_mem_localNeighbourhoods {n : ℕ} {X} (hX : X ∈ localNeighbourhoods n) :
    IsOpen X.carrier := by
  induction n with
  | zero =>
    rcases hX with rfl | rfl | rfl
    exacts [StratifiedModel.isOpen_cylinder isOpen_univ, StratifiedModel.isOpen_cone _ _ _,
      StratifiedModel.isOpen_cone _ _ _]
  | succ n ih =>
    rcases hX with ⟨Y, hY, rfl⟩ | ⟨S, -, ε, rfl⟩
    exacts [StratifiedModel.isOpen_cylinder (ih hY), StratifiedModel.isOpen_cone _ _ _]

end Models

namespace DefectLevel

variable {n : ℕ} {D : (defectLevel n).Data}

/-- Every class of defect spheres is the class of a stratified sphere. -/
theorem exists_isRep (c : (defectLevel n).Sphere D) : ∃ S, (defectLevel n).IsRep D c S := by
  cases n with
  | zero => exact ⟨_, rfl⟩
  | succ n => obtain ⟨S, rfl⟩ := Quot.exists_rep c; exact ⟨S.1, S.2, rfl⟩

/-- A stratified sphere has at most one class. -/
theorem isRep_unique {c c' : (defectLevel n).Sphere D} {S}
    (h : (defectLevel n).IsRep D c S) (h' : (defectLevel n).IsRep D c' S) : c = c' := by
  cases n with
  | zero => exact Prod.ext_iff.2 (orientedSphereZero_inj (h.symm.trans h'))
  | succ n => exact h.2.symm.trans h'.2

/-- Two defect spheres have the same class exactly when they are isomorphic. -/
theorem isRep_iff_sphereIso {D : (defectLevel n).NextData} {c : (defectLevel (n + 1)).Sphere D}
    {S T} (hS : (defectLevel (n + 1)).IsRep D c S)
    (hT : T ∈ modelledSpheres ((defectLevel n).nextModels D)) :
    (defectLevel (n + 1)).IsRep D c T ↔ S.SphereIso T := by
  obtain ⟨hS, rfl⟩ := hS
  have h := ((OrientedStratification.equivalence_sphereIso.comap
    fun S : modelledSpheres ((defectLevel n).nextModels D) => S.1).quot_mk_eq_iff ⟨T, hT⟩ ⟨S, hS⟩)
  exact ⟨fun ⟨_, e⟩ => OrientedStratification.equivalence_sphereIso.symm (h.1 e),
    fun e => ⟨hT, h.2 (OrientedStratification.equivalence_sphereIso.symm e)⟩⟩

/-- A class of defect spheres has at most one dual. -/
theorem dual_unique {c c' c'' : (defectLevel n).Sphere D} (h : (defectLevel n).Dual D c c')
    (h' : (defectLevel n).Dual D c c'') : c' = c'' := by
  cases n with
  | zero => exact h.trans h'.symm
  | succ n =>
    obtain ⟨S, hS, e⟩ := exists_isRep c
    exact (h S hS e).2.symm.trans (h' S hS e).2

/-- The origin is a point of every local model. -/
theorem zero_mem_carrier {X} (hX : X ∈ (defectLevel n).models D) : (0 : Fin n → ℝ) ∈ X.carrier := by
  induction n with
  | zero => obtain ⟨x, ε, rfl⟩ := hX; trivial
  | succ n ih =>
    obtain ⟨Y, hY, rfl⟩ | ⟨x, ε, S, -, rfl⟩ := hX
    · exact ⟨ih hY, by simp⟩
    · simp [StratifiedModel.cone]

/-- Every local model is an open subset of its space. -/
theorem isOpen_carrier {X} (hX : X ∈ (defectLevel n).models D) : IsOpen X.carrier := by
  induction n with
  | zero => obtain ⟨x, ε, rfl⟩ := hX; exact isOpen_univ
  | succ n ih =>
    rcases hX with ⟨Y, hY, rfl⟩ | ⟨x, ε, S, -, rfl⟩
    exacts [StratifiedModel.isOpen_cylinder (ih hY), StratifiedModel.isOpen_cone _ _ _]

end DefectLevel
