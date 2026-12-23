/-
The model along the edge of a Whitney disc of two immersed planes.
-/
import Canon.Lemmas.DiscEmbedding.Dual.Thickening
import Canon.Lemmas.DiscEmbedding.LocalInverse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant

/-!
# The model along the edge of a Whitney disc

Two immersed planes cross at the ends of the segment `[-1, 1]` of both, with opposite signs.  At
a crossing a chart adds them up to a germ in which they are the axis and the parabola.  Along
either arc a thickening of its plane turns the two germs into germs which fix the plane, and as
the signs are opposite their normal derivatives have the same sign, so they extend along the
arc.  The two halves agree at the crossings.

## Main results

* `DiscEmbedding.exists_crossingSum`: a crossing as the sum of its planes in a chart.
* `DiscEmbedding.exists_normalGerm`: the germ between two thickenings of one plane.
* `DiscEmbedding.exists_arcPiece_or_conj`: germs at the ends of an arc extend along it.
* `DiscEmbedding.exists_edgeModel`: the model of the Whitney edge.
-/

open Set Function Filter Topology Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

section Parity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' 1 Y]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H'' Z] [IsManifold I'' 1 Z]

/-- A composite preserves orientation exactly when both factors do or both reverse it. -/
private theorem preservesAt_comp_parity {o : Orientation I X} {o' : Orientation I' Y}
    {o'' : Orientation I'' Z} {f : X → Y} {g : Y → Z} {x : X}
        (hgd : MDifferentiableAt I' I'' g (f x))
    (hfd : MDifferentiableAt I I' f x) (hgb : Bijective (mfderiv I' I'' g (f x)))
    (hfb : Bijective (mfderiv I I' f x)) :
    o.PreservesAt o'' (g ∘ f) x ↔ (o.PreservesAt o' f x ↔ o'.PreservesAt o'' g (f x)) := by
  rcases Orientation.preservesAt_or_neg o o' hfb with hf | hf <;>
    rcases Orientation.preservesAt_or_neg o' o'' hgb with hg | hg
  · exact iff_of_true (hg.comp hf hgd hfd) (iff_of_true hf hg)
  · refine iff_of_false (fun h => h.not_neg (hg.comp hf hgd hfd)) fun h => ?_
    exact (h.1 hf).not_neg hg
  · have hf' : (-o).PreservesAt o' f x := hf.of_neg_right
    refine iff_of_false (fun h => h.not_neg (hg.comp hf' hgd hfd).of_neg_left) fun h => ?_
    exact (h.2 hg).not_neg hf
  · have hg' : (-o').PreservesAt o'' g (f x) := hg.of_neg_right
    exact iff_of_true (hg'.comp hf hgd hfd)
      (iff_of_false (fun h => h.not_neg hf) fun h => h.not_neg hg)

end Parity

/-- The two planes of `ℂ × ℂ` in the coordinates along the axis. -/
private def axisEquiv : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x.1.re, x.2.re⟩, ⟨x.1.im, x.2.im⟩)
      invFun := fun x => (⟨x.1.re, x.2.re⟩, ⟨x.1.im, x.2.im⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp))
        (Complex.ext (by simp) (by simp)) }

/-- The coordinates along the parabola. -/
private def archCoords (x : ℂ × ℂ) : ℂ × ℂ :=
  (⟨x.1.re, x.2.im⟩, ⟨x.1.im - (1 - x.1.re ^ 2), x.2.re⟩)

/-- The inverse coordinates along the parabola. -/
private def archInv (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨p.1.re, p.2.re + (1 - p.1.re ^ 2)⟩, ⟨p.2.im, p.1.im⟩)

/-- The coordinates of the crossing planes near the point over `s`. -/
private def crossCoords (s : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (⟨x.1.re / Real.sqrt (1 - x.1.im), x.2.re⟩, ⟨s * Real.sqrt (1 - x.1.im), x.2.im⟩)

/-- A number with two smooth parts is smooth. -/
private theorem contDiffAt_complexMk {f g : ℂ × ℂ → ℝ} {x : ℂ × ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => (⟨f y, g y⟩ : ℂ)) x :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The four real coordinates are smooth. -/
private theorem contDiff_coordinates :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.re) ∧ ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.im) ∧
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.re) ∧ ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.im) :=
  ⟨Complex.reCLM.contDiff.comp contDiff_fst, Complex.imCLM.contDiff.comp contDiff_fst,
    Complex.reCLM.contDiff.comp contDiff_snd, Complex.imCLM.contDiff.comp contDiff_snd⟩

/-- The coordinates along the parabola are smooth both ways. -/
private theorem contDiff_arch : ContDiff ℝ ∞ archCoords ∧ ContDiff ℝ ∞ archInv := by
  obtain ⟨h1, h2, h3, h4⟩ := contDiff_coordinates
  exact ⟨contDiff_iff_contDiffAt.2 fun _ =>
      (contDiffAt_complexMk h1.contDiffAt h4.contDiffAt).prodMk
      (contDiffAt_complexMk (h2.sub (contDiff_const.sub (h1.pow 2))).contDiffAt h3.contDiffAt),
    contDiff_iff_contDiffAt.2 fun _ => (contDiffAt_complexMk h1.contDiffAt
      (h3.add (contDiff_const.sub (h1.pow 2))).contDiffAt).prodMk
      (contDiffAt_complexMk h4.contDiffAt h2.contDiffAt)⟩

/-- The coordinates of the crossing planes are a local diffeomorphism below height one. -/
private theorem isLocalDiffeomorphAt_crossCoords {s : ℝ} (hs : s ^ 2 = 1) {x : ℂ × ℂ}
    (hx : x.1.im < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (crossCoords s) x := by
  obtain ⟨h1, h2, h3, h4⟩ := contDiff_coordinates
  have hn : ∀ᶠ y : ℂ × ℂ in 𝓝 x, y.1.im < 1 := h2.continuous.continuousAt.eventually_lt_const hx
  refine isLocalDiffeomorphAt_of_leftInverse
    (g := fun p => (⟨p.1.re * (s * p.2.re), 1 - p.2.re ^ 2⟩, ⟨p.1.im, p.2.im⟩))
    (hn.mono fun y hy => ?_) ?_ (hn.mono fun y hy => ?_)
  · have hsqrt : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Real.sqrt (1 - p.1.im)) y :=
      (contDiffAt_const.sub h2.contDiffAt).sqrt (sub_pos.2 hy).ne'
    exact (contDiffAt_complexMk (h1.contDiffAt.div hsqrt (Real.sqrt_ne_zero'.2 (sub_pos.2 hy)))
      h3.contDiffAt).prodMk (contDiffAt_complexMk (contDiffAt_const.mul hsqrt) h4.contDiffAt)
  · exact ((contDiffAt_complexMk (h1.contDiffAt.mul (contDiffAt_const.mul h3.contDiffAt))
      (contDiffAt_const.sub (h3.contDiffAt.pow 2))).prodMk
      (contDiffAt_complexMk h2.contDiffAt h4.contDiffAt)).differentiableAt (by simp)
  · have hr := Real.sq_sqrt (sub_pos.2 hy).le
    have hr0 := Real.sqrt_ne_zero'.2 (sub_pos.2 hy)
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext rfl rfl)
    · show y.1.re / Real.sqrt (1 - y.1.im) * (s * (s * Real.sqrt (1 - y.1.im))) = y.1.re
      rw [← mul_assoc s, ← sq, hs, one_mul, div_mul_cancel₀ _ hr0]
    · show 1 - (s * Real.sqrt (1 - y.1.im)) ^ 2 = y.1.im
      rw [mul_pow, hs, hr]
      ring

/-- The reflection of the real part of the second plane has negative determinant. -/
private theorem reflection_det :
    LinearMap.det ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap (-Complex.conjAe.toLinearMap)) = -1 := by
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ, LinearMap.det_smul,
    Complex.finrank_real_complex, Complex.det_conjAe]
  norm_num

/-- Flipping one of three parities flips the parity of two. -/
private theorem parity_flip {P r c : Prop} (hr : ¬r) : ((c ↔ ¬P) ↔ ((c ↔ r) ↔ P)) := by
  by_cases hP : P <;> by_cases hc : c <;> simp [hP, hc, hr]

/-- A linear map fixing the first plane has the determinant of its normal part. -/
private theorem det_eq_det_normal (T : ℂ × ℂ →L[ℝ] ℂ × ℂ) (hT : ∀ a : ℂ, T (a, 0) = (a, 0)) :
    T.det = ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (T.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))).det := by
  let b := Complex.basisOneI
  show LinearMap.det (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.det _
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b]
  have h : LinearMap.toMatrix (b.prod b) (b.prod b) (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      Matrix.fromBlocks 1 ((LinearMap.toMatrix (b.prod b) (b.prod b)
          (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)).toBlocks₁₂) 0
        (LinearMap.toMatrix b b (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
          (T.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) : ℂ →ₗ[ℝ] ℂ)) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Matrix.toBlocks₁₂, Module.Basis.prod_apply,
        Matrix.one_apply, Finsupp.single_apply, hT, eq_comm]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- Near a crossing a chart adds the two planes up to one local diffeomorphism whose differential
is the sum of theirs. -/
theorem exists_crossingSum {f g : ℂ → M} (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ g) {a b : ℂ} (hab : f a = g b)
    (hint : (𝓡∂ 4).IsInteriorPoint (f a))
    (hbij : Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a b)) :
    ∃ Ψ : ℂ × ℂ → M, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Ψ (a, b) ∧
      (∀ᶠ σ in 𝓝 a, Ψ (σ, b) = f σ) ∧ (∀ᶠ σ in 𝓝 b, Ψ (a, σ) = g σ) ∧
      (∀ v, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b) v : EuclideanSpace ℝ (Fin 4)) =
        sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a b v) := by
  set φ := extChartAt (𝓡∂ 4) (f a)
  set S : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => φ (f p.1) + φ (g p.2) - φ (f a)
  set Ψ : ℂ × ℂ → M := fun p => φ.symm (S p)
  have hS0 : S (a, b) = φ (f a) := by simp [S, hab]
  have hmem : f a ∈ (chartAt (EuclideanHalfSpace 4) (f a)).source := mem_chart_source _ _
  have hS : ∀ᶠ p in 𝓝 ((a, b) : ℂ × ℂ),
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ S p := by
    have h1 : ∀ᶠ σ in 𝓝 a, f σ ∈ (chartAt (EuclideanHalfSpace 4) (f a)).source :=
      hf.continuous.continuousAt.eventually_mem ((chartAt _ (f a)).open_source.mem_nhds hmem)
    have h2 : ∀ᶠ σ in 𝓝 b, g σ ∈ (chartAt (EuclideanHalfSpace 4) (f a)).source :=
      hg.continuous.continuousAt.eventually_mem
        ((chartAt _ (f a)).open_source.mem_nhds (hab ▸ hmem))
    filter_upwards [h1.prod_nhds h2] with p hp
    refine ContMDiffAt.sub (ContMDiffAt.add ?_ ?_) contMDiffAt_const
    · exact ((contMDiffAt_extChartAt' hp.1).comp p.1 hf.contMDiffAt).comp p
        contDiff_fst.contMDiff.contMDiffAt
    · exact ((contMDiffAt_extChartAt' hp.2).comp p.2 hg.contMDiffAt).comp p
        contDiff_snd.contMDiff.contMDiffAt
  have hΨ : ∀ᶠ p in 𝓝 ((a, b) : ℂ × ℂ), ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Ψ p := by
    have ht : interior φ.target ∈ 𝓝 (S (a, b)) :=
      isOpen_interior.mem_nhds (hS0.symm ▸ ModelWithCorners.isInteriorPoint_iff.1 hint)
    filter_upwards [hS, hS.self_of_nhds.continuousAt.eventually_mem ht] with p hp hp'
    exact ((contMDiffOn_extChartAt_symm (f a)).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hp')).comp p hp
  have hfst : ∀ᶠ σ in 𝓝 a, Ψ (σ, b) = f σ :=
    (hf.continuous.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := 𝓡∂ 4) (f a))).mono
      fun σ hσ => by simp [Ψ, S, ← hab, φ.left_inv hσ]
  have hsrc : φ.source ∈ 𝓝 (g b) := by
    rw [← hab]
    exact extChartAt_source_mem_nhds (I := 𝓡∂ 4) (f a)
  have hsnd : ∀ᶠ σ in 𝓝 b, Ψ (a, σ) = g σ :=
    (hg.continuous.continuousAt.eventually_mem hsrc).mono
      fun σ hσ => by simp [Ψ, S, φ.left_inv hσ]
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b) :=
      hΨ.self_of_nhds.mdifferentiableAt (by simp)
  have hl : ∀ u : ℂ, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b) (u, (0 : ℂ)) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) f a u := fun u => by
    have hi : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun σ : ℂ => (σ, b)) a
        (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
      hasMFDerivAt_iff_hasFDerivAt.2
        (((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)).congr_fderiv rfl)
    have h := ((hd.hasMFDerivAt.comp a hi).congr_of_eventuallyEq
      (hfst.mono fun σ hσ => hσ.symm)).mfderiv
    rw [h]
    rfl
  have hr : ∀ u : ℂ, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b) ((0 : ℂ), u) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) g b u := fun u => by
    have hi : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun σ : ℂ => (a, σ)) b
        (ContinuousLinearMap.inr ℝ ℂ ℂ) :=
      hasMFDerivAt_iff_hasFDerivAt.2
        (((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)).congr_fderiv rfl)
    have h := ((hd.hasMFDerivAt.comp b hi).congr_of_eventuallyEq
      (hsnd.mono fun σ hσ => hσ.symm)).mfderiv
    rw [h]
    rfl
  have hsum : ∀ v, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b) v : EuclideanSpace ℝ (Fin 4)) =
      sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a b v := fun v => by
    let L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b)
    have key : ∀ u : ℂ × ℂ, L u = L (u.1, 0) + L (0, u.2) := fun u => by
      rw [← map_add]
      exact congrArg L (by simp)
    exact (key v).trans (congrArg₂ (· + ·) (hl v.1) (hr v.2))
  refine ⟨Ψ, isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hΨ ?_, hfst, hsnd, hsum⟩
  exact (show (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, b) : ℂ × ℂ → _) =
    sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a b from funext hsum) ▸ hbij

variable [T2Space M] {o : Orientation (𝓡∂ 4) M}
  {w : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}

/-- A map of the model keeps an orientation of the model exactly where the determinant of its
derivative is positive. -/
private theorem preservesAt_ofModel_iff_det_pos {G : ℂ × ℂ → ℂ × ℂ}
    {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} {p : ℂ × ℂ} (hT : HasFDerivAt G T p) :
    (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) w).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) w) G p ↔
        0 < T.det := by
  have hd : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) G p = T := mfderiv_eq_fderiv.trans hT.fderiv
  constructor
  · rintro ⟨B, hB, hBo⟩
    let B' : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := B
    have hBT : (B' : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) :=
      LinearMap.ext fun v => (hB v).trans (by rw [hd]; rfl)
    show 0 < LinearMap.det (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
    rw [← hBT]
    exact (Orientation.PreservesAt.reindex_map_eq_self_iff B' B'.finrank_eq w).1 hBo
  · intro hpos
    let B' : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ :=
      LinearMap.equivOfDetNeZero (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) (ne_of_gt hpos)
    refine ⟨B', fun v => ?_, (Orientation.PreservesAt.reindex_map_eq_self_iff B' _ w).2 hpos⟩
    rw [hd]
    rfl

omit [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- Two local diffeomorphisms at a point of the first plane which agree on it differ by a germ
which fixes the plane and is regular in its normal direction. -/
theorem exists_normalGerm {F H : ℂ × ℂ → M} {z : ℂ}
    (hFp : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ F (z, 0))
    (hH : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H (z, 0))
    (heq : ∀ᶠ x in 𝓝 (z, (0 : ℂ)), x.2 = 0 → H x = F x) :
    ∃ (G : ℂ × ℂ → ℂ × ℂ) (A : ℂ →L[ℝ] ℂ),
      (∀ᶠ x in 𝓝 (z, (0 : ℂ)), ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x)) ∧
      (F ∘ G =ᶠ[𝓝 (z, (0 : ℂ))] H) ∧ HasFDerivAt (fun n => (G (z, n)).2) A 0 ∧ A.det ≠ 0 := by
  set p : ℂ × ℂ := (z, (0 : ℂ))
  have hHp : H p = F p := heq.self_of_nhds rfl
  obtain ⟨Φ, hΦ, hΦe⟩ := hFp.localInverse_isLocalDiffeomorphAt
  have htend : Tendsto H (𝓝 p) (𝓝 (F p)) := hHp ▸ hH.contMDiffAt.continuousAt
  have hinv : IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ hFp.localInverse (H p) := by
    rw [hHp]
    exact ⟨Φ, hΦ, hΦe⟩
  set G := hFp.localInverse ∘ H with hGdef
  have hGl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ G p :=
      IsLocalDiffeomorphAt.comp _ _ hH hinv
  have hFG : F ∘ G =ᶠ[𝓝 p] H :=
    htend.eventually hFp.localInverse_eventuallyEq_right
  have hGp : G p = p := by
    rw [hGdef, comp_apply, hHp]
    exact hFp.localInverse_eventuallyEq_left.self_of_nhds
  have hGfix : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x) := by
    obtain ⟨U, hU, hUe⟩ := hGl
    filter_upwards [U.open_source.mem_nhds hU, heq, hFp.localInverse_eventuallyEq_left]
      with x hxU hxH hxF
    refine ⟨contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt ⟨U, hxU, hUe⟩),
      fun h0 => ?_⟩
    rw [hGdef, comp_apply, hxH h0]
    exact hxF
  set T := fderiv ℝ G p
  have hTd : HasFDerivAt G T p := (hGfix.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hT : ∀ a : ℂ, T (a, 0) = (a, 0) := fun a => by
    have hl : HasFDerivAt (fun σ : ℂ => (σ, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) z :=
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).congr_fderiv rfl
    have he : (fun σ : ℂ => G (σ, 0)) =ᶠ[𝓝 z] fun σ => (σ, 0) :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hGfix).mono
        fun σ h => h.2 rfl
    exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L a)
      (((hTd.comp (f := fun σ : ℂ => (σ, (0 : ℂ))) _ hl).congr_of_eventuallyEq he.symm).unique hl)
  set A := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (T.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hA : HasFDerivAt (fun n => (G (z, n)).2) A 0 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hTd).comp (f := fun n : ℂ => (z, n))
      0 (((hasFDerivAt_const z (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).congr_fderiv rfl)
  have hTb : Bijective T := by
    have h := (hGl.mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [show T = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) G p from (mfderiv_eq_fderiv).symm]
  have hdetT : T.det = A.det := det_eq_det_normal T hT
  have hT0 : T.det ≠ 0 := fun h0 => by
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero (f := (T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) h0
    rw [LinearMap.ker_eq_bot.2 hTb.1] at hlt
    exact lt_irrefl _ hlt
  exact ⟨G, A, hGfix, hFG, hA, hdetT ▸ hT0⟩

/-- Along an arc of an immersed plane two germs at the ends which are the plane on it extend to
local diffeomorphisms along the arc which are the plane on it, possibly after the conjugation of
the fibres of the second. -/
theorem exists_arcPiece_or_conj {f : ℂ → M} (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) f x))
    (hint : ∀ x, (𝓡∂ 4).IsInteriorPoint (f x)) {H₁ H₂ : ℂ × ℂ → M}
    (h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H₁ (-1, 0))
    (h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H₂ (1, 0))
    (hf₁ : ∀ᶠ x in 𝓝 ((-1 : ℂ), (0 : ℂ)), x.2 = 0 → H₁ x = f x.1)
    (hf₂ : ∀ᶠ x in 𝓝 ((1 : ℂ), (0 : ℂ)), x.2 = 0 → H₂ x = f x.1) :
    ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, (L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = Complex.conjLIE) ∧
      ∃ K : ℂ × ℂ → M, K =ᶠ[𝓝 ((-1 : ℂ), (0 : ℂ))] H₁ ∧
        K =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] (fun x => H₂ (x.1, L x.2)) ∧
      ∀ t : ℝ, t ∈ Icc (-1) 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K ((t : ℂ), (0 : ℂ)) ∧
        K ((t : ℂ), (0 : ℂ)) = f t ∧
        ∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), x.2 = 0 → K x = f x.1 := by
  obtain ⟨F, N, hN, hsub, hF, -, hF0⟩ := exists_localDiffeomorph_thickening
    ((𝓡∂ 4).isOpen_interior (M := M) (n := ∞) (by simp)) Subset.rfl hint
        fun x _ => ⟨hf.contMDiffAt, himm x⟩
  have hball : ∀ t : ℝ, t ∈ Icc (-1) 1 → (t : ℂ) ∈ ball (0 : ℂ) 2 := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le.2 ht]
  have hseg : ∀ t : ℝ, t ∈ Icc (-1) 1 → ((t : ℂ), (0 : ℂ)) ∈ N := fun t ht =>
    hsub ⟨hball t ht, rfl⟩
  -- at an end, the germ in the thickening
  have hgerm : ∀ (t : ℝ) (H : ℂ × ℂ → M), t ∈ Icc (-1) 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H ((t : ℂ), (0 : ℂ)) →
      (∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), x.2 = 0 → H x = f x.1) →
      ∃ (G : ℂ × ℂ → ℂ × ℂ) (A : ℂ →L[ℝ] ℂ),
        (∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x)) ∧
        (F ∘ G =ᶠ[𝓝 ((t : ℂ), (0 : ℂ))] H) ∧ HasFDerivAt (fun n => (G ((t : ℂ), n)).2) A 0 ∧
        A.det ≠ 0 := fun t H ht hH hHf => by
    refine exists_normalGerm (hF _ (hseg t ht)) hH ?_
    filter_upwards [hHf, (isOpen_ball.prod isOpen_univ).mem_nhds
      (show ((t : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ (univ : Set ℂ) from ⟨hball t ht, mem_univ _⟩)]
      with x hx hxb h0
    rw [hx h0, show x = (x.1, 0) from Prod.ext rfl h0]
    exact (hF0 _ hxb.1).symm
  obtain ⟨G₁, A₁, hG₁, hFG₁, hA₁, hA₁0⟩ := hgerm (-1) H₁ (by norm_num)
    (by simpa using h₁) (by simpa using hf₁)
  obtain ⟨G₂, A₂, hG₂, hFG₂, hA₂, hA₂0⟩ := hgerm 1 H₂ (by norm_num)
    (by simpa using h₂) (by simpa using hf₂)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hG₁ hG₂ hA₁ hA₂ hFG₁ hFG₂
  obtain ⟨L, hL, hsgn⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
      (L = LinearIsometryEquiv.refl ℝ ℂ ∨ L = Complex.conjLIE) ∧
        0 < A₁.det * (A₂.det * LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hA₁0 hA₂0) with h | h
    · refine ⟨Complex.conjLIE, Or.inr rfl, ?_⟩
      rw [Complex.det_conjLIE]
      linarith
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, Or.inl rfl, by simpa using h⟩
  have hR : ContinuousAt (fun x : ℂ × ℂ => (x.1, L x.2)) ((1 : ℂ), (0 : ℂ)) :=
    (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousAt
  have hR1 : Tendsto (fun x : ℂ × ℂ => (x.1, L x.2)) (𝓝 ((1 : ℂ), (0 : ℂ)))
      (𝓝 ((1 : ℂ), (0 : ℂ))) := by simpa [ContinuousAt] using hR
  set l : ℂ →L[ℝ] ℂ := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hG₂' : ∀ᶠ x in 𝓝 ((1 : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ (fun x => G₂ (x.1, L x.2)) x ∧
      (x.2 = 0 → G₂ (x.1, L x.2) = x) := (hR1.eventually hG₂).mono fun x hx =>
    ⟨hx.1.comp x (contDiff_fst.prodMk (l.contDiff.comp contDiff_snd)).contDiffAt, fun h0 => by
      rw [hx.2 (by simp [h0]), h0, map_zero]
      exact Prod.ext rfl h0.symm⟩
  have hA₂' : HasFDerivAt (fun n => (G₂ (1, L n)).2) (A₂.comp l) 0 :=
    HasFDerivAt.comp (g := fun n => (G₂ (1, n)).2) (f := fun n => L n) (0 : ℂ)
      (by simpa using hA₂) l.hasFDerivAt
  obtain ⟨K, hK₁, hK₂, hK⟩ := exists_blend hG₁ hG₂' hA₁ hA₂' (by
    rw [show (A₂.comp l).det = A₂.det * LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) from
      LinearMap.det_comp _ _]
    exact hsgn)
  refine ⟨L, hL, F ∘ K, (hK₁.fun_comp F).trans hFG₁,
    (hK₂.fun_comp F).trans (hR1.eventually hFG₂), fun t ht => ?_⟩
  obtain ⟨hl, hfix⟩ := hK t ht
  have hKt : K ((t : ℂ), (0 : ℂ)) = ((t : ℂ), (0 : ℂ)) := hfix.self_of_nhds.2 rfl
  refine ⟨IsLocalDiffeomorphAt.comp _ _ hl (hKt.symm ▸ hF _ (hseg t ht)), ?_, ?_⟩
  · rw [comp_apply, hKt, hF0 _ (hball t ht)]
  · filter_upwards [hfix, (isOpen_ball.prod isOpen_univ).mem_nhds
      (show ((t : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ (univ : Set ℂ) from ⟨hball t ht, mem_univ _⟩)]
      with x hx hxb h0
    rw [comp_apply, hx.2 h0, show x = (x.1, 0) from Prod.ext rfl h0]
    exact hF0 _ hxb.1

/-- Along an arc of an immersed plane two germs at the ends, which are the plane on it and carry
the orientation alike, extend to local diffeomorphisms along the arc which are the plane on it. -/
private theorem exists_arcPiece {f : ℂ → M} (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) f x))
    (hint : ∀ x, (𝓡∂ 4).IsInteriorPoint (f x)) {H₁ H₂ : ℂ × ℂ → M}
    (h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H₁ (-1, 0))
    (h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H₂ (1, 0))
    (hf₁ : ∀ᶠ x in 𝓝 ((-1 : ℂ), (0 : ℂ)), x.2 = 0 → H₁ x = f x.1)
    (hf₂ : ∀ᶠ x in 𝓝 ((1 : ℂ), (0 : ℂ)), x.2 = 0 → H₂ x = f x.1)
    (hor : (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) w).PreservesAt o H₁ (-1, 0) ↔
      (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) w).PreservesAt o H₂ (1, 0)) :
    ∃ K : ℂ × ℂ → M, K =ᶠ[𝓝 ((-1 : ℂ), (0 : ℂ))] H₁ ∧ K =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] H₂ ∧
      ∀ t : ℝ, t ∈ Icc (-1) 1 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K ((t : ℂ), (0 : ℂ)) ∧
        K ((t : ℂ), (0 : ℂ)) = f t ∧
        ∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), x.2 = 0 → K x = f x.1 := by
  obtain ⟨L, hL, K, hK₁, hK₂, hK⟩ := exists_arcPiece_or_conj hf himm hint h₁ h₂ hf₁ hf₂
  rcases hL with rfl | rfl
  · exact ⟨K, hK₁, by simpa using hK₂, hK⟩
  exfalso
  set W := Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) w
  set U := (fun t : ℝ => ((t : ℂ), (0 : ℂ))) '' Icc (-1) 1
  have hU : IsPreconnected U := isPreconnected_Icc.image _
    (by fun_prop : Continuous fun t : ℝ => ((t : ℂ), (0 : ℂ))).continuousOn
  have hl : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ K x := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hK t ht).1
  have hm : ((-1 : ℂ), (0 : ℂ)) ∈ U := ⟨-1, by norm_num, by simp⟩
  have hp : ((1 : ℂ), (0 : ℂ)) ∈ U := ⟨1, by norm_num, by simp⟩
  let R : (ℂ × ℂ) →L[ℝ] ℂ × ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap Complex.conjAe.toLinearMap)
  have hR1 : R ((1 : ℂ), (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) := Prod.ext rfl (map_zero Complex.conjAe)
  have hdet : R.det = -1 := by
    show LinearMap.det ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap Complex.conjAe.toLinearMap) = -1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, Complex.det_conjAe]
  have hR : ¬ W.PreservesAt W (fun x => R x) ((1 : ℂ), (0 : ℂ)) := by
    rw [preservesAt_ofModel_iff_det_pos R.hasFDerivAt, hdet]
    norm_num
  have hRb : Bijective R :=
    ⟨fun u v h => Prod.ext (congrArg Prod.fst h :)
        (Complex.conjAe.injective (congrArg Prod.snd h :)),
      fun v => ⟨(v.1, (starRingEnd ℂ) v.2), Prod.ext rfl (by simp [R])⟩⟩
  have hpar := preservesAt_comp_parity (o := W) (o' := W) (o'' := o) (f := fun x => R x)
    (g := H₂) (x := ((1 : ℂ), (0 : ℂ))) (hR1.symm ▸ h₂.mdifferentiableAt (by simp))
    R.differentiableAt.mdifferentiableAt
    (hR1.symm ▸ (h₂.mfderivToContinuousLinearEquiv (by simp)).bijective)
    (by
      rw [mfderiv_eq_fderiv, show (fun x => R x) = ⇑R from rfl, R.fderiv]
      exact hRb)
  rw [hR1] at hpar
  have h1 : W.PreservesAt o K (-1, 0) ↔ W.PreservesAt o H₁ (-1, 0) :=
    ⟨fun h => h.congr_of_eventuallyEq hK₁, fun h => h.congr_of_eventuallyEq hK₁.symm⟩
  have h2 : W.PreservesAt o K (1, 0) ↔ W.PreservesAt o (H₂ ∘ fun x => R x) (1, 0) :=
    ⟨fun h => h.congr_of_eventuallyEq hK₂, fun h => h.congr_of_eventuallyEq hK₂.symm⟩
  have h3 : W.PreservesAt o K (-1, 0) ↔ W.PreservesAt o K (1, 0) :=
    ⟨fun h => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hU hl hm hp,
      fun h => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hU hl hp hm⟩
  rw [h1, h2, hpar, iff_false_left hR, hor] at h3
  exact iff_not_self h3

/-- **The model along the edge of a Whitney disc.**  Two immersed planes in the interior which
cross at `-1` and at `1` of both, with opposite signs, have a local diffeomorphism of a
neighbourhood of the Whitney edge which carries the first sheet to the first plane near the
segment and the second sheet to the second plane near the parabola. -/
theorem exists_edgeModel (o : Orientation (𝓡∂ 4) M) {f g : ℂ → M}
    (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f) (hg : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ g)
    (hfi : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) f x))
    (hgi : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) g x))
    (hfint : ∀ x, (𝓡∂ 4).IsInteriorPoint (f x)) (hgint : ∀ x, (𝓡∂ 4).IsInteriorPoint (g x))
    (oc oc' : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))
    (hne : intersectionSign (Orientation.ofModel 𝓘(ℝ, ℂ) oc) (Orientation.ofModel 𝓘(ℝ, ℂ) oc') o
      f g 1 1 ≠ 0)
    (hopp : intersectionSign (Orientation.ofModel 𝓘(ℝ, ℂ) oc) (Orientation.ofModel 𝓘(ℝ, ℂ) oc') o
      f g (-1) (-1) = -intersectionSign (Orientation.ofModel 𝓘(ℝ, ℂ) oc)
        (Orientation.ofModel 𝓘(ℝ, ℂ) oc') o f g 1 1) :
    ∃ (Θ : ℂ × ℂ → M) (N : Set (ℂ × ℂ)), IsOpen N ∧ whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ N ∧
      (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z ∧ (𝓡∂ 4).IsInteriorPoint (Θ z)) ∧
      (∀ s : ℝ, s ∈ Icc (-1) 1 → Θ ((s : ℂ), 0) = f s ∧ Θ (⟨s, 1 - s ^ 2⟩, 0) = g s ∧
        (∀ᶠ p in 𝓝 (((s : ℂ), 0) : ℂ × ℂ), p ∈ sheet → Θ p = f ⟨p.1.re, p.2.re⟩) ∧
        ∀ᶠ p in 𝓝 (((⟨s, 1 - s ^ 2⟩ : ℂ), 0) : ℂ × ℂ), p ∈ sheet' →
          Θ p = g ⟨p.1.re, p.2.im⟩) := by
  classical
  set w := _root_.Orientation.prod oc oc' with hw
  set W := Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) w
  have hne' : intersectionSign (Orientation.ofModel 𝓘(ℝ, ℂ) oc) (Orientation.ofModel 𝓘(ℝ, ℂ) oc')
      o f g (-1) (-1) ≠ 0 := by rw [hopp]; exact neg_ne_zero.2 hne
  obtain ⟨hfg, hb⟩ := intersectionSign_ne_zero_iff.1 hne
  obtain ⟨hfg', hb'⟩ := intersectionSign_ne_zero_iff.1 hne'
  obtain ⟨Ψp, hΨp, hΨpf, hΨpg, hΨpd⟩ := exists_crossingSum hf hg hfg (hfint _) hb
  obtain ⟨Ψm, hΨm, hΨmf, hΨmg, hΨmd⟩ := exists_crossingSum hf hg hfg' (hfint _) hb'
  -- the sign of a crossing is the parity of its sum
  have hsign : ∀ (a : ℂ) (Ψ : ℂ × ℂ → M), f a = g a → Ψ (a, a) = f a →
      Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a a) →
      (∀ v, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Ψ (a, a) v : EuclideanSpace ℝ (Fin 4)) =
        sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a a v) →
      (W.PreservesAt o Ψ (a, a) ↔ intersectionSign (Orientation.ofModel 𝓘(ℝ, ℂ) oc)
        (Orientation.ofModel 𝓘(ℝ, ℂ) oc') o f g a a = 1) := by
    intro a Ψ he hΨa hbij hd
    unfold intersectionSign
    rw [dif_pos ⟨he, hbij⟩]
    set L := LinearEquiv.ofBijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4) f g a a) hbij
    have ho : (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) from o.toFun (Ψ (a, a))) =
        o.toFun (f a) := by rw [hΨa]
    constructor
    · rintro ⟨B, hB, hBo⟩
      have hBL : (show (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from B) = L :=
        LinearEquiv.ext fun v => (hB v).trans (hd v)
      rw [if_pos]
      rw [← hBL, ← ho]
      exact hBo
    · intro h1
      split_ifs at h1 with h2
      exact ⟨L, fun v => (hd v).symm, h2.trans ho.symm⟩
  have hvp : Ψp (1, 1) = f 1 := hΨpf.self_of_nhds
  have hvm : Ψm (-1, -1) = f (-1) := hΨmf.self_of_nhds
  have hΨor : W.PreservesAt o Ψp (1, 1) ↔ ¬ W.PreservesAt o Ψm (-1, -1) := by
    rw [hsign 1 Ψp hfg hvp hb hΨpd, hsign (-1) Ψm hfg' hvm hb' hΨmd, hopp]
    rcases intersectionSign_mem (Orientation.ofModel 𝓘(ℝ, ℂ) oc)
      (Orientation.ofModel 𝓘(ℝ, ℂ) oc') o f g 1 1 with h | h | h
    · simp [h]
    · simp [h]
    · exact absurd h hne
  -- the germs at the crossings
  have hcs : ∀ s : ℝ, s ^ 2 = 1 → crossCoords s ((s : ℂ), (0 : ℂ)) = ((s : ℂ), (s : ℂ)) :=
    fun s hs => Prod.ext (Complex.ext (by simp [crossCoords]) rfl)
      (Complex.ext (by simp [crossCoords]) rfl)
  have hcl : ∀ (s t : ℝ), s ^ 2 = 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (crossCoords s) ((t : ℂ), (0 : ℂ)) :=
          fun s t hs =>
    isLocalDiffeomorphAt_crossCoords hs (by simp)
  set Φp : ℂ × ℂ → M := Ψp ∘ crossCoords 1
  set Φm : ℂ × ℂ → M := Ψm ∘ crossCoords (-1)
  have h1p : crossCoords 1 (1, 0) = (1, 1) := by simpa using hcs 1 (by norm_num)
  have h1m : crossCoords (-1) (-1, 0) = (-1, -1) := by simpa using hcs (-1) (by norm_num)
  have hc1p : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (crossCoords 1) (1, 0) := by
    simpa using hcl 1 1 (by norm_num)
  have hc1m : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (crossCoords (-1)) (-1, 0) := by
    simpa using hcl (-1) (-1) (by norm_num)
  have hΦp : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Φp (1, 0) :=
    IsLocalDiffeomorphAt.comp _ _ hc1p (h1p.symm ▸ hΨp)
  have hΦm : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Φm (-1, 0) :=
    IsLocalDiffeomorphAt.comp _ _ hc1m (h1m.symm ▸ hΨm)
  have hΦor : W.PreservesAt o Φp (1, 0) ↔ W.PreservesAt o Φm (-1, 0) := by
    let R : (ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
      LinearMap.toContinuousLinearMap
          ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap (-Complex.conjAe.toLinearMap))
    have hRneg : ∀ z, ¬ W.PreservesAt W (fun x => R x) z := fun z => by
      rw [preservesAt_ofModel_iff_det_pos R.hasFDerivAt]
      show ¬ 0 < LinearMap.det
        ((LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap (-Complex.conjAe.toLinearMap))
      rw [reflection_det]
      norm_num
    have hRbij : Bijective R :=
      ⟨fun u v h => Prod.ext (congrArg Prod.fst h :)
          (Complex.conjAe.injective (neg_injective (congrArg Prod.snd h :))),
        fun v => ⟨(v.1, -(starRingEnd ℂ) v.2), Prod.ext rfl (by simp [R])⟩⟩
    have hRb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun x => R x) z) := fun z => by
      rw [mfderiv_eq_fderiv, show (fun x => R x) = ⇑R from rfl, R.fderiv]
      exact hRbij
    have hconst : W.PreservesAt W (crossCoords 1) (-1, 0) ↔
        W.PreservesAt W (crossCoords 1) (1, 0) := by
      set U := (fun t : ℝ => ((t : ℂ), (0 : ℂ))) '' Icc (-1) 1
      have hU : IsPreconnected U := isPreconnected_Icc.image _
        (by fun_prop : Continuous fun t : ℝ => ((t : ℂ), (0 : ℂ))).continuousOn
      have hl : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (crossCoords 1) x := by
        rintro _ ⟨t, -, rfl⟩
        exact hcl 1 t (by norm_num)
      have h1 : ((1 : ℂ), (0 : ℂ)) ∈ U := ⟨1, by norm_num, by simp⟩
      have h2 : ((-1 : ℂ), (0 : ℂ)) ∈ U := ⟨-1, by norm_num, by simp⟩
      exact ⟨fun h => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hU hl h2 h1,
        fun h => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hU hl h1 h2⟩
    have heq : (fun x => R x) ∘ crossCoords 1 = crossCoords (-1) := funext fun x => by
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [R, crossCoords]
    have hc1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (crossCoords 1) (-1, 0) := by
      simpa using hcl 1 (-1) (by norm_num)
    have hflip := preservesAt_comp_parity (o := W) (o' := W) (o'' := W) (f := crossCoords 1)
      (g := fun x => R x) (x := ((-1 : ℂ), (0 : ℂ))) R.differentiableAt.mdifferentiableAt
      (hc1.mdifferentiableAt (by simp)) (hRb _)
      (hc1.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [heq] at hflip
    have hp := preservesAt_comp_parity (o := W) (o' := W) (o'' := o) (f := crossCoords 1) (g := Ψp)
      (x := ((1 : ℂ), (0 : ℂ))) (h1p.symm ▸ hΨp.mdifferentiableAt (by simp))
      (hc1p.mdifferentiableAt (by simp))
      (h1p.symm ▸ (hΨp.mfderivToContinuousLinearEquiv (by simp)).bijective)
      (hc1p.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hm := preservesAt_comp_parity (o := W) (o' := W) (o'' := o) (f := crossCoords (-1))
      (g := Ψm) (x := ((-1 : ℂ), (0 : ℂ))) (h1m.symm ▸ hΨm.mdifferentiableAt (by simp))
      (hc1m.mdifferentiableAt (by simp))
      (h1m.symm ▸ (hΨm.mfderivToContinuousLinearEquiv (by simp)).bijective)
      (hc1m.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [h1p] at hp
    rw [h1m] at hm
    have hR := hRneg (crossCoords 1 (-1, 0))
    show W.PreservesAt o (Ψp ∘ crossCoords 1) (1, 0) ↔
        W.PreservesAt o (Ψm ∘ crossCoords (-1)) (-1, 0)
    rw [hp, hm, hflip, hΨor, hconst]
    exact parity_flip hR
  -- the two planes in the germs
  have hsheet : ∀ (s : ℝ) (Ψ : ℂ × ℂ → M), s ^ 2 = 1 → (∀ᶠ σ in 𝓝 (s : ℂ), Ψ (σ, (s : ℂ)) = f σ) →
      (∀ᶠ σ in 𝓝 (s : ℂ), Ψ ((s : ℂ), σ) = g σ) →
      (∀ᶠ p in 𝓝 ((s : ℂ), (0 : ℂ)), p ∈ sheet →
        Ψ (crossCoords s p) = f ⟨p.1.re, p.2.re⟩) ∧
      ∀ᶠ p in 𝓝 ((s : ℂ), (0 : ℂ)), p ∈ sheet' → Ψ (crossCoords s p) = g ⟨p.1.re, p.2.im⟩ := by
    intro s Ψ hs hΨf hΨg
    obtain ⟨h1, -, h3, h4⟩ := contDiff_coordinates
    have hc : ∀ (φ : ℂ × ℂ → ℝ), Continuous φ → φ ((s : ℂ), (0 : ℂ)) = 0 →
        Tendsto (fun p : ℂ × ℂ => (⟨p.1.re, φ p⟩ : ℂ)) (𝓝 ((s : ℂ), (0 : ℂ))) (𝓝 (s : ℂ)) := by
      intro φ hφ h0
      have h := (Complex.equivRealProdCLM.symm.continuous.comp
        (h1.continuous.prodMk hφ)).tendsto ((s : ℂ), (0 : ℂ))
      have e : (s : ℂ) = Complex.equivRealProdCLM.symm (((s : ℂ), (0 : ℂ)).1.re,
          φ ((s : ℂ), (0 : ℂ))) := Complex.ext (by simp) (by simp [h0])
      exact h.mono_right (le_of_eq (congrArg 𝓝 e.symm))
    constructor
    · filter_upwards [(hc _ h3.continuous rfl).eventually hΨf] with p hp hsh
      have : crossCoords s p = (⟨p.1.re, p.2.re⟩, (s : ℂ)) := Prod.ext
        (Complex.ext (by simp [crossCoords, hsh.1]) rfl)
        (Complex.ext (by simp [crossCoords, hsh.1]) (by simpa [crossCoords] using hsh.2))
      rw [this]
      exact hp
    · have hpos : ∀ᶠ p : ℂ × ℂ in 𝓝 ((s : ℂ), (0 : ℂ)), 0 < s * p.1.re :=
        (continuous_const.mul h1.continuous).continuousAt.eventually_const_lt
          (by simp [← sq, hs])
      filter_upwards [(hc _ h4.continuous rfl).eventually hΨg, hpos] with p hp hsp hsh
      have hsq : Real.sqrt (1 - p.1.im) = s * p.1.re := by
        rw [hsh.1, show 1 - (1 - p.1.re ^ 2) = (s * p.1.re) ^ 2 by rw [mul_pow, hs]; ring,
          Real.sqrt_sq hsp.le]
      have hre : p.1.re ≠ 0 := fun h0 => by simp [h0] at hsp
      have : crossCoords s p = ((s : ℂ), ⟨p.1.re, p.2.im⟩) := Prod.ext
        (Complex.ext (by
          show p.1.re / Real.sqrt (1 - p.1.im) = s
          rw [hsq, div_eq_iff (mul_ne_zero (fun h0 => by simp [h0] at hs) hre), ← mul_assoc,
            ← sq, hs, one_mul]) (by simpa [crossCoords] using hsh.2))
        (Complex.ext (by
          show s * Real.sqrt (1 - p.1.im) = p.1.re
          rw [hsq, ← mul_assoc, ← sq, hs, one_mul]) rfl)
      rw [this]
      exact hp
  have hsp := hsheet 1 Ψp (by norm_num) (by simpa using hΨpf) (by simpa using hΨpg)
  have hsm := hsheet (-1) Ψm (by norm_num) (by simpa using hΨmf) (by simpa using hΨmg)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hsp hsm
  -- along a path of coordinates a piece of the model
  have hpiece : ∀ (C D : ℂ × ℂ → ℂ × ℂ), ContDiff ℝ ∞ C → ContDiff ℝ ∞ D →
      (∀ x, D (C x) = x) → (∀ x, C (D x) = x) → D (-1, 0) = (-1, 0) → D (1, 0) = (1, 0) →
      ∀ h : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ h →
      (∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) h x)) → (∀ x, (𝓡∂ 4).IsInteriorPoint (h x)) →
      (∀ᶠ y in 𝓝 ((-1 : ℂ), (0 : ℂ)), y.2 = 0 → Φm (D y) = h y.1) →
      (∀ᶠ y in 𝓝 ((1 : ℂ), (0 : ℂ)), y.2 = 0 → Φp (D y) = h y.1) →
      ∃ K : ℂ × ℂ → M, K ∘ C =ᶠ[𝓝 ((-1 : ℂ), (0 : ℂ))] Φm ∧
        K ∘ C =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] Φp ∧
        ∀ t : ℝ, t ∈ Icc (-1) 1 →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (K ∘ C) (D ((t : ℂ), (0 : ℂ))) ∧
          (K ∘ C) (D ((t : ℂ), (0 : ℂ))) = h t ∧
          ∀ᶠ x in 𝓝 (D ((t : ℂ), (0 : ℂ))), (C x).2 = 0 → (K ∘ C) x = h (C x).1 := by
    intro C D hC hD hDC hCD hDm hDp h hh hhi hhint hm hp
    have hDl : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ D y := fun y =>
      isLocalDiffeomorphAt_of_leftInverse (Eventually.of_forall fun _ => hD.contDiffAt)
        (hC.differentiable (by simp) _) (Eventually.of_forall hCD)
    have hCl : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ C x := fun x =>
      isLocalDiffeomorphAt_of_leftInverse (Eventually.of_forall fun _ => hC.contDiffAt)
        (hD.differentiable (by simp) _) (Eventually.of_forall hDC)
    have hconst : W.PreservesAt W D (-1, 0) ↔ W.PreservesAt W D (1, 0) :=
      ⟨fun h0 => h0.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
          (fun y _ => hDl y) (mem_univ _) (mem_univ _),
        fun h0 => h0.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
          (fun y _ => hDl y) (mem_univ _) (mem_univ _)⟩
    have hlm : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Φm ∘ D) (-1, 0) :=
      IsLocalDiffeomorphAt.comp _ _ (hDl _) (hDm.symm ▸ hΦm)
    have hlp : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Φp ∘ D) (1, 0) :=
      IsLocalDiffeomorphAt.comp _ _ (hDl _) (hDp.symm ▸ hΦp)
    have hpm := preservesAt_comp_parity (o := W) (o' := W) (o'' := o) (f := D) (g := Φm)
      (x := ((-1 : ℂ), (0 : ℂ))) (hDm.symm ▸ hΦm.mdifferentiableAt (by simp))
      ((hDl _).mdifferentiableAt (by simp))
      (hDm.symm ▸ (hΦm.mfderivToContinuousLinearEquiv (by simp)).bijective)
      ((hDl _).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hpp := preservesAt_comp_parity (o := W) (o' := W) (o'' := o) (f := D) (g := Φp)
      (x := ((1 : ℂ), (0 : ℂ))) (hDp.symm ▸ hΦp.mdifferentiableAt (by simp))
      ((hDl _).mdifferentiableAt (by simp))
      (hDp.symm ▸ (hΦp.mfderivToContinuousLinearEquiv (by simp)).bijective)
      ((hDl _).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [hDm] at hpm
    rw [hDp] at hpp
    obtain ⟨K, hKm, hKp, hK⟩ := exists_arcPiece (o := o) (w := w) hh hhi hhint hlm hlp hm hp
      (by rw [hpm, hpp, hconst, hΦor])
    have hCm : C (-1, 0) = (-1, 0) := by conv_lhs => rw [← hDm, hCD]
    have hCp : C (1, 0) = (1, 0) := by conv_lhs => rw [← hDp, hCD]
    have hCt : ∀ {p q : ℂ × ℂ}, C p = q → Tendsto C (𝓝 p) (𝓝 q) := fun h =>
        h ▸ hC.continuous.tendsto _
    refine ⟨K, ((hCt hCm).eventually hKm).mono fun x hx => ?_,
      ((hCt hCp).eventually hKp).mono fun x hx => ?_, fun t ht => ?_⟩
    · simpa [hDC] using hx
    · simpa [hDC] using hx
    obtain ⟨hl, hv, hfix⟩ := hK t ht
    exact ⟨IsLocalDiffeomorphAt.comp _ _ (hCl _) ((hCD _).symm ▸ hl), by simp [hCD, hv],
      (hCt (hCD _)).eventually hfix⟩
  -- the piece along the axis and the piece along the parabola
  have hai : ∀ x, axisEquiv (axisEquiv x) = x := fun _ => rfl
  have hem : ∀ (D : ℂ × ℂ → ℂ × ℂ) (z : ℂ), Continuous D → D (z, 0) = (z, 0) →
      Tendsto D (𝓝 (z, (0 : ℂ))) (𝓝 (z, (0 : ℂ))) := fun D z hD h0 => by
    simpa [ContinuousAt, h0] using hD.continuousAt (x := (z, (0 : ℂ)))
  have haD : ∀ t : ℝ, axisEquiv ((t : ℂ), (0 : ℂ)) = ((t : ℂ), (0 : ℂ)) := fun t =>
    Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)
  have haS : ∀ y : ℂ × ℂ, y.2 = 0 →
      axisEquiv y ∈ sheet ∧ (⟨(axisEquiv y).1.re, (axisEquiv y).2.re⟩ : ℂ) = y.1 := fun y h0 =>
    ⟨⟨congrArg Complex.re h0, congrArg Complex.im h0⟩, rfl⟩
  have haDm : axisEquiv ((-1 : ℂ), (0 : ℂ)) = (-1, 0) := by simpa using haD (-1)
  have haDp : axisEquiv ((1 : ℂ), (0 : ℂ)) = (1, 0) := by simpa using haD 1
  obtain ⟨KA, hKAm, hKAp, hKA⟩ := hpiece axisEquiv axisEquiv axisEquiv.contDiff axisEquiv.contDiff
    hai hai haDm haDp f hf hfi hfint
    (((hem _ _ axisEquiv.continuous haDm).eventually hsm.1).mono fun y hy h0 => by
      rw [← (haS y h0).2]; exact hy (haS y h0).1)
    (((hem _ _ axisEquiv.continuous haDp).eventually hsp.1).mono fun y hy h0 => by
      rw [← (haS y h0).2]; exact hy (haS y h0).1)
  have hbD : ∀ t : ℝ, archInv ((t : ℂ), (0 : ℂ)) = ((⟨t, 1 - t ^ 2⟩ : ℂ), (0 : ℂ)) := fun t =>
    Prod.ext (Complex.ext rfl (by simp [archInv])) (Complex.ext rfl rfl)
  have hbS : ∀ y : ℂ × ℂ, y.2 = 0 →
      archInv y ∈ sheet' ∧ (⟨(archInv y).1.re, (archInv y).2.im⟩ : ℂ) = y.1 := fun y h0 =>
    ⟨⟨by simp [archInv, h0], congrArg Complex.im h0⟩, rfl⟩
  have hbDm : archInv ((-1 : ℂ), (0 : ℂ)) = (-1, 0) := by
    have h := hbD (-1)
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at h
    rw [h]
    exact Prod.ext (Complex.ext (by simp) (by simp)) rfl
  have hbDp : archInv ((1 : ℂ), (0 : ℂ)) = (1, 0) := by
    have h := hbD 1
    simp only [Complex.ofReal_one] at h
    rw [h]
    exact Prod.ext (Complex.ext (by simp) (by simp)) rfl
  obtain ⟨KB, hKBm, hKBp, hKB⟩ := hpiece archCoords archInv contDiff_arch.1 contDiff_arch.2
    (fun x => Prod.ext (Complex.ext rfl (by simp [archInv, archCoords])) (Complex.ext rfl rfl))
    (fun x => Prod.ext (Complex.ext rfl rfl) (Complex.ext (by simp [archInv, archCoords]) rfl))
    hbDm hbDp g hg hgi hgint
    (((hem _ _ contDiff_arch.2.continuous hbDm).eventually hsm.2).mono fun y hy h0 => by
      rw [← (hbS y h0).2]; exact hy (hbS y h0).1)
    (((hem _ _ contDiff_arch.2.continuous hbDp).eventually hsp.2).mono fun y hy h0 => by
      rw [← (hbS y h0).2]; exact hy (hbS y h0).1)
  set ΘA := KA ∘ axisEquiv
  set ΘB := KB ∘ archCoords
  have hcornerm : ΘA =ᶠ[𝓝 ((-1 : ℂ), (0 : ℂ))] ΘB := hKAm.trans hKBm.symm
  have hcornerp : ΘA =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] ΘB := hKAp.trans hKBp.symm
  -- separate the arcs off the crossings
  set A := (fun t : ℝ => ((t : ℂ), (0 : ℂ))) '' Icc (-1) 1
  set B := (fun t : ℝ => ((⟨t, 1 - t ^ 2⟩ : ℂ), (0 : ℂ))) '' Icc (-1) 1
  have hAc : IsCompact A := isCompact_Icc.image (by fun_prop)
  have hBc : IsCompact B := isCompact_Icc.image (by
    have : Continuous fun t : ℝ => (⟨t, 1 - t ^ 2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk (by fun_prop))
    fun_prop)
  have hAB : ∀ x, x ∈ A → x ∈ B → x = (-1, 0) ∨ x = (1, 0) := by
    rintro _ ⟨s, -, rfl⟩ ⟨t, -, he⟩
    have h1 : t = s := congrArg (fun p : ℂ × ℂ => p.1.re) he
    have h2 : 1 - t ^ 2 = 0 := congrArg (fun p : ℂ × ℂ => p.1.im) he
    rcases sq_eq_one_iff.1 (show t ^ 2 = 1 by linarith) with h | h <;> subst h <;> subst h1 <;>
      simp
  obtain ⟨W₀, hW₀, hW₀o, hW₀m⟩ := _root_.eventually_nhds_iff.1 hcornerm
  obtain ⟨W₁, hW₁, hW₁o, hW₁p⟩ := _root_.eventually_nhds_iff.1 hcornerp
  set V := W₀ ∪ W₁
  have hVo : IsOpen V := hW₀o.union hW₁o
  have hVeq : EqOn ΘA ΘB V := fun x hx => hx.elim (hW₀ x) (hW₁ x)
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO, hBO, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    (hAc.diff hVo) (hBc.diff hVo) (disjoint_left.2 fun x hxA hxB => by
      rcases hAB x hxA.1 hxB.1 with rfl | rfl
      · exact hxA.2 (Or.inl hW₀m)
      · exact hxA.2 (Or.inr hW₁p))
  -- where each piece is good
  set GA := {x : ℂ × ℂ |
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ ΘA x ∧ (𝓡∂ 4).IsInteriorPoint (ΘA x)}
  set GB := {x : ℂ × ℂ |
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ ΘB x ∧ (𝓡∂ 4).IsInteriorPoint (ΘB x)}
  have hgood : ∀ Θ' : ℂ × ℂ → M,
      IsOpen {x : ℂ × ℂ | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ' x ∧
        (𝓡∂ 4).IsInteriorPoint (Θ' x)} := by
    intro Θ'
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hxi⟩ => ?_
    have hc := hx.contMDiffAt.continuousAt
    obtain ⟨Φ, hxΦ, hΦ⟩ := hx
    filter_upwards [Φ.open_source.mem_nhds hxΦ,
      hc.eventually_mem (((𝓡∂ 4).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hxi)]
          with y hy hyi
    exact ⟨⟨Φ, hy, hΦ⟩, hyi⟩
  set UA := (O₁ ∪ V) ∩ GA
  set UB := (O₂ ∪ V) ∩ GB
  have hUA : IsOpen UA := (hO₁.union hVo).inter (hgood ΘA)
  have hUB : IsOpen UB := (hO₂.union hVo).inter (hgood ΘB)
  have hAUA : ∀ t : ℝ, t ∈ Icc (-1) 1 → ((t : ℂ), (0 : ℂ)) ∈ UA := fun t ht => by
    obtain ⟨hl, hv, -⟩ := hKA t ht
    rw [haD] at hl hv
    refine ⟨?_, hl, by rw [hv]; exact hfint _⟩
    by_cases h : ((t : ℂ), (0 : ℂ)) ∈ V
    · exact Or.inr h
    · exact Or.inl (hAO ⟨⟨t, ht, rfl⟩, h⟩)
  have hBUB : ∀ t : ℝ, t ∈ Icc (-1) 1 → ((⟨t, 1 - t ^ 2⟩ : ℂ), (0 : ℂ)) ∈ UB := fun t ht => by
    obtain ⟨hl, hv, -⟩ := hKB t ht
    rw [hbD] at hl hv
    refine ⟨?_, hl, by rw [hv]; exact hgint _⟩
    by_cases h : ((⟨t, 1 - t ^ 2⟩ : ℂ), (0 : ℂ)) ∈ V
    · exact Or.inr h
    · exact Or.inl (hBO ⟨⟨t, ht, rfl⟩, h⟩)
  set Θ := UA.piecewise ΘA ΘB
  have hΘA : EqOn Θ ΘA UA := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hΘB : EqOn Θ ΘB UB := fun x hx => by
    by_cases h : x ∈ UA
    · rw [hΘA h]
      refine hVeq ?_
      rcases h.1 with h1 | h1
      · rcases hx.1 with h2 | h2
        · exact absurd h2 (disjoint_left.1 hdisj h1)
        · exact h2
      · exact h1
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨Θ, UA ∪ UB, hUA.union hUB, ?_, ?_, fun s hs => ?_⟩
  · rintro ⟨x, v⟩ ⟨⟨hx, hxe⟩, rfl : v = 0⟩
    have hre : x.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
      (by nlinarith [hx.1, hx.2]))
    rcases hxe with h | h
    · left
      have : x = (x.re : ℂ) := Complex.ext rfl h
      rw [this]
      exact hAUA _ hre
    · right
      have : x = (⟨x.re, 1 - x.re ^ 2⟩ : ℂ) := Complex.ext rfl h
      rw [this]
      exact hBUB _ hre
  · rintro z (hz | hz)
    · exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq hz.2.1
        (eventually_of_mem (hUA.mem_nhds hz) fun y hy => (hΘA hy).symm), hΘA hz ▸ hz.2.2⟩
    · exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq hz.2.1
        (eventually_of_mem (hUB.mem_nhds hz) fun y hy => (hΘB hy).symm), hΘB hz ▸ hz.2.2⟩
  · obtain ⟨-, hAv, hAe⟩ := hKA s hs
    obtain ⟨-, hBv, hBe⟩ := hKB s hs
    rw [haD] at hAv hAe
    rw [hbD] at hBv hBe
    refine ⟨(hΘA (hAUA s hs)).trans hAv, (hΘB (hBUB s hs)).trans hBv, ?_, ?_⟩
    · filter_upwards [hUA.mem_nhds (hAUA s hs), hAe] with p hp hpe hsh
      rw [hΘA hp]
      exact hpe (Complex.ext hsh.1 hsh.2)
    · filter_upwards [hUB.mem_nhds (hBUB s hs), hBe] with p hp hpe hsh
      rw [hΘB hp]
      exact hpe (Complex.ext (by simp [archCoords, hsh.1]) hsh.2)

end DiscEmbedding
