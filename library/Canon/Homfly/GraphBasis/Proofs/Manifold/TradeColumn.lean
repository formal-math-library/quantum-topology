/-
The column through a core and a loop beside it.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData
import Canon.DGGPR.Proofs.Spanning.Compression.ColumnLines
import Canon.Homfly.GraphBasis.Proofs.Manifold.LoopGraph

/-!
# The column of a trade

A thin column along the core of a tube shows the core on its left line and the first strand of
the loop beside it on its right line.

## Main definitions

* `SkeinStructure.GraphBasis.tradeColumn`, `SkeinStructure.GraphBasis.tradeDomain`.

## Main results

* `SkeinStructure.GraphBasis.mem_tradeColumn_iff`.
-/

open scoped Manifold ContDiff Topology Real
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function
open DGGPR.Spanning (strandPoints columnFigure columnSlab column mfderiv_apply_eq_velocity)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {M N : ClosedOrientedManifold 2} {V : BordismB M N} {τ : Circle × ℂ → V.toOther.carrier}
  {r : ℝ}

/-- The height in the chart of the loop at a height of the column. -/
def tradeHeight (t : ℝ) : ℝ :=
  3 / 8 + (t - 1 / 2) / 24

/-- The chart of the column along the core. -/
def tradeColumn (τ : Circle × ℂ → V.toOther.carrier) (r : ℝ) (p : ℝ × ℝ × ℝ) : V.carrier :=
  loopMap τ r (p.1, p.2.1 - 1 / 2, tradeHeight p.2.2)

/-- The domain of the chart of the column. -/
def tradeDomain : Set (ℝ × ℝ × ℝ) :=
  Ioo (-1 / 2) (3 / 2) ×ˢ (Ioo (-1 / 2) (3 / 2) ×ˢ Ioo (-2) 3)

/-- The domain of the chart is open. -/
theorem isOpen_tradeDomain : IsOpen tradeDomain :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The column lies in the domain. -/
theorem column_subset_tradeDomain : column ⊆ tradeDomain := fun p ⟨⟨hx, hy⟩, ht⟩ => by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith [ht.1],
    by linarith [ht.2]⟩

/-- The heights stay in the domain. -/
theorem tradeHeight_mem {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 3) : tradeHeight t ∈ Ioo (-2 : ℝ) 3 :=
  ⟨by rw [tradeHeight]; linarith [ht.1], by rw [tradeHeight]; linarith [ht.2]⟩

variable (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ)
include hτ

/-- The chart of the column is smooth. -/
theorem contMDiff_tradeColumn : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (tradeColumn τ r) :=
  (contMDiff_loopMap hτ).comp (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
    (p.1, p.2.1 - 1 / 2, tradeHeight p.2.2) by unfold tradeHeight; fun_prop).contMDiff

/-- The chart of the column preserves the orientations. -/
theorem preservesAt_tradeColumn (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation (tradeColumn τ r) p := by
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ =>
      (p.1, p.2.1 - 1 / 2, 3 / 8 + (p.2.2 - 1 / 2) * (1 / 24))) _ p :=
    (X.hasFDerivAt (x := p)).prodMk ((Y.hasFDerivAt.sub_const (1 / 2)).prodMk
      (((Z.hasFDerivAt.sub_const (1 / 2)).mul_const (1 / 24 : ℝ)).const_add (3 / 8)))
  have e : tradeColumn τ r = loopMap τ r ∘ fun p : ℝ × ℝ × ℝ =>
      (p.1, p.2.1 - 1 / 2, 3 / 8 + (p.2.2 - 1 / 2) * (1 / 24)) :=
    funext fun q => congrArg (loopMap τ r)
      (Prod.ext rfl (Prod.ext rfl (by simp [tradeHeight]; ring)))
  rw [e]
  refine (preservesAt_loopMap hτ hr _).comp ?_
    ((contMDiff_loopMap hτ).mdifferentiableAt (by simp)) h.differentiableAt.mdifferentiableAt
  refine preservesAt_space_of_det3_pos ?_
  rw [h.fderiv]
  simp [det3, X, Y, Z]

/-- The chart of the column is injective. -/
theorem injOn_tradeColumn (hr : r ≠ 0) : InjOn (tradeColumn τ r) tradeDomain := by
  rintro ⟨x, y, t⟩ ⟨-, -, ht⟩ ⟨x', y', t'⟩ ⟨-, -, ht'⟩ e
  have h := injOn_loopMap hτ hr (tradeHeight_mem ht) (tradeHeight_mem ht') e
  simp only [tradeHeight, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext h1 (Prod.ext (by linarith) (by linarith))

/-- The chart beside the core is differentiable. -/
theorem mdifferentiableAt_loopMap (q : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (loopMap τ r) q :=
  (contMDiff_loopMap hτ).mdifferentiableAt (by simp)

omit hτ in
/-- The cover of the tube, as coordinates along it. -/
theorem cover_eq (q : ℝ × ℂ) :
    V.toOtherPoint.symm (τ (Canon.Link.tubeCover q)) =
      tubeCoord τ (2 * π * q.1, q.2.re, q.2.im) := by
  simp [tubeCoord, Canon.Link.tubeCover]

/-- The tube over the line of angles is differentiable. -/
theorem mdifferentiableAt_cover (q : ℝ × ℂ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover) q := by
  rw [show (fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover = tubeCoord τ ∘
    fun q : ℝ × ℂ => (2 * π * q.1, Complex.reCLM q.2, Complex.imCLM q.2) from
      funext fun q => cover_eq (τ := τ) q]
  exact ((contMDiff_tubeCoord hτ).mdifferentiableAt (by simp)).comp q
    (show DifferentiableAt ℝ _ q by fun_prop).mdifferentiableAt

/-- The derivative of the cover does not see full turns. -/
theorem mfderiv_cover_add_int (s : ℝ) (m : ℤ) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover) (s + m, 0) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
        ((fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover) (s, 0) v := by
  set F := (fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover
  have hper : F ∘ (fun t : ℝ => ((s + m : ℝ), (0 : ℂ)) + t • v) =
      F ∘ fun t : ℝ => ((s : ℝ), (0 : ℂ)) + t • v := funext fun t => by
    simp only [F, Function.comp_apply, cover_eq (τ := τ)]
    refine (tubeCoord_eq_iff hτ).2 ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, ?_⟩, ?_⟩
    · simp
      ring
    · simp
  have hc : ∀ a : ℝ × ℂ, HasDerivAt (fun t : ℝ => a + t • v) v 0 := fun a => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have key : ∀ a : ℝ × ℂ, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) F a v :
      EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (F ∘ fun t : ℝ => a + t • v) 0 1 := fun a =>
    (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) F y v :
      EuclideanSpace ℝ (Fin (2 + 1)))) (by simp : a = a + (0 : ℝ) • v)).trans
        (mfderiv_apply_eq_velocity (mdifferentiableAt_cover hτ _) (hc a))
  exact (key _).trans ((congrArg (fun g : ℝ → V.carrier => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) g 0 1 :
    EuclideanSpace ℝ (Fin (2 + 1)))) hper).trans (key _).symm)

/-- Along the left line the column follows the core, along the right one the loop; both keep the
direction and the side of the framing. -/
theorem mfderiv_tradeColumn (t : ℝ) :
    let s := (tradeHeight t - 1 / 2) / (8 * π)
    let D : ℝ × ℂ → EuclideanSpace ℝ (Fin (2 + 1)) := fun v => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover) (s, 0) v
    let E : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun v =>
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (loopMap τ r)
        ((1 / 2 : ℝ), (1 / 4 : ℝ), tradeHeight t) v
    let E' : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun y v =>
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tradeColumn τ r) ((1 / 2 : ℝ), y, t) v
    (E' (1 / 4) (0, 0, 1) = (1 / (192 * π)) • D (1, 0) ∧
      E' (1 / 4) (1, 0, 0) = (r / 3) • D (0, 1)) ∧
      E' (3 / 4) (0, 0, 1) = (1 / 24 : ℝ) • E (0, 0, 1) ∧ E' (3 / 4) (1, 0, 0) = E (1, 0, 0) := by
  have hT : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tradeColumn τ r) p :=
    fun p => ((contMDiff_tradeColumn hτ) p).mdifferentiableAt (by simp)
  have hh : HasDerivAt tradeHeight (1 / 24) t := by
    unfold tradeHeight
    exact ((((hasDerivAt_id t).sub_const (1 / 2)).div_const 24).const_add (3 / 8 : ℝ)).congr_deriv
      (by norm_num)
  have cz : ∀ y : ℝ, HasDerivAt (fun u : ℝ => (((1 / 2 : ℝ), y, u) : ℝ × ℝ × ℝ))
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t := fun y =>
    (hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  have cx : ∀ y : ℝ, HasDerivAt (fun u : ℝ => ((1 / 2 + u, y, t) : ℝ × ℝ × ℝ))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 := fun y =>
    ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).prodMk ((hasDerivAt_const 0 y).prodMk
      (hasDerivAt_const 0 t))
  have ex : ∀ y, ((1 / 2 + 0, y, t) : ℝ × ℝ × ℝ) = ((1 / 2 : ℝ), y, t) := fun y => by simp
  intro s D E E'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have c₂ : HasDerivAt (fun u : ℝ => (((tradeHeight u - 1 / 2) / (8 * π), 0) : ℝ × ℂ))
        ((1 / (192 * π)) • ((1 : ℝ), (0 : ℂ))) t :=
      ((((hh.sub_const (1 / 2)).div_const (8 * π))).prodMk (hasDerivAt_const t (0 : ℂ))).congr_deriv
        (by simp; ring)
    have h2 := mfderiv_apply_eq_velocity (mdifferentiableAt_cover hτ _) c₂
    refine (mfderiv_apply_eq_velocity (hT _) (cz _)).trans (Eq.trans ?_ (h2.symm.trans
      (map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover) (s, 0) :
        ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) _ _)))
    congr 2
    funext u
    simp only [Function.comp_apply, cover_eq (τ := τ), tradeColumn, loopMap, Complex.zero_re,
      Complex.zero_im]
    refine congrArg (tubeCoord τ) (Prod.ext ?_ (Prod.ext (by simp) (by norm_num)))
    field_simp
    ring
  · have c₂ : HasDerivAt (fun u : ℝ => ((s, u • ((r / 3 : ℝ) : ℂ)) : ℝ × ℂ))
        ((r / 3) • ((0 : ℝ), (1 : ℂ))) 0 :=
      ((hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const _)).congr_deriv
        (by simp)
    have h2 := mfderiv_apply_eq_velocity (mdifferentiableAt_cover hτ _) c₂
    rw [zero_smul] at h2
    have h1 := mfderiv_apply_eq_velocity (hT _) (cx (1 / 4))
    rw [ex] at h1
    refine h1.trans (Eq.trans ?_ (h2.symm.trans (map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun p => V.toOtherPoint.symm (τ p)) ∘ Canon.Link.tubeCover) (s, 0) :
        ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) _ _)))
    congr 2
    funext u
    simp only [Function.comp_apply, cover_eq (τ := τ), tradeColumn, loopMap, s, Complex.smul_re,
      Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_zero]
    refine congrArg (tubeCoord τ) (Prod.ext ?_ (Prod.ext (by ring) (by norm_num)))
    field_simp
    ring
  · have c₂ : HasDerivAt (fun u : ℝ => (((1 / 2 : ℝ), (1 / 4 : ℝ), tradeHeight u) : ℝ × ℝ × ℝ))
        ((1 / 24 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) t :=
      ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const t (1 / 4 : ℝ)).prodMk hh)).congr_deriv (by simp)
    have h2 := mfderiv_apply_eq_velocity (mdifferentiableAt_loopMap (r := r) hτ _) c₂
    refine (mfderiv_apply_eq_velocity (hT _) (cz _)).trans (Eq.trans ?_ (h2.symm.trans
      (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (loopMap τ r)
        ((1 / 2 : ℝ), (1 / 4 : ℝ), tradeHeight t) :
          ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) _ _)))
    congr 2
    funext u
    simp only [Function.comp_apply, tradeColumn]
    norm_num
  · have c₂ : HasDerivAt
        (fun u : ℝ => ((1 / 2 + u, (1 / 4 : ℝ), tradeHeight t) : ℝ × ℝ × ℝ))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).prodMk ((hasDerivAt_const 0 (1 / 4 : ℝ)).prodMk
          (hasDerivAt_const 0 (tradeHeight t)))
    have h2 := mfderiv_apply_eq_velocity (mdifferentiableAt_loopMap (r := r) hτ _) c₂
    have h1 := mfderiv_apply_eq_velocity (hT _) (cx (3 / 4))
    rw [ex] at h1
    rw [add_zero] at h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 2
    funext u
    simp only [Function.comp_apply, tradeColumn]
    norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The column shows the core and the loop as two parallel strands.** -/
theorem mem_tradeColumn_iff (hr : 0 < r) (G A : C)
    (z : Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    (z ∈ (DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G).1 ∪
        (Figure.image (𝓡∂ (2 + 1)) (loopMap τ r) (loopExpr A).figure).1 ∧
      z.1 ∈ tradeColumn τ r '' columnSlab) ↔
      z ∈ (Figure.image (𝓡∂ (2 + 1)) (tradeColumn τ r) (columnFigure (RibbonDiagramB.id
        ((FreeMonoidalCategory.of (G, true)).tensor (FreeMonoidalCategory.of (A, true)))))).1 := by
  let s : ℝ → ℝ := fun t => (tradeHeight t - 1 / 2) / (8 * π)
  let D : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin (2 + 1)) := fun a v =>
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun q => V.toOtherPoint.symm (τ q)) ∘ Canon.Link.tubeCover) (a, 0) v
  let E : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun u v =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (loopMap τ r) ((1 / 2 : ℝ), (1 / 4 : ℝ), u) v
  have hleft := DGGPR.Spanning.image_strandPoints (φ := tradeColumn τ r) (y := 1 / 4) (σ := true)
    G (fun t => D (s t) (1, 0)) (fun t => D (s t) (0, 1))
    (fun t _ => ⟨_, by positivity, (mfderiv_tradeColumn hτ t).1.1⟩)
    (fun t _ => ⟨r / 3, by positivity, 0, ((mfderiv_tradeColumn hτ t).1.2).trans (by
      rw [zero_smul, add_zero])⟩)
  have hright := DGGPR.Spanning.image_strandPoints (φ := tradeColumn τ r) (y := 3 / 4) (σ := true)
    A (fun t => E (tradeHeight t) (0, 0, 1)) (fun t => E (tradeHeight t) (1, 0, 0))
    (fun t _ => ⟨1 / 24, by norm_num, (mfderiv_tradeColumn hτ t).2.1⟩)
    (fun t _ => ⟨1, one_pos, 0, ((mfderiv_tradeColumn hτ t).2.2).trans (by
      rw [zero_smul, add_zero, one_smul])⟩)
  have hpush : ∀ (u a b c : ℝ), pushPoint (loopMap τ r)
      (((1 / 2 : ℝ), (1 / 4 : ℝ), u), ((0 : ℝ), (0 : ℝ), a), (b, (0 : ℝ), c), A) =
      ⟨loopMap τ r ((1 / 2 : ℝ), (1 / 4 : ℝ), u), a • E u (0, 0, 1),
        b • E u (1, 0, 0) + c • E u (0, 0, 1), A⟩ := fun u a b c => by
    set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
      (𝓡∂ (2 + 1)) (loopMap τ r) ((1 / 2 : ℝ), (1 / 4 : ℝ), u) with hL
    refine figurePoint_ext rfl ?_ ?_ _
    · show L (0, 0, a) = a • L (0, 0, 1)
      rw [← map_smul]
      simp
    · show L (b, 0, c) = b • L (1, 0, 0) + c • L (0, 0, 1)
      rw [← map_smul, ← map_smul, ← map_add]
      simp
  have hlow : ∀ t : ℝ, tradeColumn τ r (1 / 2, 1 / 4, t) =
      V.toOtherPoint.symm (τ (Canon.Link.tubeCover (s t, 0))) := fun t => by
    simp only [cover_eq (τ := τ), tradeColumn, loopMap, s, Complex.zero_re, Complex.zero_im]
    refine congrArg (tubeCoord τ) (Prod.ext ?_ (Prod.ext (by simp) (by norm_num)))
    field_simp
    ring
  have hhigh : ∀ t : ℝ, tradeColumn τ r (1 / 2, 3 / 4, t) =
      loopMap τ r (1 / 2, 1 / 4, tradeHeight t) := fun t => by
    simp only [tradeColumn]
    norm_num
  have hrhs : (Figure.image (𝓡∂ (2 + 1)) (tradeColumn τ r) (columnFigure (RibbonDiagramB.id
      ((FreeMonoidalCategory.of (G, true)).tensor (FreeMonoidalCategory.of (A, true)))))).1 =
      pushPoint (tradeColumn τ r) '' strandPoints (1 / 4) true G ∪
        pushPoint (tradeColumn τ r) '' strandPoints (3 / 4) true A := by
    rw [DGGPR.Spanning.columnFigure_id_pair]
    exact image_union _ _ _
  rw [hrhs, hleft, hright]
  constructor
  · rintro ⟨hz | hz, ⟨x, y, t⟩, ⟨hxy, ht⟩, e⟩
    · obtain ⟨σ, a, ha, b, hb, c, rfl⟩ := hz
      simp only [cover_eq (τ := τ), tradeColumn, loopMap] at e
      obtain ⟨h1, h2⟩ := (tubeCoord_eq_iff hτ).1 e
      simp only [Complex.zero_re, Complex.zero_im, Prod.mk.injEq, div_eq_zero_iff, mul_eq_zero,
        hr.ne', false_or, OfNat.ofNat_ne_zero, or_false] at h2
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
      have hσ : σ = s t + (-m : ℤ) := by
        simp only [s]
        field_simp
        push_cast
        linarith
      have hx : x = 1 / 2 := by linarith [h2.1]
      have hy : y = 1 / 4 := by linarith [h2.2]
      subst hx hy hσ
      refine Or.inl ⟨t, ht, a, ha, b, hb, c, figurePoint_ext ?_ ?_ ?_ _⟩
      · show V.toOtherPoint.symm (τ _) = _
        rw [hlow, cover_eq (τ := τ), cover_eq (τ := τ)]
        exact (tubeCoord_eq_iff hτ).2 ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2
          ⟨-m, by push_cast; ring⟩, rfl⟩
      · simp only [outward, D, mfderiv_cover_add_int hτ]
        simp
        rfl
      · simp only [D, mfderiv_cover_add_int hτ]
        rfl
    · obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨-, hwt⟩ := loopExpr_mem_openCube A hw
      have htt : tradeHeight t ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
        ⟨by rw [tradeHeight]; linarith [ht.1], by rw [tradeHeight]; linarith [ht.2]⟩
      have hwt' : w.1.2.2 ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hwt.1], by linarith [hwt.2]⟩
      have hw1 : (x, y - 1 / 2, tradeHeight t) = w.1 :=
        injOn_loopMap hτ hr.ne' (show _ ∈ Ioo (-2 : ℝ) 3 from
          ⟨by linarith [htt.1], by linarith [htt.2]⟩) hwt' e
      obtain ⟨t', -, a, ha, b, hb, c, rfl | rfl⟩ :=
        (mem_loopExpr_middle A).1 ⟨hw, hw1 ▸ htt⟩
      · simp only [Prod.mk.injEq] at hw1
        obtain ⟨-, -, rfl⟩ := hw1
        refine Or.inr ⟨t, ht, a, ha, b, hb, c, (hpush _ a b c).trans ?_⟩
        refine figurePoint_ext (hhigh t).symm ?_ rfl _
        simp [outward]
      · simp only [Prod.mk.injEq] at hw1
        exfalso
        linarith [hxy.2.2, hw1.2.1]
  · rintro (⟨t, ht, a, ha, b, hb, c, rfl⟩ | ⟨t, ht, a, ha, b, hb, c, rfl⟩)
    · refine ⟨Or.inl ⟨s t, a, ha, b, hb, c, figurePoint_ext (hlow t) ?_ rfl _⟩,
        ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩, rfl⟩⟩
      simp [outward, D]
      rfl
    · refine ⟨Or.inr ⟨_, ((mem_loopExpr_middle A).2
        ⟨tradeHeight t, ⟨by rw [tradeHeight]; linarith [ht.1],
          by rw [tradeHeight]; linarith [ht.2]⟩, a, ha, b, hb, c, Or.inl rfl⟩).1, ?_⟩,
        ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩, rfl⟩⟩
      refine ((hpush _ a b c).trans (figurePoint_ext (hhigh t).symm ?_ rfl _))
      simp [outward]

end SkeinStructure.GraphBasis

end
