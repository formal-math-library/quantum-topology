/-
The index of a triangle with a small triangle of the new piece added.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Canon.Lemmas.FloerAnalysis.Stab.AppendIndex
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangles
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# The index of a glued triangle

The derivative of the old part and of the new part in a chart that holds the added triangle give
a frame along the glued triangle.  In it the determinants of the tangent lines of the new tori are
those of the old ones times the directions of the three new curves in the chart, and each corner
angle grows by that of the new curves.  So the index grows by the half turns of the added
triangle at its corners, which are none in total for a triangle with straight sides.

## Main definitions

* `FloerAnalysis.Stab.chartFrame`: the frame.
* `FloerAnalysis.Stab.IsStraightTriangle`: the directions along the added triangle.

## Main results

* `FloerAnalysis.Stab.hasTriangleIndex_glueMaps`: the index of the glued triangle.
* `FloerAnalysis.Stab.keepsIndex_of_isStraightTriangle`: adding it keeps the index of classes.
-/

open Set Metric SymmetricProductSpace Filter Topology HeegaardFloer HeegaardFloer.ClassMaslov

open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {e : OpenPartialHomeomorph S S'} {W : Set S'}

section Chart

variable {φ : OpenPartialHomeomorph S' ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S')

include hφ

omit [Nonempty S'] in
/-- The derivative of a chart is the slope against the standard chart, and it is not zero. -/
theorem mfderiv_chart_eq {p : S'} (hp : p ∈ φ.source) :
    deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 ∧
      ∀ τ : ℂ, (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p τ : ℂ) =
        deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) * τ := by
  obtain ⟨hd, hd0⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) hφ (mem_chart_source ℂ p) hp
  refine ⟨hd0, fun τ => ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ p :=
    ((contMDiffAt_of_mem_maximalAtlas hφ hp).mdifferentiableAt (by simp))
  rw [hmd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps]
  rw [fderivWithin_univ, ← toSpanSingleton_deriv]
  exact mul_comm (show ℂ from τ) _

end Chart

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  {hW : IsOpen W} {hd : Disjoint e.target W} {φ : OpenPartialHomeomorph S' ℂ}
  (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S')

/-- The frame along a glued map made of a frame along the old part and a chart of the new one. -/
def chartFrame (hW : IsOpen W) (hd : Disjoint e.target W) (φ : OpenPartialHomeomorph S' ℂ)
    (f : ℂ → SymmetricProductSpace S' (d + 1)) (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (z : ℂ) :
    (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
  ((Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ) :
      (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin (d + 1) → ℂ)).comp
    ((show (Fin (d + 1) → ℂ) →L[ℂ] ℂ from
        mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (fun x => φ (newPart (d := d) hW hd x)) (f z)).prod
      ((Ψ z).comp (show (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) from
        mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) (oldPart hW hd) (f z))))

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {e₂ : C(closedBall (0 : ℂ) 1, S')} (hs : ∀ z, ∀ x ∈ points (u z), x ∈ e.source)
  (he₂ : ∀ z, e₂ z ∈ W) (he₂φ : ∀ z, e₂ z ∈ φ.source)

include he hes hφ hs he₂ he₂φ

/-- The chart frame is a trivialisation along the glued map. -/
theorem isTrivialization_chartFrame {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : IsTrivialization u Ψ) :
    IsTrivialization (glueMaps e e₂ u)
      (chartFrame hW hd φ (diskExtension (glueMaps e e₂ u)) Ψ) := by
  intro z₀ hz₀
  set f := diskExtension (glueMaps e e₂ u) with hf
  have hmem : ∀ z, (diskExtension u z, diskExtension e₂ z) ∈ piece d e W := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact ⟨hs _, he₂ _⟩
  have hfu : ∀ z, f z = gluePoint e (diskExtension u z, diskExtension e₂ z) := fun z => by
    simp only [hf, diskExtension]
    split_ifs <;> exact glueMaps_apply hs _
  have hparts : ∀ z, oldPart hW hd (f z) = diskExtension u z ∧
      newPart (d := d) hW hd (f z) = diskExtension e₂ z :=
    fun z => by rw [hfu]; exact parts_gluePoint (hmem z)
  have hsrc : ∀ z, diskExtension e₂ z ∈ φ.source := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact he₂φ _
  obtain ⟨⟨Ψ₀, hΨ₀⟩, hcont⟩ := hΨ z₀ hz₀
  obtain ⟨ho, hn⟩ := contMDiffAt_parts (hW := hW) (h := hd) he hes (hmem z₀)
  rw [← hfu] at ho hn
  have hφn : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (newPart (d := d) hW hd (f z₀)) :=
    contMDiffAt_of_mem_maximalAtlas hφ (by rw [(hparts z₀).2]; exact hsrc z₀)
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (chartFrame hW hd φ f Ψ z₀) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv' := (Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ).injective
        (hv.trans (map_zero (Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ)).symm)
      have hcomp := DFunLike.congr_fun (mfderiv_comp (f z₀) (g := φ)
        (f := newPart (d := d) hW hd) (hφn.mdifferentiableAt (by simp))
        (hn.mdifferentiableAt (by simp))) v
      have hnew : (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (newPart (d := d) hW hd) (f z₀) v : ℂ) =
          0 := by
        obtain ⟨h0, hmul⟩ := mfderiv_chart_eq hφ (p := newPart (d := d) hW hd (f z₀))
          (by rw [(hparts z₀).2]; exact hsrc z₀)
        exact (mul_eq_zero.1 ((hmul _).symm.trans (hcomp.symm.trans (congrArg Prod.fst hv')))
          ).resolve_left h0
      rw [hfu] at hnew hv'
      refine eq_zero_of_mfderiv_parts (hW := hW) (h := hd) he hes (hmem z₀) ?_ hnew
      have h2 := congrArg (fun w => Ψ₀ w) (congrArg Prod.snd hv')
      exact ((DFunLike.congr_fun hΨ₀ _).symm.trans h2).trans (map_zero Ψ₀)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (chartFrame hW hd φ f Ψ z₀).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    exact ⟨g.toContinuousLinearMap, ContinuousLinearMap.ext fun v => LinearMap.congr_fun hg v⟩
  · have hcf : ContinuousWithinAt f (closedBall 0 1) z₀ :=
      MultiplicityUnique.continuousOn_diskExtension _ z₀ hz₀
    have hold := fun z => congrArg₂ (fun p q => (Ψ z).comp (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)
      from mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) p).symm
        (chartAt (Fin d → ℂ) p q))) (hparts z₀).1 (hparts z).1
    have h1 := continuousWithinAt_comp_mfderiv hz₀ hcf (ho.of_le le_top) (A := Ψ)
      (hcont.congr (fun z _ => hold z) (hold z₀))
    have h2 := continuousWithinAt_comp_mfderiv hz₀ hcf
      ((hφn.comp (f z₀) hn).of_le le_top) (A := fun _ => ContinuousLinearMap.id ℂ ℂ)
      ((continuousWithinAt_const (b := ContinuousLinearMap.id ℂ ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [chartAt_self_eq, mfderiv_eq_fderiv])
        (by simp [chartAt_self_eq, mfderiv_eq_fderiv]))
    let E : (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin (d + 1) → ℂ) :=
      (Fin.consEquivL ℂ fun _ : Fin (d + 1) => ℂ)
    refine (((continuousWithinAt_const (b := E.comp (ContinuousLinearMap.inl ℂ ℂ _))).clm_comp
      h2).add ((continuousWithinAt_const (b := E.comp (ContinuousLinearMap.inr ℂ ℂ _))).clm_comp
        h1)).congr (fun z _ => ?_) ?_
    all_goals
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg E (Prod.ext (add_zero _).symm (zero_add _).symm)).trans (map_add E _ _)

/-- An angle of an old torus along a glued map and twice the direction of the new curve in the
chart add up to an angle of the new torus. -/
theorem isBoundaryAngle_chartFrame {a : Fin d → Set S} (ha : ∀ k, a k ⊆ e.source)
    {g : Circle → S'} (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g (Circle.exp θ))
    (hg0 : ∀ s, velocity g s ≠ 0) {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ}
    {σ : ℝ → Circle} (hσ : ∀ t ∈ Icc t₀ t₁, g (σ t) = diskExtension e₂ (Complex.exp (t * Complex.I)))
    {L : ℝ → ℝ} (hLc : ContinuousOn L (Icc t₀ t₁))
    (hL : ∀ t ∈ Icc t₀ t₁, turn (chartVelocity φ g (σ t)) = Complex.exp ((2 * L t : ℝ) * Complex.I))
    {ϑ : ℝ → ℝ} (hϑ : IsBoundaryAngle mk a u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle mk (Fin.cons (range g) fun k => e '' a k) (glueMaps e e₂ u)
      (chartFrame hW hd φ (diskExtension (glueMaps e e₂ u)) Ψ) t₀ t₁
      fun t => ϑ t + 2 * L t := by
  obtain ⟨hcont, P, τ, D, hD⟩ := hϑ
  refine ⟨hcont.add (hLc.const_mul 2 |>.congr fun _ _ => rfl),
    fun t => Fin.cons (g (σ t)) fun k => e (P t k),
    fun t => Fin.cons (velocity g (σ t)) fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t k) (τ t k) : ℂ),
    fun t => chartVelocity φ g (σ t) * D t, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD t ht
  set z := Complex.exp (t * Complex.I) with hz
  have hzm : z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hP : ∀ k, P t k ∈ e.source := fun k => ha k (h2 k).1
  have hgW : g (σ t) ∈ W ∧ g (σ t) ∈ φ.source := by
    rw [hσ t ht, ← hz, diskExtension, dif_pos hzm]
    exact ⟨he₂ _, he₂φ _⟩
  obtain ⟨hs0, hvel⟩ := chartVelocity_eq hφ hg (s := σ t) hgW.2
  have hne : chartVelocity φ g (σ t) ≠ 0 := by
    rw [hvel]; exact mul_ne_zero hs0 (hg0 _)
  have hcur : mk (Fin.cons (g (σ t)) fun k => e (P t k)) =
      diskExtension (glueMaps e e₂ u) z := by
    rw [show (fun k => e (P t k)) = e ∘ P t from rfl, ← gluePoint_mk, h1, hσ t ht, ← hz]
    simp only [diskExtension, dif_pos hzm]
    exact (glueMaps_apply hs _).symm
  refine ⟨hcur, fun k => ?_, ?_, mul_ne_zero hne h4, ?_⟩
  · refine k.cases ⟨⟨_, rfl⟩, ?_⟩ fun i => ?_
    · show IsTangentVector (range g) (g (σ t)) (velocity g (σ t))
      simpa using CurveFamily.isTangentVector_range_real_mul hg (σ t) 1
    · have hm : MapsTo e (a i) (e '' a i) := mapsTo_image _ _
      exact ⟨hm (h2 i).1, isTangentVector_image hm
        ((he.contMDiffAt (e.open_source.mem_nhds (hP i))).mdifferentiableAt (by simp)) (h2 i).2⟩
  · set M := Matrix.of fun i k => (Ψ z) (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
      𝓘(ℂ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P t)
      (Pi.single k (τ t k))) i with hM
    have hcol : ∀ v : Fin (d + 1) → ℂ,
        chartFrame hW hd φ (diskExtension (glueMaps e e₂ u)) Ψ z
          (mfderiv (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
            (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1))
            (Fin.cons (g (σ t)) fun k => e (P t k)) v) =
          Fin.cons (deriv (φ ∘ (chartAt ℂ (g (σ t))).symm) (chartAt ℂ (g (σ t)) (g (σ t))) * v 0)
            (Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
            𝓘(ℂ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P t)
            fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm (e (P t k)) (v k.succ) : ℂ))) := by
      intro v
      obtain ⟨ho, hn⟩ := mfderiv_parts_mk (hW := hW) (h := hd) he hes
        (P := Fin.cons (g (σ t)) fun k => e (P t k)) (by simpa using hgW.1)
        (fun k => by simpa using e.map_source (hP k)) v
      have hsimp : (fun k => e.symm ((Fin.cons (g (σ t)) fun k => e (P t k) : _ → S') k.succ)) =
          P t := funext fun k => by simp [e.left_inv (hP k)]
      rw [hsimp] at ho
      have hpair : (mk (P t), g (σ t)) ∈ piece d e W := ⟨fun x hx => by
        obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
        exact hP k, hgW.1⟩
      have hglue : gluePoint e (mk (P t), g (σ t)) =
          mk (Fin.cons (g (σ t)) fun k => e (P t k)) := gluePoint_mk _ _
      have hnp := (parts_gluePoint (hW := hW) (h := hd) hpair).2
      obtain ⟨-, hnd⟩ := contMDiffAt_parts (hW := hW) (h := hd) he hes hpair
      rw [hglue] at hnp hnd
      have hcomp := mfderiv_comp (I' := 𝓘(ℂ)) (g := φ) (f := newPart (d := d) hW hd) _
        ((contMDiffAt_of_mem_maximalAtlas hφ
          (by rw [hnp]; exact hgW.2)).mdifferentiableAt (by simp)) (hnd.mdifferentiableAt (by simp))
      rw [chartFrame, ← hcur]
      refine congrArg₂ (fun (r : ℂ) (w : Fin d → ℂ) => (Fin.cons r (Ψ z w) : Fin (d + 1) → ℂ))
        ?_ ho
      refine (DFunLike.congr_fun hcomp _).trans ?_
      refine ((mfderiv_chart_eq hφ (by rw [hnp]; exact hgW.2)).2 _).trans ?_
      rw [hnp]
      exact congrArg (fun x : ℂ =>
        deriv (φ ∘ (chartAt ℂ (g (σ t))).symm) (chartAt ℂ (g (σ t)) (g (σ t))) * x) hn
    set τ' : Fin (d + 1) → ℂ :=
      Fin.cons (velocity g (σ t)) fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t k) (τ t k) : ℂ) with hτ'
    set M' := Matrix.of fun i k => chartFrame hW hd φ (diskExtension (glueMaps e e₂ u)) Ψ z
      (mfderiv (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ)
        (mk : (Fin (d + 1) → S') → SymmetricProductSpace S' (d + 1))
        (Fin.cons (g (σ t)) fun k => e (P t k)) (Pi.single k (τ' k))) i with hM'
    show chartVelocity φ g (σ t) * D t = M'.det
    have e1 : M' 0 0 = chartVelocity φ g (σ t) := by
      rw [hvel]
      exact (congrFun (hcol _) 0).trans ((Fin.cons_zero _ _).trans
        (congrArg _ (Pi.single_eq_same _ _)))
    have e2 : ∀ k : Fin d, M' 0 k.succ = 0 := fun k =>
      (congrFun (hcol _) 0).trans ((Fin.cons_zero _ _).trans
        ((congrArg _ (Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm _)).trans (mul_zero _)))
    have e3 : M'.submatrix Fin.succ Fin.succ = M := by
      funext i k
      refine (congrFun (hcol _) i.succ).trans ((Fin.cons_succ _ _ _).trans ?_)
      refine congrArg (fun w : Fin d → ℂ => Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin d =>
        𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) (mk : (Fin d → S) → SymmetricProductSpace S d) (P t) w) i)
        (funext fun j => ?_)
      rcases eq_or_ne j k with rfl | hj
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        obtain ⟨α, -, -, hinv⟩ := mfderiv_eq_mul he hes (hP j)
        exact hinv _
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun h => hj (Fin.succ_injective _ h))]
        exact map_zero _
    rw [h3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
      Fin.succAbove_zero, e1, e3, Fin.val_zero, pow_zero, one_mul]
    intro k _
    rw [e2, mul_zero, zero_mul]
  · show (chartVelocity φ g (σ t) * D t) ^ 2 = _
    rw [mul_pow, h5, sq_eq_norm_mul_turn hne, hL t ht, norm_mul, mul_pow, Complex.ofReal_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    ring

omit he hes hs he₂ he₂φ [Nonempty S'] in
/-- The angle between two curves at a common point from their directions in a chart. -/
theorem lineAngle_velocity {g g' : Circle → S'}
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g (Circle.exp θ))
    (hg' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g' (Circle.exp θ))
    {s s' : Circle} (hss : g' s' = g s) (hsrc : g s ∈ φ.source)
    (h0 : velocity g s ≠ 0) (h0' : velocity g' s' ≠ 0) {L L' : ℝ} {m : ℤ}
    (hL : turn (chartVelocity φ g s) = Complex.exp ((2 * L : ℝ) * Complex.I))
    (hL' : turn (chartVelocity φ g' s') = Complex.exp ((2 * L' : ℝ) * Complex.I))
    (hm : L' - L + m * π ∈ Ioo 0 π) :
    lineAngle (velocity g s) (velocity g' s') = L' - L + m * π := by
  obtain ⟨hk, hv⟩ := chartVelocity_eq hφ hg hsrc
  obtain ⟨-, hv'⟩ := chartVelocity_eq hφ hg' (s := s') (by rw [hss]; exact hsrc)
  rw [hss] at hv'
  refine lineAngle_eq_of_turn h0 h0' hm.1 hm.2 ?_
  rw [← mul_div_mul_left _ _ hk, ← hv, ← hv']
  have hne : chartVelocity φ g s ≠ 0 := by rw [hv]; exact mul_ne_zero hk h0
  rw [← mul_left_inj' (Complex.exp_ne_zero ((2 * L : ℝ) * Complex.I))]
  nth_rw 1 [← hL]
  rw [← turn_mul, div_mul_cancel₀ _ hne, hL', ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-m, by push_cast; ring⟩

omit he hes hs he₂ hφ he₂φ [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The three curves along a triangle in a chart turn in it as the sides of a straight triangle:
they have continuous arguments, with `mx`, `my`, `mv` half turns at the vertices, `mv = mx + my`. -/
structure IsStraightTriangle (e₂ : C(closedBall (0 : ℂ) 1, S')) (φ : OpenPartialHomeomorph S' ℂ)
    (α β γ : Circle → S') : Prop where
  mem_source : ∀ z, e₂ z ∈ φ.source
  exists_angles : ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ) (mx my mv : ℤ),
    (∀ t ∈ Icc (-(π / 2)) (π / 2), α (σa t) = diskExtension e₂ (Complex.exp (t * Complex.I))) ∧
    (∀ t ∈ Icc (π / 2) π, γ (σc t) = diskExtension e₂ (Complex.exp (t * Complex.I))) ∧
    (∀ t ∈ Icc π (3 * π / 2), β (σb t) = diskExtension e₂ (Complex.exp (t * Complex.I))) ∧
    ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
    ContinuousOn Lb (Icc π (3 * π / 2)) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2),
      turn (chartVelocity φ α (σa t)) = Complex.exp ((2 * La t : ℝ) * Complex.I)) ∧
    (∀ t ∈ Icc (π / 2) π,
      turn (chartVelocity φ γ (σc t)) = Complex.exp ((2 * Lc t : ℝ) * Complex.I)) ∧
    (∀ t ∈ Icc π (3 * π / 2),
      turn (chartVelocity φ β (σb t)) = Complex.exp ((2 * Lb t : ℝ) * Complex.I)) ∧
    Lb (3 * π / 2) - La (-(π / 2)) + mx * π ∈ Ioo 0 π ∧ Lc π - Lb π + my * π ∈ Ioo 0 π ∧
    Lc (π / 2) - La (π / 2) + mv * π ∈ Ioo 0 π ∧ mv = mx + my

/-- **The glued triangle has the index of the old one** when the added triangle turns as one with
straight sides. -/
theorem hasTriangleIndex_glueMaps (hW : IsOpen W) (hd : Disjoint e.target W)
    {a b c : Fin d → Set S} (ha : ∀ k, a k ⊆ e.source) (hb : ∀ k, b k ⊆ e.source)
    (hc : ∀ k, c k ⊆ e.source) {α β γ : Circle → S'} {p q r : S'}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => α (Circle.exp θ))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ))
    (hα0 : ∀ s, velocity α s ≠ 0) (hβ0 : ∀ s, velocity β s ≠ 0) (hγ0 : ∀ s, velocity γ s ≠ 0)
    (ht : IsWhitneyTriangle (range α) (range β) (range γ) p q r e₂)
    (hstr : IsStraightTriangle e₂ φ α β γ) {x y v : SymmetricProductSpace S d} {μ : ℤ}
    (h : HasTriangleIndex mk a b c x y v u μ) :
    HasTriangleIndex mk (Fin.cons (range α) fun k => e '' a k)
      (Fin.cons (range β) fun k => e '' b k) (Fin.cons (range γ) fun k => e '' c k)
      (gluePoint e (x, p)) (gluePoint e (y, q)) (gluePoint e (v, r)) (glueMaps e e₂ u) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  obtain ⟨σa, σb, σc, La, Lb, Lc, mx, my, mv, ea, ec, eb, hac, hcc, hbc, hLa, hLc, hLb, kx, ky, kv,
    hm⟩ := hstr.exists_angles
  have hπ := Real.pi_pos
  have hI : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hm1 : ∀ z : ℂ, z = -Complex.I ∨ z = -1 ∨ z = Complex.I → ‖z‖ = 1 := by
    rintro z (rfl | rfl | rfl) <;> simp
  have v1 : ∀ (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1), Complex.exp (t * Complex.I) = w →
      diskExtension e₂ (Complex.exp (t * Complex.I)) = e₂ ⟨w, hI w hw⟩ := fun t w hw h => by
    rw [h]
    exact dif_pos _
  have x0 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have x1 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring]
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have y0 : Complex.exp ((π : ℝ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have w0 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    apply Complex.ext <;> simp
  have pa : α (σa (-(π / 2))) = p :=
    ((ea _ ⟨le_rfl, by linarith⟩).trans (v1 _ _ (by simp) x0)).trans (ht.1 _ rfl)
  have pb : β (σb (3 * π / 2)) = p :=
    ((eb _ ⟨by linarith, le_rfl⟩).trans (v1 _ _ (by simp) x1)).trans (ht.1 _ rfl)
  have qb : β (σb π) = q :=
    ((eb _ ⟨le_rfl, by linarith⟩).trans (v1 _ _ (by simp) y0)).trans (ht.2.1 _ rfl)
  have qc : γ (σc π) = q :=
    ((ec _ ⟨by linarith, le_rfl⟩).trans (v1 _ _ (by simp) y0)).trans (ht.2.1 _ rfl)
  have ra : α (σa (π / 2)) = r :=
    ((ea _ ⟨by linarith, le_rfl⟩).trans (v1 _ _ (by simp) w0)).trans (ht.2.2.1 _ rfl)
  have rc : γ (σc (π / 2)) = r :=
    ((ec _ ⟨le_rfl, by linarith⟩).trans (v1 _ _ (by simp) w0)).trans (ht.2.2.1 _ rfl)
  have hsrc : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension e₂ z ∈ φ.source := fun z hz => by
    rw [diskExtension, dif_pos hz]; exact he₂φ _
  have hmem : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    hI _ (Complex.norm_exp_ofReal_mul_I t)
  have tv : ∀ {g : Circle → S'} (s : Circle),
      (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g (Circle.exp θ)) →
      IsTangentVector (range g) (g s) (velocity g s) := fun s hg => by
    simpa using CurveFamily.isTangentVector_range_real_mul hg s 1
  have cx := isCornerAngle_gluePoint he hes (c := p) (A := range α) (B := range β)
    ⟨_, pa⟩ (pa ▸ tv _ hα) (hα0 _) (pb ▸ tv _ hβ) (hβ0 _) ha h4
  have cy := isCornerAngle_gluePoint he hes (c := q) (A := range β) (B := range γ)
    ⟨_, qb⟩ (qb ▸ tv _ hβ) (hβ0 _) (qc ▸ tv _ hγ) (hγ0 _) hb h5
  have cv := isCornerAngle_gluePoint he hes (c := r) (A := range α) (B := range γ)
    ⟨_, ra⟩ (ra ▸ tv _ hα) (hα0 _) (rc ▸ tv _ hγ) (hγ0 _) ha h6
  refine ⟨chartFrame hW hd φ (diskExtension (glueMaps e e₂ u)) Ψ, _, _, _, _, _, _,
    isTrivialization_chartFrame he hes hφ hs he₂ he₂φ hΨ,
    isBoundaryAngle_chartFrame he hes hφ hs he₂ he₂φ ha hα hα0 ea hac hLa h1,
    isBoundaryAngle_chartFrame he hes hφ hs he₂ he₂φ hc hγ hγ0 ec hcc hLc h2,
    isBoundaryAngle_chartFrame he hes hφ hs he₂ he₂φ hb hβ hβ0 eb hbc hLb h3,
    cx, cy, cv, ?_⟩
  rw [lineAngle_velocity hφ hα hβ (pb.trans pa.symm) ((ea _ ⟨le_rfl, by linarith⟩) ▸ hsrc _ (hmem _)) (hα0 _) (hβ0 _) (hLa _ ⟨le_rfl, by linarith⟩)
        (hLb _ ⟨by linarith, le_rfl⟩) kx,
    lineAngle_velocity hφ hβ hγ (qc.trans qb.symm) ((eb _ ⟨le_rfl, by linarith⟩) ▸ hsrc _ (hmem _)) (hβ0 _) (hγ0 _) (hLb _ ⟨le_rfl, by linarith⟩)
        (hLc _ ⟨by linarith, le_rfl⟩) ky,
    lineAngle_velocity hφ hα hγ (rc.trans ra.symm) ((ea _ ⟨by linarith, le_rfl⟩) ▸ hsrc _ (hmem _)) (hα0 _) (hγ0 _) (hLa _ ⟨by linarith, le_rfl⟩)
        (hLc _ ⟨le_rfl, by linarith⟩) kv, hμ, hm]
  push_cast
  ring

omit he hes hs he₂ hφ he₂φ in
/-- Renumbering the three families by one permutation keeps the index of a triangle. -/
theorem hasTriangleIndex_comp_perm {a b c : Fin d → Set S} (σ : Equiv.Perm (Fin d))
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (h : HasTriangleIndex mk a b c x y v u μ) :
    HasTriangleIndex mk (a ∘ σ) (b ∘ σ) (c ∘ σ) x y v u μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  exact ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, isBoundaryAngle_comp_perm σ h1,
    isBoundaryAngle_comp_perm σ h2, isBoundaryAngle_comp_perm σ h3, isCornerAngle_comp_perm σ h4,
    isCornerAngle_comp_perm σ h5, isCornerAngle_comp_perm σ h6, hμ⟩

omit hs he₂φ in
/-- **Adding a straight triangle keeps the index of every class**, when the families cross and the
new ones are, with one renumbering `σ`, the images of the old ones with the three new curves. -/
theorem keepsIndex_of_isStraightTriangle (hW : IsOpen W) (hd : Disjoint e.target W)
    {a b c : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    {a' b' c' : Fin (d + 1) → Circle → S'} (ha' : CurveFamily.IsCurveFamily a')
    (hb' : CurveFamily.IsCurveFamily b') (hc' : CurveFamily.IsCurveFamily c')
    (hab' : CurveFamily.Crosses a' b') (hbc' : CurveFamily.Crosses b' c')
    (hac' : CurveFamily.Crosses a' c') (σ : Equiv.Perm (Fin (d + 1)))
    {α β γ : Circle → S'}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => α (Circle.exp θ))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ))
    (hα0 : ∀ s, velocity α s ≠ 0) (hβ0 : ∀ s, velocity β s ≠ 0) (hγ0 : ∀ s, velocity γ s ≠ 0)
    (hσa : ∀ i, range (a' i) =
      (Fin.cons (range α) fun k => e '' range (a k) : _ → Set S') (σ i))
    (hσb : ∀ i, range (b' i) =
      (Fin.cons (range β) fun k => e '' range (b k) : _ → Set S') (σ i))
    (hσc : ∀ i, range (c' i) =
      (Fin.cons (range γ) fun k => e '' range (c k) : _ → Set S') (σ i))
    (has : ∀ k, range (a k) ⊆ e.source) (hbs : ∀ k, range (b k) ⊆ e.source)
    (hcs : ∀ k, range (c k) ⊆ e.source) {p q r : S'}
    (ht : IsWhitneyTriangle (range α) (range β) (range γ) p q r e₂)
    (hstr : IsStraightTriangle e₂ φ α β γ) :
    IsSplitTriple.KeepsIndex e e₂ p q r (range ∘ a) (range ∘ b) (range ∘ c) (range ∘ a')
      (range ∘ b') (range ∘ c') := by
  intro x y v u hu hu' hs μ
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨ν, hν, -⟩ := Polygon.exists_triangleIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hc hab hbc hac (ContinuousMap.HomotopicWith.refl u hu)
  have hν' := hasTriangleIndex_comp_perm σ (hasTriangleIndex_glueMaps he hes hφ hs he₂
    hstr.mem_source hW hd has hbs hcs hα hβ hγ hα0 hβ0 hγ0 ht hstr hν)
  rw [show (Fin.cons (range α) fun k => e '' range (a k) : _ → Set S') ∘ σ = range ∘ a' from
      funext fun i => (hσa i).symm,
    show (Fin.cons (range β) fun k => e '' range (b k) : _ → Set S') ∘ σ = range ∘ b' from
      funext fun i => (hσb i).symm,
    show (Fin.cons (range γ) fun k => e '' range (c k) : _ → Set S') ∘ σ = range ∘ c' from
      funext fun i => (hσc i).symm] at hν'
  have hold := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x y v)
  have hnew := Polygon.existsUnique_isTriangleIndex ha' hb' hc' hab' hbc' hac'
    (Quot.mk _ ⟨_, hu'⟩ : TriangleClass (torus (range ∘ a')) (torus (range ∘ b'))
      (torus (range ∘ c')) (gluePoint e (x, p)) (gluePoint e (y, q)) (gluePoint e (v, r)))
  constructor
  · intro hμ
    rw [hnew.unique hμ ⟨_, hu', rfl, hν'⟩]
    exact ⟨u, hu, rfl, hν⟩
  · intro hμ
    rw [hold.unique hμ ⟨u, hu, rfl, hν⟩]
    exact ⟨_, hu', rfl, hν'⟩

end FloerAnalysis.Stab

end
