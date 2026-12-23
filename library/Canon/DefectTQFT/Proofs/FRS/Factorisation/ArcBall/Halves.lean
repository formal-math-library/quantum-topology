/-
The ball with the arc and the graph that closes it, seen in the 3-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Outside
import Canon.Lemmas.FurtherTheory.FRSCorrelator.ClosingLift

/-!
# The two halves of the closed arc in the 3-sphere

In the 3-sphere from a model of the ball and the model read backwards, one lift of space shows the
ball with the arc inside the unit sphere and the graph that closes it outside, as the ribbons and
squares of the closed straight diagram in its chart.

## Main definitions

* `DefectTQFT.ArcBall.readInModel`: decorated points of a model read in space.

## Main results

* `DefectTQFT.ArcBall.map_arcInBall_fst`, `DefectTQFT.ArcBall.map_arcInBall_snd`: the inside.
* `DefectTQFT.ArcBall.map_outerRibbons_fst`, `DefectTQFT.ArcBall.map_outerRibbons_snd`: the outside.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Function
open CGP.UnitBall (ballLift ballFlip ballVal radialTwist)
open DefectTQFT.FRS
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

/-! ### Decorated points read in space -/

variable {C : Type u}

/-- A decorated point of a model read in space. -/
def readInModel (M : CGP.UnitBall.Model)
    (z : Σ w : M.W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (M.ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι z.1 z.2.2.1, z.2.2.2)

/-- A decorated point of space carried by the lift. -/
def liftPoint (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : (BordismB.sphere 2).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨closingLift z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) closingLift z.1 z.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) closingLift z.1 z.2.2.1, z.2.2.2⟩

/-- A map of a model into the 3-sphere that is the lift of a map of space, on decorated
points. -/
theorem push_eq_liftPoint (M : CGP.UnitBall.Model) {j : M.W.carrier → (BordismB.sphere 2).carrier}
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (z : Σ w : M.W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)
    (hj : j =ᶠ[𝓝 z.1] closingLift ∘ g ∘ M.ι) (hg : DifferentiableAt ℝ g (M.ι z.1)) :
    (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : (BordismB.sphere 2).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      liftPoint (pushSpace g (readInModel M z)) := by
  have hι : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι z.1 :=
    M.isSpaceModel.1.mdifferentiableAt (by simp)
  have hd : ∀ v : TangentSpace (𝓡∂ (2 + 1)) z.1,
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 v : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) closingLift (g (M.ι z.1))
          (fderiv ℝ g (M.ι z.1)
            (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι z.1 v : ℝ × ℝ × ℝ)) := fun v => by
    have h1 := mfderiv_comp_apply z.1 (g := closingLift ∘ g) (f := M.ι)
      ((contMDiff_closingLift.mdifferentiableAt (by simp)).comp _ hg.mdifferentiableAt) hι v
    rw [Function.comp_assoc] at h1
    refine ((DFunLike.congr_fun hj.mfderiv_eq v).trans h1).trans ?_
    refine (mfderiv_comp_apply (M.ι z.1) (contMDiff_closingLift.mdifferentiableAt (by simp))
      hg.mdifferentiableAt _).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  exact Sigma.ext hj.eq_of_nhds (heq_of_eq (Prod.ext (hd _) (Prod.ext (hd _) rfl)))

/-! ### The ball with the arc -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (M : CGP.UnitBall.Model)

theorem rotation_eq_iff {p : ℝ × ℝ × ℝ} {a b c : ℝ} :
    rotation p = (a, b, c) ↔ p = (c, b, -a) := by
  obtain ⟨p₁, p₂, p₃⟩ := p
  simp only [rotation_apply, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- The ribbons of the ball with the arc, read in space, lie on the first axis. -/
theorem readInModel_arcInBall (c : Bool → C) (e : c true ⟶ (c false)ᘁ) :
    readInModel M '' (arcInBall M ![c true, c false] e).figure.1 =
      curveBand (planeCurve 0) (0, 1, 0) (-1) (Ico (1 / 4) 1) (c true) ∪
        curveBand (planeCurve 0) (0, 1, 0) 1 (Ioc (-1) (-(1 / 4))) (c false) := by
  have hdc : ∀ t, deriv (planeCurve 0) t = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := fun t => by
    rw [deriv_planeCurve (by exact differentiable_const 0)]
    simp
  have hband : ∀ (b : Bool) (σ : ℝ), σ = -side b → ∀ (I : Set ℝ)
      (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      z ∈ curveBand (planeCurve 0) (0, 1, 0) σ I (c b) ↔
        ∃ t ∈ I, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
          z = ((t, 0, 0), (-(a * side b), 0, 0), (x, d, 0), c b) := fun b σ hσ I z => by
    subst hσ
    simp only [curveBand, mem_ofPred_eq, hdc, planeCurve]
    simp
  have e1 : (-1 : ℝ) = -side true := by simp [side]
  have e2 : (1 : ℝ) = -side false := by simp [side]
  ext z
  rw [mem_union]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [ribbon_figure] at hw
    obtain ⟨_, b, r, hr, a, ha, d, hd, x, hpos, hcol, hτ, hn⟩ := hw
    have hp : M.ι w.1 = (side b * r, 0, 0) := by
      simpa using rotation_eq_iff.1 (congrArg Prod.snd hpos :)
    have hτ' := rotation_eq_iff.1 ((mfderiv_ballPoint M w.1 w.2.1).symm.trans hτ)
    have hn' := rotation_eq_iff.1 ((mfderiv_ballPoint M w.1 w.2.2.1).symm.trans hn)
    have key : readInModel M w = ((side b * r, 0, 0), (-(a * side b), 0, 0), (x, d, 0), c b) := by
      refine Prod.ext hp (Prod.ext (hτ'.trans ?_) (Prod.ext (hn'.trans ?_) hcol)) <;> simp
    cases b
    · right
      exact (hband false 1 e2 _ _).2
        ⟨_, by simp [side]; constructor <;> linarith [hr.1, hr.2], a, ha, d, hd, x, key⟩
    · left
      exact (hband true (-1) e1 _ _).2 ⟨_, by simpa [side] using hr, a, ha, d, hd, x, key⟩
  · intro hz
    obtain ⟨b, t, r, hr, rfl, a, ha, d, hd, x, rfl⟩ : ∃ (b : Bool) (t r : ℝ),
        r ∈ Ico (1 / 4 : ℝ) 1 ∧ t = side b * r ∧ ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
          z = ((t, 0, 0), (-(a * side b), 0, 0), (x, d, 0), c b) := by
      rcases hz with hz | hz
      · obtain ⟨t, ht, h⟩ := (hband true (-1) e1 _ _).1 hz
        exact ⟨true, t, t, ht, by simp [side], h⟩
      · obtain ⟨t, ht, h⟩ := (hband false 1 e2 _ _).1 hz
        exact ⟨false, t, -t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [side], h⟩
    have hι : M.ι (M.σ (side b * r, 0, 0)) = (side b * r, 0, 0) := M.ι_σ (by
      have hs : side b ^ 2 = 1 := by cases b <;> simp [side]
      simp only [mul_pow, hs]
      nlinarith [hr.1, hr.2])
    set w := M.σ (side b * r, 0, 0)
    refine ⟨⟨w, surjInv (bijective_mfderiv_ι M w).surjective ((-(a * side b), 0, 0) : ℝ × ℝ × ℝ),
      surjInv (bijective_mfderiv_ι M w).surjective ((x, d, 0) : ℝ × ℝ × ℝ), c b⟩, ?_, ?_⟩
    · rw [ribbon_figure]
      refine ⟨0, b, r, hr, a, ha, d, hd, x, Prod.ext rfl ?_, rfl, ?_, ?_⟩
      · show rotation (M.ι w) = _
        rw [hι, rotation_apply]
        simp
      · refine (mfderiv_ballPoint M w _).trans ((congrArg rotation
          (surjInv_eq (bijective_mfderiv_ι M w).surjective _)).trans ?_)
        rw [rotation_apply]
        simp
      · refine (mfderiv_ballPoint M w _).trans ((congrArg rotation
          (surjInv_eq (bijective_mfderiv_ι M w).surjective _)).trans ?_)
        rw [rotation_apply]
        simp
    · exact Prod.ext hι (Prod.ext (surjInv_eq (bijective_mfderiv_ι M w).surjective _)
        (Prod.ext (surjInv_eq (bijective_mfderiv_ι M w).surjective _) rfl))

variable {M} {φ : ℝ → ℝ} {j₁ : M.W.carrier → (BordismB.sphere 2).carrier}
  {j₂ : M.W.reverse.carrier → (BordismB.sphere 2).carrier}

/-- **The ribbons inside, in the 3-sphere.** -/
theorem map_arcInBall_fst (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (h0 : φ 0 = 0)
    (hj₁ : j₁ = (fun p => ballFlip (ballLift (radialTwist φ p))) ∘ M.ι)
    (c : Bool → C) (e : c true ⟶ (c false)ᘁ) :
    ((arcInBall M ![c true, c false] e).figure.map j₁).1 =
      liftPoint '' (curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Ico (1 / 4) 1) (c true) ∪
        curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Ioc (-1) (-(1 / 4))) (c false)) := by
  set R := radialTwist φ
  have hband : ∀ (σ : ℝ) (I : Set ℝ) (X : C), (∀ t ∈ I, t ≠ 0 ∧ |t| < 1) →
      axisTwist φ '' I = I →
      pushSpace R '' curveBand (planeCurve 0) (0, 1, 0) σ I X =
        curveBand (planeCurve leftHeight) (0, 1, 0) σ I X := fun σ I X hI hIm => by
    have hp : Differentiable ℝ (planeCurve 0) := differentiable_planeCurve (differentiable_const 0)
    rw [image_curveBand (F' := ((0, 1, 0) : ℝ × ℝ × ℝ)) (fun t _ => hp t)
      (fun t ht => differentiableAt_radialTwist hφ hR (hI t ht).1)
      (fun t ht => fderiv_radialTwist_axis hφ hd hR (hI t ht).1)]
    rw [curveBand_congr (γ' := planeCurve leftHeight ∘ axisTwist φ) fun t ht => ?_,
      curveBand_comp (τ := 1) (by norm_num) (fun t ht => ⟨(hasDerivAt_axisTwist hφ
        (hI t ht).1).differentiableAt, by
          rw [(hasDerivAt_axisTwist hφ (hI t ht).1).deriv, one_mul]; exact hd _⟩)
        (fun t _ => differentiable_planeCurve (contDiff_leftHeight.differentiable (by simp)) _),
      mul_one, hIm]
    filter_upwards [isOpen_ne.mem_nhds (hI t ht).1,
      (continuous_abs.continuousAt (x := t)).eventually_lt_const (hI t ht).2] with s hs hs1
    have h1 : |axisTwist φ s| ≤ 1 := by
      have hm : Monotone φ := (strictMono_of_deriv_pos hd).monotone
      have hlow := hm (show 0 ≤ 1 - |s| by linarith)
      have hhigh := hm (show 1 - |s| ≤ 1 by linarith [abs_nonneg s])
      rw [h0] at hlow
      rw [hR 1 (by norm_num)] at hhigh
      unfold axisTwist
      split_ifs with h
      · rw [abs_of_pos h] at hlow hhigh
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos (not_lt.1 h), sub_neg_eq_add] at hlow hhigh
        exact abs_le.2 ⟨by linarith, by linarith⟩
    show radialTwist φ (planeCurve 0 s) = planeCurve leftHeight (axisTwist φ s)
    rw [show planeCurve 0 s = (s, 0, 0) from rfl, radialTwist_axis hR hs, planeCurve, leftHeight,
      closingBump_eq_zero ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩]
    simp
  obtain ⟨i1, i2⟩ := image_axisTwist hφ hd hR h0 (a := 1 / 4) ⟨by norm_num, by norm_num⟩
  have hI1 : ∀ t ∈ Ico (1 / 4 : ℝ) 1, t ≠ 0 ∧ |t| < 1 := fun t ht =>
    ⟨by linarith [ht.1], abs_lt.2 ⟨by linarith [ht.1], ht.2⟩⟩
  have hI2 : ∀ t ∈ Ioc (-1 : ℝ) (-(1 / 4)), t ≠ 0 ∧ |t| < 1 := fun t ht =>
    ⟨by linarith [ht.2], abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩⟩
  rw [← hband (-1) _ (c true) hI1 i1, ← hband 1 _ (c false) hI2 i2, ← image_union,
    ← readInModel_arcInBall M c e, image_image, image_image]
  refine image_congr fun z hz => ?_
  have hmem : readInModel M z ∈ _ := mem_image_of_mem (readInModel M) hz
  rw [readInModel_arcInBall M c e] at hmem
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, (t ≠ 0 ∧ |t| < 1) ∧ M.ι z.1 = (t, 0, 0) := by
    rcases hmem with h | h
    · obtain ⟨t, ht, h'⟩ := fst_mem_of_mem_curveBand h
      exact ⟨t, hI1 t ht, h'.symm⟩
    · obtain ⟨t, ht, h'⟩ := fst_mem_of_mem_curveBand h
      exact ⟨t, hI2 t ht, h'.symm⟩
  exact push_eq_liftPoint M z (by rw [hj₁]; exact EventuallyEq.rfl)
    (ht' ▸ differentiableAt_radialTwist hφ hR ht.1)

/-- **The coupon inside, in the 3-sphere.** -/
theorem map_arcInBall_snd (hR : ∀ t, 1 / 16 ≤ t → φ t = t)
    (hj₁ : j₁ = (fun p => ballFlip (ballLift (radialTwist φ p))) ∘ M.ι)
    (c : Fin 2 → C) (e : c 0 ⟶ (c 1)ᘁ) :
    ((arcInBall M c e).figure.map j₁).2 =
      {w | w.2 = Arrow.mk e ∧
        IsSameCoupon (closingLift ∘ unitSquare.domRestrict middleSquare) w.1} := by
  have hsmall : ∀ q ∈ unitSquare,
      (middleSquare q).1 ^ 2 + (middleSquare q).2.1 ^ 2 + (middleSquare q).2.2 ^ 2 ≤
        (15 / 16 : ℝ) ^ 2 := fun q hq => by
    simp only [middleSquare]
    nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hj : ∀ q ∈ unitSquare, ∀ w : M.W.carrier, M.ι w = middleSquare q →
      j₁ w = closingLift (middleSquare q) := fun q hq w hw => by
    rw [hj₁, comp_apply, hw, CGP.UnitBall.radialTwist_of_le hR
      ((Real.sqrt_le_left (by norm_num)).2 (hsmall q hq))]
    rfl
  refine (congrArg (fun S => (fun w : (unitSquare → M.W.carrier) × Arrow C => (j₁ ∘ w.1, w.2)) '' S)
    (coupon_figure M c e)).trans ?_
  ext ⟨w, A⟩
  constructor
  · rintro ⟨⟨w', _⟩, ⟨i, rfl, ρ, hρ, h1, h2⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
    refine ⟨rfl, ρ, fun q => hj _ (ρ q).2 _ ?_, h1, h2⟩
    refine (rotation_eq_iff.1 (congrArg Prod.snd (hρ q) :)).trans ?_
    simp [middleSquare]
  · rintro ⟨rfl, ρ, hρ, h1, h2⟩
    have hι : ∀ q : unitSquare, M.ι (M.σ (middleSquare (ρ q).1)) = middleSquare (ρ q).1 := fun q =>
      M.ι_σ ((hsmall _ (ρ q).2).trans (by norm_num))
    refine ⟨(fun q => M.σ (middleSquare (ρ q).1), _), ⟨0, rfl, ρ, fun q => ?_, h1, h2⟩,
      Prod.ext (funext fun q => (hj _ (ρ q).2 _ (hι q)).trans (hρ q).symm) rfl⟩
    refine Prod.ext rfl ?_
    show rotation (M.ι (M.σ (middleSquare (ρ q).1))) = _
    rw [hι, rotation_apply]
    simp [middleSquare]

/-! ### The graph outside -/

theorem isInteriorPoint_outerStrand_iff (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    outerStrand M r s ∈ (𝓡∂ (2 + 1)).interior M.W.reverse.carrier ↔
      1 < radSq (outerCurve r s) := by
  refine ⟨fun hint => ?_, outerPoint_interior M⟩
  refine one_lt_radSq_outerCurve r hs fun hr h0 => ?_
  subst h0
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, i.castSucc = r := by
    fin_cases r
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact absurd rfl hr
  have h : M.W.reverse.inEnd (endPoint i) ∈ (𝓡∂ (2 + 1)).boundary M.W.reverse.carrier := by
    rw [M.W.reverse.boundary_eq]
    exact Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (outerStrand_zero M i ▸ hint)) h

variable {X Y : C}

/-- The ribbons outside, read in space and inverted. -/
theorem readInModel_outerRibbons (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    (pushSpace invert ∘ readInModel M) '' (outerRibbons M g f).figure.1 =
      ⋃ r : Fin 3, curveBand (outerCurve r) (0, 1, 0) (-1)
        (Icc 0 1 ∩ outerCurve r ⁻¹' {v | 1 < radSq v}) ((![X, Y, X] : Fin 3 → C) r) := by
  have hinv : ∀ {v : ℝ × ℝ × ℝ}, radSq v ≠ 0 → ∀ w,
      fderiv ℝ invert (invert v) (fderiv ℝ invert v w) = w := fun {v} hv w => by
    have h' : radSq (invert v) ≠ 0 := by
      rw [radSq_invert]
      exact inv_ne_zero hv
    have hcomp := ((contDiffAt_invert h').differentiableAt (by simp)).hasFDerivAt.comp v
      ((contDiffAt_invert hv).differentiableAt (by simp)).hasFDerivAt
    rw [show invert ∘ invert = id from funext invert_invert] at hcomp
    exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id v)) w
  have key : ∀ (r : Fin 3), ∀ s ∈ Icc (0 : ℝ) 1, 1 < radSq (outerCurve r s) →
      ∀ (a b cc : ℝ) (A : C),
        pushSpace invert (readInModel M ⟨outerStrand M r s,
          (a * outward false) •
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand M r) (Icc 0 1) s (1 : ℝ),
          b • outerFraming M r s +
            cc • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand M r) (Icc 0 1) s (1 : ℝ), A⟩) =
        (outerCurve r s, (a * -1) • deriv (outerCurve r) s,
          (b * (frameWeight r s * radSq (outerCurve r s))) • ((0, 1, 0) : ℝ × ℝ × ℝ) +
            cc • deriv (outerCurve r) s, A) := by
    intro r s hs hv a b cc A
    have hv0 : radSq (outerCurve r s) ≠ 0 := (zero_lt_one.trans hv).ne'
    let L : TangentSpace (𝓡∂ (2 + 1)) (outerStrand M r s) →L[ℝ] ℝ × ℝ × ℝ :=
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι (outerStrand M r s)
    have hvel : L _ = _ := mfderiv_ι_velocity M r hs
    have hfr : L (outerFraming M r s) =
        fderiv ℝ invert (outerCurve r s)
          ((frameWeight r s * radSq (outerCurve r s)) • ((0, 1, 0) : ℝ × ℝ × ℝ)) := by
      refine (mfderiv_ι_outerFraming M r s).trans ?_
      rw [fderiv_invert hv0]
      have h0 : (outerCurve r s).2.1 = 0 := rfl
      simp [h0]
      field_simp
      rfl
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show invert (M.ι (outerPoint M (outerCurve r s))) = _
      rw [ι_outerPoint M hv.le, invert_invert]
    · show fderiv ℝ invert (M.ι (outerPoint M (outerCurve r s))) (L _) = _
      rw [ι_outerPoint M hv.le, map_smul, hvel, map_smul, hinv hv0]
      simp [outward]
    · show fderiv ℝ invert (M.ι (outerPoint M (outerCurve r s))) (L _) = _
      rw [ι_outerPoint M hv.le, map_add, map_smul, map_smul, hvel, hfr]
      simp only [map_add, map_smul, hinv hv0, smul_smul]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, cc, hint, rfl⟩, rfl⟩
    change Fin 3 at r
    have hv := (isInteriorPoint_outerStrand_iff r hs).1 hint
    exact ⟨r, s, ⟨hs, hv⟩, a, ha, _,
      mul_pos hb (mul_pos (frameWeight_pos r hs) (zero_lt_one.trans hv)), cc, key r s hs hv a b cc _⟩
  · rintro ⟨r, s, ⟨hs, hv⟩, a, ha, b, hb, cc, rfl⟩
    have hk := mul_pos (frameWeight_pos r hs) (zero_lt_one.trans hv)
    refine ⟨_, ⟨r, s, hs, a, ha, b / (frameWeight r s * radSq (outerCurve r s)), div_pos hb hk, cc,
      (isInteriorPoint_outerStrand_iff r hs).2 hv, rfl⟩, ?_⟩
    refine (key r s hs hv a _ cc _).trans ?_
    rw [div_mul_cancel₀ _ hk.ne']
    rfl

/-- **The ribbons outside, in the 3-sphere.** -/
theorem map_outerRibbons_fst (hj₂ : j₂ = ballLift ∘ M.ι) (g : 𝟙_ C ⟶ X ⊗ Xᘁ)
    (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    ((outerRibbons M g f).figure.map j₂).1 =
      liftPoint '' ⋃ r : Fin 3, curveBand (outerCurve r) (0, 1, 0) (-1)
        (Icc 0 1 ∩ outerCurve r ⁻¹' {v | 1 < radSq v}) ((![X, Y, X] : Fin 3 → C) r) := by
  refine Eq.trans ?_
    (congrArg (liftPoint '' ·) (readInModel_outerRibbons (M := M) g f))
  refine Eq.trans ?_ (image_image _ _ _).symm
  refine image_congr fun z hz => ?_
  obtain ⟨r, s, hs, a, -, b, -, cc, hint, rfl⟩ := hz
  change Fin 3 at r
  have hv := (isInteriorPoint_outerStrand_iff r hs).1 hint
  have hne : radSq (M.ι (outerStrand M r s)) ≠ 0 := by
    rw [outerStrand, ι_outerPoint M hv.le, radSq_invert]
    exact inv_ne_zero (zero_lt_one.trans hv).ne'
  refine push_eq_liftPoint (g := invert) M _ ?_ ((contDiffAt_invert hne).differentiableAt (by simp))
  have hopen : IsOpen {w : M.W.carrier | radSq (M.ι w) ≠ 0} :=
    (isOpen_ne.preimage (contDiff_radSq.continuous.comp M.isSpaceModel.1.continuous))
  rw [hj₂]
  filter_upwards [hopen.mem_nhds hne] with w hw
  have hw' : radSq (invert (M.ι w)) ≠ 0 := by
    rw [radSq_invert]
    exact inv_ne_zero hw
  exact (congrArg ballLift (invert_invert (M.ι w))).symm.trans (ballLift_invert hw')

/-- **The coupons outside, in the 3-sphere.** -/
theorem map_outerRibbons_snd (hj₂ : j₂ = ballLift ∘ M.ι) (g : 𝟙_ C ⟶ X ⊗ Xᘁ)
    (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    ((outerRibbons M g f).figure.map j₂).2 =
      {w | w.2 = Arrow.mk g ∧
          IsSameCoupon (closingLift ∘ unitSquare.domRestrict startSquare) w.1} ∪
        {w | w.2 = Arrow.mk f ∧
          IsSameCoupon (closingLift ∘ unitSquare.domRestrict stopSquare) w.1} := by
  have hj : ∀ c, ∀ q ∈ unitSquare, j₂ (outerPlaque M c q) = closingLift (outerSquare c q) :=
    fun c q hq => by
      have hv := one_lt_radSq_outerSquare c hq
      rw [hj₂]
      show ballLift (M.ι (outerPoint M (outerSquare c q))) = _
      rw [ι_outerPoint M hv.le, ballLift_invert (zero_lt_one.trans hv).ne']
  have key : ∀ (c : Fin 2) (A : Arrow C),
      (fun w : (unitSquare → M.W.reverse.carrier) × Arrow C => (j₂ ∘ w.1, w.2)) ''
        {w | w.2 = A ∧ IsSameCoupon (unitSquare.domRestrict (outerPlaque M c)) w.1} =
      {w | w.2 = A ∧ IsSameCoupon (closingLift ∘ unitSquare.domRestrict (outerSquare c)) w.1} := by
    intro c A
    ext ⟨w, A'⟩
    constructor
    · rintro ⟨⟨w', _⟩, ⟨rfl, ρ, hρ, h1, h2⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
      exact ⟨rfl, ρ, fun q => (congrArg j₂ (hρ q)).trans (hj c _ (ρ q).2), h1, h2⟩
    · rintro ⟨rfl, ρ, hρ, h1, h2⟩
      exact ⟨(fun q => outerPlaque M c (ρ q).1, _), ⟨rfl, ρ, fun q => rfl, h1, h2⟩,
        Prod.ext (funext fun q => (hj c _ (ρ q).2).trans (hρ q).symm) rfl⟩
  refine Eq.trans (congrArg (fun S => (fun w : (unitSquare → M.W.reverse.carrier) × Arrow C =>
    (j₂ ∘ w.1, w.2)) '' S) (show (outerRibbons M g f).figure.2 =
      {w | w.2 = Arrow.mk g ∧ IsSameCoupon (unitSquare.domRestrict (outerPlaque M 0)) w.1} ∪
      {w | w.2 = Arrow.mk f ∧ IsSameCoupon (unitSquare.domRestrict (outerPlaque M 1)) w.1}
      from ?_)) ?_
  · ext w
    show (∃ c : Fin 2, w.2 = Arrow.mk ((outerColouring g f).coupon c) ∧ _) ↔ _
    rw [Fin.exists_fin_two]
    rfl
  · rw [image_union, key, key]
    rfl

end DefectTQFT.ArcBall

end
