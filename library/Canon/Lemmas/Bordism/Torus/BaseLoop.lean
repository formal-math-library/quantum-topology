import Canon.Lemmas.Bordism.Torus.BaseDisc
import Canon.Lemmas.Bordism.Torus.InvertibleObject

/-!
# The circle factor of a closed 1-morphism cut in two

On `B × S¹ × ℝ` the first coordinate of the circle cuts the closed 1-morphism in two halves.  For
the structure made from one on `B × ℝ²` this is the circle round the point `(1, 0)` of the plane,
cut in two.

## Main definitions

* `FurtherTheorems.TorusCircles.loopMap`: the functions that cut the circle factor in two.

## Main results

* `FurtherTheorems.TorusCircles.fits_loopMap`: they fit.
* `FurtherTheorems.TorusCircles.piZero_mk_cell_ringStr`: the circle in the plane.
* `FurtherTheorems.TorusCircles.CircleInvertible.invHor_horFace_circle`: the circle is invertible.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.TorusCircles

variable {κ : Type} [Fintype κ] {b : κ → ℕ}

/-- The first coordinate of the circle round `(1, 0)`, and the level of the line read
downwards. -/
def loopMap (z : LineSpace (sphereDims b 1)) : Fin (1 + 1) → ℝ :=
  ![(polarParam ![1, 0] (1 / 4) 2 z).2 0, affineFun (-1) 0 z.2]

/-- The functions are smooth. -/
theorem contDiff_loopMap : ContDiff ℝ ∞ (loopMap (b := b)) :=
  contDiff_pair ((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp (contDiff_polarParam _ _ _).snd)
    (contDiff_affineFun.comp contDiff_snd)

/-- The derivative of the first function. -/
theorem fderiv_polarParam_zero (z u : LineSpace (sphereDims b 1)) :
    fderiv ℝ (fun z => (polarParam (b := b) ![1, 0] (1 / 4) 2 z).2 0) z u =
      polarRadius 2 (z.2 + 1 / 4) * loopPart u.1 0 +
        deriv (polarRadius 2) (z.2 + 1 / 4) * u.2 * loopPart z.1 0 := by
  have h := hasFDerivAt_pi'.1 (((contDiff_polarParam (b := b) ![1, 0] (1 / 4) 2).differentiable
    (by simp) z).hasFDerivAt.snd) 0
  rw [h.fderiv, fderiv_polarParam]
  rfl

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- **The functions cut every closed 1-morphism in two.** -/
theorem fits_loopMap (P : StructuredSubset F E n (LineSpace (sphereDims b 1)))
    (hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ) : P.Fits loopMap Cuts.circleCuts := by
  have hbox : ∀ {z : LineSpace (sphereDims b 1)}, Cuts.circleCuts.InBox (loopMap z) →
      -1 / 16 < z.2 ∧ z.2 < 1 / 16 := fun {z} hb => by
    obtain ⟨h₁, h₂⟩ : -1 / 16 < -1 * z.2 + 0 ∧ -1 * z.2 + 0 < 1 / 16 := hb 1
    exact ⟨by linarith, by linarith⟩
  have hd : ∀ z u : LineSpace (sphereDims b 1),
      fderiv ℝ (affineFun (-1) 0 ∘ Prod.snd) z u = -u.2 := fun z u => by
    have h : HasFDerivAt (affineFun (-1) 0 ∘ Prod.snd) _ z :=
      ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul (-1)).add_const 0
    rw [h.fderiv]
    simp
  refine ⟨⟨sphereProd (sphereDims b 1) ×ˢ Icc (-1 / 16) (1 / 16),
    fun z hz => hP ▸ ⟨hz.1, mem_univ _⟩, (isCompact_sphereProd _).prod isCompact_Icc,
    fun z hz hb => ⟨(hP ▸ hz : z ∈ _ ×ˢ _).1, (hbox hb).1.le, (hbox hb).2.le⟩⟩,
    P.transversal_pair ((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp (contDiff_polarParam _ _ _).snd)
      (contDiff_affineFun.comp contDiff_snd) (fun j z hz hb hj x y => ?_) fun j z hz hb _ => ?_⟩
  · have hz' := (hP ▸ hz : z ∈ sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)).1
    obtain ⟨h₁, h₂⟩ := hbox hb
    set R := polarRadius 2 (z.2 + 1 / 4) with hR
    have hR₂ : R ^ 2 = z.2 + 1 / 4 := polarRadius_sq two_pos (by linarith)
    have hR₀ : 0 < R := polarRadius_pos two_pos _
    have h1 : loopPart z.1 0 ^ 2 + loopPart z.1 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans
      (hz' none)
    have hθ : loopPart z.1 1 ≠ 0 := fun h0 => by
      rw [h0] at h1
      have h3 : (R * loopPart z.1 0) ^ 2 = z.2 + 1 / 4 := by
        rw [mul_pow, hR₂]
        linear_combination (z.2 + 1 / 4) * h1
      obtain ⟨h4, h5⟩ : Cuts.circleCuts.left 0 j ≤ 1 + R * loopPart z.1 0 ∧
        1 + R * loopPart z.1 0 ≤ Cuts.circleCuts.right 0 j := hj
      obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
        rcases j with ⟨_ | _ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
          absurd hj (show ¬ j + 3 < 3 by omega)]
      · replace h5 : 1 + R * loopPart z.1 0 ≤ 1 / 8 := h5
        nlinarith
      · replace h4 : 7 / 8 ≤ 1 + R * loopPart z.1 0 := h4
        replace h5 : 1 + R * loopPart z.1 0 ≤ 9 / 8 := h5
        nlinarith
      · replace h4 : 15 / 8 ≤ 1 + R * loopPart z.1 0 := h4
        nlinarith
    let α := -(x + deriv (polarRadius 2) (z.2 + 1 / 4) * y * loopPart z.1 0) / (R * loopPart z.1 1)
    refine ⟨(fun o => match o with
      | none => ![-(α * loopPart z.1 1), α * loopPart z.1 0]
      | some _ => 0, -y), ?_, ?_, ?_⟩
    · rw [hP]
      refine (mem_tangentSpace_sphereProd hz').2 ?_
      rintro (_ | i)
      · refine (Fin.sum_univ_two _).trans ?_
        show loopPart z.1 0 * -(α * loopPart z.1 1) + loopPart z.1 1 * (α * loopPart z.1 0) = 0
        ring
      · exact Finset.sum_eq_zero fun _ _ => mul_zero _
    · refine (fderiv_polarParam_zero z _).trans ?_
      show R * -(α * loopPart z.1 1) + _ * -y * loopPart z.1 0 = x
      have : α * (R * loopPart z.1 1) = _ := div_mul_cancel₀ _ (mul_ne_zero hR₀.ne' hθ)
      linear_combination -this
    · rw [hd, neg_neg]
  · refine ⟨(0, 1), ?_, by rw [hd]; norm_num⟩
    rw [hP]
    exact (mem_tangentSpace_sphereProd (hP ▸ hz : z ∈ _ ×ˢ _).1).2
      fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _

/-- Cuts of the functions between the saddle and the circle that fit on a square fit on the product
with the plane. -/
theorem fits_cupFun (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) {r : ℝ} {p q : ℕ} {J : Cuts p q}
    (h : ∀ {I : Cuts 0 0}, I.IsSquare → I.PlaneFits univ univ (fun x _ => x) (cupFun r) J) :
    N.Fits (planeMap (fun x _ => x) (cupFun r) ∘ Prod.snd) J :=
  (fits_snd N hN (Cuts.mk (IntSimplex.const 0 0 (-3) 3 (by norm_num))
    (IntSimplex.const 0 0 (-3) 3 (by norm_num)))).comp_planeMap contDiff_snd
      (contDiff_planeMap_cupFun_apply r) (fun _ _ => mem_univ _)
      (h (Fin.forall_fin_two.2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩))

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **The circle in the plane, cut in two**, is the closed 1-morphism that it gives. -/
theorem piZero_mk_cell_ringStr (hn : n = ∑ i, b i + 2) (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ)
    (hc : N.Fits (planeMap (fun x _ => x) circleFun ∘ Prod.snd) Cuts.circleCuts) :
    SSet.π₀.mk ((ringStr hn N hN).cell loopMap contDiff_loopMap _ (fits_loopMap _ rfl)) =
      SSet.π₀.mk (N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp contDiff_snd) _ hc) := by
  obtain ⟨g, L, H⟩ := isCentrePath_polarStr N hN hn ![1, 0] (1 / 4) two_pos
  have hx : ∀ x : Fin (1 + 1) → ℝ, circleFun (x 0) (x 1) =
      affineFun (-1) 0 (sumSq (x - ![1, 0]) - 1 / 4) := fun x => by
    rw [circleFun_apply, affineFun, show sumSq (x - ![1, 0]) = (x 0 - 1) ^ 2 + (x 1 - 0) ^ 2 from
      Fin.sum_univ_two _]
    ring
  refine (H.piZero_mk_cell_eq contDiff_loopMap (fits_loopMap _ rfl) (fits_loopMap _ rfl)).symm.trans
    (piZero_mk_cell_polarStr N hN hn two_pos (s := fun v => v.2 0)
      ((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_snd)
      (τ := fun x => circleFun (x 0) (x 1)) (contDiff_pi.1 (contDiff_planeMap_cupFun_apply 1) 1)
      contDiff_affineFun (U := univ) (K := Icc (-1 / 16) (1 / 16)) isOpen_univ isClosed_Icc
      (subset_univ _) (fun w hw => by linarith [hw.1]) (fun x _ _ => hx x) (fun w h₁ h₂ => ?_)
      (fun x h₁ h₂ => ?_) hc (fits_loopMap _ rfl))
  · obtain ⟨h₃, h₄⟩ : -1 / 16 < -1 * w + 0 ∧ -1 * w + 0 < 1 / 16 := ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rw [hx] at h₁ h₂
    obtain ⟨h₃, h₄⟩ : -1 / 16 < -1 * (sumSq (x - ![1, 0]) - 1 / 4) + 0 ∧
      -1 * (sumSq (x - ![1, 0]) - 1 / 4) + 0 < 1 / 16 := ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

/-- The first function, cut off away from the level zero. -/
def loopHeight (z : LineSpace (sphereDims b 1)) : ℝ :=
  1 + Real.smoothTransition (200 * (1 / 64 - z.2 ^ 2)) *
    ((polarParam ![1, 0] (1 / 4) 2 z).2 0 - 1)

/-- The cut off function is smooth. -/
theorem contDiff_loopHeight : ContDiff ℝ ∞ (loopHeight (b := b)) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2)))).mul
      (((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp (contDiff_polarParam _ _ _).snd).sub
        contDiff_const))

omit [Fintype κ] in
/-- The cut off function lies between the outer intervals. -/
theorem between_loopHeight : Between (loopHeight (b := b))
    (Cuts.circleCuts.select (SimplexCategory.δ 1) (𝟙 _)) := fun z hz => by
  have hθ : loopPart z.1 0 ^ 2 + loopPart z.1 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans
    (hz.1 none)
  show 1 / 8 < 1 + Real.smoothTransition (200 * (1 / 64 - z.2 ^ 2)) *
      (1 + polarRadius 2 (z.2 + 1 / 4) * loopPart z.1 0 - 1) ∧
    1 + Real.smoothTransition (200 * (1 / 64 - z.2 ^ 2)) *
      (1 + polarRadius 2 (z.2 + 1 / 4) * loopPart z.1 0 - 1) < 15 / 8
  rw [add_sub_cancel_left]
  rcases le_or_gt (1 / 64) (z.2 ^ 2) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |z.2| < 1 / 8 from abs_lt_of_sq_lt_sq (by linarith)
      (by norm_num))
    have hR : polarRadius 2 (z.2 + 1 / 4) ^ 2 = z.2 + 1 / 4 := polarRadius_sq two_pos (by linarith)
    set y := polarRadius 2 (z.2 + 1 / 4) * loopPart z.1 0 with hy
    have hy2 : y ^ 2 ≤ 3 / 8 := by
      rw [hy, mul_pow, hR]
      nlinarith [sq_nonneg (loopPart z.1 1), sq_nonneg (loopPart z.1 0)]
    have h0 := Real.smoothTransition.nonneg (200 * (1 / 64 - z.2 ^ 2))
    have h1 := Real.smoothTransition.le_one (200 * (1 / 64 - z.2 ^ 2))
    have hy' : |y| < 7 / 8 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
    have key : |Real.smoothTransition (200 * (1 / 64 - z.2 ^ 2)) * y| < 7 / 8 := by
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hy'
    obtain ⟨h₃, h₄⟩ := abs_lt.1 key
    exact ⟨by linarith, by linarith⟩

/-- **The two halves make up the closed 1-morphism.** -/
theorem horFace_cell_loopMap (P : StructuredSubset F E n (LineSpace (sphereDims b 1)))
    (hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ) :
    (P.cell loopMap contDiff_loopMap _ (fits_loopMap P hP)).horFace 1 =
      P.cell _ (contDiff_pair contDiff_loopHeight (contDiff_affineFun.comp contDiff_snd)) _
        (fits_affine P hP contDiff_loopHeight (neg_ne_zero.2 one_ne_zero) (e := 0)
          between_loopHeight) := by
  rw [Cell.horFace, P.reindex_cell]
  refine P.cell_eq_of_eqOn_isOpen _ _ _ _ (O := {z | z.2 ^ 2 < 1 / 100})
    (K := {z | z.2 ^ 2 ≤ 1 / 256}) (isOpen_lt (continuous_snd.pow 2) continuous_const)
    (isClosed_le (continuous_snd.pow 2) continuous_const)
    (fun z hz => lt_of_le_of_lt (show z.2 ^ 2 ≤ 1 / 256 from hz) (by norm_num)) (fun z hz => ?_)
    (fun z _ hb => ?_) fun z _ hb => ?_
  · have hz' : z.2 ^ 2 < 1 / 100 := hz
    rw [loopMap, loopHeight, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 200 * (1 / 64 - z.2 ^ 2) by linarith), one_mul, add_sub_cancel]
    rfl
  all_goals
    obtain ⟨h₁, h₂⟩ : -1 / 16 < -1 * z.2 + 0 ∧ -1 * z.2 + 0 < 1 / 16 := hb 1
    show z.2 ^ 2 ≤ 1 / 256
    nlinarith

/-- **The circle in the plane is invertible** when the closed 1-morphism that it gives is. -/
theorem CircleInvertible.invHor_horFace_circle (hC : IsSymmetricMonoidalComplete C)
    {hn : n = ∑ i, b i + 2} {N : StructuredSubset F E n (PlaneSpace b)}
    {hN : N.carrier = sphereProd b ×ˢ univ} (hP : CircleInvertible Z hn N hN)
    (hc : N.Fits (planeMap (fun x _ => x) circleFun ∘ Prod.snd) Cuts.circleCuts) :
    InvHor C Z ((N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp contDiff_snd) _ hc).horFace
      1) := by
  refine (invHor_congr hC (Cell.cls_reindex _ _ (piZero_mk_cell_ringStr hn N hN hc))).1 ?_
  exact (congrArg (InvHor C Z) (horFace_cell_loopMap (ringStr hn N hN) rfl)).mpr
    (hP _ contDiff_loopHeight (-1) 0 _ _ (neg_ne_zero.2 one_ne_zero) between_loopHeight)

end FurtherTheorems.TorusCircles
