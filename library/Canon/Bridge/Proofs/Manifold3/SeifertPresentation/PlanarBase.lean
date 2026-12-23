/-
The pants of Seifert blocks as the sphere less three round discs.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertThree.BlocksFilling
import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphereOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.SurgeredPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscFamilySqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscTheorem

/-!
# The planar base of Seifert blocks

The compact pants of Seifert blocks are the Riemann sphere less three open discs, the first about
infinity, whose parametrisations run along the boundary circles against their directions. By the
disc theorem a homeomorphism of the sphere carries any three round discs of one radius to them,
and a fourth round disc to a disc inside the pants.

## Main definitions

* `Manifold3.SeifertBlocks.endDisc`: the discs at the ends of the pants and one inside them.
* `Manifold3.SeifertBlocks.planarPart`: the compact pants in the sphere.

## Main results

* `Manifold3.SeifertBlocks.exists_homeomorph_endDisc`: the homeomorphism of the sphere.
-/

open Set Metric Topology Filter
open Canon (RiemannSphere.inversion blocksComplement)

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The centres of the discs at the two inner ends and of the disc inside the pants. -/
def innerCentre : Fin 3 → ℂ :=
  ![0, ((3 / 4 : ℝ) : ℂ), -1]

/-- The discs at the three ends of the pants, the first about infinity, and a disc inside the
pants, with radius `2` at the outer and `1/4` at the other ends. -/
def endDisc : Fin 4 → ℂ → OnePoint ℂ :=
  Matrix.vecCons (fun w => RiemannSphere.inversion (((1 / 2 : ℝ) : ℂ) * w : ℂ))
    fun i w => ((innerCentre i + ((1 / 4 : ℝ) : ℂ) * w : ℂ) : OnePoint ℂ)

/-- The pants with outer radius `2` and inner radii `1/4`, in the sphere. -/
def planarPart : Set (OnePoint ℂ) :=
  (↑) '' holedAnnulus 1

theorem endDisc_zero (w : ℂ) :
    endDisc 0 w = RiemannSphere.inversion (((1 / 2 : ℝ) : ℂ) * w : ℂ) := rfl

theorem endDisc_succ (i : Fin 3) (w : ℂ) :
    endDisc i.succ w = ((innerCentre i + ((1 / 4 : ℝ) : ℂ) * w : ℂ) : OnePoint ℂ) := rfl

theorem continuous_endDisc (a : Fin 4) : Continuous (endDisc a) := by
  induction a using Fin.cases with
  | zero =>
    exact Canon.RiemannSphere.continuous_inversion.comp
      (OnePoint.continuous_coe.comp (continuous_const_mul _))
  | succ i => exact OnePoint.continuous_coe.comp (by fun_prop)

theorem injective_endDisc (a : Fin 4) : Function.Injective (endDisc a) := by
  induction a using Fin.cases with
  | zero =>
    intro v w h
    have := OnePoint.coe_injective
      (Canon.RiemannSphere.inversionHomeomorph.injective (a₁ := ((_ : ℂ) : OnePoint ℂ)) h)
    exact mul_left_cancel₀ (by norm_num) this
  | succ i =>
    exact fun v w h => mul_left_cancel₀ (by norm_num) (add_left_cancel (OnePoint.coe_injective h))

theorem isPositiveAt_endDisc (a : Fin 4) :
    Canon.RiemannSphere.orientation.IsPositiveAt (endDisc a) 0 := by
  have haff : ∀ c b : ℂ, c ≠ 0 →
      Canon.IsPlaneOrientationPreservingAt (fun w : ℂ => b + c * w) 0 := fun c b hc =>
    (Canon.isPlaneOrientationPreservingAt_affine hc b 0).congr
      (Eventually.of_forall fun w => by ring)
  induction a using Fin.cases with
  | zero =>
    exact (Canon.RiemannSphere.isPositiveAt_inversion _).comp
      (f := fun w : ℂ => ((1 / 2 : ℝ) : ℂ) * w)
      ((haff _ 0 (by norm_num)).congr (Eventually.of_forall fun w => zero_add _)) (by fun_prop)
      univ_mem (Canon.RiemannSphere.continuous_inversion.comp OnePoint.continuous_coe).continuousOn
      (Canon.RiemannSphere.inversionHomeomorph.injective.comp OnePoint.coe_injective).injOn
  | succ i =>
    exact (Canon.RiemannSphere.isPositiveAt_coe _).comp
      (f := fun w : ℂ => innerCentre i + ((1 / 4 : ℝ) : ℂ) * w) (haff _ _ (by norm_num))
      (by fun_prop) univ_mem OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn

/-- The closed disc about infinity is the part of radius at least two, the open one that of radius
more than two. -/
theorem endDisc_zero_mem_iff {v : ℂ} :
    ((v : OnePoint ℂ) ∈ endDisc 0 '' closedBall 0 1 ↔ 2 ≤ ‖v‖) ∧
      ((v : OnePoint ℂ) ∈ endDisc 0 '' ball 0 1 ↔ 2 < ‖v‖) := by
  have hw : ∀ w : ℂ, endDisc 0 w = (v : OnePoint ℂ) ↔ v ≠ 0 ∧ w = 2 * v⁻¹ := by
    intro w
    constructor
    · intro h
      have h' := congrArg RiemannSphere.inversion h
      rw [endDisc_zero, Canon.RiemannSphere.inversion_inversion] at h'
      have hv : v ≠ 0 := by rintro rfl; simp [Canon.RiemannSphere.inversion] at h'
      simp only [Canon.RiemannSphere.inversion, OnePoint.elim_some, if_neg hv,
        OnePoint.coe_eq_coe] at h'
      refine ⟨hv, ?_⟩
      rw [← h']
      push_cast
      ring
    · rintro ⟨hv, rfl⟩
      rw [endDisc_zero, Canon.RiemannSphere.inversion, OnePoint.elim_some, if_neg (by simp [hv])]
      push_cast
      congr 1
      field_simp
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨w, hw1, e⟩
    obtain ⟨hv, rfl⟩ := (hw w).1 e
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_two, ← div_eq_mul_inv,
      div_le_one (norm_pos_iff.2 hv)] at hw1
    exact hw1
  · have hv : v ≠ 0 := norm_pos_iff.1 (two_pos.trans_le h)
    refine ⟨2 * v⁻¹, ?_, (hw _).2 ⟨hv, rfl⟩⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_two, ← div_eq_mul_inv,
      div_le_one (norm_pos_iff.2 hv)]
    exact h
  · rintro ⟨w, hw1, e⟩
    obtain ⟨hv, rfl⟩ := (hw w).1 e
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_two, ← div_eq_mul_inv,
      div_lt_one (norm_pos_iff.2 hv)] at hw1
    exact hw1
  · have hv : v ≠ 0 := norm_pos_iff.1 (two_pos.trans h)
    refine ⟨2 * v⁻¹, ?_, (hw _).2 ⟨hv, rfl⟩⟩
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_two, ← div_eq_mul_inv,
      div_lt_one (norm_pos_iff.2 hv)]
    exact h

/-- Points of the closed inner discs lie at distance at most `1/4` from the centres. -/
theorem norm_sub_innerCentre_le {i : Fin 3} {v w : ℂ} (hw : ‖w‖ ≤ 1)
    (h : endDisc i.succ w = (v : OnePoint ℂ)) : ‖v - innerCentre i‖ ≤ 1 / 4 := by
  rw [endDisc_succ, OnePoint.coe_eq_coe] at h
  subst h
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The closed discs are disjoint. -/
theorem disjoint_endDisc :
    Pairwise fun a b => Disjoint (endDisc a '' closedBall 0 1) (endDisc b '' closedBall 0 1) := by
  have hout : ∀ i : Fin 3,
      Disjoint (endDisc 0 '' closedBall 0 1) (endDisc i.succ '' closedBall 0 1) := fun i => by
    refine disjoint_left.2 ?_
    rintro p hp ⟨w, hw, rfl⟩
    rw [endDisc_succ] at hp
    have h1 := (endDisc_zero_mem_iff.1.1 hp).trans (norm_add_le _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h1
    have h2 : ‖innerCentre i‖ ≤ 1 := by fin_cases i <;> norm_num [innerCentre]
    nlinarith [mem_closedBall_zero_iff.1 hw]
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd rfl hab
    | succ j => exact hout j
  | succ i =>
    induction b using Fin.cases with
    | zero => exact (hout i).symm
    | succ j =>
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
      have h1 := norm_sub_innerCentre_le (mem_closedBall_zero_iff.1 hv)
        (rfl : endDisc i.succ v = ((innerCentre i + ((1 / 4 : ℝ) : ℂ) * v : ℂ) : OnePoint ℂ))
      have h2 := norm_sub_innerCentre_le (mem_closedBall_zero_iff.1 hw) (e.trans rfl)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (innerCentre i)
        (innerCentre i + ((1 / 4 : ℝ) : ℂ) * v) (innerCentre j)
      rw [norm_sub_rev] at h1
      have h4 : 3 / 4 ≤ ‖innerCentre i - innerCentre j‖ := by
        have : i ≠ j := fun h => hab (congrArg Fin.succ h)
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl this
          | (simp [innerCentre]; norm_num)
      linarith

/-- The compact pants are the sphere less the open discs at the ends. -/
theorem planarPart_eq : planarPart = (⋃ i : Fin 3, endDisc i.castSucc '' ball 0 1)ᶜ := by
  have hmem : ∀ {c : ℂ} {p : ℂ},
      (p : OnePoint ℂ) ∈ (fun w : ℂ => ((c + ((1 / 4 : ℝ) : ℂ) * w : ℂ) : OnePoint ℂ)) '' ball 0 1 ↔
        ‖p - c‖ < 1 / 4 := by
    intro c p
    constructor
    · rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hw]
    · intro h
      refine ⟨4 * (p - c), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, RCLike.norm_ofNat]
        linarith
      · push_cast
        congr 1
        ring
  ext p
  induction p using OnePoint.rec with
  | infty =>
    simp only [planarPart, mem_image, OnePoint.coe_ne_infty, and_false, exists_false, false_iff,
      mem_compl_iff, not_not]
    exact mem_iUnion.2 ⟨0, 0, mem_ball_self one_pos,
      by simp [endDisc_zero, Canon.RiemannSphere.inversion]⟩
  | coe p =>
    rw [planarPart, OnePoint.coe_injective.mem_set_image, mem_holedAnnulus_one, mem_compl_iff,
      mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩ ⟨i, hi⟩
      fin_cases i
      · linarith [endDisc_zero_mem_iff.2.1 hi]
      · have := (hmem (c := innerCentre 0)).1 hi
        simp [innerCentre] at this
        linarith
      · have := (hmem (c := innerCentre 1)).1 hi
        simp only [innerCentre, Matrix.cons_val_one, Matrix.cons_val_zero] at this
        linarith
    · intro h
      refine ⟨not_lt.1 fun h1 => h ⟨0, endDisc_zero_mem_iff.2.2 h1⟩, not_lt.1 fun h2 => h ⟨1, ?_⟩,
        not_lt.1 fun h3 => h ⟨2, ?_⟩⟩
      · exact (hmem (c := innerCentre 0)).2 (by simpa [innerCentre] using h2)
      · exact (hmem (c := innerCentre 1)).2 (by simpa [innerCentre] using h3)

/-- A homeomorphism of the sphere carries four round discs of one radius to the discs at the ends
of the pants and the disc inside, and the sphere less the first three to the compact pants. -/
theorem exists_homeomorph_endDisc {y : Fin 4 → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : Pairwise fun a b => Disjoint (closedBall (y a) ρ) (closedBall (y b) ρ)) :
    ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ a, ∀ w ∈ closedBall (0 : ℂ) 1, ψ ((y a + ρ * w : ℂ) : OnePoint ℂ) = endDisc a w) ∧
      ψ '' blocksComplement (y ∘ Fin.castSucc) ρ = planarPart := by
  have sphereT := Canon.RiemannSphere.isClosedTopologicalManifold_onePoint
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨D₁, hD₁⟩ := Canon.StringNet.DiscFamily.exists_eqOn_of_disjoint
    (o := Canon.RiemannSphere.orientation) sphereT.interior_eq_univ
    (d := fun a (w : ℂ) => ((y a + ρ * w : ℂ) : OnePoint ℂ))
    (fun a => (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn)
    (fun a => (OnePoint.coe_injective.comp
      fun v w h => mul_left_cancel₀ hρ0 (add_left_cancel h)).injOn)
    (fun a => (Canon.RiemannSphere.isPositiveAt_coe _).comp (f := fun w : ℂ => y a + ρ * w)
      ((Canon.isPlaneOrientationPreservingAt_affine hρ0 (y a) 0).congr
        (Eventually.of_forall fun w => by ring))
      (by fun_prop) univ_mem OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn)
    fun a b hab => disjoint_left.2 (forall_mem_image.2 fun v hv ⟨w, hw, e⟩ => by
      have hmem : ∀ (c : ℂ) (u : ℂ), u ∈ closedBall (0 : ℂ) 1 → c + ρ * u ∈ closedBall c ρ :=
        fun c u hu => by
          rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.le]
          exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hu)
      exact disjoint_left.1 (hy hab) (hmem _ v hv) (OnePoint.coe_injective e ▸ hmem _ w hw))
  obtain ⟨D₂, hD₂⟩ := Canon.StringNet.DiscFamily.exists_eqOn_of_disjoint
    (o := Canon.RiemannSphere.orientation) sphereT.interior_eq_univ (d := endDisc)
    (fun a => (continuous_endDisc a).continuousOn) (fun a => (injective_endDisc a).injOn)
    isPositiveAt_endDisc disjoint_endDisc
  obtain ⟨ψ, -, hψ⟩ := Canon.StringNet.DiscFamily.exists_isPush_eqOn sphereT D₁ D₂ fun a => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  have hψd : ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1,
      ψ ((y a + ρ * w : ℂ) : OnePoint ℂ) = endDisc a w := fun a w hw => by
    have e1 := hD₁ a hw
    have e2 := hD₂ a hw
    simp only at e1 e2
    rw [← e1, ← e2]
    exact hψ a hw
  refine ⟨ψ, hψd, ?_⟩
  rw [planarPart_eq, blocksComplement, image_compl_eq ψ.bijective, image_iUnion]
  refine congrArg compl (iUnion_congr fun i => ?_)
  rw [show ball ((y ∘ Fin.castSucc) i) ρ = (fun w : ℂ => y i.castSucc + ρ * w) '' ball 0 1 by
    ext u
    simp only [Function.comp_apply, mem_image, mem_ball_iff_norm, sub_zero]
    refine ⟨fun h => ⟨(u - y i.castSucc) / ρ, ?_, by field_simp; ring⟩, ?_⟩
    · rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
    · rintro ⟨w, hw, rfl⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ hw,
    image_image, image_image]
  exact image_congr fun w hw => hψd _ w (ball_subset_closedBall hw)

end Manifold3.SeifertBlocks
