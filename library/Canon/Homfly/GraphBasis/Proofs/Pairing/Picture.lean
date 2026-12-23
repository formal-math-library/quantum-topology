/-
The picture of the pairing as a closed drawing in the cube with an affine chart onto its curves.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.PictureCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.Tilt
import Canon.RibbonGraph.InManifold

/-!
# The picture

The curves of the pairing, seen along the normal with the height tilted by a multiple of the
normal, are a closed drawing in the cube.  The affine map back to space keeps the orientation and
carries the drawing onto the curves.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.pictureDiagram`: the drawing in the cube.
* `SkeinStructure.GraphBasis.Pairing.pictureDrawing`: the drawing with its chart onto the curves.

## Main results

* `SkeinStructure.GraphBasis.Pairing.tiltSpace_pictureDiagram`: the drawing read in space.
-/

open scoped ContDiff Topology Manifold
open RibbonGraphB Set CategoryTheory MonoidalCategory
open DGGPR.Spanning (legPlace rowObj)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : ℕ} {c : ℝ}

/-- The chain rule for a curve taken into the cube. -/
theorem deriv_tiltCube_comp {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun t => tiltCube G c (γ t)) s = tiltLinear G c (deriv γ s) :=
  ((hasFDerivAt_tiltCube G c _).comp_hasDerivAt s hγ.hasDerivAt).deriv

/-- The chain rule for a square taken into the cube. -/
theorem fderiv_tiltCube_comp {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hκ : DifferentiableAt ℝ κ q)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun p => tiltCube G c (κ p)) q v = tiltLinear G c (fderiv ℝ κ q v) :=
  DFunLike.congr_fun ((hasFDerivAt_tiltCube G c _).comp q hκ.hasFDerivAt).fderiv v

/-- The curves and the coupons are in a box. -/
theorem tilt_mem {p : ℝ × ℝ × ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hx : p.1 ∈ Icc (-1) (3 * (G : ℝ) + 3))
    (hy : p.2.1 ∈ Icc (-2) (4 * (G : ℝ) + 5)) (hz : p.2.2 ∈ Icc (-2 : ℝ) 2) :
    tiltCube G c p ∈ openCube := by
  have hG := Nat.cast_nonneg (α := ℝ) G
  refine tiltCube_mem_openCube G c ?_ ?_ ?_ <;> rw [abs_lt] <;> simp only [tiltScale] <;>
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hc.1, hc.2]

/-- The curves are taken into the open cube. -/
theorem pictureCurve_mem (hc : c ∈ Icc (0 : ℝ) 1) {n : ℕ} (r : Fin (n + (G + G))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : tiltCube G c (pictureCurve G n r s) ∈ openCube := by
  have hG := Nat.cast_nonneg (α := ℝ) G
  have hR := (couponRight_mem G).2
  have hH := sheetHeight_le_one G
  induction r using pictureRibbon_cases with
  | hleg i =>
    rw [pictureCurve_leg]
    rcases joinedLeg_cases i hs with ⟨t, ht, -, e⟩ | ⟨t, ht, -, e⟩ <;> rw [e]
    · obtain ⟨-, hx0, hx1⟩ := lowerLeg_mem G n i ht
      obtain ⟨hy0, hy1⟩ := lowerLegOrdinate_mem ht
      obtain ⟨⟨hz0, hz1⟩, -⟩ := lowerLegDepth_mem (G := G) ht
      exact tilt_mem hc ⟨by linarith, by linarith⟩
        ⟨show -2 ≤ lowerLegOrdinate t by linarith, show lowerLegOrdinate t ≤ _ by linarith⟩
        ⟨show -2 ≤ lowerLegDepth G t by linarith, show lowerLegDepth G t ≤ _ by linarith⟩
    · obtain ⟨hy0, hy1⟩ := upperLegOrdinate_mem G ht
      obtain ⟨hz0, hz1⟩ := upperLegDepth_mem G ht
      simp only [upperLevel] at hy1
      refine tilt_mem hc (Ioo_subset_Icc_self ?_)
        ⟨show -2 ≤ upperLegOrdinate G t by linarith, show upperLegOrdinate G t ≤ _ by linarith⟩
        ⟨show -2 ≤ upperLegDepth G t by linarith, hz1⟩
      rw [upperLeg_fst]
      exact legSide_mem_box G n (upperFan_mem G _) i
  | hloop j =>
    rw [pictureCurve_loop]
    obtain ⟨-, hx0, hx1⟩ := loop_mem G n j hs
    obtain ⟨hy0, hy1⟩ := loopOrdinate_mem G j hs
    exact tilt_mem hc ⟨by linarith, by linarith⟩
      ⟨show -2 ≤ loopOrdinate G j s by linarith, show loopOrdinate G j s ≤ _ by linarith⟩
      ⟨show (-2 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 2 by norm_num⟩
  | hhook j =>
    rw [pictureCurve_hook]
    obtain ⟨hy0, hy1⟩ := hookOrdinate_mem G j hs
    obtain ⟨hz0, hz1⟩ := abs_le.1 (abs_hookDepth_le G j s)
    simp only [upperLevel] at hy1
    exact tilt_mem hc (Ioo_subset_Icc_self (hook_fst_mem_box G n j s))
      ⟨show -2 ≤ hookOrdinate G j s by linarith, show hookOrdinate G j s ≤ _ by linarith⟩
      ⟨hz0, hz1⟩

/-- The coupons are taken into the open cube. -/
theorem pictureSquare_mem (hc : c ∈ Icc (0 : ℝ) 1) (b : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    tiltCube G c (pictureSquare G b q) ∈ openCube := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
  obtain ⟨hR0, hR1⟩ := couponRight_mem G
  have hG := Nat.cast_nonneg (α := ℝ) G
  have hx : -(3 / 4) + q.1 * (couponRight G + 3 / 4) ∈ Icc (-1) (3 * (G : ℝ) + 3) :=
    ⟨by nlinarith, by nlinarith⟩
  fin_cases b
  · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, pictureSquare_zero]
    exact tilt_mem hc hx ⟨show -2 ≤ -(8 / 5) + q.2 / 10 by linarith,
      show -(8 / 5) + q.2 / 10 ≤ _ by linarith⟩
      ⟨by norm_num [lowerSquare], by norm_num [lowerSquare]⟩
  · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, pictureSquare_one]
    exact tilt_mem hc hx ⟨show -2 ≤ upperLevel G + q.2 / 10 by simp [upperLevel]; linarith,
      show upperLevel G + q.2 / 10 ≤ _ by simp [upperLevel]; linarith⟩
      ⟨by norm_num [upperSquare], by norm_num [upperSquare]⟩

variable (G)

/-- **The picture**: the curves in the cube, seen along the normal with tilted height. -/
def pictureDiagram (row : List (C × Bool)) (l m : Fin G → C)
    (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C)
    (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := pictureGraph G row
  colouring := pictureColouring row l m φ ψ
  strand r s := tiltCube G c (pictureCurve G row.length r s)
  framing r s := tiltLinear G c (pictureNormal G row.length r s)
  plaque b q := tiltCube G c (pictureSquare G b q)
  boundary_covered top a ha := by cases top <;> exact ha.elim
  plaque_upward b q hq := by
    rw [fderiv_tiltCube_comp ((contDiff_pictureSquare b).differentiable (by simp) q),
      fderiv_pictureSquare, tiltLinear_apply]
    have := tiltScale_pos G
    simp
    positivity
  strand_contDiff r := (contDiff_tiltCube G c).comp (contDiff_pictureCurve r)
  framing_contDiff r := (tiltLinear G c).contDiff.comp (contDiff_pictureNormal r)
  plaque_contDiff b := (contDiff_tiltCube G c).comp (contDiff_pictureSquare b)
  framing_independent r s hs := by
    rw [deriv_tiltCube_comp ((contDiff_pictureCurve r).differentiable (by simp) s)]
    have h := (linearIndependent_picture r hs).map' (tiltLinear G c).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_tiltLinear G c))
    have e : ![tiltLinear G c (deriv (pictureCurve G row.length r) s),
        tiltLinear G c (pictureNormal G row.length r s)] = (tiltLinear G c).toLinearMap ∘
          ![deriv (pictureCurve G row.length r) s, pictureNormal G row.length r s] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact h
  plaque_immersion b q _ v w h := by
    rw [fderiv_tiltCube_comp ((contDiff_pictureSquare b).differentiable (by simp) q),
      fderiv_tiltCube_comp ((contDiff_pictureSquare b).differentiable (by simp) q)] at h
    have h' := injective_tiltLinear G c h
    rw [fderiv_pictureSquare, fderiv_pictureSquare] at h'
    simp only [Prod.mk.injEq, and_true] at h'
    exact Prod.ext (mul_left_cancel₀ (by linarith [(couponRight_mem G).1]) h'.1)
      (by linarith [h'.2])
  annular_periodic r h := by simp at h
  strand_injective r r' s t hs ht h := by
    obtain ⟨rfl, rfl⟩ := pictureCurve_injective hs ht (injective_tiltCube G c h)
    exact ⟨rfl, Or.inl rfl⟩
  plaque_injective b b' q q' hq hq' h :=
    pictureSquare_injective hq hq' (injective_tiltCube G c h)
  strand_plaque r b s q hs hq h :=
    pictureCurve_eq_pictureSquare row hs hq (injective_tiltCube G c h)
  legs_attached b top := by
    have key : ∀ {r : Fin (row.length + (G + G))} {b : Fin 2} {e top : Bool} {x : ℝ},
        IsLegAt (pictureCurve G row.length r) (pictureNormal G row.length r) (pictureSquare G b)
          e top x →
        IsLegAt (fun s => tiltCube G c (pictureCurve G row.length r s))
          (fun s => tiltLinear G c (pictureNormal G row.length r s))
          (fun q => tiltCube G c (pictureSquare G b q)) e top x := fun {r b e top x} h => by
      have h' := h.mapSpace (Θ := tiltCube G c) ((contDiff_tiltCube G c).differentiable (by simp))
        (by simp only [fderiv_tiltCube]; exact det3_tiltLinear_pos G c)
        ((contDiff_pictureCurve r).differentiable (by simp))
        ((contDiff_pictureSquare b).differentiable (by simp))
      simpa only [fderiv_tiltCube] using h'
    by_cases h₀ : b = 0 ∧ top = true
    · obtain ⟨rfl, rfl⟩ := h₀
      rw [legs_pictureGraph_lower]
      exact ⟨portList G row.length, sortedLT_portList G _, fun x hx => mem_Ioo_of_mem_portList hx,
        forall₂_legList (fun i => key (isLegAt_pictureSquare_lower.1 i))
          fun j e => key (isLegAt_pictureSquare_lower.2 j e)⟩
    · by_cases h₁ : b = 1 ∧ top = false
      · obtain ⟨rfl, rfl⟩ := h₁
        rw [legs_pictureGraph_upper]
        exact ⟨portList G row.length, sortedLT_portList G _,
          fun x hx => mem_Ioo_of_mem_portList hx,
          forall₂_legList (fun i => key (isLegAt_pictureSquare_upper.1 i))
            fun j e => key (isLegAt_pictureSquare_upper.2 j e)⟩
      · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp,
          by simp only [pictureGraph, if_neg h₀, if_neg h₁]; exact List.Forall₂.nil⟩
  strand_mem_openCube r s hs _ := pictureCurve_mem hc r hs
  plaque_mem_openCube b q hq := pictureSquare_mem hc b hq
  free_end b hb := absurd hb (not_isFree_pictureGraph row b)

/-- **The drawing of the picture in space**: its chart carries it onto the curves. -/
def pictureDrawing (row : List (C × Bool)) (l m : Fin G → C)
    (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C)
    (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    InManifold.Drawing C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) :=
  ⟨(pictureDiagram G row l m φ ψ c hc, univ, tiltSpace G c), isOpen_univ, subset_univ _,
    (contDiff_tiltSpace G c).contMDiff.contMDiffOn, (injective_tiltSpace G c).injOn,
    fun p _ => preservesAt_tiltSpace G c p⟩

variable {G}
variable (row : List (C × Bool)) (l m : Fin G → C)
  (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C)
  (hc : c ∈ Icc (0 : ℝ) 1)

/-- The derivative back to space undoes the linear part. -/
theorem fderiv_tiltSpace_tiltLinear (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (tiltSpace G c) (tiltCube G c p) (tiltLinear G c v) = v := by
  have h := ((contDiff_tiltSpace G c).differentiable (by simp) (tiltCube G c p)).hasFDerivAt.comp p
    (hasFDerivAt_tiltCube G c p)
  rw [show tiltSpace G c ∘ tiltCube G c = id from funext (tiltSpace_tiltCube G c)] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id p)) v

/-- **The picture read in space**: the curves, their velocities, normals and coupons. -/
theorem tiltSpace_pictureDiagram (r : Fin (row.length + (G + G))) (s : ℝ) :
    tiltSpace G c ((pictureDiagram G row l m φ ψ c hc).strand r s) =
        pictureCurve G row.length r s ∧
      fderiv ℝ (tiltSpace G c) ((pictureDiagram G row l m φ ψ c hc).strand r s)
        (deriv ((pictureDiagram G row l m φ ψ c hc).strand r) s) =
          deriv (pictureCurve G row.length r) s ∧
      fderiv ℝ (tiltSpace G c) ((pictureDiagram G row l m φ ψ c hc).strand r s)
        ((pictureDiagram G row l m φ ψ c hc).framing r s) = pictureNormal G row.length r s := by
  refine ⟨tiltSpace_tiltCube G c _, ?_, fderiv_tiltSpace_tiltLinear _ _⟩
  show fderiv ℝ _ (tiltCube G c _) (deriv (fun t => tiltCube G c (pictureCurve G _ r t)) s) = _
  rw [deriv_tiltCube_comp ((contDiff_pictureCurve r).differentiable (by simp) s)]
  exact fderiv_tiltSpace_tiltLinear _ _

/-- The coupons read in space. -/
theorem tiltSpace_pictureDiagram_plaque (b : Fin 2) (q : ℝ × ℝ) :
    tiltSpace G c ((pictureDiagram G row l m φ ψ c hc).plaque b q) = pictureSquare G b q :=
  tiltSpace_tiltCube G c _

end SkeinStructure.GraphBasis.Pairing

end
