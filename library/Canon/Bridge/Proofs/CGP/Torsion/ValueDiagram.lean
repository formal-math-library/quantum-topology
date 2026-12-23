/-
Framed links in space as annuli of diagrams in the cube.
-/
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.RibbonGraph.Diagram

/-!
# Framed links as diagrams of annuli

A framed link in space is isotopic to a scaled translate of it inside the cube, and a framed link
inside the cube is the closed diagram of its annuli, with any colour.

## Main results

* `Canon.SpatialFramedLink.exists_moved_mem_openCube`
* `RibbonGraphB.Diagram.exists_annuli`
-/

open CategoryTheory Set Function
open scoped ContDiff

noncomputable section

namespace Canon.SpatialFramedLink

/-- A scaled translate by a positive factor is isotopic to the link and has the coordinates of
its points in the open cube. -/
theorem exists_moved_mem_openCube (F : SpatialFramedLink) :
    ∃ (a : ℝ) (ha : a ≠ 0) (c : EuclideanSpace ℝ (Fin 3)),
      F.IsIsotopic (F.moved ha c) ∧
        ∀ i t, Knot.coords3 ((F.moved ha c).curve i t) ∈ RibbonGraphB.openCube := by
  obtain ⟨R, hR⟩ := F.toLink.isCompact_image.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  set a : ℝ := 1 / (2 * (|R| + 1))
  have ha : 0 < a := by positivity
  set c : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 1 / 2, 1 / 2]
  refine ⟨a, ha.ne', c, ?_, fun i t => ?_⟩
  · let σ := Real.smoothTransition
    let b : ℝ → ℝ := fun u => (1 - σ u) + σ u * a
    have hb : ∀ u, b u ≠ 0 := fun u => by
      refine ne_of_gt ?_
      show 0 < (1 - σ u) + σ u * a
      rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
      · rw [show σ u = 0 from h.symm]
        norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one u))
          (mul_pos h ha)
    let M : ℝ → SpatialFramedLink := fun u => F.moved (hb u) (σ u • c)
    have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    refine isIsotopic_of_family (F := F) (G := F.moved ha.ne' c) (Equiv.refl _)
      (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i) (fun i => ?_)
      (fun i => (F.isFraming i).smooth.comp contDiff_snd) (fun i u => (M u).periodic i)
      (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
      (fun i => funext fun t => by simp [M, moved, b, σ]; try rfl) (fun _ => rfl)
      (fun i => funext fun t => by simp [M, moved, b, σ]; try rfl) (fun _ => rfl)
    exact (hσ.smul contDiff_const).add
      (((contDiff_const.sub hσ).add (hσ.mul contDiff_const)).smul
        ((F.smooth i).comp contDiff_snd))
  · have hx : ‖F.curve i t‖ < |R| + 1 := by
      have := hR (mem_iUnion.2 ⟨i, t, rfl⟩)
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith [le_abs_self R]
    have hk : ∀ k : Fin 3, |a * F.curve i t k| < 1 / 2 := fun k => by
      rw [abs_mul, abs_of_pos ha]
      calc a * |F.curve i t k| ≤ a * ‖F.curve i t‖ := by
            refine mul_le_mul_of_nonneg_left ?_ ha.le
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F.curve i t) k
        _ < a * (|R| + 1) := mul_lt_mul_of_pos_left hx ha
        _ = 1 / 2 := by
            rw [show a = 1 / (2 * (|R| + 1)) from rfl]
            field_simp
    obtain ⟨h0, h0'⟩ := abs_lt.1 (hk 0)
    obtain ⟨h1, h1'⟩ := abs_lt.1 (hk 1)
    obtain ⟨h2, h2'⟩ := abs_lt.1 (hk 2)
    simp only [moved, Knot.coords3_apply, RibbonGraphB.openCube, RibbonGraphB.openSquare,
      mem_ofPred_eq, mem_prod, mem_Ioo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Canon.SpatialFramedLink

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A framed link in the cube is a closed diagram of annuli**, directed as parametrised, with
the colour `X` and nothing else in it. -/
theorem exists_annuli (F : Canon.SpatialFramedLink) (X : C)
    (hF : ∀ i t, Knot.coords3 (F.curve i t) ∈ openCube) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin F.numComponents → Fin Λ.graph.ribbons),
      Function.Bijective κ ∧ IsEmpty (Fin Λ.graph.coupons) ∧
        (∀ i, Λ.graph.annular (κ i) = true ∧ Λ.graph.dir (κ i) = true) ∧
        ∀ i t, Skein.ofCoords3 (Λ.strand (κ i) t) = F.curve i t ∧
          Skein.ofCoords3 (Λ.framing (κ i) t) = F.framing i t := by
  let Γ : RibbonGraphB :=
    { ribbons := F.numComponents
      coupons := 0
      dir := fun _ => true
      annular := fun _ => true
      legs := fun c => c.elim0
      legs_nodup := fun c => c.elim0
      legs_disjoint := fun c => c.elim0
      annular_not_leg := fun _ _ c => c.elim0 }
  have hd : ∀ i t, deriv (fun u => Knot.coords3 (F.curve i u)) t =
      Knot.coords3 (deriv (F.curve i) t) := fun i t =>
    (Knot.coords3.hasFDerivAt.comp_hasDerivAt t
      ((F.smooth i).differentiable (by simp) t).hasDerivAt).deriv
  let Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    { graph := Γ
      colouring := ⟨fun _ => X, fun c => c.elim0⟩
      strand := fun i t => Knot.coords3 (F.curve i t)
      framing := fun i t => Knot.coords3 (F.framing i t)
      plaque := fun c => c.elim0
      boundary_covered := by
        intro top a ha
        cases top <;> simp [Boundary.empty] at ha
      plaque_upward := fun c => c.elim0
      strand_contDiff := fun i => Knot.coords3.contDiff.comp (F.smooth i)
      framing_contDiff := fun i => Knot.coords3.contDiff.comp (F.isFraming i).smooth
      plaque_contDiff := fun c => c.elim0
      framing_independent := fun i t _ => by
        rw [hd, LinearIndependent.pair_iff' fun h => F.deriv_ne_zero i t
          (Knot.coords3_injective (h.trans (map_zero _).symm))]
        intro a h
        rw [← map_smul] at h
        exact (F.isFraming i).ne_smul_deriv t a (Knot.coords3_injective h).symm
      plaque_immersion := fun c => c.elim0
      annular_periodic := fun i _ => ⟨fun t => congrArg Knot.coords3 (F.periodic i t),
        fun t => congrArg Knot.coords3 ((F.isFraming i).periodic t)⟩
      strand_injective := fun i j s t hs ht h => by
        obtain ⟨hij, k, hk⟩ := F.eq_imp i j s t (Knot.coords3_injective h)
        refine ⟨hij, ?_⟩
        have h1 : |(k : ℝ)| ≤ 1 :=
          abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
        have h2 : |k| ≤ 1 := by exact_mod_cast h1
        have h3 := abs_le.1 h2
        obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        · exact Or.inr ⟨rfl, by rw [hk]; norm_num⟩
        · exact Or.inl (by rw [hk]; simp)
        · exact Or.inr ⟨rfl, by rw [hk]; norm_num⟩
      plaque_injective := fun c => c.elim0
      strand_plaque := fun _ c => c.elim0
      legs_attached := fun c => c.elim0
      strand_mem_openCube := fun i t _ _ => hF i t
      plaque_mem_openCube := fun c => c.elim0
      free_end := fun b hb => absurd hb.1 (by simp [Γ]) }
  exact ⟨Λ, id, Function.bijective_id, inferInstanceAs (IsEmpty (Fin 0)), fun _ => ⟨rfl, rfl⟩,
    fun i t => ⟨Skein.ofCoords3_coords3 _, Skein.ofCoords3_coords3 _⟩⟩

end RibbonGraphB.Diagram
