/-
Representatives with copies of a part of the edge in any three-manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SphereDrop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.EdgeRegular
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GeneralPosition

/-!
# Representatives in pieces whose spheres bound balls

A sheet is moved by one copy of `R₊`, put into general position away from the edge and freed of
its sphere components, which bound balls in the piece.  So in any manifold a sheet has
representatives with any number of copies of `R₊`.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_isRepresentative_one_of_spheresBoundBalls`
* `Canon.Sutured.Piece.exists_isRepresentative_of_spheresBoundBalls`
-/

noncomputable section

open Set Filter Function Real Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P : Piece N} {φ₀ φ : N → ℂ} {o : N → ℝ} {δ : ℝ}

/-- A sheet of a piece whose spheres bound balls has a representative with one copy of `R₊`. -/
theorem IsSheet.exists_isRepresentative_one_of_spheresBoundBalls
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hφ : P.IsSheet φ) (hδ : 0 < δ)
    (ho : P.IsSideChoice δ o) : ∃ φ', P.IsRepresentative φ δ o 1 φ' := by
  obtain ⟨η, hη, hreg⟩ := hφ.exists_shift_regular hδ.le ho
  set w := min η δ
  have hw : 0 < w := lt_min hη hδ
  have hwδ : w ≤ δ := min_le_right _ _
  set ψ := P.shiftedMap φ o w
  set B : N → ℝ := fun x => sideProfile (o x) w (P.sign x) (P.height x)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := by
    have he : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * ((Circle.exp p.2 : Circle) : ℂ) := by
      simp only [Circle.coe_exp]
      exact contDiff_fst.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    exact he.contMDiff.comp
      (hφ.contMDiff.prodMk_space (contMDiff_shiftAngle P ho.contMDiff hw))
  have hsut : ∀ x ∈ P.sutures, ψ x = φ x := fun x hx =>
    shiftedMap_eq_of_mem_sutures hδ.le ho hw hx
  obtain ⟨d, hd, hd0, hsheet⟩ := exists_isSheet_turn (P := P) hψ
    (fun x hx => by
      show ‖φ x * _‖ = 1
      rw [norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one])
    (fun x hx h1 => hreg w ⟨hw, min_le_left _ _⟩ x ⟨hx.ge, hx.trans_le hη.le⟩ h1)
    (fun x hx hs h1 => hφ.surjective_sutures_shiftedMap hδ.le ho hw hx hs h1)
    fun x hx h1 => hφ.ne_one_of_filled x hx ((hsut x (P.filled_subset hx)).symm.trans h1)
  have hmove : ∀ x, ψ x * (Circle.exp (2 * π * d x) : ℂ) =
      φ x * (Circle.exp (2 * π * (B x + d x)) : ℂ) := fun x => by
    show φ x * _ * _ = _
    rw [mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc]
  have hshift : P.IsShifted φ δ o 1 fun x => ψ x * (Circle.exp (2 * π * d x) : ℂ) :=
    ⟨_, _, fun x => B x + d x, isProfile_step hw hwδ, isProfile_mirrorStep hw hwδ,
      (((contDiff_sideProfile hw).continuous.comp (ho.contMDiff.continuous.prodMk
        (P.continuous_sign.prodMk P.continuous_height))).add hd.continuous).continuousOn,
      fun x _ => hmove x, fun x hx => by
        have hx0 : P.height x = 0 := hx
        simp only [B, (hd0 x hx).eq_of_nhds, Pi.zero_apply, add_zero, hx0,
          sideProfile_of_le hw (half_pos hw).le]
        ring_nf⟩
  obtain ⟨φ', hφ', hfree, -, -, -, θ, hθ, hθ0, hθ'⟩ :=
    hsheet.exists_sphereFree_of_spheresBoundBalls hB
  exact ⟨φ', hφ', hshift.of_lift_eq_zero hθ hθ0 hθ', hfree⟩

/-- A sheet of a piece whose spheres bound balls has representatives with any number of copies
of `R₊`. -/
theorem exists_isRepresentative_of_spheresBoundBalls
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (h₀ : P.IsSheet φ₀) (hδ : 0 < δ)
    (ho : P.IsSideChoice δ o) (k : ℕ) : ∃ φ, P.IsRepresentative φ₀ δ o k φ := by
  induction k with
  | zero =>
    obtain ⟨φ', hφ', hfree, -, -, -, θ, hθ, hθ0, hθ'⟩ :=
      h₀.exists_sphereFree_of_spheresBoundBalls hB
    exact ⟨φ', hφ', (isShifted_self φ₀ δ o).of_lift_eq_zero hθ hθ0 hθ', hfree⟩
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨φ', hφ'⟩ := hφ.isSheet.exists_isRepresentative_one_of_spheresBoundBalls hB hδ ho
    exact ⟨φ', hφ'.isSheet, hφ.isShifted.trans hφ'.isShifted, hφ'.sphereFree⟩

end Canon.Sutured.Piece

end
