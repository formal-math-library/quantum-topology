/-
The holonomy of a closed curve represented by a cusp loop.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CirclePath
import Canon.KnotResurgence.OneLoopTorsion.Proofs.LoopHolonomy
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.SpineCalculus.CuspTorus

/-!
# Curves represented by cusp loops

A closed curve represented by a cusp loop is freely homotopic to a realisation of it, so with any
path from the base point its holonomy is conjugate to the parabolic of the loop.

## Main results

* `SpineCalculus.OneLoop.exists_map_represented_eq_conj`: it is a conjugate of the parabolic.
* `SpineCalculus.OneLoop.map_represented_eq_one_iff`: it is trivial exactly when the translation
  is zero.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Path.Homotopic
open scoped MatrixGroups unitInterval

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M]

/-- Basing a loop along two paths gives conjugate classes. -/
theorem fromPath_conj_eq {x₀ y : M} (d d' : Path.Homotopic.Quotient x₀ y)
    (q : Path.Homotopic.Quotient y y) :
    FundamentalGroup.fromPath ((d.trans q).trans d.symm) =
      (FundamentalGroup.fromPath (d.trans d'.symm))⁻¹ *
        FundamentalGroup.fromPath ((d'.trans q).trans d'.symm) *
          FundamentalGroup.fromPath (d.trans d'.symm) := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  show ((d.trans q).trans d.symm).trans (d.trans d'.symm) =
    (d.trans d'.symm).trans ((d'.trans q).trans d'.symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc d.symm, Path.Homotopic.Quotient.symm_trans,
    ← Path.Homotopic.Quotient.trans_assoc d'.symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.refl_trans]

/-- A free homotopy of loops as a relation between their classes. -/
theorem exists_track (K : C(I × I, M)) (hK : ∀ r, K (r, 0) = K (r, 1)) {y₀ y₁ : M}
    (p₀ : Path y₀ y₀) (p₁ : Path y₁ y₁) (h₀ : ∀ s, p₀ s = K (0, s)) (h₁ : ∀ s, p₁ s = K (1, s)) :
    ∃ k : Path.Homotopic.Quotient y₀ y₁,
      (Path.Homotopic.Quotient.mk p₁) = (k.symm.trans (.mk p₀)).trans k := by
  let δ : Path y₀ y₁ :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := K.continuous.comp (by fun_prop)
      source' := by rw [← h₀ 0, p₀.source]
      target' := by rw [← h₁ 0, p₁.source] }
  refine ⟨.mk δ, (congrArg FundamentalGroup.toPath
    (FundamentalGroup.transport_of_freeHomotopy K hK p₀ p₁ δ h₀ h₁ fun _ => rfl)).symm.trans ?_⟩
  show (Path.Homotopic.Quotient.mk δ).symm.trans
    ((Path.Homotopic.Quotient.mk p₀).trans (Path.Homotopic.Quotient.mk δ)) = _
  rw [Path.Homotopic.Quotient.trans_assoc]

variable {T : GluedTetrahedra M} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)} {V : VertexLift T}

/-- **The holonomy of a represented curve**, and of every curve homotopic to one: with any path
from the base point it is a conjugate of the parabolic of the loop. -/
theorem exists_map_represented_eq_conj
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    {L : T.CuspLoop} {μ ν : C(Circle, M)} (h : L.Represents ν) (hν : ν.Homotopic μ)
    (d : Path.Homotopic.Quotient x₀ (μ 1)) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ρ (FundamentalGroup.fromPath ((d.trans (.mk (circlePath μ))).trans d.symm)) =
        g * (parabolic (V.vec (L.step 0).1 ((L.step 0).2 0)) (V.translation L / 2) :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * g⁻¹ := by
  obtain ⟨x, ζ, c, hL, hc, ⟨H₀⟩⟩ := exists_realization_of_represents h
  obtain ⟨H⟩ : c.Homotopic μ := ContinuousMap.Homotopic.trans ⟨H₀.toHomotopy⟩ hν
  let K : C(I × I, M) :=
    ⟨fun p => H (p.1, Circle.exp (2 * Real.pi * p.2)), H.continuous.comp (by fun_prop)⟩
  obtain ⟨k, hk⟩ := exists_track K (fun r => by simp [K]) ζ (circlePath μ)
    (fun s => by
      show ζ s = H (0, _)
      rw [show H (0, _) = _ from H.apply_zero _]
      exact (hc s).symm)
    (fun s => (H.apply_one _).symm)
  set δ := (toPoint T γ (L.step 0).1 (stepPoint L 0 0)).cast rfl (source_eq_tetMap hL) with hδ
  refine ⟨(ρ (FundamentalGroup.fromPath (d.trans (δ.trans k).symm)))⁻¹, ?_⟩
  rw [fromPath_conj_eq d (δ.trans k), map_mul, map_mul, map_inv, inv_inv,
    ← map_realization_eq_parabolic hρ hL δ hδ]
  congr 3
  rw [loopBetween, Path.Homotopic.Quotient.cast_rfl_rfl]
  refine congrArg FundamentalGroup.fromPath ?_
  have e : (δ.trans k).symm = k.symm.trans δ.symm := by
    induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
    induction k using Path.Homotopic.Quotient.ind with | mk k =>
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  rw [hk, e]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc k, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc k,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- **A represented curve, or one homotopic to it, has trivial holonomy exactly when the loop has
translation zero.** -/
theorem map_represented_eq_one_iff
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    {L : T.CuspLoop} {μ ν : C(Circle, M)} (h : L.Represents ν) (hν : ν.Homotopic μ)
    (d : Path.Homotopic.Quotient x₀ (μ 1)) :
    ρ (FundamentalGroup.fromPath ((d.trans (.mk (circlePath μ))).trans d.symm)) = 1 ↔
      V.translation L = 0 := by
  obtain ⟨g, hg⟩ := exists_map_represented_eq_conj hρ h hν d
  obtain ⟨b, hb⟩ := exists_ne ((L.step 0).2 0)
  rw [hg, conj_eq_one_iff,
    parabolic_eq_one_iff (ne_zero_of_brk_ne_zero (V.brk_ne_zero _ _ b hb.symm)),
    div_eq_zero_iff, or_iff_left two_ne_zero]

end SpineCalculus.OneLoop

end
