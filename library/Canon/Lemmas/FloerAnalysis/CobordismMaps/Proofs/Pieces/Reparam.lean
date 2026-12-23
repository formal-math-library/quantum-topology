/-
Heights under changes of the value.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.Manifold.MorsePostcomp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changing the values of heights

An increasing change of the value which fixes zero and one carries heights to heights with the
same indices, homotopic in every class which contains them, so the maps of pieces do not see it.

## Main definitions

* `FloerAnalysis.Piece.IsReparamIso`: a diffeomorphism of pieces up to a change of the value.

## Main results

* `Piece.HasIndices.reparam`, `Piece.IsOrdered.reparam`, `Piece.HasIndices.areHomotopicIn_reparam`;
* `PieceMaps.map_reparamIso`: naturality up to a change of the value.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' X'' Y Y' : BasedThreeManifold} {P : Piece X X'} {φ : ℝ → ℝ} {s t : Set ℕ}

/-- A height with indices in a set has them in every larger set. -/
theorem HasIndices.mono (h : P.HasIndices s) (hst : s ⊆ t) : P.HasIndices t :=
  ⟨h.1, fun x hx => hst (h.2 x hx)⟩

/-- A height is twice continuously differentiable. -/
theorem IsHeight.contMDiffAt_two (h : P.IsHeight) (x : P.cob.bordism.carrier) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) 2 P.fn x :=
  (h.contMDiff x).of_le (WithTop.coe_le_coe.2 le_top)

section Reparam

variable (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
include hφ hd

/-- The critical points are those of the height. -/
theorem IsHeight.isCriticalPoint_reparam_iff (h : P.IsHeight) (x : P.cob.bordism.carrier) :
    IsCriticalPoint (𝓡∂ 4) (φ ∘ P.fn) x ↔ IsCriticalPoint (𝓡∂ 4) P.fn x :=
  isCriticalPoint_postcomp_iff ((h.contMDiffAt_two x).mdifferentiableAt (by norm_num))
    (hφ.differentiable (by simp) _) (hd _).ne'

/-- The indices are those of the height. -/
theorem IsHeight.morseIndexB_reparam (h : P.IsHeight) {x : P.cob.bordism.carrier}
    (hx : IsCriticalPoint (𝓡∂ 4) P.fn x) :
    morseIndexB (𝓡∂ 4) (φ ∘ P.fn) x = morseIndexB (𝓡∂ 4) P.fn x :=
  morseIndexB_postcomp (h.contMDiffAt_two x)
    (hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hd _) hx

/-- An increasing change of the value which fixes zero and one carries heights to heights. -/
theorem IsHeight.reparam (h : P.IsHeight) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    IsHeight ⟨P.cob, φ ∘ P.fn⟩ := by
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  exact
    { contMDiff := hφ.contMDiff.comp h.contMDiff
      mem_Icc := fun x => ⟨h0 ▸ hm.monotone (h.mem_Icc x).1, h1 ▸ hm.monotone (h.mem_Icc x).2⟩
      eq_zero_iff := fun x => by
        show φ (P.fn x) = 0 ↔ _
        rw [← h.eq_zero_iff]
        exact ⟨fun e => hm.injective (e.trans h0.symm), fun e => by rw [e, h0]⟩
      eq_one_iff := fun x => by
        show φ (P.fn x) = 1 ↔ _
        rw [← h.eq_one_iff]
        exact ⟨fun e => hm.injective (e.trans h1.symm), fun e => by rw [e, h1]⟩
      isInteriorPoint := fun x hx =>
        h.isInteriorPoint x ((h.isCriticalPoint_reparam_iff hφ hd x).1 hx)
      nondegenerate := fun x hx =>
        (isNondegenerateCriticalPointB_postcomp_iff (h.contMDiffAt_two x)
          (hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hd _).ne').2
          (h.nondegenerate x ((h.isCriticalPoint_reparam_iff hφ hd x).1 hx)) }

/-- The indices stay. -/
theorem HasIndices.reparam (h : P.HasIndices s) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    HasIndices ⟨P.cob, φ ∘ P.fn⟩ s := by
  refine ⟨h.1.reparam hφ hd h0 h1, fun x hx => ?_⟩
  have hx' := (h.1.isCriticalPoint_reparam_iff hφ hd x).1 hx
  show morseIndexB (𝓡∂ 4) (φ ∘ P.fn) x ∈ s
  rw [h.1.morseIndexB_reparam hφ hd hx']
  exact h.2 x hx'

/-- A change of the value which fixes `1/3` and `2/3` too keeps ordered heights ordered. -/
theorem IsOrdered.reparam (h : P.IsOrdered) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (ha : φ (1 / 3) = 1 / 3) (hb : φ (2 / 3) = 2 / 3) : IsOrdered ⟨P.cob, φ ∘ P.fn⟩ := by
  refine ⟨h.1.reparam hφ hd h0 h1, fun x hx => ?_⟩
  have hx' := (h.1.isCriticalPoint_reparam_iff hφ hd x).1 hx
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  show (morseIndexB (𝓡∂ 4) (φ ∘ P.fn) x ≤ 1 → φ (P.fn x) < 1 / 3) ∧
    (morseIndexB (𝓡∂ 4) (φ ∘ P.fn) x = 2 → 1 / 3 < φ (P.fn x) ∧ φ (P.fn x) < 2 / 3) ∧
    (3 ≤ morseIndexB (𝓡∂ 4) (φ ∘ P.fn) x → 2 / 3 < φ (P.fn x))
  rw [h.1.morseIndexB_reparam hφ hd hx']
  obtain ⟨hl, hmid, hh⟩ := h.2 x hx'
  exact ⟨fun e => ha ▸ hm (hl e), fun e => ⟨ha ▸ hm (hmid e).1, hb ▸ hm (hmid e).2⟩,
    fun e => hb ▸ hm (hh e)⟩

/-- A change of the value is a homotopy in every class which contains the indices. -/
theorem HasIndices.areHomotopicIn_reparam (h : P.HasIndices s) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    AreHomotopicIn P.cob s P.fn (φ ∘ P.fn) := by
  refine ⟨fun u x => (1 - u) * P.fn x + u * φ (P.fn x), ?_, by simp, by ext x; simp,
    fun u hu => ?_⟩
  · exact ((contMDiff_const.sub contMDiff_fst).mul (h.1.contMDiff.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hφ.contMDiff.comp (h.1.contMDiff.comp contMDiff_snd)))
  · have hψ : ContDiff ℝ ∞ fun z : ℝ => (1 - u) * z + u * φ z :=
      (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)
    refine h.reparam (φ := fun z => (1 - u) * z + u * φ z) hψ (fun z => ?_) (by simp [h0])
      (by simp [h1])
    have hdz : HasDerivAt (fun z : ℝ => (1 - u) * z + u * φ z) ((1 - u) * 1 + u * deriv φ z) z :=
      ((hasDerivAt_id z).const_mul (1 - u)).add
        (((hφ.differentiable (by simp) z).hasDerivAt).const_mul u)
    rw [hdz.deriv]
    rcases hu.2.eq_or_lt with rfl | hlt
    · simpa using hd z
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hu.1 (hd z).le)

end Reparam

/-- A diffeomorphism of pieces as in `IsIso` which carries the one function to an increasing
change of the other. -/
def IsReparamIso (P : Piece X X') (P' : Piece Y Y') (d : BasedDiffeomorphism X Y)
    (d' : BasedDiffeomorphism X' Y') : Prop :=
  ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    IsIso ⟨P.cob, φ ∘ P.fn⟩ P' d d'

/-- A change of the whole value keeps a cut. -/
theorem IsCut.reparam {P : Piece X X''} {Q₁ : Piece X X'} {Q₂ : Piece X' X''} {v : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) (h : P.IsCut Q₁ Q₂ v) :
    IsCut ⟨P.cob, φ ∘ P.fn⟩ Q₁ Q₂ (φ v) := by
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  obtain ⟨j₁, j₂, φ₁, φ₂, a, b, hj₁, hj₂, ho, hr, hends, ⟨h1, h1d, h1f⟩, ⟨h2, h2d, h2f⟩, hab⟩ := h
  refine ⟨j₁, j₂, φ ∘ φ₁, φ ∘ φ₂, a, b, hj₁, hj₂, ho, ⟨?_, ?_⟩, hends,
    ⟨hφ.comp h1, fun z => ?_, fun x => congrArg φ (h1f x)⟩,
    ⟨hφ.comp h2, fun z => ?_, fun x => congrArg φ (h2f x)⟩, hab⟩
  · rw [hr.1]
    ext x
    exact hm.le_iff_le.symm
  · rw [hr.2]
    ext x
    exact hm.le_iff_le.symm
  · rw [deriv_comp z (hφ.differentiable (by simp) _) (h1.differentiable (by simp) z)]
    exact mul_pos (hd _) (h1d z)
  · rw [deriv_comp z (hφ.differentiable (by simp) _) (h2.differentiable (by simp) z)]
    exact mul_pos (hd _) (h2d z)

end Piece

namespace PieceMaps

open Piece

variable {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)] (D : PieceMaps R M)
  {X X' Y Y' : BasedThreeManifold}

/-- An increasing change of the value is not seen by the maps. -/
theorem map_reparam (k : Fin 3) {P : Piece X X'} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (h : P.HasIndices (block k)) :
    D.map k ⟨P.cob, φ ∘ P.fn⟩ = D.map k P :=
  (D.map_homotopy k P.cob P.fn (φ ∘ P.fn) (h.areHomotopicIn_reparam hφ hd h0 h1)).symm

/-- Naturality up to a change of the value. -/
theorem map_reparamIso (k : Fin 3) {P : Piece X X'} {P' : Piece Y Y'}
    {d : BasedDiffeomorphism X Y} {d' : BasedDiffeomorphism X' Y'}
    (hi : P.IsReparamIso P' d d') (h : P.HasIndices (block k)) :
    (D.push d').comp (D.map k P) = (D.map k P').comp (D.push d) := by
  obtain ⟨φ, hφ, hd, h0, h1, hiso⟩ := hi
  rw [← D.map_reparam k hφ hd h0 h1 h]
  exact D.map_iso k _ P' d d' hiso (h.reparam hφ hd h0 h1)

end PieceMaps

end FloerAnalysis
