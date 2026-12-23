/-
Maps of space into a world sheet, carried to the sheets of its double.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetLift

/-!
# Maps to the sheets of a double

A map of space which carries the sphere into the inside of a world sheet with its orientation
gives maps of the sphere to both sheets of the double with its orientation, to the lower sheet
after the reflection in `y = 0`.

## Main definitions

* `DefectTQFT.FRS.mirror b`: the identity of space for the upper sheet, the reflection in `y = 0`
  for the lower one.

## Main results

* `DefectTQFT.FRS.Double.isPositiveFrame_sheetLift`: positive frames go to positive frames.
* `DefectTQFT.FRS.isPositivePair_neg_iff`: pairs for the opposite orientation.
-/

open CategoryTheory RibbonGraphB Module
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- `(x, y, z) ↦ (x, y, z)` for `true` and `(x, y, z) ↦ (x, -y, z)` for `false`. -/
def mirror (b : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((side b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

@[simp]
theorem mirror_apply (b : Bool) (p : ℝ × ℝ × ℝ) :
    mirror b p = (p.1, side b * p.2.1, p.2.2) :=
  rfl

theorem mirror_mirror (b : Bool) (p : ℝ × ℝ × ℝ) : mirror b (mirror b p) = p := by
  cases b <;> simp [side]

theorem mirror_mem_roundSphere {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) :
    mirror b p ∈ roundSphere := by
  show p.1 ^ 2 + (side b * p.2.1) ^ 2 + p.2.2 ^ 2 = 1
  rw [mul_pow, show side b ^ 2 = 1 by cases b <;> simp [side], _root_.one_mul]
  exact hp

theorem mirror_mem_sphereCap {ε : ℝ} {b c : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ sphereCap ε c) :
    mirror b p ∈ sphereCap ε c :=
  ⟨mirror_mem_roundSphere hp.1, hp.2⟩

theorem mirror_mem_hemisphere {b c : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere c) :
    mirror b p ∈ hemisphere c :=
  ⟨mirror_mem_roundSphere hp.1, hp.2⟩

theorem mirror_orth {b : Bool} {p v : ℝ × ℝ × ℝ}
    (h : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0) :
    (mirror b p).1 * (mirror b v).1 + (mirror b p).2.1 * (mirror b v).2.1 +
      (mirror b p).2.2 * (mirror b v).2.2 = 0 := by
  cases b <;> simpa [side] using h

theorem det3_mirror (b : Bool) (p v w : ℝ × ℝ × ℝ) :
    det3 (mirror b p) (mirror b v) (mirror b w) = side b * det3 p v w := by
  simp only [det3, mirror_apply]
  ring

section Pairs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {p : X}

/-- A pair is positive for the opposite orientation exactly when the exchanged pair is positive. -/
theorem isPositivePair_neg_iff {u v : TangentSpace (𝓡∂ 2) p} :
    IsPositivePair (-o) p u v ↔ IsPositivePair o p v u := by
  have key : ∀ (o : Manifold.Orientation (𝓡∂ 2) X) (a b : TangentSpace (𝓡∂ 2) p),
      IsPositivePair o p b a → IsPositivePair (-o) p a b := by
    rintro o a b ⟨β, hβ, hβo⟩
    have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    set e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃
        Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      Equiv.swap (Fin.cast hn.symm 0) (Fin.cast hn.symm 1) with he
    refine ⟨β.reindex e, fun i => ?_, ?_⟩
    · rw [Basis.reindex_apply, hβ]
      obtain ⟨j, rfl⟩ : ∃ j, Fin.cast hn.symm j = i := ⟨Fin.cast hn i, by simp⟩
      fin_cases j <;> simp [he, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · rw [Basis.orientation_reindex, hβo]
      show (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) p) e) (o.toFun p) = -o.toFun p
      rw [← hβo, ← Basis.orientation_reindex]
      refine ((β.orientation_eq_or_eq_neg (β.reindex e).orientation).resolve_left fun h => ?_)
      have hdet := (Basis.orientation_eq_iff_det_pos β (β.reindex e)).1 h.symm
      rw [Basis.coe_reindex, show (β ∘ e.symm) = β ∘ Equiv.swap (Fin.cast hn.symm 0)
        (Fin.cast hn.symm 1) by rw [he, Equiv.symm_swap],
        AlternatingMap.map_swap _ _ (by simp), β.det_self] at hdet
      norm_num at hdet
  refine ⟨fun h => ?_, key o u v⟩
  obtain ⟨β, hβ, hβo⟩ := key (-o) v u h
  exact ⟨β, hβ, hβo.trans (neg_neg (o.toFun p))⟩

end Pairs

namespace Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X) {g : ℝ × ℝ × ℝ → X.carrier}
  {b : Bool} {p : ℝ × ℝ × ℝ}

/-- A map of space into the inside, carried to a sheet, is smooth. -/
theorem contMDiffAt_sheetLift_mirror
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ g (mirror b p))
    (hi : g (mirror b p) ∈ (𝓡∂ 2).interior X.carrier) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun q => D.sheetLift b (g (mirror b q))) p :=
  (D.sheetLift_spec b hi).1.contMDiffAt.comp p (hg.comp p (mirror b).contMDiff.contMDiffAt)

/-- The differential of such a map. -/
theorem mfderiv_sheetLift_mirror
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ g (mirror b p))
    (hi : g (mirror b p) ∈ (𝓡∂ 2).interior X.carrier) (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun q => D.sheetLift b (g (mirror b q))) p v =
      mfderiv (𝓡∂ 2) (𝓡 2) (D.sheetLift b) (g (mirror b p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) g (mirror b p) (mirror b v)) := by
  have h1 := ((D.sheetLift_spec b hi).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp p (mirror b).hasFDerivAt.hasMFDerivAt)
  exact congrArg (fun L => L v) h1.mfderiv

/-- **A map of space which carries positive frames of the sphere to positive pairs goes, after
the mirror, to positive frames of a sheet.** -/
theorem isPositiveFrame_sheetLift
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ g (mirror b p))
    (hi : g (mirror b p) ∈ (𝓡∂ 2).interior X.carrier)
    (hpos : ∀ v w : ℝ × ℝ × ℝ,
      (mirror b p).1 * v.1 + (mirror b p).2.1 * v.2.1 + (mirror b p).2.2 * v.2.2 = 0 →
      (mirror b p).1 * w.1 + (mirror b p).2.1 * w.2.1 + (mirror b p).2.2 * w.2.2 = 0 →
      0 < det3 (mirror b p) v w →
        IsPositivePair X.orientation (g (mirror b p))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) g (mirror b p) v)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) g (mirror b p) w))
    {v w : ℝ × ℝ × ℝ} (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0)
    (hw : p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0) (h : 0 < det3 p v w) :
    IsPositiveFrame D.surface.surface.orientation (D.sheetLift b (g (mirror b p)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun q => D.sheetLift b (g (mirror b q))) p v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun q => D.sheetLift b (g (mirror b q))) p w] := by
  have hpair : IsPositivePair (if b then X.orientation else -X.orientation) (g (mirror b p))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) g (mirror b p) (mirror b v))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) g (mirror b p) (mirror b w)) := by
    cases b
    · rw [if_neg Bool.false_ne_true, isPositivePair_neg_iff]
      refine hpos _ _ (mirror_orth hw) (mirror_orth hv) ?_
      rw [det3_mirror]
      simp [side, det3] at h ⊢
      linarith
    · exact hpos _ _ (mirror_orth hv) (mirror_orth hw) (by rw [det3_mirror]; simpa [side] using h)
  obtain ⟨A', hA, hAo⟩ := (D.sheetLift_spec b hi).2
  replace hAo := (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  obtain ⟨β, hβ, hβo⟩ := hpair
  refine ⟨finrank_euclideanSpace_fin, β.map A', fun i => ?_, ?_⟩
  · rw [Basis.map_apply, hβ, hA, D.mfderiv_sheetLift_mirror hg hi v,
      D.mfderiv_sheetLift_mirror hg hi w]
    generalize Fin.cast _ i = l
    fin_cases l <;> rfl
  · rw [Basis.orientation_map, hβo, hAo]

end Double

end DefectTQFT.FRS

end
