/-
The first scheme of chains is the projective line.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# `Y_1` is the projective line

For `N = 1` a chain of length one is a line in `A^2`; the two standard charts of `ℙ^1` are the
charts of chains.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

open Chain

/-- The two frames for lines in `A^2`. -/
def lineFrames (b : Fin (1 + 1)) : Chain.Frame 1 1 := fun _ _ => (b, 0)

theorem lineFrames_surjective : Function.Surjective lineFrames := by
  intro s
  refine ⟨(s 1 ⟨0, Nat.one_pos⟩).1, funext fun i => funext fun j => ?_⟩
  obtain rfl : i = 1 := Fin.ext (show (i : ℕ) = 1 by have := j.2; have := i.2; omega)
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (show (j : ℕ) = 0 by
    have : (j : ℕ) < 1 := j.2
    omega)
  exact Prod.ext rfl (Subsingleton.elim _ _)

theorem shift_one_apply {A : Type} [CommRing A] (v : Fin 2 × Fin 1 → A) : shift A 1 v = 0 := by
  funext ⟨b, j⟩
  exact shift_apply_of_le _ _ _ (Nat.le_add_left 1 _)

/-- The chart of `b` has the point of every line not in the hyperplane at `b`. -/
theorem exists_algHom_coords (b : Fin (1 + 1)) (x : Fin (1 + 1) → ℂ) (hx : x b = 1) :
    ∃ ψ : ChartRing (lineFrames b) →ₐ[ℂ] ℂ, ψ ∘ chartCoords lineFrames b = x := by
  let M : ∀ i : Fin (1 + 1), Matrix (Fin 2 × Fin 1) (Fin (i : ℕ)) ℂ :=
    fun _ => Matrix.of fun c _ => x c.1
  have hone (i : Fin (1 + 1)) (r r' : Fin (i : ℕ)) : r = r' := by
    have := i.2; have := r.2; have := r'.2; exact Fin.ext (by omega)
  have hd : IsChartData (lineFrames b) M := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · ext r r'
      rw [hone i r r', Matrix.one_apply_eq]
      exact hx
    · ext c r
      exact absurd r.2 (show ¬ (r : ℕ) < (i.castSucc : ℕ) by simp)
    · ext c r
      have : shiftCols (M i.succ) c r = 0 := congrFun (shift_one_apply fun c' => M i.succ c' r) c
      rw [this, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ =>
        absurd l.2 (show ¬ (l : ℕ) < (i.castSucc : ℕ) by simp)
  obtain ⟨ψ, hψ⟩ := exists_map_universalChain_eq (s := lineFrames b) (L := ofData hd)
    fun i => ⟨_, isFrameMatrix_ofData hd i⟩
  refine ⟨ψ, ?_⟩
  have hM (i : Fin (1 + 1)) : (chartMatrix (lineFrames b) i).map ψ.toRingHom = M i := by
    have h := isFrameMatrix_map_universalChain ψ i
    rw [hψ] at h
    exact h.unique (isFrameMatrix_ofData hd i)
  refine (map_minorCoords ψ.toRingHom lineFrames (chartMatrix (lineFrames b))).trans
    (funext fun c => ?_)
  simp only [minorCoords, hM]
  rw [Fin.prod_univ_two, Matrix.det_fin_zero, one_mul]
  exact Matrix.det_fin_one _

theorem chartHom_lineFrames_bijective (b : Fin (1 + 1)) :
    Function.Bijective (chartHom lineFrames b) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_,
    chartHom_surjective lineFrames_surjective b⟩
  obtain ⟨k, g, hg, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin (1 + 1)) ℂ)
    (X_mem_grading b) z
  have hg0 : g = 0 := by
    have h0 : aeval (chartCoords lineFrames b) g = 0 := by
      rw [← pointHom_mk (chartCoords lineFrames b) (X_mem_grading b)
        (by rw [aeval_X]; exact isUnit_chartCoords_self lineFrames b) k g hg]
      exact mul_eq_zero_of_left hz _
    have hone (x : Fin (1 + 1) → ℂ) (hx : x b = 1) : aeval x g = 0 := by
      obtain ⟨ψ, rfl⟩ := exists_algHom_coords b x hx
      have he : aeval (ψ ∘ chartCoords lineFrames b) g = ψ (aeval (chartCoords lineFrames b) g) :=
        (congrArg (fun F : _ →ₐ[ℂ] ℂ => F g) (comp_aeval (chartCoords lineFrames b) ψ)).symm
      rw [he, h0, map_zero]
    have hall : g * X b = 0 := MvPolynomial.funext fun x => by
      rw [map_mul, eval_X, map_zero]
      by_cases hb : x b = 0
      · rw [hb, mul_zero]
      · have he : x = fun i => x b * (x i / x b) :=
          funext fun i => (mul_div_cancel₀ (x i) hb).symm
        have : aeval x g = 0 := by
          rw [he, IsHomogeneous.aeval_mul_left hg, hone _ (div_self hb), mul_zero]
        rw [← aeval_eq_eval, this, zero_mul]
    exact (mul_eq_zero.1 hall).resolve_right (X_ne_zero b)
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero]
  subst hg0
  exact Localization.mk_zero _

theorem isIso_chainSchemeι_lineFrames : IsIso (chainSchemeι lineFrames) := by
  have hcov : ⨆ b : Fin (1 + 1), Proj.basicOpen (projGrading 1) (X b) = ⊤ := by
    refine Proj.iSup_basicOpen_eq_top' (projGrading 1) _ (fun b => ⟨1, X_mem_grading b⟩)
      (top_le_iff.1 fun q _ => ?_)
    induction q using MvPolynomial.induction_on with
    | C r =>
      exact (Algebra.adjoin _ _).algebraMap_mem
        (⟨C r, isHomogeneous_C (Fin (1 + 1)) r⟩ : (projGrading 1) 0)
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  let 𝒰 : (Proj (projGrading 1)).OpenCover := Scheme.Cover.mkOfCovers (Fin (1 + 1))
    (fun b => Spec (.of (Away (projGrading 1) (X b))))
    (fun b => Proj.awayι (projGrading 1) (X b) (X_mem_grading b) Nat.one_pos)
    (fun y => by
      obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov.ge (Set.mem_univ y))
      rw [← Proj.opensRange_awayι (projGrading 1) (X b) (X_mem_grading b) Nat.one_pos] at hb
      exact ⟨b, hb⟩)
    (fun b => inferInstance)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
    𝒰).2 fun (b : Fin (1 + 1)) => ?_
  have h := (isPullback_chartMap lineFrames_surjective b).flip
  have hiso : IsIso (Spec.map (CommRingCat.ofHom (chartHom lineFrames b))) := by
    have : IsIso (CommRingCat.ofHom (chartHom lineFrames b)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (chartHom_lineFrames_bijective b)
    infer_instance
  have : IsIso (Limits.pullback.snd (chainSchemeι lineFrames)
      (Proj.awayι (projGrading 1) (X b) (X_mem_grading b) Nat.one_pos)) := by
    rw [← h.isoPullback_inv_snd]
    infer_instance
  exact this

theorem nonempty_iso_projectiveLine {N : ℕ} (hN : 1 ≤ N) {Y : Scheme.{0}}
    {p : Y ⟶ Spec (.of ℂ)} (P : PointsModel N 1 p) :
    Nonempty (Over.mk p ≅ complexProjectiveSpace 1) := by
  obtain ⟨P₁⟩ := nonempty_pointsModel_chainScheme lineFrames_surjective
  obtain ⟨e, he, -⟩ := exists_iso_agreeBelow hN le_rfl P P₁
  have := isIso_chainSchemeι_lineFrames
  refine ⟨Over.isoMk (e ≪≫ @asIso _ _ _ _ (chainSchemeι lineFrames) this) ?_⟩
  exact (Category.assoc _ _ _).trans he

end CautisKamnitzer
