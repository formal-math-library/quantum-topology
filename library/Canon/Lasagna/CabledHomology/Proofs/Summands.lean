/-
The summands of the skein lasagna module of a 2-handlebody, as cabled homologies.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Annulus
import Canon.Lasagna.CabledHomology.Proofs.Formula
import Canon.Lasagna.CabledHomology.Proofs.Lens
import Canon.Lemmas.Lasagna.CoreFilling.Uniform
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree
import Canon.Lemmas.Lasagna.HandleClass.Coordinates
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Main

/-!
# The summands as cabled homologies

The two-handle formula in the coordinates of the handle cores: in the chart that serves all cables
the isomorphism takes cables to their fillings by parallel cores, and restricted to one class it
is an isomorphism with the summand of that class, bidegree by bidegree.

## Main results

* `Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv`: coordinates and isomorphism.
* `Lasagna.exists_equiv_classPiece`: the isomorphisms with the summands.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {R : Type} [CommRing R] {N : ℕ}

/-- **Coordinates and isomorphism.**  For a theory that cuts necks and in which turned products
act as the identity, the handle coordinates exist and the cabled homologies make up the skein
lasagna module. -/
theorem IsHandleMaps.exists_isHandleCoordinates_equiv (h : IsHandleMaps o T g η)
    {A : Theory.{0} R N} (hA : A.IsNeckCutting) (hT : TwistModel.TwistInvariant A T) :
    ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
      IsHandleCoordinates o g η T κ ∧
      ∃ Ψ : (⨁ α : Fin m → ℤ, CabledHomology A T α) ≃ₗ[R]
          SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
        (∀ α, LinearMap.range (Ψ.toLinearMap.comp
            (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
          SkeinModule.classPiece o A (κ.symm α)) ∧
        (∀ α p, (CabledHomology.gradedPiece A T α p).map (Ψ.toLinearMap.comp
            (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
          SkeinModule.classPiece o A (κ.symm α) ⊓
            SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
        ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
          (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d)
          (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k)),
          IsCoreFilling g η T F →
            Ψ (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
                (CabledHomology.mk k hk d v)) =
              SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩ := by
  obtain ⟨H, hH⟩ := h.exists_handleChart_forall_cores
  obtain ⟨κ, hκ, -⟩ := h.exists_isHandleCoordinates
  exact ⟨κ, hκ, H.exists_twoHandleEquiv h
    (fun n Ls F d v P P' hP hP' hFP hFP' x =>
      HandleChart.hasValue_shift_iff_of_isNeckCutting h hA hT hFP hFP' x)
    (fun n Ls F F' k k' r r' D D' hFF hF hF' d v =>
      HandleChart.cabledValue_eq_of_transverseIsotopic h hT hFF hF hF' d v)
    (H.annulusRelators_union_lowDotRelators_subset_ker h hA)
    (fun k r C F hC hF d v => hH k r C F hC hF _ _) hκ⟩

variable {A : Theory.{0} R N}
  (Ψ : (⨁ α : Fin m → ℤ, CabledHomology A T α) ≃ₗ[R]
    SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W))
  (κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ))

/-- An isomorphism of the sum of the cabled homologies with the skein lasagna module that takes
each summand onto that of its class shows that these span it. -/
theorem iSup_classPiece_eq_top
    (hrange : ∀ α, LinearMap.range (Ψ.toLinearMap.comp
        (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
      SkeinModule.classPiece o A (κ.symm α)) :
    ⨆ x, SkeinModule.classPiece o A x = ⊤ := by
  classical
  rw [eq_top_iff, ← LinearEquiv.range Ψ]
  rintro _ ⟨y, rfl⟩
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | of α a => exact Submodule.mem_iSup_of_mem _ (hrange α ▸ LinearMap.mem_range_self _ a)

/-- An isomorphism of the sum of the cabled homologies with the skein lasagna module restricts to
isomorphisms with the summands of the classes that keep the bidegrees and the classes of the
cables. -/
theorem exists_equiv_classPiece
    (hrange : ∀ α, LinearMap.range (Ψ.toLinearMap.comp
        (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
      SkeinModule.classPiece o A (κ.symm α))
    (hgr : ∀ α p, (CabledHomology.gradedPiece A T α p).map (Ψ.toLinearMap.comp
        (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
      SkeinModule.classPiece o A (κ.symm α) ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) (α : Fin m → ℤ) :
    ∃ e : CabledHomology A T α ≃ₗ[R] SkeinModule.classPiece o A (κ.symm α),
      (∀ p : ℤ × ℤ,
        (CabledHomology.gradedPiece A T α p).map
            ((SkeinModule.classPiece o A (κ.symm α)).subtype.comp e.toLinearMap) =
          SkeinModule.classPiece o A (κ.symm α) ⊓
            SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
      ∀ x, (e x : SkeinModule A o _) =
        Ψ (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α x) :=
  have hinj : Function.Injective (Ψ.toLinearMap.comp
      (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) :=
    Ψ.injective.comp (DirectSum.of_injective α)
  ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ (hrange α)),
    fun p => hgr α p, fun _ => rfl⟩

end Lasagna

end
