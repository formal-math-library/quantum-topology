/-
The flat part of the cotangent bundle of three-space as a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Path.Slope
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.FurtherProofs.SkeinCount.EmbeddedField

/-!
# The flat part

The covectors `y` with `|y| > h₀` at the points `x` with `|x| < R` are an open part of the cotangent
bundle.  It contains a part of the shifted conormal of a knot.

## Main results

* `BareCurves.isLagrangianEmbedding_opens`: open parts of Lagrangian submanifolds.
* `BareCurves.exists_flatForm`: the flat part with its form, structure and threefold.
-/

open Homfly (Annulus.region)
open KnotContact Manifold Set SkeinCount TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h₀ κ : ℝ}

/-- The flat structure of the flat part is an almost complex structure. -/
theorem isAlmostComplexStructure_slopeField (hκ : 0 < κ) (hh : 0 < h₀) :
    IsAlmostComplexStructure (slopeField κ (U := flatPart R h₀)) := by
  obtain ⟨G, hG, hG1, hG2, -⟩ := exists_smoothNorm Space hh
  have h0 (y : Space) : κ * G y ≠ 0 := (mul_pos hκ ((half_pos hh).trans_le (hG2 y))).ne'
  have h1 (q : flatPart R h₀) : slopeField κ q = slopeStructure (κ * G q.1.2) :=
    congrArg (fun c => slopeStructure (κ * c)) (hG1 _ q.2.2.le).symm
  refine ⟨fun q => ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · rw [h1]
    exact slopeStructure_slopeStructure (h0 _) v
  · refine contMDiff_endomorphismField (e := (Subtype.val : flatPart R h₀ → Phase))
      (A := fun q => slopeStructure (κ * G q.1.2)) contMDiff_subtype_val (fun q => ?_)
      ((contDiff_slopeStructure (contDiff_const.mul (hG.comp contDiff_snd))
        fun q : Phase => h0 q.2).contMDiff.comp contMDiff_subtype_val) fun q v => ?_
    · rw [mfderiv_opens_subtype_val]
      exact Function.injective_id
    · rw [mfderiv_opens_subtype_val, h1]
      rfl

/-- Open parts of a Lagrangian in an open part of a vector space. -/
theorem isLagrangianEmbedding_opens {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Opens V} {σ : SymplecticForm 𝓘(ℝ, V) V}
    {σ' : SymplecticForm 𝓘(ℝ, V) U} (hσ : ∀ q (v w : V), σ'.toFun q ![v, w] = σ.toFun q ![v, w])
    {O O' : Opens (EuclideanSpace ℝ (Fin 3))} (hO : O' ≤ O) {i : O → V}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {i' : O' → U}
    (hi' : ∀ m, (i' m : V) = i (Opens.inclusion hO m)) : σ'.IsLagrangianEmbedding (𝓡 3) i' := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (Opens.inclusion hO) := contMDiff_inclusion hO
  have he : Subtype.val ∘ i' = i ∘ Opens.inclusion hO := funext hi'
  have hs' : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ i' :=
    contMDiff_opens_iff.2 ((hi.1.contMDiff.comp hs).congr hi')
  have hd (m : O') (v : EuclideanSpace ℝ (Fin 3)) : (show V from mfderiv (𝓡 3) 𝓘(ℝ, V) i' m v) =
      mfderiv (𝓡 3) 𝓘(ℝ, V) i (Opens.inclusion hO m) v := by
    have h1 := mfderiv_comp m ((contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := ∞)).mdifferentiableAt
      (by simp)) (hs'.mdifferentiableAt (by simp) (x := m))
    have h2 := mfderiv_comp m (hi.1.contMDiff.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp) (x := m))
    rw [mfderiv_opens_subtype_val, he] at h1
    rw [mfderiv_inclusion] at h2
    exact (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)
  refine ⟨⟨.of_comp hs'.continuous continuous_subtype_val ?_, hs', fun m v w h =>
    hi.1.injective_mfderiv _ ((hd m v).symm.trans (h.trans (hd m w)))⟩, hi.2.1, fun m v w => ?_⟩
  · rw [he]
    exact hi.1.isEmbedding.comp (Topology.IsEmbedding.inclusion hO)
  · refine (hσ _ _ _).trans ?_
    rw [hi' m]
    exact (congrArg₂ (fun v w => σ.toFun (i (Opens.inclusion hO m)) ![v, w]) (hd m v)
      (hd m w)).trans (hi.2.2 _ v w)

/-- The flat part with its form, structure and threefold. -/
theorem exists_flatForm {i : thickening Annulus.region → flatPart R h₀}
    (h : IsConormalFrame K b g N N') (hκ : 0 < κ) (hh : 0 < h₀)
    (hi : ∀ m, (i m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)) :
    ∃ σ : SymplecticForm 𝓘(ℝ, Phase) (flatPart R h₀),
      (∀ q (v w : Phase), σ.toFun q ![v, w] = phaseForm ![v, w]) ∧
      IsAlmostComplexStructure (slopeField κ (U := flatPart R h₀)) ∧ σ.IsTamed (slopeField κ) ∧
      σ.IsLagrangianEmbedding (𝓡 3) i ∧ IsClosed (range i) := by
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_opens (U := flatPart R h₀) (β := fun _ => phaseForm)
    (fun q _ => ⟨contDiffAt_const, by
      rw [_root_.extDeriv, fderiv_const_apply,
        ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]⟩)
    fun _ _ => phase.nondegenerate 0
  have hO : thickening Annulus.region ≤ thickening phaseRegion := fun p hp =>
    interior_maximal (t := {w : ℂ | ‖w‖ ∈ Ioo 1 2}) (fun w hw => .inr hw)
      (isOpen_Ioo.preimage continuous_norm) (Homfly.Annulus.mem_thickening_region.1 hp)
  have hi' (m) : (i m : Phase) = phaseBrane K b g N N' (Opens.inclusion hO m) := by
    have h1 := (Homfly.Annulus.mem_thickening_region.1 m.2).1
    have h2 : phasePart (Opens.inclusion hO m).1 = 1 := if_neg (by
      change ¬ ‖Homfly.shadow m.1‖ < 3 / 4
      linarith)
    rw [hi, phaseBrane, if_neg (by rw [h2]; exact one_ne_zero)]
  obtain ⟨h1, h2, h3⟩ := isLagrangianEmbedding_phaseBrane h
  have hJ : IsAlmostComplexStructure (slopeField κ (U := flatPart R h₀)) :=
    isAlmostComplexStructure_slopeField hκ hh
  refine ⟨σ, hσ, hJ, ⟨hJ, fun q v hv => ?_⟩, isLagrangianEmbedding_opens hσ hO h1 hi', ?_⟩
  · refine (phaseForm_slopeStructure_pos (mul_pos hκ (hh.trans q.2.2)) hv).trans_eq (hσ q _ _).symm
  · have h4 : range i = Subtype.val ⁻¹' range (phaseBrane K b g N N') := by
      refine Subset.antisymm (range_subset_iff.2 fun m => ⟨_, (hi' m).symm⟩) ?_
      rintro q ⟨m, hm⟩
      have h5 : phasePart m.1 ≠ 0 := fun h0 => by
        rw [phaseBrane, if_pos h0] at hm
        have h6 := hh.trans q.2.2
        rw [← hm, norm_zero] at h6
        exact lt_irrefl _ h6
      have h6 : ‖Homfly.shadow m.1‖ ∈ Ioo 1 2 := by
        refine (interior_subset m.2).resolve_left fun h6 => h5 (if_pos (h6.trans (by norm_num)))
      refine ⟨⟨m.1, Homfly.Annulus.mem_thickening_region.2 h6⟩, Subtype.ext ?_⟩
      rw [hi', ← hm]
      rfl
    rw [h4]
    exact h3.preimage continuous_subtype_val

end BareCurves
