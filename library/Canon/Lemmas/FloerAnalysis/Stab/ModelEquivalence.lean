/-
The hat complex of the model of a stabilised diagram for a split path is that of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.HAT.Assembly
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FloerAnalysis.Stab.ModelData
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation

/-!
# The hat complex of the model of a stabilised diagram

When the point of the connected sum lies in the region of a basepoint, the bijection of the
generators of a diagram with those of its model carries the differential of a path to that of the
split path; so, as it carries relative degrees and levels, the two hat complexes are equivalent
(Ozsváth and Szabó, Theorem 10.1).

## Main results

* `FloerAnalysis.AreHatEquivalent.trans_generatorEquiv`: a copy of a hat complex is equivalent to it.
* `FloerAnalysis.Stab.isSplitPair_modelData`: the split pair of data that hold the tuples with a
  point off the old core.
* `FloerAnalysis.Stab.areEquivalent_modelDiagram`: the equivalence.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A complex equivalent to the hat complex of `(D, J)` is equivalent to that of `(D', J')` when a
bijection of the generators carries differential, relative degrees, filtering and levels. -/
theorem AreHatEquivalent.trans_generatorEquiv {D₀ D D' : PointedDiagram}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace D₀.Surface D₀.d)}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    {z₀ : Finset D₀.Surface} {z : Finset D.Surface} {z' : Finset D'.Surface}
    (h : AreHatEquivalent D₀ J₀ z₀ D J z) (e : D.Generator ≃ D'.Generator)
    (hd : ∀ x y, D'.hatDifferential J' (Finsupp.single (e x) 1) (e y) =
      D.hatDifferential J (Finsupp.single x 1) y)
    (hdeg : ∀ x y m, D'.HasDegreeDifference (e x) (e y) m ↔ D.HasDegreeDifference x y m)
    (hvan : D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z')
    (hlev : ∀ L : D'.Generator → ℤ, D'.IsLevel z' L ↔ D.IsLevel z (L ∘ e)) :
    AreHatEquivalent D₀ J₀ z₀ D' J' z' := by
  have hd' : ∀ v, D'.hatDifferential J' (Finsupp.domLCongr (R := ZMod 2) e v) =
      Finsupp.domLCongr (R := ZMod 2) e (D.hatDifferential J v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x a =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
        Finsupp.domLCongr_single]
      refine congrArg (a • ·) (Finsupp.ext fun y => ?_)
      obtain ⟨y, rfl⟩ := e.surjective y
      simpa [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
        using hd x y
  refine ⟨Transport.areFilteredHomotopyEquivalent_of_equiv e hd' hdeg (fun _ => rfl) h.1,
    fun hz₀ => ⟨hvan.1 (h.2.1 hz₀).1, (h.2.1 hz₀).2.1, fun B hB => ?_⟩, fun hz => ?_⟩
  · obtain ⟨L, hL, hBL⟩ := (h.2.1 hz₀).2.2 B hB
    refine ⟨L ∘ e.symm, (hlev _).2 ?_,
      Transport.areFilteredHomotopyEquivalent_of_equiv e hd' hdeg (fun x => by simp) hBL⟩
    rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp]
  · obtain ⟨hz₀, ⟨L, hL⟩, hpart⟩ := h.2.2 (hvan.2 hz)
    refine ⟨hz₀, ⟨L ∘ e.symm, (hlev _).2 ?_⟩, fun L' hL' => ?_⟩
    · rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp]
    · obtain ⟨B, hB, hLB⟩ := hpart (L' ∘ e) ((hlev L').1 hL')
      exact ⟨B, hB, (Transport.areFilteredHomotopyEquivalent_of_equiv e hd' hdeg (fun _ => rfl)
        hLB.symm).symm⟩

namespace Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A : AnalyticData D}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {χ : ModelSurface c → ℝ}

include hc hdis in
/-- A split path of a path of data that hold every tuple with a point off the old core makes the
diagram and its model a split pair. -/
theorem isSplitPair_modelData
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal)
    (hJ : A.IsPath J) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∉ torusCore c, χ e = 0)
    (hχ1 : ∀ᶠ e in 𝓝ˢ (newMap c '' (range torusLower ∪ range torusUpper)), χ e = 1) :
    IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) D.w J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (modelDiagram D c hc hdis).w
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  obtain ⟨J₀, ⟨-, -, hVo, hVd, hVB, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  refine isSplitPair_model hreg (isCompact_oldCore c hc) (oldCore_subset_source c)
    (isCompact_torusCore c hc) (torusCore_subset_band c hc) hVd hVo hAV (fun m x hm => ?_) hg hJ
    hχ hχI hχ0 ?_
  · obtain ⟨q, rfl⟩ := mk_surjective x
    obtain ⟨k, hk⟩ := mem_points_mk.1 hm
    exact hVB ⟨q, ⟨k, by rw [hk]; exact A.w_mem m⟩, rfl⟩
  · refine hχ1.self_of_nhdsSet _ (mem_image_of_mem _ (Or.inl ?_))
    exact (range_torusLower_inter_range_torusUpper.ge (mem_singleton _)).1

/-- **The model for a split path has the hat complex of the diagram**: when the point of the
connected sum is in the region of a basepoint, a complex equivalent to that of a path with
finitely many counted discs is equivalent to that of its split path. -/
theorem areEquivalent_modelDiagram
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal)
    (hJ : A.IsPath J) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∉ torusCore c, χ e = 0)
    (hχ1 : ∀ᶠ e in 𝓝ˢ (newMap c '' (range torusLower ∪ range torusUpper)), χ e = 1)
    (hcls : ∀ x y : D.Generator,
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    {z : Finset D.Surface} (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
    {z' : Finset (modelDiagram D c hc hdis).Surface}
    (hz' : (z' : Set (modelDiagram D c hc hdis).Surface) = oldMap c '' z)
    (hdeg : ∀ x y m, (modelDiagram D c hc hdis).HasDegreeDifference (modelGenerator hc hdis x)
      (modelGenerator hc hdis y) m ↔ D.HasDegreeDifference x y m)
    (hlev : ∀ L : (modelDiagram D c hc hdis).Generator → ℤ,
      (modelDiagram D c hc hdis).IsLevel z' L ↔ D.IsLevel z (L ∘ modelGenerator hc hdis))
    (hsq : D.hatDifferential J ∘ₗ D.hatDifferential J = 0) :
    AreHatEquivalent D J z (modelDiagram D c hc hdis)
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) z' := by
  have hrefl : AreHatEquivalent D J z D J z := by
    refine AreHatEquivalent.refl (PointedDiagram.isRelativelyGradedComplex_hat hsq
      fun _ _ _ => le_rfl) fun hv => ⟨PointedDiagram.exists_isLevel hv, fun L hL x y hy => ?_⟩
    exact PointedDiagram.level_le_of_mem_support A.toNearlySymmetricData hJ hv hL hy
  have hstab : PointedDiagram.IsStabilisation D (z : Set D.Surface) (modelDiagram D c hc hdis)
      (z' : Set (modelDiagram D c hc hdis).Surface) :=
    (PointedDiagram.isStabilisation_iff _ _ _ _).2
      ⟨_, hz' ▸ isStabilisation_modelDiagram D c hc hdis hz⟩
  exact hrefl.trans_generatorEquiv (modelGenerator hc hdis)
    (fun x y => hatDifferential_model_apply (isSplitPair_modelData hreg hAV hJ hχ hχI hχ0 hχ1) x y
      (HatAssembly.finite_counted hcls horb x y))
    hdeg hstab.vanishesOnPeriodic_iff hlev

end Stab

end FloerAnalysis
