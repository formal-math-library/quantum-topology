/-
Hat homology of complexes with one generator.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Complexes with one generator

Without circles the symmetric product is a point, which is the only generator and has no disk of
index one, so the hat homology is the field with two elements.  With at least one circle a complex
with one generator has the same homology, because its differential has square zero.

## Main results

* `FloerAnalysis.INV.nonempty_hatFloerHomology_equiv_of_noCircles`: no circles.
* `FloerAnalysis.INV.holdsForGenericPath_homology_of_unique`: one generator.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- The homology of the zero endomorphism is the whole space. -/
theorem nonempty_differentialHomology_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {δ : V →ₗ[ZMod 2] V} (h : δ = 0) : Nonempty (differentialHomology δ ≃ₗ[ZMod 2] V) := by
  subst h
  have h : (LinearMap.range (0 : V →ₗ[ZMod 2] V)).comap
      (LinearMap.ker (0 : V →ₗ[ZMod 2] V)).subtype = ⊥ := by
    rw [LinearMap.range_zero, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Subtype.val_injective
  exact ⟨(Submodule.quotEquivOfEqBot _ h).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)⟩

/-- An endomorphism of a line with square zero is zero. -/
theorem eq_zero_of_unique {G : Type*} [Unique G] {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (h : δ ∘ₗ δ = 0) : δ = 0 := by
  refine Finsupp.lhom_ext fun x c => ?_
  obtain rfl := Unique.eq_default x
  have hx : ∀ v : G →₀ ZMod 2, v = v default • Finsupp.single default 1 := fun v => by
    simp [← Finsupp.unique_single v]
  have h1 := LinearMap.congr_fun h (Finsupp.single default 1)
  rw [LinearMap.comp_apply, hx (δ (Finsupp.single default 1)), map_smul,
    hx (δ (Finsupp.single default 1))] at h1
  have h2 := DFunLike.congr_fun h1 default
  simp at h2
  rw [hx (Finsupp.single default c), map_smul, hx (δ (Finsupp.single default 1)), h2]
  simp

/-- **No circles:** the hat homology is the field with two elements for every path. -/
theorem nonempty_hatFloerHomology_equiv_of_noCircles {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d k : ℕ} (hd : d = 0)
    (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    Nonempty (hatFloerHomology a b w J ≃ₗ[ZMod 2] ZMod 2) := by
  subst hd
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  have h0 : hatFloerDifferential SymmetricProductSpace.mk a b w w J = 0 := by
    rw [HatDifferential.hatFloerDifferential_eq]
    refine Finsupp.lhom_ext fun x c => ?_
    rw [Finsupp.linearCombination_single, LinearMap.zero_apply,
      finsum_eq_zero_of_forall_eq_zero, smul_zero]
    intro y
    rw [Finsupp.single_eq_zero]
    unfold diskCount
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => ?_
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 hφ.1)
  rw [show hatFloerHomology a b w J = differentialHomology
      (hatFloerDifferential SymmetricProductSpace.mk a b w w J) from
    HatDifferential.hatFloerHomology_eq _ _ _ J]
  let : Unique ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    hU
  obtain ⟨e⟩ := nonempty_differentialHomology_zero h0
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

/-- Without circles every generic path has the homology of a point. -/
theorem holdsForGenericPath_noCircles {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} (hd : d = 0) {a b : Fin d → Set S}
    (w : Fin k → S) {B : Set S} {V' : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hT : ∃ J₀, IsNearlySymmetric a b B V' η J₀) {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (e : ZMod 2 ≃ₗ[ZMod 2] W) :
    HoldsForGenericPath hT fun J => Nonempty (hatFloerHomology a b w J ≃ₗ[ZMod 2] W) :=
  ⟨univ, IsGδ.univ, dense_univ, fun J _ =>
    (nonempty_hatFloerHomology_equiv_of_noCircles hd a b w J.1).map fun f => f.trans e⟩

/-- **One generator:** the hat homology is the field with two elements for a generic path. -/
theorem holdsForGenericPath_homology_of_unique (I : BP.MoveInputs) {D : PointedDiagram}
    (hD : D.IsAdmissible) [Unique D.Generator] (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨P, P', hP, hP', he⟩ :=
    BP.areEquivalentForAllData_refl I (P := ⟨D, ∅⟩) ⟨hD, fun Q _ => by simp⟩ A A
  obtain ⟨J', -, -, hJ'⟩ := A.exists_generic_near_complexStructure hP' Filter.univ_mem
  obtain ⟨G, hG, hd, hGP⟩ := hP
  refine ⟨G, hG, hd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := nonempty_differentialHomology_zero
    (eq_zero_of_unique (he _ _ (hGP J hJ) hJ').1.1.d_comp_d)
  exact (congrArg (fun X : ModuleCat (ZMod 2) => Nonempty (X ≃ₗ[ZMod 2] ZMod 2))
    (hatFloerHomology_diagram_eq D J.1)).mpr
      ⟨e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)⟩

end FloerAnalysis.INV
