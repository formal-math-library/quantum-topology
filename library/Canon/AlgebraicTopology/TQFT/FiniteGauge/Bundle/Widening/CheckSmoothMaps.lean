import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Mathlib.Geometry.Manifold.LocalDiffeomorph


open CategoryTheory MulOpposite

universe u u'

namespace PrincipalBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

theorem BundleMap.contMDiff_toFun_iff {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [ChartedSpace H B] [ChartedSpace H B'] {P : PrincipalBundle.{u} Γ B}
    {Q : PrincipalBundle.{u'} Γ B'} [ChartedSpace H P.E] [ChartedSpace H Q.E]
    (hP : IsLocalDiffeomorph I I n P.proj) (hQ : IsLocalDiffeomorph I I n Q.proj)
    (φ : BundleMap P Q) :
    ContMDiff I I n φ.toFun ↔ ContMDiff I I n φ.baseMap := by
  have hcomp : Q.proj ∘ φ.toFun = φ.baseMap ∘ P.proj := funext φ.proj_comp
  constructor
  · intro hφ b
    obtain ⟨e, hb, -⟩ := P.exists_trivialization b
    obtain ⟨p, rfl⟩ : ∃ p, P.proj p = b :=
      ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩
    have hp := hP p
    have h1 : ContMDiffAt I I n (Q.proj ∘ φ.toFun ∘ hp.localInverse) (P.proj p) :=
      (hQ _).contMDiffAt.comp _ ((hφ _).comp _ hp.localInverse_contMDiffAt)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
    have hy' : P.proj (hp.localInverse y) = y := hy
    change φ.baseMap y = Q.proj (φ.toFun (hp.localInverse y))
    rw [φ.proj_comp, hy']
  · intro hb p
    have hq := hQ (φ.toFun p)
    have h1 : ContMDiffAt I I n (Q.proj ∘ φ.toFun) p := by
      rw [hcomp]
      exact (hb (P.proj p)).comp p (hP p).contMDiffAt
    have h2 : ContMDiffAt I I n (hq.localInverse ∘ (Q.proj ∘ φ.toFun)) p :=
      hq.localInverse_contMDiffAt.comp p h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(φ.toFun.continuous.tendsto p).eventually hq.localInverse_eventuallyEq_left]
      with y hy
    exact hy.symm

theorem Hom.contMDiff_toFun {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    {P Q : PrincipalBundle.{u} Γ X} [ChartedSpace H P.E] [ChartedSpace H Q.E]
    (hP : IsLocalDiffeomorph I I n P.proj) (hQ : IsLocalDiffeomorph I I n Q.proj)
    (f : P ⟶ Q) : ContMDiff I I n (Hom.toFun f) :=
  (BundleMap.contMDiff_toFun_iff hP hQ
    ⟨Hom.toFun f, ContinuousMap.id X, Hom.proj_comp f, Hom.map_smul f⟩).2 contMDiff_id

theorem equivalent_iff_exists_contMDiff {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    {P Q : PrincipalBundle.{u} Γ X} [ChartedSpace H P.E] [ChartedSpace H Q.E]
    (hP : IsLocalDiffeomorph I I n P.proj) (hQ : IsLocalDiffeomorph I I n Q.proj) :
    Equivalent P Q ↔ ∃ f : P.E → Q.E, ContMDiff I I n f ∧ (∀ p, Q.proj (f p) = P.proj p) ∧
      ∀ (g : Γᵐᵒᵖ) (p : P.E), f (g • p) = g • f p := by
  constructor
  · rintro ⟨f⟩
    exact ⟨Hom.toFun f, Hom.contMDiff_toFun hP hQ f, Hom.proj_comp f, Hom.map_smul f⟩
  · rintro ⟨f, hf, h1, h2⟩
    exact ⟨(Hom.mk ⟨f, hf.continuous⟩ h1 h2 : P ⟶ Q)⟩

end PrincipalBundle
