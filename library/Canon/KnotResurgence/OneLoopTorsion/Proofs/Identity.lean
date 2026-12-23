/-
The one-loop identity.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Cases
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CuspLoopConjugate
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Unique
import Canon.KnotResurgence.OneLoopTorsion.Proofs.NonDegenerate
import Canon.KnotResurgence.OneLoopTorsion.Proofs.NonVanishing
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.Essential
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.ParallelVector
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.AdjointTorsion
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.CuspEdgeLoop
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.LoopClass
import Canon.Lemmas.SpineCalculus.Flattening.ManyCusps
import Canon.Lemmas.SpineCalculus.OneLoop.FlatteningMonomial
import Canon.Lemmas.SpineCalculus.OneLoop.IncidenceDet
import Canon.Lemmas.SpineCalculus.OneLoop.SpineTorsion

/-!
# The one-loop invariant is the torsion

The value of the torsion on the truncated triangulation, its uniqueness and the existence of
flattenings give the identity for all ideal triangulations with torus cusps.  For one cusp and a
complete structure of finite volume its hypotheses hold by the injectivity of the cusp and by
infinitesimal rigidity.

## Main results

* `SpineCalculus.OneLoop.oneLoop_eq_torsion`: the identity.
* `SpineCalculus.OneLoop.oneLoop_oneCusped`: its case of one cusp.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- **The one-loop identity.**  With loops that have dual functionals and non-zero translations,
incidence determinant two and an invertible Jacobian, flattenings and the torsion exist and the
one-loop invariant is the torsion up to sign. -/
theorem oneLoop_eq_torsion {x₀ : M} {n : ℕ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hT : T.IsTorusCusped) (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ)
    {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)} {V : VertexLift T} (hV : V.HasShape z)
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    (c : Fin n ≃ T.Cusp) (L : Fin n → T.CuspLoop) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (c i)) (hL : ∀ i, (L i).Represents (μ i))
    (hdual : ∀ i, ∃ φ : T.PeripheralHomology →+ ℤ,
      ∀ j, φ (loopClass (L j)) = if i = j then 1 else 0)
    (hτ : ∀ i, V.translation (L i) ≠ 0) (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet)
    (hδ : (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2)
    (hJ : (gluingJacobian T e r L z).det ≠ 0) :
    (∃ f, ∀ i, T.IsCombinatorialFlattening (L i) f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ) ∧
      ∀ f, (∀ i, T.IsCombinatorialFlattening (L i) f) →
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ →
          T.oneLoopInvariant e r L z f = τ ∨ T.oneLoopInvariant e r L z f = -τ := by
  obtain ⟨t₀⟩ : Nonempty T.Tet :=
    ⟨(Quot.out (T.homeo.symm x₀)).1⟩
  let i₀ : Fin n := c.symm (T.cuspAt t₀ 0)
  obtain ⟨f₀, hf₀⟩ := exists_isCombinatorialFlattening hT L fun i => by convert hdual i
  refine ⟨⟨f₀, hf₀⟩, ?_, fun f hf τ hτ' => ?_⟩
  · obtain ⟨τ₀, h₀, -⟩ := Truncated.exists_isAdjointTorsion hρ hT hV
      (shape_ne_of_isCompleteShape hz) c L μ hμ hL hτ e r hδ
      (sum_eq_one_of_flattening (hf₀ i₀)) (edgeSum_eq_two_of_flattening (hf₀ i₀)) hJ
    exact ⟨τ₀, h₀⟩
  · obtain ⟨τ₀, h₀, hs⟩ :=
      Truncated.exists_isAdjointTorsion hρ hT hV (shape_ne_of_isCompleteShape hz) c L μ hμ hL hτ e r
        hδ (sum_eq_one_of_flattening (hf i₀)) (edgeSum_eq_two_of_flattening (hf i₀)) hJ
    rcases eq_or_eq_neg_of_isAdjointTorsion hT S hz hdev hρ c L μ hμ hL hτ h₀ hτ' with
      rfl | rfl <;> rcases hs with hs | hs
    · exact .inl hs.symm
    · exact .inr (by rw [hs, neg_neg])
    · exact .inr hs.symm
    · exact .inl (by rw [← neg_inj, ← hs])

/-- **The identity for one cusp and a complete structure of finite volume**, with no further
assumption: the one-loop invariant does not vanish, does not depend on the flattening and is the
torsion, up to sign. -/
theorem oneLoop_oneCusped (hT : T.IsOneCusped)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    {μ : C(Circle, M)} (hμ : Function.Injective μ) (hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    {L : T.CuspLoop} (hL : L.Represents μ)
    {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) :
    (∃ f, T.IsCombinatorialFlattening L f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
        (fun _ => μ) τ) ∧
      ∀ f, T.IsCombinatorialFlattening L f →
        T.oneLoopInvariant e r (fun _ => L) z f ≠ 0 ∧
        (∀ f', T.IsCombinatorialFlattening L f' →
          T.oneLoopInvariant e r (fun _ => L) z f' = T.oneLoopInvariant e r (fun _ => L) z f ∨
            T.oneLoopInvariant e r (fun _ => L) z f' =
              -T.oneLoopInvariant e r (fun _ => L) z f) ∧
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ := by
  classical
  obtain ⟨hTc, h1⟩ := isTorusCusped_of_isOneCusped hT
  obtain ⟨h₀, -⟩ := hμT 1
  rw [show (fun _ : Fin 1 => ⋃ h, T.cuspTorus h) = fun i => T.cuspTorus (cuspEquiv h1 h₀ i) from
    funext fun _ => iUnion_cuspTorus_eq h1]
  have hmem : ∀ θ, μ θ ∈ T.cuspTorus h₀ := fun θ => by
    obtain ⟨h, hh⟩ := hμT θ
    exact h1 h h₀ ▸ hh
  have hess' : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus h₀ := fun ⟨b, ⟨H⟩⟩ =>
    hess ⟨b, ⟨⟨H.toHomotopy, fun t θ => ⟨h₀, H.prop t θ⟩⟩⟩⟩
  obtain ⟨γ, V, hV, hVρ⟩ := exists_vertexLift hz hdev
  have hτ : V.translation L ≠ 0 :=
    Truncated.translation_ne_zero_of_essential hTc.1.1 γ S hvol hρ hz hdev hVρ hmem hess' hL
  let c : Fin 1 ≃ T.Cusp := cuspEquiv h1 h₀
  have hδ := det_cuspIncidence_of_isOneCusped hT e r c
  have hJ := Truncated.det_gluingJacobian_ne_zero_of_completeStructure hTc S hvol hρ hz hV hVρ c
    (fun _ => L) (fun _ => μ)
    (fun _ => hmem) (fun _ => hL) (fun _ => hτ) e r hδ
  have hdual : ∀ i : Fin 1, ∃ φ : T.PeripheralHomology →+ ℤ,
      ∀ j : Fin 1, φ (loopClass L) = @ite ℤ (i = j) (instDecidableEqFin 1 i j) 1 0 := fun i => by
    convert Peripheral.exists_dual_loopClass hTc (fun _ : Fin 1 => h₀)
      (Function.injective_of_subsingleton _) (fun _ => L) (fun _ => μ) (fun _ => hμ) (fun _ => hmem)
      (fun _ => hess') (fun _ => hL) i
  obtain ⟨⟨f₀, hf₀⟩, ⟨τ, hτ'⟩, heq⟩ := oneLoop_eq_torsion hTc S hz hdev hV hVρ c (fun _ => L)
    (fun _ => μ) (fun _ => hmem) (fun _ => hL) hdual (fun _ => hτ) e r hδ hJ
  refine ⟨⟨f₀, hf₀ 0⟩, ⟨τ, hτ'⟩, fun f hf => ⟨?_, fun f' hf' =>
    oneLoopInvariant_eq_or_eq_neg_of_flattenings T hz e r (fun _ => L) hf hf',
    fun τ h => heq f (fun _ => hf) τ h⟩⟩
  exact oneLoopInvariant_ne_zero_of_det_gluingJacobian T (shape_ne_of_isCompleteShape hz) hJ f

end SpineCalculus.OneLoop

end
