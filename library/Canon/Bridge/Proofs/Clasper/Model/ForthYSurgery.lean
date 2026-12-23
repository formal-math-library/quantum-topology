/-
Surgeries of degree n over star charts are surgeries of degree n of the other part of the library.
-/
import Canon.Bridge.Proofs.Clasper.Incidence
import Canon.Bridge.Proofs.Clasper.Model.ForthCarried
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Clasper.YSurgery
import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence

/-!
# Surgeries of degree `n` translated to the other part of the library

Given maps of the models, `Clasper.ForthModel`, a `Y_n`-surgery is one of the other part of the library.

## Main results

* `Clasper.GraphClasper.IsSurgeryTube.exists_isAtlas_circleForm`: the tubes on the circle.
* `Clasper.GraphClasper.IsSurgeryResult.exists_toOther`: one clasper.
* `Clasper.ForthModel.isYSurgery`: `Y_n`-surgeries.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {G : GraphClasper o γ}

/-- The circle forms of the solid tori of a clasper are the standard tubes of an atlas. -/
theorem IsSurgeryTube.exists_isAtlas_circleForm {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) :
    ∃ ends twist χ, IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
      N = (⋃ c, χ c '' chartDomain c) ∧
      ∀ x t w, ‖w‖ ≤ 1 → tubeCircleForm κ (ends x) (Circle.exp t, w) =
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  obtain ⟨ends, twist, χ, hχ, hN, hκ⟩ := h
  refine ⟨ends, twist, χ, hχ, hN, fun x t w hw => (hκ x _ w hw).trans ?_⟩
  refine congrArg (fun p => χ (endConstituent x) (slotRot (endSlot x) p))
      (stdTube_eq_of_exp_eq ?_ w)
  rw [← Circle.coe_exp t, ← Circle.coe_exp, Circle.exp_arg]

end GraphClasper

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {γ : Set M}
  {G : GraphClasper oM γ}

/-- A result of surgery on a clasper is one on a clasper of the other part of the library with the same
incidences. -/
theorem GraphClasper.IsSurgeryResult.exists_toOther (h : G.IsSurgeryResult oN) (S : ForthModel) :
    ∃ (P : Canon.GraphClasper oM.toOther)
      (e : Fin P.numConstituents ≃ Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes)
      (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
      IsAtlas oM γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
      (∀ v, P.kind v = kindOf (e v)) ∧ P.numEdges = G.numEdges ∧
      P.numNodes = G.numNodes ∧
      (∀ v w, P.Adjacent v w ↔
        ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1) ∧
      P.IsFor γ ∧ P.IsSurgery oN.toOther := by
  obtain ⟨U, κ, hκ, hs⟩ := h
  obtain ⟨ends, twist, χ, hχ, -, hτ⟩ := hκ.exists_isAtlas_circleForm
  have hf := hs.isFramedSurgery
  obtain ⟨σ, ψ, g⟩ := hf
  obtain ⟨P, e, i, Φ, hk, he, hn, hadj, hfor, -, -, hor, -, -, -, hcar⟩ :=
    hχ.exists_toOther S g.link hτ
  obtain ⟨ρ, hρ, -⟩ := P.exists_canonicalLink
  exact ⟨P, e, ends, twist, χ, hχ, hk, he, hn, hadj, hfor, ρ, hρ,
    (hcar.isFramedSurgery_iff hor hρ).1 ⟨σ, ψ, g⟩⟩

/-- A `Y_n`-surgery is one of the other part of the library, given maps of the models. -/
theorem ForthModel.isYSurgery (S : ForthModel) {n : ℕ}
    {A B : BordismB.ClosedOrientedManifold 3} (h : IsYSurgery n A B) :
    Canon.IsYSurgery n A.toOther B.toOther := by
  obtain ⟨G, hc, ha, hn, hs⟩ := h
  obtain ⟨P, e, ends, twist, χ, hχ, hk, -, hPn, hadj, -, hP⟩ := hs.exists_toOther S
  have hconn := hχ.connected_incidenceGraph hc
  have hsame : ∀ v w, P.InSameComponent v w := fun v w =>
    (G.inSameComponent_iff_reachable P (fun v w _ => hadj v w) v w).2 (hconn.preconnected _ _)
  refine ⟨P, ⟨?_, hsame⟩, ⟨fun v hv => ?_, fun v => ?_⟩, hPn.trans hn, hP⟩
  · obtain ⟨c⟩ := hconn.nonempty
    exact (e.symm c).pos
  · rw [hk v] at hv
    rcases hev : e v with l | d | u
    · simp [kindOf, hev] at hv
    · exact (Fin.cast ha.1 d).elim0
    · simp [kindOf, hev] at hv
  · refine ⟨e.symm (Sum.inr (Sum.inr ⟨0, ha.numNodes_pos hc.nonempty⟩)), hsame _ _, ?_⟩
    rw [hk, Equiv.apply_symm_apply]
    rfl

end Clasper
