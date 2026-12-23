/-
The hat homology of diagrams over the three-sphere does not vanish.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FloerAnalysis.INV.Proofs.HatInvariance
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram

/-!
# The hat homology over the three-sphere

An admissible diagram of the three-sphere is joined to a free tower over a diagram of it with one
basepoint or, in genus zero, over a pair of circles on the sphere, and so is every diagram got
from such a one by admissible moves and free stabilisations.  The three-sphere has a diagram
without circles, so by invariance the base has nonzero hat homology, and a tower doubles it at
every step.  Hence on these diagrams some cycle is no boundary (Ozsváth and Szabó, Theorem 1.1 and
Section 9.1; Manolescu, Ozsváth and Sarkar, Section 2).

## Main definitions

* `FloerAnalysis.INV.IsJoinedToSphereTower`: the class of diagrams.

## Main results

* `FloerAnalysis.INV.IsJoinedToSphereTower.of_isDiagramOf`, `of_isMove`, `of_isFreeDisc`: the
  class holds the diagrams of the three-sphere and is kept by the two operations.
* `FloerAnalysis.INV.IsJoinedToSphereTower.holdsForGenericPath_exists_cycle`: a cycle that is no
  boundary.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FloerAnalysis.INV

/-- Where the homology of an endomorphism is not zero some cycle is no boundary. -/
theorem exists_cycle_of_nontrivial {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {δ : V →ₗ[ZMod 2] V} (h : Nontrivial (differentialHomology δ)) :
    ∃ v, δ v = 0 ∧ v ∉ LinearMap.range δ := by
  obtain ⟨q, hq⟩ := exists_ne (0 : differentialHomology δ)
  induction q using Submodule.Quotient.induction_on with
  | _ v => exact ⟨v.1, v.2, fun hv => hq ((Submodule.Quotient.mk_eq_zero _).2 hv)⟩

/-- The diagram is joined by admissible moves to a free tower over a diagram of the three-sphere
with one basepoint, or over a pair of circles on the sphere. -/
def IsJoinedToSphereTower (D : PointedDiagram) : Prop :=
  ∃ D₁ F : PointedDiagram, (D₁.k = 1 ∧ D₁.IsDiagramOf (Manifold.sphereOrientation 3 :
      Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
        IsSpherePair D₁) ∧
    IsFreeTower D₁ F ∧ D.AreJoinedByAdmissibleMoves ∅ F ∅

namespace IsJoinedToSphereTower

variable {D D' : PointedDiagram}

/-- Admissible diagrams of the three-sphere are in the class. -/
theorem of_isDiagramOf (hD : D.IsDiagramOf (Manifold.sphereOrientation 3 :
      Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hadm : D.IsAdmissible) : IsJoinedToSphereTower D := by
  set o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.sphereOrientation 3
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · obtain ⟨D₁, hS, h⟩ := exists_freeTower_genus_zero D hadm hg
    obtain ⟨F, hF, -, hj⟩ := h hS.isAdmissible
    exact ⟨D₁, F, .inr hS, hF, hj⟩
  · obtain ⟨D₁, h1, -, ho, h⟩ := exists_freeTower D hadm hg
    obtain ⟨F, hF, -, hj⟩ :=
      h ((ho o hD).isAdmissible_of_forall_isNull h1 Diag.isNull_sphere_three)
    exact ⟨D₁, F, .inl ⟨h1, ho o hD⟩, hF, hj⟩

/-- A move with an admissible end keeps the class. -/
theorem of_isMove (h : IsJoinedToSphereTower D) {z : Set D.Surface} {z' : Set D'.Surface}
    (hmove : D.IsMove z D' z') (hD' : D'.IsAdmissible) : IsJoinedToSphereTower D' := by
  obtain ⟨D₁, F, hbase, hF, hj⟩ := h
  exact ⟨D₁, F, hbase, hF, MOV.areJoined_trans
    (MOV.areJoined_symm (MOV.areJoined_of_isMove hj.1 hD' (isMove_empty hmove))) hj⟩

/-- A free stabilisation keeps the class. -/
theorem of_isFreeDisc (h : IsJoinedToSphereTower D) {Z : Set D.Surface} {p : D.Surface}
    {ψ : ℂ → D.Surface} {O : Set ℂ} (hψ : BP.IsFreeDisc D Z p ψ O)
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (he : hψ.stabilised.IsPointedDiffeomorphism D' e) : IsJoinedToSphereTower D' := by
  obtain ⟨D₁, F, hbase, hF, hj⟩ := h
  obtain ⟨m, hm⟩ := exists_freeJoined_of_areJoined hj (notMem_marks_of_isFreeDisc hψ)
  obtain ⟨q, -, hq, hpq⟩ := hm univ Filter.univ_mem
  obtain ⟨φ, U, g, -⟩ := exists_freeDisc hq Filter.univ_mem
  have h₀ := isFreeDisc_empty hψ
  have hdiff : PointedDiagram.AreDiffeomorphic h₀.stabilised ∅ D' ∅ := ⟨e, he, image_empty e⟩
  have hst := isAdmissible_stabilised h₀ hj.1
  have hg : PointedDiagram.AreDiffeomorphic g.stabilised ∅ g.stabilised ∅ := by
    obtain ⟨e', he', -⟩ := g.areDiffeomorphic g
    exact ⟨e', he', image_empty e'⟩
  exact ⟨D₁, g.stabilised, hbase, hF.tail ⟨q, φ, U, g, hg⟩, MOV.areJoined_trans
    (MOV.areJoined_symm (MOV.areJoined_of_isMove hst (isAdmissible_of_areDiffeomorphic hdiff hst)
      (.inl hdiff))) (hpq h₀ g)⟩

/-- **The hat homology does not vanish**: at a generic path of any data on a diagram of the class
some cycle is no boundary. -/
theorem holdsForGenericPath_exists_cycle (I : BP.MoveInputs)
    (hcount : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram Set.univ D.lower D.upper (Set.range D.w) →
        A.HoldsForGenericPath (BP.CountsAsNice D))
    (h : IsJoinedToSphereTower D) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∃ v, D.hatDifferential J v = 0 ∧ v ∉ LinearMap.range (D.hatDifferential J) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨D₁, F, hbase, hF, hj⟩ := h
  -- a nice diagram joined to the base, with its homology
  obtain ⟨n, G, hjG, hGn, hB⟩ : ∃ (n : ℕ) (G : PointedDiagram),
      D₁.AreJoinedByAdmissibleMoves ∅ G ∅ ∧
      Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w) ∧
      ∀ B : AnalyticData G, B.HoldsForGenericPath fun J =>
        Nonempty (hatFloerHomology (range ∘ G.lower) (range ∘ G.upper) G.w J ≃ₗ[ZMod 2]
          ((Fin n → Bool) → ZMod 2)) := by
    rcases hbase with ⟨h1, hD₁⟩ | hS
    · set o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        Manifold.sphereOrientation 3
      have hjoin := (moves_connect_pointed_diagrams_proved o).2.2
      obtain ⟨G, hGk, -, hGA, hGD, hGn⟩ := exists_isNiceDiagram o
      obtain ⟨V, _, _, hV⟩ := exists_isHomologyOfDiagrams I hjoin
      obtain ⟨e₀⟩ := nonempty_linearEquiv_of_genusZero I hV
        SphereDiagram.analyticDiagram.isDiagram
      refine ⟨0, G, hjoin D₁ G h1 hGk hD₁ hGD
        (hD₁.isAdmissible_of_forall_isNull h1 Diag.isNull_sphere_three) hGA, hGn, fun B => ?_⟩
      obtain ⟨T, hT, hd, hP⟩ := hV G.genus G rfl hGk hGD hGA B
      exact ⟨T, hT, hd, fun J hJ => (hP J hJ).map fun e =>
        e.trans (e₀.symm.trans (LinearEquiv.funUnique (Fin 0 → Bool) (ZMod 2) (ZMod 2)).symm)⟩
    · exact ⟨1, D₁, MOV.areJoined_refl hS.isAdmissible, hS.isNiceDiagram, fun B =>
        holdsForGenericPath_homology_spherePair hS B (hcount D₁ B hS.isNiceDiagram)⟩
  obtain ⟨B⟩ := Diag.nonempty_analyticData G
  obtain ⟨T, hT, hd, hP⟩ := holdsForGenericPath_of_tower (towerCount I hcount) hF hjG hGn B
    (hB B) (LinearEquiv.refl (ZMod 2) _) (areEquivalentForAllData_of_joined I hj) A
  refine ⟨T, hT, hd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := hP J hJ
  have : Nontrivial
      (((Fin n → Bool) → ZMod 2) ⊗[ZMod 2] ((Fin (F.k - D₁.k) → Bool) → ZMod 2)) :=
    Module.nontrivial_of_finrank_pos (R := ZMod 2)
      (by simp [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card])
  exact exists_cycle_of_nontrivial (hatFloerHomology_diagram_eq D J.1 ▸ e.toEquiv.nontrivial)

end IsJoinedToSphereTower

end FloerAnalysis.INV

end
