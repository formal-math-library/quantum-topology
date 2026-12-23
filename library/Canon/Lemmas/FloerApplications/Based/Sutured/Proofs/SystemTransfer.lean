/-
Systems pass between balanced diagrams and their cappings.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemPullback
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemTwist
import Canon.Lemmas.FloerApplications.Signs.PathCongr

/-!
# Transfer of systems

A system of a capped diagram pulls back to one of the balanced diagram with its signs, so at a path
with finitely many counted orbits it has the hat group of the capped one, which depends on the path
for `0 ≤ s ≤ 1` only.  So systems pass between diagrams and their cappings.

## Main results

* `FarFloer.Based.hasSystemTransfer`: the transfer.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **Systems pass between a balanced diagram and its cappings.** -/
theorem hasSystemTransfer (γ : SuturedManifold o) : HasSystemTransfer γ := by
  refine hasSystemTransfer_of_pullback fun D _ K C T h _ hK hV hout hreal A hA o' => ?_
  obtain ⟨or, hw⟩ := exists_system_weighted C hK h hV hout hreal (fun J => hA J) o'
  refine ⟨or, hw, fun J J₁ he hJ₁ hfin => ?_⟩
  have hsign : ∀ (x y : (cappedDiagram C h).Generator)
      (φ : WhitneyClass (TR.lowerTorus (cappedDiagram C h)) (TR.upperTorus (cappedDiagram C h))
        (x : SymmetricProductSpace C.Closed D.size) y)
      (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)),
      o'.diskSign J₁ φ O = o'.diskSign (C.pushPath J.1) φ O := fun x y φ O =>
    Signs.diskSign_congr_path o' he.symm (hA J) hJ₁ O
  have horb : ∀ x y : (cappedDiagram C h).Generator,
      ∀ φ : WhitneyClass (TR.lowerTorus (cappedDiagram C h)) (TR.upperTorus (cappedDiagram C h))
        (x : SymmetricProductSpace C.Closed D.size) y,
      unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J₁ (TR.lowerTorus (cappedDiagram C h))
          (TR.upperTorus (cappedDiagram C h)) (x : SymmetricProductSpace C.Closed D.size) y φ =
        unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J.1)
          (TR.lowerTorus (cappedDiagram C h)) (TR.upperTorus (cappedDiagram C h))
          (x : SymmetricProductSpace C.Closed D.size) y φ :=
    fun _ _ φ => unparametrizedModuli_congr he _ _ _ _ φ
  let E : ∀ x y, Signs.HatOrbit (D := cappedDiagram C h) J₁ x y ≃
      Signs.HatOrbit (D := cappedDiagram C h) (C.pushPath J.1) x y := fun x y =>
    Equiv.sigmaCongrRight fun t => Equiv.setCongr (horb x y t.1)
  obtain ⟨e⟩ := Signs.nonempty_homology_equiv_weighted C h or o' (fun _ _ _ => 1) hK hV hout hw J
    fun x y => have := hfin x y; Finite.of_equiv _ (E x y)
  obtain ⟨g⟩ := nonempty_hatGroup_equiv_weighted o' o' (J := J₁) (fun _ _ _ _ => rfl) hfin
  have heq : Signs.weightedDifferential o' (fun _ _ _ => 1) J₁ =
      Signs.weightedDifferential o' (fun _ _ _ => 1) (C.pushPath J.1) := by
    have hc : ∀ x y : (cappedDiagram C h).Generator,
        Signs.orbitCount o' (fun _ _ _ => 1) J₁ x y =
          Signs.orbitCount o' (fun _ _ _ => 1) (C.pushPath J.1) x y := fun x y =>
      finsum_eq_of_bijective (E x y) (E x y).bijective fun t => by
        rw [hsign x y]
        rfl
    simp only [Signs.weightedDifferential, hc]
  rw [heq] at g
  exact ⟨e.trans g.symm⟩

end FarFloer.Based

end
