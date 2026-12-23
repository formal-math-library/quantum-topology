/-
The total plus group of a closed oriented three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPoint

/-!
# The total plus group

Given the single moves, the square of the differential and moves connecting the admissible
diagrams, some module is the total plus group of a closed connected oriented three-manifold,
every admissible diagram with analytic data computes any such module, and so two such modules are
isomorphic.

## Main results

* `FloerAnalysis.FlavourLevels.holdsForGenericPath_totalPlus`: every diagram computes the group.
* `FloerAnalysis.FlavourLevels.holdsForGenericPath_totalPlus_pointed`: so does every pointed one.
* `FloerAnalysis.FlavourLevels.exists_isTotalPlusHomology`: the group exists.
* `FloerAnalysis.FlavourLevels.nonempty_linearEquiv_totalPlus`: it is unique up to isomorphism.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- What one admissible diagram computes for generic paths, every admissible diagram does. -/
theorem holdsForGenericPath_totalPlus (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {V : ModuleCat (ZMod 2)[X]} (hV : IsTotalPlusHomology o V)
    (E : AnalyticDiagram o) (hE : E.IsAdmissible) :
    E.HoldsForGenericPath fun J => Nonempty (E.homology J .plus univ ≃ₗ[(ZMod 2)[X]] V) := by
  obtain ⟨D, hD, hP⟩ := hV
  obtain ⟨Q, Q', hQ, hQ', he⟩ := exists_plus_equiv_all I hsq hjoin D E hD hE
  obtain ⟨J₀, hJ₀, ⟨e₀⟩⟩ := exists_path_and D hQ hP
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := hQ'
  refine ⟨U, hUo, hU, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨e⟩ := he J₀ J.1 hJ₀ (hGP J hJ)
  exact ⟨e.symm.trans e₀⟩

/-- **The total plus group exists.** -/
theorem exists_isTotalPlusHomology (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅) :
    ∃ V : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o V := by
  obtain ⟨E, hE⟩ := Diag.exists_analyticDiagram_isAdmissible o
  obtain ⟨Q, Q', hQ, hQ', he⟩ := exists_plus_equiv_all I hsq hjoin E E hE hE
  obtain ⟨J₀, hJ₀⟩ := exists_path E hQ
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := hQ'
  exact ⟨E.homology J₀ .plus univ, E, hE, U, hUo, hU, G, hG, hGd, fun J hJ =>
    (he J₀ J.1 hJ₀ (hGP J hJ)).map LinearEquiv.symm⟩

/-- **The total plus group is unique up to isomorphism.** -/
theorem nonempty_linearEquiv_totalPlus (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {V W : ModuleCat (ZMod 2)[X]} (hV : IsTotalPlusHomology o V) (hW : IsTotalPlusHomology o W) :
    Nonempty (V ≃ₗ[(ZMod 2)[X]] W) := by
  obtain ⟨E, hE, hP⟩ := hV
  obtain ⟨J, ⟨e⟩, ⟨f⟩⟩ :=
    exists_path_and E hP (holdsForGenericPath_totalPlus I hsq hjoin hW E hE)
  exact ⟨e.symm.trans f⟩

/-- **Every admissible pointed diagram computes the total plus group** for any data and generic
paths. -/
theorem holdsForGenericPath_totalPlus_pointed (I : PlusMoveInputs) (hsq : HasPlusSquareZero)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {V : ModuleCat (ZMod 2)[X]} (hV : IsTotalPlusHomology o V) {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsDiagramOf o) (hA : D.IsAdmissible) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ m, Nonempty (plusHomology D m J ≃ₗ[(ZMod 2)[X]] V) := by
  obtain ⟨E, hE, hP⟩ := hV
  obtain ⟨D₀, hk₀, hA₀, hD₀, hmodel⟩ := exists_pointed_model I hsq E hE
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
  obtain ⟨Q, Q', hQ, hQ', he⟩ := hmodel A₀
  obtain ⟨R, R', hR, hR', hDD⟩ :=
    arePlusIsomorphic_of_joined I hk₀ (hjoin D₀ D hk₀ hk hD₀ hD hA₀ hA) A₀ A
  obtain ⟨J₀, hJ₀, ⟨u⟩⟩ := exists_path_and E hQ hP
  obtain ⟨J₁, hJ₁, hJ₁'⟩ := INV.exists_and A₀.toNearlySymmetricData hQ' hR
  obtain ⟨G, hG, hGd, hGR⟩ := hR'
  refine ⟨G, hG, hGd, fun J hJ m => ?_⟩
  obtain ⟨e⟩ := he J₀ J₁ hJ₀ hJ₁ ⟨0, by omega⟩
  obtain ⟨f⟩ := hDD J₁ J.1 hJ₁' (hGR J hJ) ⟨0, by omega⟩ m
  exact ⟨(f.symm.trans e.symm).trans u⟩

end FloerAnalysis.FlavourLevels
