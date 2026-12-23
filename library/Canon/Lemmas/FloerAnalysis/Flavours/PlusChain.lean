/-
The plus homology along chains of admissible moves, and the total group of a three-manifold.
-/
import Canon.FloerAnalysis.MoveSequence
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# The plus homology of all admissible diagrams of one manifold

Each move between admissible diagrams with one basepoint gives, for any data and generic paths,
isomorphic plus homologies on all generators; so does change of data.  As moves connect these
diagrams, they all have one plus homology, which is then the total group of the manifold.  The
single moves enter as hypotheses.

## Main definitions

* `FloerAnalysis.FlavourLevels.plusHomology D m J`: `HF⁺` on all generators.
* `FloerAnalysis.FlavourLevels.PlusMoveInputs`: invariance under data changes and single moves.

## Main results

* `FloerAnalysis.FlavourLevels.arePlusIsomorphic_of_joined`: invariance along a chain.
* `FloerAnalysis.FlavourLevels.plusHomology_pointed`: the bridge to diagrams with analytic data.
* `FloerAnalysis.FlavourLevels.holdsForGenericPath_plus`: all admissible diagrams of positive
  genus compute one group.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D D' : PointedDiagram}

/-- The paths of almost complex structures of a pointed diagram. -/
abbrev PlusPath (D : PointedDiagram) : Type :=
  ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x

/-- The plus homology on all generators, the multiplicities taken at the basepoint `w m`. -/
def plusHomology (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D) : ModuleCat (ZMod 2)[X] :=
  floerHomology (range ∘ D.lower) (range ∘ D.upper) (D.w m) J .plus univ

/-- For all data and generic paths the two diagrams have isomorphic plus homology. -/
def ArePlusIsomorphic (D D' : PointedDiagram) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D'),
    ∃ (P : PlusPath D → Prop) (P' : PlusPath D' → Prop),
      A.HoldsForGenericPath P ∧ A'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → ∀ (m : Fin D.k) (m' : Fin D'.k),
        Nonempty (plusHomology D m J ≃ₗ[(ZMod 2)[X]] plusHomology D' m' J')

/-- The hypotheses on single moves: change of data and path, and one move. -/
structure PlusMoveInputs : Prop where
  /-- Change of data and of the path. -/
  refl : ∀ D : PointedDiagram, D.k = 1 → D.IsAdmissible → ArePlusIsomorphic D D
  /-- One move. -/
  move : ∀ D D' : PointedDiagram, D.k = 1 → D.IsAdmissible → D'.IsAdmissible →
    PointedDiagram.IsMove D ∅ D' ∅ → D'.k = 1 ∧ ArePlusIsomorphic D D'

/-- Isomorphism of plus homologies for all data is transitive. -/
theorem ArePlusIsomorphic.trans {D'' : PointedDiagram} (hk : 0 < D'.k)
    (hA : Nonempty (AnalyticData D')) (h : ArePlusIsomorphic D D')
    (h' : ArePlusIsomorphic D' D'') : ArePlusIsomorphic D D'' := fun A A'' => by
  obtain ⟨A'⟩ := hA
  obtain ⟨P, P', hP, hP', he⟩ := h A A'
  obtain ⟨Q', Q'', hQ', hQ'', he'⟩ := h' A' A''
  obtain ⟨J', hJ', hJ''⟩ := INV.exists_and A'.toNearlySymmetricData hP' hQ'
  refine ⟨P, Q'', hP, hQ'', fun J J₂ hJ hJ₂ m m'' => ?_⟩
  obtain ⟨e⟩ := he J J' hJ hJ' m ⟨0, hk⟩
  obtain ⟨e'⟩ := he' J' J₂ hJ'' hJ₂ ⟨0, hk⟩ m''
  exact ⟨e.trans e'⟩

/-- **The plus homology along a chain of admissible moves.** -/
theorem arePlusIsomorphic_of_joined (I : PlusMoveInputs) (hk : D.k = 1)
    (h : D.AreJoinedByAdmissibleMoves ∅ D' ∅) : ArePlusIsomorphic D D' := by
  obtain ⟨hA, h⟩ := h
  suffices key : ∀ Q : Σ E : PointedDiagram, Set E.Surface, Relation.ReflTransGen
      (fun P Q : Σ E : PointedDiagram, Set E.Surface =>
        PointedDiagram.IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible) ⟨D, ∅⟩ Q →
      Q.2 = ∅ ∧ Q.1.k = 1 ∧ Q.1.IsAdmissible ∧ ArePlusIsomorphic D Q.1 from (key _ h).2.2.2
  intro Q hQ
  induction hQ with
  | refl => exact ⟨rfl, hk, hA, I.refl D hk hA⟩
  | @tail R Q hR hstep ih =>
    obtain ⟨hm, hQA⟩ := hstep
    obtain ⟨hR0, hRk, hRA, hiso⟩ := ih
    have hQ0 : Q.2 = ∅ :=
      (INV.reflTransGen_filteredStep R hR0 (.single ⟨hm, hQA⟩)).1
    rw [hR0, hQ0] at hm
    obtain ⟨hQk, hiso'⟩ := I.move R.1 Q.1 hRk hRA hQA hm
    exact ⟨hQ0, hQk, hQA, hiso.trans (by omega) (Diag.nonempty_analyticData R.1) hiso'⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The plus homology of a diagram with analytic data is that of its pointed diagram. -/
theorem plusHomology_pointed (E : AnalyticDiagram o) (hd : 0 < E.genus + 1 - 1)
    (J : E.StructurePath) :
    plusHomology (AnalyticBridge.pointed E hd) 0 J = E.homology J .plus univ :=
  rfl

/-- The pointed diagram of an admissible diagram with analytic data is admissible. -/
theorem isAdmissible_pointed (E : AnalyticDiagram o) (hd : 0 < E.genus + 1 - 1)
    (h : E.IsAdmissible) : (AnalyticBridge.pointed E hd).IsAdmissible :=
  (PointedDiagram.isAdmissible_ofComplex_iff E.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩)
    fun _ => rfl).2 (by rwa [range_const])

/-- **All admissible diagrams of positive genus compute one plus group**: given the single moves
and moves connecting the diagrams, a group computed by one is computed by every one. -/
theorem holdsForGenericPath_plus (I : PlusMoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (E E' : AnalyticDiagram o) (hE : E.IsAdmissible) (hE' : E'.IsAdmissible)
    (hd : 0 < E.genus + 1 - 1) (hd' : 0 < E'.genus + 1 - 1) :
    ∃ Q : E.StructurePath → Prop, E.HoldsForGenericPath Q ∧
      ∀ J, Q J → E'.HoldsForGenericPath fun J' =>
        Nonempty (E.homology J .plus univ ≃ₗ[(ZMod 2)[X]] E'.homology J' .plus univ) := by
  have hA := isAdmissible_pointed E hd hE
  have hA' := isAdmissible_pointed E' hd' hE'
  obtain ⟨P, P', hP, hP', he⟩ := arePlusIsomorphic_of_joined I rfl
    (hjoin (AnalyticBridge.pointed E hd) (AnalyticBridge.pointed E' hd') rfl rfl
      ⟨E.lowerBody, E.upperBody, E.inclusion, E.isDiagram⟩
      ⟨E'.lowerBody, E'.upperBody, E'.inclusion, E'.isDiagram⟩ hA hA')
    (AnalyticBridge.data E hd) (AnalyticBridge.data E' hd')
  refine ⟨P, AnalyticBridge.holdsForGenericPath_of_data E hd hP, fun J hJ =>
    AnalyticBridge.holdsForGenericPath_of_data E' hd' ?_⟩
  obtain ⟨G, hG, hdense, hGP⟩ := hP'
  refine ⟨G, hG, hdense, fun J' hJ' => ?_⟩
  have e := he J J'.1 hJ (hGP J' hJ') (0 : Fin 1) (0 : Fin 1)
  rw [plusHomology_pointed E hd J, plusHomology_pointed E' hd' J'.1] at e
  exact e

end FloerAnalysis.FlavourLevels
