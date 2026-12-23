/-
Systems of two data of a balanced diagram with one homology.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Signs.Balanced.Extension
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.CappedBridge
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.CappedContinuation
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.FiniteHatOrbit
import Canon.Lemmas.FloerApplications.Sutured.PathIndependence

/-!
# Independence of the path and of the data over the integers

When systems for all tamed paths of a balanced diagram are read in its cappings as weighted
systems, any two data of an admissible diagram have systems with one homology at generic paths:
both are restrictions of one system for all tamed paths, and weighted homology does not depend on
the capped data.  In particular every system has one group at generic paths.

## Main definitions

* `FarFloer.Signs.HasTamedWeights`: systems on all tamed paths read as weighted capped systems.

## Main results

* `FarFloer.Signs.hasPathIndependence_of_tamedWeights`: independence of the path.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A system for all tamed paths of a balanced diagram is read on each capping as a weighted
capped system: where systems of data that fit the capping have its signs, the signs of their
counted discs are weights times the signs of the capped images. -/
def HasTamedWeights (γ : SuturedManifold o) : Prop :=
  ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
    (hs : 0 < D.size), D.IsAdmissible → IsCompact K →
    ∀ õ : CoherentOrientation
      {J | Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
    ∃ (o' : CoherentOrientation {J | Orientation.IsTamedPath (Based.TR.lowerTorus
          (cappedDiagram C hs)) (Based.TR.upperTorus (cappedDiagram C hs)) J}
        (Based.TR.lowerTorus (cappedDiagram C hs)) (Based.TR.upperTorus (cappedDiagram C hs)))
      (r : ∀ x y : (cappedDiagram C hs).Generator,
        WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) →
            ℤˣ),
      (∀ (x y z : (cappedDiagram C hs).Generator) (φ ψ),
        HasRepInImage C hs (x := x) (y := y) φ → HasRepInImage C hs (x := y) (y := z) ψ →
          r x z (juxtapose φ ψ) = r x y φ * r y z ψ) ∧
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        (∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal) →
        (∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
          p ∈ D.outerRegions) →
        (∀ J ∈ T.paths, ∀ (x y : D.Generator)
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)),
          õ.diskSign J φ O = or.diskSign J φ O) →
        HasWeightedSigns C hs or o' r

variable {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- Weighted capped systems give one group to the systems of all data that fit a capping. -/
theorem exists_group_of_tamed (hw : HasTamedWeights γ) (hD : D.IsAdmissible) (hs : 0 < D.size)
    {K : Set D.Surface} (hK : IsCompact K)
    (õ : CoherentOrientation
      {J | Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (T₀ : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
    (hV₀ : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T₀.nearDiagonal) :
    ∃ (G : Type) (_ : AddCommGroup G),
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        (∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal) →
        (∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
          p ∈ D.outerRegions) →
        (∀ J ∈ T.paths, ∀ (x y : D.Generator)
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)),
          õ.diskSign J φ O = or.diskSign J φ O) →
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ G) := by
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨o', r, hmul, hread⟩ := hw D C hs hD hK õ
  obtain ⟨A₀, -, hA₀, -⟩ := exists_cappedData C hK hV₀ hs
  have hp : (2 : ENNReal) < 4 := Orientation.two_lt_four
  have hp' : (4 : ENNReal) ≠ ⊤ := Orientation.four_ne_top
  obtain ⟨L, hL, -, hLr⟩ := A₀.exists_common_path A₀ ((cappedDiagram C hs).IsHatRegular 4)
    fun A'' _ => A''.holdsForGenericPath_isHatRegular hp hp'
  refine ⟨FarFloer.CyclesModBoundaries (weightedDifferential o' r L), inferInstance,
    fun T or hV hout hsign => ?_⟩
  obtain ⟨A, hAp, hA, hgen⟩ := exists_cappedData C hK hV hs
  refine hgen _ _ (A.holdsForGenericPath_isHatRegular (p := 4) hp hp') fun J J₁ he hr₁ => ?_
  have hJr := isHatRegular_congr he hr₁
  obtain ⟨e⟩ := nonempty_homology_equiv_weighted C hs or o' r hK hV hout
    (hread T or hV hout hsign) J fun _ _ =>
      finite_hatOrbit A hp hp' (isAdmissible_cappedDiagram C hs hD) (hAp J) hJr _ _
  obtain ⟨u⟩ := nonempty_cyclesModBoundaries_equiv_capped C hs hA o' r hA₀ hD hp hp'
    (fun _ h => isTamedPath_based A.toNearlySymmetricData h)
    (fun _ h => isTamedPath_based A₀.toNearlySymmetricData h) hmul (hAp J) hL hJr hLr
  exact ⟨e.trans u.toAddEquiv⟩

theorem hasPathIndependence_of_tamedWeights (hw : HasTamedWeights γ) :
    Sutured.HasPathIndependence γ := by
  intro D _ hD T or
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact ⟨ℤ, inferInstance, SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      Sutured.nonempty_homology_equiv_int_of_size_eq_zero hs J or⟩
  obtain ⟨õ, -, h⟩ := exists_tamed_extension hs or
  obtain ⟨K, hK, hV, hout⟩ := D.exists_compact_inner T
  obtain ⟨G, _, hG⟩ := exists_group_of_tamed hw hD hs hK õ T hV
  exact ⟨G, inferInstance, hG T or hV hout h⟩

end FarFloer.Signs

end
