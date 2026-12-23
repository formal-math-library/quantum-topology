/-
The continuation map over the integers of a capped balanced diagram.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataChange
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedContinuation
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs

/-!
# Weighted signed complexes of a capped balanced diagram

On a capped balanced diagram with data that are the complex structure at the tuples with a point
outside the image of the diagram, the discs and the solutions of continuation equations in classes
that avoid the basepoint stay in the image.  So weights of the classes that are multiplicative on
those with a representative in the image give one weighted signed homology for all paths regular
for the hat complex, of one or of two such data.

## Main results

* `FarFloer.Signs.hasRepInImage_hatOrbit`, `FarFloer.Signs.hasRepInImage_hatMember`: the classes
  of the discs and of the solutions.
* `FarFloer.Signs.nonempty_cyclesModBoundaries_equiv_capped`: independence of path and data.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FloerAnalysis.Continuation (discs)
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K) (hs : 0 < D.size)

/-- The class has a representative in the image of the diagram. -/
abbrev HasRepInImage {x y : (cappedDiagram C hs).Generator}
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size)) :
    Prop :=
  ∃ u : {u // IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) u},
    Quot.mk _ u = φ ∧ ∀ z, u.1 z ∈ (Stab.mapPoints D.size C.map).target

variable {A A' : Based.AnalyticData (cappedDiagram C hs)}
  (hA : ∀ s, (∃ a ∈ points s, a ∉ C.map.target) → s ∈ A.nearDiagonal)

omit [Nonempty D.Surface] in
include hA in
/-- A disc for a field that is the complex structure on the open set of the data, in a class with
multiplicity zero at the basepoint, stays in the image. -/
theorem forall_mem_target_of_field
    {F : ℂ → ∀ s : SymmetricProductSpace C.Closed D.size,
      TangentSpace 𝓘(ℝ, Fin D.size → ℂ) s →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) s}
    (hF : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ s ∈ A.nearDiagonal, ∀ v : Fin D.size → ℂ,
      F ζ s v = Complex.I • v)
    {x y : SymmetricProductSpace C.Closed D.size}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hu : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.size → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ ζ ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.size → ℂ) (diskExtension u) ζ Complex.I =
        F ζ (diskExtension u ζ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.size → ℂ) (diskExtension u) ζ (1 : ℂ)))
    (hfree : IsWFree (range ∘ C.lower) (range ∘ C.upper) ![C.base]
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x y))
    (z : closedBall (0 : ℂ) 1) : u z ∈ (Stab.mapPoints D.size C.map).target := by
  intro p hp
  by_contra hpt
  have hla := fun k => (isCompact_range (C.isCurveFamily_lower'.continuous k)).isClosed
  have hua := fun k => (isCompact_range (C.isCurveFamily_upper'.continuous k)).isClosed
  have hsub : C.map.targetᶜ ⊆ (⋃ j, (range ∘ C.lower) j ∪ (range ∘ C.upper) j)ᶜ := by
    refine fun q hq hqU => hq ?_
    simp only [mem_iUnion, mem_union] at hqU
    obtain ⟨k, ⟨s, rfl⟩ | ⟨s, rfl⟩⟩ := hqU
    · exact C.map.map_source (C.lower_mem_source k (mem_range_self s))
    · exact C.map.map_source (C.upper_mem_source k (mem_range_self s))
  have hcomp : p ∈ connectedComponentIn
      (⋃ j, (range ∘ C.lower) j ∪ (range ∘ C.upper) j)ᶜ C.base :=
    C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn
      (show C.base ∈ C.map.targetᶜ from C.base_notMem) hsub hpt
  obtain ⟨v, hv, he, hn⟩ := CLS.hasClassMultiplicity_of_mem_connectedComponentIn hla hua
    (hsub C.base_notMem) hcomp ((hfree 0 0).2 rfl)
  have hoff := connectedComponentIn_subset _ _ hcomp
  simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hoff
  obtain ⟨J₀, ⟨-, -, hVo, -⟩, -⟩ := A.exists_isNearlySymmetric
  refine (Polygon.nonneg_of_homotopicWith (J := F) hVo
    (fun s hs' => hA s ⟨p, Stab.mem_image_mk_iff.1 hs', hpt⟩) hF hsm (fun ζ hζ _ => heq ζ hζ) ?_
    ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 he) hn).2 rfl z
      (Stab.mem_image_mk_iff.2 hp)
  rintro f hf w hw hmem
  rcases le_total 0 (w : ℂ).re with hre | hre
  · exact Stab.notMem_points_of_mem_torus (fun k => (hoff k).1) (hf.2.2.1 w hw hre)
      (Stab.mem_image_mk_iff.1 hmem)
  · exact Stab.notMem_points_of_mem_torus (fun k => (hoff k).2) (hf.2.2.2 w hw hre)
      (Stab.mem_image_mk_iff.1 hmem)

omit [Nonempty D.Surface] in
include hA in
/-- **The classes of the discs** that avoid the basepoint have a representative in the image. -/
theorem hasRepInImage_hatOrbit
    {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hJ : A.IsPath J) {x y : (cappedDiagram C hs).Generator}
    (t : HatOrbit (D := cappedDiagram C hs) J x y) : HasRepInImage C hs t.1.1 := by
  obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
  dsimp only
  obtain ⟨u, ⟨-, hW, rfl, hol⟩, -⟩ := hO
  exact ⟨⟨u, hW⟩, rfl, forall_mem_target_of_field C hs hA (F := fun ζ => J (stripCoordinate ζ))
    (fun ζ hζ => hJ.2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ)) hW hol.1 hol.2 hφ.1⟩

omit [Nonempty D.Surface] in
include hA in
/-- **The classes of the solutions** that avoid the basepoint have a representative in the
image. -/
theorem hasRepInImage_hatMember
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hL : ∀ t, A.IsPath (L t)) {x y : (cappedDiagram C hs).Generator}
    (t : HatMember (D := cappedDiagram C hs) L x y) : HasRepInImage C hs t.1.1 := by
  obtain ⟨⟨φ, hφ⟩, u, hu⟩ := t
  dsimp only
  obtain ⟨-, hW, rfl, hsm, heq⟩ := hu
  exact ⟨⟨u, hW⟩, rfl, forall_mem_target_of_field C hs hA
    (F := fun ζ => L (stripTime ζ) (stripCoordinate ζ))
    (fun ζ hζ => (hL _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ)) hW hsm heq hφ.1⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
  (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
    (Based.TR.upperTorus (cappedDiagram C hs)))
  (r : ∀ x y : (cappedDiagram C hs).Generator,
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) → ℤˣ)

include hA in
/-- **Independence of path and data.**  Weights multiplicative on the classes with a
representative in the image give one weighted homology at all paths regular for the hat
complex of two data as above. -/
theorem nonempty_cyclesModBoundaries_equiv_capped
    (hA' : ∀ s, (∃ a ∈ points s, a ∉ C.map.target) → s ∈ A'.nearDiagonal)
    (hD : D.IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤) (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
    (h𝒥' : ∀ J, A'.IsPath J → J ∈ 𝒥)
    (hmul : ∀ (x y z : (cappedDiagram C hs).Generator) (φ ψ),
      HasRepInImage C hs (x := x) (y := y) φ →
      HasRepInImage C hs (x := y) (y := z) ψ → r x z (juxtapose φ ψ) = r x y φ * r y z ψ)
    {J J' : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size)}
    (hJ : A.IsPath J) (hJ' : A'.IsPath J') (hr : (cappedDiagram C hs).IsHatRegular p J)
    (hr' : (cappedDiagram C hs).IsHatRegular p J') :
    Nonempty (FarFloer.CyclesModBoundaries (weightedDifferential o' r J) ≃ₗ[ℤ]
      FarFloer.CyclesModBoundaries (weightedDifferential o' r J')) := by
  have hB := isAdmissible_cappedDiagram C hs hD
  have key : ∀ B : Based.AnalyticData (cappedDiagram C hs),
      (∀ s, (∃ a ∈ points s, a ∉ C.map.target) → s ∈ B.nearDiagonal) →
      (∀ J, B.IsPath J → J ∈ 𝒥) → ∀ J J', B.IsPath J → B.IsPath J' →
      (cappedDiagram C hs).IsHatRegular p J → (cappedDiagram C hs).IsHatRegular p J' →
      Nonempty (FarFloer.CyclesModBoundaries (weightedDifferential o' r J) ≃ₗ[ℤ]
        FarFloer.CyclesModBoundaries (weightedDifferential o' r J')) :=
    fun B hB' hBm J J' h h' hr hr' =>
      nonempty_cyclesModBoundaries_equiv_of_isHatRegular (D := cappedDiagram C hs) (A := B)
        (P := fun x y φ => HasRepInImage C hs (x := x) (y := y) φ) hB hp hp' hBm o' r hmul
        (fun _ hL _ _ t => hasRepInImage_hatOrbit C hs hB' hL t)
        (fun _ hL _ _ t => hasRepInImage_hatMember C hs hB' hL t) h h' hr hr'
  obtain ⟨L, hL, hL', hLr⟩ := A.exists_common_path A' _
    fun A'' _ => A''.holdsForGenericPath_isHatRegular (p := p) hp hp'
  exact ⟨(key A hA h𝒥 J L hJ hL hr hLr).some.trans (key A' hA' h𝒥' L J' hL' hJ' hLr hr').some⟩

end FarFloer.Signs
