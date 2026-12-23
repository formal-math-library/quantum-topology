/-
First lemmas: the cycles of the middle pair of a thin slide.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCycles
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.EndDirections
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceModel
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection

/-!
# The cycles of the middle pair of a thin slide: first lemmas

## Main results

* `FarFloer.Based.exists_systems_hatSigned_eq_zero_thin`: the thin pair.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.NiceModel (Gen IsCoreDomain ofParam ofCoeff genPF)
open FloerAnalysis.Isotopy (isSmoothCircleIsotopy_mono)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam exists_niceModel natCard_generator_thin_le
  hasEndDirections)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based

/-- Next to a realisation, with isomorphic hat groups, finitely many systems contain one of zero
differential at generic paths. -/
theorem exists_systems_hatSigned_eq_zero_of_partners {N P : BasedDiagram} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : NiceRealisation N ι) (A : AnalyticData P)
    (hcard : Nat.card P.Generator ≤ 2 ^ (Fintype.card ι + 2)) (hpart : HasHatPartners P N) :
    ∃ W : Set (Systems A), W.Finite ∧
      A.HoldsForGenericPath fun J => ∃ o ∈ W, hatSigned o J = 0 := by
  classical
  obtain ⟨A₁⟩ := nonempty_analyticData N
  obtain ⟨o⟩ : Nonempty (Systems A₁) := by
    obtain ⟨F, hF⟩ := Orientation.exists_framedTori N.isCurveFamily_lower N.isCurveFamily_upper
      N.transverse (fun k => contMDiff_circle_angle (N.lower_isSmoothEmbedding k))
      fun k => contMDiff_circle_angle (N.upper_isSmoothEmbedding k)
    exact Orientation.nonempty_coherentOrientation hF fun _ hJ => isTamedPath_of_isPath hJ
  obtain ⟨W, hW, hzero⟩ := exists_system_hatSigned_eq_zero R A₁ o
  choose g hgen using fun o₁ : Systems A₁ => hpart A A₁ o₁
  have := hW.to_subtype
  -- one path of the realisation near the complex structure for all the systems
  have hgood := A₁.toNearlySymmetricData.holdsForGenericPath_forall (ι := Option ↥W)
    (P := fun i J₁ => match i with
      | none => HasOrbitSigns A₁ J₁ ∧
          ∀ o₁ : Systems A₁, HasHatPairSums o₁ J₁ ∧ hatSigned o₁ J₁ ∘ₗ hatSigned o₁ J₁ = 0
      | some o₁ => A.HoldsForGenericPath fun J =>
          Nonempty (hatGroup (o₁ : Systems A₁) J₁ ≃+ hatGroup (g o₁) J)) fun i => by
      cases i with
      | none =>
        obtain ⟨U, hU, hd, h⟩ := A₁.toNearlySymmetricData.holdsForGenericPath_forall (ι := Bool)
          (P := fun b J₁ => match b with
            | false => HasOrbitSigns A₁ J₁
            | true => ∀ o₁ : Systems A₁,
              HasHatPairSums o₁ J₁ ∧ hatSigned o₁ J₁ ∘ₗ hatSigned o₁ J₁ = 0) fun b => by
            cases b
            · exact NearlySymmetricData.HoldsForGenericPath.mono
                (holdsForGenericPath_diskSign_eq_one_or A₁) fun J hJ o => hJ _ (fun _ h => h) o
            · exact holdsForGenericPath_hasHatPairSums A₁ R.isAdmissible (hasEndDirections N)
        exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ false, h J hJ true⟩⟩
      | some o₁ => exact hgen o₁
  obtain ⟨O, hO, hcounts⟩ := eventually_iff_exists_mem.1
    (eventually_nhdsWithin_iff.1 (eventually_hasPolygonCounts A₁ R.isNiceDiagram))
  obtain ⟨J₁, hJO, hJp, hJQ⟩ :=
    A₁.toNearlySymmetricData.exists_generic_near_complexStructure hgood hO
  obtain ⟨hsign, hpairs⟩ := hJQ none
  obtain ⟨U, hU, hd, hiso⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
    (P := fun (o₁ : ↥W) J => Nonempty (hatGroup (o₁ : Systems A₁) J₁ ≃+ hatGroup (g o₁) J))
    fun o₁ => hJQ (some o₁)
  refine ⟨g '' W, hW.image g, U, hU, hd, fun J hJ => ?_⟩
  obtain ⟨o₁, ho₁, h0⟩ := hzero J₁ (hcounts _ hJO hJp) hsign (hpairs o).1
    (fun o₁ _ => (hpairs o₁).2) g hcard fun o₁ ho₁ => hiso J hJ ⟨o₁, ho₁⟩
  exact ⟨g o₁, mem_image_of_mem g ho₁, h0⟩

/-- **One class of generators.**  Discs join any two generators of a realisation. -/
theorem NiceRealisation.nonempty_whitneyClass {N : BasedDiagram} {ι : Type*} [Fintype ι]
    (R : NiceRealisation N ι) (x y : N.Generator) :
    Nonempty (WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1) := by
  classical
  obtain ⟨x, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  have : ConnectedSpace N.Surface := N.isOfType.connectedSpace
  have hcore : ∀ g g' : Gen, IsCoreDomain g g' (ofParam g g' 0 0) := by decide +kernel
  obtain ⟨φ, -⟩ := FloerAnalysis.exists_isDomain_of_hasCorners N.isCurveFamily_lower
    N.isCurveFamily_upper N.crosses R.two_le_d
    (fun p hp q hq => R.table.spread_constant _ p hp q hq)
    ((R.hasCorners_spread_iff (ofCoeff (ofParam x.1 y.1 0 0,
      fun l => ((if x.2 l then 1 else 0) - (if y.2 l then 1 else 0), 0))) x y).2
      ⟨hcore x.1 y.1, fun l => add_zero _⟩) (R.generator x).2 (R.generator y).2
  exact ⟨φ⟩

variable {D : BasedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ}

/-- **The circles before a slide and a thin family have zero differential** for some of finitely
many systems at generic paths, with any number of basepoints, when the isotopies of the thin family
off the basepoints to families with one class of generators keep the hat groups. -/
theorem exists_systems_hatSigned_eq_zero_thin_of_joined (P : IsThinParam B ν η)
    (hw : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hthin : IsDiagramFamily D (thinFamily B ν η))
    (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
    (hiso : ∀ (c : Fin D.d → Circle → D.Surface) (hc : IsDiagramFamily D c)
      (hxc : CurveFamily.Crosses B.coreCurve c), (withCircles hcore hc hxc).IsAdmissible →
        IsSmoothCircleIsotopy (range D.w) (thinFamily B ν η) c →
        (∃ x : (withCircles hcore hc hxc).Generator, ∀ y : (withCircles hcore hc hxc).Generator,
          Nonempty (WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ c)) x.1 y.1)) →
          HasHatPartners (withCircles hcore hthin hx) (withCircles hcore hc hxc))
    (A : AnalyticData (withCircles hcore hthin hx)) :
    ∃ W : Set (Systems A), W.Finite ∧
      A.HoldsForGenericPath fun J => ∃ o ∈ W, hatSigned o J = 0 := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨c, hc, hdisj, hiso', hxc, hmodel⟩ := exists_niceModel P
  have hnice : IsDiagramFamily D c := hthin.move (finite_range D.w).isClosed Subset.rfl
    (isSmoothCircleIsotopy_mono hiso' hw) (fun l => (hc l).1) hdisj
  obtain ⟨idx, T, hlow, hup, hquarter⟩ := hmodel (range D.w) hw fun p hp =>
    let ⟨m, hm, _⟩ := hcore.component p hp
    ⟨_, mem_range_self m, hm⟩
  let R : NiceRealisation (withCircles hcore hnice hxc)
      {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} := ⟨idx, T, hlow, hup, hquarter⟩
  refine exists_systems_hatSigned_eq_zero_of_partners R A ?_
    (hiso c hnice hxc R.isAdmissible (isSmoothCircleIsotopy_mono hiso' hw)
      ⟨R.generator (genPF true true, fun _ => true), R.nonempty_whitneyClass _⟩)
  have hd : Fintype.card {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} + 2 = D.d := by
    have := Fintype.card_congr idx
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
    omega
  exact (natCard_generator_thin_le P).trans (Nat.pow_le_pow_right two_pos hd.ge)

/-- **The same** when the isotopies of the thin family off the basepoints keep the hat groups. -/
theorem exists_systems_hatSigned_eq_zero_thin (P : IsThinParam B ν η)
    (hw : range D.w ⊆ K) (hcore : IsDiagramFamily D B.coreCurve)
    (hthin : IsDiagramFamily D (thinFamily B ν η))
    (hx : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
    (hiso : ∀ (c : Fin D.d → Circle → D.Surface) (hc : IsDiagramFamily D c)
      (hxc : CurveFamily.Crosses B.coreCurve c), (withCircles hcore hc hxc).IsAdmissible →
        IsSmoothCircleIsotopy (range D.w) (thinFamily B ν η) c →
          HasHatPartners (withCircles hcore hthin hx) (withCircles hcore hc hxc))
    (A : AnalyticData (withCircles hcore hthin hx)) :
    ∃ W : Set (Systems A), W.Finite ∧
      A.HoldsForGenericPath fun J => ∃ o ∈ W, hatSigned o J = 0 :=
  exists_systems_hatSigned_eq_zero_thin_of_joined P hw hcore hthin hx
    (fun c hc hxc hadm hmove _ => hiso c hc hxc hadm hmove) A

end FarFloer.Based

end
