/-
Lemmas only: the thin bigon of a finger counts a unit in the signed hat count of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.HatClasses
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Bigon
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts

/-!
# The bigon of a finger counts a unit on a based diagram

When a polygon of index one without flat domains below avoids the basepoints and a witness, the hat
classes with holomorphic discs between its ends have its domain, and for every path near the complex
structure the signed hat differential has `1` or `-1` there whenever the orbits of index one have
signs.  This applies to the lens between the two crossings born at a tangency, in bands off both
sets.

## Main results

* `FarFloer.Based.eventually_isUnit_hatSigned`: one polygon.
* `FarFloer.Based.exists_hasHatPairUnits`: the lens of a finger.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsCircleWitness)
open FarFloer.Signs (IsGraphLens openGraphLens isUnit_finsum_of_ncard_eq_one)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {Q : Set D.Surface} {x y : D.Generator}
  {φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y}
  {f g : D.Surface → ℤ}

/-- **One polygon counts a unit.**  Near the complex structure the signed hat differential has a
unit from the first to the second end of a polygon of index one that avoids the basepoints and a
witness and has no flat domain below, whenever the orbits of index one have signs. -/
theorem eventually_isUnit_hatSigned (A : AnalyticData D)
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    {x y : ↥(univ : Set D.Generator)}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : SymmetricProductSpace D.Surface D.d) y.1}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hfw : ∀ m, f (D.w m) = 0)
    (hfQ : ∀ q ∈ Q, f q = 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hflat : Cells.HasNoFlatDomainsBelow D f)
    (hpoly : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1.1 y.1.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1.1 y.1.1 f) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasOrbitSigns A K → ∀ o : Systems A, IsUnit (hatSigned o K (Finsupp.single x 1) y) := by
  classical
  filter_upwards [eventually_ncard_eq_one_of_below A hf hfw hμ hflat hpoly,
    self_mem_nhdsWithin] with K hK hKp hsign o
  rw [hatSigned_single_apply]
  unfold CoherentOrientation.signedCount
  refine isUnit_finsum_of_ncard_eq_one
    (fun _ _ _ h h' => eq_of_mem_unparametrizedModuli h h') ?_
    fun ψ hψ O hO => hsign o x.1 y.1 ψ ((hψ.1 1).2 rfl) O hO
  refine (congrArg Set.ncard (Subset.antisymm ?_ ?_)).trans hK
  · refine iUnion₂_subset fun ψ hψ O hO => mem_iUnion₂.2 ⟨ψ, ?_, hO⟩
    obtain ⟨u, hu, -⟩ := id hO
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    have hgw : ∀ m, g (D.w m) = 0 := fun m =>
      ((hg _ (D.w_notMem m) 0).1 ((hψ.2 m 0).2 rfl)).symm
    intro v hv n
    rw [← eq_of_isCircleWitness hwit hf hg (fun m => by rw [hfw m, hgw m]) hfQ
      (fun v hv =>
        GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hKp hu hv ((hg v hv _).2 rfl)) v hv]
    exact hg v hv n
  · exact iUnion₂_subset fun ψ hψ O hO =>
      mem_iUnion₂.2 ⟨ψ, isHatClass_of_isDomain hf hμ hfw hψ, hO⟩

/-- **The lens of a finger counts a unit.**  One of the two crossings starts the bigon: near the
complex structure the signed hat differential has a unit between any two generators that differ
only there, the first at that crossing. -/
theorem exists_hasHatPairUnits {G : ℝ × ℝ → D.Surface} {q h : ℝ → ℝ} {lo a b hi ρ : ℝ}
    (L : IsGraphLens q h lo a b hi ρ) (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hG : IsBand G)
    (hlow : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ → (G (u, v) ∈ circleSet D.lower ↔ v = q u))
    (hupp : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ → (G (u, v) ∈ circleSet D.upper ↔ v = h u))
    (hoff : Disjoint (range D.w ∪ Q) (G '' openGraphLens q h a b)) :
    ∃ p p' : D.Surface, p ≠ p' ∧ ({p, p'} : Set D.Surface) = {G (a, q a), G (b, q b)} ∧
      HasHatPairUnits D p p' := by
  obtain ⟨p, p', hne, hpair, -, hflat, hclass⟩ := L.exists_bigon_based hG hlow hupp
  refine ⟨p, p', hne, hpair, fun A => ?_⟩
  have := D.finite_generator
  have hev : ∀ x y : ↥(univ : Set D.Generator), ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasOrbitSigns A K → ∀ o : Systems A,
        (∃ R, SymmetricProductSpace.points x.1.1 = p ::ₘ R ∧
          SymmetricProductSpace.points y.1.1 = p' ::ₘ R) →
        IsUnit (hatSigned o K (Finsupp.single x 1) y) := fun x y => by
    by_cases hR : ∃ R, SymmetricProductSpace.points x.1.1 = p ::ₘ R ∧
        SymmetricProductSpace.points y.1.1 = p' ::ₘ R
    · obtain ⟨R, hx, hy⟩ := hR
      obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := hclass x.1 y.1 R hx hy
      filter_upwards [eventually_isUnit_hatSigned A hwit hψ
        (fun m => indicator_of_notMem (disjoint_left.1 hoff (Or.inl ⟨m, rfl⟩)) _)
        (fun q hq => indicator_of_notMem (disjoint_left.1 hoff (Or.inr hq)) _)
        hμ hflat (Or.inl hpoly)] with K hK hsign o _ using hK hsign o
    · exact Eventually.of_forall fun K _ _ h' => absurd h' hR
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (hev x)] with K hK hsign o x y R hx hy
  exact hK x y hsign o ⟨R, hx, hy⟩

end FarFloer.Based

end
