/-
Lemmas only: the thin bigon of a finger counts a unit in the blocked differential.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.Bigon
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts

/-!
# The bigon of a finger counts a unit

On a rigid diagram the domain of a class between two generators that meets neither the basepoints
nor the further points is unique.  So when such a domain is a polygon of index one without flat
domains below, the blocked classes between its ends have exactly one orbit for every path near the
complex structure, and the blocked differential has `1` or `-1` there whenever the orbits of index
one have signs.  This applies to the lens between the two crossings born at a tangency.

## Main results

* `FarFloer.Signs.isBlockedClass_iff_isDomain`: blocked classes with the ends of a given one.
* `FarFloer.Signs.eventually_isUnit_blockedDifferential`: one polygon.
* `FarFloer.Signs.IsGraphLens.exists_isUnit_blockedDifferential`: the lens of a finger.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- The orbits of index one of the path `J` have signs for every system of orientations. -/
def HasDiskSigns (A : AnalyticData D)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ,
      o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1

/-- On a rigid diagram the blocked classes between the ends of one are those with its domain. -/
theorem isBlockedClass_iff_isDomain (hR : IsRigid D z) {x y : D.Generator}
    {φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hfw : ∀ m, f (D.w m) = 0)
    (hfz : ∀ p ∈ z, f p = 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    IsBlockedClass D z x y ψ ↔ IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f := by
  constructor
  · rintro ⟨-, hw, hz⟩
    obtain ⟨g, μ, hg, -⟩ := exists_hasClass ψ
    have hgw : ∀ m, g (D.w m) = 0 := fun m =>
      ((hg _ (D.w_notMem m) 0).1 ((hw m 0).2 rfl)).symm
    have hgz : ∀ p ∈ z, g p = 0 := fun p hp =>
      ((hg _ (hR.vanishes.mem_offCurves hp) 0).1 ((hz p hp 0).2 rfl)).symm
    have heq : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g p = f p := fun p hp => by
      have h := hR.eq_zero (g - f)
        (D.isPeriodicDomain_sub hf hg fun m => by rw [hfw, hgw])
        (fun q hq => by rw [Pi.sub_apply, hgz q hq, hfz q hq, sub_zero]) p hp
      rw [Pi.sub_apply] at h
      omega
    intro p hp n
    rw [← heq p hp]
    exact hg p hp n
  · intro hψ
    obtain ⟨ν, hν, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ).1
    have h1 := (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ).2.2 ν f hν hψ
    have h2 := (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).2.2 1 f hμ hf
    have he : (ν : ℚ) = (1 : ℤ) := h1.trans h2.symm
    obtain rfl : ν = 1 := Int.cast_injective he
    refine ⟨fun μ hμ' => (TR.existsUnique_isMaslovIndex ψ).unique hμ' hν, fun i n => ?_,
      fun p hp n => ?_⟩
    · exact (hψ _ (D.w_notMem i) n).trans (by rw [hfw i, eq_comm])
    · exact (hψ _ (hR.vanishes.mem_offCurves hp) n).trans (by rw [hfz p hp, eq_comm])

/-- **One polygon counts a unit.**  Near the complex structure the blocked differential has a unit
from the first to the second end of a polygon of index one that avoids both kinds of points and
has no flat domain below, whenever the orbits of index one have signs. -/
theorem eventually_isUnit_blockedDifferential (A : AnalyticData D) (hR : IsRigid D z)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hfw : ∀ m, f (D.w m) = 0)
    (hfz : ∀ p ∈ z, f p = 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hflat : Cells.HasNoFlatDomainsBelow D f)
    (hpoly : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasDiskSigns A K → ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        IsUnit (blockedDifferential z o K (Finsupp.single x 1) y) := by
  classical
  filter_upwards [SuturedNotTaut.eventually_ncard_eq_one_of_below A hf hfw hμ hflat hpoly]
    with K hK hsign o
  have hiff := fun ψ => isBlockedClass_iff_isDomain (ψ := ψ) hR hf hfw hfz hμ
  rw [blockedDifferential_single_apply]
  unfold CoherentOrientation.signedCount
  refine isUnit_finsum_of_ncard_eq_one (fun _ _ _ h h' => eq_of_mem_unparametrizedModuli h h')
    ?_ fun ψ hψ O hO => ?_
  · simpa only [Set.mem_ofPred_eq, hiff] using hK
  · obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex ψ
    exact hsign o x y ψ (hψ.1 ν hν ▸ hν) O hO

/-- **The lens of a finger counts a unit.**  One of the two crossings starts the bigon: near the
complex structure the blocked differential has a unit between any two generators that differ only
there, the first at that crossing, whenever the orbits of index one have signs. -/
theorem IsGraphLens.exists_isUnit_blockedDifferential {G : ℝ × ℝ → D.Surface} {q f : ℝ → ℝ}
    {lo a b hi ρ : ℝ} (L : IsGraphLens q f lo a b hi ρ) (hR : IsRigid D z) (hG : IsBand G)
    (hlow : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ → (G (u, v) ∈ Manifold3.circleSet D.lower ↔ v = q u))
    (hupp : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ → (G (u, v) ∈ Manifold3.circleSet D.upper ↔ v = f u))
    (hw : ∀ m, D.w m ∉ G '' openGraphLens q f a b)
    (hz : ∀ p ∈ z, p ∉ G '' openGraphLens q f a b) :
    ∃ p p' : D.Surface, p ≠ p' ∧ ({p, p'} : Set D.Surface) = {G (a, q a), G (b, q b)} ∧
      ∀ A : AnalyticData D, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        HasDiskSigns A K → ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)),
          ∀ (x y : D.Generator) (R : Multiset D.Surface),
            SymmetricProductSpace.points x.1 = p ::ₘ R →
            SymmetricProductSpace.points y.1 = p' ::ₘ R →
            IsUnit (blockedDifferential z o K (Finsupp.single x 1) y) := by
  obtain ⟨p, p', hne, hpair, -, hflat, hclass⟩ := L.exists_bigon hG hlow hupp
  refine ⟨p, p', hne, hpair, fun A => ?_⟩
  have := D.finite_generator
  have hev : ∀ x y : D.Generator, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasDiskSigns A K → ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        (∃ R, SymmetricProductSpace.points x.1 = p ::ₘ R ∧
          SymmetricProductSpace.points y.1 = p' ::ₘ R) →
        IsUnit (blockedDifferential z o K (Finsupp.single x 1) y) := fun x y => by
    by_cases h : ∃ R, SymmetricProductSpace.points x.1 = p ::ₘ R ∧
        SymmetricProductSpace.points y.1 = p' ::ₘ R
    · obtain ⟨R, hx, hy⟩ := h
      obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := hclass x y R hx hy
      filter_upwards [eventually_isUnit_blockedDifferential A hR hψ
        (fun m => indicator_of_notMem (hw m) _) (fun q hq => indicator_of_notMem (hz q hq) _)
        hμ hflat (Or.inl hpoly)] with K hK hsign o _ using hK hsign o
    · exact Eventually.of_forall fun K _ _ hR' => absurd hR' h
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (hev x)] with K hK hsign o x y R hx hy
  exact hK x y hsign o ⟨R, hx, hy⟩

end FarFloer.Signs

end
