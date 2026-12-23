import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent

/-!
# The ring of the point of a semifree algebra

Zariski opens of a prestack are measured on `π₀` of the algebras of points, while quasi-coherent
sheaves are read on semifree algebras.  The point of a semifree algebra `R` has ring `H₀(R)`, and
along the edge of a map of semifree algebras the map of rings is the one induced on `H₀`.

## Main results

* `DerivedGeometry.zeroHomologyPointRing R`: the identification of the rings.
* `DerivedGeometry.edgeMap_zeroHomologyPointRing`: it is natural.
* `DerivedGeometry.exists_primeMap`, `DerivedGeometry.seenPrimes_subset_of_comp`: the primes seen.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A composite sees only primes seen by its first edge. -/
theorem seenPrimes_subset_of_comp {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {x y z : B _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge y z} {d : SSet.Edge x z}
    (c : SSet.Edge.CompStruct e e' d) : seenPrimes π d ⊆ seenPrimes π e := by
  rintro _ ⟨r, rfl⟩
  refine ⟨PrimeSpectrum.comap (edgeMap π e').hom.toRingHom r, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun g : pointRing π (𝟙 B) x ⟶ pointRing π (𝟙 B) z =>
    PrimeSpectrum.comap g.hom.toRingHom r) (nerve.homEquiv_comp (c.map (𝟙 B ≫ π)))

/-- The primes seen along an edge followed by an invertible one are those seen along it. -/
theorem range_comap_pointMap_subset {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (q : X ⟶ B) {x y z : X _⦋0⦌} {f : SSet.Edge x y} {j : SSet.Edge y z} {h : SSet.Edge x z}
    (s : SSet.Edge.CompStruct f j h) (hj : IsInvertibleEdge j) :
    Set.range (PrimeSpectrum.comap (pointMap π q f).hom.toRingHom) ⊆
      Set.range (PrimeSpectrum.comap (pointMap π q h).hom.toRingHom) := by
  obtain ⟨g, -, ⟨t⟩, -⟩ := hj
  rintro _ ⟨p, rfl⟩
  refine ⟨PrimeSpectrum.comap (pointMap π q g).hom.toRingHom p, ?_⟩
  have h₁ : pointMap π q f ≫ pointMap π q j = pointMap π q h :=
    nerve.homEquiv_comp (s.map (q ≫ π))
  have h₂ : pointMap π q j ≫ pointMap π q g = 𝟙 _ := by
    refine (nerve.homEquiv_comp (t.map (q ≫ π))).trans ?_
    rw [SSet.Edge.map_id]
    exact nerve.homEquiv_id _
  rw [← PrimeSpectrum.comap_comp_apply, ← h₁]
  refine congrArg (fun φ => PrimeSpectrum.comap φ p) ?_
  show (pointMap π q f ≫ pointMap π q j ≫ pointMap π q g).hom.toRingHom = _
  rw [h₂, Category.comp_id]

variable [Algebra ℚ k]
variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

variable (R) in
/-- The ring of the point of a semifree algebra is its homology in degree zero. -/
def zeroHomologyPointRing :
    R.1.zeroHomology ≃ₐ[k] pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k))
      ((toAnimated k).app (op ⦋0⦌) (algebraVertex R)) :=
  zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)

/-- The identification of the rings of points is natural in the semifree algebra. -/
theorem edgeMap_zeroHomologyPointRing (r : R.1.zeroHomology) :
    (edgeMap (animatedAlgebras.piZero k) ((algebraEdge φ).map (toAnimated k))).hom
        (zeroHomologyPointRing R r) =
      zeroHomologyPointRing S (CommDGAlgCat.zeroHomologyMap φ r) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h := piZeroChain_map_piZeroClass (algebraEdge φ).edge
    (i := (0 : Fin 2)) (j := 1) (Fin.zero_le 1) a
  rw [simplexMap_algebraEdge φ] at h
  exact h

/-- The primes of the point of a semifree algebra seen along the edge of a map are the primes in
the image of its map on `H₀`. -/
theorem exists_primeMap {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {s : (animatedAlgebras k) _⦋0⦌} (hs : s = (toAnimated k).app _ (algebraVertex R)) :
    ∃ m : PrimeSpectrum R.1.zeroHomology →
        PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
        (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge s t),
        e.edge = ((algebraEdge φ).map (toAnimated k)).edge → ∀ p,
          m p ∈ seenPrimes (animatedAlgebras.piZero k) e →
            p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap φ).toRingHom) := by
  subst hs
  let θ := zeroHomologyPointRing R
  refine ⟨PrimeSpectrum.comap θ.symm.toAlgHom.toRingHom, fun S φ t e he p hp => ?_⟩
  rw [seenPrimes_congr _ e _ he] at hp
  obtain ⟨q, hq⟩ := hp
  refine ⟨PrimeSpectrum.comap (zeroHomologyPointRing S).toAlgHom.toRingHom q,
    PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
  show (zeroHomologyPointRing S) (CommDGAlgCat.zeroHomologyMap φ x) ∈ q.asIdeal ↔ x ∈ p.asIdeal
  have h : θ x ∈ (PrimeSpectrum.comap (edgeMap (animatedAlgebras.piZero k)
      ((algebraEdge φ).map (toAnimated k))).hom.toRingHom q).asIdeal ↔ x ∈ p.asIdeal := by
    rw [hq]
    show θ.symm (θ x) ∈ p.asIdeal ↔ _
    rw [θ.symm_apply_apply]
  rw [← edgeMap_zeroHomologyPointRing φ x]
  exact h

end DerivedGeometry

end
