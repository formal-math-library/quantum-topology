import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoherentBaseChange
import Canon.Lemmas.DerivedGeometry.SingularSupport.FlatLocality
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothCodifferential
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange

/-!
# Coherence with prescribed singular support along smooth maps

Let `f : A ⟶ B` be a flat map, smooth on `H₀`, of quasi-smooth semifree algebras of finite type.
Coherent modules with singular support in a conic locus go to such modules for the pullback
locus, and a module is one when its base changes along finitely many such maps that together see
every prime of `H₀` are.

## Main results

* `DerivedGeometry.isCoherent_and_mapSupport_baseChange`: ascent.
* `DerivedGeometry.isCoherent_and_mapSupport_of_baseChange`: descent.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section

variable {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] [Fact (IsSemifree B)]
  [IsNoetherianRing A.zeroHomology] {f : A ⟶ B} (hflat : IsFlatMap f)
  (hfin : ∀ m, (DGModule.self A.obj).HasFiniteHomology m) {M : SemifreeModule A.obj}
  (hM : M.toDGModule.IsCoherent)
include hflat hfin hM

/-- Base change of endomorphisms of a coherent module along a flat map is bijective after
tensoring. -/
theorem isSemilinearBaseChange_endHomology (n : ℤ) :
    (SemifreeModule.baseChangeHomHomology f M M n).IsSemilinearBaseChange := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree A)
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree B)
  obtain ⟨⟨a, b, hab⟩, hfinM⟩ := hM
  exact SemifreeModule.isSemilinearBaseChange_homHomology_of_coherent (a := a) (b := b) hflat
    (fun e he => (Submodule.eq_bot_iff _).2 fun z hz => GA.eq_zero_of_neg he hz)
    (fun e he => (Submodule.eq_bot_iff _).2 fun z hz => GB.eq_zero_of_neg he hz)
    (fun m hm => hab m (Or.inr hm)) hfin (fun m hm => hab m (Or.inl hm)) hfinM n

/-- **Ascent.** Base change along a flat map with bijective codifferential carries coherent modules
with singular support in a locus to such modules for the corresponding locus. -/
theorem isCoherent_and_mapSupport_baseChange (h : Function.Bijective (tangentClassMap f))
    {N : Set (PrimeSpectrum (SingularityRing A))} {N' : Set (PrimeSpectrum (SingularityRing B))}
    (hN : ∀ q p, LiesOver f q p → (q ∈ N' ↔ p ∈ N)) (hS : mapSupport M ⊆ N) :
    (M.baseChange f.hom).toDGModule.IsCoherent ∧ mapSupport (M.baseChange f.hom) ⊆ N' :=
  ⟨SemifreeModule.isCoherent_baseChange hflat hM,
    mapSupport_baseChange_subset hM h (isSemilinearBaseChange_endHomology hflat hfin hM) hN hS⟩

end

/-- **Descent.** A module is coherent with singular support in a locus when its base changes
along finitely many smooth maps that together see every prime of `H₀` are so for the pullbacks. -/
theorem isCoherent_and_mapSupport_of_baseChange [Algebra ℚ k] [IsNoetherianRing k]
    {A : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] (hA : IsSemifree A)
    [Algebra.FiniteType k A.zeroHomology] (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩)
    (hfin : ∀ m, (DGModule.self A.obj).HasFiniteHomology m) {ι : Type*} [Finite ι]
    {S : ι → CommDGAlgCat.{u} k} [∀ i, Fact (IsSemifree (S i))]
    [∀ i, Algebra.FiniteType k (S i).zeroHomology] (hS : ∀ i, IsSemifree (S i))
    (hqS : ∀ i, IsQuasiSmoothAlgebra ⟨S i, hS i⟩) (ψ : ∀ i, A ⟶ S i) (hflat : ∀ i, IsFlatMap (ψ i))
    (hs : ∀ i, (zeroHomologyMap (ψ i)).toRingHom.Smooth)
    (hsurj : ∀ P : PrimeSpectrum A.zeroHomology,
      ∃ i, P ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (ψ i)).toRingHom))
    {N : Set (PrimeSpectrum (SingularityRing A))}
    {N' : ∀ i, Set (PrimeSpectrum (SingularityRing (S i)))}
    (hN : ∀ i q p, LiesOver (ψ i) q p → (q ∈ N' i ↔ p ∈ N)) {M : SemifreeModule A.obj}
    (hM : ∀ i, (M.baseChange (ψ i).hom).toDGModule.IsCoherent)
    (hsupp : ∀ i, mapSupport (M.baseChange (ψ i).hom) ⊆ N' i) :
    M.toDGModule.IsCoherent ∧ mapSupport M ⊆ N := by
  have hM₀ := SemifreeModule.isCoherent_of_baseChange ψ hflat hsurj hM
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  exact ⟨hM₀, mapSupport_subset_of_baseChange ψ hM (fun i => (hflat i).flat_zeroHomologyMap)
    (fun i => tangentClassMap_bijective hA (hS i) hqA (hqS i) (hflat i) (hs i))
    (fun i => (exists_isRelatedClass_and_span_eq_top hA (hS i) hqA (hqS i) (hflat i) (hs i)).2)
    (fun i => isSemilinearBaseChange_endHomology (hflat i) hfin hM₀) hsurj hN hsupp⟩

end DerivedGeometry
