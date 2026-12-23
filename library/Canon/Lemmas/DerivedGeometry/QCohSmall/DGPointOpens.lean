import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.DescendsMarkedFamilies
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Descent of sheaves along open covers, over dg algebras

The opens of a prestack are measured on dg algebras through `π₀` of their animated algebras.
When dg algebras model animated algebras every prime of a dg algebra is seen by a map to one
whose `π₀` is a field.  So if coCartesian sections of the family of modules descend along the
cover of every dg algebra by finitely many basic opens, they descend along every family of opens
of a left fibration over dg algebras that contains the points with values in fields.

## Main results

* `DerivedGeometry.exists_dgAlgebra_edge_field`
* `DerivedGeometry.IsZariskiOpen.dgPoints`
* `DerivedGeometry.descends_iUnion_of_isZariskiOpen`
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.LeftLocalization
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace InfinityCat

/-- Along an equivalence every edge out of an image is the image of an edge, followed back by an
invertible edge. -/
theorem IsEquivalence.exists_edge_comp {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) {s : X _⦋0⦌} {t : Y _⦋0⦌}
    (e : SSet.Edge (F.app _ s) t) :
    ∃ (t' : X _⦋0⦌) (c : SSet.Edge t (F.app _ t')) (e' : SSet.Edge s t'),
      IsInvertibleEdge c ∧ Nonempty (SSet.Edge.CompStruct e c (e'.map F)) := by
  obtain ⟨_, _, -⟩ := id hF
  have hG : (SSet.Truncated.mapHomotopyCategory
      ((truncation 2).map F)).IsEquivalence := isEquivalence_hoFunctor_map hF
  obtain ⟨t', ht'⟩ := Truncated.HomotopyCategory.mk_surjective
    ((SSet.Truncated.mapHomotopyCategory ((truncation 2).map F)).objPreimage
      (Truncated.HomotopyCategory.mk t))
  let i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj Y) t ≅
      Truncated.HomotopyCategory.mk (F.app _ t') :=
    ((SSet.Truncated.mapHomotopyCategory ((truncation 2).map F)).objObjPreimageIso _).symm ≪≫
      eqToIso (congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map F)).obj ht'.symm)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨m, hm⟩ := (SSet.Truncated.mapHomotopyCategory ((truncation 2).map F)).map_surjective
    (X := Truncated.HomotopyCategory.mk s) (Y := Truncated.HomotopyCategory.mk t')
    ((show (SSet.Truncated.mapHomotopyCategory ((truncation 2).map F)).obj
        (Truncated.HomotopyCategory.mk s) ⟶ Truncated.HomotopyCategory.mk t from
      Truncated.HomotopyCategory.homMk e.toTruncated) ≫ i.hom)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq m
  refine ⟨t', c, e', ?_, (TwoCells.nonempty_compStruct_iff e c (e'.map F)).2 ?_⟩
  · refine (InfinityCat.isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_isIso_homMk c).2 ?_)
    rw [hc]
    exact i.isIso_hom
  · rw [hc]
    exact hm.symm.trans ((congrArg (SSet.Truncated.mapHomotopyCategory
      ((truncation 2).map F)).map he'.symm).trans (Truncated.mapHomotopyCategory_homMk _ _))

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Being a Zariski open depends only on the map to ordinary algebras. -/
theorem IsZariskiOpen.of_comp_eq {B B' X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {π' : B' ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {p' : X ⟶ B'} (h : p ≫ π = p' ≫ π')
    {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P) : IsZariskiOpen π' p' P := by
  have h₁ : IsZariskiOpen (𝟙 _) (p ≫ π) P := hP
  rw [h] at h₁
  exact h₁

/-- An open of a prestack, on its dg points. -/
theorem IsZariskiOpen.dgPoints {Y : Prestack k} {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) :
    IsZariskiOpen (toAnimated k ≫ animatedAlgebras.piZero k) (Prestack.dgPoints.algebra Y)
      {z | z.1.1 ∈ P} :=
  IsZariskiOpen.of_comp_eq (p := ((Prestack.dgPoints Y).ι ≫ fst _ _) ≫ Y.proj)
    ((congrArg (· ≫ animatedAlgebras.piZero k) (Prestack.isPullback_dgPoints Y).w).trans
      (Category.assoc _ _ _))
    fun z => (hP z.1.1).imp fun _ hW y e => hW y.1.1 (e.map ((Prestack.dgPoints Y).ι ≫ fst _ _))

/-- The map of spectra of a composite of maps of algebras. -/
theorem comap_comp_hom {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (p : PrimeSpectrum C) :
    PrimeSpectrum.comap (f ≫ g).hom.toRingHom p =
      PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap g.hom.toRingHom p) :=
  rfl

/-- An edge whose image factors through another sees only primes seen by that one. -/
theorem seenPrimes_subset_of_compStruct {B B' : SSet.{u + 1}} (T : B' ⟶ B)
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {s t' : B' _⦋0⦌} {t : B _⦋0⦌}
    {e : SSet.Edge (T.app _ s) t} {c : SSet.Edge t (T.app _ t')} {e' : SSet.Edge s t'}
    (σ : SSet.Edge.CompStruct e c (e'.map T)) {U : Set (PrimeSpectrum (pointRing π (𝟙 B) (T.app _ s)))}
    (he : seenPrimes π e ⊆ U) : seenPrimes (T ≫ π) e' ⊆ U := by
  have hcomp : edgeMap π e ≫ edgeMap π c = edgeMap π (e'.map T) :=
    nerve.homEquiv_comp (σ.map π)
  rintro _ ⟨p, rfl⟩
  refine he ⟨PrimeSpectrum.comap (edgeMap π c).hom.toRingHom p, ?_⟩
  exact (comap_comp_hom (edgeMap π e) (edgeMap π c) p).symm.trans
    (congrArg (fun φ : pointRing π (𝟙 B) (T.app _ s) ⟶ pointRing π (𝟙 B) (T.app _ t') =>
      PrimeSpectrum.comap φ.hom.toRingHom p) hcomp)

/-- When dg algebras model animated algebras, every prime of `π₀` of a dg algebra is the one seen
by a map to a field. -/
theorem exists_dgAlgebra_edge_field (hT : InfinityCat.IsEquivalence (toAnimated k))
    (s : (DGAlgebra k) _⦋0⦌)
    (q : PrimeSpectrum (pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 (DGAlgebra k)) s)) :
    ∃ (t : (DGAlgebra k) _⦋0⦌) (e : SSet.Edge s t),
      IsField (pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 (DGAlgebra k)) t) ∧
        seenPrimes (toAnimated k ≫ animatedAlgebras.piZero k) e ⊆ {q} := by
  have := animatedAlgebras.quasicategory k
  have := hT.1
  obtain ⟨t, e, ht, he⟩ := exists_edge_field ((toAnimated k).app _ s) q
  obtain ⟨t', c, e', hinv, ⟨σ⟩⟩ := hT.exists_edge_comp e
  have hiso : IsIso (nerve.homEquiv (c.map (animatedAlgebras.piZero k))) := by
    exact (isInvertibleEdge_iff_isIso_homEquiv _).1 (hinv.map _)
  refine ⟨t', e', ?_, ?_⟩
  · exact (CommAlgCat.algEquivOfIso
      (asIso (nerve.homEquiv (c.map (animatedAlgebras.piZero k))))).symm.toRingEquiv.toMulEquiv.isField
        ht
  · exact seenPrimes_subset_of_compStruct (toAnimated k) (animatedAlgebras.piZero k) σ he

variable [Algebra ℚ k]

/-- **Descent along open covers from descent along basic covers.**  If coCartesian sections of
the family of modules descend along finite covers of dg algebras by basic opens, they descend
along every family of opens containing the points with values in fields. -/
theorem descends_iUnion_of_isZariskiOpen (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ) (f : Fin n →
        pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 (DGAlgebra k)) s),
      Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k)
        (sliceEnd s ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
        (InfinityCat.fullSubcomplex (slice s)
          (unitArrows (toAnimated k ≫ animatedAlgebras.piZero k) f)).ι)
    {X : SSet.{u + 1}} {p : X ⟶ DGAlgebra k} (hp : SSet.leftFibrations p) {ι : Type v}
    (P : ι → Set (X _⦋0⦌))
    (hP : ∀ i, IsZariskiOpen (toAnimated k ≫ animatedAlgebras.piZero k) p (P i))
    (hcov : ∀ x, IsField (pointRing (toAnimated k ≫ animatedAlgebras.piZero k) p x) → ∃ i, x ∈ P i) :
    Descends (moduleFamilyProj k) (p ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex X (⋃ i, P i)).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine MarkedPair.descends_of_restricts_markedFamilies hq fun T => ?_
  exact restricts_iUnion_of_isZariskiOpen _ (leftFibrations_markedFamiliesProj hq _ T)
    (fun s n f hf => (hdesc s n f hf).restricts_markedFamilies hq T)
    (exists_dgAlgebra_edge_field hT) hp P hP hcov

end DerivedGeometry

end
