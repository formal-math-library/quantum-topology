import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Zariski opens of affine prestacks

The Zariski open subprestacks of a prestack with an initial point are the open subsets of the
spectrum at this point.  Over the rationals the open where a function is invertible is affine, and
its algebra is étale over that of the initial point.

## Main results

* `DerivedGeometry.isZariskiOpen_iff_of_isStronglyInitial`: one open of the spectrum is enough;
* `DerivedGeometry.exists_orderIso_isZariskiOpen`: opens and open subprestacks;
* `DerivedGeometry.exists_isEtale_isLocalisationAt`: localisations are étale;
* `DerivedGeometry.exists_isEtale_basicOpen`: the open where a function is invertible.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat TopologicalSpace InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Initial

variable {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {x₀ : X _⦋0⦌}

variable (π p) in
/-- The edges from an initial point to a given one induce the same map of rings. -/
theorem pointMap_unique_of_isStronglyInitial (h₀ : IsStronglyInitial x₀) {y : X _⦋0⦌}
    (e e' : SSet.Edge x₀ y) : pointMap π p e = pointMap π p e' := by
  have h := pointMap_comp_of_isStronglyInitial π p h₀ e (SSet.Edge.id y) e'
  rwa [pointMap_edge_id, Category.comp_id] at h

/-- In a prestack with an initial point a set of points is a Zariski open subprestack exactly when
an open of the spectrum at this point cuts it out. -/
theorem isZariskiOpen_iff_of_isStronglyInitial (h₀ : IsStronglyInitial x₀) {P : Set (X _⦋0⦌)} :
    IsZariskiOpen π p P ↔ ∃ W : Opens (PrimeSpectrum (pointRing π p x₀)),
      ∀ (y : X _⦋0⦌) (e : SSet.Edge x₀ y), y ∈ P ↔
        Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _) := by
  refine ⟨fun h => h x₀, fun ⟨W, hW⟩ x => ?_⟩
  obtain ⟨a⟩ := h₀.nonempty_edge x
  refine ⟨⟨PrimeSpectrum.comap (pointMap π p a).hom.toRingHom ⁻¹' W,
    W.isOpen.preimage (PrimeSpectrum.continuous_comap _)⟩, fun y e => ?_⟩
  obtain ⟨b⟩ := h₀.nonempty_edge y
  rw [hW y b, ← pointMap_comp_of_isStronglyInitial π p h₀ a e b, Set.range_subset_iff,
    Set.range_subset_iff]
  rfl

/-- **Opens of an affine prestack.** If every prime at the initial point is the only one seen by
some point, the Zariski open subprestacks are the opens of the spectrum there. -/
theorem exists_orderIso_isZariskiOpen (h₀ : IsStronglyInitial x₀)
    (hq : ∀ q : PrimeSpectrum (pointRing π p x₀), ∃ (y : X _⦋0⦌) (e : SSet.Edge x₀ y),
      Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) = {q}) :
    ∃ φ : Opens (PrimeSpectrum (pointRing π p x₀)) ≃o {P : Set (X _⦋0⦌) // IsZariskiOpen π p P},
      ∀ (W : Opens _) (y : X _⦋0⦌) (e : SSet.Edge x₀ y), y ∈ (φ W).1 ↔
        Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _) := by
  let P (W : Opens (PrimeSpectrum (pointRing π p x₀))) : Set (X _⦋0⦌) := {y | ∃ e : SSet.Edge x₀ y,
    Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _)}
  have hP : ∀ W (y : X _⦋0⦌) (e : SSet.Edge x₀ y), y ∈ P W ↔
      Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _) := fun W y e =>
    ⟨fun ⟨e', h⟩ => by rwa [pointMap_unique_of_isStronglyInitial π p h₀ e e'], fun h => ⟨e, h⟩⟩
  let φ : Opens (PrimeSpectrum (pointRing π p x₀)) ↪o {P : Set (X _⦋0⦌) // IsZariskiOpen π p P} :=
    OrderEmbedding.ofMapLEIff
      (fun W => ⟨P W, (isZariskiOpen_iff_of_isStronglyInitial h₀).2 ⟨W, hP W⟩⟩) fun W W' =>
        ⟨fun h q hqW => by
          obtain ⟨y, e, he⟩ := hq q
          have hy := (hP W' y e).1 (h ((hP W y e).2 (he ▸ Set.singleton_subset_iff.2 hqW)))
          exact hy (he ▸ rfl), fun h y ⟨e, he⟩ => ⟨e, he.trans h⟩⟩
  refine ⟨RelIso.ofSurjective φ fun Q => ?_, hP⟩
  obtain ⟨W, hW⟩ := Q.2 x₀
  refine ⟨W, Subtype.ext (Set.ext fun y => ?_)⟩
  obtain ⟨e⟩ := h₀.nonempty_edge y
  exact (hP W y e).trans (hW y e).symm

end Initial

variable [Algebra ℚ k]

/-- **Localisations are étale**: every animated algebra has an étale localisation at every element
of `π₀`. -/
theorem exists_isEtale_isLocalisationAt (s : (animatedAlgebras k) _⦋0⦌)
    (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge s t), animatedAlgebras.IsEtale e.edge ∧
      IsLocalisationAt (animatedAlgebras.piZero k) e r := by
  let A₀ : CommAlgCat.{u} k := pointRing (animatedAlgebras.piZero k) (𝟙 _) s
  let L := CommAlgCat.of k (Localization.Away (M := A₀) r)
  let φ : A₀ →ₐ[k] L := IsScalarTower.toAlgHom k A₀ (Localization.Away (M := A₀) r)
  have hφ : (CommAlgCat.ofHom φ).hom.toRingHom.Etale := by
    change (algebraMap A₀ (Localization.Away (M := A₀) r)).Etale
    rw [RingHom.Etale, toAlgebra_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway r
  obtain ⟨t, e, i, he, hec, hi⟩ := animatedAlgebras.exists_etale_edge
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) s (B₀ := L) (CommAlgCat.ofHom φ) hφ
  let i' : pointRing (animatedAlgebras.piZero k) (𝟙 _) t ≅ L := i
  obtain ⟨hu, huniv⟩ := existsUnique_of_isLocalization_away φ (x := (r : A₀))
    (by
      rw [show φ.toRingHom.toAlgebra =
        (inferInstance : Algebra A₀ (Localization.Away (M := A₀) r)) from toAlgebra_algebraMap]
      infer_instance)
    (A := A₀) (B := pointRing (animatedAlgebras.piZero k) (𝟙 _) t) (𝟙 A₀) i'.inv
    (edgeMap (animatedAlgebras.piZero k) e)
    ((Category.id_comp _).trans ((Iso.eq_comp_inv i).2 hi))
  exact ⟨t, e, he, hec, hu, huniv⟩

variable {Y : Prestack k}

/-- **Basic opens of an affine prestack.** The points at which an element of `π₀` is invertible form
a Zariski open, which is affine and étale over the prestack. -/
theorem exists_isEtale_basicOpen {x₀ : Y.points _⦋0⦌} (h₀ : IsStronglyInitial x₀)
    (r : pointRing (animatedAlgebras.piZero k) Y.proj x₀) :
    ∃ P : Set (Y.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P ∧
      (∀ (y : Y.points _⦋0⦌) (d : SSet.Edge x₀ y), y ∈ P ↔
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom r)) ∧
      ∃ (x : (fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x₀ x.1),
        IsStronglyInitial x ∧ animatedAlgebras.IsEtale (Y.proj.app _ e.edge) := by
  obtain ⟨t, e₀, he₀, hl⟩ := exists_isEtale_isLocalisationAt (Y.proj.app _ x₀) r
  obtain ⟨e₁, hx₁, hpe⟩ := Y.property.exists_lift_edge x₀ e₀.edge e₀.src_eq
  let e : SSet.Edge x₀ (Y.points.δ 0 e₁) := SSet.Edge.mk e₁ hx₁ rfl
  obtain rfl : Y.proj.app _ (Y.points.δ 0 e₁) = t := by
    rw [SSet.δ_naturality_apply Y.proj 0 e₁]
    exact (congrArg _ hpe).trans e₀.tgt_eq
  obtain rfl : e.map Y.proj = e₀ := SSet.Edge.ext hpe
  obtain ⟨hx, hinit⟩ := isStronglyInitial_basicPoints (π := animatedAlgebras.piZero k)
    (P := Set.univ) (fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩)
    (isStronglyInitial_univ h₀) Y.property e hl.isCoCartesian hl.isUnit hl.existsUnique
  have hmem : ∀ (y : Y.points _⦋0⦌) (d : SSet.Edge x₀ y),
      y ∈ basicPoints (animatedAlgebras.piZero k) Y.proj x₀ r ↔
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom r) := fun y d =>
    ⟨fun ⟨d', h⟩ => by rwa [pointMap_unique_of_isStronglyInitial _ _ h₀ d d'], fun h => ⟨d, h⟩⟩
  exact ⟨_, (isZariskiOpen_iff_of_isStronglyInitial h₀).2 ⟨PrimeSpectrum.basicOpen r, fun y d =>
    (hmem y d).trans (range_comap_subset_basicOpen_iff _ r).symm⟩, hmem, ⟨_, hx⟩, e, hinit, he₀⟩

end DerivedGeometry

end
