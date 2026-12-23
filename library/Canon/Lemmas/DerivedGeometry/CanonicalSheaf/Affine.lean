import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.CanonicalModule.Etale
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Etale
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Canonical sheaves on affine schemes

An affine open inside a larger one is étale on `H₀`, so both the homology of a sheaf and the top
forms change by base change.  On a prestack with an initial dg point whose ring has finite
projective differentials a sheaf is therefore canonical when its value there is.

## Main results

* `DerivedGeometry.Prestack.hasCanonicalHomology_iff_of_isStronglyInitial`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open SSet.Truncated (HomotopyCategory)

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
  {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hyP : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
  (hy : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyP⟩)
  {hzQ : z ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
  (hz : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨z, hzQ⟩)

include hP hQ hy hz

/-- The ring of the homology of a sheaf changes by an étale map. -/
theorem etale_restrictHomology (e : SSet.Edge y z) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (restrictHomology F n e).ring.hom.toRingHom.Etale := by
  obtain ⟨f, hf, -, halg⟩ := exists_sheafHomology_map_eq e F n
  have key : ∀ m : sheafHomologyAt F n y ⟶ sheafHomologyAt F n z,
      m = SemifreePair.ringHomologyMapIn n f → m.ring.hom.toRingHom.Etale := by
    rintro _ rfl
    exact etale_zeroHomologyMap_of_edge hP hQ hy hz e halg
  exact key _ hf

omit hP hQ hy hz

variable {y₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy₀ : IsStronglyInitial y₀)
  {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {d : ℕ} {n : ℤ}

include hy₀

/-- Restrictions from an initial point compose. -/
theorem restrictHomology_comp {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y₀ y)
    (e' : SSet.Edge y₀ y') (c : SSet.Edge y y') :
    restrictHomology F n e ≫ restrictHomology F n c = restrictHomology F n e' := by
  obtain ⟨t⟩ := hy₀.nonempty_compStruct e c e'
  refine ((sheafHomologyIn n Y).map_comp _ _).symm.trans (congrArg _ ?_)
  exact Prod.ext (HomotopyCategory.homMk_comp_homMk t.toTruncated) (Category.comp_id _)

/-- **Canonical sheaves on an affine scheme with projective differentials**: only the homology of
the global value matters. -/
theorem hasCanonicalHomology_iff_of_isStronglyInitial (h₀ : IsAffineOpenPoint Y y₀.1.1)
    [Module.Finite (sheafHomologyAt F n y₀).ring Ω[(sheafHomologyAt F n y₀).ring⁄k]]
    [Module.Projective (sheafHomologyAt F n y₀).ring Ω[(sheafHomologyAt F n y₀).ring⁄k]] :
    HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint Y y.1.1} d n ↔
      (∀ m ≠ n, Subsingleton (sheafHomologyAt F m y₀).module) ∧
        Nonempty ((sheafHomologyAt F n y₀).module ≃ₗ[(sheafHomologyAt F n y₀).ring]
          canonicalModule k (sheafHomologyAt F n y₀).ring d) := by
  refine hasCanonicalHomology_iff.trans ⟨fun ⟨hvan, θ, _⟩ => ⟨hvan y₀ h₀, ⟨θ y₀ h₀⟩⟩, ?_⟩
  rintro ⟨hvan, ⟨θ₀⟩⟩
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let e : ∀ y, SSet.Edge y₀ y := fun y => (hy₀.nonempty_edge y).some
  have hun : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Set.univ :=
    fun _ => ⟨⊤, fun _ _ => iff_of_true trivial (Set.subset_univ _)⟩
  -- the values of the sheaf and the forms change by base change
  have hbc : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint Y y.1.1 →
      (∀ m, (restrictHomology F m (e y)).ring.hom.toRingHom.IsBaseChangeMap
        (restrictHomology F m (e y)).map) ∧
      (restrictHomology F n (e y)).ring.hom.toRingHom.IsBaseChangeMap
        (canonicalModuleMap (restrictHomology F n (e y)).ring.hom d).toAddMonoidHom := by
    rintro y ⟨P, hP, hyP, hinit⟩
    obtain ⟨hy, hyi⟩ := isStronglyInitial_dgPoints_of_open hT hP hyP hinit
    refine ⟨fun m => isBaseChangeMap_sheafHomology_map hun hP (isStronglyInitial_univ hy₀) hyi (e y)
      F m, ?_⟩
    have := etale_restrictHomology hun hP (isStronglyInitial_univ hy₀) hyi (e y) F n
    exact isBaseChangeMap_canonicalModuleMap _ (RingHom.Etale.toAlgebra this).formallyEtale d
  have hθ : ∀ y (hy : IsAffineOpenPoint Y y.1.1), ∃ θ : (sheafHomologyAt F n y).module
      ≃ₗ[(sheafHomologyAt F n y).ring] canonicalModule k (sheafHomologyAt F n y).ring d,
      ∀ x, θ ((restrictHomology F n (e y)).map x) =
        canonicalModuleMap (restrictHomology F n (e y)).ring.hom d (θ₀ x) := fun y hy =>
    ((hbc y hy).1 n).exists_linearEquiv (u' := (canonicalModuleMap
        (restrictHomology F n (e y)).ring.hom d).toAddMonoidHom.comp θ₀.toLinearMap.toAddMonoidHom)
      ((hbc y hy).2.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl)
        θ₀.symm.toAddEquiv (AddEquiv.refl _) (fun r x => θ₀.symm.map_smul r x) (fun _ _ => rfl)
        fun x => congrArg (canonicalModuleMap (restrictHomology F n (e y)).ring.hom d)
          (θ₀.apply_symm_apply x))
  choose θ hθ using hθ
  refine ⟨fun y hy m hm => ?_, θ, fun y y' hy hy' c x => ?_⟩
  · have := hvan m hm
    have h := ((hbc y hy).1 m).hom_ext (w₁ := LinearMap.id) (w₂ := 0) fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
    exact subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun h x
  · let := Module.compHom (canonicalModule k (sheafHomologyAt F n y').ring d)
      (restrictHomology F n c).ring.hom.toRingHom
    let w₁ : (sheafHomologyAt F n y).module →ₗ[(sheafHomologyAt F n y).ring]
        canonicalModule k (sheafHomologyAt F n y').ring d :=
      { toFun := fun x => θ y' hy' ((restrictHomology F n c).map x)
        map_add' := fun x x' => by rw [map_add, map_add]
        map_smul' := fun r x => by rw [(restrictHomology F n c).map_smul, map_smul]; rfl }
    let w₂ : (sheafHomologyAt F n y).module →ₗ[(sheafHomologyAt F n y).ring]
        canonicalModule k (sheafHomologyAt F n y').ring d :=
      { toFun := fun x => canonicalModuleMap (restrictHomology F n c).ring.hom d (θ y hy x)
        map_add' := fun x x' => by rw [map_add, map_add]
        map_smul' := fun r x => by rw [map_smul, LinearMap.map_smulₛₗ]; rfl }
    refine LinearMap.congr_fun (((hbc y hy).1 n).hom_ext (w₁ := w₁) (w₂ := w₂) fun x => ?_) x
    have hcomp := restrictHomology_comp (F := F) (n := n) hy₀ (e y) (e y') c
    show θ y' hy' ((restrictHomology F n (e y) ≫ restrictHomology F n c).map x) =
      canonicalModuleMap (restrictHomology F n c).ring.hom d
        (θ y hy ((restrictHomology F n (e y)).map x))
    rw [hcomp, hθ, hθ, ← hcomp]
    exact canonicalModuleMap_comp (restrictHomology F n (e y)).ring.hom
      (restrictHomology F n c).ring.hom (θ₀ x)

end DerivedGeometry.Prestack

end
