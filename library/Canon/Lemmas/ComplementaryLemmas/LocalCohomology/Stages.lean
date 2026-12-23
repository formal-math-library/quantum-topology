import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.KoszulGenerator
import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionUnique
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars

/-!
# Direct images to the sheaves with support in a closed subscheme

Restriction of scalars along a map of semifree algebras over a field of characteristic zero
preserves small colimits. If some functions become nilpotent under the map, the values have support
in their zero locus. So the direct image has a right adjoint on the modules with support.

## Main results

* `ComplementaryLemmas.LocalCohomology.preservesSmallColimits_restriction`: restriction of scalars.
* `ComplementaryLemmas.LocalCohomology.isZeroVertex_baseChange_restriction`: its values have support.
* `ComplementaryLemmas.LocalCohomology.exists_isLeftAdjoint_restriction`: the right adjoint.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat InfinityFoundations DerivedGeometry
open CommDGAlgCat FurtherNotions.PerfectModules
open SatakeTheory (StableHomotopy)
open scoped Cardinal

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A restriction of scalars is right adjoint to a functor equivalent to base change. -/
theorem exists_adjunction_restriction {φ : R.1 ⟶ S.1} {G : moduleCategory S ⟶ moduleCategory R}
    (hG : IsRestrictionOfScalars φ G) :
    ∃ (F : moduleCategory R ⟶ moduleCategory S) (G₁ : moduleCategory S ⟶ moduleCategory R)
      (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
      AreNaturallyEquivalent F (moduleCategoryBaseChange φ) ∧ AreNaturallyEquivalent G₁ G ∧
        Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩) (D := ⟨moduleCategory S, hS⟩)
          (InducedCategory.homMk F) (InducedCategory.homMk G₁)) := by
  obtain ⟨F, F₁, G₁, hF, hFm, hF₁, hG₁, hR, hS, adj⟩ := exists_transport_restriction φ
  obtain rfl : F₁ = InfinityCat.underlyingMap F hFm.1 := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι, InfinityCat.underlyingMap_ι, hF₁]
  exact ⟨_, G₁, hR, hS, areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm,
    hG₁.areNaturallyEquivalent hG, adj⟩

/-- On homotopy categories restriction of scalars is right adjoint to base change. -/
theorem nonempty_adjunction_restriction {φ : R.1 ⟶ S.1}
    {G : moduleCategory S ⟶ moduleCategory R} (hG : IsRestrictionOfScalars φ G) :
    Nonempty ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor ⊣
      (hoFunctor.map G).toFunctor) := by
  obtain ⟨F, G₁, hR, hS, e, e', ⟨adj⟩⟩ := exists_adjunction_restriction hG
  obtain ⟨i⟩ := e.nonempty_iso_hoFunctor
  obtain ⟨j⟩ := e'.nonempty_iso_hoFunctor
  exact ⟨(adj.homotopyCategoryAdjunction.ofNatIsoLeft i).ofNatIsoRight j⟩

/-- A module on which a unit acts as zero is zero. -/
theorem isZero_of_isUnit {M : hoFunctor.obj (moduleCategory R)} {t : zeroHomology R.1}
    (ht : IsUnit t) (h : scalarEnd t M = scalarEnd 0 M) : IsZero M := by
  let _ : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_moduleCategory R)))
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
  obtain ⟨s, hs⟩ := ht.exists_left_inv
  have h' : (scalarCenter R t).app M = 0 :=
    h.trans (congrArg (fun c : CatCenter _ => c.app M) (map_zero (scalarCenter R)))
  have h₁ := congrArg (fun c : CatCenter _ => c.app M) (map_one (scalarCenter R))
  refine (IsZero.iff_id_eq_zero M).2 (h₁.symm.trans ?_)
  rw [← hs, map_mul, CatCenter.mul_app, h', comp_zero]

/-- **The values of a restriction of scalars have support** where the functions vanish that become
zero: a function on `R` that is zero in `S` acts on them as zero. -/
theorem isZeroVertex_baseChange_restriction {φ : R.1 ⟶ S.1}
    {G : moduleCategory S ⟶ moduleCategory R} (hG : IsRestrictionOfScalars φ G)
    {T : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ψ : R.1 ⟶ T.1) {t : zeroHomology R.1}
    (h₀ : zeroHomologyMap φ t = 0) (h₁ : IsUnit (zeroHomologyMap ψ t))
    (x : (moduleCategory S) _⦋0⦌) :
    IsZeroVertex (moduleCategory T) ((moduleCategoryBaseChange ψ).app _ (G.app _ x)) := by
  obtain ⟨a⟩ := nonempty_adjunction_restriction hG
  let M : hoFunctor.obj (moduleCategory R) := hoObj (G.app _ x)
  have h₂ := (map_baseChange_scalarEnd φ t M).trans ((congrArg (scalarEnd · _)
    (h₀.trans (map_zero _).symm)).trans (map_baseChange_scalarEnd φ 0 M).symm)
  have key : scalarEnd t M = scalarEnd 0 M := (a.homEquiv M (hoObj x)).symm.injective
    ((a.homEquiv_counit _ _ _).trans ((congrArg (· ≫ a.counit.app (hoObj x)) h₂).trans
      (a.homEquiv_counit _ _ _).symm))
  refine (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_moduleCategory T)).2
    (isZero_of_isUnit (M := (hoFunctor.map (moduleCategoryBaseChange ψ)).toFunctor.obj M) h₁ ?_)
  rw [← map_zero (zeroHomologyMap ψ), ← map_baseChange_scalarEnd, ← map_baseChange_scalarEnd, key]

/-- **Restriction of scalars from an algebra where some functions are nilpotent** takes values in
the modules with support in their zero locus. -/
theorem exists_restriction_supported {m : ℕ} (f : Fin m → zeroCycles R.1) {φ : R.1 ⟶ S.1}
    (hφ : ∀ i, IsNilpotent (toZeroHomology S.1 (zeroCyclesMap φ (f i))))
    {P : Set ((moduleCategory R) _⦋0⦌)}
    (hP : ∀ M, moduleObject R M ∈ P ↔ ∀ i, M.toDGModule.IsTorsionAt (f i).1) :
    ∃ G : moduleCategory S ⟶ InfinityCat.fullSubcomplex (moduleCategory R) P,
      IsRestrictionOfScalars φ (G ≫ (InfinityCat.fullSubcomplex (moduleCategory R) P).ι) := by
  obtain ⟨-, -, G, -, -, -, hG, -⟩ := exists_transport_restriction φ
  have h (x) : G.app _ x ∈ P := by
    obtain ⟨M, hM⟩ := exists_eq_moduleObject (G.app _ x)
    rw [hM, hP, ← forall_isZeroVertex_baseChange_iff, ← hM]
    intro i
    obtain ⟨n, hn⟩ := hφ i
    refine isZeroVertex_baseChange_restriction hG (T := openSemifree (f i)) (openPointIncl (f i))
      (t := toZeroHomology R.1 (f i) ^ n) ?_ ?_ x
    · rw [map_pow]
      exact hn
    · rw [map_pow]
      exact (isUnit_toZeroHomology_openPointIncl (f i)).pow n
  exact ⟨Subcomplex.lift G (range_le_fullSubcomplex _ h), by rwa [Subcomplex.lift_ι]⟩

/-- The functions are nilpotent in the homology of the Koszul algebra on their powers. -/
theorem isNilpotent_koszulIncl {m : ℕ} (f : Fin m → zeroCycles R.1) (n : ℕ) (i : Fin m) :
    IsNilpotent (toZeroHomology (koszulSemifree fun i => f i ^ n).1
      (zeroCyclesMap (koszulIncl fun i => f i ^ n) (f i))) := by
  obtain ⟨e, he, hde⟩ := exists_koszulGen (fun i => f i ^ n) i
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨e, he, hde⟩

end

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Restriction of scalars preserves small colimits.** -/
theorem preservesSmallColimits_restriction {φ : R.1 ⟶ S.1}
    {G : moduleCategory S ⟶ moduleCategory R} (hG : IsRestrictionOfScalars φ G) :
    SSet.PreservesSmallColimits.{u} G := by
  obtain ⟨F, G₁, hR, hS, e, e', ⟨adj⟩⟩ := exists_adjunction_restriction hG
  obtain ⟨hRc, hRs, -⟩ := (exists_isPresentable_moduleCategory R).choose_spec
  obtain ⟨hSc, hSs, -⟩ := (exists_isPresentable_moduleCategory S).choose_spec
  have hF (n : ℤ) : SSet.IsCardinalCompact.{u} ℵ₀
      (F.app _ (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
    obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent e
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
    rw [moduleCategoryBaseChange_moduleObject, SemifreeModule.baseChange_shift_unit] at i
    exact isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩
      (StableSheaves.isCardinalCompact_shift_unit S n)
  refine preservesSmallColimits_of_areNaturallyEquivalent
    (fun _ hK => hasColimitsOfShape_of_isCocomplete (isCocomplete_moduleCategory R) hK)
    (adj.preservesSmallColimits_of_detectsInvertible
      (isStableCategory_moduleCategory R) (isStableCategory_moduleCategory S) hRc hSc hRs hSs
      (S := Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
      (by rintro _ ⟨n, rfl⟩; exact StableSheaves.isCardinalCompact_shift_unit R n)
      (by rintro _ ⟨n, rfl⟩; exact hF n) (detectsInvertible_unitShifts R)
      (Set.range fun n : ℤ => moduleObject S ((SemifreeModule.unit S.1.obj).shift n))
      (by rintro _ ⟨n, rfl⟩; exact StableSheaves.isCardinalCompact_shift_unit S n)
      (detectsInvertible_unitShifts S)) e'

/-- **A restriction of scalars with values in a full subcategory has a right adjoint** there. -/
theorem exists_isLeftAdjoint_restriction {φ : R.1 ⟶ S.1} {P : Set ((moduleCategory R) _⦋0⦌)}
    (G : moduleCategory S ⟶ InfinityCat.fullSubcomplex (moduleCategory R) P)
    (hG : IsRestrictionOfScalars φ (G ≫ (InfinityCat.fullSubcomplex (moduleCategory R) P).ι)) :
    ∃ U : (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) ⟶ moduleCategory S,
      InfinityCat.IsLeftAdjoint G U := by
  obtain ⟨hR, hRp⟩ := exists_isPresentable_moduleCategory R
  obtain ⟨hS, hSp⟩ := exists_isPresentable_moduleCategory S
  obtain ⟨U, ⟨adj⟩⟩ := exists_adjunction_of_overObjects (C := ⟨moduleCategory S, hS⟩)
    (D := ⟨_, quasicategory_fullSubcomplex P⟩) (ObjectProperty.homMk G) fun d =>
      exists_isStronglyFinal_overObjects hSp
        ((hasSmallFillers_of_locallySmall hRp.2.1).fullSubcomplex P) G (fun K hK h x hh =>
          isColimitCocone_of_comp_fullSubcomplex_ι _ _ ((preservesSmallColimits_iff _).1
            (preservesSmallColimits_restriction hG) K hK h x hh)) d
  exact ⟨U.hom, adj.isLeftAdjoint⟩

end ComplementaryLemmas.LocalCohomology
