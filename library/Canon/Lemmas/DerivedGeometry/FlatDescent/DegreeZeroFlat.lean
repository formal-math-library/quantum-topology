import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TensorHomology
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Flat maps of algebras give flat maps of resolutions

The resolution of a commutative algebra has the algebra as homology in degree zero and no other
homology.  A map of dg algebras with homology in degree zero only is flat as soon as it is flat on
`H₀`.  So the resolution of a flat map of algebras is flat, and resolutions keep coverings of
spectra.

## Main results

* `CommDGAlgCat.isFlatMap_of_subsingleton`: flatness when only `H₀` is nonzero.
* `DerivedGeometry.isFlatMap_resolutionMap_degreeZero`: resolutions of flat maps are flat.
* `DerivedGeometry.exists_mem_range_comap_resolutionMap`: resolutions keep coverings.
-/

universe u

open CategoryTheory

namespace LinearMap

/-- A semilinear map that linear bijections onto the rings identify with the map of rings is a base
change. -/
theorem isSemilinearBaseChange_of_bijective_addMonoidHom {R S M N : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (g : M →ₛₗ[φ] N) (p : M →+ R) (q : N →+ S) (hp : Function.Bijective p)
    (hq : Function.Bijective q) (hpr : ∀ r m, p (r • m) = r * p m)
    (hqs : ∀ s n, q (s • n) = s * q n) (h : ∀ m, q (g m) = φ (p m)) :
    g.IsSemilinearBaseChange := by
  have hφ : φ.toSemilinearMap.IsSemilinearBaseChange := by
    let := φ.toAlgebra
    exact IsBaseChange.linearMap R S
  let e := AddEquiv.ofBijective p hp
  let e' := AddEquiv.ofBijective q hq
  refine hφ.of_equiv g (RingHom.id R) (RingHom.id S) e.symm.toAddMonoidHom e'.symm.toAddMonoidHom
    Function.surjective_id e.symm.surjective e'.symm.bijective (fun _ => rfl) (fun r m => ?_)
    (fun s n => ?_) fun m => e'.symm_apply_eq.2 ?_
  · exact e.symm_apply_eq.2 ((congrArg (r * ·) (e.apply_symm_apply m).symm).trans (hpr r _).symm)
  · exact e'.symm_apply_eq.2 ((congrArg (s * ·) (e'.apply_symm_apply n).symm).trans (hqs s _).symm)
  · exact (congrArg φ (e.apply_symm_apply m).symm).trans (h _).symm

end LinearMap

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The maps on homology in degree zero are those on the rings `H₀`. -/
theorem zeroDegreeClass_homologyModuleMap (f : A ⟶ B) (x : A.homologyModule 0) :
    zeroDegreeClass B (homologyModuleMap f 0 x) = homologyZeroMap f (zeroDegreeClass A x) :=
  Subtype.ext (by rfl)

set_option synthInstance.maxHeartbeats 100000 in
/-- In degree zero the map on homology is a base change along the map of rings `H₀`. -/
theorem isSemilinearBaseChange_homologyModuleMap_zero (f : A ⟶ B) :
    (homologyModuleMap f 0).IsSemilinearBaseChange :=
  LinearMap.isSemilinearBaseChange_of_bijective_addMonoidHom _ (zeroDegreeClass A)
    (zeroDegreeClass B) zeroDegreeClass_bijective zeroDegreeClass_bijective zeroDegreeClass_smul
    zeroDegreeClass_smul (zeroDegreeClass_homologyModuleMap f)

/-- **A map of algebras with homology in degree zero only is flat when it is flat on `H₀`.** -/
theorem isFlatMap_of_subsingleton (f : A ⟶ B) (hf : (homologyZeroMap f).Flat)
    (hA : ∀ n ≠ 0, Subsingleton (A.homologyModule n))
    (hB : ∀ n ≠ 0, Subsingleton (B.homologyModule n)) : IsFlatMap f := by
  refine ⟨hf, fun n => ?_⟩
  obtain rfl | hn := eq_or_ne n 0
  · exact isSemilinearBaseChange_homologyModuleMap_zero f
  · have := hA n hn
    have := hB n hn
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The resolution of an algebra has no homology outside degree zero. -/
theorem subsingleton_homologyModule_resolvedObj (A : CommAlgCat.{u} k) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((resolvedObj k A).1.homologyModule n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact subsingleton_homologyModule_of_neg (resolvedObj k A) h
  · lift n to ℕ using h.le
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective (n : ℤ) c
    exact (toHomologyModule_eq_zero_iff z).2
      (mem_homogeneousBoundaries_resolvedAlgebras k A (by omega) z)

/-- The projection of the resolution of an algebra is bijective on `H₀`. -/
theorem bijective_zeroHomologyMap_resolutionProj (A : CommAlgCat.{u} k) :
    Function.Bijective (zeroHomologyMap (resolutionProj ((degreeZeroAlgebras k).obj A))) := by
  have h := bijective_homologyZeroMap_of_isHomologyBijective
    (isHomologyBijective_of_surjective _
      (surjective_resolutionProj ((degreeZeroAlgebras k).obj A)
        fun _ hi _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx)
      (resolutionProj_exists_primitive ((degreeZeroAlgebras k).obj A)))
  refine (Function.Bijective.of_comp_iff'
    (zeroClassEquiv ((degreeZeroAlgebras k).obj A)).bijective _).1 ?_
  have e : ⇑(zeroClassEquiv ((degreeZeroAlgebras k).obj A)) ∘
      ⇑(zeroHomologyMap (resolutionProj ((degreeZeroAlgebras k).obj A))) =
        ⇑(homologyZeroMap (resolutionProj ((degreeZeroAlgebras k).obj A))) ∘
          ⇑(zeroClassEquiv (semifreeResolution ((degreeZeroAlgebras k).obj A))) :=
    funext fun r => zeroClassEquiv_zeroHomologyMap _ r
  exact e ▸ h.comp (zeroClassEquiv _).bijective

/-- `H₀` of the resolution of an algebra is the algebra. -/
noncomputable def resolvedZeroHomologyEquiv (A : CommAlgCat.{u} k) :
    (resolvedObj k A).1.zeroHomology ≃+* A :=
  (RingEquiv.ofBijective _ (bijective_zeroHomologyMap_resolutionProj A)).trans
    (zeroHomologyOfAlgebraEquiv k A).toRingEquiv

/-- The identification of `H₀` of resolutions is natural. -/
theorem resolvedZeroHomologyEquiv_natural {A B : CommAlgCat.{u} k} (φ : A ⟶ B)
    (c : (resolvedObj k A).1.zeroHomology) :
    resolvedZeroHomologyEquiv B
        (zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map φ)) c) =
      φ.hom (resolvedZeroHomologyEquiv A c) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact DFunLike.congr_fun (congrArg (fun g => g.hom.toAlgHom)
    (resolutionMap_proj ((degreeZeroAlgebras k).map φ))) z.1

/-- **The resolution of a flat map of algebras is flat.** -/
theorem isFlatMap_resolutionMap_degreeZero {A B : CommAlgCat.{u} k} (φ : A ⟶ B)
    (hφ : φ.hom.toRingHom.Flat) :
    IsFlatMap (resolutionMap ((degreeZeroAlgebras k).map φ)) := by
  refine isFlatMap_of_subsingleton _ ?_ (fun n hn => subsingleton_homologyModule_resolvedObj A hn)
    fun n hn => subsingleton_homologyModule_resolvedObj B hn
  let eA := resolvedZeroHomologyEquiv A
  let eB := resolvedZeroHomologyEquiv B
  let f := resolutionMap ((degreeZeroAlgebras k).map φ)
  let zA := zeroClassEquiv (resolvedObj k A).1
  let zB := zeroClassEquiv (resolvedObj k B).1
  have e : homologyZeroMap f =
      ((eB.symm.trans zB).toRingHom.comp φ.hom.toRingHom).comp (zA.symm.trans eA).toRingHom :=
    RingHom.ext fun r => by
      obtain ⟨c, rfl⟩ := zA.surjective r
      refine (zeroClassEquiv_zeroHomologyMap f c).symm.trans (congrArg zB ?_)
      show zeroHomologyMap f c = eB.symm (φ.hom (eA (zA.symm (zA c))))
      rw [RingEquiv.symm_apply_apply]
      exact (eB.symm_apply_eq.2 (resolvedZeroHomologyEquiv_natural φ c).symm).symm
  rw [e]
  exact RingHom.Flat.respectsIso.2 _ (zA.symm.trans eA)
    (RingHom.Flat.respectsIso.1 _ (eB.symm.trans zB) hφ)

/-- **The resolutions of a covering family of algebras cover `H₀`.** -/
theorem exists_mem_range_comap_resolutionMap {A : CommAlgCat.{u} k} {ι : Sort*}
    {B : ι → CommAlgCat.{u} k} (φ : ∀ i, A ⟶ B i)
    (hcover : ∀ p : PrimeSpectrum A, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (φ i).hom.toRingHom))
    (p : PrimeSpectrum (resolvedObj k A).1.zeroHomology) :
    ∃ i, p ∈ Set.range (PrimeSpectrum.comap
      (zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map (φ i)))).toRingHom) := by
  obtain ⟨i, q, hq⟩ := hcover (PrimeSpectrum.comap (resolvedZeroHomologyEquiv A).symm.toRingHom p)
  refine ⟨i, PrimeSpectrum.comap (resolvedZeroHomologyEquiv (B i)).toRingHom q,
    PrimeSpectrum.ext (Ideal.ext fun c => ?_)⟩
  have h := SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal hq) (resolvedZeroHomologyEquiv A c)
  show resolvedZeroHomologyEquiv (B i) _ ∈ q.asIdeal ↔ c ∈ p.asIdeal
  refine (Iff.of_eq (congrArg (· ∈ q.asIdeal)
    (resolvedZeroHomologyEquiv_natural (φ i) c))).trans (h.trans ?_)
  show (resolvedZeroHomologyEquiv A).symm (resolvedZeroHomologyEquiv A c) ∈ p.asIdeal ↔ _
  rw [RingEquiv.symm_apply_apply]

end DerivedGeometry
