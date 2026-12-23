import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.AtiyahNaturality
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.SingularityRing
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Support

/-!
# Singular support of semifree dg modules

Over a commutative dg algebra `R` the classes of maps `Ω → R` of degree `-1` are the classes of
degree two of the ring of functions on the singularities, the symmetric algebra they generate over
`H₀(R)`. Through the Atiyah class they act on the graded groups of maps between semifree modules,
and the singular support of a coherent module is the support of its graded endomorphisms.

## Main definitions

* the module structure of `DerivedGeometry.DG.TotalHom F G` over the singularity ring, with
  `TotalHom.postcomp` and `TotalHom.precomp` by maps of degree zero;
* `DerivedGeometry.DG.singularSupport F` and `DerivedGeometry.DG.zeroSectionLocus R`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k]

variable {R : CommDGAlgCat.{u} k} (F G H : SemifreeModule R.obj)

lemma toZeroHomology_surjective : Function.Surjective (CommDGAlgCat.toZeroHomology R) :=
  Ideal.Quotient.mk_surjective

lemma smul_homHomology {M N : DGModule R.obj} (n : ℤ) (a : CommDGAlgCat.zeroCycles R)
    (y : homHomology M N n) :
    CommDGAlgCat.toZeroHomology R a • y =
      homComp (add_zero n) (homClass (scalarCycle N a)) y :=
  rfl

lemma scalarCycle_comm {M N : DGModule R.obj} {n : ℤ} (a : CommDGAlgCat.zeroCycles R)
    (y : homHomology M N n) :
    homComp (zero_add n) y (homClass (scalarCycle M a)) =
      homComp (add_zero n) (homClass (scalarCycle N a)) y := by
  induction y using QuotientAddGroup.induction_on with
  | H f =>
    refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
    refine (f.2.1.2 a.2.1 x).trans ?_
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    rfl

section Action

variable [Fact (IsSemifree R)]

lemma contractAtiyah_smul (a : CommDGAlgCat.zeroHomology R) (ξ : DegreeTwoClass R) :
    contractAtiyah F (a • ξ) = a • contractAtiyah F ξ := by
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
  induction ξ using QuotientAddGroup.induction_on with
  | H f => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => Finsupp.ext fun i => rfl))

/-- Precomposition with the endomorphism of `F` given by a class of degree two, on maps of degree
`n`. -/
noncomputable def precomposeAt (ξ : DegreeTwoClass R) (n : ℤ) :
    homHomology F.toDGModule G.toDGModule n →ₗ[CommDGAlgCat.zeroHomology R]
      homHomology F.toDGModule G.toDGModule (n - 2) where
  toFun y := homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)
  map_add' y z := by rw [map_add, AddMonoidHom.add_apply]
  map_smul' a y := by
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    rw [RingHom.id_apply, smul_homHomology, smul_homHomology]
    exact (homComp_assoc _ _ _ _ _ _ _).symm

/-- Precomposition with the endomorphism of `F` given by a class of degree two, on the total
module. -/
noncomputable def precompose (ξ : DegreeTwoClass R) :
    Module.End (CommDGAlgCat.zeroHomology R) (TotalHom F G) :=
  DirectSum.toModule _ ℤ _ fun n => (DirectSum.lof (CommDGAlgCat.zeroHomology R) ℤ
    (fun m => homHomology F.toDGModule G.toDGModule m) (n - 2)) ∘ₗ precomposeAt F G ξ n

lemma precompose_of (ξ : DegreeTwoClass R) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    precompose F G ξ (DirectSum.of _ n y) =
      DirectSum.of _ (n - 2) (precomposeAt F G ξ n y) :=
  DirectSum.toModule_lof (CommDGAlgCat.zeroHomology R) n y

/-- Precomposition, as a linear function of the class. -/
noncomputable def precomposeLinear :
    DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R]
      Module.End (CommDGAlgCat.zeroHomology R) (TotalHom F G) where
  toFun := precompose F G
  map_add' ξ η := DirectSum.linearMap_ext _ fun n => LinearMap.ext fun y => by
    change precompose F G (ξ + η) (DirectSum.of _ n y) =
      precompose F G ξ (DirectSum.of _ n y) + precompose F G η (DirectSum.of _ n y)
    simp only [precompose_of, ← map_add]
    refine congrArg _ ?_
    change homComp _ y (contractAtiyah F (ξ + η)) =
      homComp _ y (contractAtiyah F ξ) + homComp _ y (contractAtiyah F η)
    rw [map_add, map_add]
  map_smul' a ξ := DirectSum.linearMap_ext _ fun n => LinearMap.ext fun y => by
    change precompose F G (a • ξ) (DirectSum.of _ n y) =
      a • precompose F G ξ (DirectSum.of _ n y)
    rw [precompose_of, precompose_of, ← DirectSum.of_smul]
    refine congrArg _ ?_
    change homComp _ y (contractAtiyah F (a • ξ)) = a • homComp _ y (contractAtiyah F ξ)
    rw [contractAtiyah_smul]
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    rw [smul_homHomology, smul_homHomology,
      homComp_assoc (hbc := zero_add n) (h' := show -2 + n = n - 2 by omega), scalarCycle_comm,
      ← homComp_assoc (hab := show -2 + n = n - 2 by omega) (h := add_zero (n - 2))]

/-- Two classes of degree two act by commuting operators. -/
theorem precompose_comm (ξ η : DegreeTwoClass R) :
    precompose F G ξ * precompose F G η = precompose F G η * precompose F G ξ := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun y => ?_
  change precompose F G ξ (precompose F G η (DirectSum.of _ n y)) =
    precompose F G η (precompose F G ξ (DirectSum.of _ n y))
  simp only [precompose_of]
  refine congrArg _ ?_
  change homComp _ (homComp _ y (contractAtiyah F η)) (contractAtiyah F ξ) =
    homComp _ (homComp _ y (contractAtiyah F ξ)) (contractAtiyah F η)
  rw [← homComp_assoc (hab := show (-2 : ℤ) + -2 = -4 by norm_num)
      (h := show -4 + n = n - 2 - 2 by omega),
    ← homComp_assoc (hab := show (-2 : ℤ) + -2 = -4 by norm_num)
      (h := show -4 + n = n - 2 - 2 by omega), contractAtiyah_natural]

/-- The operators generated by precomposition with classes of degree two. -/
noncomputable abbrev actionAlgebra :
    Subalgebra (CommDGAlgCat.zeroHomology R)
      (Module.End (CommDGAlgCat.zeroHomology R) (TotalHom F G)) :=
  Algebra.adjoin _ (Set.range (precompose F G))

noncomputable instance : CommRing (actionAlgebra F G) :=
  haveI : IsMulCommutative (actionAlgebra F G) :=
    Algebra.isMulCommutative_adjoin _ (by
      rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩
      exact precompose_comm F G ξ η)
  open scoped IsMulCommutative in inferInstance

set_option synthInstance.maxHeartbeats 100000 in
/-- The action of the singularity ring on the total module of maps: a class `ξ` of degree two
takes `y` to `y` composed with `(ξ ⊗ 1) a_F`.  This is the action of the source, through the even
Hochschild cohomology of the dg scheme
(`DerivedGeometry.DG.DiagonalResolution.singularityAction_apply`).  Here `F` and `G` are any
semifree modules over any semifree algebra over any commutative ring; in the source they are
coherent sheaves on a quasi-smooth dg scheme over a field of characteristic zero.

See more: arinkin-gaitsgory-singular-support p.34
Convention: the action is written with the Atiyah class; on the other side it gives the same operators, as the class is natural. The source has them from a map to the even Hochschild cohomology, which acts through the graded centre of the homotopy category of ind-coherent sheaves; here each class acts directly, without Hochschild cohomology, on the maps of modules, which between coherent ones are those of ind-coherent sheaves. -/
noncomputable def singularityAction :
    SingularityRing R →ₐ[CommDGAlgCat.zeroHomology R]
      Module.End (CommDGAlgCat.zeroHomology R) (TotalHom F G) :=
  (actionAlgebra F G).val.comp (SymmetricAlgebra.lift
    ((precomposeLinear F G).codRestrict (Subalgebra.toSubmodule (actionAlgebra F G))
      fun ξ => Algebra.subset_adjoin ⟨ξ, rfl⟩))

/-- The graded maps between two semifree modules as a module over the singularity ring. -/
noncomputable instance totalHomModule : Module (SingularityRing R) (TotalHom F G) :=
  Module.compHom _ (singularityAction F G).toRingHom

set_option synthInstance.maxHeartbeats 100000 in
lemma ι_smul_of (ξ : DegreeTwoClass R) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ •
        DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
      DirectSum.of _ (n - 2)
        (homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) := by
  change singularityAction F G _ (DirectSum.of _ n y) = _
  rw [singularityAction, AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
  exact precompose_of F G ξ n y

end Action

variable {F G H}

/-- Composition after the class of a map `G → H` of degree zero, on the total modules.  The modules
are any semifree ones over any commutative dg algebra, not only coherent sheaves on a quasi-smooth
dg scheme.

See more: arinkin-gaitsgory-singular-support p.34 -/
noncomputable def TotalHom.postcomp (g : homHomology G.toDGModule H.toDGModule 0) :
    TotalHom F G →+ TotalHom F H :=
  DirectSum.toAddMonoid fun n => (DirectSum.of _ n).comp (homComp (add_zero n) g)

/-- Composition before the class of a map `F → G` of degree zero, on the total modules.  The modules
are any semifree ones over any commutative dg algebra, not only coherent sheaves on a quasi-smooth
dg scheme.

See more: arinkin-gaitsgory-singular-support p.34 -/
noncomputable def TotalHom.precomp (f : homHomology F.toDGModule G.toDGModule 0) :
    TotalHom G H →+ TotalHom F H :=
  DirectSum.toAddMonoid fun n => (DirectSum.of _ n).comp ((homComp (zero_add n)).flip f)

variable (F)

/-- The *singular support* of `F`: the closure, in the spectrum of the singularity ring, of the
union of the supports of the total modules of maps to `F` from the coherent modules.  If `F` is
coherent, it is the support of the total module of the endomorphisms of `F`
(`DerivedGeometry.DG.singularSupport_eq_support`).  It is the least conic closed set in which the
ind-coherent sheaf of `F` is supported
(`DerivedGeometry.PrescribedSupportSanity.indSingularSupport_eq`,
`DerivedGeometry.PrescribedSupportSanity.isLeast_indSingularSupport`).

See more: arinkin-gaitsgory-singular-support p.34
See more: gaitsgory-outline-gl2 p.23
See more: fargues-scholze-geometrization p.283
Convention: the support is measured by the maps from the coherent modules, the compact objects. F is coherent in the second and third source, where the support is that of the endomorphisms, as in Lemma 4.1.7 of the first. Any other semifree F stands for the ind-coherent sheaf with the same maps from the coherent modules; not every ind-coherent sheaf has this form, and `indSingularSupport` is the notion for all. The affine derived scheme is given by a semifree algebra R, over any commutative ring and not asked to be quasi-smooth. -/
def singularSupport [Fact (IsSemifree R)] : Set (PrimeSpectrum (SingularityRing R)) :=
  closure (⋃ (P : SemifreeModule R.obj) (_ : P.toDGModule.IsCoherent),
    Module.support (SingularityRing R) (TotalHom P F))

/-- The *zero section* of the spectrum of the singularity ring: the primes that contain every
class of degree two.  It is the image of the spectrum of `H₀(R)`
(`DerivedGeometry.DG.SingularSupportSanity.zeroSectionLocus_eq_range`).  Here `R` is any semifree
algebra over any commutative ring; in the source it is quasi-smooth over a field of characteristic
zero.

See more: arinkin-gaitsgory-singular-support p.34 -/
def zeroSectionLocus (R : CommDGAlgCat.{u} k) [Fact (IsSemifree R)] :
    Set (PrimeSpectrum (SingularityRing R)) :=
  PrimeSpectrum.zeroLocus
    (Set.range (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R)))

end DerivedGeometry.DG
