import Canon.DerivedGeometry.DG.DifferentialsMap
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.DerivedGeometry.DG.SingularSupport

/-!
# The singular codifferential

A map `φ : R ⟶ R'` of semifree commutative dg algebras is a map `f : Z' → Z` of affine dg schemes.
The functions on `Sing(Z)_{Z'}`, the singularities of `Z` over `Z'`, are the symmetric algebra over
`H₀(R')` of `H¹(f*T(Z))`, the classes of maps from the differentials of `R` to `R'`.  The map
`T(Z') → f*T(Z)` gives the singular codifferential `Sing(f) : Sing(Z)_{Z'} → Sing(Z')`, and
`Sing(Z)_{Z'}` projects to `Sing(Z)`.

## Main definitions

* `DerivedGeometry.DG.SingularityRingAlong φ`: the functions on `Sing(Z)_{Z'}`.
* `DerivedGeometry.DG.singularityProjection φ`: the projection to `Sing(Z)` on functions.
* `DerivedGeometry.DG.singularCodifferential φ`: the map `Sing(f)` on functions.
* `DerivedGeometry.DG.IsRelatedClass φ ξ ξ'` and `DerivedGeometry.DG.LiesOver φ q p`: linear
  functions, and points, of `Sing(Z)` and `Sing(Z')` that correspond on `Sing(Z)_{Z'}`.
* `DerivedGeometry.DG.IsPullbackLocus φ N N'`: `N'` is the pullback of `N` along `φ`.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} (φ : R ⟶ R')

/-- A class of maps of modules over `R'`, as one of maps of modules over `R`. -/
def restrictClass {N N' : DGModule R'.obj} {n : ℤ} : homHomology N N' n →+
    homHomology (N.restrictScalars φ.hom) (N'.restrictScalars φ.hom) n :=
  QuotientAddGroup.map _ _
    (AddMonoidHom.mk' (fun f => (⟨f.1, ⟨f.2.1.1, fun ha => f.2.1.2 (φ.hom.map_mem ha)⟩, f.2.2⟩ :
      homCycles (N.restrictScalars φ.hom) (N'.restrictScalars φ.hom) n)) fun _ _ => rfl)
    fun _ ⟨g, hg, e⟩ => ⟨g, ⟨hg.1, fun ha => hg.2 (φ.hom.map_mem ha)⟩, e⟩

/-- The class of a map of dg modules that is semilinear over `φ`. -/
def semilinearClass {M : DGModule R.obj} {N : DGModule R'.obj} (g : M.carrier →+ N.carrier)
    (hdeg : ∀ {m x}, x ∈ M.deg m → g x ∈ N.deg m)
    (hsmul : ∀ (a : R.obj.carrier) x, g (a • x) = φ.hom.toAlgHom a • g x)
    (hd : ∀ x, N.d (g x) = g (M.d x)) : homHomology M (N.restrictScalars φ.hom) 0 :=
  homClass (N := N.restrictScalars φ.hom) ⟨g, ⟨fun {m x} hx => (add_zero m).symm ▸ hdeg hx,
    fun {e a} _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact hsmul a x⟩, AddMonoidHom.ext fun x => by
      change N.d (g x) - ((0 : ℤ).negOnePow : ℤ) • g (M.d x) = 0
      rw [Int.negOnePow_zero, Units.val_one, one_smul, hd, sub_self]⟩

/-- The map from the differentials of `R` to those of `R'`, as a class of maps. -/
def differentialsClass :
    homHomology (differentials R) ((differentials R').restrictScalars φ.hom) 0 :=
  semilinearClass φ (differentialsMap φ)
    (fun {m w} hw => by
      obtain ⟨t, ht, e⟩ := (hw : w.1 ∈ (firstNeighbourhood R).obj.deg m)
      exact ⟨_, (tensorMap φ φ).hom.map_mem ht, congrArg (neighbourhoodHom φ) e⟩)
    (fun a w => by
      refine Subtype.ext ((map_mul (neighbourhoodHom φ) _ _).trans
        (congrArg (fun z : (firstNeighbourhood R').obj.carrier => z * _) ?_))
      change DGQuotient.mk (tensor R' R').obj (diagonalSquare R') (tensorMapLinear φ φ (tm a 1)) =
        DGQuotient.mk (tensor R' R').obj (diagonalSquare R') (tm (φ.hom.toAlgHom a) 1)
      rw [tensorMapLinear_tm, map_one])
    fun w => by
      obtain ⟨t, ht⟩ := DGQuotient.mk_surjective w.1
      have h : (firstNeighbourhood R').obj.d (neighbourhoodHom φ w.1) =
          neighbourhoodHom φ ((firstNeighbourhood R).obj.d w.1) :=
        ht ▸ congrArg (DGQuotient.mk (tensor R' R').obj (diagonalSquare R'))
          ((tensorMap φ φ).hom.map_d t).symm
      exact Subtype.ext h

/-- The first cohomology of the pullback `f*T(Z)` of the tangent complex: the classes of maps of
degree `-1` from the differentials of `R` to `R'`. -/
def DegreeTwoClassAlong [Fact (IsSemifree R)] : Type u :=
  homHomology (differentials R) ((DGModule.self R'.obj).restrictScalars φ.hom) (-1)

variable [Fact (IsSemifree R)]

instance : AddCommGroup (DegreeTwoClassAlong φ) :=
  inferInstanceAs (AddCommGroup (homHomology _ _ _))

/-- A class of `H₀(R')` acts by multiplication on the values. -/
instance : Module (zeroHomology R') (DegreeTwoClassAlong φ) where
  smul c ζ := homComp (add_zero (-1)) (restrictClass φ (c • homId (DGModule.self R'.obj))) ζ
  smul_zero c := map_zero (homComp _ _)
  smul_add c := map_add (homComp _ _)
  add_smul c c' ζ := by
    change homComp _ (restrictClass φ ((c + c') • _)) ζ = _
    rw [add_smul, map_add, map_add]
    rfl
  zero_smul ζ := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      zero_mul (show R'.obj.carrier from f.1 x)))
  one_smul ζ := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      one_mul (show R'.obj.carrier from f.1 x)))
  mul_smul c c' ζ := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective c'
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      mul_assoc a.1 a'.1 (show R'.obj.carrier from f.1 x)))

/-- The pullback from `T(Z)` to `f*T(Z)` on first cohomology: a class of maps to `R` is followed by
`φ`. -/
def pullbackClass : DegreeTwoClass R →ₛₗ[(zeroHomologyMap φ).toRingHom] DegreeTwoClassAlong φ where
  toFun ξ := homComp (add_zero (-1)) (semilinearClass φ (M := DGModule.self R.obj)
    (N := DGModule.self R'.obj) φ.hom.toAlgHom.toLinearMap.toAddMonoidHom φ.hom.map_mem
    (map_mul φ.hom.toAlgHom) fun a => (φ.hom.map_d a).symm) ξ
  map_add' ξ ξ' := by rw [map_add]; rfl
  map_smul' c ξ := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      map_mul φ.hom.toAlgHom a.1 (f.1 x)))

/-- The ring of functions on `Sing(Z)_{Z'}`, the singularities of `Z` over `Z'`: the symmetric
algebra over `H₀(R')` of `H¹(f*T(Z))`. -/
abbrev SingularityRingAlong : Type u :=
  SymmetricAlgebra (zeroHomology R') (DegreeTwoClassAlong φ)

/-- The projection `Sing(Z)_{Z'} → Sing(Z)` on functions. -/
def singularityProjection : SingularityRing R →+* SingularityRingAlong φ :=
  letI : Algebra (zeroHomology R) (SingularityRingAlong φ) :=
    ((algebraMap (zeroHomology R') (SingularityRingAlong φ)).comp
      (zeroHomologyMap φ).toRingHom).toAlgebra
  (SymmetricAlgebra.lift
    { toFun := fun ξ => SymmetricAlgebra.ι (zeroHomology R') _ (pullbackClass φ ξ)
      map_add' := fun ξ ξ' => by rw [map_add, map_add]
      map_smul' := fun c ξ => by
        rw [map_smulₛₗ, map_smul, Algebra.smul_def]
        rfl } : SingularityRing R →ₐ[zeroHomology R] SingularityRingAlong φ).toRingHom

variable [Fact (IsSemifree R')]

/-- The map `T(Z') → f*T(Z)` on first cohomology: a class of maps from the differentials of `R'` is
composed with the map of differentials. -/
def tangentClassMap : DegreeTwoClass R' →ₗ[zeroHomology R'] DegreeTwoClassAlong φ where
  toFun η := homComp (zero_add (-1)) (restrictClass φ η) (differentialsClass φ)
  map_add' η η' := by rw [map_add, map_add]; rfl
  map_smul' c η := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective η
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    rfl

/-- The *singular codifferential* `Sing(f) : Sing(Z)_{Z'} → Sing(Z')` of the map `f : Z' → Z` of
affine dg schemes that `φ` gives, on functions: the map of symmetric algebras induced by
`T(Z') → f*T(Z)` on first cohomology.

See more: arinkin-gaitsgory-singular-support p.21
Convention: for affine dg schemes, given by semifree algebras, and on functions; Sing(Z)_{Z'} has the second form of the source, Sym of H¹(f*T(Z)); quasi-smoothness is not asked; k is any ring, and where ℚ is not in k, outside the source's domain, this is a default value. -/
def singularCodifferential : SingularityRing R' →ₐ[zeroHomology R'] SingularityRingAlong φ :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι _ _ ∘ₗ tangentClassMap φ)

/-- The singular codifferential on linear functions, as a relation: `ξ'` in `H¹(T(Z'))` is *related*
to `ξ` in `H¹(T(Z))` if its pullback to `Sing(Z)_{Z'}` along `Sing(f)` is that of `ξ` along the
projection.

See more: arinkin-gaitsgory-singular-support p.21
Convention: Sing(f) on linear functions, written as a relation between ξ' on Sing(Z') and ξ on Sing(Z), compared on Sing(Z)_{Z'}; defined for every map of semifree algebras, quasi-smooth or not, and any ring k, and used for smooth maps with ℚ in k, along which each ξ has one related ξ'. -/
def IsRelatedClass (ξ : DegreeTwoClass R) (ξ' : DegreeTwoClass R') : Prop :=
  singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ') =
    singularityProjection φ (SymmetricAlgebra.ι _ _ ξ)

/-- The singular codifferential on points, as a relation: `q` in `Sing(Z')` *lies over* `p` in
`Sing(Z)` if it is the value of `Sing(f)` at a point of `Sing(Z)_{Z'}` that projects to `p`.

See more: arinkin-gaitsgory-singular-support p.21
Convention: Sing(f) on points, written as a relation: q is its value at a point of Sing(Z)_{Z'} over p; defined for every map of semifree algebras, quasi-smooth or not, and any ring k, and used for smooth maps with ℚ in k, along which Sing(f) is an isomorphism, so that each q lies over one p. -/
def LiesOver (q : PrimeSpectrum (SingularityRing R')) (p : PrimeSpectrum (SingularityRing R)) :
    Prop :=
  ∃ x : PrimeSpectrum (SingularityRingAlong φ),
    PrimeSpectrum.comap (singularCodifferential φ).toRingHom x = q ∧
      PrimeSpectrum.comap (singularityProjection φ) x = p

/-- A subset `N'` of `Sing(Z')` is the *pullback* of a subset `N` of `Sing(Z)` if it is the image
under the singular codifferential of the base change of `N` to `Z'`, the inverse image of `N` in
`Sing(Z)_{Z'}`.

See more: arinkin-gaitsgory-singular-support p.77
Convention: for affine dg schemes given by semifree algebras, not asked to be quasi-smooth; defined for every map, every subset and any ring k, and used for closed conical subsets and smooth maps with ℚ in k, along which Sing(f) identifies Sing(Z)_{Z'} with Sing(Z'). -/
def IsPullbackLocus (N : Set (PrimeSpectrum (SingularityRing R)))
    (N' : Set (PrimeSpectrum (SingularityRing R'))) : Prop :=
  N' = PrimeSpectrum.comap (singularCodifferential φ).toRingHom ''
    (PrimeSpectrum.comap (singularityProjection φ) ⁻¹' N)

end DerivedGeometry.DG

end
