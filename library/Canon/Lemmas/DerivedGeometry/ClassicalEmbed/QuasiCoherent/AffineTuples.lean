import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsSections
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.GlobalSections
import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.DGModule.TupleRetarget

/-!
# Tuples of K-flat complexes on spectra as tuples of dg modules

A diagram of tuples of K-flat complexes over spectra of algebras gives, by global sections, a
diagram of tuples of dg modules over those algebras placed in degree zero, with the same
positions.

## Main definitions and results

* `DerivedGeometry.affineSchemes k`: spectra, as quasi-compact separated schemes;
* `DerivedGeometry.functionsFunctor k`: functions, with `affineFunctionsIso`;
* `DerivedGeometry.affineTuples`: the diagram, with its algebras and positions.
-/

universe w' w u

open CategoryTheory Opposite AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

attribute [local instance] Scheme.functionsAlgebraStructure

/-- Spectra of algebras, as quasi-compact separated schemes over `k`, contravariantly. -/
abbrev affineSchemes : CommAlgCat.{u} k ⥤ (qcsSchemes k).FullSubcategoryᵒᵖ :=
  (ObjectProperty.lift (qcsSchemes k) (algSpec (CommRingCat.of k))
    quasicompactSeparated_algSpec).rightOp

/-- Functions on schemes over `k`, as algebras. -/
@[simps]
def functionsFunctor : (qcsSchemes k).FullSubcategoryᵒᵖ ⥤ CommAlgCat.{u} k where
  obj X := Scheme.functionsAlgebra X.unop.obj
  map f := CommAlgCat.ofHom (Scheme.functionsMap f.unop.hom)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The functions on the spectrum of an algebra are the algebra. -/
def affineFunctionsEquiv (R : CommAlgCat.{u} k) :
    R ≃ₐ[k] (functionsFunctor k).obj ((affineSchemes k).obj R) :=
  AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv)
    fun r => (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) r :)

/-- Functions on spectra are the algebras, naturally. -/
def affineFunctionsIso : 𝟭 (CommAlgCat.{u} k) ≅ affineSchemes k ⋙ functionsFunctor k :=
  NatIso.ofComponents (fun R => CommAlgCat.isoMk (affineFunctionsEquiv k R)) fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun r => (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.hom.toRingHom)) r :))

/-- Pointed finite sets in a lower universe. -/
def finPtdDown : FinPtd.{u + 1} ⥤ FinPtd.{u} where
  obj n := FinPtd.of n.card
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k} {C : Type w} [Category.{w'} C] (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
  (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

/-- The algebras of the global sections of the diagram. -/
def affineTuplesAlgebras :
    (b ⋙ CategoryTheory.Prod.fst _ _) ⋙ degreeZeroAlgebras k ≅
      (G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k)) ⋙ ModuleTuple.toAlgebra :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (b ⋙ CategoryTheory.Prod.fst _ _)
      (affineFunctionsIso k)) (degreeZeroAlgebras k) ≪≫
    Functor.isoWhiskerRight (eqToIso h.symm)
      (CategoryTheory.Prod.fst _ _ ⋙ functionsFunctor k ⋙ degreeZeroAlgebras k) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Eq.trans (ObjectProperty.hom_ext _ rfl) (Category.id_comp _).symm)

include h in
theorem affineTuples_positions :
    b ⋙ CategoryTheory.Prod.snd _ _ ⋙ finPtdDown =
      (G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k)) ⋙ ModuleTuple.toFinPtd :=
  ((congrArg (fun F => F ⋙ CategoryTheory.Prod.snd _ _ ⋙ finPtdDown) h).symm :)

/-- The tuples of global sections, over the given algebras. -/
def affineTuples : C ⥤ ModuleTuple.{u} k :=
  ModuleTuple.retarget (G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k))
    (affineTuplesAlgebras G b h) _ (affineTuples_positions G b h)

/-- The algebras of the tuples of global sections. -/
theorem affineTuples_toAlgebra :
    affineTuples G b h ⋙ ModuleTuple.toAlgebra =
      (b ⋙ CategoryTheory.Prod.fst _ _) ⋙ degreeZeroAlgebras k :=
  ModuleTuple.retarget_toAlgebra _ _ _ _

/-- The positions of the tuples of global sections. -/
theorem affineTuples_toFinPtd :
    affineTuples G b h ⋙ ModuleTuple.toFinPtd = b ⋙ CategoryTheory.Prod.snd _ _ ⋙ finPtdDown :=
  ModuleTuple.retarget_toFinPtd _ _ _ _

/-- The tuples of global sections are those of the given diagram. -/
def affineTuplesIso :
    G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k) ≅ affineTuples G b h :=
  ModuleTuple.retargetIso _ _ _ _

end DerivedGeometry
