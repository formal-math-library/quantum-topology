import Canon.Lemmas.Algebra.Homology.ConcentratedDerived
import Canon.Lemmas.Algebra.Homology.FiniteTotal
import Canon.Lemmas.Algebra.Homology.FunctorialCoresolution
import Canon.Lemmas.Algebra.Homology.TotalisationShift
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Data.Int.Interval

/-!
# Derived functors concentrated in the top degree

Let `F` be a left exact functor with a class `P` adapted to it in which the `d`-th cosyzygies end,
so that `F` has amplitude `≤ d`. If the derived functor of `F` at every term of a complex bounded
above is concentrated in degree `d`, then at the complex it is the termwise `R^d F`, shifted,
naturally in the complex. So a derived Hom out of a module with a resolution of length `d` is, on
complexes of free modules, a derived tensor product shifted by `d`.

## Main definitions

* `DerivedCategory.topValues`, `DerivedCategory.topDegreeFunctor`: the values of `F` on the cut
  off coresolution, and their cohomology in degree `d`.
* `DerivedCategory.topDegreeIso`

## Main results

* `DerivedCategory.topDegreeIso_naturality`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits ComplexShape HomologicalComplex₂

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {E : A ⥤ A} [E.PreservesZeroMorphisms] (ι : 𝟭 A ⟶ E) (F : A ⥤ B) [F.Additive] (d : ℕ)

/-- The values of `F` on the coresolution cut off in degree `d`, shifted by `d`. -/
abbrev topValues : A ⥤ CochainComplex B ℤ :=
  (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) ⋙
    shiftFunctor (CochainComplex B ℤ) (d : ℤ)

/-- The `d`-th derived functor of `F`, computed by the coresolution. -/
abbrev topDegreeFunctor : A ⥤ B :=
  topValues ι F d ⋙ HomologicalComplex.homologyFunctor B (up ℤ) 0

/-- A complex maps to the totalisation of the coresolution. -/
def toTotalCoresolution
    [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] :
    𝟭 (CochainComplex A ℤ) ⟶ totalisation (truncatedCoresolution ι d) :=
  (Functor.mapHomologicalComplexIdIso A (up ℤ)).inv ≫ (totalisationSingleIso (𝟭 A)).inv ≫
    totalisationMap ((HomologicalComplex.single A (up ℤ) 0).leftUnitor.hom ≫
      toTruncatedCoresolution ι d)

variable [∀ X, Mono (ι.app X)] [EnoughInjectives A] [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

omit [EnoughInjectives B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- On complexes bounded above it is a quasi-isomorphism. -/
theorem quasiIso_toTotalCoresolution_app (K : CochainComplex A ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) : QuasiIso ((toTotalCoresolution ι d).app K) := by
  have := fun M => quasiIso_toTruncatedCoresolution_app ι d M
  have : QuasiIso ((totalisationMap ((HomologicalComplex.single A (up ℤ) 0).leftUnitor.hom ≫
      toTruncatedCoresolution ι d)).app K) :=
    quasiIso_totalisationMap_app _ K hK fun p => by
      rw [NatTrans.comp_app]
      infer_instance
  unfold toTotalCoresolution
  rw [NatTrans.comp_app, NatTrans.comp_app]
  infer_instance

omit [∀ X, Mono (ι.app X)] [EnoughInjectives A] [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- In each total degree the coresolution of a complex has finitely many summands. -/
lemma exists_finset_isZero_truncatedCoresolution
    (K : CochainComplex A ℤ) (n : ℤ) :
    ∃ s : Finset ℤ, ∀ p ∉ s,
      IsZero (((((truncatedCoresolution ι d).mapHomologicalComplex (up ℤ)).obj K).X p).X (n - p)) :=
  ⟨Finset.Icc (n - d) n, fun p hp => isZero_truncatedCoresolution_X ι d (K.X p) (by
    simp only [Finset.mem_Icc, not_and, not_le] at hp
    by_contra h
    simp only [not_or, not_lt] at h
    have := hp (by omega)
    omega)⟩

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [(Qh (C := A)).IsLeftAdjoint]

/-- From the totalisation of the values to the derived functor. -/
def valuesToDerived :
    totalisation (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) ⋙ Q ⟶
      totalisation (truncatedCoresolution ι d) ⋙ Q ⋙ kInjectiveDerived F :=
  Functor.whiskerRight
      ({ app := fun K => totalMapComparison F
            (((truncatedCoresolution ι d).mapHomologicalComplex (up ℤ)).obj K)
         naturality := fun _ _ φ => totalMapComparison_naturality F _
            (((truncatedCoresolution ι d).mapHomologicalComplex (up ℤ)).map φ) } :
        totalisation (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) ⟶
          totalisation (truncatedCoresolution ι d) ⋙ F.mapHomologicalComplex (up ℤ)) Q ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (toKInjectiveDerived F)

/-- From the derived functor to its value on the totalised coresolution. -/
def derivedToValues :
    Q ⋙ kInjectiveDerived F ⟶
      totalisation (truncatedCoresolution ι d) ⋙ Q ⋙ kInjectiveDerived F :=
  (Functor.leftUnitor _).inv ≫ Functor.whiskerRight (toTotalCoresolution ι d) _

variable [PreservesFiniteLimits F] {F} {P : ObjectProperty A} (hP : F.IsAcyclicClass P)
  [P.IsClosedUnderFiniteProducts] [P.IsClosedUnderIsomorphisms]
  (hd : ∀ X, P.CosyzygiesIn d X) (hE : ∀ X, P (E.obj X))
  (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))

omit [EnoughInjectives A] [EnoughInjectives B] in
include hP hd hE hres in
/-- The totalised values compute the derived functor. -/
theorem isIso_valuesToDerived_app (K : CochainComplex A ℤ) :
    IsIso ((valuesToDerived ι F d).app K) := by
  have := isIso_totalMapComparison_of_finite _ F
    (exists_finset_isZero_truncatedCoresolution ι d K)
  have := isIso_toKInjectiveDerived_app hP hd hres ((totalisation (truncatedCoresolution ι d)).obj K)
    (total_X_mem_of_finite _ (exists_finset_isZero_truncatedCoresolution ι d K) fun p q =>
      truncatedCoresolution_X_mem ι (fun _ => hP.of_isZero) hE d hd (K.X p) q)
  unfold valuesToDerived
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app]
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (Q.map (totalMapComparison F _))))
    (IsIso.comp_isIso' inferInstance this)

omit [EnoughInjectives B] [PreservesFiniteLimits F]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- The derived functor at a complex bounded above maps isomorphically to the coresolution's. -/
lemma isIso_derivedToValues_app (K : CochainComplex A ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) : IsIso ((derivedToValues ι F d).app K) := by
  have := quasiIso_toTotalCoresolution_app ι d K hK
  dsimp [derivedToValues]
  infer_instance

/-- Where the derived functor at the terms is concentrated in degree `d`, it is there the termwise
`d`-th derived functor, shifted. -/
def topDegreeIso (K : CochainComplex A ℤ) (h : IsConcentratedOn (topValues ι F d) K) :
    ((kInjectiveDerived F).obj (Q.obj K))⟦(d : ℤ)⟧ ≅
      Q.obj (((topDegreeFunctor ι F d).mapHomologicalComplex (up ℤ)).obj K) :=
  (shiftFunctor (DerivedCategory B) (d : ℤ)).mapIso
      (@asIso _ _ _ _ _ (isIso_derivedToValues_app ι d K h.1.choose_spec) ≪≫
        (@asIso _ _ _ _ _ (isIso_valuesToDerived_app ι d hP hd hE hres K)).symm) ≪≫
    ((Q.commShiftIso (d : ℤ)).app _).symm ≪≫
    Q.mapIso ((totalisationShiftIso
      (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) (d : ℤ)).app K).symm ≪≫
    concentratedIso (topValues ι F d) h

/-- The comparison is natural. -/
theorem topDegreeIso_naturality {K L : CochainComplex A ℤ}
    (hK : IsConcentratedOn (topValues ι F d) K) (hL : IsConcentratedOn (topValues ι F d) L)
    (φ : K ⟶ L) :
    ((kInjectiveDerived F).map (Q.map φ))⟦(d : ℤ)⟧' ≫
        (topDegreeIso ι d hP hd hE hres L hL).hom =
      (topDegreeIso ι d hP hd hE hres K hK).hom ≫
        Q.map (((topDegreeFunctor ι F d).mapHomologicalComplex (up ℤ)).map φ) := by
  have h₁ : (kInjectiveDerived F).map (Q.map φ) ≫ (derivedToValues ι F d).app L =
      (derivedToValues ι F d).app K ≫
        (kInjectiveDerived F).map (Q.map ((totalisation (truncatedCoresolution ι d)).map φ)) :=
    (derivedToValues ι F d).naturality φ
  let T := totalisation (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ))
  have h₂ : Q.map (T.map φ) ≫ (valuesToDerived ι F d).app L = (valuesToDerived ι F d).app K ≫
      (kInjectiveDerived F).map (Q.map ((totalisation (truncatedCoresolution ι d)).map φ)) :=
    (valuesToDerived ι F d).naturality φ
  have h₃ : (Q.map (T.map φ))⟦(d : ℤ)⟧' ≫ (Q.commShiftIso (d : ℤ)).inv.app (T.obj L) =
      (Q.commShiftIso (d : ℤ)).inv.app (T.obj K) ≫ Q.map ((shiftFunctor _ (d : ℤ)).map (T.map φ)) :=
    (Q.commShiftIso (d : ℤ)).inv.naturality (T.map φ)
  have h₄ : Q.map ((shiftFunctor _ (d : ℤ)).map (T.map φ)) ≫ Q.map ((totalisationShiftIso
      (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) (d : ℤ)).inv.app L) =
      Q.map ((totalisationShiftIso
        (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) (d : ℤ)).inv.app K) ≫
        Q.map ((totalisation (topValues ι F d)).map φ) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map ((totalisationShiftIso
      (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex (up ℤ)) (d : ℤ)).inv.naturality φ)).trans
        (Q.map_comp _ _))
  have h₅ := concentratedIso_naturality (topValues ι F d) hK hL φ
  have hh := isIso_valuesToDerived_app ι d hP hd hE hres
  have h₂' : (kInjectiveDerived F).map (Q.map ((totalisation (truncatedCoresolution ι d)).map φ)) ≫
      inv ((valuesToDerived ι F d).app L) = inv ((valuesToDerived ι F d).app K) ≫
        Q.map (T.map φ) := by
    rw [IsIso.comp_inv_eq, Category.assoc, h₂, IsIso.inv_hom_id_assoc]
  simp only [topDegreeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    Iso.app_inv, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc]
  rw [← Functor.map_comp_assoc _ ((kInjectiveDerived F).map _), h₂', Functor.map_comp_assoc]
  rw [reassoc_of% h₃, reassoc_of% h₄]
  erw [h₅]

end DerivedCategory
