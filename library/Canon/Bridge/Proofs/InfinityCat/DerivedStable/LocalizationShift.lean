import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.InfinityCat.DerivedCategory.Proofs.Rectification
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.Proofs.LocalizationValue
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Shifts in a localisation of complexes at quasi-isomorphisms

The homotopy category of a localisation of the nerve of complexes at quasi-isomorphisms is the
derived category.  When the abelian category is Grothendieck, complexes that differ by the shift
by `n` in the derived category go to objects that differ by `n` suspensions.

See more: Lurie, *Higher algebra*, Section 1.3.5.

## Main results

* `InfinityCat.exists_derived_equivalence_of_isLocalizationAt`: the equivalence, which is additive.
* `InfinityCat.isShift_app_of_derived_iso`,
  `InfinityCat.nonempty_iso_app_shift_of_isShift`: shifts go to suspensions.
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory EnrichedDGCategory ZeroObject
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

namespace DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A]

/-- Objects with complexes isomorphic in the derived category are isomorphic. -/
theorem nonempty_hoObj_iso_of_derived_iso {x y : (derivedInfinityCategory A) _⦋0⦌}
    (e : DerivedCategory.Q.obj (complexOf x) ≅ DerivedCategory.Q.obj (complexOf y)) :
    Nonempty (hoObj x ≅ hoObj y) :=
  ⟨(toDerived A).preimageIso (toDerivedObjIso x ≪≫ e ≪≫ (toDerivedObjIso y).symm)⟩

/-- The complex of a zero object is zero in the derived category. -/
theorem isZero_Q_obj_complexOf {o : (derivedInfinityCategory A) _⦋0⦌}
    (ho : IsZeroVertex (derivedInfinityCategory A) o) :
    IsZero (DerivedCategory.Q.obj (complexOf o)) := by
  have := quasicategory_derivedInfinityCategory A
  refine IsZero.of_iso ?_ (toDerivedObjIso o).symm
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨f, hf⟩ := (toDerived A).map_surjective
    (0 : (toDerived A).obj (hoObj o) ⟶ (toDerived A).obj (hoObj o))
  refine ((toDerived A).map_id (hoObj o)).symm.trans (Eq.trans ?_ hf)
  exact congrArg (toDerived A).map ((isZero_hoObj ho).eq_of_src (𝟙 (hoObj o)) f)

/-- Every object has a suspension whose complex is the shift by one. -/
theorem exists_isSuspension_derived_iso (x : (derivedInfinityCategory A) _⦋0⦌) :
    ∃ y, IsSuspension (derivedInfinityCategory A) x y ∧
      Nonempty (DerivedCategory.Q.obj (complexOf y) ≅
        (DerivedCategory.Q.obj (complexOf x))⟦(1 : ℤ)⟧) := by
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨o, ho⟩ := (isStableCategory_derivedInfinityCategory A).exists_zero
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal o).2 ho.2).nonempty_edge x
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
  obtain ⟨z, htop, h₀₁, hpo, hcorner⟩ := exists_cofibreSquare g φ hφ
  have hx : z.app _ (unitSquareVertex 0 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
      ((congrArg _ htop).trans g.src_eq)
  have ho' : z.app _ (unitSquareVertex 1 0) = o :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg _ htop).trans g.tgt_eq)
  refine ⟨_, hx ▸ isSuspension_of_square z h₀₁ (ho'.symm ▸ ho) hpo, ?_⟩
  let K : CochainComplex A ℤ := reindexUp A (ofUp 0)
  let a := CochainComplex.spanApex.homotopyEquivCone φ (0 : complexOf x ⟶ K)
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A _).map a.hom)) :=
    have : IsIso ((HomotopyCategory.quotient A _).map a.hom) :=
      (HomotopyCategory.isoOfHomotopyEquiv a).isIso_hom
    inferInstance
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ)
  have hT : IsIso T.mor₃ := (Triangle.isZero₂_iff_isIso₃ T
    (DerivedCategory.mappingCone_triangle_distinguished φ)).1 (isZero_Q_obj_complexOf ho)
  exact ⟨DerivedCategory.Q.mapIso (eqToIso (congrArg (reindexUp A) hcorner) ≪≫ upIso _) ≪≫
    ((DerivedCategory.quotientCompQhIso A).app _).symm ≪≫
    (asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A _).map a.hom))).symm ≪≫
    (DerivedCategory.quotientCompQhIso A).app _ ≪≫
    DerivedCategory.Q.mapIso (mappingConeLiftIso φ (-0)
      ((isZero_zero (CochainComplex A ℤ)).of_iso (upIso 0))) ≪≫
    @asIso _ _ _ _ T.mor₃ hT⟩

/-- An object whose complex is the iterated shift is an iterated suspension. -/
theorem isIteratedSuspension_of_derived_iso (m : ℕ) {x y : (derivedInfinityCategory A) _⦋0⦌}
    (e : DerivedCategory.Q.obj (complexOf y) ≅
      (DerivedCategory.Q.obj (complexOf x))⟦(m : ℤ)⟧) :
    IsIteratedSuspension (derivedInfinityCategory A) m x y := by
  induction m generalizing x with
  | zero => exact nonempty_hoObj_iso_of_derived_iso (e ≪≫ (shiftFunctorZero _ ℤ).app _).symm
  | succ m ih =>
    obtain ⟨z, hz, ⟨i⟩⟩ := exists_isSuspension_derived_iso x
    exact ⟨z, hz, ih (e ≪≫ (shiftFunctorAdd' (DerivedCategory A) (1 : ℤ) (m : ℤ) _
      (by push_cast; ring)).app _ ≪≫ (shiftFunctor _ (m : ℤ)).mapIso i.symm)⟩

/-- An object whose complex is the shift by `n` is the shift by `n`. -/
theorem isShift_of_derived_iso {n : ℤ} {x y : (derivedInfinityCategory A) _⦋0⦌}
    (e : DerivedCategory.Q.obj (complexOf y) ≅ (DerivedCategory.Q.obj (complexOf x))⟦n⟧) :
    IsShift (derivedInfinityCategory A) n x y := by
  match n with
  | .ofNat m => exact isIteratedSuspension_of_derived_iso m e
  | .negSucc m =>
    exact isIteratedSuspension_of_derived_iso (m + 1)
      (((shiftFunctorCompIsoId (DerivedCategory A) (Int.negSucc m) ((m + 1 : ℕ) : ℤ)
        (by omega)).app _).symm ≪≫ (shiftFunctor _ ((m + 1 : ℕ) : ℤ)).mapIso e.symm)

end DerivedHo

open DerivedHo CobordismGeneral.Localisation

/-- The derived infinity-category is a localisation of cochain complexes at quasi-isomorphisms by
a map that keeps the classes in the derived category. -/
theorem exists_isLocalizationAt_derived_iso (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w'} A] [IsGrothendieckAbelian.{w} A] :
    ∃ q : nerve (CochainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) q ∧
        ∀ K : CochainComplex A ℤ,
          Nonempty (DerivedCategory.Q.obj (complexOf (q.app (op ⦋0⦌) (ComposableArrows.mk₀ K))) ≅
            DerivedCategory.Q.obj K) := by
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨q, hq, hι⟩ :=
    exists_isLocalization_chainComplex.{w} A (isLocalizationAt_derivedOfFibrant A)
  have hq' := isLocalizationAt_mem_of_isLocalization hq
  let E := ChainComplex.cochainComplexEquivalence A
  refine ⟨nerveMap E.inverse ≫ q, isLocalizationAt_nerveMap_comp_of_deformation hq' E.inverse
    E.functor (fun X Y f (hf : QuasiIso f) => ?_)
    (fun X Y f hf => (quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf)
    E.counitIso.inv (fun a => ?_) E.unitIso.hom (fun b => ?_), fun K => ?_⟩
  · exact (quasiIso_cochainComplexEquivalence_functor_map_iff _).1
      ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (E.counitIso.app X) (E.counitIso.app Y)
        (E.counitIso.hom.naturality f).symm)).2 hf)
  · exact MorphismProperty.of_isIso (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _
  · exact MorphismProperty.of_isIso (HomologicalComplex.quasiIso A (ComplexShape.down ℤ)) _
  let M := E.inverse.obj K
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let e : Edge (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M))
      (q.app (op ⦋0⦌) (ComposableArrows.mk₀ ((R.obj M).obj : ChainComplex A ℤ))) :=
    (nerve.edgeMk (η.app M)).map q
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk e).1 (hq'.1 _ (hη M).2)
  obtain ⟨a⟩ := nonempty_iso_app_of_natEquiv hι (ComposableArrows.mk₀ (R.obj M))
  let v : (derivedInfinityCategory A) _⦋0⦌ :=
    (derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj M))
  have hqR : (nerveMap (IsFibrantComplex A).ι ≫ q).app (op ⦋0⦌) (ComposableArrows.mk₀ (R.obj M)) =
      q.app (op ⦋0⦌) (ComposableArrows.mk₀ ((R.obj M).obj : ChainComplex A ℤ)) :=
    congrArg (q.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hK : (nerveMap E.inverse ≫ q).app (op ⦋0⦌) (ComposableArrows.mk₀ K) =
      q.app (op ⦋0⦌) (ComposableArrows.mk₀ M) :=
    congrArg (q.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let b : hoObj (q.app (op ⦋0⦌) (ComposableArrows.mk₀ M)) ≅ hoObj v :=
    @asIso _ _ _ _ _ this ≪≫ eqToIso (congrArg hoObj hqR).symm ≪≫ a.symm
  have : QuasiIso (E.functor.map (η.app M)) :=
    (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη M).2
  rw [hK]
  exact ⟨(toDerivedObjIso _).symm ≪≫ (toDerived A).mapIso b ≪≫ toDerivedObjIso v ≪≫
    (asIso (DerivedCategory.Q.map (E.functor.map (η.app M)))).symm ≪≫
    DerivedCategory.Q.mapIso (E.counitIso.app K)⟩

/-- **Complexes that differ by a shift in the derived category go to objects that differ by the
same number of suspensions.** -/
theorem isShift_app_of_derived_iso {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w'} A] [IsGrothendieckAbelian.{w} A] {C : SSet.{max u v}}
    (hC : IsStableCategory C) {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {K K' : CochainComplex A ℤ} {n : ℤ}
    (e : DerivedCategory.Q.obj K' ≅ (DerivedCategory.Q.obj K)⟦n⟧) :
    IsShift C n (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K))
      (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K')) := by
  have := hC.quasicategory
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨q, hq, hQ⟩ := exists_isLocalizationAt_derived_iso.{w', w} A
  obtain ⟨T, hT, h⟩ := exists_isEquivalence_of_isLocalizationAt hq hL
  obtain ⟨a⟩ := hQ K
  obtain ⟨a'⟩ := hQ K'
  have hs := DerivedHo.isShift_of_derived_iso (a' ≪≫ e ≪≫ (shiftFunctor _ n).mapIso a.symm)
  have hsT := hs.map (F := T) fun x y hxy =>
    isSuspension_map (fun d v hc =>
      (preservesSmallColimits_iff _).1 hT.preservesSmallColimits.{max u v}
        (Λ[2, 0] : SSet.{max u v}) (fun n => inferInstance) d v hc)
      (fun v hv => hT.isZeroVertex_app hv) hxy
  exact hsT.of_iso hC (nonempty_iso_app_of_natEquiv h _).some
    (nonempty_iso_app_of_natEquiv h _).some

/-- The shift by `n` of the image of a complex is the image of the shifted complex. -/
theorem nonempty_iso_app_shift_of_isShift {A : Type u} [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] {C : SSet.{max u v}}
    (hC : IsStableCategory C) {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    {K : CochainComplex A ℤ} {n : ℤ} {y : C _⦋0⦌}
    (h : IsShift C n (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K)) y) :
    Nonempty (hoObj y ≅ hoObj (L.app (op ⦋0⦌) (ComposableArrows.mk₀ (K⟦n⟧)))) :=
  letI := HasDerivedCategory.standard A
  IsShift.nonempty_iso hC (Iso.refl _) h (isShift_app_of_derived_iso.{max u v, w} hC hL
    ((DerivedCategory.Q.commShiftIso n).app K))

/-- **The homotopy category of the localisation is the derived category**, additively. -/
theorem exists_derived_equivalence_of_isLocalizationAt {A : Type (u + 1)} [Category.{u} A]
    [Abelian A] [HasDerivedCategory.{w'} A] {C : SSet.{u + 1}} [Quasicategory C]
    {L : nerve (CochainComplex A ℤ) ⟶ C}
    (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
    [Preadditive (hoFunctor.obj C)] :
    ∃ E : DerivedCategory A ≌ hoFunctor.obj C,
      Nonempty (DerivedCategory.Q ⋙ E.functor ≅
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) ∧
      E.functor.Additive := by
  let G : CochainComplex A ℤ ⥤ hoFunctor.obj C :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  have : G.IsLocalization W := isLocalization_nerveToHo_comp hL
  let E := Localization.uniq DerivedCategory.Q G W
  refine ⟨E, ⟨Localization.compUniqFunctor _ _ W⟩, ?_⟩
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

end InfinityCat

end
