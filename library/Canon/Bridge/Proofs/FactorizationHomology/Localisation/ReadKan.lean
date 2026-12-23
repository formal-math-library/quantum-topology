/-
Left Kan extensions from the disks read as universal cocones with an action of paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Converse
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Determined

/-!
# The value of a left Kan extension at a small surface

* `SliceReading.congr`: a reading of data is one of equal data.
* `isUniversal_pathCocone_sliceReading`: over an object that is not large, a universal cocone on
  data equal to those of chosen values reads as a universal cocone with an action of paths.
* `diskEnd`, `surfaceSliceReading`: the data of a disk algebra on the disks over a surface and
  their reading by the functor read from it.
* `isUniversal_readCocone`: the cocone of a map that is the disk algebra on the disks and makes a
  colimit cocone at a small surface reads as a universal cocone with an action of paths.
* `exists_isUniversal_of_isLeftKanExtendedAt`,
  `isUniversal_pathCocone_surface`: this for left Kan extensions and for
  factorization homology functors.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure CellMap

/-- A reading of data is one of equal data. -/
def SliceReading.congr {C : Type (w + 2)} [Category.{w + 1} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop} {k : Type w}
    [CommRing k] {F : DiskFunctor.{w, w + 1} hC P} {K : SSet.{w + 2}} {L : F.LinearStructure k}
    {Large : C → Prop} {hP : ∀ D : {D : C // P D}, ¬ Large D.1} {M : C} {T T' : CellMap k K}
    (R : SliceReading L Large hP M T) (h : T = T') : SliceReading L Large hP M T' where
  vertex := R.vertex
  vertex_bijective := R.vertex_bijective
  obj_vertex := by subst h; exact R.obj_vertex
  edge := R.edge
  map_edge := by subst h; exact R.map_edge
  triangle := by subst h; exact R.triangle
  induction := R.induction

section General

open OperadicNerve

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  {k : Type w} [CommRing k] {Q : Set ((OperadicNerve U hC) _⦋0⦌)} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N) (pick : ∀ M, L.Pick Large M)
  (hP : ∀ D : {D : C // P D}, ¬ Large D.1)
  (hpick : ∀ D : {D : C // P D}, pick D.1 = Pick.taut D (hP D)) (hF : F.IsStrictId)
  (hQ : ∀ N, pt U hC N ∈ Q ↔ P N) {M : C}
  {m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌} (hm : m.1 = pt U hC M)

/-- Over an object that is not large, a universal cocone on data equal to those of chosen values
reads as a universal cocone with an action of paths. -/
theorem isUniversal_pathCocone_sliceReading (hM : ¬ Large M) {T : CellMap k (fullOver Q m)}
    (hT : (sliceData Q m (linearData hL pick)).comap (endAt _ 0) = T) {E : Pr.{w, w, w + 1} k}
    {H : EdgeCocone T (PrOp.Fam.single E)} (hH : H.IsUniversal) :
    L.IsUniversal (D := asPresentable E)
      (((sliceReading hinj (linearData hL pick) hP
        (fun D => hpick D ▸ extendsCocone_linearData hL pick hP hpick hF D.1) hQ hm).congr
          hT).pathCocone H hF) := by
  subst hT
  have e : sliceData Q m (linearData hL pick) =
      CellMap.ofHom ((subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫
        (linearData hL pick).toUnderlying U) ≫ (underlying (PrOp.proj k)).ι) := by
    rw [Category.assoc, LinearData.toUnderlying_ι]
  have hU : (sliceData Q m (linearData hL pick)).IsUnary := e ▸ isUnary_ofHom_ι _
  have hx : SSet.ι₁ ≫ subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫
      (linearData hL pick).toUnderlying U =
        SSet.const (((linearData hL pick).toUnderlying U).app (op ⦋0⦌) m) := by
    rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp]
  have h₁ := CellMap.exists_const _ hx
  rw [← e] at h₁
  rw [show (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj
      (((linearData hL pick).toUnderlying U).app (op ⦋0⦌) m) = single (pick M).value by
    rw [← underPoint_eq hinj hm]
    exact obj_toUnderlying hinj (linearData hL pick) M] at h₁
  exact SliceReading.isUniversal_pathCocone _ hF hM
    (SliceReading.readsOfHEq _ (pick M) ((sliceData Q m (linearData hL pick)).cocone hU h₁)
      (cocone_sliceData_leg hinj _ hQ hm (extendsCocone_linearData hL pick hP hpick hF M) hU h₁)
      (cocone_sliceData_cell hinj _ hQ hm (extendsCocone_linearData hL pick hP hpick hF M) hU h₁))
    hH

end General

variable {k : Type w} [CommRing k] {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}

/-- The disks over a surface. -/
abbrev disksOver (M : Surface.{w + 1} false) : SSet.{w + 2} :=
  (subcomplexOver (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false) (Mfld2Op.vertex M) :
    SSet.{w + 2})

/-- The data of a map on the disks at the disks over a surface. -/
abbrev diskEnd (A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k)
    (M : Surface.{w + 1} false) : CellMap k (disksOver M) :=
  CellMap.ofHom ((Disk2Op.{w + 1} false false).fromPreimage _ ≫ A)

/-- The data at the disks over a surface of chosen values are those of the disk algebra. -/
theorem comap_sliceData_eq_diskEnd (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    (pick : ∀ M, (diskReadingLinear hA).Pick IsLargeSurface.{w + 1, w} M)
    (hpick : ∀ M : {M : Surface.{w + 1} false // M.IsDiskUnion false},
      pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2))
    (M : Surface.{w + 1} false) :
    (sliceData {S : (Mfld2Op.{w + 1} false).1 _⦋0⦌ |
          ∀ i, Surface.IsDiskUnion false ((OperadicNerve.family S).2 i)} (Mfld2Op.vertex M)
        (linearData (fun {_ _} => isLargeSurface_of_hom) pick)).comap (endAt _ 0) =
      diskEnd A M := by
  refine (ofHom_comp _ _).symm.trans (congrArg CellMap.ofHom ?_)
  refine Eq.trans ?_ (ι₀_subcomplexOverCocone_comp (Mfld2Op.vertex M)
    (restrict_toUnderlying_eq (isStrictId_diskReading hA) pick hpick A
      (imageTri_eq_sideTriangle_diskReading hA)))
  exact congrArg (SSet.ι₀ ≫ ·) (((congrArg (_ ≫ ·) (LinearData.toUnderlying_ι _).symm)).trans
    (Category.assoc _ _ _).symm)

/-- The reading of a disk algebra at the disks over a surface. -/
def surfaceSliceReading (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    (M : Surface.{w + 1} false) :
    SliceReading (diskReadingLinear hA) IsLargeSurface.{w + 1, w}
      (fun D => not_isLargeSurface_of_isDiskUnion D.2) M (diskEnd A M) :=
  (sliceReading (fun {_ _} f => Surface.injective_forget_false_map f)
    (linearData (fun {_ _} => isLargeSurface_of_hom) (exists_pick (diskReadingLinear hA)).choose)
    (fun D => not_isLargeSurface_of_isDiskUnion D.2)
    (fun D => (exists_pick (diskReadingLinear hA)).choose_spec D ▸
      extendsCocone_linearData (fun {_ _} => isLargeSurface_of_hom) _
        (fun D => not_isLargeSurface_of_isDiskUnion D.2)
        (exists_pick (diskReadingLinear hA)).choose_spec (isStrictId_diskReading hA) D.1)
    pt_mem_disks_iff
    (rfl : (Mfld2Op.vertex M).1 = _)).congr
      (comap_sliceData_eq_diskEnd hA _ (exists_pick (diskReadingLinear hA)).choose_spec M)

variable (hA : IsDiskAlgebra false false (PrOp.proj k) A) {M : Surface.{w + 1} false}

/-- A universal cocone on the data at the disks over a small surface reads as a universal cocone
with an action of paths. -/
theorem isUniversal_pathCocone_surface (hM : Small.{w} M) {T : CellMap k (disksOver M)}
    (hT : diskEnd A M = T) {E : Pr.{w, w, w + 1} k} {H : EdgeCocone T (PrOp.Fam.single E)}
    (hH : H.IsUniversal) :
    (diskReadingLinear hA).IsUniversal (D := asPresentable E)
      (((surfaceSliceReading hA M).congr hT).pathCocone H (isStrictId_diskReading hA)) := by
  subst hT
  exact isUniversal_pathCocone_sliceReading (fun {_ _} f => Surface.injective_forget_false_map f)
    (fun {_ _} => isLargeSurface_of_hom) (exists_pick (diskReadingLinear hA)).choose
    (fun D => not_isLargeSurface_of_isDiskUnion D.2)
    (exists_pick (diskReadingLinear hA)).choose_spec (isStrictId_diskReading hA) pt_mem_disks_iff
    rfl (not_not.2 hM)
    (comap_sliceData_eq_diskEnd hA _ (exists_pick (diskReadingLinear hA)).choose_spec M) hH

section Map

variable (Φ : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶ PrOp.{w} k)
  (hres : disksInSurfaces.ι ≫ Φ = (Disk2Op.{w + 1} false false).fromPreimage _ ≫ A)

/-- The data of a map on surfaces at the cylinder on the disks over a surface. -/
abbrev surfaceData (M : Surface.{w + 1} false) : CellMap k (disksOver M ⊗ Δ[1]) :=
  CellMap.ofHom (subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
    (Mfld2Op.vertex M) ≫ Φ)

include hres in
/-- At the lower end the data of a map on surfaces are those of the disk algebra. -/
theorem diskEnd_eq_comap_surfaceData :
    diskEnd A M = (surfaceData Φ M).comap (endAt _ 0) := by
  refine Eq.trans (congrArg CellMap.ofHom ?_) (ofHom_comp _ _)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  change _ = (SSet.ι₀ ≫ _) ≫ Φ
  rw [ι₀_subcomplexOverCocone, ← subcomplexOverForget_ι, Category.assoc]
  exact (congrArg (subcomplexOverForget _ _ _ ≫ ·) hres.symm)

variable {Φ} {E : Pr.{w, w, w + 1} k} (hU : (surfaceData Φ M).IsUnary)
  (h₁ : (surfaceData Φ M).comap (endAt _ 1) = CellMap.constData _ (PrOp.Fam.single E))

/-- The cocone with an action of paths of a map on surfaces at a surface. -/
abbrev readCocone : (diskReading hA).PathCocone M E.carrier :=
  ((surfaceSliceReading hA M).congr (diskEnd_eq_comap_surfaceData Φ hres)).pathCocone
    ((surfaceData Φ M).cocone hU h₁) (isStrictId_diskReading hA)

include hres in
/-- A map on surfaces that is the disk algebra on the disks and makes a colimit cocone at a small
surface reads there as a universal cocone with an action of paths. -/
theorem isUniversal_readCocone (hM : Small.{w} M)
    {h : disksOver M ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌}
    (hh : h ≫ (underlying (PrOp.proj k)).ι =
      subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
        (Mfld2Op.vertex M) ≫ Φ)
    (hE : (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj x = PrOp.Fam.single E)
    (hx : IsColimitCocone h x) :
    (diskReadingLinear hA).IsUniversal (D := asPresentable E) (readCocone hA hres hU h₁) := by
  refine isUniversal_pathCocone_surface hA hM (diskEnd_eq_comap_surfaceData Φ hres) ?_
  have key : ∀ {D : CellMap k (disksOver M ⊗ Δ[1])} (hU : D.IsUnary)
      (h₁ : D.comap (endAt _ 1) = CellMap.constData _ (PrOp.Fam.single E)),
      CellMap.ofHom (h ≫ (underlying (PrOp.proj k)).ι) = D → (D.cocone hU h₁).IsUniversal := by
    rintro D hU h₁ rfl
    exact isUniversal_of_isColimitCocone h h₁ hE hx
  exact key hU h₁ (congrArg CellMap.ofHom hh)

include hres in
/-- A map whose cocone at a small surface is, in the part over the one-point set, a colimit cocone
reads there as a universal cocone with an action of paths at its value. -/
theorem exists_isUniversal_readCocone (hM : Small.{w} M)
    (h : disksOver M ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
    {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌}
    (hh : h ≫ (underlying (PrOp.proj k)).ι =
      subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
        (Mfld2Op.vertex M) ≫ Φ)
    (hxv : x.1 = Φ.app (op ⦋0⦌) (Mfld2Op.vertex M)) (hx : IsColimitCocone h x) :
    ∃ (E : Pr.{w, w, w + 1} k) (hU : (surfaceData Φ M).IsUnary)
      (h₁ : (surfaceData Φ M).comap (endAt _ 1) = CellMap.constData _ (PrOp.Fam.single E)),
      (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj x = PrOp.Fam.single E ∧
      (diskReadingLinear hA).IsUniversal (D := asPresentable E) (readCocone hA hres hU h₁) := by
  let X := (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj x
  have hX : X.1 = 1 := ((Category.id_comp (underlying (PrOp.proj.{w} k)).ι) ▸
    isUnary_ofHom_ι (𝟙 (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))).card_obj x
  obtain ⟨E, hE⟩ : ∃ E, X = PrOp.Fam.single E := ⟨_, eq_single_member hX⟩
  have e₁ : SSet.ι₁ ≫ h = SSet.const x := by
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hh, ← Category.assoc,
      ι₁_subcomplexOverCocone, const_comp, const_comp]
    exact congrArg SSet.const hxv.symm
  have e : CellMap.ofHom (h ≫ (underlying (PrOp.proj k)).ι) = surfaceData Φ M :=
    congrArg CellMap.ofHom hh
  have hU : (surfaceData Φ M).IsUnary := e ▸ isUnary_ofHom_ι h
  have h₁ : (surfaceData Φ M).comap (endAt _ 1) = CellMap.constData _ (PrOp.Fam.single E) := by
    rw [← e, ← hE]
    exact CellMap.exists_const h e₁
  exact ⟨E, hU, h₁, hE, isUniversal_readCocone hA hres hU h₁ hM hh hE hx⟩

end Map

/-- A map on the operad of surfaces that is the disk algebra on the disks and is at a small
surface a left Kan extension from the disks reads there as a universal cocone with an action of
paths at its value. -/
theorem exists_isUniversal_of_isLeftKanExtendedAt (hM : Small.{w} M)
    {F : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    (hres : (Disk2Op.{w + 1} false false).ι ≫ F = A)
    (hF : IsLeftKanExtendedAt (PrOp.proj k) (Mfld2Op.{w + 1} false).2
      (Disk2Op.{w + 1} false false) F (Mfld2Op.vertex M)) :
    ∃ (E : Pr.{w, w, w + 1} k)
      (hU : (surfaceData ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) M).IsUnary)
      (h₁ : (surfaceData ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) M).comap (endAt _ 1) =
        CellMap.constData _ (PrOp.Fam.single E)),
      F.app (op ⦋0⦌) (Mfld2Op.vertex M).1 = PrOp.pt E ∧
      (diskReadingLinear hA).IsUniversal (D := asPresentable E)
        (readCocone hA (Φ := (underlying (Mfld2Op.{w + 1} false).2).ι ≫ F)
          (by rw [← hres, Subcomplex.fromPreimage_ι_assoc]) hU h₁) := by
  obtain ⟨h, x, hh, hxv, hx⟩ := hF
  obtain ⟨E, hU, h₁, hE, huniv⟩ := exists_isUniversal_readCocone hA
    (Φ := (underlying (Mfld2Op.{w + 1} false).2).ι ≫ F)
    (by rw [← hres, Subcomplex.fromPreimage_ι_assoc]) hM h hh hxv hx
  exact ⟨E, hU, h₁, hxv.symm.trans ((PrOp.vertex_family _).symm.trans
    (congrArg PrOp.vertex (((CellMap.obj_eq_family _ x).trans
      (congrArg (fun f => PrOp.family (f.app (op ⦋0⦌) x))
        (CellMap.toHom_ofHom _))).symm.trans hE))), huniv⟩

end FactorizationHomology.Bridge

end
