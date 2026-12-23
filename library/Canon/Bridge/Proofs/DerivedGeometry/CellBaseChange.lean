import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.JointResolution
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellFibration

/-!
# Base change of cells attached along cycles

Let `f : P → R` be a map of semifree algebras and attach cells to `P` along cycles `z`, and to `R`
along their images.  The square of the four algebras is a pushout in the infinity-category of dg
algebras: maps out of the corner are strictly pairs of maps that agree on `P`, and restriction
along cells is a Kan fibration.  For `P` the polynomial algebra and `z` its variables this is the
square of the derived fibre over zero.

## Main results

* `DerivedGeometry.isPullback_eHomWhiskerRight_cellBaseChange`: the pullback of mapping objects.
* `DerivedGeometry.isPushoutSquare_cellBaseChange`: the pushout square.
* `DerivedGeometry.exists_isStronglyInitial_cellBaseChange`: the colimit of every span equivalent
  to the span of the cells and `f`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory Limits SSet InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Precomposition in the enriched category is composition of the underlying maps. -/
theorem mapsUnderFormsEquiv_eHomWhiskerRight {X Y T : (semifreeAlgebras k).Obj} (g : X.1 ⟶ Y.1)
    (d : SimplexCategoryᵒᵖ) (φ : (sHom Y T).obj d) :
    mapsUnderFormsEquiv X.1 T.1 d ((eHomWhiskerRight SSet (homOfMap g) T).app d φ) =
      g ≫ mapsUnderFormsEquiv Y.1 T.1 d φ := by
  have e : (eHomWhiskerRight SSet (homOfMap g) T).app d φ =
      (CoherentNerve.sPrecomp (homOfMap g) T).app d φ :=
    congrArg (fun y => (sHomComp X Y T).app d (y, φ))
      (NatTrans.naturality_apply (eHomEquiv SSet (homOfMap g)) (d.unop.const ⦋0⦌ 0).op PUnit.unit)
  rw [e]
  exact mapsUnderFormsEquiv_sPrecomp g d φ

/-- A square of maps of dg algebras through which pairs of maps factor uniquely gives a pullback
of mapping objects. -/
theorem isPullback_eHomWhiskerRight_algebras {A B C D : (semifreeAlgebras k).Obj}
    {i : A.1 ⟶ B.1} {g : A.1 ⟶ C.1} {p : B.1 ⟶ D.1} {q : C.1 ⟶ D.1} (w : i ≫ p = g ≫ q)
    (T : (semifreeAlgebras k).Obj)
    (huniv : ∀ (S : CommDGAlgCat.{u} k) (x : B.1 ⟶ S) (y : C.1 ⟶ S), i ≫ x = g ≫ y →
      ∃! h : D.1 ⟶ S, p ≫ h = x ∧ q ≫ h = y) :
    IsPullback (eHomWhiskerRight SSet (homOfMap p) T) (eHomWhiskerRight SSet (homOfMap q) T)
      (eHomWhiskerRight SSet (homOfMap i) T) (eHomWhiskerRight SSet (homOfMap g) T) := by
  refine IsPullback.of_forall_isPullback_app fun d =>
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy => ?_, fun a b hab => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    apply (mapsUnderFormsEquiv A.1 T.1 d).injective
    refine (mapsUnderFormsEquiv_eHomWhiskerRight i d _).trans (Eq.trans ?_
      (mapsUnderFormsEquiv_eHomWhiskerRight g d _).symm)
    exact (congrArg (i ≫ ·) (mapsUnderFormsEquiv_eHomWhiskerRight p d φ)).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans (Category.assoc _ _ _))).trans
        (congrArg (g ≫ ·) (mapsUnderFormsEquiv_eHomWhiskerRight q d φ)).symm)
  · apply (mapsUnderFormsEquiv D.1 T.1 d).injective
    refine (huniv _ _ _ ?_).unique
      ⟨(mapsUnderFormsEquiv_eHomWhiskerRight p d x).symm,
        (mapsUnderFormsEquiv_eHomWhiskerRight q d x).symm⟩
      ⟨(mapsUnderFormsEquiv_eHomWhiskerRight p d y).symm.trans
          (congrArg (mapsUnderFormsEquiv _ T.1 d) hxy.1.symm),
        (mapsUnderFormsEquiv_eHomWhiskerRight q d y).symm.trans
          (congrArg (mapsUnderFormsEquiv _ T.1 d) hxy.2.symm)⟩
    rw [mapsUnderFormsEquiv_eHomWhiskerRight, mapsUnderFormsEquiv_eHomWhiskerRight,
      ← Category.assoc, ← Category.assoc, w]
  · have e := congrArg (mapsUnderFormsEquiv A.1 T.1 d) hab
    rw [mapsUnderFormsEquiv_eHomWhiskerRight, mapsUnderFormsEquiv_eHomWhiskerRight] at e
    obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := huniv _ _ _ e
    refine ⟨(mapsUnderFormsEquiv D.1 T.1 d).symm h, ?_, ?_⟩
    · apply (mapsUnderFormsEquiv B.1 T.1 d).injective
      exact (mapsUnderFormsEquiv_eHomWhiskerRight p d _).trans
        ((congrArg (p ≫ ·) (Equiv.apply_symm_apply _ _)).trans h₁)
    · apply (mapsUnderFormsEquiv C.1 T.1 d).injective
      exact (mapsUnderFormsEquiv_eHomWhiskerRight q d _).trans
        ((congrArg (q ≫ ·) (Equiv.apply_symm_apply _ _)).trans h₂)

variable [Algebra ℚ k]

section

variable (P : (semifreeAlgebras k).Obj) {ι : Type u} (n : ι → ℕ) (z : ι → P.1.obj.carrier)
  (hz : ∀ i, z i ∈ P.1.obj.deg ((n i : ℤ) - 1)) (hdz : ∀ i, P.1.obj.d (z i) = 0)

/-- The extension of `P` by cells along the cycles `z`. -/
noncomputable abbrev cellsObj : (semifreeAlgebras k).Obj :=
  ⟨(CellExtension.ofCycles P.1 n z hz hdz).total, CellExtension.isSemifree_total _ P.2⟩

variable {P} {R : (semifreeAlgebras k).Obj} (f : P.1 ⟶ R.1)

/-- The cells attached to `R` along the images of the cycles. -/
noncomputable abbrev imageCells : CellExtension R.1 :=
  CellExtension.ofCycles R.1 n (fun i => f.hom.toAlgHom (z i)) (fun i => f.hom.map_mem (hz i))
    fun i => (f.hom.map_d (z i)).symm.trans ((congrArg _ (hdz i)).trans (map_zero _))

/-- The extension of `R` by cells along the images of the cycles. -/
noncomputable abbrev baseChangeObj : (semifreeAlgebras k).Obj :=
  ⟨(imageCells n z hz hdz f).total, CellExtension.isSemifree_total _ R.2⟩

/-- The inclusion of `P` in its cells. -/
noncomputable abbrev cellsIncl : P ⟶ cellsObj P n z hz hdz :=
  homOfMap (CellExtension.ofCycles P.1 n z hz hdz).incl

/-- The inclusion of `R` in the corner. -/
noncomputable abbrev baseChangeInl : R ⟶ baseChangeObj n z hz hdz f :=
  homOfMap (imageCells n z hz hdz f).incl

/-- The map of the cells of `P` to the cells of `R`. -/
noncomputable def cellsMap : (cellsObj P n z hz hdz).1 ⟶ (baseChangeObj n z hz hdz f).1 :=
  CellExtension.liftCycles (S := (imageCells n z hz hdz f).total) n z hz hdz
    (f ≫ (imageCells n z hz hdz f).incl) (y := (imageCells n z hz hdz f).gen)
    ((imageCells n z hz hdz f).gen_mem) fun i =>
      (imageCells n z hz hdz f).d_gen i

/-- The square commutes. -/
theorem incl_cellsMap : (CellExtension.ofCycles P.1 n z hz hdz).incl ≫ cellsMap n z hz hdz f =
    f ≫ (imageCells n z hz hdz f).incl := by
  delta cellsMap CellExtension.liftCycles
  exact CellExtension.incl_lift _ _ _

theorem cellsIncl_comp : cellsIncl n z hz hdz ≫ homOfMap (cellsMap n z hz hdz f) =
    homOfMap f ≫ baseChangeInl n z hz hdz f :=
  (homOfMap_comp _ _).symm.trans ((congrArg homOfMap (incl_cellsMap n z hz hdz f)).trans
    (homOfMap_comp _ _))

/-- Pairs of maps that agree on `P` are the maps out of the corner. -/
theorem existsUnique_hom_baseChange {T : CommDGAlgCat.{u} k}
    (x : (cellsObj P n z hz hdz).1 ⟶ T) (y : R.1 ⟶ T)
    (e : (CellExtension.ofCycles P.1 n z hz hdz).incl ≫ x = f ≫ y) :
    ∃! h : (baseChangeObj n z hz hdz f).1 ⟶ T, cellsMap n z hz hdz f ≫ h = x ∧
      (imageCells n z hz hdz f).incl ≫
          h = y := by
  let E := CellExtension.ofCycles P.1 n z hz hdz
  let E' := imageCells n z hz hdz f
  have hgen : ∀ i, (cellsMap n z hz hdz f).hom.toAlgHom (E.gen i) = E'.gen i := fun i => by
    delta cellsMap CellExtension.liftCycles
    exact CellExtension.lift_gen _ _ _ i
  let h : E'.total ⟶ T := CellExtension.liftCycles n _ _ _ y
    (y := fun i => x.hom.toAlgHom (E.gen i)) (fun i => x.hom.map_mem (E.gen_mem i)) fun i => by
      rw [← x.hom.map_d, CellExtension.ofCycles_d_gen]
      exact congrArg (fun g : P.1 ⟶ T => g.hom.toAlgHom (z i)) e
  have hi : E'.incl ≫ h = y := CellExtension.incl_lift (E := E') _ _ _
  have hg : ∀ i, h.hom.toAlgHom (E'.gen i) = x.hom.toAlgHom (E.gen i) := fun i =>
    CellExtension.lift_gen (E := E') _ _ _ i
  refine ⟨h, ⟨?_, hi⟩, ?_⟩
  · refine CellExtension.hom_ext (E := E) ?_ fun i => ?_
    · rw [← Category.assoc]
      exact ((congrArg (· ≫ h) (incl_cellsMap n z hz hdz f)).trans
        ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) hi))).trans e.symm
    · exact (congrArg h.hom.toAlgHom (hgen i)).trans (hg i)
  · rintro h' ⟨hx, hy⟩
    refine CellExtension.hom_ext (E := E') (hy.trans hi.symm) fun i => ?_
    exact (congrArg h'.hom.toAlgHom (hgen i)).symm.trans
      ((congrArg (fun g : E.total ⟶ T => g.hom.toAlgHom (E.gen i)) hx).trans (hg i).symm)

/-- The maps out of the corner form a pullback of mapping objects. -/
theorem isPullback_eHomWhiskerRight_cellBaseChange (T : (semifreeAlgebras k).Obj) :
    IsPullback (eHomWhiskerRight SSet (homOfMap (cellsMap n z hz hdz f)) T)
      (eHomWhiskerRight SSet (baseChangeInl n z hz hdz f) T)
      (eHomWhiskerRight SSet (cellsIncl n z hz hdz) T)
      (eHomWhiskerRight SSet (homOfMap f) T) :=
  isPullback_eHomWhiskerRight_algebras (B := cellsObj P n z hz hdz)
    (D := baseChangeObj n z hz hdz f) (incl_cellsMap n z hz hdz f) T
    fun _ x y e => existsUnique_hom_baseChange n z hz hdz f x y e

/-- Restriction along the cells is a Kan fibration of mapping objects. -/
theorem fibration_eHomWhiskerRight_cellsIncl (T : (semifreeAlgebras k).Obj) :
    Fibration (eHomWhiskerRight SSet (cellsIncl n z hz hdz) T) := by
  rw [cellsIncl, eHomWhiskerRight_homOfMap]
  exact fibration_mapsPrecomp_ofCycles n z hz hdz T.1

/-- **Cells base change along pushout squares.** The square of the cells of `P` and of `R` is a
pushout square of the infinity-category of dg algebras. -/
theorem isPushoutSquare_cellBaseChange :
    IsPushoutSquare
      ((unitSquareTriangle 0 1).map
        (CoherentNerve.strictSquare (CoherentNerve.squareOf (cellsIncl_comp n z hz hdz f))))
      ((unitSquareTriangle 1 0).map
        (CoherentNerve.strictSquare (CoherentNerve.squareOf (cellsIncl_comp n z hz hdz f)))) :=
  have : ∀ X Y : (semifreeAlgebras k).Obj, KanComplex (sHom X Y) := fun X Y =>
    kanComplex_mapsUnderForms Y.1 X.2
  CoherentNerve.isPushoutSquare_strictSquare _
    (fun T => by
      rw [CoherentNerve.squareOf_first, CoherentNerve.squareOf_second,
        CoherentNerve.squareOf_third, CoherentNerve.squareOf_fourth]
      exact isPullback_eHomWhiskerRight_cellBaseChange n z hz hdz f T)
    fun T => by
      rw [CoherentNerve.squareOf_first]
      exact fibration_eHomWhiskerRight_cellsIncl n z hz hdz T

/-- The span of `P → P[e] → e'` and `f` has a colimit when `P[e] → e'` is invertible. -/
theorem exists_isStronglyInitial_cellBaseChange {A : (semifreeAlgebras k).Obj}
    {r : cellsObj P n z hz hdz ⟶ A}
    (hr : InvertsEdge (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (ComposableArrows.mk₁ r))
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶
      SimplicialNerve (semifreeAlgebras k).Obj)
    (hl : pushout.inl _ _ ≫ σ = CoherentNerve.edgeMap (cellsIncl n z hz hdz ≫ r))
    (hf : pushout.inr _ _ ≫ σ = CoherentNerve.edgeMap (homOfMap f)) :
    ∃ s : (altSlice σ) _⦋0⦌, IsStronglyInitial s :=
  have : ∀ X Y : (semifreeAlgebras k).Obj, KanComplex (sHom X Y) := fun X Y =>
    kanComplex_mapsUnderForms Y.1 X.2
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  CoherentNerve.exists_isStronglyInitial_span (cellsIncl_comp n z hz hdz f)
    (isPullback_eHomWhiskerRight_cellBaseChange n z hz hdz f)
    (fibration_eHomWhiskerRight_cellsIncl n z hz hdz) hr σ hl hf

end

end DerivedGeometry
