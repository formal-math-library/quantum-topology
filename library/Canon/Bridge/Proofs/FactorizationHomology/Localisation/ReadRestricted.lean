/-
The cocone of a left Kan extension at a surface as a restriction of the values on families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.MapUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.FamilyReading
import Canon.Bridge.Proofs.FactorizationHomology.Reading.FamiliesReading

/-!
# The restricted cocone of a left Kan extension

* `allTautCocone`: at a surface, the values of the morphisms of families into it, on unions of
  disks.
* `exists_isUniversal_allTautCocone`: it is universal when the map is at the small surface a left
  Kan extension from the disks.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure CellMap

/-- Equal morphisms of families with one member have the same functor. -/
theorem memb_congr {k : Type w} [CommRing k] {X X' Y Y' : PrOp.Fam.{w} k}
    {A B : Pr.{w, w, w + 1} k} (eX : X = PrOp.Fam.single A) (eX' : X' = PrOp.Fam.single A)
    (eY : Y = PrOp.Fam.single B) (eY' : Y' = PrOp.Fam.single B) {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : f ≍ f') : memb eX eY f = memb eX' eY' f' := by
  subst eX eX' eY eY'
  rw [eq_of_heq h]

/-- Equal isomorphisms of families with one member have the same components. -/
theorem membTri_congr {k : Type w} [CommRing k] {X X' Y Y' Z Z' : PrOp.Fam.{w} k}
    {A B D : Pr.{w, w, w + 1} k} (eX : X = PrOp.Fam.single A) (eX' : X' = PrOp.Fam.single A)
    (eY : Y = PrOp.Fam.single B) (eY' : Y' = PrOp.Fam.single B) (eZ : Z = PrOp.Fam.single D)
    (eZ' : Z' = PrOp.Fam.single D) {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {h : X ⟶ Z} {h' : X' ⟶ Z'} {a : h ⟶ f ≫ g} {a' : h' ⟶ f' ≫ g'} {Φ : A.carrier ⥤ B.carrier}
    (he : memb eX eY f = Φ) (he' : memb eX' eY' f' = Φ) (ef : f ≍ f') (eg : g ≍ g') (eh : h ≍ h')
    (ea : a ≍ a') (y : A.carrier) :
    (membTri eX eY eZ he a).hom.app y ≫
        eqToHom (congrArg (fun Λ : B.carrier ⥤ D.carrier => Λ.obj (Φ.obj y))
          (memb_congr eY eY' eZ eZ' eg)) =
      eqToHom (congrArg (fun Λ : A.carrier ⥤ D.carrier => Λ.obj y)
          (memb_congr eX eX' eZ eZ' eh)) ≫ (membTri eX' eY' eZ' he' a').hom.app y := by
  subst eX' eY' eZ'
  subst eX eY eZ
  obtain rfl := eq_of_heq ef
  obtain rfl := eq_of_heq eg
  obtain rfl := eq_of_heq eh
  obtain rfl := eq_of_heq ea
  simp

/-- Equal triangles have equal morphisms and isomorphisms. -/
theorem Tri.heq_of_eq {k : Type w} [CommRing k] {T T' : Tri k} (h : T = T') :
    T.hom₀₁ ≍ T'.hom₀₁ ∧ T.hom₁₂ ≍ T'.hom₁₂ ∧ T.hom₀₂ ≍ T'.hom₀₂ ∧ T.cell ≍ T'.cell := by
  subst h
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Triangles of equal morphisms and equal paths are equal. -/
theorem triangle_congr {C : Type (w + 2)} [Category.{w + 1} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {X Y Z : OperadicNerve.Fam U hC} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    {γ : Path h (f ≫ g)} {γ' : Path h' (f' ≫ g')} (hf : f = f') (hg : g = g')
    (hγ : ∀ t, γ t = γ' t) :
    OperadicNerve.triangle f g γ = OperadicNerve.triangle f' g' γ' := by
  subst hf hg
  obtain rfl : h = h' := γ.source.symm.trans ((hγ 0).trans γ'.source)
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  rfl

/-- The isomorphism of a triangle is read as that of its path and the comparison. -/
theorem membTri_readCell {C : Type (w + 2)} [Category.{w + 1} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
    {P : NervePart U hC C'} {k : Type w} [CommRing k] (D : CellMap k (P.sub : SSet.{w + 2}))
    {X Y Z : {X : C' // P.mem X}} {A B B' : Pr.{w, w, w + 1} k}
    (eX : readObj D X = PrOp.Fam.single A) (eY : readObj D Y = PrOp.Fam.single B)
    (eZ : readObj D Z = PrOp.Fam.single B') {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e h : X.1 ⟶ Z.1}
    {Φ : A.carrier ⥤ B.carrier} (he : memb eX eY (readHom D f) = Φ) (w₀ : f ≫ g = h)
    (σ : Path e h) (x : A.carrier) :
    (membTri eX eY eZ he (readCell D f g (σ.cast rfl w₀))).hom.app x =
      (oneEval eZ).map (cellApp (readPath D σ) ((oneIncl eX).obj x)) ≫
        (oneEval eZ).map (cellApp (readComp D f g h w₀) ((oneIncl eX).obj x)) ≫
          eqToHom (Functor.congr_obj ((membTriComp_eq eX eY eZ (readHom D f) (readHom D g)).trans
            (congrArg (· ⋙ memb eY eZ (readHom D g)) he)) x) := by
  refine (membTri_app _ _ _ _ _ x).trans ?_
  refine (congrArg (· ≫ _) ((membCell_app _ _ _ x).trans
    ((congrArg (fun m => (oneEval eZ).map (cellApp m _))
      (readCell_eq D w₀ _ σ (Path.Homotopic.refl _))).trans
      ((congrArg (oneEval eZ).map (cellApp_comp _ _ _)).trans
        ((oneEval eZ).map_comp _ _))))).trans ?_
  exact Category.assoc _ _ _

/-- The functor of one-member families and that of the morphisms of one-member families agree. -/
theorem single_map_eq_singleFunctor_map {C : Type (w + 2)} [Category.{w + 1} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
    (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f)) {N M : C} (f : N ⟶ M) :
    (OperadicNerve.Fam.single (U := U) (hC := hC) fun {_ _} g => hinj g).map f =
      (singleFunctor hinj).map f :=
  OperadicNerve.Fam.Hom.ofCopies_congr (funext fun _ => Subsingleton.elim _ _) rfl
    (fun _ => hinj f) (fun i i' h _ => absurd (Subsingleton.elim i i') h)
    (fun _ => hinj f) (fun i i' h _ => absurd (Subsingleton.elim i i') h)

section OfLE

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P' : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  (G : DiskFunctor.{w, w + 1} hC P')
  {P₀ : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop} (h : ∀ X, P₀ X → P' X)
  (h₀ : ∀ X : Surface.{w + 1} false, Surface.IsDiskUnion false X →
    P₀ ((singleFunctor (U := Surface.forget.{w + 1} false)
      (hC := Surface.continuous_comp.{w + 1} false) fun j => Surface.Hom.injective j).obj X))
  (V : {X : Surface.{w + 1} false // Surface.IsDiskUnion false X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ (unionRestriction (G.ofLE h) h₀).obj X)
  (e : ∀ X, (unionRestriction (G.ofLE h) h₀).obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 ((unionRestriction (G.ofLE h) h₀).obj X))
  {S : Surface.{w + 1} false} {E : Type*} [Category E]

/-- The restricted cocone, of the restricted functor. -/
abbrev restrictedCoconeLE (H : G.PathCocone (Mfld2Op.single S) E) :
    ((unionRestriction (G.ofLE h) h₀).conj V i e hie hei).PathCocone S E :=
  restrictedCocone G (fun X hX => h _ (h₀ X hX)) V i e hie hei H

variable (hS : P' (Mfld2Op.single S)) {E' : Type (w + 1)} [Category.{w} E']
  (Ψ : G.obj ⟨_, hS⟩ ⥤ E')

/-- The comparison at a morphism over the surface of the restricted cocone of morphisms into it. -/
theorem cell_restrictedCoconeLE_taut
    {D D' : {X : Surface.{w + 1} false // X.IsDiskUnion false}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ S)
    {f : D.1 ⟶ S} (w₀ : a ≫ f' = f) (x : V D) :
    ∃ q, ((restrictedCoconeLE G h h₀ V i e hie hei
        ((G.tautCocone ⟨_, hS⟩).postcomp Ψ)).cocone.cell a f' f w₀).hom.app x =
      Ψ.map ((G.mapComp (D := ⟨_, h _ (h₀ _ D.2)⟩) (D' := ⟨_, h _ (h₀ _ D'.2)⟩) (D'' := ⟨_, hS⟩)
        ((singleFunctor fun j => Surface.Hom.injective j).map a)
        ((singleFunctor fun j => Surface.Hom.injective j).map f')
        ((singleFunctor fun j => Surface.Hom.injective j).map f)
        (((singleFunctor fun j => Surface.Hom.injective j).map_comp a f').symm.trans
          (congrArg _ w₀))).hom.app ((i D).obj x)) ≫ eqToHom q :=
  ⟨_, (DiskFunctor.PathCocone.conjCell_hom_app (F := unionRestriction (G.ofLE h) h₀) V i e hei
    _ a f' f w₀ x).trans (congrArg (· ≫ _) (Category.comp_id _))⟩

end OfLE

variable {k : Type w} [CommRing k] {F : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ F))
  {M : Surface.{w + 1} false} {E : Pr.{w, w, w + 1} k}
  (eM : readObj (familiesData F) ⟨Mfld2Op.single M, trivial⟩ = PrOp.Fam.single E)

/-- The values of the morphisms into a surface, on unions of disks, carried to the value. -/
def allTautCocone : (diskReading hA).PathCocone M E.carrier :=
  restrictedCoconeLE (familiesReading F) (P₀ := IsDiskFamily.{w}) (fun _ _ => trivial)
    isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    (((familiesReading F).tautCocone ⟨Mfld2Op.single M, trivial⟩).postcomp (oneEval eM))

include hA in
/-- The categories of a union of disks are those of the restriction. -/
theorem readObj_familiesData_single (D : {D : Surface.{w + 1} false // D.IsDiskUnion false}) :
    readObj (familiesData F) ⟨Mfld2Op.single D.1, trivial⟩ =
      PrOp.Fam.single (unaryValue (diskData_proj hA) isDiskFamily_singleObj D) :=
  readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj D

/-- The functor of a morphism of unions of disks is that of the restriction. -/
theorem memb_familiesData_map {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (a : D.1 ⟶ D'.1) :
    memb (readObj_familiesData_single hA D) (readObj_familiesData_single hA D')
        (readHom (familiesData F) (X := ⟨Mfld2Op.single D.1, trivial⟩)
          (Y := ⟨Mfld2Op.single D'.1, trivial⟩)
          ((singleFunctor (hC := Surface.continuous_comp.{w + 1} false)
            (fun j => Surface.Hom.injective j)).map a)) =
      ((diskReading hA).map D D').obj ⟨a⟩ :=
  rfl

/-- The isomorphism of legs of a path. -/
theorem move_allTautCocone {D : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {f f₁ : D.1 ⟶ M} (γ : Path f f₁) (x : (diskReading hA).obj D) :
    ((allTautCocone hA eM).classMove D (Path.Homotopic.Quotient.mk γ)).hom.app x =
      (oneEval eM).map (cellApp (readPath (familiesData F)
        (X := ⟨Mfld2Op.single D.1, trivial⟩) (Y := ⟨Mfld2Op.single M, trivial⟩)
        (γ.map (continuous_singleFunctor_map (hC := Surface.continuous_comp.{w + 1} false)
          (fun j => Surface.Hom.injective j) D.1 M)))
        ((oneIncl (readObj_familiesData_single hA D)).obj x)) :=
  rfl

/-- The comparison at a morphism over the surface. -/
theorem cell_allTautCocone {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (x : (diskReading hA).obj D) :
    ∃ q, ((allTautCocone hA eM).cocone.cell a f' (a ≫ f') rfl).hom.app x =
      (oneEval eM).map (cellApp (readComp (familiesData F)
        (X := ⟨Mfld2Op.single D.1, trivial⟩) (Y := ⟨Mfld2Op.single D'.1, trivial⟩)
        (Z := ⟨Mfld2Op.single M, trivial⟩)
        ((singleFunctor (hC := Surface.continuous_comp.{w + 1} false)
          (fun j => Surface.Hom.injective j)).map a)
        ((singleFunctor fun j => Surface.Hom.injective j).map f')
        ((singleFunctor fun j => Surface.Hom.injective j).map (a ≫ f'))
        ((singleFunctor fun j => Surface.Hom.injective j).map_comp a f').symm)
        ((oneIncl (readObj_familiesData_single hA D)).obj x)) ≫ eqToHom q :=
  cell_restrictedCoconeLE_taut (familiesReading F) (P₀ := IsDiskFamily.{w})
    (fun _ _ => trivial) isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    (S := M) trivial (oneEval eM) a f' (rfl : a ≫ f' = _) x

/-- The triangle of the underlying category is that of all families. -/
theorem imageTri_underTriangle {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) :
    imageTri ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F)
        (underTriangle (fun {_ _} f => Surface.injective_forget_false_map f) a f' γ)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      (familiesData F).tri
        (partTriangle (X := ⟨Mfld2Op.single D.1, trivial⟩) (Y := ⟨Mfld2Op.single D'.1, trivial⟩)
          (Z := ⟨Mfld2Op.single M, trivial⟩)
          ((singleFunctor (hC := Surface.continuous_comp.{w + 1} false)
            (fun j => Surface.Hom.injective j)).map a)
          ((singleFunctor (fun j => Surface.Hom.injective j)).map f')
          ((γ.map (continuous_singleFunctor_map (fun j => Surface.Hom.injective j) _ _)).cast rfl
            ((singleFunctor (fun j => Surface.Hom.injective j)).map_comp _ _).symm)) := by
  refine Eq.trans ?_ (tri_ofHom _ _).symm
  refine congrArg (fun τ => imageTri F τ (by decide : (0 : Fin 3) ≤ 1)
    (by decide : (1 : Fin 3) ≤ 2)) ?_
  exact triangle_congr (single_map_eq_singleFunctor_map (fun j => Surface.Hom.injective j) a)
    (single_map_eq_singleFunctor_map (fun j => Surface.Hom.injective j) f')
    fun t => single_map_eq_singleFunctor_map (fun j => Surface.Hom.injective j) (γ t)

variable (hU : (surfaceData ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) M).IsUnary)
  (h₁ : (surfaceData ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) M).comap (endAt _ 1) =
    CellMap.constData _ (PrOp.Fam.single E))

/-- The cocone of a map on the operad of surfaces reads as the restricted cocone. -/
theorem nonempty_readCocone_iso (hres) :
    Nonempty (readCocone hA (Φ := (underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) hres hU h₁ ≅
      allTautCocone hA eM) := by
  let R := (surfaceSliceReading hA M).congr
    (diskEnd_eq_comap_surfaceData ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) hres)
  let H := (surfaceData ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) M).cocone hU h₁
  have htri := fun {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
      (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) =>
    (tri_mapData_down (fun {_ _} f => Surface.injective_forget_false_map f)
      ((underlying (Mfld2Op.{w + 1} false).2).ι ≫ F) pt_mem_disks_iff
      (rfl : (Mfld2Op.vertex M).1 = _) a f' γ).trans (imageTri_underTriangle a f' γ)
  have hleg : ∀ D f, H.leg (R.vertex D f) ≍ readHom (familiesData F)
      (X := ⟨Mfld2Op.single D.1, trivial⟩) (Y := ⟨Mfld2Op.single M, trivial⟩)
      ((singleFunctor (hC := Surface.continuous_comp.{w + 1} false)
        (fun j => Surface.Hom.injective j)).map f) := fun D f =>
    (Transf.app_cast _ _ _).trans
      (Tri.heq_of_eq (htri (𝟙 D.1) f ((Path.refl f).cast rfl (Category.id_comp f)))).2.1
  let r : SliceReading.Reads R H (allTautCocone hA eM) :=
    ⟨fun D f => eqToIso (memb_congr (R.obj_vertex D f)
      (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj D) rfl eM (hleg D f)),
     fun {D D'} a f' f γ x => by
      have hcell : H.cell (R.edge a f' γ) ≍ readCell (familiesData F)
          (X := ⟨Mfld2Op.single D.1, trivial⟩) (Y := ⟨Mfld2Op.single D'.1, trivial⟩)
          (Z := ⟨Mfld2Op.single M, trivial⟩)
          ((singleFunctor (hC := Surface.continuous_comp.{w + 1} false)
            (fun j => Surface.Hom.injective j)).map a)
          ((singleFunctor (fun j => Surface.Hom.injective j)).map f')
          ((γ.map (continuous_singleFunctor_map (fun j => Surface.Hom.injective j) _ _)).cast rfl
            ((singleFunctor (fun j => Surface.Hom.injective j)).map_comp _ _).symm) :=
        (cocone_cell_heq_downIso _ hU h₁ _ (isUnit_mapData_up
          (fun {_ _} f => Surface.injective_forget_false_map f) _ pt_mem_disks_iff
          (rfl : (Mfld2Op.vertex M).1 = _) a f' γ)).trans
          (Tri.heq_of_eq (htri a f' γ)).2.2.2
      have h := membTri_congr (R.obj_vertex D f) (readObj_familiesData_single hA D)
        (R.obj_vertex D' f') (readObj_familiesData_single hA D') rfl eM
        (R.memb_map_edge a f' γ) (memb_familiesData_map hA a)
        (Tri.heq_of_eq (htri a f' γ)).1 (hleg D' f') (hleg D f) hcell x
      refine Eq.trans ?_ (h.trans ?_)
      · refine congrArg₂ (· ≫ ·) rfl ?_
        exact eqToHom_app (memb_congr (R.obj_vertex D' f') (readObj_singlePart (diskData_proj hA)
          isDiskFamily_singleObj D') rfl eM (hleg D' f')) _
      · refine congrArg₂ (· ≫ ·) ?_ ?_
        · exact (eqToHom_app (memb_congr (R.obj_vertex D f) (readObj_singlePart (diskData_proj hA)
          isDiskFamily_singleObj D) rfl eM (hleg D f)) _).symm
        · obtain ⟨q, hq⟩ := cell_allTautCocone hA eM a f' x
          refine (membTri_readCell (familiesData F) (readObj_familiesData_single hA D)
            (readObj_familiesData_single hA D') eM (memb_familiesData_map hA a)
            ((singleFunctor fun j => Surface.Hom.injective j).map_comp a f').symm
            (γ.map (continuous_singleFunctor_map
              (fun j => Surface.Hom.injective j) _ _)) x).trans ?_
          exact congrArg₂ (· ≫ ·) (move_allTautCocone hA eM γ x).symm hq.symm⟩
  obtain ⟨n, -⟩ := (SliceReading.readsPathCocone (isStrictId_diskReading hA) H).exists_iso r (𝟙 H)
  exact ⟨n⟩

include hA in
/-- At a small surface where a map is a left Kan extension from the disks, the restricted cocone of
the morphisms into it is universal. -/
theorem exists_isUniversal_allTautCocone (hM : Small.{w} M)
    (hF : IsLeftKanExtendedAt (PrOp.proj k) (Mfld2Op.{w + 1} false).2
      (Disk2Op.{w + 1} false false) F (Mfld2Op.vertex M)) :
    ∃ (E : Pr.{w, w, w + 1} k)
      (eM : readObj (familiesData F) ⟨Mfld2Op.single M, trivial⟩ = PrOp.Fam.single E),
      F.app (op ⦋0⦌) (Mfld2Op.vertex M).1 = PrOp.pt E ∧
      (diskReadingLinear hA).IsUniversal (D := asPresentable E) (allTautCocone hA eM) := by
  obtain ⟨E, hU, h₁, hv, hu⟩ := exists_isUniversal_of_isLeftKanExtendedAt hA hM rfl hF
  have eM : readObj (familiesData F) ⟨Mfld2Op.single M, trivial⟩ = PrOp.Fam.single E := by
    refine (CellMap.obj_eq_family _ _).trans ?_
    rw [CellMap.toHom_ofHom]
    exact (congrArg PrOp.family hv).trans (PrOp.family_vertex _)
  obtain ⟨n⟩ := nonempty_readCocone_iso hA eM hU h₁ (by rw [Subcomplex.fromPreimage_ι_assoc])
  exact ⟨E, eM, hv, hu.of_inverse (𝟙 (asPresentable E))
    (inferInstanceAs (𝟭 E.carrier).IsEquivalence)
    (𝟙 _) (PathCocone.postcompId _ ≪≫ n) (PathCocone.postcompId _ ≪≫ n.symm)⟩

end FactorizationHomology.Bridge

end
