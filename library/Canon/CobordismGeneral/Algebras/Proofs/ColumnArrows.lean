import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.CobordismGeneral.Algebras.Proofs.Pulls
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.IsoNerveArrows

/-!
# Arrows in the columns of the nerve of a simplicial category

For a simplicial category `S` the column is the simplicial space of the nerves of the groupoids
of objects of the categories `S b`.  When isomorphisms lift along the vertices, its homotopy
category is read strictly: an arrow is the class of an object of `S 1` with the given vertices,
two objects give one arrow exactly when an isomorphism between them is the identity at both
vertices, and composites are given by objects of `S 2`.

## Main definitions and results

* `CobordismGeneral.Algebras.column S`, `CobordismGeneral.Algebras.columnArrow E`.
* `CobordismGeneral.Algebras.exists_eq_columnArrow`
* `CobordismGeneral.Algebras.columnArrow_eq_iff`
* `CobordismGeneral.Algebras.isComposite_column_iff`
* `CobordismGeneral.Algebras.map_columnArrow`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace CobordismGeneral.Algebras

variable (S : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- The simplicial space of the nerves of the groupoids of objects. -/
abbrev column : SimplicialObject SSet.{max u v} :=
  S ⋙ isoNerveFunctor ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- Evaluation at a vertex, on the groupoids whose nerves are the levels of the column. -/
abbrev columnVertex (p : ℕ) (i : Fin (p + 1)) :
    Core (Fin 1 ⥤ S.obj (op ⦋p⦌)) ⥤ Core (Fin 1 ⥤ S.obj (op ⦋0⦌)) :=
  ((Functor.whiskeringRight (Fin 1) _ _).obj (vertexPull S p i)).core

variable {S}

/-- Isomorphisms lift along the vertices in the groupoids of objects. -/
theorem LiftsVertices.exists_lift_columnVertex {p : ℕ} (hS : LiftsVertices S p)
    (e : Core (Fin 1 ⥤ S.obj (op ⦋p⦌))) (b : Fin (p + 1) → Core (Fin 1 ⥤ S.obj (op ⦋0⦌)))
    (β : ∀ i, (columnVertex S p i).obj e ⟶ b i) :
    ∃ (e' : Core (Fin 1 ⥤ S.obj (op ⦋p⦌))) (ε : e ⟶ e')
      (h : ∀ i, (columnVertex S p i).obj e' = b i),
      ∀ i, (columnVertex S p i).map ε = β i ≫ eqToHom (h i).symm := by
  obtain ⟨y, ψ, h, hψ⟩ := hS (e.of.obj 0) (fun i => (b i).of.obj 0) fun i => (β i).iso.app 0
  refine ⟨Core.mk (ComposableArrows.mk₀ y), ⟨NatIso.ofComponents (fun j => eqToIso
    (congrArg e.of.obj (Subsingleton.elim j 0)) ≪≫ ψ) fun {a c} f => ?_⟩,
    fun i => congrArg Core.mk (ComposableArrows.ext₀ (h i)), fun i => ?_⟩
  · obtain rfl : a = c := Subsingleton.elim _ _
    rw [Subsingleton.elim f (𝟙 a)]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app, core_eqToHom_iso_hom,
      eqToHom_app]
    change (vertexPull S p i).map (𝟙 _ ≫ ψ.hom) = (β i).iso.hom.app 0 ≫ eqToHom _
    rw [Category.id_comp]
    exact hψ i

/-- End points of arrows form a fibration in the column. -/
theorem LiftsVertices.fibration_arrowEndsMap (hS : LiftsVertices S 1) :
    Fibration (arrowEndsMap (column S)) := by
  refine fibration_lift_nerveMap_of_exists_lift (columnVertex S 1 0) (columnVertex S 1 1)
    fun e b₁ b₂ β₁ β₂ => ?_
  obtain ⟨e', ε, h, hε⟩ := hS.exists_lift_columnVertex e ![b₁, b₂]
    (Fin.cases β₁ (Fin.cases β₂ fun i => i.elim0))
  exact ⟨e', ε, h 0, h 1, hε 0, hε 1⟩

/-- Vertices of triangles form a fibration in the column. -/
theorem LiftsVertices.fibration_triangleVerticesMap (hS : LiftsVertices S 2) :
    Fibration (triangleVerticesMap (column S)) := by
  let P := (columnVertex S 2 0).prod' ((columnVertex S 2 1).prod' (columnVertex S 2 2))
  have : Fibration (nerveMap P) := fibration_nerveMap_of_exists_lift _ fun e b β => by
    obtain ⟨e', ε, h, hε⟩ := hS.exists_lift_columnVertex e ![b.1, b.2.1, b.2.2]
      (Fin.cases β.1 (Fin.cases β.2.1 (Fin.cases β.2.2 fun i => i.elim0)))
    refine ⟨e', ε, Prod.ext (h 0) (Prod.ext (h 1) (h 2)), Prod.hom_ext ?_ (Prod.hom_ext ?_ ?_)⟩
    · rw [prod_comp_fst, CategoryTheory.eqToHom_fst]
      exact hε 0
    · rw [prod_comp_snd, CategoryTheory.eqToHom_snd, prod_comp_fst, CategoryTheory.eqToHom_fst]
      exact hε 1
    · rw [prod_comp_snd, CategoryTheory.eqToHom_snd, prod_comp_snd, CategoryTheory.eqToHom_snd]
      exact hε 2
  let C := Core (Fin 1 ⥤ S.obj (op ⦋0⦌))
  let ι : nerve C ⊗ (nerve C ⊗ nerve C) ≅ nerve (C × (C × C)) :=
    MonoidalCategory.whiskerLeftIso (nerve C) (nerveProdIso C C).symm ≪≫
      (nerveProdIso C (C × C)).symm
  have sq : IsPullback (𝟙 (nerve (Core (Fin 1 ⥤ S.obj (op ⦋2⦌))))) (nerveMap P ≫ ι.inv)
      (nerveMap P) ι.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact fibration_of_isPullback sq

/-- The arrow of the homotopy category of the column given by an object of `S 1`. -/
noncomputable def columnArrow (E : S.obj (op ⦋1⦌)) : HoArrow (column S) :=
  HoArrow.ofEdge (X := column S) (isoNervePoint E)

/-- Operators act on the points of the column by restriction. -/
theorem column_map_isoNervePoint {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (W : S.obj a) :
    ((column S).map θ).app (op ⦋0⦌) (isoNervePoint W) = isoNervePoint ((S.map θ).toFunctor.obj W) :=
  isoNerveMap_app_isoNervePoint _ W

/-- The source of the arrow of an object is its first vertex. -/
theorem src_columnArrow (E : S.obj (op ⦋1⦌)) :
    (columnArrow E).src = isoNervePoint ((vertexPull S 1 0).obj E) :=
  column_map_isoNervePoint _ E

/-- The target of the arrow of an object is its last vertex. -/
theorem tgt_columnArrow (E : S.obj (op ⦋1⦌)) :
    (columnArrow E).tgt = isoNervePoint ((vertexPull S 1 1).obj E) :=
  column_map_isoNervePoint _ E

/-- The identity arrow at an object is the arrow of the degenerate object. -/
theorem id_eq_columnArrow (a : S.obj (op ⦋0⦌)) :
    HoArrow.id (X := column S) (isoNervePoint a) =
      columnArrow ((S.map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj a) :=
  (HoArrow.id_eq_ofEdge _).trans (congrArg HoArrow.ofEdge (column_map_isoNervePoint _ a))

/-- Maps of simplicial categories send the arrow of an object to the arrow of its image. -/
theorem map_columnArrow {S' : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}} (η : S ⟶ S')
    (E : S.obj (op ⦋1⦌)) :
    HoArrow.map (Functor.whiskerRight η (isoNerveFunctor ⋙ (evaluation _ _).obj (op ⦋0⦌)))
        (columnArrow E) = columnArrow ((η.app (op ⦋1⦌)).toFunctor.obj E) :=
  (HoArrow.map_ofEdge _ _).trans
    (congrArg HoArrow.ofEdge (isoNerveMap_app_isoNervePoint _ E))

/-- Every arrow of the column is the arrow of an object. -/
theorem exists_eq_columnArrow (hS : LiftsVertices S 1) (u : HoArrow (column S)) :
    ∃ E : S.obj (op ⦋1⦌), u = columnArrow E := by
  have := hS.fibration_arrowEndsMap
  obtain ⟨e, rfl⟩ := exists_eq_ofEdge u
  exact ⟨isoNerveObj e, congrArg HoArrow.ofEdge (isoNervePoint_isoNerveObj e).symm⟩

/-- Two objects give one arrow exactly when an isomorphism between them is the identity at both
vertices. -/
theorem columnArrow_eq_iff (hS : LiftsVertices S 1) {E E' : S.obj (op ⦋1⦌)} :
    columnArrow E = columnArrow E' ↔
      ∃ φ : E ≅ E', ∀ i, ∃ h, (vertexPull S 1 i).map φ.hom = eqToHom h := by
  have := hS.fibration_arrowEndsMap
  refine ofEdge_eq_ofEdge_iff.trans ⟨?_, ?_⟩
  · rintro ⟨γ, hγ⟩
    let G : ComposableArrows (Core (Fin 1 ⥤ S.obj (op ⦋1⦌))) 1 := γ.edge
    have h0 : (G.obj 0).of.obj 0 = E :=
      congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ S.obj (op ⦋1⦌))) 0 => (F.obj 0).of.obj 0)
        γ.src_eq
    have h1 : (G.obj 1).of.obj 0 = E' :=
      congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ S.obj (op ⦋1⦌))) 0 => (F.obj 0).of.obj 0)
        γ.tgt_eq
    refine ⟨eqToIso h0.symm ≪≫ (G.map' 0 1).iso.app 0 ≪≫ eqToIso h1, fun i => ?_⟩
    obtain ⟨h', hh'⟩ : ∃ h' : (columnVertex S 1 i).obj (G.obj 0) = (columnVertex S 1 i).obj
        (G.obj 1), (columnVertex S 1 i).map (G.map' 0 1) = eqToHom h' := by
      fin_cases i
      · exact exists_map_eq_eqToHom_of_comp_eq G _ _ _ hγ.1 _
      · exact exists_map_eq_eqToHom_of_comp_eq G _ _ _ hγ.2 _
    have hh := congrArg (fun φ => φ.iso.hom.app 0) hh'
    simp only [core_eqToHom_iso_hom, eqToHom_app] at hh
    have hh₀ : (vertexPull S 1 i).map ((G.map' 0 1).iso.hom.app 0) =
        eqToHom (congrArg (fun F => F.of.obj 0) h') := hh
    refine ⟨(congrArg (vertexPull S 1 i).obj h0.symm).trans
      ((congrArg (fun F => F.of.obj 0) h').trans (congrArg (vertexPull S 1 i).obj h1)), ?_⟩
    simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, eqToHom_map]
    erw [hh₀, eqToHom_trans, eqToHom_trans]
  · rintro ⟨φ, hφ⟩
    let ε : (Core.mk (ComposableArrows.mk₀ E) : Core (Fin 1 ⥤ S.obj (op ⦋1⦌))) ⟶
        Core.mk (ComposableArrows.mk₀ E') :=
      ⟨NatIso.ofComponents (fun _ => φ) fun {a c} f => by
        obtain rfl : a = c := Subsingleton.elim _ _
        rw [Subsingleton.elim f (𝟙 a)]
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm⟩
    have hε : ∀ i, ∃ h : (columnVertex S 1 i).obj (Core.mk (ComposableArrows.mk₀ E)) =
        (columnVertex S 1 i).obj (Core.mk (ComposableArrows.mk₀ E')),
        (columnVertex S 1 i).map ε = eqToHom h := fun i => by
      obtain ⟨h, hh⟩ := hφ i
      refine ⟨congrArg Core.mk (ComposableArrows.ext₀ h),
        Core.hom_ext (NatTrans.ext (funext fun j => ?_))⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine hh.trans ?_
      erw [core_eqToHom_iso_hom_app]
      rfl
    have hfix : ∀ i, ((column S).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ε) = ((column S) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (((column S).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
            (isoNervePoint E)) := fun i => by
      obtain ⟨h, hh⟩ := hε i
      refine ComposableArrows.ext₁ rfl h.symm ?_
      change (columnVertex S 1 i).map ε =
        eqToHom rfl ≫ (columnVertex S 1 i).map (𝟙 _) ≫ eqToHom h
      rw [CategoryTheory.Functor.map_id]
      simpa using hh
    exact ⟨SSet.Edge.mk (ComposableArrows.mk₁ ε) (ComposableArrows.ext₀ rfl)
      (ComposableArrows.ext₀ rfl), hfix 0, hfix 1⟩

/-- Composites of arrows of the column are the long sides of objects of `S 2`. -/
theorem isComposite_column_iff (hS : LiftsVertices S 2) (u v w : HoArrow (column S)) :
    HoArrow.IsComposite u v w ↔ ∃ T : S.obj (op ⦋2⦌),
      u = columnArrow ((S.map (SimplexCategory.δ (2 : Fin 3)).op).toFunctor.obj T) ∧
      v = columnArrow ((S.map (SimplexCategory.δ (0 : Fin 3)).op).toFunctor.obj T) ∧
      w = columnArrow ((S.map (SimplexCategory.δ (1 : Fin 3)).op).toFunctor.obj T) := by
  have := hS.fibration_triangleVerticesMap
  have key : ∀ (j : Fin 3) (T : S.obj (op ⦋2⦌)),
      HoArrow.ofEdge (X := column S) (((column S).δ j).app (op ⦋0⦌) (isoNervePoint T)) =
        columnArrow ((S.map (SimplexCategory.δ j).op).toFunctor.obj T) :=
    fun j T => congrArg HoArrow.ofEdge (column_map_isoNervePoint _ T)
  refine (isComposite_iff_exists_triangle u v w).trans ⟨?_, ?_⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    have h : ∀ j : Fin 3, HoArrow.ofEdge (X := column S) (((column S).δ j).app (op ⦋0⦌) t) =
        columnArrow ((S.map (SimplexCategory.δ j).op).toFunctor.obj (isoNerveObj t)) := fun j =>
      (congrArg (fun x => HoArrow.ofEdge (X := column S) (((column S).δ j).app (op ⦋0⦌) x))
        (isoNervePoint_isoNerveObj t).symm).trans (key j _)
    exact ⟨isoNerveObj t, h 2, h 0, h 1⟩
  · rintro ⟨T, rfl, rfl, rfl⟩
    exact ⟨isoNervePoint T, (key 2 T).symm, (key 0 T).symm, (key 1 T).symm⟩

/-- The sides of an object of `S 2` compose, without any lifting. -/
theorem isComposite_columnArrow (T : S.obj (op ⦋2⦌)) :
    HoArrow.IsComposite (columnArrow ((S.map (SimplexCategory.δ (2 : Fin 3)).op).toFunctor.obj T))
      (columnArrow ((S.map (SimplexCategory.δ (0 : Fin 3)).op).toFunctor.obj T))
      (columnArrow ((S.map (SimplexCategory.δ (1 : Fin 3)).op).toFunctor.obj T)) := by
  have key : ∀ (j : Fin 3), ((column S).δ j).app (op ⦋0⦌) (isoNervePoint T) =
      isoNervePoint ((S.map (SimplexCategory.δ j).op).toFunctor.obj T) :=
    fun j => column_map_isoNervePoint _ T
  have h := HoArrow.isComposite_of_triangle (X := column S) (isoNervePoint T)
  rw [key, key, key] at h
  exact h

end CobordismGeneral.Algebras
