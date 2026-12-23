/-
Morphisms of families over morphisms between the sources of universal ones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Legs
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.PseudoData

/-!
# Cells read through universal morphisms

Let morphisms with universal coordinates end in the families at hand.  A morphism `g` over a
morphism `F` of their sources comes with an isomorphism through these morphisms.  Isomorphisms
and comparisons for composites of the morphisms of the sources then determine those of the
morphisms over them.

* `LegOver`: a morphism over a morphism of the sources.
* `LegOver.mapCell`, `LegOver.compCell`: the isomorphisms that they determine, with their rules.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

section Paste

variable {A B D E F : Type*} [Category A] [Category B] [Category D] [Category E] [Category F]

/-- Cancellation at the end of a composite of three. -/
theorem comp₃_cancel {o p q r : A} {a : o ⟶ p} {b : p ⟶ q} {u : q ⟶ r} {v : r ⟶ q}
    (h : u ≫ v = 𝟙 q) : (a ≫ b ≫ u) ≫ v = a ≫ b := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

/-- Cancellation at the end of a composite of four. -/
theorem comp₄_cancel (G : B ⥤ A) {o p : A} {q q' : B} {r : A} {a : o ⟶ p} {b : p ⟶ r}
    {u : r ⟶ G.obj q} {u' : q ⟶ q'} {v' : q' ⟶ q} {v : G.obj q ⟶ r} (h : u' ≫ v' = 𝟙 q)
    (h' : u ≫ v = 𝟙 r) : (a ≫ b ≫ u ≫ G.map u') ≫ G.map v' ≫ v = a ≫ b := by
  simp only [Category.assoc, ← G.map_comp_assoc, h, G.map_id, Category.id_comp, h',
    Category.comp_id]

/-- An equation `c ≫ M.map u = 𝟙` gives `c` when `u` has an inverse. -/
theorem eq_map_of_comp_map_eq_id (M : A ⥤ B) {p q : A} {u : p ⟶ q} {v : q ⟶ p}
    (hu : u ≫ v = 𝟙 p) {c : M.obj q ⟶ M.obj p} (h : c ≫ M.map u = 𝟙 _) : c = M.map v := by
  rw [← Category.comp_id c, ← M.map_id, ← hu, M.map_comp, reassoc_of% h]

/-- The rearrangement in the functoriality of isomorphisms through legs. -/
theorem trans_paste (L : A ⥤ B) {p p' p'' : B} {q q' q'' : A} {m : p ⟶ p'} {m' : p' ⟶ p''}
    {s : p ⟶ L.obj q} {s' : p' ⟶ L.obj q'} {s'' : p'' ⟶ L.obj q''} {b : q ⟶ q'}
    {b' : q' ⟶ q''} (h : m ≫ s' = s ≫ L.map b) (h' : m' ≫ s'' = s' ≫ L.map b') :
    s ≫ L.map (b ≫ b') = (m ≫ m') ≫ s'' := by
  rw [L.map_comp, Category.assoc, h', reassoc_of% h]

/-- The rearrangement in the naturality of comparisons through legs. -/
theorem natural_paste (G G' : B ⥤ D) (m : G ⟶ G') (H H' : A ⥤ E) (L : A ⥤ B) (L' : E ⥤ D)
    (s : L ⋙ G ⟶ H ⋙ L') (s' : L ⋙ G' ⟶ H' ⋙ L') (b : H ⟶ H')
    (hm : ∀ y, m.app (L.obj y) ≫ s'.app y = s.app y ≫ L'.map (b.app y)) {p p' : B} {q q' : A}
    {mα : p ⟶ p'} {sf : p ⟶ L.obj q} {sf' : p' ⟶ L.obj q'} {bα : q ⟶ q'}
    (hα : mα ≫ sf' = sf ≫ L.map bα) :
    G.map sf ≫ s.app q ≫ L'.map (H.map bα ≫ b.app q') =
      (G.map mα ≫ m.app p') ≫ G'.map sf' ≫ s'.app q' := by
  have hs : G.map (L.map bα) ≫ s.app q' = s.app q ≫ L'.map (H.map bα) := s.naturality bα
  rw [Category.assoc, ← m.naturality_assoc, hm, ← G.map_comp_assoc, hα, G.map_comp, L'.map_comp,
    Category.assoc, reassoc_of% hs]

/-- The rearrangement in the associativity of comparisons through legs. -/
theorem assoc_paste (Gg : A ⥤ B) (Gl : B ⥤ D) (Ggl : A ⥤ D) (Hl : E ⥤ F) (LZ : E ⥤ B)
    (LT : F ⥤ D) {p q : A} {r₀ r₁ : E} {tg t : F} {pfg : B} {pt : D} (sf : p ≅ q)
    (sg : Gg.obj q ≅ LZ.obj r₀) (sl : Gl.obj (LZ.obj r₀) ≅ LT.obj (Hl.obj r₀))
    {sl₁ : Gl.obj (LZ.obj r₁) ⟶ LT.obj (Hl.obj r₁)} {sfg : pfg ⟶ LZ.obj r₁}
    {sgl : Ggl.obj q ⟶ LT.obj tg} {st : pt ⟶ LT.obj t} {cfg : pfg ⟶ Gg.obj p}
    {c₁ : r₁ ⟶ r₀} {c₃ : pt ⟶ Gl.obj pfg} {c₃' : t ⟶ Hl.obj r₁} {c₄ : pt ⟶ Ggl.obj p}
    {c₄' : t ⟶ tg} {cp : Ggl.obj p ⟶ Gl.obj (Gg.obj p)}
    {cq : Ggl.obj q ⟶ Gl.obj (Gg.obj q)} {c₂ : tg ⟶ Hl.obj r₀}
    (hc : Ggl.map sf.hom ≫ cq = cp ≫ Gl.map (Gg.map sf.hom))
    (hn : Gl.map (LZ.map c₁) ≫ sl.hom = sl₁ ≫ LT.map (Hl.map c₁))
    (h₁ : cfg ≫ Gg.map sf.hom ≫ sg.hom = sfg ≫ LZ.map c₁)
    (h₃ : c₃ ≫ Gl.map sfg ≫ sl₁ = st ≫ LT.map c₃')
    (h₄ : c₄ ≫ Ggl.map sf.hom ≫ sgl = st ≫ LT.map c₄')
    (h₂ : cq ≫ Gl.map sg.hom ≫ sl.hom = sgl ≫ LT.map c₂)
    (hbase : c₃' ≫ Hl.map c₁ = c₄' ≫ c₂) : c₃ ≫ Gl.map cfg = c₄ ≫ cp := by
  refine (cancel_mono (Gl.mapIso (Gg.mapIso sf ≪≫ sg) ≪≫ sl).hom).1 ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Gl.map_comp_assoc, h₁, Gl.map_comp, Category.assoc, hn, reassoc_of% h₃, ← LT.map_comp,
    hbase, LT.map_comp, ← reassoc_of% h₄, ← h₂, reassoc_of% hc, Gl.map_comp, Category.assoc]

end Paste

variable {k : Type w} [CommRing k] {X' X Y' Y Z' Z T' T : PrOp.Fam.{w} k}
  {eX : X' ⟶ X} {eY : Y' ⟶ Y} {eZ : Z' ⟶ Z} {eT : T' ⟶ T}

/-- The components of a cell through an identity. -/
theorem cellApp_eqToHom_whiskerRight (e : X' ⟶ X) {i : X' ⟶ X'} (a : 𝟙 X' ⟶ i)
    (h : e ≫ 𝟙 X = 𝟙 X' ≫ e) (x : X'.total) :
    cellApp (eqToHom h ≫ whiskerRight a e) x = (Hom.functor e).map (cellApp a x) :=
  (cellApp_comp _ _ x).trans ((congrArg₂ (· ≫ ·) ((cellApp_eqToHom h x).trans (eqToHom_refl _ rfl))
    (cellApp_whiskerRight a e x)).trans (Category.id_comp _))

/-- A morphism of families over a morphism `F` of the sources of two morphisms. -/
structure LegOver (eX : X' ⟶ X) (eY : Y' ⟶ Y) (F : X' ⟶ Y') where
  /-- The morphism. -/
  hom : X ⟶ Y
  /-- The isomorphism. -/
  cell : eX ≫ hom ⟶ F ≫ eY

/-- The identity over a morphism isomorphic to the identity. -/
def LegOver.id (eX : X' ⟶ X) {F : X' ⟶ X'} (u : F ⟶ 𝟙 X') : LegOver eX eX F where
  hom := 𝟙 X
  cell := eqToHom ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
    whiskerRight (Groupoid.inv u) eX

theorem LegOver.cellApp_id (eX : X' ⟶ X) {F : X' ⟶ X'} (u : F ⟶ 𝟙 X') (x : X'.total) :
    cellApp (LegOver.id eX u).cell x = (Hom.functor eX).map (cellApp (Groupoid.inv u) x) :=
  cellApp_eqToHom_whiskerRight eX _ _ x

namespace LegOver

variable {F F' F'' : X' ⟶ Y'} {G G' : Y' ⟶ Z'} {H H' : X' ⟶ Z'} {L : Z' ⟶ T'}

theorem exists_mapCell (he : IsUniversalHom eX) (s : LegOver eX eY F) (s' : LegOver eX eY F')
    (h : Hom.index s.hom = Hom.index s'.hom) (c : F ⟶ F') :
    ∃ b : s.hom ⟶ s'.hom, ∀ x, cellApp b ((Hom.functor eX).obj x) ≫ cellApp s'.cell x =
      cellApp s.cell x ≫ (Hom.functor eY).map (cellApp c x) := by
  obtain ⟨b, hb⟩ := he.exists_cell h (s.cell ≫ whiskerRight c eY ≫ Groupoid.inv s'.cell)
  refine ⟨b, fun x => ?_⟩
  refine (congrArg (· ≫ cellApp s'.cell x) ((hb x).trans ?_)).trans
    (comp₃_cancel (CellMap.inv_hom_comp_cellApp s'.cell x))
  simp only [cellApp_comp, cellApp_whiskerRight]
  rfl

/-- The isomorphism over an isomorphism of the morphisms of the sources. -/
def mapCell (he : IsUniversalHom eX) (s : LegOver eX eY F) (s' : LegOver eX eY F')
    (h : Hom.index s.hom = Hom.index s'.hom) (c : F ⟶ F') : s.hom ⟶ s'.hom :=
  (exists_mapCell he s s' h c).choose

variable (he : IsUniversalHom eX)

theorem mapCell_spec (s : LegOver eX eY F) (s' : LegOver eX eY F')
    (h : Hom.index s.hom = Hom.index s'.hom) (c : F ⟶ F') (x : X'.total) :
    cellApp (mapCell he s s' h c) ((Hom.functor eX).obj x) ≫ cellApp s'.cell x =
      cellApp s.cell x ≫ (Hom.functor eY).map (cellApp c x) :=
  (exists_mapCell he s s' h c).choose_spec x

theorem mapCell_id (s : LegOver eX eY F) : mapCell he s s rfl (𝟙 F) = 𝟙 _ :=
  he.cell_eq fun x => cellApp_cancel s.cell (v := 𝟙 _) ((mapCell_spec he s s rfl (𝟙 F) x).trans
    (((congrArg (_ ≫ ·) ((Hom.functor eY).map_id _)).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm))

theorem mapCell_comp (s : LegOver eX eY F) (s' : LegOver eX eY F') (s'' : LegOver eX eY F'')
    (h : Hom.index s.hom = Hom.index s'.hom) (h' : Hom.index s'.hom = Hom.index s''.hom)
    (c : F ⟶ F') (c' : F' ⟶ F'') :
    mapCell he s s'' (h.trans h') (c ≫ c') = mapCell he s s' h c ≫ mapCell he s' s'' h' c' :=
  he.cell_eq fun x => cellApp_cancel s''.cell ((mapCell_spec he s s'' _ _ x).trans
    (trans_paste (Hom.functor eY) (mapCell_spec he s s' h c x) (mapCell_spec he s' s'' h' c' x)))

theorem exists_compCell (he : IsUniversalHom eX) (sf : LegOver eX eY F) (sg : LegOver eY eZ G)
    (sh : LegOver eX eZ H) (h : Hom.index sh.hom = Hom.index (sf.hom ≫ sg.hom))
    (c : H ⟶ F ≫ G) :
    ∃ b : sh.hom ⟶ sf.hom ≫ sg.hom, ∀ x,
      cellApp b ((Hom.functor eX).obj x) ≫
          (Hom.functor sg.hom).map (cellApp sf.cell x) ≫
            cellApp sg.cell ((Hom.functor F).obj x) =
        cellApp sh.cell x ≫ (Hom.functor eZ).map (cellApp c x) := by
  obtain ⟨b, hb⟩ := he.exists_cell h (sh.cell ≫ whiskerRight c eZ ≫
    eqToHom (Category.assoc _ _ _) ≫ whiskerLeft F (Groupoid.inv sg.cell) ≫
    eqToHom (Category.assoc _ _ _).symm ≫ whiskerRight (Groupoid.inv sf.cell) sg.hom ≫
    eqToHom (Category.assoc _ _ _))
  refine ⟨b, fun x => ?_⟩
  refine Eq.trans (congrArg (· ≫ _) ((hb x).trans ?_))
    (comp₄_cancel (Hom.functor sg.hom) (CellMap.inv_hom_comp_cellApp sf.cell x)
      (CellMap.inv_hom_comp_cellApp sg.cell ((Hom.functor F).obj x)))
  simp only [cellApp_comp, cellApp_whiskerRight, cellApp_whiskerLeft, cellApp_eqToHom]
  refine congrArg (fun u => cellApp sh.cell x ≫ (Hom.functor eZ).map (cellApp c x) ≫ u) ?_
  rw [eqToHom_refl _ rfl, eqToHom_refl _ rfl, eqToHom_refl _ rfl]
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·)
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- The comparison over a comparison of the morphisms of the sources. -/
def compCell (he : IsUniversalHom eX) (sf : LegOver eX eY F) (sg : LegOver eY eZ G)
    (sh : LegOver eX eZ H) (h : Hom.index sh.hom = Hom.index (sf.hom ≫ sg.hom)) (c : H ⟶ F ≫ G) :
    sh.hom ⟶ sf.hom ≫ sg.hom :=
  (exists_compCell he sf sg sh h c).choose

theorem compCell_spec (sf : LegOver eX eY F) (sg : LegOver eY eZ G) (sh : LegOver eX eZ H)
    (h : Hom.index sh.hom = Hom.index (sf.hom ≫ sg.hom)) (c : H ⟶ F ≫ G) (x : X'.total) :
    cellApp (compCell he sf sg sh h c) ((Hom.functor eX).obj x) ≫
        (Hom.functor sg.hom).map (cellApp sf.cell x) ≫
          cellApp sg.cell ((Hom.functor F).obj x) =
      cellApp sh.cell x ≫ (Hom.functor eZ).map (cellApp c x) :=
  (exists_compCell he sf sg sh h c).choose_spec x

variable (heY : IsUniversalHom eY)

theorem compCell_natural (sf : LegOver eX eY F) (sf' : LegOver eX eY F')
    (sg : LegOver eY eZ G) (sg' : LegOver eY eZ G') (sh : LegOver eX eZ H)
    (sh' : LegOver eX eZ H') (hf : Hom.index sf.hom = Hom.index sf'.hom)
    (hg : Hom.index sg.hom = Hom.index sg'.hom) (hh : Hom.index sh.hom = Hom.index sh'.hom)
    (h : Hom.index sh.hom = Hom.index (sf.hom ≫ sg.hom))
    (h' : Hom.index sh'.hom = Hom.index (sf'.hom ≫ sg'.hom)) (α : F ⟶ F') (β : G ⟶ G')
    (γ : H ⟶ H') (c : H ⟶ F ≫ G) (c' : H' ⟶ F' ≫ G')
    (hbase : ∀ x, cellApp γ x ≫ cellApp c' x = cellApp c x ≫
      (Hom.functor G).map (cellApp α x) ≫ cellApp β ((Hom.functor F').obj x))
    (x : X.total) :
    cellApp (mapCell he sh sh' hh γ) x ≫ cellApp (compCell he sf' sg' sh' h' c') x =
      cellApp (compCell he sf sg sh h c) x ≫
        (Hom.functor sg.hom).map (cellApp (mapCell he sf sf' hf α) x) ≫
          cellApp (mapCell heY sg sg' hg β) ((Hom.functor sf'.hom).obj x) := by
  have key : mapCell he sh sh' hh γ ≫ compCell he sf' sg' sh' h' c' = compCell he sf sg sh h c ≫
      hcomp (mapCell he sf sf' hf α) (mapCell heY sg sg' hg β) := by
    refine he.cell_eq fun x => ?_
    refine (cancel_mono ((Hom.functor sg'.hom).mapIso (sf'.cell.1.app x) ≪≫
      sg'.cell.1.app ((Hom.functor F').obj x)).hom).1 ?_
    simp only [cellApp_comp, cellApp_hcomp']
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (compCell_spec he sf' sg' sh' h' c' x)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (mapCell_spec he sh sh' hh γ x)).trans
      ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (((Hom.functor eZ).map_comp _ _).symm.trans
      ((congrArg (Hom.functor eZ).map (hbase x)).trans ((Hom.functor eZ).map_comp _ _)))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (compCell_spec he sf sg sh h c x).symm).trans ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)
    exact (natural_paste (Hom.functor sg.hom) (Hom.functor sg'.hom)
      (mapCell heY sg sg' hg β).1.hom (Hom.functor G) (Hom.functor G') (Hom.functor eY)
      (Hom.functor eZ) sg.cell.1.hom sg'.cell.1.hom β.1.hom (mapCell_spec heY sg sg' hg β)
      (mapCell_spec he sf sf' hf α x))
  exact ((cellApp_comp _ _ x).symm.trans (congrArg (fun q => cellApp q x) key)).trans
    ((cellApp_comp _ _ x).trans (congrArg (_ ≫ ·) (cellApp_hcomp' _ _ x)))

theorem compCell_assoc {F₃ : X' ⟶ Z'} {F₀ : Y' ⟶ T'} {F₁ : X' ⟶ T'} (sf : LegOver eX eY F)
    (sg : LegOver eY eZ G) (sl : LegOver eZ eT L) (sfg : LegOver eX eZ F₃)
    (sgl : LegOver eY eT F₀) (st : LegOver eX eT F₁)
    (h₃ : Hom.index sfg.hom = Hom.index (sf.hom ≫ sg.hom))
    (h₀ : Hom.index sgl.hom = Hom.index (sg.hom ≫ sl.hom))
    (h₁ : Hom.index st.hom = Hom.index (sfg.hom ≫ sl.hom))
    (h₂ : Hom.index st.hom = Hom.index (sf.hom ≫ sgl.hom))
    (c₃ : F₃ ⟶ F ≫ G) (c₀ : F₀ ⟶ G ≫ L) (c₁ : F₁ ⟶ F₃ ≫ L) (c₂ : F₁ ⟶ F ≫ F₀)
    (hbase : ∀ x, cellApp c₁ x ≫ (Hom.functor L).map (cellApp c₃ x) =
      cellApp c₂ x ≫ cellApp c₀ ((Hom.functor F).obj x)) (x : X.total) :
    cellApp (compCell he sfg sl st h₁ c₁) x ≫
        (Hom.functor sl.hom).map (cellApp (compCell he sf sg sfg h₃ c₃) x) =
      cellApp (compCell he sf sgl st h₂ c₂) x ≫
        cellApp (compCell heY sg sl sgl h₀ c₀) ((Hom.functor sf.hom).obj x) := by
  have key : compCell he sfg sl st h₁ c₁ ≫ whiskerRight (compCell he sf sg sfg h₃ c₃) sl.hom ≫
      eqToHom (Category.assoc _ _ _) =
      compCell he sf sgl st h₂ c₂ ≫ whiskerLeft sf.hom (compCell heY sg sl sgl h₀ c₀) := by
    refine he.cell_eq fun x => ?_
    simp only [cellApp_comp, cellApp_whiskerRight, cellApp_whiskerLeft, cellApp_eqToHom]
    rw [eqToHom_refl _ rfl]
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    exact assoc_paste (Hom.functor sg.hom) (Hom.functor sl.hom)
      (Hom.functor sgl.hom) (Hom.functor L) (Hom.functor eZ) (Hom.functor eT)
      (sf.cell.1.app x) (sg.cell.1.app _) (sl.cell.1.app _)
      (cellApp_naturality (compCell heY sg sl sgl h₀ c₀) _)
      (cellApp_naturality sl.cell (cellApp c₃ x))
      (compCell_spec he sf sg sfg h₃ c₃ x) (compCell_spec he sfg sl st h₁ c₁ x)
      (compCell_spec he sf sgl st h₂ c₂ x) (compCell_spec heY sg sl sgl h₀ c₀ _) (hbase x)
  have h := congrArg (fun c => cellApp c x) key
  simp only [cellApp_comp, cellApp_whiskerRight, cellApp_whiskerLeft, cellApp_eqToHom] at h
  rw [eqToHom_refl _ rfl] at h
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans h

theorem compCell_id_left {I : X' ⟶ X'} (u : I ⟶ 𝟙 X') (sg : LegOver eX eY F)
    (h : Hom.index sg.hom = Hom.index ((LegOver.id eX u).hom ≫ sg.hom)) (c : F ⟶ I ≫ F)
    (hbase : ∀ x, cellApp c x ≫ (Hom.functor F).map (cellApp u x) = 𝟙 _) :
    compCell he (LegOver.id eX u) sg sg h c = eqToHom (Category.id_comp sg.hom).symm := by
  refine he.cell_eq fun x => ?_
  refine (cancel_mono ((Hom.functor sg.hom).mapIso ((LegOver.id eX u).cell.1.app x) ≪≫
    sg.cell.1.app ((Hom.functor I).obj x)).hom).1 ?_
  refine (compCell_spec he _ sg sg h c x).trans ?_
  refine (congrArg (fun q => cellApp sg.cell x ≫ (Hom.functor eY).map q)
    (eq_map_of_comp_map_eq_id (Hom.functor F) (CellMap.hom_inv_comp_cellApp u x)
      (hbase x))).trans ?_
  refine (cellApp_naturality sg.cell (cellApp (Groupoid.inv u) x)).symm.trans ?_
  refine (congrArg (fun q => (Hom.functor sg.hom).map q ≫ _) (cellApp_id eX u x).symm).trans ?_
  exact ((congrArg (· ≫ _) ((cellApp_eqToHom _ _).trans (eqToHom_refl _ rfl))).trans
    (Category.id_comp _)).symm

theorem compCell_id_right {I : Y' ⟶ Y'} (u : I ⟶ 𝟙 Y') (sf : LegOver eX eY F)
    (h : Hom.index sf.hom = Hom.index (sf.hom ≫ (LegOver.id eY u).hom)) (c : F ⟶ F ≫ I)
    (hbase : ∀ x, cellApp c x ≫ cellApp u ((Hom.functor F).obj x) = 𝟙 _) :
    compCell he sf (LegOver.id eY u) sf h c = eqToHom (Category.comp_id sf.hom).symm := by
  refine he.cell_eq fun x => ?_
  refine (cancel_mono ((Hom.functor (LegOver.id eY u).hom).mapIso (sf.cell.1.app x) ≪≫
    (LegOver.id eY u).cell.1.app ((Hom.functor F).obj x)).hom).1 ?_
  refine (compCell_spec he sf _ sf h c x).trans ?_
  refine (congrArg (fun q => cellApp sf.cell x ≫ (Hom.functor eY).map q)
    (PseudoData.eq_of_comp_eq_id (hbase x) (CellMap.hom_inv_comp_cellApp u _))).trans ?_
  refine (congrArg (cellApp sf.cell x ≫ ·) (cellApp_id eY u _).symm).trans ?_
  exact ((congrArg (· ≫ _) ((cellApp_eqToHom (Category.comp_id sf.hom).symm
    ((Hom.functor eX).obj x)).trans (eqToHom_refl _ rfl))).trans
    (Category.id_comp _)).symm

end LegOver

end FactorizationHomology.Bridge

end
