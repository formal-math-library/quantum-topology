/-
Coherent data on families of cut objects from coherent data on the families of their pieces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.LegCells

/-!
# Coherent data on families of cut objects

A morphism of families of cut objects lifts to their pieces, so coherent data on families of
pieces give morphisms between the universal targets, isomorphisms for classes of paths and
comparisons for composites, all unique through the legs.  They are chosen with identities on the
identities.

* `PiecesPseudo.extend`: the coherent data on the families of cut objects.
* `PiecesPseudo.extendCell`, `extend_map_spec`, `extend_comp_spec`: they agree with the data on
  pieces through the legs.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w u

/-- The classes of paths of lifted composites are the composites of the lifted classes. -/
theorem map_homClassComp {D D' : Type (u + 1)} [Category.{u} D] [Category.{u} D']
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] [∀ X Y : D', TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (hD' : ∀ X Y Z : D', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    {X Y Z : D} {X' Y' Z' : D'} (a : C(X ⟶ Y, X' ⟶ Y')) (b : C(Y ⟶ Z, Y' ⟶ Z'))
    (c : C(X ⟶ Z, X' ⟶ Z')) (h : ∀ f g, a f ≫ b g = c (f ≫ g)) {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') :
    (homClassComp hD α β).map c =
      ((homClassComp hD' (α.map a) (β.map b)).cast (h f g).symm (h f' g').symm :
        Path.Homotopic.Quotient (c (f ≫ g)) (c (f' ≫ g'))) := by
  induction α using Quotient.ind with | _ γ =>
  induction β using Quotient.ind with | _ δ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => (h (γ t) (δ t)).symm)

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {κ : Type} {piece : κ → C} {P : C → Prop}
  {d : Cutting U piece P} {A : κ → Pr.{w, w, w+1} k}

/-- The morphisms of a class of paths have one index map. -/
theorem index_eq_of_class {X Y : Q.Wide} {f f' : X ⟶ Y} (c : Path.Homotopic.Quotient f f') :
    OperadicNerve.Fam.Hom.index f.1 = OperadicNerve.Fam.Hom.index f'.1 := by
  induction c using Quotient.ind with | _ γ =>
  have hc : IsLocallyConstant fun t => OperadicNerve.Fam.Hom.index (γ t).1 :=
    (OperadicNerve.Fam.isLocallyConstant_hom_index X.fam Y.fam).comp_continuous
      (continuous_induced_dom.comp γ.continuous)
  have e := hc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ (0 : unitInterval))
    (Set.mem_univ 1)
  simpa using e

namespace PiecesPseudo

variable (V : PiecesPseudo k Q piece A) (hd : d.IsSeparated Q)

/-- The data on the families of pieces over families of cut objects. -/
def liftVal (X Y : Q.In P) : FundamentalGroupoid (X.1 ⟶ Y.1) ⥤
    (piecesValue A (d.flatColour X) ⟶ piecesValue A (d.flatColour Y)) :=
  FundamentalGroupoid.map hd.lift ⋙ V.val _ _

/-- The comparison for a composite of lifted morphisms. -/
def liftComp {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) {h : X.1 ⟶ Z.1} (e : f ≫ g = h) :
    (V.liftVal hd X Z).obj ⟨h⟩ ⟶ (V.liftVal hd X Y).obj ⟨f⟩ ≫ (V.liftVal hd Y Z).obj ⟨g⟩ :=
  V.comp (hd.lift f) (hd.lift g) (hd.lift h) ((hd.lift_comp f g).trans (congrArg hd.lift e))

theorem liftComp_natural {X Y Z : Q.In P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g')
    (x : (piecesValue A (d.flatColour X)).total) :
    cellApp ((V.liftVal hd X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩)
        (homClassComp Q.continuous_comp α β)) x ≫ cellApp (V.liftComp hd f' g' rfl) x =
      cellApp (V.liftComp hd f g rfl) x ≫
        (PrOp.Fam.Hom.functor ((V.liftVal hd Y Z).obj ⟨g⟩)).map
          (cellApp ((V.liftVal hd X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) ≫
        cellApp ((V.liftVal hd Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
          ((PrOp.Fam.Hom.functor ((V.liftVal hd X Y).obj ⟨f'⟩)).obj x) := by
  refine Eq.trans ?_ (V.comp_natural (α.map hd.lift) (β.map hd.lift) (hd.lift_comp f g)
    (hd.lift_comp f' g') x)
  rw [← map_homClassComp Q.continuous_comp Q.continuous_comp hd.lift hd.lift hd.lift
    (fun f g => hd.lift_comp f g) α β]
  rfl

/-- The comparison for a lifted identity. -/
def liftUnit (X : Q.In P) : (V.liftVal hd X X).obj ⟨𝟙 X.1⟩ ⟶ 𝟙 (piecesValue A (d.flatColour X)) :=
  eqToHom (congrArg (fun i => (V.val _ _).obj ⟨i⟩) (hd.lift_id X)) ≫ V.unit _

theorem comp_cellApp_unit_left {m n : ℕ} {a : Fin m → κ} {b : Fin n → κ}
    {i : Q.pieces piece a ⟶ Q.pieces piece a} (hi : i = 𝟙 _)
    (g : Q.pieces piece a ⟶ Q.pieces piece b) (e : i ≫ g = g) (x : (piecesValue A a).total) :
    cellApp (V.comp i g g e) x ≫ (PrOp.Fam.Hom.functor ((V.val a b).obj ⟨g⟩)).map
      (cellApp (eqToHom (congrArg (fun i => (V.val a a).obj ⟨i⟩) hi) ≫ V.unit a) x) = 𝟙 _ := by
  subst hi
  rw [eqToHom_refl, Category.id_comp]
  exact V.unit_comp g x

theorem comp_cellApp_unit_right {m n : ℕ} {a : Fin m → κ} {b : Fin n → κ}
    {i : Q.pieces piece b ⟶ Q.pieces piece b} (hi : i = 𝟙 _)
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (e : f ≫ i = f) (x : (piecesValue A a).total) :
    cellApp (V.comp f i f e) x ≫
      cellApp (eqToHom (congrArg (fun i => (V.val b b).obj ⟨i⟩) hi) ≫ V.unit b)
        ((PrOp.Fam.Hom.functor ((V.val a b).obj ⟨f⟩)).obj x) = 𝟙 _ := by
  subst hi
  rw [eqToHom_refl, Category.id_comp]
  exact V.comp_unit f x

/-- A morphism of the categories of cut objects over a morphism of families. -/
abbrev StepOver {X Y : Q.In P} (f : X.1 ⟶ Y.1) : Type (w + 1) :=
  {s : LegOver (d.leg A X) (d.leg A Y) ((V.liftVal hd X Y).obj ⟨f⟩) //
    PrOp.Fam.Hom.index s.hom = OperadicNerve.Fam.Hom.index (X := X.1.fam) (Y := Y.1.fam) f.1}

theorem exists_stepOver {X Y : Q.In P} (f : X.1 ⟶ Y.1) : Nonempty (V.StepOver hd f) := by
  have hindex : PrOp.Fam.Hom.index ((V.liftVal hd X Y).obj ⟨f⟩ ≫ d.leg A Y :
      piecesValue A (d.flatColour X) ⟶ d.memberValues A Y) = fun i =>
      (PrOp.Fam.Hom.index (d.leg A X) i).bind
        (OperadicNerve.Fam.Hom.index (X := X.1.fam) (Y := Y.1.fam) f.1) := by
    funext i
    rw [PrOp.Fam.Hom.index_comp, d.index_leg, d.index_leg]
    refine (congrArg (fun o : Option (Fin (d.flatCard Y)) =>
      o.bind (OperadicNerve.Fam.Hom.index (d.union Y)))
        (congrFun (V.index_val (hd.lift f)) i)).trans
      ?_
    exact (Option.map_eq_bind.symm).trans ((hd.index_lift f i).trans (Option.bind_some ..).symm)
  obtain ⟨g, hg, ⟨e⟩⟩ := (d.isUniversalHom_leg A X).exists_comp_iso _ _ hindex
  refine ⟨⟨⟨g, cellOfIso (funext fun i => ?_) e⟩, hg⟩⟩
  rw [hindex, PrOp.Fam.Hom.index_comp, hg]

/-- The identity over the identity. -/
def idStepOver (X : Q.In P) : V.StepOver hd (𝟙 X.1) :=
  ⟨LegOver.id (d.leg A X) (V.liftUnit hd X), rfl⟩

/-- The identity over a morphism equal to an identity. -/
def stepOfEq {X Y : Q.In P} {f : X.1 ⟶ Y.1} (e : X = Y)
    (h : f = eqToHom (congrArg Subtype.val e)) : V.StepOver hd f := by
  subst e h
  exact V.idStepOver hd X

open scoped Classical in
/-- The chosen morphisms, the identities over the identities. -/
def chosenStep {X Y : Q.In P} (f : X.1 ⟶ Y.1) : V.StepOver hd f :=
  if h : ∃ e : X = Y, f = eqToHom (congrArg Subtype.val e) then
    V.stepOfEq hd h.choose h.choose_spec
  else (V.exists_stepOver hd f).some

theorem chosenStep_id (X : Q.In P) : V.chosenStep hd (𝟙 X.1) = V.idStepOver hd X := by
  rw [chosenStep, dif_pos ⟨rfl, rfl⟩]
  rfl

theorem index_chosenStep_comp {X Y Z : Q.In P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1}
    (sf : V.StepOver hd f) (sg : V.StepOver hd g) (sh : V.StepOver hd h) (e : f ≫ g = h) :
    PrOp.Fam.Hom.index sh.1.hom = PrOp.Fam.Hom.index (sf.1.hom ≫ sg.1.hom) := by
  subst e
  funext i
  rw [PrOp.Fam.Hom.index_comp, sh.2, sf.2, sg.2]
  exact OperadicNerve.Fam.Hom.index_comp f.1 g.1 i

/-- The comparison for a composite between steps. -/
def stepComp {X Y Z : Q.In P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1}
    (sf : V.StepOver hd f) (sg : V.StepOver hd g) (sh : V.StepOver hd h) (e : f ≫ g = h) :
    sh.1.hom ⟶ sf.1.hom ≫ sg.1.hom :=
  LegOver.compCell (d.isUniversalHom_leg A X) sf.1 sg.1 sh.1
    (V.index_chosenStep_comp hd sf sg sh e) (V.liftComp hd f g e)

theorem index_chosenStep_eq {X Y : Q.In P} {f f' : X.1 ⟶ Y.1}
    (c : Path.Homotopic.Quotient f f') :
    PrOp.Fam.Hom.index (V.chosenStep hd f).1.hom = PrOp.Fam.Hom.index (V.chosenStep hd f').1.hom :=
  (V.chosenStep hd f).2.trans ((index_eq_of_class c).trans (V.chosenStep hd f').2.symm)

/-- The morphisms and isomorphisms of classes of paths between cut objects. -/
def extendVal (X Y : Q.In P) :
    FundamentalGroupoid (X.1 ⟶ Y.1) ⥤ (d.memberValues A X ⟶ d.memberValues A Y) where
  obj f := (V.chosenStep hd f.as).1.hom
  map {f f'} c := LegOver.mapCell (d.isUniversalHom_leg A X) _ _ (V.index_chosenStep_eq hd c)
    ((V.liftVal hd X Y).map c)
  map_id f := by
    rw [(V.liftVal hd X Y).map_id]
    exact LegOver.mapCell_id (d.isUniversalHom_leg A X) _
  map_comp {f f' f''} c c' := by
    rw [(V.liftVal hd X Y).map_comp]
    exact LegOver.mapCell_comp (d.isUniversalHom_leg A X) _ _ _ (V.index_chosenStep_eq hd c)
      (V.index_chosenStep_eq hd c') _ _

theorem stepComp_eq_of_id_left {X Y : Q.In P} {i : X.1 ⟶ X.1} (si : V.StepOver hd i)
    (hi : i = 𝟙 X.1) (hsi : HEq si (V.idStepOver hd X)) (g : X.1 ⟶ Y.1) (e : i ≫ g = g)
    (sg : V.StepOver hd g) (h : sg.1.hom = si.1.hom ≫ sg.1.hom) :
    V.stepComp hd si sg sg e = eqToHom h := by
  subst hi
  obtain rfl := eq_of_heq hsi
  exact LegOver.compCell_id_left (d.isUniversalHom_leg A X) (V.liftUnit hd X) sg.1 _ _
    (V.comp_cellApp_unit_left (hd.lift_id X) (hd.lift g) _)

theorem stepComp_eq_of_id_right {X Y : Q.In P} {i : Y.1 ⟶ Y.1} (si : V.StepOver hd i)
    (hi : i = 𝟙 Y.1) (hsi : HEq si (V.idStepOver hd Y)) (f : X.1 ⟶ Y.1) (e : f ≫ i = f)
    (sf : V.StepOver hd f) (h : sf.1.hom = sf.1.hom ≫ si.1.hom) :
    V.stepComp hd sf si sf e = eqToHom h := by
  subst hi
  obtain rfl := eq_of_heq hsi
  exact LegOver.compCell_id_right (d.isUniversalHom_leg A X) (V.liftUnit hd Y) sf.1 _ _
    (V.comp_cellApp_unit_right (hd.lift_id Y) (hd.lift f) _)

theorem stepComp_chosen_congr {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) {h h' : X.1 ⟶ Z.1}
    (e : f ≫ g = h) (e' : f ≫ g = h') :
    V.stepComp hd (V.chosenStep hd f) (V.chosenStep hd g) (V.chosenStep hd h) e =
      eqToHom (by rw [← e, e']) ≫
        V.stepComp hd (V.chosenStep hd f) (V.chosenStep hd g) (V.chosenStep hd h') e' := by
  subst e e'
  simp

/-- The coherent data on families of cut objects of coherent data on families of pieces. -/
def extend : FamPseudoOn k Q P where
  value := d.value A
  val := V.extendVal hd
  index_val f := (V.chosenStep hd f).2
  val_id X := congrArg (fun s => s.1.hom) (V.chosenStep_id hd X)
  comp f g := V.stepComp hd (V.chosenStep hd f) (V.chosenStep hd g) (V.chosenStep hd (f ≫ g)) rfl
  comp_natural {X Y Z} {f f' g g'} α β x :=
    LegOver.compCell_natural (d.isUniversalHom_leg A X) (d.isUniversalHom_leg A Y)
      (V.chosenStep hd f).1 (V.chosenStep hd f').1 (V.chosenStep hd g).1 (V.chosenStep hd g').1
      (V.chosenStep hd (f ≫ g)).1 (V.chosenStep hd (f' ≫ g')).1 (V.index_chosenStep_eq hd α)
      (V.index_chosenStep_eq hd β)
      (V.index_chosenStep_eq hd (homClassComp Q.continuous_comp α β))
      (V.index_chosenStep_comp hd _ _ _ rfl) (V.index_chosenStep_comp hd _ _ _ rfl)
      ((V.liftVal hd X Y).map α) ((V.liftVal hd Y Z).map β)
      ((V.liftVal hd X Z).map (homClassComp Q.continuous_comp α β))
      (V.liftComp hd f g rfl) (V.liftComp hd f' g' rfl) (V.liftComp_natural hd α β) x
  comp_assoc {X Y Z T} f g h x := by
    refine (LegOver.compCell_assoc (d.isUniversalHom_leg A X) (d.isUniversalHom_leg A Y)
      (V.chosenStep hd f).1 (V.chosenStep hd g).1 (V.chosenStep hd h).1
      (V.chosenStep hd (f ≫ g)).1 (V.chosenStep hd (g ≫ h)).1 (V.chosenStep hd ((f ≫ g) ≫ h)).1
      (V.index_chosenStep_comp hd _ _ _ rfl) (V.index_chosenStep_comp hd _ _ _ rfl)
      (V.index_chosenStep_comp hd _ _ _ rfl)
      (V.index_chosenStep_comp hd _ _ _ (Category.assoc f g h).symm)
      (V.liftComp hd f g rfl) (V.liftComp hd g h rfl) (V.liftComp hd (f ≫ g) h rfl)
      (V.liftComp hd f (g ≫ h) (Category.assoc f g h).symm)
      (V.assoc _ _ _ _ _ _ _ _ _ _) x).trans ?_
    refine (congrArg (fun c => cellApp c x ≫ _)
      (V.stepComp_chosen_congr hd f (g ≫ h) (Category.assoc f g h).symm rfl)).trans ?_
    rw [cellApp_comp, cellApp_eqToHom]
    exact Category.assoc _ _ _
  comp_id_left {X Y} g := by
    refine (V.stepComp_chosen_congr hd (𝟙 X.1) g rfl (Category.id_comp g)).trans ?_
    exact (congrArg (_ ≫ ·) (V.stepComp_eq_of_id_left hd _ rfl
      (heq_of_eq (V.chosenStep_id hd X)) g (Category.id_comp g) (V.chosenStep hd g)
      (((congrArg (fun s => s.1.hom ≫ (V.chosenStep hd g).1.hom) (V.chosenStep_id hd X)).trans
        (Category.id_comp _)).symm))).trans (eqToHom_trans _ _)
  comp_id_right {X Y} f := by
    refine (V.stepComp_chosen_congr hd f (𝟙 Y.1) rfl (Category.comp_id f)).trans ?_
    exact (congrArg (_ ≫ ·) (V.stepComp_eq_of_id_right hd _ rfl
      (heq_of_eq (V.chosenStep_id hd Y)) f (Category.comp_id f) (V.chosenStep hd f)
      (((congrArg (fun s => (V.chosenStep hd f).1.hom ≫ s.1.hom) (V.chosenStep_id hd Y)).trans
        (Category.comp_id _)).symm))).trans (eqToHom_trans _ _)

/-- The isomorphism of a morphism of cut objects with that of their pieces, through the legs. -/
def extendCell {X Y : Q.In P} (f : X.1 ⟶ Y.1) :
    d.leg A X ≫ ((V.extend hd).val X Y).obj ⟨f⟩ ⟶
      (V.liftVal hd X Y).obj ⟨f⟩ ≫ d.leg A Y :=
  (V.chosenStep hd f).1.cell

theorem extend_map_spec {X Y : Q.In P} {f f' : X.1 ⟶ Y.1} (c : Path.Homotopic.Quotient f f')
    (x : (piecesValue A (d.flatColour X)).total) :
    cellApp (((V.extend hd).val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) c)
        ((PrOp.Fam.Hom.functor (d.leg A X)).obj x) ≫ cellApp (V.extendCell hd f') x =
      cellApp (V.extendCell hd f) x ≫ (PrOp.Fam.Hom.functor (d.leg A Y)).map
        (cellApp ((V.liftVal hd X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) c) x) :=
  LegOver.mapCell_spec (d.isUniversalHom_leg A X) _ _ (V.index_chosenStep_eq hd c) _ x

theorem extend_comp_spec {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (x : (piecesValue A (d.flatColour X)).total) :
    cellApp ((V.extend hd).comp f g) ((PrOp.Fam.Hom.functor (d.leg A X)).obj x) ≫
        (PrOp.Fam.Hom.functor (((V.extend hd).val Y Z).obj ⟨g⟩)).map
          (cellApp (V.extendCell hd f) x) ≫
        cellApp (V.extendCell hd g)
          ((PrOp.Fam.Hom.functor ((V.liftVal hd X Y).obj ⟨f⟩)).obj x) =
      cellApp (V.extendCell hd (f ≫ g)) x ≫ (PrOp.Fam.Hom.functor (d.leg A Z)).map
        (cellApp (V.liftComp hd f g rfl) x) :=
  LegOver.compCell_spec (d.isUniversalHom_leg A X) _ _ _
    (V.index_chosenStep_comp hd (V.chosenStep hd f) (V.chosenStep hd g)
      (V.chosenStep hd (f ≫ g)) rfl) _ x

end PiecesPseudo

end FactorizationHomology.Bridge

end
