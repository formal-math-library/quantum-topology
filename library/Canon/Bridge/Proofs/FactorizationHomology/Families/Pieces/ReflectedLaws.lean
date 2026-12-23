/-
Isomorphisms of composites of identified reflected data, from equations of readings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.ReflectedReadings

/-!
# Laws of identified composites

When readings on planes differ along a path by a family of maps, and those maps, reflected in
the middle, are a cell of the identifying morphisms, the restricted data differ along the path by
that cell.

* `CellMap.readHom_id`: an identity read between equal families.
* `Parts.readingCell_map_comp`: two composites along a path.
* `Parts.readingCell_map_unit`: an identity and a composite along a path.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k]

/-- An identity read between equal families. -/
theorem CellMap.readHom_id {X X' : PrOp.Fam.{w} k} (hX : X = X') :
    (CellMap.readHom hX hX).obj (𝟙 X) = 𝟙 X' := by
  subst hX
  rfl

/-- Tuples moved to equal categories and back. -/
theorem castTuple_symm_obj {m : ℕ} {c c' : Fin m → Pr.{w, w, w+1} k} (h : c = c')
    (x : (PrOp.Fam.of c).total) : (castTuple h.symm).obj ((castTuple h).obj x) = x := by
  subst h
  rfl

namespace Parts

variable {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {B : Pr.{w, w, w+1} k} {A : κ → Pr.{w, w, w+1} k} {S : Parts B A} {Q : FamClass U hC}
  {piece : κ → C} {F : PlanesForget Q piece} {V : PlanesPseudo B} (hV : S.IsStable F V)
  {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
  {ca : Fin l → Pr.{w, w, w+1} k} {cb : Fin m → Pr.{w, w, w+1} k}
  {cc : Fin n → Pr.{w, w, w+1} k} (hca : ca = fun i => A (a i)) (hcb : cb = fun i => A (b i))
  (hcc : cc = fun i => A (c i))

/-- Identified composites differ along a path by a cell. -/
theorem readingCell_map_comp (f f' : Q.pieces piece a ⟶ Q.pieces piece b)
    (g : Q.pieces piece b ⟶ Q.pieces piece c) (γ : Path (f' ≫ g) (f ≫ g))
    {R R' : PrOp.Fam.of ca ⟶ PrOp.Fam.of cb} {T : PrOp.Fam.of cb ⟶ PrOp.Fam.of cc}
    (hi : Hom.index ((CellMap.readHom (congrArg PrOp.Fam.of hca) (congrArg PrOp.Fam.of hcb)).obj R)
      = OperadicNerve.Fam.Hom.index f.1)
    (hi' : Hom.index
      ((CellMap.readHom (congrArg PrOp.Fam.of hca) (congrArg PrOp.Fam.of hcb)).obj R')
        = OperadicNerve.Fam.Hom.index f'.1)
    (hT : Hom.index ((CellMap.readHom (congrArg PrOp.Fam.of hcb) (congrArg PrOp.Fam.of hcc)).obj T)
      = OperadicNerve.Fam.Hom.index g.1)
    {L L' : (planesPower B l).total ⥤ (planesPower B m).total}
    {N : (planesPower B m).total ⥤ (planesPower B n).total}
    (r : Hom.functor ((V.val l m).obj ⟨F.map a b f⟩) ≅ L)
    (r' : Hom.functor ((V.val l m).obj ⟨F.map a b f'⟩) ≅ L')
    (s : Hom.functor ((V.val m n).obj ⟨F.map b c g⟩) ≅ N)
    (E : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅
      castTuple hca.symm ⋙ Hom.functor R ⋙ castTuple hcb)
    (E' : Hom.functor (S.inclHom a) ⋙ L' ⋙ Hom.functor (S.projHom b) ≅
      castTuple hca.symm ⋙ Hom.functor R' ⋙ castTuple hcb)
    (G : Hom.functor (S.inclHom b) ⋙ N ⋙ Hom.functor (S.projHom c) ≅
      castTuple hcb.symm ⋙ Hom.functor T ⋙ castTuple hcc)
    (K : R' ≫ T ⟶ R ≫ T)
    (φ : ∀ x : (piecesValue A a).total, N.obj (L'.obj ((Hom.functor (S.inclHom a)).obj x)) ⟶
      N.obj (L.obj ((Hom.functor (S.inclHom a)).obj x)))
    (h₁ : ∀ x : (piecesValue A a).total,
      cellApp ((V.val l n).map (X := ⟨F.map a c (f' ≫ g)⟩) (Y := ⟨F.map a c (f ≫ g)⟩)
          (Path.Homotopic.Quotient.mk (γ.map (F.map a c).continuous)))
            ((Hom.functor (S.inclHom a)).obj x) ≫
        cellApp (V.comp (F.map a b f) (F.map b c g) (F.map a c (f ≫ g))
            ((F.map_comp f g).symm.trans rfl)) ((Hom.functor (S.inclHom a)).obj x) ≫
          (Hom.functor ((V.val m n).obj ⟨F.map b c g⟩)).map
            (r.hom.app ((Hom.functor (S.inclHom a)).obj x)) ≫
          s.hom.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) =
      (cellApp (V.comp (F.map a b f') (F.map b c g) (F.map a c (f' ≫ g))
            ((F.map_comp f' g).symm.trans rfl)) ((Hom.functor (S.inclHom a)).obj x) ≫
          (Hom.functor ((V.val m n).obj ⟨F.map b c g⟩)).map
            (r'.hom.app ((Hom.functor (S.inclHom a)).obj x)) ≫
          s.hom.app (L'.obj ((Hom.functor (S.inclHom a)).obj x))) ≫ φ x)
    (h₂ : ∀ x : (piecesValue A a).total,
      (Hom.functor (S.projHom c)).map (φ x) ≫
          (Hom.functor (S.projHom c)).map
            (N.map ((S.adjunction b).unit.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
              (Hom.functor (S.inclHom b)).map (E.hom.app x))) ≫
          G.hom.app ((castTuple hca.symm ⋙ Hom.functor R ⋙ castTuple hcb).obj x) =
        (Hom.functor (S.projHom c)).map
            (N.map ((S.adjunction b).unit.app (L'.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
              (Hom.functor (S.inclHom b)).map (E'.hom.app x))) ≫
          G.hom.app ((castTuple hca.symm ⋙ Hom.functor R' ⋙ castTuple hcb).obj x) ≫
            eqToHom (congrArg (fun y => (castTuple hcc).obj ((Hom.functor T).obj y))
              (castTuple_symm_obj hcb _)) ≫
            (castTuple hcc).map (cellApp K ((castTuple hca.symm).obj x)) ≫
            eqToHom (congrArg (fun y => (castTuple hcc).obj ((Hom.functor T).obj y))
              (castTuple_symm_obj hcb _).symm)) :
    ((toPieces hV).val a c).map (X := ⟨f' ≫ g⟩) (Y := ⟨f ≫ g⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (toPieces hV).comp f g (f ≫ g) rfl ≫
          hcomp (readingCell hV f hi r (E ≪≫ eqToIso (functor_readFamHom hca hcb R).symm))
            (readingCell hV g hT s (G ≪≫ eqToIso (functor_readFamHom hcb hcc T).symm)) =
      (toPieces hV).comp f' g (f' ≫ g) rfl ≫
        hcomp (readingCell hV f' hi' r' (E' ≪≫ eqToIso (functor_readFamHom hca hcb R').symm))
          (readingCell hV g hT s (G ≪≫ eqToIso (functor_readFamHom hcb hcc T).symm)) ≫
        eqToHom (CellMap.readHom_comp _ _ _ R' T).symm ≫
          (CellMap.readHom (congrArg PrOp.Fam.of hca) (congrArg PrOp.Fam.of hcc)).map K ≫
          eqToHom (CellMap.readHom_comp _ _ _ R T) := by
  subst hca hcb hcc
  refine cell_ext fun x => ?_
  refine (cellApp_comp _ _ x).trans ((congrArg₂ (· ≫ ·) (cellApp_map_read _ x)
    (cellApp_readingCell_comp hV f g (f ≫ g) rfl hi hT r s _ _ x)).trans ?_)
  refine Eq.trans ?_ ((cellApp_comp _ _ x).symm.trans (congrArg (fun u => cellApp u x)
    (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
    (cellApp_readingCell_comp hV f' g (f' ≫ g) rfl hi' hT r' s _ _ x).symm
    ((congrArg (fun u => cellApp u x)
      ((Category.id_comp _).trans (Category.comp_id _) :
        eqToHom rfl ≫ K ≫ eqToHom rfl = K)).symm.trans rfl))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((Hom.functor (S.projHom c)).map_comp _ _).symm.trans ((congrArg _ (h₁ x)).trans
      ((Hom.functor (S.projHom c)).map_comp _ _)))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ ((h₂ x).trans ?_)
  · exact congrArg₂ (fun u v => _ ≫ (Hom.functor (S.projHom c)).map (N.map (_ ≫
      (Hom.functor (S.inclHom b)).map u)) ≫ v) (Category.comp_id _) (Category.comp_id _)
  · exact congrArg₂ (fun u v => (Hom.functor (S.projHom c)).map (N.map (_ ≫
      (Hom.functor (S.inclHom b)).map u)) ≫ v) (Category.comp_id _).symm
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm
        ((Category.id_comp _).trans (Category.comp_id _)))

/-- An identity and an identified composite differ along a path by a cell. -/
theorem readingCell_map_unit (f : Q.pieces piece a ⟶ Q.pieces piece b)
    (g : Q.pieces piece b ⟶ Q.pieces piece a) (γ : Path (𝟙 (Q.pieces piece a)) (f ≫ g))
    {R : PrOp.Fam.of ca ⟶ PrOp.Fam.of cb} {T : PrOp.Fam.of cb ⟶ PrOp.Fam.of ca}
    (hi : Hom.index ((CellMap.readHom (congrArg PrOp.Fam.of hca) (congrArg PrOp.Fam.of hcb)).obj R)
      = OperadicNerve.Fam.Hom.index f.1)
    (hT : Hom.index ((CellMap.readHom (congrArg PrOp.Fam.of hcb) (congrArg PrOp.Fam.of hca)).obj T)
      = OperadicNerve.Fam.Hom.index g.1)
    {L : (planesPower B l).total ⥤ (planesPower B m).total}
    {N : (planesPower B m).total ⥤ (planesPower B l).total}
    (r : Hom.functor ((V.val l m).obj ⟨F.map a b f⟩) ≅ L)
    (s : Hom.functor ((V.val m l).obj ⟨F.map b a g⟩) ≅ N)
    (E : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅
      castTuple hca.symm ⋙ Hom.functor R ⋙ castTuple hcb)
    (G : Hom.functor (S.inclHom b) ⋙ N ⋙ Hom.functor (S.projHom a) ≅
      castTuple hcb.symm ⋙ Hom.functor T ⋙ castTuple hca)
    (K : R ≫ T ⟶ 𝟙 (PrOp.Fam.of ca))
    (φ : ∀ x : (piecesValue A a).total, (Hom.functor (S.inclHom a)).obj x ⟶
      N.obj (L.obj ((Hom.functor (S.inclHom a)).obj x)))
    (h₁ : ∀ x : (piecesValue A a).total,
      cellApp ((V.val l l).map (X := ⟨F.map a a (𝟙 _)⟩) (Y := ⟨F.map a a (f ≫ g)⟩)
          (Path.Homotopic.Quotient.mk (γ.map (F.map a a).continuous)))
            ((Hom.functor (S.inclHom a)).obj x) ≫
        cellApp (V.comp (F.map a b f) (F.map b a g) (F.map a a (f ≫ g))
            ((F.map_comp f g).symm.trans rfl)) ((Hom.functor (S.inclHom a)).obj x) ≫
          (Hom.functor ((V.val m l).obj ⟨F.map b a g⟩)).map
            (r.hom.app ((Hom.functor (S.inclHom a)).obj x)) ≫
          s.hom.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) =
      cellApp (eqToHom (congrArg (fun u => (V.val l l).obj ⟨u⟩) (F.map_id a)) ≫ V.unit l)
          ((Hom.functor (S.inclHom a)).obj x) ≫ φ x)
    (h₂ : ∀ x : (piecesValue A a).total,
      (Hom.functor (S.projHom a)).map (φ x) ≫
          (Hom.functor (S.projHom a)).map
            (N.map ((S.adjunction b).unit.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
              (Hom.functor (S.inclHom b)).map (E.hom.app x))) ≫
          G.hom.app ((castTuple hca.symm ⋙ Hom.functor R ⋙ castTuple hcb).obj x) ≫
            eqToHom (congrArg (fun y => (castTuple hca).obj ((Hom.functor T).obj y))
              (castTuple_symm_obj hcb _)) ≫
            (castTuple hca).map (cellApp K ((castTuple hca.symm).obj x)) =
        (S.adjunction a).counit.app x ≫ eqToHom (castTuple_symm_obj hca.symm x).symm) :
    ((toPieces hV).val a a).map (X := ⟨𝟙 _⟩) (Y := ⟨f ≫ g⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (toPieces hV).comp f g (f ≫ g) rfl ≫
          hcomp (readingCell hV f hi r (E ≪≫ eqToIso (functor_readFamHom hca hcb R).symm))
            (readingCell hV g hT s (G ≪≫ eqToIso (functor_readFamHom hcb hca T).symm)) ≫
          eqToHom (CellMap.readHom_comp _ _ _ R T).symm ≫
            (CellMap.readHom (congrArg PrOp.Fam.of hca) (congrArg PrOp.Fam.of hca)).map K ≫
            eqToHom (CellMap.readHom_id _) =
      (toPieces hV).unit a := by
  subst hca hcb
  refine cell_ext fun x => ?_
  refine (cellApp_comp _ _ x).trans ((congrArg₂ (· ≫ ·) (cellApp_map_read _ x)
    ((congrArg (fun u => cellApp u x) (Category.assoc _ _ _).symm).trans
      ((cellApp_comp _ _ x).trans (congrArg₂ (· ≫ ·)
        (cellApp_readingCell_comp hV f g (f ≫ g) rfl hi hT r s _ _ x)
        (congrArg (fun u => cellApp u x) ((Category.id_comp _).trans (Category.comp_id _) :
          eqToHom rfl ≫ K ≫ eqToHom rfl = K)))))).trans ?_)
  refine Eq.trans ?_ (cellApp_unitCell a x).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (((Hom.functor (S.projHom a)).map_comp _ _).symm.trans
      ((congrArg _ (h₁ x)).trans ((Hom.functor (S.projHom a)).map_comp _ _)))))).trans ?_)
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ ((h₂ x).trans ((Category.comp_id _).trans ?_))
  · refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact congrArg₂ (fun u v => _ ≫ (Hom.functor (S.projHom a)).map (N.map (_ ≫
      (Hom.functor (S.inclHom b)).map u)) ≫ v) (Category.comp_id _)
      (congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.id_comp _).symm)
  · rfl

end Parts

end FactorizationHomology.Bridge

end
