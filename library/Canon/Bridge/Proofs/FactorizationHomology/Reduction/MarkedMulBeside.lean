/-
Forgetting the marked plane and multiplying two planes beside it, on marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardProjections
import Canon.Bridge.Proofs.FactorizationHomology.Existence.UnmarkedReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAlgebraProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBesideReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStandard
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTriangleReadings

/-!
# The square of forgetting beside the marked plane

The selection of planes without marks, reflected to the summands, is the selection of categories,
and the multiplication of two planes without marks is the tensor product of `A`.  Reflecting the
square of planes that keeps the last plane after the multiplication of the last two, the data of
a square-zero extension read multiplying beside the marked plane and forgetting it as forgetting
it and multiplying.

* `memberPieces`, `forgetFirstPieces`, `mulPieces`: the morphisms of families.
* `memberCell`, `forgetFirstCell`, `mulPiecesCell`: the identifications.
* `mulBeside_member`, `mulBeside_member_read`: the square.
* `mulPiecesCell_eq_reflect`: the multiplication is the reflected one of the extension.
* `isMulBesideLifts_pieces`: the two triangles of marked surfaces of the square.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Simplicial InfinityCat
  InfinityCat.OperadicNerve Canon
open ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface Mkd2Op Disk2Op

universe w

/-! ### Components of identifications from readings -/

section Components

variable {C D : Type*} [Category C] [Category D] {n : ℕ} {E : Fin n → Type*}
  [∀ j, Category (E j)]

/-- A component of a cast identification is an identity when that of the identification is. -/
theorem exists_app_trans_eqToIso {F G H : C ⥤ (∀ j, E j)} (e : F ≅ G) (h : G = H) (x : C)
    (j : Fin n) (he : ∃ h' : F.obj x j = G.obj x j, e.hom.app x j = eqToHom h') :
    ∃ h' : F.obj x j = H.obj x j, (e ≪≫ eqToIso h).hom.app x j = eqToHom h' := by
  subst h
  simpa using he

/-- The images of equal morphisms are equal. -/
theorem heq_map_of_heq (G : C ⥤ D) {a a' b b' : C} {u : a ⟶ b} {v : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (h : u ≍ v) : G.map u ≍ G.map v := by
  subst ha hb h
  rfl

end Components

section CellEq

variable {k : Type w} [CommRing k] {X : PrOp.Fam.{w} k} {n : ℕ} {d : Fin n → Pr.{w, w, w+1} k}

/-- Identifications of equal morphisms with equal components are equal. -/
theorem cell_eq_of_heq_app {a a' b b' : X ⟶ PrOp.Fam.of d} (u : a ⟶ b) (u' : a' ⟶ b')
    (ha : a = a') (hb : b = b') (h : ∀ x j, cellApp u x j ≍ cellApp u' x j) :
    u ≫ eqToHom hb = eqToHom ha ≫ u' := by
  subst ha hb
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp]
  exact cell_ext fun x => funext fun j => eq_of_heq (h x j)

end CellEq

section Agree

open HalfPlane

variable {k : Type w} [CommRing k] {B : Pr.{w, w, w+1} k} [MonoidalCategory B.carrier]
  [BraidedCategory B.carrier] [BalancedBraided B.carrier]
  {σ : DiscCocone k B.carrier B.carrier HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 B.carrier} {l m n : ℕ}

/-- The comparison of data on planes followed by readings is the reading of the composite. -/
theorem HalfPlane.ValComparison.cellApp_comp_read (V : ValComparison σ ψ)
    {φ : planes.{w + 1} l ⟶ planes.{w + 1} m} {χ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {θ : planes.{w + 1} l ⟶ planes.{w + 1} n} (e : φ ≫ χ = θ)
    {L : (Fin l → B.carrier) ⥤ (Fin m → B.carrier)} {N : (Fin m → B.carrier) ⥤ (Fin n → B.carrier)}
    (a : (Val σ l m).obj ⟨planesMor φ⟩ ≅ L) (b : (Val σ m n).obj ⟨planesMor χ⟩ ≅ N)
    (y : Fin l → B.carrier) :
    cellApp (V.planesPseudo.comp φ χ θ e) y ≫
        (Hom.functor ((V.planesPseudo.val m n).obj ⟨χ⟩)).map (a.hom.app y) ≫
          b.hom.app (L.obj y) = (V.planesComp a b e).hom.app y := by
  subst e
  refine (congrArg (· ≫ _) (V.cellApp_cell_eq (planesMor φ) (planesMor χ)
    ((planesMor_comp φ χ).symm.trans rfl) y)).trans ?_
  show _ = (eqToHom (congrArg (fun c => (Val σ l n).obj ⟨c⟩) (planesMor_comp φ χ))).app y ≫
    (V.readComp a b).hom.app y
  rw [ValComparison.readComp_app, eqToHom_app]
  exact Category.assoc _ _ _

/-- Readings at equal morphisms with equal functors have composites that agree. -/
theorem HalfPlane.ValComparison.agrees_planesComp_cast (V : ValComparison σ ψ)
    {φ φ' : planes.{w + 1} l ⟶ planes.{w + 1} m} {χ χ' : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {θ : planes.{w + 1} l ⟶ planes.{w + 1} 1} (hφ : φ = φ') (hχ : χ = χ') (e : φ ≫ χ = θ)
    {L L' : (Fin l → B.carrier) ⥤ (Fin m → B.carrier)}
    {N N' : (Fin m → B.carrier) ⥤ (Fin 1 → B.carrier)}
    {a : (Val σ l m).obj ⟨planesMor φ'⟩ ≅ L} {b : (Val σ m 1).obj ⟨planesMor χ'⟩ ≅ N}
    {a' : (Val σ l m).obj ⟨planesMor φ'⟩ ≅ L'} {b' : (Val σ m 1).obj ⟨planesMor χ'⟩ ≅ N'}
    (ha : ∃ hL : L = L', a' = a ≪≫ eqToIso hL) (hb : ∃ hN : N = N', b' = b ≪≫ eqToIso hN) :
    Agrees (V.planesComp (castRead (congrArg planesMor hφ) a')
        (castRead (congrArg planesMor hχ) b') e)
      (V.planesComp a b (rfl : φ' ≫ χ' = _)) := by
  obtain ⟨hL, ha⟩ := ha
  obtain ⟨hN, hb⟩ := hb
  subst hφ hχ hL hN e
  rw [castRead_rfl, castRead_rfl, ha, hb, eqToIso_refl, eqToIso_refl, Iso.trans_refl,
    Iso.trans_refl]
  exact fun _ => ⟨rfl, HEq.rfl⟩

namespace Parts

variable {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {A : κ → Pr.{w, w, w+1} k} {S : Parts B A} {Q : FamClass U hC}
  {piece : κ → C} {F : PlanesForget Q piece} {b : Fin m → κ} {c : Fin n → κ}

omit [MonoidalCategory B.carrier] [BraidedCategory B.carrier] [BalancedBraided B.carrier] in
/-- The reflection in the middle is an identity when the unit and the identifications are. -/
theorem exists_tail_eq_eqToHom {N : (planesPower B m).total ⥤ (planesPower B n).total}
    {Y : (planesPower B m).total} {y : (piecesValue A b).total}
    (t : (Hom.functor (S.projHom b)).obj Y ⟶ y)
    (ht : ∀ i, ∃ h : (Hom.functor (S.projHom b)).obj Y i = y i, t i = eqToHom h)
    {z : (piecesValue A c).total}
    (s : (Hom.functor (S.projHom c)).obj (N.obj ((Hom.functor (S.inclHom b)).obj y)) ⟶ z)
    (j : Fin n) (hs : ∃ h, s j = eqToHom h)
    (hu : ∃ h, (Hom.functor (S.projHom c)).map (N.map ((S.adjunction b).unit.app Y)) j =
      eqToHom h) :
    ∃ h, ((Hom.functor (S.projHom c)).map (N.map ((S.adjunction b).unit.app Y ≫
      (Hom.functor (S.inclHom b)).map t)) ≫ s) j = eqToHom h := by
  obtain rfl : y = (Hom.functor (S.projHom b)).obj Y := funext fun i => (ht i).choose.symm
  obtain rfl : t = 𝟙 _ := funext fun i =>
    (ht i).choose_spec.trans (eqToHom_refl _ (ht i).choose)
  obtain ⟨h, e⟩ := hs
  obtain ⟨h', e'⟩ := hu
  have e₁ : (S.adjunction b).unit.app Y ≫ (Hom.functor (S.inclHom b)).map (𝟙 _) =
      (S.adjunction b).unit.app Y :=
    (congrArg (_ ≫ ·) ((Hom.functor (S.inclHom b)).map_id _)).trans (Category.comp_id _)
  exact ⟨h'.trans h, (congrArg (fun u => ((Hom.functor (S.projHom c)).map (N.map u) ≫ s) j)
    e₁).trans ((congrArg₂ (· ≫ ·) e' e).trans (eqToHom_trans _ _))⟩

/-- Through a reflection that is an identity, a composite is read by the composite of the
readings. -/
theorem heq_cellApp_readingCell_comp {V : ValComparison σ ψ} (hV : S.IsStable F V.planesPseudo)
    {a : Fin l → κ} (f : Q.pieces piece a ⟶ Q.pieces piece b)
    (g : Q.pieces piece b ⟶ Q.pieces piece c)
    {R : piecesValue A a ⟶ piecesValue A b} {T : piecesValue A b ⟶ piecesValue A c}
    (hi : Hom.index R = OperadicNerve.Fam.Hom.index f.1)
    (hi' : Hom.index T = OperadicNerve.Fam.Hom.index g.1)
    {L : (planesPower B l).total ⥤ (planesPower B m).total}
    {N : (planesPower B m).total ⥤ (planesPower B n).total}
    (r : (Val σ l m).obj ⟨planesMor (F.map a b f)⟩ ≅ L)
    (r' : (Val σ m n).obj ⟨planesMor (F.map b c g)⟩ ≅ N)
    (e : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅ Hom.functor R)
    (e' : Hom.functor (S.inclHom b) ⋙ N ⋙ Hom.functor (S.projHom c) ≅ Hom.functor T)
    (x : (piecesValue A a).total) (j : Fin n)
    (ht : ∃ h, ((Hom.functor (S.projHom c)).map
        (N.map ((S.adjunction b).unit.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
          (Hom.functor (S.inclHom b)).map (e.hom.app x))) ≫
      e'.hom.app ((Hom.functor R).obj x)) j = eqToHom h) :
    cellApp ((toPieces hV).comp f g (f ≫ g) rfl ≫
        hcomp (readingCell hV f hi r e) (readingCell hV g hi' r' e')) x j ≍
      (S.proj (c j)).map ((V.planesComp r r' (F.map_comp f g).symm).hom.app
        ((Hom.functor (S.inclHom a)).obj x) j) := by
  rw [cellApp_readingCell_comp hV f g (f ≫ g) rfl hi hi' r r' e e' x]
  obtain ⟨h, ht⟩ := ht
  have key : ∀ {p q q' : (A (c j)).carrier} {u u' : p ⟶ q} (v : q ⟶ q') (h : q = q'),
      u = u' → v = eqToHom h → u ≫ v ≍ u' := by
    intro p q q' u u' v h hu hv
    subst h hu hv
    simp
  exact key _ h (congrArg (fun z => (Hom.functor (S.projHom c)).map z j)
    (V.cellApp_comp_read (F.map_comp f g).symm r r' ((Hom.functor (S.inclHom a)).obj x))) ht

/-- Two composites into one plane, with reflections in the middle that are identities and
readings that agree, are identified equally. -/
theorem comp_eq_comp_of_agrees {V : ValComparison σ ψ} (hV : S.IsStable F V.planesPseudo)
    {p : ℕ} {a : Fin l → κ} {b' : Fin p → κ} {d : Fin 1 → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece d)
    (f' : Q.pieces piece a ⟶ Q.pieces piece b') (g' : Q.pieces piece b' ⟶ Q.pieces piece d)
    (efg : f ≫ g = f' ≫ g')
    {R : piecesValue A a ⟶ piecesValue A b} {T : piecesValue A b ⟶ piecesValue A d}
    {R' : piecesValue A a ⟶ piecesValue A b'} {T' : piecesValue A b' ⟶ piecesValue A d}
    (eT : R ≫ T = R' ≫ T')
    (hi : Hom.index R = OperadicNerve.Fam.Hom.index f.1)
    (hi' : Hom.index T = OperadicNerve.Fam.Hom.index g.1)
    (hj : Hom.index R' = OperadicNerve.Fam.Hom.index f'.1)
    (hj' : Hom.index T' = OperadicNerve.Fam.Hom.index g'.1)
    {L : (planesPower B l).total ⥤ (planesPower B m).total}
    {N : (planesPower B m).total ⥤ (planesPower B 1).total}
    {L' : (planesPower B l).total ⥤ (planesPower B p).total}
    {N' : (planesPower B p).total ⥤ (planesPower B 1).total}
    (r : (Val σ l m).obj ⟨planesMor (F.map a b f)⟩ ≅ L)
    (r' : (Val σ m 1).obj ⟨planesMor (F.map b d g)⟩ ≅ N)
    (s : (Val σ l p).obj ⟨planesMor (F.map a b' f')⟩ ≅ L')
    (s' : (Val σ p 1).obj ⟨planesMor (F.map b' d g')⟩ ≅ N')
    (e : Hom.functor (S.inclHom a) ⋙ L ⋙ Hom.functor (S.projHom b) ≅ Hom.functor R)
    (e' : Hom.functor (S.inclHom b) ⋙ N ⋙ Hom.functor (S.projHom d) ≅ Hom.functor T)
    (ε : Hom.functor (S.inclHom a) ⋙ L' ⋙ Hom.functor (S.projHom b') ≅ Hom.functor R')
    (ε' : Hom.functor (S.inclHom b') ⋙ N' ⋙ Hom.functor (S.projHom d) ≅ Hom.functor T')
    (h : Agrees (V.planesComp r r' (F.map_comp f g).symm)
      (V.planesComp s s' (F.map_comp f' g').symm))
    (ht : ∀ x, ∃ h, ((Hom.functor (S.projHom d)).map
        (N.map ((S.adjunction b).unit.app (L.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
          (Hom.functor (S.inclHom b)).map (e.hom.app x))) ≫
      e'.hom.app ((Hom.functor R).obj x)) 0 = eqToHom h)
    (ht' : ∀ x, ∃ h, ((Hom.functor (S.projHom d)).map
        (N'.map ((S.adjunction b').unit.app (L'.obj ((Hom.functor (S.inclHom a)).obj x)) ≫
          (Hom.functor (S.inclHom b')).map (ε.hom.app x))) ≫
      ε'.hom.app ((Hom.functor R').obj x)) 0 = eqToHom h) :
    (toPieces hV).comp f g (f ≫ g) rfl ≫
        hcomp (readingCell hV f hi r e) (readingCell hV g hi' r' e') ≫ eqToHom eT =
      eqToHom (congrArg (fun t => ((toPieces hV).val a d).obj ⟨t⟩) efg) ≫
        (toPieces hV).comp f' g' (f' ≫ g') rfl ≫
          hcomp (readingCell hV f' hj s ε) (readingCell hV g' hj' s' ε') := by
  refine (Category.assoc _ _ _).symm.trans (cell_eq_of_heq_app _ _ _ _ fun x j => ?_)
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (heq_cellApp_readingCell_comp hV f g hi hi' r r' e e' x 0 (ht x)).trans (HEq.trans ?_
    (heq_cellApp_readingCell_comp hV f' g' hj hj' s s' ε ε' x 0 (ht' x)).symm)
  exact heq_map_of_heq _ (congrArg (fun t => ((Val σ l 1).obj
      ⟨planesMor (F.map a d t)⟩).obj ((Hom.functor (S.inclHom a)).obj x) (0 : Fin 1)) efg)
    (h _).1 (h _).2

end Parts

end Agree
section Reflect

open HalfPlane

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k}
  [MonoidalCategory (SquareZero.pr A M).carrier] [BraidedCategory (SquareZero.pr A M).carrier]
  [BalancedBraided (SquareZero.pr A M).carrier]
  {σ : DiscCocone k (SquareZero.pr A M).carrier (SquareZero.pr A M).carrier HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero.pr A M).carrier} {m : ℕ}

/-- A reading of data on planes reflected to the planes without marks is the identification from
it, for any identification of the reflected functors with identities as components. -/
theorem reflect_cellOf (V : ValComparison σ ψ)
    (hS : (SquareZero.sides A M).IsStable markedForget V.planesPseudo)
    {f : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {R : planesPower (SquareZero.pr A M) m ⟶ planesPower (SquareZero.pr A M) 1}
    {R' : planesPower A m ⟶ planesPower A 1} (L : SquareZero.Lifts R R')
    (hi : Hom.index R = OperadicNerve.Fam.Hom.index f)
    (hi' : Hom.index R' = OperadicNerve.Fam.Hom.index (unmarkPieces m 1 f).1)
    {Φ : (Fin m → (SquareZero.pr A M).carrier) ⥤ (Fin 1 → (SquareZero.pr A M).carrier)}
    (a : (Val σ m 1).obj ⟨planesMor f⟩ ≅ Φ) (hΦ : Φ = Hom.functor R)
    (e : Hom.functor ((SquareZero.sides A M).inclHom fun _ : Fin m => false) ⋙ Φ ⋙
        Hom.functor ((SquareZero.sides A M).projHom fun _ : Fin 1 => false) ≅ Hom.functor R')
    (he : ∀ x, ∃ h, e.hom.app x 0 = eqToHom h) :
    Parts.readingCell hS (unmarkPieces m 1 f) hi'
        (castRead (congrArg planesMor (markedForget_unmarkPieces f)) a) e =
      reflect hS L (V.cellOf hi a hΦ) := by
  refine cell_ext fun x => funext fun j => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine eq_of_heq ?_
  obtain ⟨h, he⟩ := he x
  have key : ∀ {p q q' q'' : A.carrier} {u : p ⟶ q} {u' : p ⟶ q'} (h : q = q'') (h' : q' = q'')
      (v : q ⟶ q''), v = eqToHom h → u ≍ u' → u ≫ v ≍ u' ≫ eqToHom h' := by
    intro p q q' q'' u u' h h' v hv hu
    subst h h' hv hu
    simp
  have keyEq : ∀ {D : Type (w + 1)} [Category.{w} D] {o o' p : D} {u : o ⟶ o'}
      {v : o' ⟶ p} (h : o = o'),
      u = eqToHom h → u ≫ v ≍ v := by
    intro D _ o o' p u v h hu
    subst h hu
    simp
  have h₁ := agrees_castRead (congrArg planesMor (markedForget_unmarkPieces f)) a
    ((SquareZero.inlPow A M m).obj x)
  have h₂ := V.cellApp_cellOf hi a hΦ ((SquareZero.inlPow A M m).obj x) 0
  have h₃ : cellApp (eqToHom (congrArg (fun t => (V.planesPseudo.val m 1).obj ⟨t⟩)
      (markedForget_unmarkPieces f)) ≫ V.cellOf hi a hΦ) ((SquareZero.inlPow A M m).obj x) 0 ≍
        (castRead (congrArg planesMor (markedForget_unmarkPieces f)) a).hom.app
          ((SquareZero.inlPow A M m).obj x) 0 :=
    ((heq_of_eq (congrFun (cellApp_comp _ _ _) 0)).trans (keyEq (congrFun
      (Functor.congr_obj (congrArg (fun t => Hom.functor ((V.planesPseudo.val m 1).obj ⟨t⟩))
        (markedForget_unmarkPieces f)) _) 0)
      ((congrFun (cellApp_eqToHom _ _) 0).trans (eqToHom_apply_fin _ _)))).trans
      (h₂.2.trans h₁.2.symm)
  refine (heq_of_eq (congrFun (Parts.cellApp_readingCell hS _ _ _ _ x) 0)).trans
    (HEq.trans ?_ (heq_of_eq (congrFun (cellApp_reflectAt hS (unmarkPieces m 1 f) L _ x) 0)).symm)
  refine key h (congrFun (Functor.congr_obj L.reflect_eq x) 0) _ he ?_ |>.trans
    (heq_of_eq (congrArg (_ ≫ ·)
      (eqToHom_apply_fin (D := A.carrier) (Functor.congr_obj L.reflect_eq x) 0).symm))
  exact heq_map_of_heq (SquareZero.fstFunctor A M) rfl h₂.1 h₃.symm
where
  eqToHom_apply_fin {D : Type (w + 1)} [Category.{w} D] {y z : Fin 1 → D} (h : y = z) (j : Fin 1) :
      eqToHom h j = eqToHom (congrFun h j) := by
    subst h
    rfl

end Reflect

/-- The colours of planes without marks. -/
abbrev unmarkedColour (n : ℕ) : Fin n → Bool := fun _ => false

/-! ### The morphisms -/

section Pieces

variable {m n : ℕ} {c : Fin m → Bool}

/-- The component of a selection of planes without marks. -/
def keptComponent (i : Fin m) (o : Option (Fin n)) (h : ∀ j, o = some j → c i = false) :
    Fam.Component (coveringClass.{w + 1}.pieces markedPiece c).fam
      (coveringClass.{w + 1}.pieces markedPiece (unmarkedColour n)).fam i :=
  match o, h with
  | none, _ => Sum.inl PUnit.unit
  | some j, h => Sum.inr ⟨j, eqToHom (congrArg markedPiece (h j rfl))⟩

theorem eq_some_of_keptComponent {i : Fin m} {j : Fin n} {g} {o : Option (Fin n)}
    {h : ∀ l, o = some l → c i = false} (e : keptComponent.{w} i o h = Sum.inr ⟨j, g⟩) :
    o = some j := by
  cases o with
  | none => exact absurd e Sum.inl_ne_inr
  | some l => exact congrArg some (congrArg Sigma.fst (Sum.inr.inj e))

variable (q : Fin m → Option (Fin n)) (h : ∀ i j, q i = some j → c i = false)
  (hinj : ∀ i i' j, q i = some j → q i' = some j → i = i')

/-- The selection of planes without marks among marked and unmarked planes. -/
def selectPieces : coveringClass.{w + 1}.pieces markedPiece c ⟶
    coveringClass.{w + 1}.pieces markedPiece (unmarkedColour n) :=
  ⟨⟨fun i => keptComponent i (q i) (h i),
      fun _ _ f _ => injective_markedForget_map f,
      fun i i' j _ _ hne e e' => absurd
        (hinj i i' j (eq_some_of_keptComponent e) (eq_some_of_keptComponent e')) hne⟩,
    coversMarks_of_marks_eq_empty _ fun _ => rfl⟩

theorem markedForget_selectPieces {h₀ h₁} : markedForget.map c (unmarkedColour n)
      (selectPieces.{w} q h hinj) =
    selectHom (X := planes.{w + 1} m) (Y := planes.{w + 1} n) q h₀ h₁ := by
  refine Subtype.ext (funext fun i => ?_)
  show mapComponent (hC := MarkedPointSurface.continuous_comp.{w + 1})
    (U' := Surface.forget.{w + 1} false) (hC' := Surface.continuous_comp.{w + 1} false)
      forgetMarksFunctor (keptComponent i (q i) (h i)) = selectComponent i (q i) (h₀ i)
  have key : ∀ (o : Option (Fin n)) (ho : ∀ j, o = some j → c i = false)
      (ho' : ∀ j, o = some j → (planes.{w + 1} m).2 i = (planes.{w + 1} n).2 j),
      mapComponent (hC := MarkedPointSurface.continuous_comp.{w + 1})
        (U' := Surface.forget.{w + 1} false) (hC' := Surface.continuous_comp.{w + 1} false)
          forgetMarksFunctor (keptComponent i o ho) = selectComponent i o ho' := by
    rintro (_ | j) ho ho'
    · rfl
    · exact congrArg (fun g => (Sum.inr ⟨j, g⟩ :
        Fam.Component (planes.{w + 1} m) (planes.{w + 1} n) i))
          (forgetMarksFunctor_map_eqToHom (ho j rfl))
  exact key (q i) (h i) (h₀ i)

end Pieces

/-- The plane beside the marked one. -/
def memberPieces : coveringClass.{w + 1}.pieces markedPiece pairColour ⟶
    coveringClass.{w + 1}.pieces markedPiece (unmarkedColour 1) :=
  selectPieces (HalfPlane.projIndex (1 : Fin 2)) (by decide) (by decide)

/-- The two planes beside the marked one. -/
def forgetFirstPieces : coveringClass.{w + 1}.pieces markedPiece tripleColour ⟶
    coveringClass.{w + 1}.pieces markedPiece (unmarkedColour 2) :=
  selectPieces (FamPseudo.twoIndex (1 : Fin 3) 2) (by decide) (by decide)

/-- Two planes without marks multiplied. -/
abbrev mulPieces : coveringClass.{w + 1}.pieces markedPiece (unmarkedColour 2) ⟶
    coveringClass.{w + 1}.pieces markedPiece (unmarkedColour 1) :=
  unmarkPieces.{w} 2 1 mulMap.toHom

theorem markedForget_memberPieces : markedForget.map pairColour (unmarkedColour 1)
    memberPieces.{w} = inertHom (planes.{w + 1} 2) (1 : Fin 2) :=
  (markedForget_selectPieces _ _ _).trans (inertHom_eq_pickHom _ _).symm

theorem markedForget_forgetFirstPieces : markedForget.map tripleColour (unmarkedColour 2)
    forgetFirstPieces.{w} = lastTwoHom :=
  markedForget_selectPieces _ _ _

theorem forgetFam_memberPieces : forgetFam.map memberPieces.{w}.1 ≍
    Fam.memberHom (Mfld2Op.withDisk (Surface.plane.{w + 1} false)) 1 := by
  refine heq_forgetFam_map_of (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ fun i => ?_
  fin_cases i
  · exact Or.inl ⟨rfl, Fam.memberHom_apply_of_ne (Mfld2Op.withDisk (Surface.plane.{w + 1} false))
      (show (0 : Fin 2) ≠ 1 by decide)⟩
  · exact Or.inr ⟨(0 : Fin 1), _, _, rfl,
      Fam.memberHom_apply_self (Mfld2Op.withDisk (Surface.plane.{w + 1} false)) (1 : Fin 2),
      HEq.rfl⟩

theorem forgetFam_forgetFirstPieces : forgetFam.map forgetFirstPieces.{w}.1 ≍
    Mfld2Op.forgetFirstHom (Surface.plane.{w + 1} false) := by
  refine heq_forgetFam_map_of (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl) _ _ fun i => ?_
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(0 : Fin 2), _, _, rfl, rfl, HEq.rfl⟩
  · exact Or.inr ⟨(1 : Fin 2), _, _, rfl, rfl, HEq.rfl⟩

theorem forgetFam_mulPieces : forgetFam.map mulPieces.{w}.1 ≍ mulMap.toHom.{w + 1} :=
  heq_of_eq (markedForget_unmarkPieces mulMap.toHom)

/-- The square of forgetting commutes. -/
theorem mulBeside_member_eq :
    markedHom.{w + 1} keepsMarks_mulBeside ≫ memberPieces = forgetFirstPieces ≫ mulPieces :=
  FamClass.wide_ext (injective_famFunctor_map _ _ ((forgetFam.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (markedForget_map_markedHom keepsMarks_mulBeside)
      markedForget_memberPieces).trans (HalfPlane.ValComparison.mulRightMap_comp_inertHom_one.trans
        ((congrArg₂ (· ≫ ·) markedForget_forgetFirstPieces
          (markedForget_unmarkPieces mulMap.toHom)).symm.trans
            (forgetFam.map_comp _ _).symm)))))

/-! ### The identifications -/

section Readings

variable {k : Type w} [Field k] (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]

/-- The second category, on the categories of the planes. -/
abbrev memberTarget : piecesValue (SquareZero.sideValue A M) pairColour ⟶
    piecesValue (SquareZero.sideValue A M) (unmarkedColour 1) :=
  (CellMap.readHom (piecesValue_pairColour A M).symm rfl).obj
    (Hom.proj (PrOp.Fam.pair M A) 1)

omit [MonoidalCategory A.carrier] in
theorem piecesValue_twoUnmarked :
    piecesValue (SquareZero.sideValue A M) (unmarkedColour 2) = PrOp.Fam.pair A A :=
  congrArg PrOp.Fam.of planesTwo_cats.symm

/-- The last two categories, on the categories of the planes. -/
abbrev forgetFirstTarget : piecesValue (SquareZero.sideValue A M) tripleColour ⟶
    piecesValue (SquareZero.sideValue A M) (unmarkedColour 2) :=
  (CellMap.readHom (piecesValue_tripleColour A M).symm (piecesValue_twoUnmarked A M).symm).obj
    (Hom.tripleSndThd M A A)

variable (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

/-- The tensor product, on the categories of the planes. -/
abbrev mulTarget : piecesValue (SquareZero.sideValue A M) (unmarkedColour 2) ⟶
    piecesValue (SquareZero.sideValue A M) (unmarkedColour 1) :=
  castPower planesTwo_cats rfl (tensorHom A hA)

/-- It is the tensor product read. -/
theorem mulTarget_eq_readHom : mulTarget A M hA =
    (CellMap.readHom (piecesValue_twoUnmarked A M).symm rfl).obj (tensorHom A hA) := by
  have key : ∀ {c : Fin 2 → Pr.{w, w, w+1} k} (hc : c = fun _ => A)
      (R : PrOp.Fam.of c ⟶ PrOp.Fam.single A) (hc' : PrOp.Fam.of c = planesPower A 2),
      castPower hc rfl R = (CellMap.readHom hc' rfl).obj R := by
    rintro c rfl R hc'
    rfl
  exact key _ _ _

variable [MonoidalRightAction A.carrier M.carrier]

omit [MonoidalRightAction A.carrier M.carrier] in
theorem actTensor_memberTarget : actTensorPieces A M hA ≫ memberTarget A M =
    forgetFirstTarget A M ≫ mulTarget A M hA := by
  rw [mulTarget_eq_readHom]
  refine ((CellMap.readHom_comp _ _ _ _ _).symm.trans (congrArg (CellMap.readHom _ _).obj ?_)).trans
    (CellMap.readHom_comp _ _ _ _ _)
  refine Subtype.ext (Prod.ext (funext fun o => ?_) rfl)
  rcases o with _ | i
  · rfl
  · fin_cases i <;> first | rfl | exact Hom.index_proj _ _ _

end Readings

section Cells

variable {k : Type w} [Field k] (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] [BraidedCategory A.carrier]
  [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

/-- The reflected selection of the plane is the second category. -/
def memberReflect :
    Hom.functor ((SquareZero.sides A M).inclHom pairColour) ⋙
        Pi.comap (fun _ : Fin 2 => SquareZero A M) ![1] ⋙
          Hom.functor ((SquareZero.sides A M).projHom (unmarkedColour 1)) ≅
      Hom.functor (memberTarget A M) :=
  NatIso.ofComponents (G := castTuple (pairCats A M).symm.symm ⋙
      Hom.functor (Hom.proj (PrOp.Fam.pair M A) 1) ⋙ castTuple rfl)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => Iso.refl (x (1 : Fin 2) : A.carrier))
    (fun {x y} f => funext fun j => by
      fin_cases j
      exact (Category.comp_id (X := (x (1 : Fin 2) : A.carrier)) _).trans
        (Category.id_comp _).symm) ≪≫
    eqToIso (functor_readFamHom (pairCats A M).symm rfl
      (Hom.proj (PrOp.Fam.pair M A) 1)).symm

/-- The reflected selection of the last two planes is that of the last two categories. -/
def forgetFirstReflect :
    Hom.functor ((SquareZero.sides A M).inclHom tripleColour) ⋙
        Pi.comap (fun _ : Fin 3 => SquareZero A M) ![1, 2] ⋙
          Hom.functor ((SquareZero.sides A M).projHom (unmarkedColour 2)) ≅
      Hom.functor (forgetFirstTarget A M) :=
  NatIso.ofComponents (G := castTuple (tripleCats A M).symm.symm ⋙
      Hom.functor (Hom.tripleSndThd M A A) ⋙ castTuple planesTwo_cats)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => Iso.refl (x (1 : Fin 3) : A.carrier)
      | 1 => Iso.refl (x (2 : Fin 3) : A.carrier))
    (fun {x y} f => funext fun j => by
      fin_cases j <;> exact (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    eqToIso (functor_readFamHom (tripleCats A M).symm planesTwo_cats
      (Hom.tripleSndThd M A A)).symm

/-- The reflected product of two objects of `A` is their tensor product. -/
def mulReflect :
    Hom.functor ((SquareZero.sides A M).inclHom (unmarkedColour 2)) ⋙
        DiscTuple.merge (SquareZero A M) 0 ⋙
          Hom.functor ((SquareZero.sides A M).projHom (unmarkedColour 1)) ≅
      Hom.functor (mulTarget A M hA) :=
  NatIso.ofComponents (G := DiscTuple.merge A.carrier 0)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => Iso.refl (MonoidalCategory.tensorObj (C := A.carrier) (x (0 : Fin 2))
          (x (1 : Fin 2))))
    (fun {x y} f => funext fun j => by
      fin_cases j
      exact (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    eqToIso (HalfPlane.functor_tensorHom hA)

variable {A M} [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)

variable (σ ψ) in
/-- The selection of the second of two planes read as that of tuples. -/
def secondRead : (HalfPlane.Val σ 2 1).obj
      ⟨HalfPlane.planesMor (inertHom (planes.{w + 1} 2) (1 : Fin 2))⟩ ≅
    Pi.comap (fun _ : Fin 2 => SquareZero A M) ![1] :=
  HalfPlane.pickRead σ ψ _ (HalfPlane.isInert_projIndex _) (HalfPlane.planesMor_inertHom _) ≪≫
    eqToIso (HalfPlane.inertLabel_eq_comap _ _ ![1] fun j => by fin_cases j; rfl)

variable (σ ψ) in
/-- The selection of the last two of three planes read as that of tuples. -/
def lastTwoRead : (HalfPlane.Val σ 3 2).obj ⟨HalfPlane.planesMor lastTwoHom.{w}⟩ ≅
    Pi.comap (fun _ : Fin 3 => SquareZero A M) ![1, 2] :=
  HalfPlane.ValComparison.lastRead (A := SquareZero.pr A M) σ ψ ≪≫
    eqToIso (HalfPlane.inertLabel_eq_comap _ _ ![1, 2] fun j => by fin_cases j <;> rfl)

/-- The plane beside the marked one identified with the second category. -/
def memberCell :
    ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val
      pairColour (unmarkedColour 1)).obj ⟨memberPieces⟩ ⟶
    memberTarget A M :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_readFamHom (pairCats A M).symm rfl (Hom.proj (PrOp.Fam.pair M A) 1)).trans
      (funext fun i => by fin_cases i <;> first | rfl | exact Hom.index_proj _ _ _))
    (HalfPlane.castRead (congrArg HalfPlane.planesMor markedForget_memberPieces)
      (secondRead (A := A) (M := M) σ ψ))
    (memberReflect A M)

/-- The two planes beside the marked one identified with the last two categories. -/
def forgetFirstCell :
    ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val
      tripleColour (unmarkedColour 2)).obj ⟨forgetFirstPieces⟩ ⟶
    forgetFirstTarget A M :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_readFamHom (tripleCats A M).symm planesTwo_cats (Hom.tripleSndThd M A A)).trans
      (funext fun i => by fin_cases i <;> rfl))
    (HalfPlane.castRead (congrArg HalfPlane.planesMor markedForget_forgetFirstPieces)
      (lastTwoRead (A := A) (M := M) σ ψ))
    (forgetFirstReflect A M)

/-- Two planes without marks multiplied, identified with the tensor product. -/
def mulPiecesCell :
    ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val
      (unmarkedColour 2) (unmarkedColour 1)).obj ⟨mulPieces⟩ ⟶
    mulTarget A M hA :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_castPower planesTwo_cats rfl (tensorHom A hA)).trans
      (funext fun i => by fin_cases i <;> rfl))
    (HalfPlane.castRead (congrArg HalfPlane.planesMor (markedForget_unmarkPieces mulMap.toHom))
      (HalfPlane.mulRead (A := SquareZero A M) σ ψ))
    (mulReflect A M hA)

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
  [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)] in
theorem exists_memberReflect_app (x : (piecesValue (SquareZero.sideValue A M) pairColour).total)
    (j : Fin 1) : ∃ h, (memberReflect A M).hom.app x j = eqToHom h := by
  refine exists_app_trans_eqToIso _ _ x j ?_
  fin_cases j
  exact ⟨rfl, rfl⟩

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
  [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)] in
theorem exists_forgetFirstReflect_app
    (x : (piecesValue (SquareZero.sideValue A M) tripleColour).total) (j : Fin 2) :
    ∃ h, (forgetFirstReflect A M).hom.app x j = eqToHom h := by
  refine exists_app_trans_eqToIso _ _ x j ?_
  fin_cases j <;> exact ⟨rfl, rfl⟩

omit [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)] in
theorem exists_mulReflect_app
    (x : (piecesValue (SquareZero.sideValue A M) (unmarkedColour 2)).total) (j : Fin 1) :
    ∃ h, (mulReflect A M hA).hom.app x j = eqToHom h := by
  refine exists_app_trans_eqToIso _ _ x j ?_
  fin_cases j
  exact ⟨rfl, rfl⟩

omit [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)] in
theorem exists_mulBesideReflect_app
    (x : (piecesValue (SquareZero.sideValue A M) tripleColour).total) (j : Fin 2) :
    ∃ h, (mulBesideReflect A M hA).hom.app x j = eqToHom h := by
  refine exists_app_trans_eqToIso _ _ x j ?_
  fin_cases j <;> exact ⟨rfl, rfl⟩

theorem agrees_mulBeside_member :
    HalfPlane.Agrees
      (V.planesComp
        (HalfPlane.castRead
          (congrArg HalfPlane.planesMor (markedForget_map_markedHom keepsMarks_mulBeside))
          (tensorLastRead V))
        (HalfPlane.castRead (congrArg HalfPlane.planesMor markedForget_memberPieces)
          (secondRead (A := A) (M := M) σ ψ))
        (markedForget.map_comp (markedHom keepsMarks_mulBeside) memberPieces).symm)
      (V.planesComp
        (HalfPlane.castRead (congrArg HalfPlane.planesMor markedForget_forgetFirstPieces)
          (lastTwoRead (A := A) (M := M) σ ψ))
        (HalfPlane.castRead (congrArg HalfPlane.planesMor (markedForget_unmarkPieces mulMap.toHom))
          (HalfPlane.mulRead (A := SquareZero A M) σ ψ))
        (markedForget.map_comp forgetFirstPieces mulPieces).symm) :=
  (HalfPlane.ValComparison.agrees_planesComp_cast (B := SquareZero.pr A M) V
      (markedForget_map_markedHom keepsMarks_mulBeside) markedForget_memberPieces
      (markedForget.map_comp (markedHom keepsMarks_mulBeside) memberPieces).symm
      ⟨_, rfl⟩ ⟨_, rfl⟩).trans
    ((HalfPlane.ValComparison.agrees_mulRight_one (A := SquareZero.pr A M) V).trans
      (HalfPlane.ValComparison.agrees_planesComp_cast (B := SquareZero.pr A M) V
        markedForget_forgetFirstPieces (markedForget_unmarkPieces mulMap.toHom)
        (markedForget.map_comp forgetFirstPieces mulPieces).symm
        ⟨_, rfl⟩ ⟨rfl, (Iso.trans_refl _).symm⟩).symm)

/-- **The square of forgetting beside the marked plane.**  The data read multiplying beside the
marked plane and forgetting it as forgetting it and multiplying. -/
theorem mulBeside_member :
    (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
      (markedHom keepsMarks_mulBeside) memberPieces _ rfl ≫
        hcomp (mulBesideCell hA V) (memberCell V) ≫ eqToHom (actTensor_memberTarget A M hA) =
      eqToHom (congrArg
          (fun f => ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val
            tripleColour (unmarkedColour 1)).obj ⟨f⟩)
          mulBeside_member_eq) ≫
        (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
          forgetFirstPieces mulPieces _ rfl ≫
          hcomp (forgetFirstCell V) (mulPiecesCell hA V) := by
  unfold mulBesideCell memberCell forgetFirstCell mulPiecesCell
  exact Parts.comp_eq_comp_of_agrees (isStable_planesPseudo (A := A) (M := M) V) _ _ _ _
    mulBeside_member_eq (actTensor_memberTarget A M hA) _ _ _ _ _ _ _ _ _ _ _ _
    (agrees_mulBeside_member V)
    (fun x => Parts.exists_tail_eq_eqToHom _ (exists_mulBesideReflect_app hA x) _ 0
      (exists_memberReflect_app _ 0) ⟨rfl, rfl⟩)
    (fun x => Parts.exists_tail_eq_eqToHom _ (exists_forgetFirstReflect_app x) _ 0
      (exists_mulReflect_app (M := M) hA ((Hom.functor (forgetFirstTarget A M)).obj x) 0)
        ⟨rfl, MonoidalCategory.id_tensorHom_id _ _⟩)

/-- The square, with the tensor product read between equal families. -/
theorem mulBeside_member_read :
    (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
      (markedHom keepsMarks_mulBeside) memberPieces _ rfl ≫
        hcomp (mulBesideCell hA V) (memberCell V) ≫
          eqToHom ((actTensor_memberTarget A M hA).trans
            (congrArg (_ ≫ ·) (mulTarget_eq_readHom A M hA))) =
      eqToHom (congrArg
          (fun f => ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val
            tripleColour (unmarkedColour 1)).obj ⟨f⟩)
          mulBeside_member_eq) ≫
        (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
          forgetFirstPieces mulPieces _ rfl ≫
          hcomp (forgetFirstCell V)
            (mulPiecesCell hA V ≫ eqToHom (mulTarget_eq_readHom A M hA)) :=
  key (mulTarget_eq_readHom A M hA) (mulBeside_member hA V)
where
  key {X Y Z : PrOp.Fam.{w} k} {R : X ⟶ Y} {T T' : Y ⟶ Z} {v₁ : X ⟶ Y} {v₂ : Y ⟶ Z}
      {o o' t : X ⟶ Z} {c : o ⟶ t} {u : o ⟶ o'} {d : o' ⟶ v₁ ≫ v₂} {a : v₁ ⟶ R} {b : v₂ ⟶ T}
      {S : X ⟶ Z} {e : t ⟶ S} {eT : S = R ≫ T} (h : T = T')
      (H : c ≫ e ≫ eqToHom eT = u ≫ d ≫ hcomp a b) :
      c ≫ e ≫ eqToHom (eT.trans (congrArg (R ≫ ·) h)) = u ≫ d ≫ hcomp a (b ≫ eqToHom h) := by
    subst h
    rw [eqToHom_refl, Category.comp_id]
    exact H

/-- The multiplication of planes without marks is the reflected one of the extension. -/
theorem mulPiecesCell_eq_reflect
    (hB : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (SquareZero.pr A M).carrier))) :
    mulPiecesCell hA V = reflect (isStable_planesPseudo (A := A) (M := M) V)
      (lifts_tensor hA hB) (HalfPlane.ValComparison.mulCell (A := SquareZero.pr A M) V hB) :=
  reflect_cellOf (A := A) (M := M) V _ (lifts_tensor hA hB) _ _
    (HalfPlane.mulRead (A := SquareZero A M) σ ψ) _ (mulReflect A M hA)
    fun x => exists_mulReflect_app hA x 0

end Cells

/-! ### The lifts -/

/-- A triangle of covering morphisms with the first plane marked before a vertex is a lift of the
triangle under it. -/
theorem isFirstMarkedLiftUpTo_partTriangle {X' Y' Z' : coveringClass.{w + 1}.Wide} {n : ℕ}
    (hA : ∀ i : Fin X'.fam.1, X'.fam.2 i = if i.val = 0 ∧ 0 < n then markedPlane else plane)
    (hB : ∀ i : Fin Y'.fam.1, Y'.fam.2 i = if i.val = 0 ∧ 1 < n then markedPlane else plane)
    (hC : ∀ i : Fin Z'.fam.1, Z'.fam.2 i = if i.val = 0 ∧ 2 < n then markedPlane else plane)
    {X Y Z : SurfaceFamilies.{w + 1}} (eA : forgetFam.obj X'.fam = X)
    (eB : forgetFam.obj Y'.fam = Y) (eC : forgetFam.obj Z'.fam = Z) {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z}
    {f : X' ⟶ Y'} {g : Y' ⟶ Z'} (hf : forgetFam.map f.1 ≍ f₀) (hg : forgetFam.map g.1 ≍ g₀)
    (h₀ : 0 < n → 0 < X'.fam.1) (h₁ : 1 < n → 0 < Y'.fam.1) (h₂ : 2 < n → 0 < Z'.fam.1) :
    IsFirstMarkedLiftUpTo n (partTriangle (P := coveringPart.{w}) (X := ⟨X', trivial⟩)
        (Y := ⟨Y', trivial⟩) (Z := ⟨Z', trivial⟩) f g (Path.refl (f ≫ g))).simplex
      (OperadicNerve.triangle f₀ g₀ (Path.refl (f₀ ≫ g₀))) := by
  subst eA eB eC
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  refine ⟨(nerveMap_triangle continuous_val _ _ _).trans
    (OperadicNerve.triangle_congr rfl rfl fun _ => forgetFam.map_comp f.1 g.1), fun v => ?_,
    fun v => ?_⟩
  all_goals
    obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases j
  exacts [hA, hB, hC, h₀, h₁, h₂]

theorem forgetFam_obj_twoUnmarked :
    forgetFam.obj (coveringClass.{w + 1}.pieces markedPiece (unmarkedColour 2)).fam =
      planes.{w + 1} 2 :=
  rfl

/-- The square of forgetting on marked and unmarked planes has the two triangles of marked
surfaces. -/
theorem isMulBesideLifts_pieces :
    IsMulBesideLifts
      (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam tripleColour))
        (Y := wideObj (markedFam pairColour)) (Z := wideObj (markedFam (unmarkedColour 1)))
        (markedHom keepsMarks_mulBeside) memberPieces (Path.refl _)).simplex
      (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam tripleColour))
        (Y := wideObj (markedFam (unmarkedColour 2))) (Z := wideObj (markedFam (unmarkedColour 1)))
        forgetFirstPieces mulPieces (Path.refl _)).simplex :=
  ⟨isFirstMarkedLiftUpTo_partTriangle
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i; rfl) forgetFam_obj_tripleColour forgetFam_obj_pairColour rfl
      forgetFam_mulBeside forgetFam_memberPieces
      (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by decide)),
    isFirstMarkedLiftUpTo_partTriangle
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i; rfl) forgetFam_obj_tripleColour forgetFam_obj_twoUnmarked rfl
      forgetFam_forgetFirstPieces forgetFam_mulPieces
      (fun _ => by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩

end FactorizationHomology.Bridge

end
