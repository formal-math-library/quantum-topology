/-
Readings of data restricted to reflective parts, at composites, paths and identities.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Retract

/-!
# Readings on the parts

When data on families of planes are read by functors, the data restricted to reflective parts are
read by the reflections of those functors.  At a composite the reading of the second morphism is
applied to that of the first, reflected in the middle.

* `Parts.cellApp_compCell_read`: readings at composites.
* `Parts.cellApp_map_read`: readings along classes of paths.
* `Parts.cellApp_unitCell`: the comparison at an identity.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

section Paste

variable {Y₀ Y Z W : Type*} [Category Y₀] [Category Y] [Category Z] [Category W]
  {S : Y ⥤ Y₀} {I : Y₀ ⥤ Y} (adj : S ⊣ I)

/-- A reading after a reflection in the middle. -/
theorem paste_read {G M : Y ⥤ Z} (β : G ⟶ M) (R : Z ⥤ W) {X U : Y} (α : X ⟶ U) {y : Y₀}
    (t : S.obj U ⟶ y) {o : Z} (c : o ⟶ G.obj X) {z : W} (s : R.obj (M.obj (I.obj y)) ⟶ z) :
    (R.map c ≫ R.map (G.map (adj.unit.app X))) ≫ R.map (G.map (I.map (S.map α ≫ t))) ≫
        R.map (β.app (I.obj y)) ≫ s =
      R.map (c ≫ G.map α ≫ β.app U) ≫ R.map (M.map (adj.unit.app U ≫ I.map t)) ≫ s := by
  have hu : adj.unit.app X ≫ I.map (S.map α ≫ t) = α ≫ adj.unit.app U ≫ I.map t := by
    rw [I.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (adj.unit.naturality α).symm
  simp only [Category.assoc, ← R.map_comp_assoc]
  rw [← G.map_comp_assoc, hu, G.map_comp_assoc, ← β.naturality]

end Paste

namespace Parts

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {B : Pr.{w, w, w+1} k} {A : κ → Pr.{w, w, w+1} k} {S : Parts B A} {Q : FamClass U hC}
  {piece : κ → C} {F : PlanesForget Q piece} {V : PlanesPseudo B} (hV : S.IsStable F V)

/-- The reading at a composite, from readings of the two factors. -/
theorem cellApp_compCell_read {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece c)
    (h : Q.pieces piece a ⟶ Q.pieces piece c) (e : f ≫ g = h) (x : (piecesValue A a).total)
    {M : (planesPower B m).total ⥤ (planesPower B n).total}
    (β : PrOp.Fam.Hom.functor ((V.val m n).obj ⟨F.map b c g⟩) ⟶ M)
    {Y : (planesPower B m).total}
    (α : (PrOp.Fam.Hom.functor ((V.val l m).obj ⟨F.map a b f⟩)).obj
      ((PrOp.Fam.Hom.functor (S.inclHom a)).obj x) ⟶ Y)
    {y : (piecesValue A b).total} (t : (PrOp.Fam.Hom.functor (S.projHom b)).obj Y ⟶ y)
    {z : (piecesValue A c).total}
    (s : (PrOp.Fam.Hom.functor (S.projHom c)).obj
      (M.obj ((PrOp.Fam.Hom.functor (S.inclHom b)).obj y)) ⟶ z) :
    cellApp (compCell hV f g h e) x ≫
        (PrOp.Fam.Hom.functor ((S.conj b c).obj ((V.val m n).obj ⟨F.map b c g⟩))).map
            ((PrOp.Fam.Hom.functor (S.projHom b)).map α ≫ t) ≫
          (PrOp.Fam.Hom.functor (S.projHom c)).map
              (β.app ((PrOp.Fam.Hom.functor (S.inclHom b)).obj y)) ≫ s =
      (PrOp.Fam.Hom.functor (S.projHom c)).map
          (cellApp (V.comp (F.map a b f) (F.map b c g) (F.map a c h)
              ((F.map_comp f g).symm.trans (congrArg (F.map a c) e)))
              ((PrOp.Fam.Hom.functor (S.inclHom a)).obj x) ≫
            (PrOp.Fam.Hom.functor ((V.val m n).obj ⟨F.map b c g⟩)).map α ≫ β.app Y) ≫
        (PrOp.Fam.Hom.functor (S.projHom c)).map
            (M.map ((S.adjunction b).unit.app Y ≫
              (PrOp.Fam.Hom.functor (S.inclHom b)).map t)) ≫ s :=
  (congrArg (· ≫ _) (cellApp_compCell hV f g h e x)).trans
    (paste_read (S.adjunction b) β (PrOp.Fam.Hom.functor (S.projHom c)) α t _ s)

/-- The value at a class of paths, reflected. -/
theorem cellApp_map_read {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ}
    {f f' : Q.pieces piece c ⟶ Q.pieces piece d} (q : Path.Homotopic.Quotient f f')
    (x : (piecesValue A c).total) :
    cellApp ((FundamentalGroupoid.map (F.map c d) ⋙ V.val m n ⋙ S.conj c d).map
        (X := ⟨f⟩) (Y := ⟨f'⟩) q) x =
      (PrOp.Fam.Hom.functor (S.projHom d)).map
        (cellApp ((V.val m n).map (X := ⟨F.map c d f⟩) (Y := ⟨F.map c d f'⟩) (q.map (F.map c d)))
          ((PrOp.Fam.Hom.functor (S.inclHom c)).obj x)) :=
  cellApp_conj_map c d _ x

/-- The comparison at an identity, reflected. -/
theorem cellApp_unitCell {n : ℕ} (c : Fin n → κ) (x : (piecesValue A c).total) :
    cellApp (unitCell (S := S) (F := F) (V := V) c) x =
      (PrOp.Fam.Hom.functor (S.projHom c)).map
          (cellApp (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) (F.map_id c)) ≫ V.unit n)
            ((PrOp.Fam.Hom.functor (S.inclHom c)).obj x)) ≫
        (S.adjunction c).counit.app x :=
  (cellApp_comp _ _ x).trans (congrArg (· ≫ _) (cellApp_conj_map c c _ x))

end Parts

end FactorizationHomology.Bridge

end
