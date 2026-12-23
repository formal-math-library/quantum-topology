/-
Readings of one coordinate of data restricted to reflective parts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.RetractReadings

/-!
# Readings at a coordinate

An equation of the data on families of planes at a loop at an identity gives one of the data
restricted to reflective parts, coordinate by coordinate.

* `Parts.coordRead_unitCell`: loops at an identity through the comparison there.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.Parts

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {B : Pr.{w, w, w+1} k} {A : κ → Pr.{w, w, w+1} k} {S : Parts B A} {Q : FamClass U hC}
  {piece : κ → C} {F : PlanesForget Q piece} {V : PlanesPseudo B} (hV : S.IsStable F V)

/-- A loop at an identity, read through the comparison at that identity. -/
theorem coordRead_unitCell {n : ℕ} {c : Fin n → κ}
    (γ : Path (𝟙 (Q.pieces piece c)) (𝟙 (Q.pieces piece c)))
    (x : (piecesValue A c).total) (j : Fin n)
    (τ₀ : (Hom.functor (S.inclHom c)).obj x j ⟶ (Hom.functor (S.inclHom c)).obj x j)
    (τ : x j ⟶ x j)
    (h : cellApp ((V.val n n).map (X := ⟨F.map c c (𝟙 _)⟩) (Y := ⟨F.map c c (𝟙 _)⟩)
          (Path.Homotopic.Quotient.mk (γ.map (F.map c c).continuous))) ((Hom.functor (S.inclHom c)).obj x) j ≫
        cellApp (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) (F.map_id c)) ≫ V.unit n)
          ((Hom.functor (S.inclHom c)).obj x) j =
      cellApp (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) (F.map_id c)) ≫ V.unit n)
          ((Hom.functor (S.inclHom c)).obj x) j ≫ τ₀)
    (hτ : (S.proj (c j)).map τ₀ ≫ (S.adj (c j)).counit.app (x j) =
      (S.adj (c j)).counit.app (x j) ≫ τ) :
    (Pi.eval (fun i => (piecesValue A c).cat i) j).map
        (cellApp (((toPieces hV).val c c).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩)
          (Path.Homotopic.Quotient.mk γ)) x) ≫
          (Pi.eval (fun i => (piecesValue A c).cat i) j).map (cellApp (unitCell c) x) =
      (Pi.eval (fun i => (piecesValue A c).cat i) j).map (cellApp (unitCell (S := S) (F := F)
        (V := V) c) x) ≫ τ := by
  refine (congrArg₂ (· ≫ ·) (congrFun (cellApp_map_read (Path.Homotopic.Quotient.mk γ) x) j)
    (congrFun (cellApp_unitCell c x) j)).trans
      (Eq.trans ?_ (congrArg (· ≫ τ) (congrFun (cellApp_unitCell c x) j)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((S.proj (c j)).map_comp _ _).symm.trans
      ((congrArg (S.proj (c j)).map h).trans ((S.proj (c j)).map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hτ).trans (Category.assoc _ _ _).symm)

end FactorizationHomology.Bridge.Parts

end
