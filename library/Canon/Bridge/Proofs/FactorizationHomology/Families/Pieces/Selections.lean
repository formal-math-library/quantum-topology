/-
Morphisms that select pieces and the readings of data on pieces at them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesComparison
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Retract

/-!
# Selections of pieces

A morphism of families of pieces selects when its members are members of the same kind of the
source with identity components, and no other member is kept.

* `PiecesPseudo.HasSelections`: selections are read as selections of the variables.
* `PiecesPseudo.eval_comp_carrierCast`: evaluations in categories written otherwise.
* `Parts.hasSelections_toPieces`: data restricted to reflective parts read selections as
  selections when the data on planes do.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}
  {Q : FamClass U hC} {piece : κ → C} {A : κ → Pr.{w, w, w+1} k}

namespace PiecesPseudo

/-- Evaluations at equal members, in categories written otherwise. -/
theorem eval_comp_carrierCast {n : ℕ} (c : Fin n → κ) {l l' : Fin n} (e : l = l')
    {B B' : Pr.{w, w, w+1} k} (h : A (c l) = B) (h₁ : B = B') (h' : A (c l') = B') :
    (Pi.eval (fun i => (piecesValue A c).cat i) l ⋙ carrierCast h) ⋙ carrierCast h₁ =
      Pi.eval (fun i => (piecesValue A c).cat i) l' ⋙ carrierCast h' := by
  subst e h₁
  rfl

/-- Morphisms that select pieces are read as the selections of the variables. -/
def HasSelections (V : PiecesPseudo k Q piece A) : Prop :=
  ∀ {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ} (f : Q.pieces piece c ⟶ Q.pieces piece d)
    (σ : Fin n → Fin m) (hσ : ∀ j, c (σ j) = d j),
    (∀ j, f.1.1 (σ j) = Sum.inr ⟨j, eqToHom (congrArg piece (hσ j))⟩) →
    (∀ i j, OperadicNerve.Fam.Hom.index f.1 i = some j → i = σ j) →
      Nonempty (PrOp.Fam.Hom.functor ((V.val c d).obj ⟨f⟩) ≅
        Functor.pi' fun j => Pi.eval (fun i => (piecesValue A c).cat i) (σ j) ⋙
          carrierCast (congrArg A (hσ j)))

end PiecesPseudo

namespace Parts

variable {B : Pr.{w, w, w+1} k}

/-- Including a part and reflecting into the same part is no change. -/
def castIso (S : Parts B A) {b b' : κ} (h : b = b') :
    S.incl b ⋙ S.proj b' ≅ carrierCast (congrArg A h) := by
  subst h
  exact @asIso _ _ _ _ (S.adj b).counit (S.isIso_counit b)

variable {S : Parts B A} {F : PlanesForget Q piece} {V : PlanesPseudo B}

/-- Data restricted to reflective parts read selections as selections, when the data on planes do
and selections of pieces are selections of planes. -/
theorem hasSelections_toPieces (hV : S.IsStable F V)
    (hS : V.HasSelections)
    (hF : ∀ {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ} (f : Q.pieces piece c ⟶ Q.pieces piece d)
      {i : Fin m} {j : Fin n} (h : c i = d j),
      f.1.1 i = Sum.inr ⟨j, eqToHom (congrArg piece h)⟩ →
        (F.map c d f).1 i = Sum.inr ⟨j, 𝟙 (Surface.plane.{w + 1} false)⟩) :
    (toPieces hV).HasSelections := fun {m n c d} f σ hσ h₁ h₂ => by
  obtain ⟨e⟩ := hS (F.map c d f) σ (fun j => hF f (hσ j) (h₁ j))
    fun i j h => h₂ i j ((congrFun (F.index_map f) i).symm.trans h)
  exact ⟨Functor.isoWhiskerLeft (PrOp.Fam.Hom.functor (S.inclHom c))
      (Functor.isoWhiskerRight e (PrOp.Fam.Hom.functor (S.projHom d))) ≪≫
    NatIso.pi' fun j => Functor.isoWhiskerLeft
      (Pi.eval (fun i => (piecesValue A c).cat i) (σ j)) (S.castIso (hσ j))⟩

end Parts

end FactorizationHomology.Bridge

end
