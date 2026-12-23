/-
Two pairs of colours put in at the head in either order, as moves.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MoveComposites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps

/-!
# Two pairs in either order

The move of a pair at the head lifts past two letters by cells which carry their colours past the
pair.  Two pairs at the head are read in either order, up to the square of the pair in front, and
the exchange of two letters commutes with the lift past both of a cell which carries their
passage.

## Main results

* `Push.Move.agrees_pairTwo`: two pairs at the head in either order.
* `Push.Move.pull_pairTwo`: both orders carry automorphisms alike along the square of a pair.
* `Push.Move.agrees_exchangeLift`: an exchange commutes with the lift of a cell past two letters.
* `Push.pull_pairs_swap`, `Push.pairPast_exchange`: both on the rows of a component.
-/

universe o w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q q' : ℕ}
  {L L' : List PUnit.{o + 1}}

/-- **Two pairs at the head are read in either order, up to the square of the pair in front.** -/
theorem Move.agrees_pairTwo (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶ tensorObj a a)
    {c d x y : Fin q} (cs : NestColouring q L)
    (ex : Forest.Carries (Forest.act m q x) (Forest.act m q x) (Forest.pairAct m k c d))
    (ey : Forest.Carries (Forest.act m q y) (Forest.act m q y) (Forest.pairAct m k c d)) :
    let behind :=
      (Move.mk (tensorHom (𝟙 a) (tensorHom (𝟙 a) (coevHead k (nest (Forest.letterObj a) L))))
          (Forest.liftCellMap (L := PUnit.unit :: L)
            (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (cs := (y, c, d, cs))
            (cs' := (y, cs)) x ex
            (Forest.liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (c, d, cs))
              (cs' := cs) y ey (Forest.pairCell (i := i) k c d cs)))).comp
        ((Move.mk (coevHead k (nest (Forest.letterObj a) L))
          (Forest.pairCell (i := i) k x y cs)).after (Forest.pairAct m k c d))
    Move.Agrees
      ((Move.mk (coevHead k (nest (Forest.letterObj a) (PUnit.unit :: PUnit.unit :: L)))
          (Forest.pairCell (i := i) (L := PUnit.unit :: PUnit.unit :: L) k x y (c, d, cs))).comp
        ((Move.mk (coevHead k (nest (Forest.letterObj a) L))
          (Forest.pairCell (i := i) k c d cs)).after (Forest.pairAct m k x y)))
      (Move.mk behind.map (behind.iso ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Forest.pairSquare k ex ey).symm ≪≫ (α_ _ _ _).symm)) := by
  intro behind
  refine ⟨coevHeadNat k (coevHead k (nest (Forest.letterObj a) L)), Iso.ext ?_⟩
  have hc := Forest.isCompatible_pairCell (i := i) (L := L)
    (L' := PUnit.unit :: PUnit.unit :: L) (f := coevHead k (nest (Forest.letterObj a) L))
    (H := Forest.pairAct m k c d) (cs := cs)
    (cs' := ((c, d, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: L)))
    (s := Forest.pairCell k c d cs) k ex ey
  simp only [BicatSquare.IsCompatible] at hc
  simp only [behind, Move.comp, Move.after, liftCellMap_eq_stepSquare]
  generalize Forest.pairSquare k ex ey = π at hc ⊢
  generalize coevHeadNat k (coevHead k (nest (Forest.letterObj a) L)) = N at hc ⊢
  generalize Forest.stepSquare (Forest.stepSquare (Forest.pairCell (i := i) k c d cs) ey) ex = S
    at hc ⊢
  generalize Forest.pairCell (i := i) (L := PUnit.unit :: PUnit.unit :: L) k x y (c, d, cs) = P
    at hc ⊢
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at hc ⊢
  have h := congrArg (fun t => (α_ _ _ _).hom ≫ t ≫ (α_ _ _ _).hom ≫
    Forest.openForest m i q cs ◁ π.inv ≫ (α_ _ _ _).inv) hc
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

/-- **Both orders of two pairs carry automorphisms alike, along the square of the pair in
front.** -/
theorem Move.pull_pairTwo (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶ tensorObj a a)
    {c d x y : Fin q} (cs : NestColouring q L)
    (ex : Forest.Carries (Forest.act m q x) (Forest.act m q x) (Forest.pairAct m k c d))
    (ey : Forest.Carries (Forest.act m q y) (Forest.act m q y) (Forest.pairAct m k c d))
    (z : Aut (Forest.openForest m i q
      (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (x, y, c, d, cs))) :
    ((Move.mk (coevHead k (nest (Forest.letterObj a) (PUnit.unit :: PUnit.unit :: L)))
          (Forest.pairCell (i := i) (L := PUnit.unit :: PUnit.unit :: L) k x y (c, d, cs))).comp
        ((Move.mk (coevHead k (nest (Forest.letterObj a) L))
          (Forest.pairCell (i := i) k c d cs)).after (Forest.pairAct m k x y))).pull z =
      carryHom (α_ _ _ _ ≪≫ whiskerLeftIso (Forest.openForest m i q cs)
          (Forest.pairSquare k ex ey).symm ≪≫ (α_ _ _ _).symm)
        (((Move.mk (coevHead k (nest (Forest.letterObj a) L))
            (Forest.pairCell (i := i) k x y cs)).after (Forest.pairAct m k c d)).pull
          ((Move.mk
            (tensorHom (𝟙 a) (tensorHom (𝟙 a) (coevHead k (nest (Forest.letterObj a) L))))
            (Forest.liftCellMap (L := PUnit.unit :: L)
              (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (cs := (y, c, d, cs))
              (cs' := (y, cs)) x ex
              (Forest.liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L)
                (cs := (c, d, cs)) (cs' := cs) y ey
                (Forest.pairCell (i := i) k c d cs)))).pull z)) := by
  rw [(Move.agrees_pairTwo k cs ex ey).pull_eq, ← Move.pull_comp]
  exact Iso.ext (by simp)

/-- **An exchange commutes with the lift of a cell past both letters.** -/
theorem Move.agrees_exchangeLift {f : nest (Forest.letterObj a) L ⟶ nest (Forest.letterObj a) L'}
    {H : Forest.slots a q ⟶ Forest.slots a q'} {cs : NestColouring q L}
    {cs' : NestColouring q' L'} {c d : Fin q} {c' d' : Fin q'}
    {σ : Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c) (Forest.act m q d)}
    {σ' : Forest.Carries (Forest.shift (Forest.act m q' c')) (Forest.act m q' c')
      (Forest.act m q' d')}
    (s : BicatSquare (Forest.openForest m i q cs) (Forest.openForest m i q' cs') f H)
    (ec : Forest.Carries (Forest.act m q c) (Forest.act m q' c') H)
    (ed : Forest.Carries (Forest.act m q d) (Forest.act m q' d') H)
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ed) ec)
      (BicatSquare.paste ec.shift ed) σ σ') :
    Move.Agrees
      ((Move.exchange (Forest.openForest m i q' cs') σ').comp
        ⟨tensorHom (𝟙 a) (tensorHom (𝟙 a) f),
          Forest.liftCellMap (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (cs := (d', cs'))
            (cs' := (d, cs)) c' ec (Forest.liftCellMap d' ed s)⟩)
      ((Move.mk (tensorHom (𝟙 a) (tensorHom (𝟙 a) f))
          (Forest.liftCellMap (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (cs := (c', cs'))
            (cs' := (c, cs)) d' ed (Forest.liftCellMap c' ec s))).comp
        ((Move.exchange (Forest.openForest m i q cs) σ).after H)) := by
  refine ⟨swapHeadNat (𝟙 a) (𝟙 a) f, Iso.ext ?_⟩
  have hc := Forest.isCompatible_exchangeCell (i := i) (s := s) ec ed hp
  simp only [BicatSquare.IsCompatible] at hc
  simp only [Move.comp, Move.after, liftCellMap_eq_stepSquare]
  rw [show (Move.exchange (Forest.openForest m i q cs) σ).iso = Forest.exchangeCell σ cs from rfl,
    show (Move.exchange (Forest.openForest m i q' cs') σ').iso =
      Forest.exchangeCell σ' cs' from rfl]
  generalize swapHeadNat (𝟙 a) (𝟙 a) f = N at hc ⊢
  generalize Forest.stepSquare (Forest.stepSquare s ec) ed = S₁ at hc ⊢
  generalize Forest.stepSquare (Forest.stepSquare s ed) ec = S₂ at hc ⊢
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at hc ⊢
  refine (congrArg (fun t => (α_ _ _ _).hom ≫ t) hc).trans ?_
  simp only [Iso.hom_inv_id_assoc]
  rfl

section Rows

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {n : ℕ}

/-- **Two pairs on a row in either order.** -/
theorem pull_pairs_swap (L : List PUnit.{u + 1})
    (y : Aut (row D.mul D.unit (0 : Fin (n + 1))
      (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L))) :
    ((pairFront D n L).andAfter (newestPair (D := D) n)).pull
        ((pairFront D n (PUnit.unit :: PUnit.unit :: L)).pull y) =
      carryHom (whiskerLeftIso (row D.mul D.unit (0 : Fin (n + 1)) L)
          (Forest.pairSquare (D.unit ≫ D.comul)
            (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
            (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)).symm)
        (((pairFront D n L).andAfter (newestPair (D := D) n)).pull
          ((pairPast D n (pairPast D n (pairFront D n L))).pull y)) := by
  have h := Move.pull_pairTwo (i := D.unit) (D.unit ≫ D.comul) (c := 0) (d := 0) (x := 0) (y := 0)
    (constNest (0 : Fin (n + 1)) L)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0) y
  rw [Move.pull_comp] at h
  have e : ∀ z, ((pairFront D n L).andAfter (newestPair (D := D) n)).pull z =
      carryHom (α_ _ _ _) (((pairFront D n L).after (newestPair (D := D) n)).pull z) :=
    fun z => Iso.ext (by simp [Move.andAfter, Move.after])
  rw [e, e]
  refine (congrArg (carryHom (α_ _ _ _)) h).trans ?_
  exact Iso.ext (by simp [pairPast, pairFront])

/-- **An exchange passes a pair behind two further letters.** -/
theorem pairPast_exchange (hY : IsPassSlide D) {L L' : List PUnit.{u + 1}}
    (μ : Move (row D.mul D.unit (0 : Fin (n + 1)) L')
      (row D.mul D.unit (0 : Fin (n + 1)) L ≫ newestPair (D := D) n))
    (y : Aut (row D.mul D.unit (0 : Fin (n + 1)) (PUnit.unit :: PUnit.unit :: L'))) :
    (pairPast D n (pairPast D n μ)).pull
        ((Move.exchange (row D.mul D.unit (0 : Fin (n + 1)) L')
          (Forest.pass D.mul D.assoc D.braid (n + 1) 0 0)).pull y) =
      ((Move.exchange (row D.mul D.unit (0 : Fin (n + 1)) L)
          (Forest.pass D.mul D.assoc D.braid (n + 1) 0 0)).after (newestPair (D := D) n)).pull
        ((pairPast D n (pairPast D n μ)).pull y) := by
  have h := Move.agrees_exchangeLift μ.iso _ _ (isPassNatural_pair hY (0 : Fin (n + 1)) 0 0 0)
  rw [← Move.pull_comp, ← Move.pull_comp]
  exact congrArg (fun φ : _ →* _ => φ y) h.pull_eq

end Rows

end BordismPresentation.Push
