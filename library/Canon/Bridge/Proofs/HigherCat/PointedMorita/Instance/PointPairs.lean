import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointCapCup
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointSnakeSecond
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakePerturbed
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.PointReversal

/-!
# The caps and cups of points of cells

The caps and cups of the points of cells of composite algebras are caps and cups of points for
the reversal of the ground, and maps of ambients keep them.

## Main definitions and results

* `HigherCat.Bridge.isIso_snakes_capChain`
* `HigherCat.Bridge.pointPairs`, `HigherCat.Bridge.pointPairs_mor_cap`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.PointedMorita.SquareData.Pairing

variable {C : SquareData.{u}} {n : ℕ} (D : Pairing C n)

/-- Both snakes are invertible when each is after putting an invertible endomorphism in its
middle. -/
theorem isIso_snakes_of_exists
    (h : ∃ b, C.IsIso (n := n) b ∧ C.src b = D.Y ∧ C.tgt b = D.Y ∧
      ∀ g g', C.IsIso (C.comp (C.comp (C.tenM (C.one D.X) D.T)
        (C.tenM (C.one D.X) (C.tenM b (C.one D.X))) g) (C.tenM D.S (C.one D.X)) g'))
    (h' : ∃ b, C.IsIso (n := n) b ∧ C.src b = D.X ∧ C.tgt b = D.X ∧
      ∀ g g', C.IsIso (C.comp (C.comp (C.tenM D.T (C.one D.Y))
        (C.tenM (C.tenM (C.one D.Y) b) (C.one D.Y)) g) (C.tenM (C.one D.Y) D.S) g')) :
    C.IsIso D.snake ∧ C.IsIso D.snake' := by
  obtain ⟨b, hb, bs, bt, k⟩ := h
  obtain ⟨a, ha, as, at₀, k'⟩ := h'
  exact D.isIso_snakes_of_middle (C.isIso_one _) hb (C.isIso_one _) ha (C.isIso_one _)
    (C.isIso_one _) (C.src_one _) (C.tgt_one _) bs bt (C.src_one _) (C.tgt_one _) as at₀
    (C.src_one _) (C.tgt_one _) (C.src_one _) (C.tgt_one _) k k'

end HigherCat.PointedMorita.SquareData.Pairing

namespace HigherCat.Bridge

open GammaFibred PointedMorita
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n)

/-- **Both snakes of the cap and the cup of a point are invertible.** -/
theorem isIso_snakes_capChain {a : ℕ} (ha : a ≤ 1) (x : GroundPoints S hn hgood hj₀ hj a) :
    (∀ h, (chains (cellsSegal S hn hgood hj₀ hj)).IsIso
      ((chains (cellsSegal S hn hgood hj₀ hj)).comp
        ((chains (cellsSegal S hn hgood hj₀ hj)).tenM
          ((chains (cellsSegal S hn hgood hj₀ hj)).one
            (Fam.ofPoint ((pointsFun S hn hgood hj₀ hj a).obj x)))
          (cupChain S hn hgood hj₀ hj ha x))
        ((chains (cellsSegal S hn hgood hj₀ hj)).tenM (capChain S hn hgood hj₀ hj ha x)
          ((chains (cellsSegal S hn hgood hj₀ hj)).one
            (Fam.ofPoint ((pointsFun S hn hgood hj₀ hj a).obj x)))) h)) ∧
    (∀ h, (chains (cellsSegal S hn hgood hj₀ hj)).IsIso
      ((chains (cellsSegal S hn hgood hj₀ hj)).comp
        ((chains (cellsSegal S hn hgood hj₀ hj)).tenM (cupChain S hn hgood hj₀ hj ha x)
          ((chains (cellsSegal S hn hgood hj₀ hj)).one
            (Fam.ofPoint ((partnerFun S hn hgood hj₀ hj a).obj x))))
        ((chains (cellsSegal S hn hgood hj₀ hj)).tenM
          ((chains (cellsSegal S hn hgood hj₀ hj)).one
            (Fam.ofPoint ((partnerFun S hn hgood hj₀ hj a).obj x)))
          (capChain S hn hgood hj₀ hj ha x)) h)) := by
  obtain ⟨k, k'⟩ := (pointPairing S hn hgood hj₀ hj ha x).isIso_snakes_of_exists
    (exists_isIso_middle_pointPairing S hn hgood hj₀ hj ha x)
    (exists_isIso_middle_pointPairing' S hn hgood hj₀ hj ha x)
  exact ⟨fun _ => k, fun _ => k'⟩

variable {a : ℕ} (ha : a ≤ 1)
  (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a)

/-- The zigzag on the point is invertible. -/
theorem isIso_snake_pointCap :
    ∀ h, (weakCalculus (cellsSegal S hn hgood hj₀ hj)).toSquareData.IsIso
    ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).comp
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM
        ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).one
          ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
            (groundPoint (cellsSegal S hn hgood hj₀ hj) z)))
        (pointCup S hn hgood hj₀ hj ha z))
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM (pointCap S hn hgood hj₀ hj ha z)
        ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).one
          ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
            (groundPoint (cellsSegal S hn hgood hj₀ hj) z)))) h) :=
  (groundChainsMap_groundPoint S hn hgood hj₀ hj z).symm ▸
    (isIso_snakes_capChain S hn hgood hj₀ hj ha ⟨z⟩).1

/-- The zigzag on the reversal is invertible. -/
theorem isIso_snake_pointCap_reversed :
    ∀ h, (weakCalculus (cellsSegal S hn hgood hj₀ hj)).toSquareData.IsIso
    ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).comp
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM (pointCup S hn hgood hj₀ hj ha z)
        ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).one
          ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
            ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
              (groundPoint (cellsSegal S hn hgood hj₀ hj) z)))))
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM
        ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).one
          ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
            ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
              (groundPoint (cellsSegal S hn hgood hj₀ hj) z))))
        (pointCap S hn hgood hj₀ hj ha z)) h) :=
  (groundEndo_groundPoint S hn hgood hj₀ hj z).symm ▸
    (isIso_snakes_capChain S hn hgood hj₀ hj ha ⟨z⟩).2

/-- **The caps and cups of points of cells.** -/
noncomputable def pointPairs :
    PointPairs (groundEndo (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))
      (groundReversal S hj)) where
  cap := @pointCap S n hn hgood j hj₀ hj
  cup := @pointCup S n hn hgood j hj₀ hj
  src_cap := src_pointCap S hn hgood hj₀ hj
  tgt_cap := tgt_pointCap S hn hgood hj₀ hj
  src_cup := src_pointCup S hn hgood hj₀ hj
  tgt_cup := tgt_pointCup S hn hgood hj₀ hj
  resM_cap := resM_pointCap S hn hgood hj₀ hj
  snake := isIso_snake_pointCap S hn hgood hj₀ hj
  snake' := isIso_snake_pointCap_reversed S hn hgood hj₀ hj
  comp_cap := comp_pointCap S hn hgood hj₀ hj

/-- **Maps of ambients keep the caps of points.** -/
theorem pointPairs_mor_cap {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ}
    (η : S.diagram ⟶ S'.diagram)
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram n) s →
          Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p)))
    (hn : 1 ≤ n) (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))
    (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
    (hj : j < n) {a : ℕ} (ha : a ≤ 1)
    (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a) :
    (weakCalculusMap (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))
      (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))
      (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))).mor
        ((pointPairs S hn hgood hj₀ hj).cap ha z) =
      (pointPairs S' hn hgood' hj₀ hj).cap ha
        (mapPoint ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h)).app
          ((1 : ℕ) : SegalGamma)) z) :=
  map_pointCap η h hn hgood hgood' hj₀ hj ha z

end HigherCat.Bridge
