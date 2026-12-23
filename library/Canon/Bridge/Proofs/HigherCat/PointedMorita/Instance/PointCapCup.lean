import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointCapFaces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointCapNatural
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GammaGround

/-!
# The cap and the cup of a point of cells

The cap and the cup of a point, in the calculus of chains over the ground of cells: their ends,
and the behaviour of the cap under restriction, paths of the ground and maps of ambients.

## Main definitions and results

* `HigherCat.Bridge.pointCap`, `HigherCat.Bridge.pointCup`, with their ends
* `HigherCat.Bridge.resM_pointCap`, `HigherCat.Bridge.comp_pointCap`,
  `HigherCat.Bridge.map_pointCap`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open GammaFibred PointedMorita
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n)

section Point

variable {a : ℕ} (ha : a ≤ 1)
  (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a)

/-- The cap of a point of cells, as an arrow of the calculus of chains. -/
noncomputable def pointCap : (weakCalculus (cellsSegal S hn hgood hj₀ hj)).Mor a :=
  capChain S hn hgood hj₀ hj ha ⟨z⟩

/-- The cup of a point of cells, as an arrow of the calculus of chains. -/
noncomputable def pointCup : (weakCalculus (cellsSegal S hn hgood hj₀ hj)).Mor a :=
  cupChain S hn hgood hj₀ hj ha ⟨z⟩

/-- The cap starts at the point beside its reversal. -/
theorem src_pointCap :
    (weakCalculus (cellsSegal S hn hgood hj₀ hj)).src (pointCap S hn hgood hj₀ hj ha z) =
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).ten
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
          (groundPoint (cellsSegal S hn hgood hj₀ hj) z))
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
          ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
            (groundPoint (cellsSegal S hn hgood hj₀ hj) z))) :=
  (src_capChain S hn hgood hj₀ hj ha ⟨z⟩).trans
    (congrArg₂ (chains (cellsSegal S hn hgood hj₀ hj)).ten
      (groundChainsMap_groundPoint S hn hgood hj₀ hj z).symm
      (groundEndo_groundPoint S hn hgood hj₀ hj z).symm)

/-- The cap ends at the empty chain. -/
theorem tgt_pointCap :
    (weakCalculus (cellsSegal S hn hgood hj₀ hj)).tgt (pointCap S hn hgood hj₀ hj ha z) =
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).unit a :=
  tgt_capChain S hn hgood hj₀ hj ha ⟨z⟩

/-- The cup starts at the empty chain. -/
theorem src_pointCup :
    (weakCalculus (cellsSegal S hn hgood hj₀ hj)).src (pointCup S hn hgood hj₀ hj ha z) =
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).unit a :=
  src_cupChain S hn hgood hj₀ hj ha ⟨z⟩

/-- The cup ends at the reversal beside the point. -/
theorem tgt_pointCup :
    (weakCalculus (cellsSegal S hn hgood hj₀ hj)).tgt (pointCup S hn hgood hj₀ hj ha z) =
      (weakCalculus (cellsSegal S hn hgood hj₀ hj)).ten
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
          ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
            (groundPoint (cellsSegal S hn hgood hj₀ hj) z)))
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).ob
          (groundPoint (cellsSegal S hn hgood hj₀ hj) z)) :=
  (tgt_cupChain S hn hgood hj₀ hj ha ⟨z⟩).trans
    (congrArg₂ (chains (cellsSegal S hn hgood hj₀ hj)).ten
      (groundEndo_groundPoint S hn hgood hj₀ hj z).symm
      (groundChainsMap_groundPoint S hn hgood hj₀ hj z).symm)

end Point

/-- Restriction sends caps of points to caps of their restrictions. -/
theorem resM_pointCap (v : ⦋0⦌ ⟶ ⦋1⦌)
    (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) 1) :
    (weakCalculus (cellsSegal S hn hgood hj₀ hj)).resM v (pointCap S hn hgood hj₀ hj le_rfl z) =
      pointCap S hn hgood hj₀ hj (Nat.zero_le 1) (levelMap v z) :=
  resM_capChain S hn hgood hj₀ hj le_rfl (Nat.zero_le 1) ⟨z⟩ v

/-- A path carries the cap of its end to that of its start. -/
theorem comp_pointCap (z z' : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) 0)
    (t : (groundCalculus (cellsSegal S hn hgood hj₀ hj)).Mor 0)
    (ts : (groundCalculus (cellsSegal S hn hgood hj₀ hj)).src t =
      groundPoint (cellsSegal S hn hgood hj₀ hj) z)
    (tt : (groundCalculus (cellsSegal S hn hgood hj₀ hj)).tgt t =
      groundPoint (cellsSegal S hn hgood hj₀ hj) z') :
    ∀ h, (weakCalculus (cellsSegal S hn hgood hj₀ hj)).comp
      ((weakCalculus (cellsSegal S hn hgood hj₀ hj)).tenM
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).mor t)
        ((groundHom (cellsSegal S hn hgood hj₀ hj)).mor
          ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).mor t)))
      (pointCap S hn hgood hj₀ hj (Nat.zero_le 1) z') h =
        pointCap S hn hgood hj₀ hj (Nat.zero_le 1) z :=
  fun h => comp_capChain S hn hgood hj₀ hj (Nat.zero_le 1) z z' t ts tt h

/-- Maps of ambients send caps of points to caps of their images. -/
theorem map_pointCap {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ}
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
        (pointCap S hn hgood hj₀ hj ha z) =
      pointCap S' hn hgood' hj₀ hj ha
        (mapPoint ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h)).app
          ((1 : ℕ) : SegalGamma)) z) :=
  map_capChain hn hgood hj₀ hj ha ⟨z⟩ η h hgood'

end HigherCat.Bridge
