import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairFold
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.GroundSigma
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointStrands
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GroundPoints

/-!
# The cap and the cup of a point

At chains of length at most `1` the strands of a point give an arrow of chains from the point
beside its reversal into the empty chain and one from the empty chain to the reversal beside the
point.

## Main definitions and results

* `HigherCat.Bridge.capChain`, `HigherCat.Bridge.cupChain`, with their ends
* `HigherCat.Bridge.groundChainsMap_groundPoint`, `HigherCat.Bridge.groundEndo_groundPoint`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open Bridge PointedMorita

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)
  {a : ℕ} (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a)

/-- The image of the chain of a point is the chain of the image of the point. -/
theorem groundChainsMap_ob_groundPoint :
    (groundChainsMap hA).ob (groundPoint hA z) =
      Fam.ofPoint (P := hoFunctor hA) (k := 1) (n := op ⦋a⦌)
        ((HoPoint.map (hZ := (isSegalDiagram_ground hA).row _ _) (hZ' := hA.row _ _)
          (((groundMap A).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌))).obj ⟨z⟩) :=
  Fam.ext' rfl fun c => by
    change Fin 1 at c
    obtain rfl := Subsingleton.elim c 0
    exact (Fam.segal_one _).symm

/-- The image of the chain of a point under an endomorphism of the ground. -/
theorem groundChainsMap_ob_groundEndo (σ : ground A ⟶ ground A) :
    (groundChainsMap hA).ob ((groundEndo hA σ).ob (groundPoint hA z)) =
      Fam.ofPoint (P := hoFunctor hA) (k := 1) (n := op ⦋a⦌)
        ((HoPoint.map (hZ := (isSegalDiagram_ground hA).row _ _)
            (hZ' := (isSegalDiagram_ground hA).row _ _)
            ((σ.app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌)) ⋙
          HoPoint.map (hZ' := hA.row _ _)
            (((groundMap A).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌))).obj ⟨z⟩) :=
  Fam.ext' rfl fun c => by
    change Fin 1 at c
    obtain rfl := Subsingleton.elim c 0
    exact (Fam.segal_one _).symm

end HigherCat.GammaFibred

namespace HigherCat.Bridge

open GammaFibred

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a : ℕ}

/-- The homotopy categories of rows of cells have Segal equivalences. -/
abbrev cellsEquivalences :=
  hasSegalEquivalences_hoFunctor (cellsSegal S hn hgood hj₀ hj)

/-- The points of the ground of cells over one entry. -/
abbrev GroundPoints (a : ℕ) : Type u :=
  HoPoint ((isSegalDiagram_ground (cellsSegal S hn hgood hj₀ hj)).row
    ((1 : ℕ) : SegalGamma) (op ⦋a⦌))

/-- The functor of points is that of the map of the ground into the cells. -/
theorem pointsFun_eq :
    pointsFun S hn hgood hj₀ hj a =
      HoPoint.map (hZ := (isSegalDiagram_ground (cellsSegal S hn hgood hj₀ hj)).row _ _)
        (hZ' := (cellsSegal S hn hgood hj₀ hj).row _ _)
        (((groundMap (moritaCells S n j)).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌)) := by
  refine congrArg HoPoint.map ?_
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- The functor of partners is that of points after the reversal of the ground. -/
theorem partnerFun_eq :
    partnerFun S hn hgood hj₀ hj a =
      HoPoint.map (hZ := (isSegalDiagram_ground (cellsSegal S hn hgood hj₀ hj)).row _ _)
          (hZ' := (isSegalDiagram_ground (cellsSegal S hn hgood hj₀ hj)).row _ _)
          (((groundReversal S hj).app ((1 : ℕ) : SegalGamma)).app (op ⦋a⦌)) ⋙
        pointsFun S hn hgood hj₀ hj a := by
  rw [pointsFun_eq]
  refine Eq.trans (congrArg HoPoint.map ?_) (HoPoint.map_comp _ _)
  refine congrArg (· ≫ _) ?_
  exact NatTrans.ext (funext fun b => rfl)

/-- The image of the chain of a point is the chain of the point as a cell. -/
theorem groundChainsMap_groundPoint
    (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a) :
    (groundChainsMap (cellsSegal S hn hgood hj₀ hj)).ob
        (groundPoint (cellsSegal S hn hgood hj₀ hj) z) =
      Fam.ofPoint ((pointsFun S hn hgood hj₀ hj a).obj ⟨z⟩) := by
  rw [pointsFun_eq]
  exact groundChainsMap_ob_groundPoint _ z

/-- The reversal of the chain of a point is the chain of its reversal. -/
theorem groundEndo_groundPoint
    (z : levelPoint ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)) a) :
    (groundChainsMap (cellsSegal S hn hgood hj₀ hj)).ob
        ((groundEndo (cellsSegal S hn hgood hj₀ hj) (groundReversal S hj)).ob
          (groundPoint (cellsSegal S hn hgood hj₀ hj) z)) =
      Fam.ofPoint ((partnerFun S hn hgood hj₀ hj a).obj ⟨z⟩) := by
  rw [partnerFun_eq, pointsFun_eq]
  exact groundChainsMap_ob_groundEndo _ z (groundReversal S hj)

variable (ha : a ≤ 1) (x : GroundPoints S hn hgood hj₀ hj a)

/-- **The cap of a point.** -/
noncomputable def capChain : Mor (cellsEquivalences S hn hgood hj₀ hj) (op ⦋a⦌) :=
  haveI := isIso_strandFst S hn hgood hj₀ hj ha true
  haveI := isIso_strandSnd S hn hgood hj₀ hj ha true
  Mor.capMor (cellsEquivalences S hn hgood hj₀ hj)
    (z := (pairFun S hn hgood hj₀ hj true a ha).obj x)
    (w := (emptyFun S hn hgood hj₀ hj a ha).obj x)
    (inv ((strandFst S hn hgood hj₀ hj ha true).app x))
    (inv ((strandSnd S hn hgood hj₀ hj ha true).app x))
    ((capEdge S hn hgood hj₀ hj ha).app x)

/-- **The cup of a point.** -/
noncomputable def cupChain : Mor (cellsEquivalences S hn hgood hj₀ hj) (op ⦋a⦌) :=
  Mor.cupMor (cellsEquivalences S hn hgood hj₀ hj)
    (z := (pairFun S hn hgood hj₀ hj false a ha).obj x)
    (w := (emptyFun S hn hgood hj₀ hj a ha).obj x)
    ((cupEdge S hn hgood hj₀ hj ha).app x)
    ((strandFst S hn hgood hj₀ hj ha false).app x)
    ((strandSnd S hn hgood hj₀ hj ha false).app x)

/-- The cap starts at the point beside its reversal. -/
theorem src_capChain :
    (capChain S hn hgood hj₀ hj ha x).src =
      (chains (cellsSegal S hn hgood hj₀ hj)).ten
        (Fam.ofPoint ((pointsFun S hn hgood hj₀ hj a).obj x))
        (Fam.ofPoint ((partnerFun S hn hgood hj₀ hj a).obj x)) :=
  rfl

/-- The cap ends at the empty chain. -/
theorem tgt_capChain :
    (capChain S hn hgood hj₀ hj ha x).tgt = (chains (cellsSegal S hn hgood hj₀ hj)).unit a :=
  Fam.ext' rfl fun c => c.elim0

/-- The cup starts at the empty chain. -/
theorem src_cupChain :
    (cupChain S hn hgood hj₀ hj ha x).src = (chains (cellsSegal S hn hgood hj₀ hj)).unit a :=
  Fam.ext' rfl fun c => c.elim0

/-- The cup ends at the reversal beside the point. -/
theorem tgt_cupChain :
    (cupChain S hn hgood hj₀ hj ha x).tgt =
      (chains (cellsSegal S hn hgood hj₀ hj)).ten
        (Fam.ofPoint ((partnerFun S hn hgood hj₀ hj a).obj x))
        (Fam.ofPoint ((pointsFun S hn hgood hj₀ hj a).obj x)) :=
  rfl

end HigherCat.Bridge
