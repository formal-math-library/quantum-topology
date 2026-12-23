import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Translate

/-!
# The formulas at the vectors of a band

At a moved vector of a wall the part along the stratum and the old link vector are those of the
source, so the new link vector is the curve from them.  Below the codimension at which the walls
are straight the identification is a product at the vectors of a corner.

## Main results

* `CobordismSingularities.Extend.freePart_bandVector`, `oldLink_bandVector`, `reLink_bandVector`:
  the formulas in a band.
* `CobordismSingularities.Extend.IsFlat.wallFun_cornerPoint`: the corners.
-/

open Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q : FamilyVector n l × PointVector} {W : ℝ}

/-- The free part of a vector in the band is that of the wall. -/
theorem freePart_bandVector (q : FamilyVector n l × PointVector) (a b : ℝ) :
    freePart k i (bandVector p i j β q a b).1.1 = freePart k i (wallFun p i j β q).1 ∧
      freePart k i (bandVector p i j β q a b).2.1 = freePart k i (wallFun p i j β q).2 := by
  have h : ∀ (a : ℝ) (v : ℕ → ℝ), freePart k i (update v (radialCoord k i) a) = freePart k i v :=
    fun a v => congrArg (linkEmb k i) (funext fun c =>
      (update_of_ne ((mem_range_linkCoord i.isLt).1 ⟨c, rfl⟩).2 a v :))
  exact ⟨h a _, h b _⟩

/-- The old link vector of a moved vector is that of the source. -/
theorem oldLink_bandVector (hq : q ∈ wallSource p i j β) (a b : ℝ) :
    oldLink X i j β p (bandVector p i j β q a b) = q.2 := by
  classical
  have hz : (Function.update (bandVector p i j β q a b).1.1 (radialCoord k i) 0,
      Function.update (bandVector p i j β q a b).2.1 (radialCoord k i) 0) = wallFun p i j β q := by
    have := congrArg (fun z : FamilyVector n l => (z.1.1, z.2.1))
      ((setCoord_bandVector (p := p) (i := i) (j := j) (β := β) q a b 0 0).trans
        (bandVector_zero hq))
    exact this
  have hex : ∃ e, ((stratumPart k i (bandVector p i j β q a b), e),
      (Function.update (bandVector p i j β q a b).1.1 (radialCoord k i) 0,
        Function.update (bandVector p i j β q a b).2.1 (radialCoord k i) 0)) ∈ p.walls i j β :=
    ⟨q.2, by rw [stratumPart_bandVector hq, hz]; exact mem_walls_iff.2 ⟨hq, rfl⟩⟩
  rw [oldLink, dif_pos hex]
  obtain ⟨hq', he⟩ := mem_walls_iff.1 hex.choose_spec
  generalize hex.choose = e at hq' he ⊢
  rw [stratumPart_bandVector hq] at hq' he
  replace he := he.trans hz
  exact congrArg (fun x : FamilyVector n l × PointVector => x.2)
    (injOn_wallImage hq' hq (by simp only [wallImage, he]))

/-- The new link vector of a moved vector, at the label of any vector of the stratum under it. -/
theorem reLink_bandVector {R : ∀ x : (X.toStructured.bundle i.succ).Base,
      LinkRetraction X.toStructured i x} {τ : (Fin (l + 1) → ℝ) → ℝ}
    {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    (hq : q ∈ wallSource p i j β) {zS : X.toStructured.Graph i.succ l}
    (hS : zS ∈ p.strata i.succ β) (h : zS.1 = q.1) (a b : ℝ) :
    reLink X i R W τ G p j β (bandVector p i j β q a b) =
      curveVector (reCurve X i R W τ G zS.2.proj j β (bandVector p i j β q a b) q.2) := by
  classical
  have hex : ∃ z ∈ p.strata i.succ β, z.1 = stratumPart k i (bandVector p i j β q a b) :=
    ⟨zS, hS, h.trans (stratumPart_bandVector hq a b).symm⟩
  rw [reLink, dif_pos hex, oldLink_bandVector hq,
    eq_of_fst_eq (p.2.1 i.succ) β hex.choose_spec.1 hS
      (hex.choose_spec.2.trans ((stratumPart_bandVector hq a b).trans h.symm))]

/-- A straight wall is the product of the stratum and the link. -/
theorem IsStraightBelow.wallFun_eq {c : ℕ} (hs : IsStraightBelow X c p) {i : Fin k}
    (hi : (i : ℕ) < c)
    {j : Fin ((i : ℕ) + 1)} {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β) :
    wallFun p i j β q = productPoint k i (q.1.1.1, q.1.2.1) q.2 := by
  obtain ⟨x, -, hx⟩ := hs i j β hi ▸ mem_walls_iff.2 ⟨hq, rfl⟩
  obtain ⟨rfl, hv⟩ := Prod.ext_iff.1 hx
  exact hv.symm

/-- **A vector of a link near a corner gives the product**, where the walls below are straight. -/
theorem IsFlat.wallFun_cornerPoint (hX : ∀ i x, X.IsLink i x) (hflat : IsFlat W p)
    (hs : IsStraightBelow X i p) {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {s : FamilyVector n l} {eS e : PointVector} (hS : (s, eS) ∈ wallSource p i i'.succ β)
    (he : (wallImage p i i'.succ β (s, eS), e) ∈ wallSource p (i'.castLE i.isLt.le) j β)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < W) (b : ℝ) :
    (s, cornerPoint i i' a b eS e) ∈ wallSource p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β ∧
      wallFun p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β (s, cornerPoint i i' a b eS e) =
        (Pi.single (radialCoord k i') a +
            (productPoint k i' (wallFun p i i'.succ β (s, eS)) e).1,
          Pi.single (radialCoord k i') b +
            (productPoint k i' (wallFun p i i'.succ β (s, eS)) e).2) := by
  rw [← bandVector_zero hS] at he
  obtain ⟨p', ⟨zS, -, -, hw⟩, hall⟩ := exists_bandVector_corner hflat hS le_rfl
    (ha.trans_lt ha') he
    (exists_linkWall_of_isLinkFibre (SingularityShape.isLinkFibre_toStructured hX i))
  obtain ⟨-, -, -, -, -, -, hpt⟩ := id hw
  obtain rfl : p' = productPoint i i' eS e := hpt
  obtain ⟨hq', heq⟩ := hall a b ha ha'
  refine ⟨hq', ?_⟩
  rw [bandVector_zero hq', bandVector_eq he, hs.wallFun_eq i'.isLt he, bandVector_zero hS] at heq
  exact ((Prod.ext (congrArg (fun z : FamilyVector n l => z.1.1) heq :)
    (congrArg (fun z : FamilyVector n l => z.2.1) heq :)) : _ = ((_, _) : PointVector)).symm

end CobordismSingularities.Extend
