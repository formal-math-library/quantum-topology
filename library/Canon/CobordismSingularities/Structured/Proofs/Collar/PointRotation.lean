import Canon.CobordismSingularities.Collar.Proofs.LinkDirection
import Canon.CobordismSingularities.Collar.Proofs.PointDatum
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShapeRotation

/-!
# The orthogonal group acting on the bordisms of the point datum

At every stratum of the point of codimension `c + 1` the first `d = n - (c + 1)` frame vectors are
those of the singular stratum and at codimension `c` the radial one follows.  So `g ↦ diag(g, 1)`
on every stratum carries the cone on the point to itself, the bordisms of the point datum and of
the datum that it extends carry an action of `O(d)`, and the inclusion commutes with the actions.

## Main definitions

* `CobordismSingularities.Collar.pointMod n c hc`, `pointBelowMod n c hc`: the actions.

## Main results

* `CobordismSingularities.Collar.isRotationStableGraphs_pointShape`: cones go to cones.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Collar

variable {n c : ℕ}

/-- The ranks of the strata of length `≤ c + 1` are at least `n - (c + 1)`. -/
theorem sub_succ_le_sub {k : ℕ} (hk : k ≤ c + 1) (j : Fin (k + 1)) :
    n - (c + 1) ≤ n - (j : ℕ) := by
  have := j.isLt
  omega

/-- `diag(g, 1)` on the frame of the point: the components of the stratum are moved by `g` and
the radial one is kept. -/
theorem orthogonalLinearEquiv_reframe_withLast (hc : c + 1 ≤ n) {N : ℕ} (hN : N = n - c)
    (h : n - (c + 1) ≤ N) (g : Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (c + 1)))) (b : ℝ) :
    orthogonalLinearEquiv (blockMatrix h g) (reframe N (withLast v b)) =
      reframe N (withLast (orthogonalLinearEquiv g v) b) := by
  ext ⟨p, hp⟩
  have hp' : p < n - (c + 1) + 1 := by omega
  rw [orthogonalLinearEquiv_blockMatrix, reframe_apply _ hp hp']
  simp only
  by_cases hd : p < n - (c + 1)
  · rw [dif_pos hd, reframe_apply _ hp hp']
    have he : (⟨p, hp'⟩ : Fin (n - (c + 1) + 1)) = Fin.castSucc ⟨p, hd⟩ := rfl
    rw [he, withLast_castSucc]
    refine congrArg (fun x => orthogonalLinearEquiv g x ⟨p, hd⟩) ?_
    ext i
    show reframe N (withLast v b) ⟨i, _⟩ = v i
    rw [reframe_apply _ _ (show (i : ℕ) < n - (c + 1) + 1 by omega)]
    exact withLast_castSucc v b i
  · rw [dif_neg hd, reframe_apply _ hp hp']
    have he : (⟨p, hp'⟩ : Fin (n - (c + 1) + 1)) = Fin.last _ := Fin.ext (by simp; omega)
    rw [he, withLast_last, withLast_last]

/-- **The cone on the point is kept by the rotations.** -/
theorem isRotationStableGraphs_pointShape (hc : c + 1 ≤ n) :
    IsRotationStableGraphs (pointShape n c) (strataBlock (sub_succ_le_sub le_rfl)) := by
  rintro l γ i j G z ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
  have hE' : zE ∈ pointEnd n c j := hE
  have hcj : c ≤ (j : ℕ) := hE'.1
  obtain rfl : i = Fin.last c := Fin.ext (by
    have := i.isLt
    have := j.isLt
    simp only [Fin.val_last]
    omega)
  obtain rfl : j = Fin.last c := Fin.ext (by
    have : (j : ℕ) < c + 1 := j.isLt
    simp only [Fin.val_last]
    omega)
  obtain ⟨hx, ht, hbox, hvx, u, hu, hval⟩ := mem_pointEnd_iff.1 hE'
  have hu' : u = withLast zS.2.snd b :=
    slots_injective (d := n) (c := c) (by omega)
      (hu.symm.trans (h3.trans (linkDirection_eq_slots n c b zS.2.snd)))
  let g : Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ := γ zS.1.1.2.2
  let vS : EuclideanSpace ℝ (Fin (n - (c + 1))) :=
    orthogonalLinearEquiv (strataBlock (sub_succ_le_sub le_rfl) (Fin.last c).succ g) zS.2.snd
  have hvS : vS = orthogonalLinearEquiv g zS.2.snd := by
    ext p
    refine (orthogonalLinearEquiv_blockMatrix _ g _ p).trans (dif_pos p.isLt)
  let zE' : (pointShape n c).Graph
      ((Fin.last c).castLE (Nat.succ_le_succ (Fin.last c).isLt.le)) 0 :=
    ((zE.1.1, (zE.1.2.1, linkDirection n c b vS)),
      ⟨zE.2.proj, reframe (n - c) (withLast vS b)⟩)
  refine ⟨_, ⟨zS, hS, rfl⟩, zE', ?_, a, b, ha, h1, h2, rfl, ?_⟩
  · show zE' ∈ pointEnd n c c
    exact mem_pointEnd_iff.2 ⟨hx, ht, hbox, hvx, withLast vS b,
      linkDirection_eq_slots n c b vS, rfl⟩
  · refine TotalSpace.ext (congrArg TotalSpace.proj h4 :) (heq_of_eq ?_)
    show orthogonalLinearEquiv _ z.2.snd = reframe (n - c) (withLast vS b)
    rw [show z.2.snd = reframe (n - c) (withLast zS.2.snd b) from
      (congrArg (fun y => y.snd) h4 :).trans (hval.trans (congrArg _ hu')), hvS,
      show z.1.1.2.2 = zS.1.1.2.2 from (congrArg (fun y : TotalInf n l => y.2.2) h1 :)]
    exact orthogonalLinearEquiv_reframe_withLast hc rfl _ g _ b

/-- The datum that the point datum extends has empty links. -/
theorem link_pointBelow_eq_empty (hc : c + 1 ≤ n) (i : Fin c)
    (x : (pointDatum n c hc).below.toShape.Label i.succ) (j : Fin ((i : ℕ) + 1)) :
    (pointDatum n c hc).below.toShape.link i x j = ∅ :=
  pointEnd_eq_empty (n := n) (c := c) (by have := i.isLt; have := j.isLt; omega)

/-- The rotations keep the products with cones of the datum that the point datum extends. -/
theorem isRotationStableGraphs_pointBelow (hc : c + 1 ≤ n) :
    IsRotationStableGraphs (pointDatum n c hc).below.toShape
      (strataBlock (sub_succ_le_sub (Nat.le_succ c))) :=
  isRotationStableGraphs_of_link_eq_empty (link_pointBelow_eq_empty hc)

variable (n c) in
/-- The bordisms of the point datum with the action of `O(n - (c + 1))`. -/
def pointMod (hc : c + 1 ≤ n) : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤
    Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ)) :=
  shapeMod (pointDatum n c hc).toShape (isRotationStableGraphs_pointShape hc)

variable (n c) in
/-- The bordisms of the datum that the point datum extends, with the action of
`O(n - (c + 1))`. -/
def pointBelowMod (hc : c + 1 ≤ n) : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤
    Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ)) :=
  shapeMod (pointDatum n c hc).below.toShape (isRotationStableGraphs_pointBelow hc)

/-- The inclusion of the shorter datum commutes with the rotations. -/
theorem toLonger_rotateShapeTuple (hc : c + 1 ≤ n) {m l : ℕ} {K : Fin n → ℕ}
    (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
    (p : (pointDatum n c hc).below.toShape.Tuple m K l) :
    (pointDatum n c hc).toLonger
        (rotateShapeTuple (isRotationStableGraphs_pointBelow hc) γ p) =
      rotateShapeTuple (X := (pointDatum n c hc).toShape) (isRotationStableGraphs_pointShape hc) γ
        ((pointDatum n c hc).toLonger p) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  induction j using Fin.lastCases with
  | last =>
    show _ = _ '' (pointDatum n c hc).toShape.shiftGraphs p.1.2 (Fin.last (c + 1)) β
    simp only [SingularityDatum.toLonger, SingularityShape.shiftGraphs, Fin.lastCases_last]
    exact (Set.image_empty _).symm
  | cast j =>
    show (pointDatum n c hc).toShape.shiftGraphs _ j.castSucc β =
      _ '' (pointDatum n c hc).toShape.shiftGraphs p.1.2 j.castSucc β
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    simp only [rotateShapeTuple, rotateShapeStrata]
    refine (Set.image_image _ _ _).trans (Eq.trans ?_ (Set.image_image _ _ _).symm)
    exact Set.image_congr fun _ _ => rfl

end CobordismSingularities.Collar
