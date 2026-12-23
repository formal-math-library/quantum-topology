/-
The tangle on the centre of a tube or of a spread tube.
-/
import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace

/-!
# Centres of tubes as tangles

The preimage of the point under a tube into the cell of one point is a tangle, trivialised by the
first two rows of the derivative.  Its trivialisation may be replaced by any aligned one; so a
spread tube has a tangle on its centre, trivialised by the derivative of the normal coordinates.

## Main definitions

* `HigherFusion.tubePoint f`: the preimage of the point.
* `HigherFusion.SpreadSimplex.centre a`: a spread tube with the tangle on its centre.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

open scoped Matrix

noncomputable section

namespace HigherFusion

/-- A positive multiple is aligned. -/
theorem areAligned_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {c : ℝ}
    (hc : 0 < c) (ν : E →L[ℝ] Fin n → ℝ) : AreAligned (c • ν) ν := by
  refine ⟨fun v h => by simp [h], fun v hv => ?_⟩
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_pos hc ((AreAligned.refl ν).2 v hv)

namespace OrientedTangSimplex

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- A tangle with the trivialisation replaced by an aligned one. -/
def withNormal (σ : OrientedTangSimplex k l) (ν : Total 0 3 l → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ)
    (hν : ContinuousOn ν σ.M) (hal : ∀ x ∈ σ.M, AreAligned (ν x) (σ.normal x)) :
    OrientedTangSimplex k l where
  toPBordSimplex := σ.toPBordSimplex
  normal := σ.M.indicator ν
  normal_eq_zero _ hx := indicator_of_notMem hx _
  continuousOn_normal := hν.congr fun _ hx => indicator_of_mem hx _
  surjective_normal x hx := by
    rw [indicator_of_mem hx]
    exact (hal x hx).surjective LinearMap.id (σ.surjective_normal x hx)
  normal_eq_zero_iff x hx v := by
    rw [indicator_of_mem hx]
    exact ((hal x hx).eq_zero_iff).trans (σ.normal_eq_zero_iff x hx v)

end OrientedTangSimplex

variable {J : Cell}

/-- The preimage of the point under a tube into the cell of one point. -/
def tubePoint (f : TubeMap J pointCell) : OrientedTangSimplex J.len J.dim :=
  OrientedTangSimplex.pullback f OrderHom.id (OrientedTangSimplex.point _) rfl

/-- The intervals of the preimage of the point. -/
theorem tubePoint_I (f : TubeMap J pointCell) : (tubePoint f).I = J.I :=
  funext fun i => IntSimplex.spatial_id (J.I i)

/-- The points over the point are the zeros of the normal coordinates. -/
theorem mem_tubePoint (f : TubeMap J pointCell) {x : Total 0 3 J.dim} :
    x ∈ (tubePoint f).M ↔ x.2 ∈ f.U ∧ normalPart f x.2 = 0 := by
  have hover : TubeMap.over (OrderHom.id : Fin (J.dim + 1) →o Fin (J.dim + 1)) x = x.2 :=
    Prod.ext rfl (ExtSimplex.map_id x.2.2)
  change TubeMap.over OrderHom.id x ∈ f.U ∧ TubeMap.imagePoint f OrderHom.id x ∈
    (HigherTangle.TangSimplex.point 0 2 1 pointCell.len J.dim).M ↔ _
  rw [hover]
  refine and_congr_right fun hU => ⟨fun h => funext fun b => ?_,
    fun h => ⟨Subsingleton.elim _ _, fun b => ?_, fun i => ?_⟩⟩
  · exact (congrArg (fun y => f.ψ y b.castSucc) hover).symm.trans (h.2.1 b)
  · exact (congrArg (fun y => f.ψ y b.castSucc) hover).trans (congrFun h b)
  · have := (f.mapsTo _ hU).1 i
    rw [← hover] at this
    exact this

/-- The trivialisation of the preimage of the point: the first two rows of the derivative. -/
theorem tubePoint_normal (f : TubeMap J pointCell) {x : Total 0 3 J.dim}
    (hx : x ∈ (tubePoint f).M) :
    (tubePoint f).normal x = planeRows (spaceJacobian f.ψ x.2) := by
  have hover : TubeMap.over (OrderHom.id : Fin (J.dim + 1) →o Fin (J.dim + 1)) x = x.2 :=
    Prod.ext rfl (ExtSimplex.map_id x.2.2)
  refine (OrientedTangSimplex.pullback_normal _ _ _ _ hx).trans ?_
  rw [hover]
  exact congrArg (fun ν : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ => ν.comp _)
    (indicator_of_mem hx.2 _)

variable {p : ℕ}

/-- Spread tubes with tangles with the same spread tube and trivialisations are equal. -/
theorem AlignedSimplex.ext_normal {a b : AlignedSimplex J p}
    (h : a.toSpreadSimplex = b.toSpreadSimplex)
    (hn : ∀ x ∈ a.tangle.M, a.tangle.normal x = b.tangle.normal x) : a = b := by
  refine AlignedSimplex.ext' h (OrientedTangSimplex.ext_normal (PBordSimplex.ext ?_ ?_) hn)
  · rw [a.tangle_I, b.tangle_I, h]
  · ext x
    rw [a.mem_iff, b.mem_iff, h]

namespace SpreadSimplex

variable (a : SpreadSimplex J p)

/-- At a zero of the normal coordinates the tube within the radius has a positive multiple of their
derivative as first rows. -/
theorem planeRows_toTubeMap {x : SpacePoint p} (hx : x ∈ a.W) (h0 : a.φ x = 0) :
    planeRows (spaceJacobian a.isSpreadTube.toTubeMap.ψ x) =
      Real.exp (-a.δ x) • sliceDeriv a.φ x := by
  have hlt : ‖a.φ x‖ < Real.exp (a.δ x) := by rw [h0, norm_zero]; exact Real.exp_pos _
  ext v i
  change (spaceJacobian ({y ∈ a.W | ‖a.φ y‖ < Real.exp (a.δ y)}.indicator
    (rescaledMap a.φ a.δ)) x *ᵥ v) i.castSucc = _
  refine (congrFun (a.isSpreadTube.spaceJacobian_rescaledMap hx hlt v) i.castSucc).trans ?_
  fin_cases i <;> simp [h0] <;> rfl

/-- A point is on the centre of the tube within the radius when it is a zero. -/
theorem mem_tubePoint_toTubeMap {x : Total 0 3 p} :
    x ∈ (tubePoint a.isSpreadTube.toTubeMap).M ↔ x.2 ∈ a.W ∧ a.φ x.2 = 0 := by
  refine (mem_tubePoint (J := J.restrictParam a.param) _).trans ?_
  constructor
  · rintro ⟨hU, h⟩
    refine ⟨hU.1, funext fun b => ?_⟩
    have := congrFun h b
    change {y ∈ a.W | ‖a.φ y‖ < Real.exp (a.δ y)}.indicator (rescaledMap a.φ a.δ) x.2 b.castSucc =
      0 at this
    rw [indicator_of_mem (s := {y ∈ a.W | ‖a.φ y‖ < Real.exp (a.δ y)}) hU] at this
    fin_cases b <;> simpa [rescaledMap, Real.exp_ne_zero] using this
  · rintro ⟨hW, h0⟩
    have hU : x.2 ∈ {y ∈ a.W | ‖a.φ y‖ < Real.exp (a.δ y)} :=
      ⟨hW, by rw [h0, norm_zero]; exact Real.exp_pos _⟩
    refine ⟨hU, funext fun b => ?_⟩
    change {y ∈ a.W | ‖a.φ y‖ < Real.exp (a.δ y)}.indicator (rescaledMap a.φ a.δ) x.2 b.castSucc =
      0
    rw [indicator_of_mem (s := {y ∈ a.W | ‖a.φ y‖ < Real.exp (a.δ y)}) hU]
    fin_cases b <;> simp [rescaledMap, h0]

/-- A spread tube with the tangle on its centre, trivialised by the derivative of the normal
coordinates. -/
def centre : AlignedSimplex J p where
  toSpreadSimplex := a
  tangle := (tubePoint a.isSpreadTube.toTubeMap).withNormal (fun x => sliceDeriv a.φ x.2)
    ((continuousOn_sliceDeriv a.isSpreadTube.isOpen a.isSpreadTube.smooth).comp
      continuous_snd.continuousOn fun _ hx => (a.mem_tubePoint_toTubeMap.1 hx).1)
    fun x hx => by
      obtain ⟨hW, h0⟩ := a.mem_tubePoint_toTubeMap.1 hx
      refine (AreAligned.symm ?_)
      rw [tubePoint_normal _ hx]
      refine (congrArg (fun A => AreAligned A (sliceDeriv a.φ x.2))
        (a.planeRows_toTubeMap hW h0)).mpr ?_
      exact areAligned_smul_self (Real.exp_pos _) _
  tangle_I := tubePoint_I _
  mem_iff _ := a.mem_tubePoint_toTubeMap
  aligned x hx := (congrArg (AreAligned _) (indicator_of_mem
    (s := (tubePoint a.isSpreadTube.toTubeMap).M) hx fun x => sliceDeriv a.φ x.2)).mpr
      (AreAligned.refl _)

/-- The trivialisation of the centre. -/
theorem centre_normal {x : Total 0 3 p} (hx : x ∈ a.centre.tangle.M) :
    a.centre.tangle.normal x = sliceDeriv a.φ x.2 :=
  indicator_of_mem (s := (tubePoint a.isSpreadTube.toTubeMap).M) hx fun x => sliceDeriv a.φ x.2

/-- The centres of restrictions are the restrictions of the centres. -/
theorem centre_restrict {q : ℕ} (α : Fin (q + 1) →o Fin (p + 1)) :
    (a.restrict α).centre = a.centre.restrict α := by
  refine AlignedSimplex.ext_normal rfl fun x hx => ?_
  have hx' : Total.map α x ∈ a.centre.tangle.M :=
    (a.centre.mem_iff _).2 (((a.restrict α).centre.mem_iff _).1 hx)
  rw [centre_normal _ hx]
  refine Eq.trans ?_ (OrientedTangSimplex.spatial_normal _ _ hx').symm
  exact (a.centre_normal hx').symm

end SpreadSimplex

end HigherFusion

end
