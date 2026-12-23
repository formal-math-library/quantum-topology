/-
Cylinder maps read in the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Cylinder maps read in the other part of the library

A cylinder map reads a bordism as `[0, 1] × T`, entered through `f`; the other part of the library's cylinder
of `f` is `S × [0, 1]`, left through `f⁻¹`.  The map `(t, y) ↦ (f⁻¹ y, t)` turns one into the
other, keeps the orientations and agrees on the two ends, and the horizontal part of its
differential is that of the projection onto the surface followed by `f⁻¹`.

## Main definitions

* `CGP.cylinderToOther f ψ`: the diffeomorphism onto `S × [0, 1]`.

## Main results

* `CGP.isOrientationPreserving_cylinderToOther`, `CGP.cylinderToOther_inFace`,
  `CGP.cylinderToOther_outFace`: it is a product structure.
* `CGP.fst_differential_of_comp_eq`: the horizontal part of the differential.
* `CGP.mfderiv_backProjection_vertical`, `CGP.mfderiv_backProjection_horizontal`: that part on
  vertical and horizontal vectors.
-/

open scoped Manifold ContDiff Topology
open BordismB Set

noncomputable section

namespace CGP

variable {S T : ClosedOrientedManifold 2} {W : BordismB S T}
  (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
  (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × T.carrier))

/-- A cylinder map, followed by `(t, y) ↦ (f⁻¹ y, t)`, on the bordism of the other part of the library. -/
def cylinderToOther :
    W.toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      (S.carrier × Icc (0 : ℝ) 1) :=
  W.toOtherDiffeomorph.symm.trans (ψ.trans
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (Icc (0 : ℝ) 1) T.carrier ∞).trans
      (f.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞))))

/-- The point of the incoming surface under a point of a cylinder. -/
def backProjection (x : W.carrier) : S.carrier :=
  f.symm (ψ x).2

/-- The diffeomorphism in coordinates. -/
theorem cylinderToOther_apply (x : W.carrier) :
    cylinderToOther f ψ (W.toOtherDiffeomorph x) = (backProjection f ψ x, (ψ x).1) :=
  rfl

/-- The projection onto the incoming surface is smooth. -/
theorem contMDiff_backProjection : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ (backProjection f ψ) :=
  f.symm.contMDiff.comp (contMDiff_snd.comp ψ.contMDiff)

variable (W) in
/-- The incoming end of the other part of the library lies over that of this one. -/
theorem toOtherDiffeomorph_symm_inFace (x : S.carrier) :
    W.toOtherDiffeomorph.symm (W.toOther.inFace x) = W.inEnd x := by
  have h : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1) = 0 := Subtype.ext <| PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]
    exact (Manifold.halfLineCoord_mk 0).trans (max_self _)
  exact congrArg (fun t => W.inCollar (t, x)) h.symm

variable (W) in
/-- The outgoing end of the other part of the library lies over that of this one. -/
theorem toOtherDiffeomorph_symm_outFace (y : T.carrier) :
    W.toOtherDiffeomorph.symm (W.toOther.outFace y) = W.outEnd y := by
  have h : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1) = 0 := Subtype.ext <| PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]
    exact (Manifold.halfLineCoord_mk 0).trans (max_self _)
  exact congrArg (fun t => W.outCollar (t, y)) h.symm

variable {f ψ}

/-- It carries the orientation to that of `S × [0, 1]`. -/
theorem isOrientationPreserving_cylinderToOther (h : IsCylinderMap W f ψ) :
    Canon.IsOrientationPreserving W.toOther.orientation S.toOther.cylinderOrientation
      (cylinderToOther f ψ) := by
  have e : (S.orientation.prod (Manifold.Orientation.icc 0 1)).toOther =
      S.toOther.cylinderOrientation := by
    rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_icc]
    rfl
  rw [← e]
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x => ?_
  have h₁ := Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_collarHomeomorph_symm 1)
    (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation x
  have h₂ := h.1 (W.toOtherDiffeomorph.symm x)
  have h₃ := (Manifold.Orientation.icc 0 1).preserves_prod_swap_of_even T.orientation (by simp)
    (ψ (W.toOtherDiffeomorph.symm x))
  have hrefl : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1)
      (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) :=
    (Manifold.Orientation.icc 0 1).preserves_diffeomorph_refl
  have h₄ := Manifold.Orientation.Preserves.prodMap h.preserves.diffeomorph_symm hrefl
    (f.symm.mdifferentiable (by simp))
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
  let c := Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (Icc (0 : ℝ) 1) T.carrier ∞
  let p := f.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞)
  have h₁₂ : (OverCollarModel.orientation W.carrier W.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod T.orientation)
      (ψ ∘ W.toOtherDiffeomorph.symm) x :=
    Manifold.Orientation.PreservesAt.comp (o' := W.orientation)
      (g := ψ) (f := W.toOtherDiffeomorph.symm) h₂ h₁ (ψ.mdifferentiable (by simp) _)
      (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
  have h₃₄ := (h₄ _).comp h₃ (p.mdifferentiable (by simp) _) (c.mdifferentiable (by simp) _)
  exact Manifold.Orientation.PreservesAt.comp (M := OverCollarModel W.carrier) (g := c.trans p)
    (f := W.toOtherDiffeomorph.symm.trans ψ) h₃₄ h₁₂
    ((c.trans p).mdifferentiable (by simp) _)
    ((W.toOtherDiffeomorph.symm.trans ψ).mdifferentiable (by simp) _)

/-- The incoming end goes to the bottom, by the identity. -/
theorem cylinderToOther_inFace (h : IsCylinderMap W f ψ) (x : S.carrier) :
    cylinderToOther f ψ (W.toOther.inFace x) = (x, 0) := by
  obtain ⟨-, ε, hε, hin, -⟩ := h
  have h0 : (((0 : EuclideanHalfSpace 1), x) : EuclideanHalfSpace 1 × S.carrier).1.1 0 = 0 := rfl
  obtain ⟨h1, h2⟩ := hin (0, x) (by rw [h0]; exact hε)
  rw [h0, zero_div] at h1
  exact Prod.ext ((congrArg f.symm h2).trans (f.symm_apply_apply x)) (Subtype.ext h1)

/-- The outgoing end goes to the top, by `f⁻¹`. -/
theorem cylinderToOther_outFace (h : IsCylinderMap W f ψ) (y : T.carrier) :
    cylinderToOther f ψ (W.toOther.outFace y) = (f.symm y, 1) := by
  obtain ⟨-, ε, hε, -, hout⟩ := h
  have h0 : (((0 : EuclideanHalfSpace 1), y) : EuclideanHalfSpace 1 × T.carrier).1.1 0 = 0 := rfl
  obtain ⟨h1, h2⟩ := hout (0, y) (by rw [h0]; exact hε)
  rw [h0, zero_div, sub_zero] at h1
  exact Prod.ext (congrArg f.symm h2) (Subtype.ext h1)

variable (f ψ)

/-- **The horizontal part of the differential** is that of the projection onto the incoming
surface, whatever copy of the bordism is read. -/
theorem fst_differential_of_comp_eq {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Q]
    (J : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ Q)
    (Φ : Q ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ (S.carrier × Icc (0 : ℝ) 1))
    (he : ∀ x, Φ (J x) = (backProjection f ψ x, (ψ x).1)) {q : Q} {x : W.carrier} (hq : q = J x)
    {v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)}
    {w : EuclideanSpace ℝ (Fin (2 + 1))}
    (hv : v = mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J x w) :
    (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) Φ q v :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1 =
      mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ) x w := by
  subst hq hv
  have h₁ := mfderiv_comp x (Φ.mdifferentiable (by simp) _) (J.mdifferentiable (by simp) x)
  rw [show (Φ ∘ J : W.carrier → _) = fun z => (backProjection f ψ z, (ψ z).1) from funext he] at h₁
  have h₂ := mfderiv_prodMk (f := backProjection f ψ) (g := fun z => (ψ z).1) (x := x)
    ((contMDiff_backProjection f ψ).mdifferentiableAt (by simp))
    ((contMDiff_fst.comp ψ.contMDiff).mdifferentiableAt (by simp))
  exact congrArg Prod.fst
    ((DFunLike.congr_fun h₁ w).symm.trans (DFunLike.congr_fun h₂ w))

/-- Two vectors without horizontal part are dependent. -/
theorem not_linearIndependent_of_horizontal_eq_zero {x : W.carrier}
    {v v' : EuclideanSpace ℝ (Fin (2 + 1))}
    (hv : (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ) x v : EuclideanSpace ℝ (Fin 2)) = 0)
    (hv' : (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ) x v' :
      EuclideanSpace ℝ (Fin 2)) = 0) :
    ¬ LinearIndependent ℝ ![v, v'] := by
  intro hi
  let J := W.toOtherDiffeomorph
  let Φ := cylinderToOther f ψ
  let L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ (J x)).comp
      (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J x)
  have hL : Function.Injective L :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) (J x)).injective.comp
      (J.mfderivToContinuousLinearEquiv (by simp) x).injective
  have h : ∀ z, (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ) x z :
      EuclideanSpace ℝ (Fin 2)) = 0 → L z = (0, (L z).2) := fun z hz =>
    Prod.ext ((fst_differential_of_comp_eq f ψ J Φ (cylinderToOther_apply f ψ) rfl rfl).trans hz)
      rfl
  have hi'' : LinearIndependent ℝ ![(L v).2 0, (L v').2 0] := by
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    refine LinearIndependent.pair_iff.1 hi a b (hL ?_)
    rw [map_add, map_smul, map_smul, map_zero, h v hv, h v' hv']
    refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simpa using e
  have := hi''.fintype_card_le_finrank
  simp at this

/-- The velocity of a vertical segment has no horizontal part. -/
theorem mfderiv_backProjection_vertical {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : T.carrier) :
    mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ)
      (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, y))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, y)) t 1) =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t :=
    (contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (n := 1) (by simp)
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, y)) t :=
    (ψ.symm.mdifferentiable (by simp) _).comp t (hp.prodMk mdifferentiableAt_const)
  have h := mfderiv_comp t ((contMDiff_backProjection f ψ).mdifferentiableAt (by simp)) hj
  rw [show backProjection f ψ ∘ (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, y)) =
      fun _ => f.symm y from funext fun s => congrArg (fun z => f.symm z.2)
        (ψ.apply_symm_apply _), mfderiv_const] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

/-- The horizontal part of the lift of a vector of the outgoing surface is its preimage. -/
theorem mfderiv_backProjection_horizontal (t : Icc (0 : ℝ) 1) (y : T.carrier)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ) (ψ.symm (t, y))
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => ψ.symm (t, z)) y v) =
      (mfderiv (𝓡 2) (𝓡 2) f.symm y v : EuclideanSpace ℝ (Fin 2)) := by
  have hj : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun z => ψ.symm (t, z)) y :=
    (ψ.symm.mdifferentiable (by simp) _).comp y
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h := mfderiv_comp y ((contMDiff_backProjection f ψ).mdifferentiableAt (by simp)) hj
  rw [show backProjection f ψ ∘ (fun z => ψ.symm (t, z)) = f.symm from
    funext fun s => congrArg (fun z => f.symm z.2) (ψ.apply_symm_apply _)] at h
  exact (DFunLike.congr_fun h v).symm

end CGP

end
