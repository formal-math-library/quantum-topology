import Canon.HigherFusion.Ribbon.Proofs.Completion.TurnedDetection
import Canon.HigherFusion.Ribbon.Proofs.ParameterProjection
import Canon.Lemmas.HigherFusion.Ribbon.BoxParam

/-!
# Straightening turned cells along a path of frames

A path from the identity to a simplex of rotations, pulled back along the operators from the
parameters of cells, straightens the turned cells over that simplex naturally in the operators of
cells, as these keep the frames constant.

## Main definitions

* `StatementNotions.RibbonCompletion.pathRotation`: the automorphisms.
* `StatementNotions.RibbonCompletion.straighten`: their comparison with the chosen rotations.

## Main results

* `StatementNotions.RibbonCompletion.twist_straighten`
-/

open scoped Matrix

open CategoryTheory Simplicial Opposite HigherBord
open HigherFusion

noncomputable section

namespace StatementNotions.RibbonCompletion

variable (b : RotationSimplex)

/-- A chosen path from the identity to a simplex of rotations. -/
def chosenPath : C(ExtSimplex b.1 × unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  (Ribbon.exists_rotationPath b.2).choose

/-- The chosen path starts at the identity, ends at the rotations and keeps positive
determinants. -/
theorem chosenPath_spec : (∀ s, chosenPath b (s, 0) = 1) ∧
    (∀ s, chosenPath b (s, 1) = rotationMatrix (b.2 s)) ∧ ∀ s t, 0 < (chosenPath b (s, t)).det :=
  (Ribbon.exists_rotationPath b.2).choose_spec

variable (J : Cell) (α : Fin (J.dim + 1) →o Fin (b.1 + 1))

/-- The chosen path over the parameters of a cell. -/
def pulledPath : C(ExtSimplex J.dim × unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  (chosenPath b).comp
    ⟨fun p => (ExtSimplex.map α p.1, p.2),
      ((ExtSimplex.continuous_map α).comp' continuous_fst).prodMk continuous_snd⟩

/-- The automorphism of a cell along the chosen path. -/
def pathPicture : Picture J J :=
  Ribbon.rotationPicture J (pullRot b.2 α) (pulledPath b J α)
    (fun _ => (chosenPath_spec b).1 _) (fun _ => (chosenPath_spec b).2.1 _)
    fun _ _ => (chosenPath_spec b).2.2 _ _

/-- The inverse path. -/
def inversePath : C(ExtSimplex J.dim × unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨fun p => (pulledPath b J α p)⁻¹, continuous_iff_continuousAt.2 fun p =>
    (continuousAt_matrix_inv (pulledPath b J α p) (by
      simpa [Ring.inverse_eq_inv', pulledPath] using
        continuousAt_inv₀ ((chosenPath_spec b).2.2 (ExtSimplex.map α p.1) p.2).ne')).comp
      (pulledPath b J α).continuous.continuousAt⟩

/-- The automorphism along the chosen path has an inverse. -/
theorem exists_pathRotation :
    ∃ r : PictureCell.mk J ≅ PictureCell.mk J,
      r.hom = pathPicture b J α := by
  obtain ⟨h0, h1, hd⟩ := chosenPath_spec b
  have hu : ∀ p, IsUnit (pulledPath b J α p).det := fun p =>
    isUnit_iff_ne_zero.2 (hd (ExtSimplex.map α p.1) p.2).ne'
  have q0 : ∀ s, inversePath b J α (s, 0) = 1 := fun s => by
    change (chosenPath b (ExtSimplex.map α s, 0))⁻¹ = 1
    rw [h0, inv_one]
  have q1 : ∀ s, inversePath b J α (s, 1) = rotationMatrix ((pullRot b.2 α)⁻¹ s) := fun s => by
    change (chosenPath b (ExtSimplex.map α s, 1))⁻¹ = _
    rw [h1]
    refine Matrix.inv_eq_left_inv ?_
    change rotationMatrix ((b.2 (ExtSimplex.map α s))⁻¹ * b.2 (ExtSimplex.map α s)) = 1
    rw [inv_mul_cancel]
    rfl
  have qd : ∀ s t, 0 < (inversePath b J α (s, t)).det := fun s t => by
    change 0 < ((chosenPath b (ExtSimplex.map α s, t))⁻¹).det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hd _ _)
  exact ⟨⟨pathPicture b J α,
    Ribbon.rotationPicture J (pullRot b.2 α)⁻¹ (inversePath b J α) q0 q1 qd,
    Ribbon.rotationPicture_comp_eq_id _ _ _ _ q0 q1 qd (inv_mul_cancel _)
      fun p => Matrix.nonsing_inv_mul _ (hu p),
    Ribbon.rotationPicture_comp_eq_id _ q0 q1 qd _ _ _ (mul_inv_cancel _)
      fun p => Matrix.mul_nonsing_inv _ (hu p)⟩, rfl⟩

/-- The automorphism along the chosen path, with its inverse. -/
def pathRotation : PictureCell.mk J ≅ PictureCell.mk J :=
  (exists_pathRotation b J α).choose

/-- It is the picture of the path. -/
theorem pathRotation_hom : (pathRotation b J α).hom = pathPicture b J α :=
  (exists_pathRotation b J α).choose_spec

/-- The turned cell over a simplex of rotations along an operator. -/
abbrev turnedAlong : Turned :=
  ⟨FramedPictureCell.mk J, pullRot b.2 α⟩

/-- The chosen rotation differs from the path by a framed automorphism. -/
theorem exists_straighten : ∃ c : FramedPictureCell.mk J ≅ FramedPictureCell.mk J,
    (turnedAlong b J α).rotIso.hom ≫ FramedPictureCell.incl.map c.hom = pathPicture b J α := by
  let r := (turnedAlong b J α).rotIso
  let p : FramedPictureCell.incl.obj (FramedPictureCell.mk J) ≅
      FramedPictureCell.incl.obj (FramedPictureCell.mk J) := pathRotation b J α
  have hp : p.hom.tube = 𝟙 J ∧ p.hom.rot = pullRot b.2 α := by
    rw [show p.hom = pathPicture b J α from pathRotation_hom b J α]
    exact ⟨rfl, rfl⟩
  obtain ⟨c, hc, -⟩ := Ribbon.existsUnique_framed_factorisation
    (J := FramedPictureCell.mk J) (K := FramedPictureCell.mk J) r
    (Ribbon.rotationIso_tube _ _) p.hom (hp.2.trans (Ribbon.rotationIso_rot _ _).symm)
  obtain ⟨c', hc', -⟩ := Ribbon.existsUnique_framed_factorisation
    (J := FramedPictureCell.mk J) (K := FramedPictureCell.mk J) p hp.1 r.hom
    ((Ribbon.rotationIso_rot _ _).trans hp.2.symm)
  refine ⟨⟨c, c', ?_, ?_⟩, hc.trans (pathRotation_hom b J α)⟩
  · refine Subtype.ext ((cancel_epi r.hom).1 ?_)
    change r.hom ≫ FramedPictureCell.incl.map (c ≫ c') =
      r.hom ≫ FramedPictureCell.incl.map (𝟙 (FramedPictureCell.mk J))
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, ← Category.assoc, hc, hc',
      Category.comp_id]
  · refine Subtype.ext ((cancel_epi p.hom).1 ?_)
    change p.hom ≫ FramedPictureCell.incl.map (c' ≫ c) =
      p.hom ≫ FramedPictureCell.incl.map (𝟙 (FramedPictureCell.mk J))
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, ← Category.assoc, hc', hc,
      Category.comp_id]

/-- The framed automorphism from the chosen rotation to the path. -/
def straighten : FramedPictureCell.mk J ≅ FramedPictureCell.mk J :=
  (exists_straighten b J α).choose

/-- The defining property of straightening. -/
theorem rotIso_straighten :
    (turnedAlong b J α).rotIso.hom ≫ FramedPictureCell.incl.map (straighten b J α).hom =
      pathPicture b J α :=
  (exists_straighten b J α).choose_spec

variable {K J' : Cell} (e : CellOperator K J') (β : Fin (J'.dim + 1) →o Fin (b.1 + 1))

/-- An operator of cells as a framed picture. -/
abbrev framedOperator : FramedPictureCell.mk K ⟶ FramedPictureCell.mk J' :=
  ⟨e.picture, rfl⟩

/-- Operators of cells, between cells turned along operators. -/
def turnedOperator : turnedAlong b K (β.comp e.1.1) ⟶ turnedAlong b J' β :=
  ⟨framedOperator e, pullRot_comp _ _ _⟩

/-- **The paths commute with the operators of cells.** -/
theorem pathPicture_comp_operator :
    Picture.comp (pathPicture b K (β.comp e.1.1)) e.picture =
      Picture.comp e.picture (pathPicture b J' β) := by
  let p := pathPicture b K (β.comp e.1.1)
  let p' := pathPicture b J' β
  have ht : (Picture.comp p e.picture).tube = e.tube :=
    Category.id_comp (X := K) (Y := J') e.tube
  have ht' : (Picture.comp e.picture p').tube = e.tube :=
    Category.comp_id (X := K) (Y := J') e.tube
  refine Picture.ext (ht.trans ht'.symm) (ContinuousMap.ext fun s => ?_)
    (funext fun x => funext fun t => ?_)
  · change 1 * b.2 (ExtSimplex.map (β.comp e.1.1) s) =
      b.2 (ExtSimplex.map β (ExtSimplex.map e.1.1 s)) * 1
    rw [one_mul, mul_one, OrderHom.comp_coe, ExtSimplex.map_comp]
  · by_cases hx : x ∈ e.tube.U
    · have hJ : x ∈ K.tubeSpace := e.tube.subset hx
      have hψ : e.tube.toTarget x ∈ J'.tubeSpace := e.tube.mapsTo x hx
      have e₁ : p.tube.toTarget x = x :=
        Prod.ext (TubeMap.id_ψ _ hJ) (ExtSimplex.map_id x.2)
      refine (Picture.compFrame_of_mem p e.picture
        (((Set.ext_iff.1 (congrArg TubeMap.U ht)) x).2 hx) t).trans (Eq.trans ?_
          (Picture.compFrame_of_mem e.picture p'
            (((Set.ext_iff.1 (congrArg TubeMap.U ht')) x).2 hx) t).symm)
      rw [e₁]
      change e.tube.U.indicator (1 : SpacePoint _ → unitInterval →
          Matrix (Fin 3) (Fin 3) ℝ) x t *
          K.tubeSpace.indicator (fun y u => chosenPath b
            (ExtSimplex.map (β.comp e.1.1) y.2, u)) x t =
        J'.tubeSpace.indicator (fun y u => chosenPath b (ExtSimplex.map β y.2, u))
            (e.tube.toTarget x) t *
          e.tube.U.indicator (1 : SpacePoint _ → unitInterval →
            Matrix (Fin 3) (Fin 3) ℝ) x t
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hJ,
        Set.indicator_of_mem hψ]
      refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
      change chosenPath b (ExtSimplex.map (β.comp e.1.1) x.2, t) =
        chosenPath b (ExtSimplex.map β (ExtSimplex.map e.1.1 x.2), t)
      rw [OrderHom.comp_coe, ExtSimplex.map_comp]
    · exact ((Picture.comp p e.picture).frame_eq_zero x (by rwa [ht]) t).trans
        ((Picture.comp e.picture p').frame_eq_zero x (by rwa [ht']) t).symm

/-- **The straightened operators are the turned ones.** -/
theorem twist_straighten :
    (straighten b K (β.comp e.1.1)).hom ≫ framedOperator e =
      Turned.twistMap (turnedOperator b e β) ≫ (straighten b J' β).hom := by
  refine Subtype.ext ((cancel_epi (turnedAlong b K (β.comp e.1.1)).rotIso.hom).1 ?_)
  change _ ≫ FramedPictureCell.incl.map ((straighten b K _).hom ≫ framedOperator e) =
    _ ≫ FramedPictureCell.incl.map
      (Turned.twistMap (turnedOperator b e β) ≫ (straighten b J' β).hom)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, rotIso_straighten,
    Turned.rotIso_twistMap, Category.assoc, rotIso_straighten]
  exact pathPicture_comp_operator b e β

end StatementNotions.RibbonCompletion

end
