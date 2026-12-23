import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.ClosedTrace
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.DouglasReutter.DeloopingTwist

/-!
# The 2-spherical trace of a one-object 2-category as a closed trace

In a pivotal 2-category with one object, identity folds and identity cusps, the back 2-spherical
trace of a 2-endomorphism of a 1-morphism is the closed trace, in the braided category of the
1-endomorphisms, of its composite with the curl.  So a braided functor that carries a twist to
the right-over twists carries the closed trace of the composite with the twist to the back trace.

## Main results

* `DouglasReutter.endDualPairing`: a 1-endomorphism and its chosen adjoint.
* `DouglasReutter.cellEq_backTrace`: the back trace.
* `DouglasReutter.cellEq_backTrace_map`: the back trace of an image.
-/

universe w v u v₁ u₁

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite MonoidalCategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  [Subsingleton B] (P : M.PlanarPivotal)

open MonoidalCategory in
/-- The chosen adjunctions make a 1-endomorphism and its chosen adjoint an exact pairing. -/
@[instance_reducible]
def endDualPairing (X : EndUnit M) : ExactPairing X (endDual P X) where
  coevaluation' := endPairUnit P X
  evaluation' := Quiver.Hom.mop (Y := 𝟙_ (EndMonoidal M.tensorUnit))
    (eqToHom (congrArg (· ≫ P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit))
        (P.dual_dual _).symm) ≫
      (P.adj (P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit))).counit)
  coevaluation_evaluation' := by
    apply Quiver.Hom.unmop_inj
    let f : M.tensorUnit ⟶ M.tensorUnit := X.unmop
    have hd : HEq f (P.dual (P.dual f)) := (heq_of_eq (P.dual_dual f)).symm
    have hzig : Bicategory.whiskerRight (P.adj (P.dual f)).unit (P.dual f) ≫
        (Bicategory.associator (P.dual f) (P.dual (P.dual f)) (P.dual f)).hom ≫
        Bicategory.whiskerLeft (P.dual f) (P.adj (P.dual f)).counit =
        (Bicategory.leftUnitor _).hom ≫ (Bicategory.rightUnitor _).inv := by
      rw [← (P.adj (P.dual f)).left_triangle]
      dsimp only [leftZigzag]
      bicategory
    refine CellEq.eq ((CellEq.comp (CellEq.whiskerRight (cellEq_endPairUnit P f) HEq.rfl)
      (CellEq.comp ((CellEq.associator_hom _ _ _).trans ((CellEq.id ?_).trans
        (CellEq.associator_hom _ _ _).symm))
        (CellEq.whiskerLeft HEq.rfl (CellEq.eqToHom_comp _ (CellEq.rfl' _))))).trans
      (CellEq.of_eq hzig))
    exact hom_comp_heq HEq.rfl (hom_comp_heq hd HEq.rfl)
  evaluation_coevaluation' := by
    apply Quiver.Hom.unmop_inj
    let f : M.tensorUnit ⟶ M.tensorUnit := X.unmop
    have hd : HEq f (P.dual (P.dual f)) := (heq_of_eq (P.dual_dual f)).symm
    have hzig : Bicategory.whiskerLeft (P.dual (P.dual f)) (P.adj (P.dual f)).unit ≫
        (Bicategory.associator (P.dual (P.dual f)) (P.dual f) (P.dual (P.dual f))).inv ≫
        Bicategory.whiskerRight (P.adj (P.dual f)).counit (P.dual (P.dual f)) =
        (Bicategory.rightUnitor _).hom ≫ (Bicategory.leftUnitor _).inv := by
      rw [← (P.adj (P.dual f)).right_triangle]
      dsimp only [rightZigzag]
      bicategory
    refine CellEq.eq ((CellEq.comp (CellEq.whiskerLeft hd (cellEq_endPairUnit P f))
      (CellEq.comp ((CellEq.associator_inv _ _ _).trans ((CellEq.id ?_).trans
        (CellEq.associator_inv _ _ _).symm))
        (CellEq.whiskerRight (CellEq.eqToHom_comp _ (CellEq.rfl' _)) hd))).trans
      ((CellEq.of_eq hzig).trans (CellEq.comp ((CellEq.unitors _).2.2.1.trans
        ((CellEq.id hd).symm.trans (CellEq.unitors _).2.2.1.symm))
        ((CellEq.unitors _).2.1.trans ((CellEq.id hd).symm.trans (CellEq.unitors _).2.1.symm)))))
    exact hom_comp_heq hd (hom_comp_heq HEq.rfl hd)

variable (S : Pivotal P)
  (he : ∀ A, ∃ h : _ = _, S.ev A = eqToHom h)

include he

/-- The back trace is the endomorphism closed by the chosen unit and counit. -/
theorem cellEq_backTrace {A X : B} {f : A ⟶ X} {α : f ⟶ f} (Y : EndUnit M) (g : Y ⟶ Y)
    (hg : CellEq α g.unmop) :
    CellEq (S.backTrace α) (endPairUnit P Y ≫ g ▷ endDual P Y ≫ endPairCounit P Y).unmop := by
  obtain ⟨Y⟩ := Y
  let f₀ : M.tensorUnit ⟶ M.tensorUnit := Y
  let F : M.tensorObj A (S.dualObj X) ⟶ M.tensorUnit :=
    (M.tensorRight (S.dualObj X)).obj f ≫ S.ev X
  have hev : HEq (S.ev X) (𝟙 M.tensorUnit) := by
    obtain ⟨h, e⟩ := he X
    exact (heq_of_eq e).trans (eqToHom_heq_id h M.tensorUnit)
  have hF : HEq F f₀ := hom_comp_id_heq (tensorRight_obj_heq _ hg.1) hev
  have hα : CellEq ((M.tensorRight (S.dualObj X)).map α ▷ S.ev X) (g.unmop : f₀ ⟶ f₀) :=
    CellEq.whiskerRight_of_heq_id (cellEq_tensorRight_map _ hg) hev
  exact CellEq.comp (f' := 𝟙 M.tensorUnit) (g' := P.dual f₀ ≫ f₀) (h' := 𝟙 M.tensorUnit)
    (β' := Bicategory.whiskerLeft (P.dual f₀) (g.unmop : f₀ ⟶ f₀) ≫ (P.adj f₀).counit)
    ((cellEq_adj P (dual_heq P hF)).1.trans (cellEq_endPairUnit P f₀).symm)
    (CellEq.eqToHom_comp _
      (CellEq.comp (CellEq.whiskerLeft (dual_heq P hF) hα) (cellEq_adj P hF).2))

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C ⥤ EndUnit M}
  [hFb : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]
  (hi : ∀ A, ∃ h : _ = _, S.coev A = eqToHom h)
  (hC : ∀ A, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
  (hD : ∀ A, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)
  (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
    IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
      HEq τ (F.map (θ.hom.app X)).unmop)

include hi hC hD hτ

open Functor.LaxMonoidal Functor.OplaxMonoidal LoopTrace in
/-- The back trace of an endomorphism isomorphic to the image of `g` is the image of the closed
trace of the composite of `g` with the twist. -/
theorem cellEq_backTrace_map {W W' : C} [ExactPairing W W'] {Y : EndUnit M} (e : F.obj W ≅ Y)
    (g : W ⟶ W) {A X : B} {f : A ⟶ X} {α : f ⟶ f}
    (hg : CellEq α (e.inv ≫ F.map g ≫ e.hom).unmop) :
    CellEq (S.backTrace α)
      (ε F ≫ F.map (closedTrace W W' (g ≫ θ.hom.app W)) ≫ η F).unmop := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  let _ := endDualPairing P Y
  let _ := endDualPairing P (F.obj W)
  refine (cellEq_backTrace P S he Y _ hg).trans (CellEq.of_eq (congrArg Quiver.Hom.unmop ?_))
  show η_ Y (endDual P Y) ≫ _ ≫ endPairCounit P Y = _
  rw [comp_counit_eq_closedTrace]
  show closedTrace Y (endDual P Y) ((e.inv ≫ F.map g ≫ e.hom) ≫ endCurl P Y) = _
  have hn := endCurl_naturality P e.hom
  rw [Category.assoc, Category.assoc, ← hn, ← map_twist_eq_endCurl S hi he hC hD hτ W,
    ← Category.assoc (F.map g), ← F.map_comp,
    closedTrace_conj (X := F.obj W) (X' := endDual P (F.obj W)),
    map_closedTrace (W := endDual P (F.obj W)) F]
  simp

end DouglasReutter
