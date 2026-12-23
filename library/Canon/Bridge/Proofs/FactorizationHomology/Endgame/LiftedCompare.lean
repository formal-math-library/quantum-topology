/-
Acting twice and its loops on a system, as comparisons along paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachTwist
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LiftedLoop
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementCompare

/-!
# Acting twice on a system, as comparisons along paths

For tame families beside a disc, the isomorphisms of acting twice given by a path and by a loop of
families are the comparisons along their images of extending twice and attaching with fusing,
extending and attaching, resp. with itself.

* `DiscElements.Beside.map_tensorAt`: the product.
* `DiscElements.Beside.map_loopAt`: the loop.
-/

universe vA uA v u w vM uM uY uS

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements
open Canon (DiscConfiguration swapFirst)

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A} {O : PlaneMultiplication K}
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1} {D : DiscElements K e Φ Xd}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)} {J : Canon.DiscJoining o o}
  {L : DiscSystem.JoinLift φ J}

namespace DiscElements.Beside

variable (B : D.Beside R L.join) (y₀ : R.system.Y 0) (a b : A)

/-- Two labels extended twice and attached. -/
def twiceAttached : K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) ⟶ PlaneMultiplication.surfacePt e
    ((Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0))) :=
  B.pushed O y₀ a b ≫ D.attach _ b

/-- Two labels fused, extended and attached. -/
def fusedAttached : K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) ⟶ PlaneMultiplication.surfacePt e
    ((Φ.obj (a ⊗ b)).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) :=
  (O.fuseHom (Fin.cons a (Fin.cons b Fin.elim0)) ≫ B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 _)) ≫
    D.attach _ (a ⊗ b)

/-- The rest of the isomorphism of acting twice after the transport. -/
abbrev twiceRest : (O.surfaceValue e R).obj
    (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (Fin.cons a (Fin.cons b Fin.elim0)) ⟶
    (Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) :=
  ((O.surfaceValue e R).cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm).inv ≫
    ((O.surfaceOps e R).relabelAt (swapFirst 0) (L.join 1 (L.join 0 y₀))
      (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
    (B.comparisonAt O (L.join 0 y₀) b (Fin.cons a Fin.elim0)).inv ≫
      (Φ.obj b).map (B.comparisonAt O y₀ a Fin.elim0).inv

theorem toSurface_twiceRest :
    O.toSurface (B.twiceRest (O := O) y₀ a b) = B.twiceAttached (O := O) y₀ a b := by
  refine (O.toSurface_cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0) _).trans ?_
  refine (congrArg (Elements.lift _ ≫ ·) ((O.toSurface_relabelAt (swapFirst 0) _ _ _).trans
    (congrArg (PlaneMultiplication.relabelHom K _ _ ≫ ·) (B.toSurface_comparisonAt_inv O
      (L.join 0 y₀) b (Fin.cons a Fin.elim0) (B.comparisonAt O y₀ a Fin.elim0).inv)))).trans ?_
  simp only [twiceAttached, pushed, Category.assoc]

theorem toSurface_fused :
    O.toSurface (((O.surfaceOps e R).fuseAt (L.join 0 y₀)
        (Fin.cons a (Fin.cons b Fin.elim0))).hom ≫
      (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).inv) = B.fusedAttached (O := O) y₀ a b := by
  refine (O.toSurface_fuseAt _ (Fin.cons a (Fin.cons b Fin.elim0)) _).trans ?_
  refine (congrArg (O.fuseHom _ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  have h := B.toSurface_comparisonAt_inv O y₀ (a ⊗ b) Fin.elim0 (𝟙 _)
  rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h

instance isIso_twiceAttached : IsIso (Hom.fibre (B.twiceAttached (O := O) y₀ a b)) := by
  rw [← toSurface_twiceRest]
  change IsIso (e.counitInv.app _ ≫ e.functor.map _)
  refine IsIso.comp_isIso' (e.counitIso.app _).isIso_inv (@Functor.map_isIso _ _ _ _ _ _ e.functor _
    (IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' (Iso.isIso_hom _)
      (IsIso.comp_isIso' (Iso.isIso_inv _) ?_))))
  infer_instance

instance isIso_fusedAttached : IsIso (Hom.fibre (B.fusedAttached (O := O) y₀ a b)) := by
  rw [← toSurface_fused]
  change IsIso (e.counitInv.app _ ≫ e.functor.map _)
  exact IsIso.comp_isIso' (e.counitIso.app _).isIso_inv (@Functor.map_isIso _ _ _ _ _ _ e.functor _
    (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_inv _)))

/-- Acting twice along a path is the comparison along the image of the path backwards. -/
theorem map_tensorAt (γ : Path (R.system.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (Γ : Path (X := planes.{w} 2 ⟶ X₀.1) (Hom.base (B.twiceAttached (O := O) y₀ a b))
      (Hom.base (B.fusedAttached (O := O) y₀ a b)))
    (hΓ : ∀ t, Γ t = R.map 2 (γ (unitInterval.symm t))) :
    e.functor.map ((DiscElements.Beside.liftedIso O B).tensorAt y₀ γ a b).hom =
      (pathCompare (B.twiceAttached (O := O) y₀ a b) (B.fusedAttached (O := O) y₀ a b) Γ).hom := by
  let c := (DiscElements.Beside.liftedIso O B).tensorAt y₀ γ a b
  let s := ((O.surfaceOps e R).fuseAt (L.join 0 y₀) (Fin.cons a (Fin.cons b Fin.elim0))).hom ≫
    (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).inv
  have h : ((O.surfaceValue e R).transport γ _).hom ≫ B.twiceRest (O := O) y₀ a b = s ≫ c.inv := by
    have hc : c.inv = (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).hom ≫
        ((O.surfaceOps e R).fuseAt (L.join 0 y₀) (Fin.cons a (Fin.cons b Fin.elim0))).inv ≫
          ((O.surfaceValue e R).transport γ _).hom ≫ B.twiceRest (O := O) y₀ a b := by
      simp only [c, DiscSystem.JoinLift.LiftedIso.tensorAt, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_inv, Category.assoc]
      exact Category.assoc (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).hom _ _
    rw [hc]
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
      (Iso.hom_inv_id_assoc _ _))).symm
  have h' : move (B.twiceAttached (O := O) y₀ a b) Γ =
      B.fusedAttached (O := O) y₀ a b ≫ Elements.lift (e.functor.map c.inv) := by
    refine Eq.trans ?_ ((O.toSurface_transport γ _ (B.twiceRest (O := O) y₀ a b)).symm.trans
      ((congrArg O.toSurface h).trans ((O.toSurface_comp s c.inv).trans
        (congrArg (· ≫ Elements.lift _) (B.toSurface_fused y₀ a b)))))
    exact move_ext (B.toSurface_twiceRest y₀ a b).symm _ _ hΓ
  refine (pathCompare_eq Γ ?_).symm
  rw [h', Category.assoc, lift_comp_lift, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, lift_id]
  exact Category.comp_id _

/-- The automorphism of a loop is the comparison along its image. -/
theorem map_loopAt
    (δ : Path (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (Δ : Path (Hom.base (B.twiceAttached (O := O) y₀ a b))
      (Hom.base (B.twiceAttached (O := O) y₀ a b)))
    (hΔ : ∀ t, Δ t = R.map 2 (δ t)) :
    e.functor.map ((DiscElements.Beside.liftedIso O B).loopAt y₀ δ a b).hom =
      (pathCompare (B.twiceAttached (O := O) y₀ a b) (B.twiceAttached (O := O) y₀ a b) Δ).hom := by
  let c := (DiscElements.Beside.liftedIso O B).loopAt y₀ δ a b
  let d := (DiscElements.Beside.liftedIso O B).doubleAt y₀ a b
  have hd : B.twiceRest (O := O) y₀ a b = d.inv := by
    simp only [d, DiscSystem.JoinLift.LiftedIso.doubleAt, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, Category.assoc]
    rfl
  have h : ((O.surfaceValue e R).transport δ _).hom ≫ B.twiceRest (O := O) y₀ a b =
      B.twiceRest (O := O) y₀ a b ≫ c.hom := by
    rw [hd]
    exact (Iso.inv_hom_id_assoc d _).symm
  refine (pathCompare_eq Δ ?_).symm
  have h' : move (B.twiceAttached (O := O) y₀ a b) Δ.symm =
      B.twiceAttached (O := O) y₀ a b ≫ Elements.lift (e.functor.map c.hom) := by
    refine Eq.trans ?_ ((O.toSurface_transport δ _ (B.twiceRest (O := O) y₀ a b)).symm.trans
      ((congrArg O.toSurface h).trans ((O.toSurface_comp _ c.hom).trans
        (congrArg (· ≫ Elements.lift _) (B.toSurface_twiceRest y₀ a b)))))
    exact move_ext (B.toSurface_twiceRest y₀ a b).symm _ _ fun t => hΔ _
  refine (move_comp _ _ Δ).trans ((move_ext h'.symm _ Δ fun t => ?_).trans
    ((move_trans _ _ _).trans ((move_congr _ ⟨(Path.Homotopy.reflSymmTrans Δ).symm⟩).trans
      (move_refl _))))
  exact (pathPostcomp_apply hC _ _ _ _ t).trans (Category.comp_id _)

end DiscElements.Beside

end FactorizationHomology.Bridge

end
