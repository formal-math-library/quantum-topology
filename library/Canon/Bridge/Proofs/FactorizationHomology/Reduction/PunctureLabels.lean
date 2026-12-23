/-
The product of labels of acting twice compared with that of labelled discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarSiteTwice
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.DiscLabels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PlanesPair

/-!
# Labels of discs beside a surface

Morphisms carrying planes to the discs of a site label the discs, and the product of labels of
acting twice along the halves is then the product of labelled discs.

* `SiteMorphisms.Twice.mulIso_eq`: the two products agree.
-/

universe vA uA w vM uM uY uS vC' uC'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open Canon (DiscConfiguration)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {G : DiskFunctor.{w, w + 1} hC' P'}
  {Ψ : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) ⥤
    C'}
  {hΨ : ∀ X Y, Continuous fun f : X ⟶ Y => Ψ.map f} {hP : ∀ X, P X → P' (Ψ.obj X)}
  {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates (G.comap (hC := hC) Ψ hΨ hP) A}
  {X₀ Xd : {D : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) // P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ (G.comap (hC := hC) Ψ hΨ hP).obj X₀} {Φ : A ⥤ M ⥤ M}
  {E : DiscElements K e Φ Xd}
  {R : RoundModel.{w + 1, w + 1 + 1, uY} (configModel K.mem) X₀.1}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)} {J : Canon.DiscJoining o o}
  {L : DiscSystem.JoinLift φ J}
  {D : G.DiscOperations} {S : AttachSite D}

namespace SiteMorphisms.Twice

variable {T : SiteMorphisms E S} {B : E.Beside R L.join} {y₀ : R.system.Y 0} (H : Twice T B y₀)

/-- **The product of labels of acting twice is the product of labelled discs**, along the
comparison of the halves. -/
theorem mulIso_eq (N : StripMultiplication K)
    (hmul : H.two ≫ D.mulMap = Ψ.map mulMap.toHom ≫ T.disc)
    (ofNone : Ψ.obj (planes.{w + 1} 0) ⟶ D.none.1)
    (hone : ofNone ≫ D.oneMap = Ψ.map unitMap.toHom ≫ T.disc)
    (μ : Path (H.two ≫ D.mulMap) (Ψ.map (configHom (DiscConfiguration.pair 0)) ≫ T.disc))
    (hμ : ∀ t, μ t = Ψ.map (pairBack t) ≫ T.disc) (a b : A) :
    H.mulIso (O := N.toPlane) a b μ =
      DiscLabels.mulIso (⟨T.disc, H.two, H.two_fst, H.two_snd, hmul, ofNone, hone⟩ :
        DiscLabels D K) N a b := by
  let L' : DiscLabels D K := ⟨T.disc, H.two, H.two_fst, H.two_snd, hmul, ofNone, hone⟩
  have hlabels : H.labelsHom a b = L'.pairMor a b := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · refine (D.pair.toPair_proj₁ _ _ _ _ _ _ _).trans (Eq.trans ?_ (L'.pairMor_proj₁ a b).symm)
      exact congrArg (comapHom · ≫ _) (K.πTo_rfl (pairObj a b) 0)
    · refine (D.pair.toPair_proj₂ _ _ _ _ _ _ _).trans (Eq.trans ?_ (L'.pairMor_proj₂ a b).symm)
      exact congrArg (comapHom · ≫ _) (K.πTo_rfl (pairObj a b) 1)
  have hmulHom : mulHom (O := N.toPlane) (T := T) a b =
      L'.readLabel (a := a ⊗ b) (Elements.move (N.mulS (pairObj a b)) pairBack) :=
    congrArg (comapHom · ≫ _) (N.toPlane.mulTo_rfl (pairObj a b))
  have : IsIso (Hom.fibre (H.labelsHom a b ≫ D.toMul _ _)) := Elements.isIso_comp_fibre _ _ _
  have : IsIso (Hom.fibre (mulHom (O := N.toPlane) (T := T) a b)) := isIso_mulHom a b
  refine Iso.ext (pathCompare_eq (n := H.labelsHom a b ≫ D.toMul _ _)
    (n' := mulHom (O := N.toPlane) (T := T) a b)
    (μ.cast rfl (congrArg (fun f => Ψ.map f ≫ T.disc) (N.toPlane.mulTo_base _ _))) ?_)
  refine Eq.trans ?_ hmulHom.symm
  refine (move_comp _ _ _).trans ?_
  have hn : (H.labelsHom a b ≫ D.toMul _ _) ≫ lift (L'.mulIso N a b).hom =
      L'.readLabel (a := a ⊗ b) (N.mulS (pairObj a b)) :=
    (Category.assoc _ _ _).trans ((congrArg (· ≫ _) hlabels).trans (L'.comp_mulIso N a b))
  refine (move_ext hn _ (pathPostcomp hC' (pairBack.map (hΨ _ _)) T.disc rfl rfl)
    fun t => ?_).trans (L'.move_readLabel (N.mulS (pairObj a b)) pairBack _
      fun t => pathPostcomp_apply hC' _ _ _ _ t)
  exact (pathPostcomp_apply hC' _ _ _ _ t).trans ((Category.comp_id _).trans
    ((hμ t).trans (pathPostcomp_apply hC' (pairBack.map (hΨ _ _)) T.disc rfl rfl t).symm))

end SiteMorphisms.Twice

end FactorizationHomology.Bridge

end
