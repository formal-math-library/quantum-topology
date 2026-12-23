/-
The left half of a map of pairs into the attachments at a site beside a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarSiteTwice
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelChange
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelledAttachments

/-!
# A looped action carried to a site of attachment

Let a looped action be compared with the action of discs beside a surface, the product and the
loop at a distinguished object being those of the system of families, and let morphisms carry that
action to a site of attachment.  When the product of labels is associative and unital, the
composite is the left half of a map of pairs into the attachments at the site, for any isomorphic
labels.

* `SiteMorphisms.leftIso`: the comparison with attaching at the site.
* `SiteMorphisms.leftIso_natural`, `leftIso_natural_disc`: its naturality.
* `SiteMorphisms.Twice.leftIso_comm`: the three equations of the left half.
-/

universe w uA uM uY uS vC' uC' uE uN

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal InfinityCat
  InfinityCat.OperadicNerve FactorizationHomology.Disk2Op
open Canon (DiscConfiguration swapFirst)

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {G : DiskFunctor.{w, w + 1} hC' P'}
  {Ψ : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) ⥤
    C'}
  {hΨ : ∀ X Y, Continuous fun f : X ⟶ Y => Ψ.map f} {hP : ∀ X, P X → P' (Ψ.obj X)}
  {A : Type uA} [Category.{w} A] [MonoidalCategory A]
  {K : PlaneCoordinates (G.comap (hC := hC) Ψ hΨ hP) A} {O : PlaneMultiplication K}
  {X₀ Xd : {D : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) // P D}}
  {M : Type uM} [Category.{w} M] {e : M ≌ (G.comap (hC := hC) Ψ hΨ hP).obj X₀} {Φ : A ⥤ M ⥤ M}
  {E : DiscElements K e Φ Xd}
  {R : RoundModel.{w + 1, w + 1 + 1, uY} (configModel K.mem) X₀.1}
  {M' : Type uS} [TopologicalSpace M'] {o' : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o')} {J' : Canon.DiscJoining o' o'}
  {L : DiscSystem.JoinLift φ J'}
  {D : G.DiscOperations} {S : AttachSite D}

namespace SiteMorphisms

variable (T : SiteMorphisms E S) {E₀ : Type uE} [Category.{w} E₀] {act : A ⥤ E₀ ⥤ E₀}
  {Φ₀ : E₀ ⥤ M}
  (ψ : act ⋙ (Functor.whiskeringRight E₀ E₀ M).obj Φ₀ ≅
    Φ ⋙ (Functor.whiskeringLeft E₀ M M).obj Φ₀)
  {I : A ⥤ G.obj D.disc} (η : T.labels ≅ I)

/-- The action carried is attaching at the labels. -/
abbrev labelsAct : Φ ⋙ (Functor.whiskeringRight M M (G.obj S.base)).obj T.carry ≅
    (T.labels ⋙ S.act) ⋙
      (Functor.whiskeringLeft M (G.obj S.base) (G.obj S.base)).obj T.carry :=
  T.actNatIso

/-- An action compared with that beside a surface, compared with attaching at the site. -/
def leftIso (P₀ : E₀) (a : A) :
    (Φ₀ ⋙ T.carry).obj ((act.obj a).obj P₀) ≅
      (S.act.obj (I.obj a)).obj ((Φ₀ ⋙ T.carry).obj P₀) :=
  carriedIso ψ T.labelsAct P₀ a ≪≫ (S.act.mapIso (η.app a)).app _

omit [MonoidalCategory A] in
/-- The comparison is natural in the object. -/
theorem leftIso_natural {P₀ P₁ : E₀} (g : P₀ ⟶ P₁) (a : A) :
    (Φ₀ ⋙ T.carry).map ((act.obj a).map g) ≫ (T.leftIso ψ η P₁ a).hom =
      (T.leftIso ψ η P₀ a).hom ≫ (S.act.obj (I.obj a)).map ((Φ₀ ⋙ T.carry).map g) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (carriedIso_natural ψ T.labelsAct g a)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((S.act.map (η.hom.app a)).naturality _)).trans (Category.assoc _ _ _).symm)

omit [MonoidalCategory A] in
/-- The comparison is natural in the disc. -/
theorem leftIso_natural_disc (P₀ : E₀) {a a' : A} (h : a ⟶ a') :
    (Φ₀ ⋙ T.carry).map ((act.map h).app P₀) ≫ (T.leftIso ψ η P₀ a').hom =
      (T.leftIso ψ η P₀ a).hom ≫ (S.act.map (I.map h)).app ((Φ₀ ⋙ T.carry).obj P₀) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (carriedIso_natural_disc ψ T.labelsAct P₀ h)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  change (S.act.map (T.labels.map h)).app _ ≫ (S.act.map (η.hom.app a')).app _ =
    (S.act.map (η.hom.app a)).app _ ≫ (S.act.map (I.map h)).app _
  rw [← NatTrans.comp_app, ← Functor.map_comp, η.hom.naturality, Functor.map_comp,
    NatTrans.comp_app]

namespace Twice

attribute [local instance] endofunctorMonoidalCategory

variable {T} {B : E.Beside R L.join} {y₀ : R.system.Y 0} (H : Twice T B y₀)
  [BraidedCategory A] [act.Monoidal] (Lp : Canon.LoopedAction act)
  {N₀ : Type uN} [Category.{w} N₀] [MonoidalLeftAction A N₀] [Canon.BraidedModuleCategory A N₀]
  [HasCoequalizers E₀] {Gr : E₀ ⥤ A} [Gr.ReflectsIsomorphisms]
  [PreservesColimitsOfShape WalkingParallelPair Gr]
  [∀ a : A, PreservesColimitsOfShape WalkingParallelPair (act.obj a)] {X : E₀}
  (adj : act.flip.obj X ⊣ Gr) [PreservesColimitsOfShape WalkingParallelPair (Φ₀ ⋙ T.carry)]
  (o : Φ₀.obj X ≅ (O.surfaceValue e R).obj y₀ Fin.elim0)
  [T.labels.IsEquivalence] [I.Full] [I.Faithful] (J : G.obj D.disc ⥤ A) (eJ : J ⋙ I ≅ 𝟭 _)
  (N : AttachSite D) (μ₂ : Path (H.two ≫ D.mulMap)
    (Ψ.map (configHom (DiscConfiguration.pair 0)) ≫ T.disc))
  (m : ∀ a b : A, (D.mul.obj (T.labels.obj a)).obj (T.labels.obj b) ≅ T.labels.obj (a ⊗ b))
  (hm : ∀ a b : A, (H.mulIso (O := O) a b μ₂).hom = (m a b).hom)
  (u : D.one ≅ T.labels.obj (𝟙_ A))

include adj hm in
/-- **The left half of a map into the attachments at a site**, from the product and the loop at
the distinguished object, the geometry beside two discs and the laws of the product of labels. -/
theorem leftIso_comm
    (T₃ : S.ThriceData) (h₃ : T₃.leftPath.Homotopic T₃.rightPath)
    (hα : ∀ a b c : A,
      (T₃.assocDisc (T.labels.obj a) (T.labels.obj b) (T.labels.obj c)).hom ≫
          (D.mul.obj (T.labels.obj a)).map (m b c).hom ≫ (m a (b ⊗ c)).hom =
        (D.mul.map (m a b).hom).app (T.labels.obj c) ≫ (m (a ⊗ b) c).hom ≫
          T.labels.map (α_ a b c).hom)
    (T₂ : S.LastNoneData) (h₂ : T₂.leftPath.Homotopic T₂.rightPath)
    (hρ : ∀ a : A, (T₂.unitDisc (T.labels.obj a)).hom =
      (D.mul.obj (T.labels.obj a)).map u.hom ≫ (m a (𝟙_ A)).hom ≫ T.labels.map (ρ_ a).hom)
    (γ : Path (R.system.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (htensor : ∀ a b : A, Φ₀.map ((μ act a b).app X) ≫
        (ψ.hom.app (a ⊗ b)).app X ≫ (Φ.obj (a ⊗ b)).map o.hom =
      ((ψ.hom.app b).app ((act.obj a).obj X) ≫
          (Φ.obj b).map ((ψ.hom.app a).app X ≫ (Φ.obj a).map o.hom)) ≫
        ((DiscElements.Beside.liftedIso O B).tensorAt y₀ γ a b).hom)
    (Γ : Path (H.twice ≫ S.product)
      (Ψ.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫ T.withDisc))
    (hfst : ∀ t, Γ t ≫ S.pair.fst = H.twice ≫ S.product ≫ S.pair.fst)
    (hsnd : ∀ t, Γ t ≫ S.pair.snd = μ₂ t)
    (Δ : Path (H.twice ≫ S.first ≫ S.attach)
      ((Ψ.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫ T.withDisc) ≫ S.attach))
    (hΔ : ∀ t, Δ t = Ψ.map (R.map 2 (γ (unitInterval.symm t))) ≫ T.base)
    (hh : ((pathPrecomp hC' H.twice S.assocPath (h := H.twice ≫ S.first ≫ S.attach)
        (h' := H.twice ≫ S.product ≫ S.attach) rfl rfl).trans
          (pathPostcomp hC' Γ S.attach (h := H.twice ≫ S.product ≫ S.attach)
            (Category.assoc _ _ _) rfl)).Homotopic Δ)
    (δ : Path (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (hloop : ∀ a b : A, Φ₀.map ((Lp.loop b).hom.app ((act.obj a).obj X)) ≫
        (ψ.hom.app b).app ((act.obj a).obj X) ≫
          (Φ.obj b).map ((ψ.hom.app a).app X ≫ (Φ.obj a).map o.hom) =
      ((ψ.hom.app b).app ((act.obj a).obj X) ≫
          (Φ.obj b).map ((ψ.hom.app a).app X ≫ (Φ.obj a).map o.hom)) ≫
        ((DiscElements.Beside.liftedIso O B).loopAt y₀ δ a b).hom)
    (Δ' : Path (H.twice ≫ S.first ≫ S.attach) (H.twice ≫ S.first ≫ S.attach))
    (hΔ' : ∀ t, Δ' t = Ψ.map (R.map 2 (δ t)) ≫ T.base)
    (hh' : ((pathPrecomp hC' (H.twice ≫ S.first) S.loopPath
        (h := H.twice ≫ S.first ≫ S.attach) (h' := H.twice ≫ S.first ≫ S.attach)
        (Category.assoc _ _ _) (Category.assoc _ _ _))).Homotopic Δ') :
    (∀ (P₀ : E₀) (a b : A),
      (Φ₀ ⋙ T.carry).map ((moduleAttachments N₀ Lp).assocOut P₀ a b).hom ≫
          (T.leftIso ψ η P₀ (a ⊗ b)).hom ≫
            (((attachmentPair S N).reindex I J eJ).out.map
              (labelMulIso (attachmentPair S N) I J eJ (D.relabelMul η m) a b).hom).app
                ((Φ₀ ⋙ T.carry).obj P₀) =
        (T.leftIso ψ η ((act.obj a).obj P₀) b).hom ≫
          (((attachmentPair S N).reindex I J eJ).out.obj b).map (T.leftIso ψ η P₀ a).hom ≫
            (((attachmentPair S N).reindex I J eJ).assocOut
              ((Φ₀ ⋙ T.carry).obj P₀) a b).hom) ∧
    (∀ P₀ : E₀, (Φ₀ ⋙ T.carry).map ((moduleAttachments N₀ Lp).unitOut P₀).hom =
      (T.leftIso ψ η P₀ (𝟙_ A)).hom ≫
        (((attachmentPair S N).reindex I J eJ).out.map
          (labelOneIso (attachmentPair S N) I J eJ (u ≪≫ η.app (𝟙_ A))).hom).app
            ((Φ₀ ⋙ T.carry).obj P₀) ≫
          (((attachmentPair S N).reindex I J eJ).unitOut ((Φ₀ ⋙ T.carry).obj P₀)).hom) ∧
    ∀ (P₀ : E₀) (a : A),
      (Φ₀ ⋙ T.carry).map ((moduleAttachments N₀ Lp).loopOut P₀ a).hom ≫
          (T.leftIso ψ η P₀ a).hom =
        (T.leftIso ψ η P₀ a).hom ≫
          (((attachmentPair S N).reindex I J eJ).loopOut ((Φ₀ ⋙ T.carry).obj P₀) a).hom := by
  let ℓ := T.labels
  let J₀ := ℓ.inv
  let e₀ : J₀ ⋙ ℓ ≅ 𝟭 _ := ℓ.asEquivalence.counitIso
  let V := (O.surfaceValue e R).obj y₀ Fin.elim0
  let s : ∀ (Y : G.obj S.base) (a b : A),
      (S.act.obj (ℓ.obj b)).obj ((S.act.obj (ℓ.obj a)).obj Y) ⟶
        (S.act.obj (ℓ.obj (a ⊗ b))).obj Y := fun Y a b =>
    (S.assoc Y (ℓ.obj a) (ℓ.obj b)).hom ≫ (S.act.map (m a b).hom).app Y
  have hs := fun Y a b => AttachSite.attachTensor_site S N ℓ J₀ e₀ m Y a b
  obtain ⟨hassoc, hunit, hlp⟩ := leftMap_comm Lp (M := N₀)
    (d := (attachmentPair S N).reindex ℓ J₀ e₀)
    (labelMulIso (attachmentPair S N) ℓ J₀ e₀ m) (labelOneIso (attachmentPair S N) ℓ J₀ e₀ u) adj
    (fun P₀ a => carriedIso ψ T.labelsAct P₀ a)
    (fun g a => carriedIso_natural ψ T.labelsAct g a)
    (fun h => carriedIso_natural_disc ψ T.labelsAct X h)
    (AttachmentPair.reindex_assocOut_natural (d := attachmentPair S N) _ _ _
      fun g a b => S.assoc_natural g a b)
    (AttachmentPair.reindex_unitOut_natural (d := attachmentPair S N) _ _ _
      fun g => S.unit_natural g)
    (AttachmentPair.reindex_loopOut_natural (d := attachmentPair S N) _ _ _
      fun g a => S.loop_natural g a)
    (fun a b => by
      refine (carried_tensor ψ T.labelsAct o (s := fun Y => s Y a b) (fun g => ?_)
        (htensor a b) ?_).trans
        (congrArg (fun t => (carriedIso ψ T.labelsAct ((act.obj a).obj X) b).hom ≫
          (S.act.obj (ℓ.obj b)).map (carriedIso ψ T.labelsAct X a).hom ≫ t)
          (hs ((Φ₀ ⋙ T.carry).obj X) a b).symm)
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (S.assoc_natural g (ℓ.obj a) (ℓ.obj b))).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              ((S.act.map (m a b).hom).naturality g)).trans (Category.assoc _ _ _).symm)))
      · refine (H.carry_tensorAt a b μ₂ Γ hfst hsnd γ Δ hΔ hh).trans ?_
        rw [hm a b]
        exact congrArg (· ≫ s (T.carry.obj V) a b) (Iso.trans_hom _ _))
    (S.pentagon_labels N ℓ J₀ e₀ m T₃ h₃ hα _)
    (S.triangle_labels N ℓ J₀ e₀ m u T₂ h₂ hρ _)
    (fun c a => carried_loop ψ T.labelsAct o (l := fun Y => (S.loop Y (ℓ.obj a)).hom)
      (fun g => S.loop_natural g (ℓ.obj a)) (hloop c a)
      (H.carry_loopAt c a δ Δ' hΔ' hh'))
  refine ⟨fun P₀ a b => ?_, fun P₀ => ?_, fun P₀ a => ?_⟩
  · refine (eq_comp_attachTensor_iff (d := (attachmentPair S N).reindex I J eJ)
      (mulIso := labelMulIso (attachmentPair S N) I J eJ (D.relabelMul η m))).2 ?_
    refine Eq.trans ?_ (congrArg (fun t => (T.leftIso ψ η ((act.obj a).obj P₀) b).hom ≫
      (S.act.obj (I.obj b)).map (T.leftIso ψ η P₀ a).hom ≫ t)
        (AttachSite.attachTensor_site S N I J eJ (D.relabelMul η m) _ a b)).symm
    refine S.relabel_tensor η m (act := act) (X := P₀) ?_
    exact ((eq_comp_attachTensor_iff (d := (attachmentPair S N).reindex ℓ J₀ e₀)
      (mulIso := labelMulIso (attachmentPair S N) ℓ J₀ e₀ m)).1 (hassoc P₀ a b)).trans
        (congrArg (fun t => (carriedIso ψ T.labelsAct ((act.obj a).obj P₀) b).hom ≫
          (S.act.obj (ℓ.obj b)).map (carriedIso ψ T.labelsAct P₀ a).hom ≫ t) (hs _ a b))
  · refine Eq.trans (S.relabel_unit η (act := act) (X := P₀) (u := u)
      ((hunit P₀).trans (congrArg (_ ≫ ·)
        (labelOneIso_unitOut (attachmentPair S N) ℓ J₀ e₀ u _)))) ?_
    exact congrArg (_ ≫ ·) (labelOneIso_unitOut (attachmentPair S N) I J eJ _ _).symm
  · exact S.relabel_loop η (act := act) (X := P₀) (hlp P₀ a)

end Twice

end SiteMorphisms

end FactorizationHomology.Bridge

end
