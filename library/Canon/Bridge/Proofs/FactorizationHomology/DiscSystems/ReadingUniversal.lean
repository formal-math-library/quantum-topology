/-
Universal cocones on disks give factorization homology of oriented surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.CoconeIso
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ExtendEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingFull
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Extend

/-!
# Universal cocones on disks give factorization homology

A round model of `M` mapped into the embedded discs of an oriented surface by equivalences of
fundamental groupoids turns a universal cocone on disks over `M` into a cocone on the surface
that exhibits its vertex as factorization homology, when every cocone on the round model is read
from one on disks.

## Main definitions

* `PlaneProducts.compareIso`: composed cocones restricted to the round model are the read
  composed cocones.

## Main results

* `PlaneProducts.isFactorizationHomology_of_isUniversal`.
* `PlaneProducts.isFactorizationHomology_extend`: for the extended read cocone.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY uM

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {D₀ : PresentableLinearCategory.{w, w, w + 1} k} {M : C}
  {R : RoundModel.{vC, uC, uY} D M} {hQ : Q.IsUniversal L} {hl : Q.Laws}
  {tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop}
  {tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop}
  {S' : Type uM} [TopologicalSpace S'] {o : SurfaceOrientation S'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)}
  {G₀ : F.PathCocone M D₀.carrier} {hG₀ : ∀ X f, L.IsLinearLeg (G₀.cocone.leg X f)}
  {τ : DiscCocone k A.carrier D₀.carrier o}

namespace PlaneProducts

variable (e : DiscSystem.Cocone.comap φ ((DiscSystem.discEquivalence o).inverse.obj τ) ≅
  cocone R hQ hl G₀ hG₀)

/-- The restriction of a composed cocone to the round model is the read composed cocone. -/
def compareIso {E : PresentableLinearCategory.{w, w, w + 1} k} (Φ : D₀ ⟶ E) :
    DiscSystem.Cocone.comap φ
        ((DiscSystem.discEquivalence o).inverse.obj ((τ.postcompFunctor E).obj Φ)) ≅
      cocone R hQ hl (G₀.postcomp Φ.functor) fun X f => (hG₀ X f).comp_hom Φ :=
  haveI := Φ.linear
  haveI := Φ.preservesColimits
  DiscSystem.Cocone.comapPostcompIso Φ.functor φ
      ((DiscSystem.discEquivalence o).inverse.obj τ) ≪≫
    DiscSystem.Cocone.toIso (DiscSystem.Cocone.postcompHom Φ.functor e.hom) ≪≫
      (coconePostcompIso R hQ hl G₀ Φ hG₀).symm

theorem compareIso_app {E : PresentableLinearCategory.{w, w, w + 1} k} (Φ : D₀ ⟶ E) {r : ℕ}
    (y : R.system.Y r) (X : Fin r → A.carrier) :
    (((compareIso e Φ).hom.iso r).hom.app ⟨y⟩).app X =
      Φ.functor.map (((e.hom.iso r).hom.app ⟨y⟩).app X) := by
  change 𝟙 _ ≫ Φ.functor.map _ ≫ 𝟙 _ = _
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A natural isomorphism at the values of the cocone is one at the legs at products. -/
theorem compareIso_natural {E : PresentableLinearCategory.{w, w, w + 1} k} {Φ Φ' : D₀ ⟶ E}
    (θ : Φ.functor ≅ Φ'.functor) {r : ℕ} (y : R.system.Y r) (X : Fin r → A.carrier) :
    θ.hom.app (((τ.value r).obj ⟨φ.toMap r y⟩).obj X) ≫
        (((compareIso e Φ').hom.iso r).hom.app ⟨y⟩).app X =
      (((compareIso e Φ).hom.iso r).hom.app ⟨y⟩).app X ≫
        θ.hom.app ((G₀.cocone.leg (D.obj r) (R.map r y)).obj ((Q.mult r).obj X)) := by
  rw [compareIso_app, compareIso_app]
  exact (θ.hom.naturality _).symm

variable [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]

include e in
/-- A universal cocone on disks gives factorization homology on the surface. -/
theorem isFactorizationHomology_of_isUniversal (hU : L.IsUniversal G₀)
    (hS : R.Straightening hC tame tamePlanes) (S : F.ShrinkSystem M)
    (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1))
    (hess : ∀ (E : PresentableLinearCategory.{w, w, w + 1} k)
      (σ : DiscSystem.Cocone R.system A.carrier E.carrier k),
      ∃ (G : F.PathCocone M E.carrier) (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)),
        Nonempty (cocone R hQ hl G hG ≅ σ)) :
    τ.IsFactorizationHomology := by
  intro E
  let T := (DiscSystem.discEquivalence (k := k) (A := A.carrier) (E := E.carrier) o).inverse ⋙
    DiscSystem.comapFunctor φ
  let H := τ.postcompFunctor E ⋙ T
  have hG : ∀ (Φ : D₀ ⟶ E) X f, L.IsLinearLeg ((G₀.postcomp Φ.functor).cocone.leg X f) :=
    fun Φ X f => (hG₀ X f).comp_hom Φ
  have : H.Faithful :=
    { map_injective := fun {Φ Φ'} η η' h => by
        refine CoreHom.ext ?_
        obtain ⟨θ₀, -, huniq⟩ := hU.existsUnique E Φ Φ' (G₀.whiskerIso η.iso)
        refine (huniq η.iso fun X f x => rfl).trans (huniq η'.iso ?_).symm
        have hm : G₀.whiskerIso η'.iso = G₀.whiskerIso η.iso := by
          refine injective_coconeHom (R := R) (hQ := hQ) (hl := hl) (hG := hG Φ) (hG' := hG Φ')
            hS hcov ?_
          refine DiscSystem.Cocone.Hom.ext (funext fun r => Iso.ext (NatTrans.ext (funext fun y =>
            NatTrans.ext (funext fun X => ?_))))
          change η'.iso.hom.app _ = η.iso.hom.app _
          refine (cancel_epi ((((compareIso e Φ).hom.iso r).hom.app y).app X)).1 ?_
          refine (compareIso_natural e η'.iso y.as X).symm.trans
            (Eq.trans ?_ (compareIso_natural e η.iso y.as X))
          exact congrArg (· ≫ _) (congrArg
            (fun u : H.obj Φ ⟶ H.obj Φ' => ((u.iso r).hom.app y).app X) h.symm)
        intro X f x
        rw [← hm]
        rfl }
  have : H.Full :=
    { map_surjective := fun {Φ Φ'} f => by
        obtain ⟨m, hm⟩ := (bijective_coconeHom (R := R) (hQ := hQ) (hl := hl) (hG := hG Φ)
          (hG' := hG Φ') hS S hcov).2 ((compareIso e Φ).inv ≫ f ≫ (compareIso e Φ').hom)
        obtain ⟨θ, hθ, -⟩ := hU.existsUnique E Φ Φ' m
        refine ⟨⟨θ⟩, DiscSystem.Cocone.Hom.ext (funext fun r => Iso.ext (NatTrans.ext
          (funext fun y => NatTrans.ext (funext fun X => ?_))))⟩
        change θ.hom.app _ = _
        refine (cancel_mono ((((compareIso e Φ').hom.iso r).hom.app y).app X)).1 ?_
        refine (compareIso_natural e θ y.as X).trans ?_
        rw [hθ (D.obj r) (R.map r y.as) ((Q.mult r).obj X)]
        have hy : (m.hom.hom.app (D.obj r) (R.map r y.as)).app ((Q.mult r).obj X) =
            (((compareIso e Φ).inv.iso r).hom.app y).app X ≫
              ((f.iso r).hom.app y).app X ≫ (((compareIso e Φ').hom.iso r).hom.app y).app X :=
          congrArg (fun u : cocone R hQ hl _ (hG Φ) ⟶ cocone R hQ hl _ (hG Φ') =>
            ((u.iso r).hom.app y).app X) hm
        refine (congrArg (_ ≫ ·) hy).trans ((Category.assoc _ _ _).symm.trans ?_)
        have hid := congrArg (fun u : H.obj Φ ⟶ H.obj Φ => ((u.iso r).hom.app y).app X)
          (compareIso e Φ).hom_inv_id
        exact (congrArg (· ≫ _) hid).trans (Category.id_comp _) }
  have : H.EssSurj :=
    { mem_essImage := fun σ => by
        obtain ⟨G, hG', ⟨i⟩⟩ := hess E σ
        obtain ⟨Φ, ⟨j⟩⟩ := hU.exists_factor E G hG'
        exact ⟨Φ, ⟨compareIso e Φ ≪≫ DiscSystem.Cocone.toIso
          (coconeHom R hQ hl (hG := hG Φ) (hG' := hG') j) ≪≫ i⟩⟩ }
  have : H.IsEquivalence := { }
  have : (τ.postcompFunctor E ⋙ T).IsEquivalence := ‹H.IsEquivalence›
  exact Functor.isEquivalence_of_comp_right (τ.postcompFunctor E) T

omit e in
/-- The extended read cocone of a universal cocone on disks gives factorization homology. -/
theorem isFactorizationHomology_extend (hU : L.IsUniversal G₀)
    (hS : R.Straightening hC tame tamePlanes) (S : F.ShrinkSystem M)
    (hcov : ∀ X : {D : C // P D}, ∃ n, Nonempty ((D.obj n).1 ≅ X.1))
    (hess : ∀ (E : PresentableLinearCategory.{w, w, w + 1} k)
      (σ : DiscSystem.Cocone R.system A.carrier E.carrier k),
      ∃ (G : F.PathCocone M E.carrier) (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)),
        Nonempty (cocone R hQ hl G hG ≅ σ)) :
    ((DiscSystem.discEquivalence o).functor.obj
      (DiscSystem.Cocone.extend φ (cocone R hQ hl G₀ hU.isLinearLeg))).IsFactorizationHomology :=
  isFactorizationHomology_of_isUniversal (hG₀ := hU.isLinearLeg)
    (DiscSystem.Cocone.extendComapIso φ _) hU hS S hcov hess

end PlaneProducts

end FactorizationHomology.Bridge

end
