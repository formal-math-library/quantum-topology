import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Canon.AlgebraicGeometry.Group.Torsor.AssociatedBundle
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over


universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct

namespace AlgebraicGeometry

def Scheme.Hom.HasZariskiLocalSections {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ s : (U : Scheme.{u}) ⟶ X, s ≫ f = U.ι

def Scheme.Hom.HasEtaleLocalSections {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (Y' : Scheme.{u}) (e : Y' ⟶ Y) (s : Y' ⟶ X), Etale e ∧ Surjective e ∧ s ≫ f = e

namespace Prestack

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (X : CommAlgCat.{u} k ⥤ Type u) [∀ R, MulAction (G.obj R) (X.obj R)]

/-- An `R`-point of the quotient stack `[X/G]`: a `G`-torsor `E` over `Spec R` with an equivariant
map to `X`. For a `k`-group `G` the points of a torsor glue, so every map between two such points is
invertible: `[X/G](R)` is a groupoid.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-quotient-stack. -/
structure QuotientStack (R : CommAlgCat.{u} k) where
  tot : CommAlgCat.{u} k ⥤ Type u
  [act : ∀ S, MulAction (G.obj S) (tot.obj S)]
  proj : tot ⟶ coyoneda.obj (Opposite.op R)
  isTorsor : IsTorsor G proj
  map : tot ⟶ X
  map_smul (S : CommAlgCat.{u} k) (g : G.obj S) (e : tot.obj S) :
    map.app S (g • e) = g • map.app S e

attribute [instance] QuotientStack.act

namespace QuotientStack
variable {G X} {R : CommAlgCat.{u} k}

/-- A map of `R`-points of `[X/G]`: a `G`-equivariant map of torsors over `Spec R` and over `X`.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-quotient-stack. -/
@[ext]
structure Hom (a b : QuotientStack G X R) where
  hom : a.tot ⟶ b.tot
  hom_proj : hom ≫ b.proj = a.proj
  hom_map : hom ≫ b.map = a.map
  app_smul (S : CommAlgCat.{u} k) (g : G.obj S) (e : a.tot.obj S) :
    hom.app S (g • e) = g • hom.app S e

instance : Category (QuotientStack G X R) where
  Hom := Hom
  id a := ⟨𝟙 _, Category.id_comp _, Category.id_comp _, fun _ _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.hom_proj, f.hom_proj],
    by rw [Category.assoc, g.hom_map, f.hom_map], fun S x e => by
      simp only [NatTrans.comp_app, types_comp_apply, f.app_smul, g.app_smul]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The pull-back of torsors along `Spec R' → Spec R`.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-quotient-stack. -/
def pullback {R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    QuotientStack G X R ⥤ QuotientStack G X R' where
  obj a :=
    let T : CommAlgCat.{u} k ⥤ Type u :=
      { obj S := {p : a.tot.obj S × (R' ⟶ S) // a.proj.app S p.1 = φ ≫ p.2}
        map f := TypeCat.ofHom fun p => ⟨(a.tot.map f p.1.1, p.1.2 ≫ f), by
          rw [← Category.assoc, ← p.2]
          exact NatTrans.naturality_apply a.proj f p.1.1⟩
        map_id S := by
          ext p <;> simp only [Functor.flip_obj_obj, yoneda_obj_obj, CategoryTheory.Functor.map_id,
            id_apply, Category.comp_id, Prod.mk.eta, Subtype.coe_eta, TypeCat.hom_ofHom,
            TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
        map_comp f g := by
          ext p <;> simp only [Functor.flip_obj_obj, yoneda_obj_obj, Functor.map_comp, comp_apply,
            TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, CommAlgCat.hom_comp,
            AlgHom.coe_comp, Function.comp_apply, Category.assoc] }
    letI act (S : CommAlgCat.{u} k) : MulAction (G.obj S) (T.obj S) :=
      { smul g p := ⟨(g • p.1.1, p.1.2), (a.isTorsor.app_smul g p.1.1).trans p.2⟩
        one_smul p := Subtype.ext (Prod.ext (one_smul _ _) rfl)
        mul_smul g h p := Subtype.ext (Prod.ext (mul_smul _ _ _) rfl) }
    { tot := T
      proj :=
        { app S := TypeCat.ofHom fun p => p.1.2
          naturality S S' f := rfl }
      isTorsor :=
        { map_smul f g p := Subtype.ext (Prod.ext (a.isTorsor.map_smul f g p.1.1) rfl)
          app_smul g p := rfl
          locallyTrivial R'' x := by
            obtain ⟨R₁, φ₁, hff, e₀, he₀, huniq⟩ := a.isTorsor.locallyTrivial R'' (φ ≫ x)
            refine ⟨R₁, φ₁, hff, ⟨(e₀, (x : R' ⟶ R'') ≫ φ₁), ?_⟩, rfl, fun S ψ p hp => ?_⟩
            · exact he₀.trans (Category.assoc φ (x : R' ⟶ R'') φ₁)
            · have hp2 : p.1.2 = (x : R' ⟶ R'') ≫ φ₁ ≫ ψ := hp
              have hp' : a.proj.app S p.1.1 =
                  (coyoneda.obj (Opposite.op R)).map (φ₁ ≫ ψ) (φ ≫ x) := by
                rw [p.2]
                change φ ≫ p.1.2 = (φ ≫ x) ≫ φ₁ ≫ ψ
                rw [hp2]
                simp only [Category.assoc]
              obtain ⟨g, hg, hg'⟩ := huniq S ψ p.1.1 hp'
              refine ⟨g, Subtype.ext (Prod.ext hg ?_), fun g' h' => hg' g' ?_⟩
              · change ((x : R' ⟶ R'') ≫ φ₁) ≫ ψ = p.1.2
                rw [hp2]
                simp only [Category.assoc]
              · exact congrArg (fun q => q.1.1) h'
          glues hG R₁ R₂ ψ hψ x p hp hc := by
            obtain ⟨e, ⟨he, he'⟩, hu⟩ := a.isTorsor.glues hG ψ hψ (φ ≫ x) p.1.1
              (p.2.trans ((congrArg (φ ≫ ·) hp).trans (Category.assoc _ _ _).symm))
              fun S b c h => congrArg (fun q => q.1.1) (hc b c h)
            exact ⟨⟨(e, x), he⟩, ⟨rfl, Subtype.ext (Prod.ext he' hp.symm)⟩, fun q hq =>
              Subtype.ext (Prod.ext (hu q.1.1 ⟨q.2.trans (congrArg (φ ≫ ·) hq.1),
                congrArg (fun q => q.1.1) hq.2⟩) hq.1)⟩ }
      map :=
        { app S := TypeCat.ofHom fun p => a.map.app S p.1.1
          naturality S S' f := by
            ext p
            exact NatTrans.naturality_apply a.map f p.1.1 }
      map_smul S g p := a.map_smul S g p.1.1 }
  map {a b} f :=
    { hom :=
        { app S := TypeCat.ofHom fun p => ⟨(f.hom.app S p.1.1, p.1.2), by
            rw [← p.2]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app f.hom_proj S) p.1.1⟩
          naturality S S' h := by
            ext p
            · exact NatTrans.naturality_apply f.hom h p.1.1
            · rfl }
      hom_proj := rfl
      hom_map := by
        ext S p
        exact ConcreteCategory.congr_hom (NatTrans.congr_app f.hom_map S) p.1.1
      app_smul S g p := Subtype.ext (Prod.ext (f.app_smul S g p.1.1) rfl) }
  map_id a := rfl
  map_comp f g := rfl

end QuotientStack

/-- The quotient stack `[X/G]` of a functor `X` on `k`-algebras by the action of a `k`-group `G`:
over `R` it is the groupoid of `G`-torsors over `Spec R` with an equivariant map to `X`; along
`R → R'` torsors are pulled back.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-quotient-stack. -/
def quotientStack : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat.{u + 1, u + 1} :=
  pseudofunctorOfIsLocallyDiscrete
    (fun R : LocallyDiscrete (CommAlgCat.{u} k) => Cat.of (QuotientStack G X R.as))
    (fun {R S : LocallyDiscrete (CommAlgCat.{u} k)} (φ : R ⟶ S) =>
      (QuotientStack.pullback (G := G) (X := X) φ.as).toCatHom)
    (fun R => Cat.Hom.isoMk (NatIso.ofComponents (fun a =>
      { hom :=
          { hom :=
              { app S := TypeCat.ofHom fun p => p.1.1
                naturality S S' f := rfl }
            hom_proj := by
              ext S p
              exact p.2.trans (Category.id_comp _)
            hom_map := rfl
            app_smul _ _ _ := rfl }
        inv :=
          { hom :=
              { app S := TypeCat.ofHom fun e => ⟨(e, a.proj.app S e), (Category.id_comp _).symm⟩
                naturality S S' f := by
                  ext e
                  have h := NatTrans.naturality_apply a.proj f e
                  exact Subtype.ext (Prod.ext rfl h) }
            hom_proj := rfl
            hom_map := rfl
            app_smul S g e := Subtype.ext (Prod.ext rfl (a.isTorsor.app_smul g e)) }
        hom_inv_id := QuotientStack.Hom.ext (by
          ext S p
          exact Subtype.ext (Prod.ext rfl (p.2.trans (Category.id_comp _))))
        inv_hom_id := rfl }) (fun f => rfl)))
    (fun {R R' R''} φ ψ => Cat.Hom.isoMk (NatIso.ofComponents (fun a =>
      { hom :=
          { hom :=
              { app S := TypeCat.ofHom fun p =>
                  ⟨(⟨(p.1.1, ψ.as ≫ p.1.2), p.2.trans (Category.assoc _ _ _)⟩, p.1.2), rfl⟩
                naturality S S' f := rfl }
            hom_proj := rfl
            hom_map := rfl
            app_smul _ _ _ := rfl }
        inv :=
          { hom :=
              { app S := TypeCat.ofHom fun p =>
                  ⟨(p.1.1.1.1, p.1.2), p.1.1.2.trans
                    ((congrArg (φ.as ≫ ·) p.2).trans (Category.assoc _ _ _).symm)⟩
                naturality S S' f := rfl }
            hom_proj := rfl
            hom_map := rfl
            app_smul _ _ _ := rfl }
        hom_inv_id := rfl
        inv_hom_id := QuotientStack.Hom.ext (by
          ext S p
          exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl p.2.symm)) rfl)) })
      (fun f => rfl)))
    (fun f g h => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun a => ?_))
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ a).symm
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine QuotientStack.Hom.ext (NatTrans.ext (funext fun S => ?_))
      ext p
      rfl)
    (fun {b₀ b₁} f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun a => ?_))
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ a).symm
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine QuotientStack.Hom.ext (NatTrans.ext (funext fun S => ?_))
      ext p
      rfl)
    (fun {b₀ b₁} f => by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun a => ?_))
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ a).symm
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine QuotientStack.Hom.ext (NatTrans.ext (funext fun S => ?_))
      ext p
      rfl)

end Prestack

namespace PrincipalBundle

variable {G A B D : Type u} [Group G] [CommRing A] [CommRing B] [Algebra A B] [CommRing D]
  [Algebra A D]

def associatedAlgebra (σ : G →* (B ≃ₐ[A] B)) (τ : G →* (D ≃ₐ[A] D)) :
    Subalgebra A (B ⊗[A] D) where
  carrier := {x | ∀ g : G, Algebra.TensorProduct.map (σ g).toAlgHom (τ g).toAlgHom x = x}
  mul_mem' hx hy g := by rw [map_mul, hx g, hy g]
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  algebraMap_mem' a g := AlgHom.commutes _ a

end PrincipalBundle

structure Scheme.FpqcTorsor {Z : Scheme.{u}} (𝒢 : Over Z) [GrpObj 𝒢] (Y : Over Z) where
  tot : Over Z
  [modObj : ModObj 𝒢 tot]
  proj : tot ⟶ Y
  smul_proj : ModObj.smul (M := 𝒢) (X := tot) ≫ proj = snd 𝒢 tot ≫ proj
  isIso_act : IsIso (pullback.lift (ModObj.smul (M := 𝒢) (X := tot)) (snd 𝒢 tot) smul_proj)
  flat : Flat proj.left
  surjective : Surjective proj.left
  quasiCompact : QuasiCompact proj.left

attribute [instance] Scheme.FpqcTorsor.modObj

structure NiceCovering {Z : Scheme.{u}} (K S : Over Z) [GrpObj K] [ModObj K S] where
  ι : Type u
  U : ι → S.left.Opens
  iSup_eq_top : ⨆ i, U i = ⊤
  smul_preimage (i : ι) :
    (ModObj.smul (M := K) (X := S)).left ⁻¹ᵁ U i = (snd K S).left ⁻¹ᵁ U i
  quot : ι → Over Z
  [grpQuot (i : ι) : GrpObj (quot i)]
  toQuot (i : ι) : K ⟶ quot i
  [isMonHom_toQuot (i : ι) : IsMonHom (toQuot i)]
  flat_toQuot (i : ι) : Flat (toQuot i).left
  surjective_toQuot (i : ι) : Surjective (toQuot i).left
  locallyOfFiniteType_quot (i : ι) : LocallyOfFiniteType (quot i).hom
  quasiCompact_quot (i : ι) : QuasiCompact (quot i).hom
  sub : ι → Over Z
  [grpSub (i : ι) : GrpObj (sub i)]
  incl (i : ι) : sub i ⟶ K
  [isMonHom_incl (i : ι) : IsMonHom (incl i)]
  isKernel (i : ι) : IsPullback (incl i) (toUnit (sub i)) (toQuot i)
    (MonObj.one : 𝟙_ (Over Z) ⟶ quot i)
  base : ι → Over Z
  smooth_base (i : ι) : Smooth (base i).hom
  torsor (i : ι) : Scheme.FpqcTorsor (sub i) (base i)
  emb (i : ι) : (torsor i).tot ⟶ S
  [isOpenImmersion_emb (i : ι) : IsOpenImmersion (emb i).left]
  opensRange_emb (i : ι) : (emb i).left.opensRange = U i
  smul_emb (i : ι) : ModObj.smul (M := sub i) (X := (torsor i).tot) ≫ emb i =
    (incl i ⊗ₘ emb i) ≫ ModObj.smul (M := K) (X := S)

attribute [instance] NiceCovering.grpQuot NiceCovering.grpSub NiceCovering.isMonHom_toQuot
  NiceCovering.isMonHom_incl NiceCovering.isOpenImmersion_emb

end AlgebraicGeometry

namespace CategoryTheory

def MonoidalCategory.MonoidalLeftAction.IsTorsor (A C : Type*) [Category A] [MonoidalCategory A]
    [Category C] [MonoidalLeftAction A C] : Prop :=
  ∃ c : C, (actionRight A c).IsEquivalence

namespace Over
variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X₁ X₂ : C}

noncomputable def weilRestriction (f : X₁ ⟶ X₂) (Z : Over X₁) : (Over X₂)ᵒᵖ ⥤ Type v :=
  (Over.pullback f).op ⋙ yoneda.obj Z

attribute [local instance] Over.cartesianMonoidalCategory in
noncomputable def weilRestrictionGrp (f : X₁ ⟶ X₂) (G₀ : Over X₁) [GrpObj G₀] :
    (Over X₂)ᵒᵖ ⥤ GrpCat.{v} :=
  (Over.pullback f).op ⋙ yonedaGrpObj G₀

end Over
end CategoryTheory
