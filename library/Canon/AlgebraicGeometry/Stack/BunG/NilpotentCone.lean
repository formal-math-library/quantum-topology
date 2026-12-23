import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) {𝒢 : Over X} [GrpObj 𝒢]

namespace HiggsCoefficient
variable {p} (A : HiggsCoefficient p 𝒢)

/-- A function `f ∈ Γ(A|_U, 𝒪)` on the coefficient scheme over an open `U ⊆ X` is `𝒢`-invariant:
`act^* f = pr₂^* f` on `(𝒢 ×_X A)|_U`.
See more: agkrrv-restricted-variation, §14.1.2.
See more: arinkin-gaitsgory-singular-support, §11.1.1-11.1.2, equation (11.1).
See more: arinkin-gaitsgory-singular-support, §1.1.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §2.10, unnumbered.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: ginzburg-perverse-loop-group, §6.5, unnumbered, following Laumon [La2] (p. 72, prose).
See more: frenkel-lectures-langlands-cft, p. 113, prose, unnumbered.
See more: ben-zvi-nadler-betti, §1.3, unnumbered.
Catalogue: rt-def-global-nilpotent-cone. -/
def IsInvariantOn (U : X.Opens) (f : Γ(A.tot.left, A.tot.hom ⁻¹ᵁ U)) : Prop :=
  (ModObj.smul (M := 𝒢) (X := A.tot)).left.appLE (A.tot.hom ⁻¹ᵁ U) ((𝒢 ⊗ A.tot).hom ⁻¹ᵁ U)
      (le_of_eq (congrArg (· ⁻¹ᵁ U) (Over.w (ModObj.smul (M := 𝒢) (X := A.tot))).symm)) f =
    (snd 𝒢 A.tot).left.appLE (A.tot.hom ⁻¹ᵁ U) ((𝒢 ⊗ A.tot).hom ⁻¹ᵁ U)
      (le_of_eq (congrArg (· ⁻¹ᵁ U) (Over.w (snd 𝒢 A.tot)).symm)) f

/-- A function `f ∈ Γ(A|_U, 𝒪)` vanishes on the zero section `0 : U → A|_U`.
See more: agkrrv-restricted-variation, §14.1.2.
See more: arinkin-gaitsgory-singular-support, §11.1.1-11.1.2, equation (11.1).
See more: arinkin-gaitsgory-singular-support, §1.1.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §2.10, unnumbered.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: ginzburg-perverse-loop-group, §6.5, unnumbered, following Laumon [La2] (p. 72, prose).
See more: frenkel-lectures-langlands-cft, p. 113, prose, unnumbered.
See more: ben-zvi-nadler-betti, §1.3, unnumbered.
Catalogue: rt-def-global-nilpotent-cone. -/
def VanishesOnZero (U : X.Opens) (f : Γ(A.tot.left, A.tot.hom ⁻¹ᵁ U)) : Prop :=
  ζ[A.tot].left.appLE (A.tot.hom ⁻¹ᵁ U) ((𝟙_ (Over X)).hom ⁻¹ᵁ U)
    (le_of_eq (congrArg (· ⁻¹ᵁ U) (Over.w ζ[A.tot]).symm)) f = 0

/-- The nilpotent cone of `A = 𝔤^∨ ⊗ ω_X`: the zero fibre of the Chevalley map `A → A//𝒢`, i.e.
the points of `A` at which every `𝒢`-invariant function on `A|_U` (`U ⊆ X` open) vanishing on the
zero section vanishes.
See more: agkrrv-restricted-variation, §14.1.2.
See more: arinkin-gaitsgory-singular-support, §11.1.1-11.1.2, equation (11.1).
See more: arinkin-gaitsgory-singular-support, §1.1.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §2.10, unnumbered.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: ginzburg-perverse-loop-group, §6.5, unnumbered, following Laumon [La2] (p. 72, prose).
See more: frenkel-lectures-langlands-cft, p. 113, prose, unnumbered.
See more: ben-zvi-nadler-betti, §1.3, unnumbered.
Catalogue: rt-def-global-nilpotent-cone. -/
def nilpotentLocus : Set A.tot.left :=
  {a | ∀ (U : X.Opens) (f : Γ(A.tot.left, A.tot.hom ⁻¹ᵁ U)), A.IsInvariantOn U f →
    A.VanishesOnZero U f → a ∉ A.tot.left.basicOpen f}

end HiggsCoefficient
/-- The global nilpotent cone `Nilp ⊆ T*Bun_𝒢 = Higgs_𝒢` (Laumon): the pairs `(P, θ)` whose
Higgs field `θ ∈ H⁰(𝔤^∨_P ⊗ ω_X)` is nilpotent, i.e. every value of `θ` lies in the nilpotent
cone of `𝔤^∨ ⊗ ω_X` (equivalently, `θ` is nilpotent at the generic point of every fibre `X_t`).
See more: agkrrv-restricted-variation, §14.1.2.
See more: arinkin-gaitsgory-singular-support, §11.1.1-11.1.2, equation (11.1).
See more: arinkin-gaitsgory-singular-support, §1.1.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §2.10, unnumbered.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: ginzburg-perverse-loop-group, §6.5, unnumbered, following Laumon [La2] (p. 72, prose).
See more: frenkel-lectures-langlands-cft, p. 113, prose, unnumbered.
See more: ben-zvi-nadler-betti, §1.3, unnumbered.
Catalogue: rt-def-global-nilpotent-cone. -/
def globalNilpotentCone (A : HiggsCoefficient p 𝒢) : ObjectProperty (HiggsStack p A) :=
  fun a => ∀ f : a.toBun.torsor.tot.left, a.sec.left f ∈ A.nilpotentLocus

namespace Scheme.Torsor
variable {Z : Scheme.{u}} {𝒢₁ 𝒢₂ : Over Z} [GrpObj 𝒢₁] [GrpObj 𝒢₂] {Y : Over Z}

/-- Transport of a `𝒢₁`-torsor along a group isomorphism `φ : 𝒢₁ ≅ 𝒢₂`: the same `P → Y`, with
`g ∈ 𝒢₂` acting as `φ⁻¹(g)` (restriction of scalars along `φ⁻¹`).
See more: glc-iii-parabolic-induction, §11.8.2, unnumbered.
Catalogue: rt-con-central-identification-bun-g-p-z-g-bun-g. -/
def transport (φ : 𝒢₁ ≅ 𝒢₂) [IsMonHom φ.hom] (P : Scheme.Torsor 𝒢₁ Y) : Scheme.Torsor 𝒢₂ Y :=
  letI : ModObj 𝒢₂ P.tot := Mod.scalarRestriction φ.inv P.tot
  haveI := P.isIso_act
  { tot := P.tot
    modObj := Mod.scalarRestriction φ.inv P.tot
    proj := P.proj
    smul_proj := by
      simp only [Mod.scalarRestriction_smul, selfLeftAction_actionHomLeft, Category.assoc,
        P.smul_proj, whiskerRight_snd_assoc]
    isIso_act := by
      have h : ∀ k : MonoidalLeftActionStruct.actionObj 𝒢₂ P.tot ⟶ pullback P.proj P.proj,
          k = φ.inv ▷ P.tot ≫
            pullback.lift (ModObj.smul (M := 𝒢₁) (X := P.tot)) (snd 𝒢₁ P.tot) P.smul_proj →
          IsIso k := by
        rintro k rfl
        infer_instance
      refine h _ (pullback.hom_ext ?_ ?_)
      · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
        rfl
      · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, whiskerRight_snd]
    flat := P.flat
    surjective := P.surjective
    locallyOfFinitePresentation := P.locallyOfFinitePresentation }

end Scheme.Torsor

variable {p} in
/-- The functor `Bun_{𝒢₁} → Bun_𝒢` of transport of torsors along a group isomorphism
`φ : 𝒢₁ ≅ 𝒢`, over `Sch/S`.
See more: glc-iii-parabolic-induction, §11.8.2, unnumbered.
Catalogue: rt-con-central-identification-bun-g-p-z-g-bun-g. -/
def Bun.transport {𝒢₁ : Over X} [GrpObj 𝒢₁] (φ : 𝒢₁ ≅ 𝒢) [IsMonHom φ.hom] :
    Bun p 𝒢₁ ⥤ Bun p 𝒢 where
  obj a := ⟨a.base, a.torsor.transport φ⟩
  map {a b} f :=
    { base := Bun.Hom.base (a := a) (b := b) f
      tot := Bun.Hom.tot (a := a) (b := b) f
      isModHom := Mod.scalarRestriction_hom φ.inv _ _ (Bun.Hom.tot (a := a) (b := b) f)
      isPullback := Bun.Hom.isPullback (a := a) (b := b) f }
  map_id _ := Bun.Hom.ext rfl rfl
  map_comp _ _ := Bun.Hom.ext rfl rfl

variable (𝒢) in
/-- A `G`-torsor `P_G` on `X` induced from a torsor `P_{Z_G}` under a central subgroup
`ι : Z_G ↪ G`, with the inner form `G_{P_G} = Aut_G(P_G)` and the central identification
`φ : G_{P_G} ≅ G`. `G_{P_G}` acts on `P_G` commuting with `G`, making `P_G` a bitorsor; `φ` is the
unique isomorphism with `g' · ι(z) = φ(g')⁻¹ · ι(z)` on the image of `P_{Z_G}` (torsors are left
torsors, so `Aut_G(P_G)` acts by right multiplications `p ↦ p · φ(g')⁻¹`; these agree with left
multiplication by `φ(g')⁻¹` on the image of `P_{Z_G}` because `Z_G` is central).
See more: glc-iii-parabolic-induction, §11.8.2, unnumbered.
Catalogue: rt-con-central-identification-bun-g-p-z-g-bun-g. -/
structure CentralInnerTwist where
  /-- The central subgroup `Z_G`. -/
  center : Over X
  [grpObjCenter : GrpObj center]
  /-- The inclusion `ι : Z_G ↪ G`. -/
  incl : center ⟶ 𝒢
  [isMonHom_incl : IsMonHom incl]
  [mono_incl : Mono incl]
  incl_central : lift (fst center 𝒢 ≫ incl) (snd center 𝒢) ≫ μ[𝒢] =
    lift (snd center 𝒢) (fst center 𝒢 ≫ incl) ≫ μ[𝒢]
  /-- The `Z_G`-torsor `P_{Z_G}` on `X`. -/
  torsorZ : Scheme.Torsor center (Over.mk (𝟙 X))
  /-- The `G`-torsor `P_G` on `X`. -/
  torsorG : Scheme.Torsor 𝒢 (Over.mk (𝟙 X))
  /-- The `ι`-equivariant map `P_{Z_G} → P_G`, exhibiting `P_G = P_{Z_G} ×^{Z_G} G`. -/
  induce : torsorZ.tot ⟶ torsorG.tot
  induce_smul : γ[center, torsorZ.tot] ≫ induce = (incl ⊗ₘ induce) ≫ γ[𝒢, torsorG.tot]
  /-- The inner form `G_{P_G}`. -/
  inner : Over X
  [grpObjInner : GrpObj inner]
  /-- The action of `G_{P_G} = Aut_G(P_G)` on `P_G`. -/
  [modObjInner : ModObj inner torsorG.tot]
  smul_comm : inner ◁ γ[𝒢, torsorG.tot] ≫ γ[inner, torsorG.tot] =
    lift (snd inner _ ≫ fst 𝒢 torsorG.tot)
      (lift (fst inner _) (snd inner _ ≫ snd 𝒢 torsorG.tot) ≫ γ[inner, torsorG.tot]) ≫
        γ[𝒢, torsorG.tot]
  isIso_inner : IsIso (lift γ[inner, torsorG.tot] (snd inner torsorG.tot))
  /-- The central identification `φ : G_{P_G} ≅ G`. -/
  iso : inner ≅ 𝒢
  [isMonHom_iso : IsMonHom iso.hom]
  smul_induce : inner ◁ induce ≫ γ[inner, torsorG.tot] =
    ((iso.hom ≫ GrpObj.inv) ⊗ₘ induce) ≫ γ[𝒢, torsorG.tot]

attribute [instance] CentralInnerTwist.grpObjCenter CentralInnerTwist.isMonHom_incl
  CentralInnerTwist.mono_incl CentralInnerTwist.grpObjInner CentralInnerTwist.modObjInner
  CentralInnerTwist.isMonHom_iso

/-- The central identification `α_{P_{Z_G},cent} : Bun_{G,P_{Z_G}} → Bun_G`, where
`Bun_{G,P_G} = Bun_{G_{P_G}}` is the stack of `G`-bundles twisted by `P_G`: transport of
`G_{P_G}`-torsors along the central identification `φ : G_{P_G} ≅ G`.
See more: glc-iii-parabolic-induction, §11.8.2, unnumbered.
Catalogue: rt-con-central-identification-bun-g-p-z-g-bun-g. -/
def CentralInnerTwist.centralIdentification (c : CentralInnerTwist 𝒢) :
    Bun p c.inner ⥤ Bun p 𝒢 :=
  Bun.transport c.iso

end AlgebraicGeometry
