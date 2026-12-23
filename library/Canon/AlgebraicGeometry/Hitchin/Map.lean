import Canon.AlgebraicGeometry.Stack.BunG.NilpotentCone
import Canon.AlgebraicGeometry.Hitchin.Cameral
import Canon.AlgebraicGeometry.Hitchin.Base
import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral
import Canon.AlgebraicGeometry.GIT.Quotient
import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Elements

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

variable {p} (A) in
/-- The Chevalley map `χ : A → A//𝒢` of `A = 𝔤^∨ ⊗ ω` (fibrewise `𝔤^* → Spec k[P_1, …, P_ℓ]`,
so `A//𝒢 = ⊕ ω^{⊗(d_i+1)}`): equivariant for the scalars `𝔸¹_X` (acting on `A//𝒢` with weights
`d_i + 1`), and a categorical quotient of `A` by `𝒢` over `X` (`IsCategoricalQuotient`:
`𝒢`-invariant, every `𝒢`-invariant map to a scheme over `X` factoring uniquely).
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
Catalogue: rt-con-hitchin-map. -/
structure HiggsCoefficient.ChevalleyQuotient where
  /-- The quotient `A//𝒢`. -/
  quot : Over X
  [scalarAction : ModObj (affineLineOver X) quot]
  /-- The Chevalley map `χ`. -/
  map : A.tot ⟶ quot
  [isModHom_map : IsModHom (affineLineOver X) map]
  /-- `χ` is a categorical quotient of `A` by the action of `𝒢`. -/
  isCategoricalQuotient : IsCategoricalQuotient (ModObj.smul (M := 𝒢) (X := A.tot)) map

attribute [instance] HiggsCoefficient.ChevalleyQuotient.scalarAction
  HiggsCoefficient.ChevalleyQuotient.isModHom_map

/-- The Hitchin base `Hitch(X) = Γ(X, A//𝒢)` (`⊕_i H⁰(X, ω^{⊗(d_i+1)})`) as a functor on `Sch/S`:
a `T`-point is a section `X ×_S T → A//𝒢` over `X`; functoriality is pull-back. An alias: it is
`hitchinBase p Q.quot` of `Canon.AlgebraicGeometry.Hitchin.Base` at `𝔠_D = A//𝒢`.
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
Catalogue: rt-con-hitchin-map. -/
abbrev chevalleyHitchinBase (Q : A.ChevalleyQuotient) : (Over S)ᵒᵖ ⥤ Type u :=
  hitchinBase p Q.quot

variable {p} in
/-- The Hitchin section `h(P, θ) ∈ Hitch(X)(T)`: `χ ∘ θ : P → A//𝒢` descended along the fppf
projection `π : P → X ×_S T`, so `h(P, θ) ∘ π = χ ∘ θ` (fibrewise `(P_1(θ), …, P_ℓ(θ))`).
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
Catalogue: rt-con-hitchin-map. -/
def HiggsStack.hitchin (Q : A.ChevalleyQuotient) (a : HiggsStack p A) :
    (Over.pullback p).obj a.toBun.base ⟶ Q.quot :=
  haveI := a.toBun.torsor.flat; haveI := a.toBun.torsor.surjective
  haveI := a.toBun.torsor.locallyOfFinitePresentation; haveI := a.toBun.torsor.isIso_act
  have hθ : ModObj.smul (M := 𝒢) (X := a.toBun.torsor.tot) ≫ a.sec =
      𝒢 ◁ a.sec ≫ ModObj.smul (M := 𝒢) (X := A.tot) := IsModHom.smul_hom
  have hinv : ModObj.smul (M := 𝒢) (X := a.toBun.torsor.tot) ≫ a.sec ≫ Q.map =
      snd 𝒢 _ ≫ a.sec ≫ Q.map := by
    rw [reassoc_of% hθ, Q.isCategoricalQuotient.invariant, whiskerLeft_snd_assoc]
  have hdesc : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ a.toBun.torsor.tot.left),
      g₁ ≫ a.toBun.torsor.proj.left = g₂ ≫ a.toBun.torsor.proj.left →
      g₁ ≫ (a.sec ≫ Q.map).left = g₂ ≫ (a.sec ≫ Q.map).left := fun {Z} g₁ g₂ h => by
      have hw : g₁ ≫ a.toBun.torsor.tot.hom = g₂ ≫ a.toBun.torsor.tot.hom := by
        rw [← Over.w a.toBun.torsor.proj, reassoc_of% h]
      let k₁ : Over.mk (g₂ ≫ a.toBun.torsor.tot.hom) ⟶ a.toBun.torsor.tot := Over.homMk g₁ hw
      let k₂ : Over.mk (g₂ ≫ a.toBun.torsor.tot.hom) ⟶ a.toBun.torsor.tot := Over.homMk g₂ rfl
      have hk : k₁ ≫ a.toBun.torsor.proj = k₂ ≫ a.toBun.torsor.proj := Over.OverMorphism.ext h
      have e₁ : inv (pullback.lift _ _ a.toBun.torsor.smul_proj) ≫
          ModObj.smul (M := 𝒢) (X := a.toBun.torsor.tot) = pullback.fst _ _ := by
        rw [IsIso.inv_comp_eq, pullback.lift_fst]
      have e₂ : inv (pullback.lift _ _ a.toBun.torsor.smul_proj) ≫ snd 𝒢 a.toBun.torsor.tot =
          pullback.snd _ _ := by rw [IsIso.inv_comp_eq, pullback.lift_snd]
      have key : pullback.lift k₁ k₂ hk ≫ (inv (pullback.lift _ _ a.toBun.torsor.smul_proj) ≫
            ModObj.smul (M := 𝒢) (X := a.toBun.torsor.tot)) ≫ a.sec ≫ Q.map =
          pullback.lift k₁ k₂ hk ≫ (inv (pullback.lift _ _ a.toBun.torsor.smul_proj) ≫
            snd 𝒢 a.toBun.torsor.tot) ≫ a.sec ≫ Q.map := by
        simp only [Category.assoc, hinv]
      rw [e₁, e₂, pullback.lift_fst_assoc, pullback.lift_snd_assoc] at key
      exact congrArg CommaMorphism.left key
  Over.homMk (EffectiveEpi.desc a.toBun.torsor.proj.left (a.sec ≫ Q.map).left hdesc)
    (by rw [← cancel_epi a.toBun.torsor.proj.left, EffectiveEpi.fac_assoc, Over.comp_left,
      Category.assoc, Over.w Q.map, Over.w a.sec, Over.w a.toBun.torsor.proj])

/-- The Hitchin map `h : T*Bun_𝒢 → Hitch(X)`, `(P, θ) ↦ χ ∘ θ`, a morphism of stacks over `Sch/S`:
a functor to the Grothendieck construction of `Hitch(X)` (a pair over `T` ↦ its Hitchin section).
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
Catalogue: rt-con-hitchin-map. -/
def hitchinMap (Q : A.ChevalleyQuotient) :
    HiggsStack p A ⥤ (chevalleyHitchinBase p Q).Elementsᵒᵖ where
  obj a := op ((chevalleyHitchinBase p Q).elementsMk (op a.toBun.base) (a.hitchin Q))
  map {a b} f := Quiver.Hom.op (CategoryOfElements.homMk _ _ (Bun.Hom.base (Subtype.val f)).op
    (by
      have fac : ∀ c : HiggsStack p A, c.toBun.torsor.proj ≫ c.hitchin Q = c.sec ≫ Q.map :=
        fun c => by
          have := c.toBun.torsor.flat; have := c.toBun.torsor.surjective
          have := c.toBun.torsor.locallyOfFinitePresentation
          apply Over.OverMorphism.ext
          simp only [HiggsStack.hitchin, Over.comp_left, Over.homMk_left]
          generalize_proofs
          exact @EffectiveEpi.fac _ _ _ _ _ _ (by infer_instance) _ (by assumption)
      have := a.toBun.torsor.flat; have := a.toBun.torsor.surjective
      have := a.toBun.torsor.locallyOfFinitePresentation
      have e : a.toBun.torsor.proj ≫ (Over.pullback p).map (Bun.Hom.base (Subtype.val f)) ≫
          b.hitchin Q = a.toBun.torsor.proj ≫ a.hitchin Q := by
        rw [← reassoc_of% (Bun.Hom.isPullback (Subtype.val f)).w, fac b,
          reassoc_of% (Subtype.property f), fac a]
      change (Over.pullback p).map (Bun.Hom.base (Subtype.val f)) ≫ b.hitchin Q = a.hitchin Q
      apply Over.OverMorphism.ext
      rw [← cancel_epi a.toBun.torsor.proj.left]
      exact congrArg CommaMorphism.left e))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre `h⁻¹(b)` of the Hitchin fibration `T*Bun_𝒢 → Hitch(X)` over `b ∈ Hitch(X)(T)`: the
stack `T ×_{Hitch(X)} T*Bun_𝒢` of Higgs pairs over `T' → T` with Hitchin section `b|_{T'}`.
See more: beilinson-drinfeld-hitchin, §2.2.3.
See more: ben-zvi-nadler-betti, §1.2-1.3, unnumbered (Hitch).
See more: ben-zvi-nadler-betti, §4.2, unnumbered.
See more: frenkel-lectures-langlands-cft, p. 71, prose (Hitchin fibration discussion).
See more: beilinson-drinfeld-hitchin, §0.1.
See more: gaitsgory-seminar-notes-2009, §2.7, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.6, unnumbered.
See more: frenkel-lectures-langlands-cft, §9.5, p. 111, prose.
Catalogue: rt-con-hitchin-fibration. -/
abbrev hitchinFiber (Q : A.ChevalleyQuotient) {T : Over S}
    (b : (Over.pullback p).obj T ⟶ Q.quot) :=
  CostructuredArrow (hitchinMap p Q) (op ((chevalleyHitchinBase p Q).elementsMk (op T) b))

/-- The shear map `∐_W E → E ×_B E`, `(w, x) ↦ (w · x, x)`, of a `W`-scheme `E` over `B`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-hitchin-integrable-system. -/
def shearMap {B : Scheme.{u}} {W : Type*} [Group W] [Finite W] (E : Action (Over B) W) :
    ∐ (fun _ : W => E.V.left) ⟶ pullback E.V.hom E.V.hom :=
  Sigma.desc fun w => pullback.lift (E.ρ w).left (𝟙 _) (by rw [Over.w (E.ρ w), Category.id_comp])

/-- A `W`-scheme `E → B` (`W` finite) is an fppf `W`-torsor: `E → B` is surjective, flat and locally
of finite presentation, and the shear map `∐_W E → E ×_B E` is an isomorphism (so `E` is
fppf-locally on `B` isomorphic to `∐_W B`; a torsor under a finite constant group is then finite
étale). For `W` trivial, `E → B` is an isomorphism.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-hitchin-integrable-system. -/
structure IsFiniteGroupTorsor {B : Scheme.{u}} {W : Type*} [Group W] [Finite W]
    (E : Action (Over B) W) : Prop where
  surjective : Surjective E.V.hom
  flat : Flat E.V.hom
  locallyOfFinitePresentation : LocallyOfFinitePresentation E.V.hom
  isIso_shearMap : IsIso (shearMap E)

variable {p} in
/-- A section `n` of `𝒢` over `U` acts on the subscheme `i : 𝔱 ↪ A` as the endomorphism `w` of `𝔱`:
`n · i(x) = i(w x)`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-hitchin-integrable-system. -/
def HiggsCoefficient.ActsAs {U 𝔱 : Over X} (i : 𝔱 ⟶ A.tot) (n : U ⟶ 𝒢) (w : 𝔱 ⟶ 𝔱) : Prop :=
  (n ⊗ₘ i) ≫ ModObj.smul (M := 𝒢) (X := A.tot) = snd U 𝔱 ≫ w ≫ i

variable {p} in
/-- Donagi–Pantev's presentation of `A//𝒢` as `(ω ⊗ 𝔱)/W`, for a maximal torus `𝒯` of the reductive
group `𝒢` and its Weyl group `W`. The Cartan part `ω ⊗ 𝔱` of `A` is the subscheme of the points that
`𝒯` fixes, and `W = N(𝒯)/𝒯` acts on it through the normalizer. The quotient `A//𝒢` of `A` is the
categorical quotient of `ω ⊗ 𝔱` by `W` too (Chevalley restriction), and `ω ⊗ 𝔱` is a `W`-torsor over
a dense open `U ⊆ A//𝒢` (the regular semisimple locus).
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-hitchin-integrable-system. -/
structure HiggsCoefficient.ChevalleyQuotient.CameralPresentation (Q : A.ChevalleyQuotient)
    (W : Type*) [Group W] [Finite W] where
  /-- The maximal torus `𝒯`. -/
  torus : GroupScheme.ClosedSubgroup 𝒢
  [isCommMonObj_torus : IsCommMonObj torus.X]
  isTorus : GroupScheme.IsTorus ⟨torus.X⟩
  /-- `𝒯` is its own centralizer, so it is a maximal torus. -/
  mem_torus_of_centralizer {U : Over X} (g : U ⟶ 𝒢) :
    g ∈ (GroupScheme.centralizer torus.incl).obj (op U) → g ∈ torus.points U
  /-- The `W`-scheme `ω ⊗ 𝔱 → A//𝒢`. -/
  cover : Action (Over Q.quot.left) W
  /-- `ω ⊗ 𝔱 ↪ ω ⊗ 𝔤^∨`. -/
  incl : (Over.map Q.quot.hom).obj cover.V ⟶ A.tot
  [isClosedImmersion_incl : IsClosedImmersion incl.left]
  incl_map : incl.left ≫ Q.map.left = cover.V.hom
  /-- `ω ⊗ 𝔱` consists of the points of `A` fixed by `𝒯`. -/
  exists_incl_iff {Z : Over X} (f : Z ⟶ A.tot) : (∃ g, g ≫ incl = f) ↔
    (torus.incl ⊗ₘ f) ≫ ModObj.smul (M := 𝒢) (X := A.tot) = snd _ _ ≫ f
  /-- An element of `W` acts, fppf-locally on `X`, as an element of the normalizer of `𝒯`. -/
  exists_normalizer (w : W) : ∃ (U : Over X) (n : U ⟶ 𝒢), Flat U.hom ∧ Surjective U.hom ∧
    LocallyOfFinitePresentation U.hom ∧ n ∈ (GroupScheme.normalizer torus.incl).obj (op U) ∧
      HiggsCoefficient.ActsAs incl n ((Over.map Q.quot.hom).map (cover.ρ w))
  /-- An element of the normalizer of `𝒯` acts, locally, as an element of `W`. -/
  exists_actsAs {U : Over X} (n : U ⟶ 𝒢)
    (hn : n ∈ (GroupScheme.normalizer torus.incl).obj (op U)) (u : U.left) :
    ∃ (V : U.left.Opens) (w : W), u ∈ V ∧
      HiggsCoefficient.ActsAs incl (Over.homMk V.ι ≫ n : Over.mk (V.ι ≫ U.hom) ⟶ 𝒢)
        ((Over.map Q.quot.hom).map (cover.ρ w))
  /-- An element of the normalizer of `𝒯` that acts trivially lies in `𝒯`. -/
  mem_torus_of_actsAs {U : Over X} (n : U ⟶ 𝒢)
    (hn : n ∈ (GroupScheme.normalizer torus.incl).obj (op U)) :
    HiggsCoefficient.ActsAs incl n (𝟙 _) → n ∈ torus.points U
  isQuotient : ∀ {Z : Scheme.{u}} (f : cover.V.left ⟶ Z), (∀ w, Over.Hom.left (cover.ρ w) ≫ f = f) →
    ∃! g : Q.quot.left ⟶ Z, cover.V.hom ≫ g = f
  /-- The generic (regular semisimple) locus `U ⊆ A//𝒢`. -/
  generic : Q.quot.left.Opens
  dense_generic : Dense (generic : Set Q.quot.left)
  /-- Over `U`, `ω ⊗ 𝔱` is a `W`-torsor. -/
  isFiniteGroupTorsor_generic :
    IsFiniteGroupTorsor (((Over.pullback generic.ι).mapAction W).obj cover)

attribute [instance] HiggsCoefficient.ChevalleyQuotient.CameralPresentation.isClosedImmersion_incl

variable {p} in
/-- Hitchin's integrable system `h : Higgs → B`, `B = H⁰(C, (K ⊗ 𝔱)/W)`, as cameral covers: the
`K`-valued cameral cover of `(P, θ)`, the pull-back of `ω ⊗ 𝔱 → A//𝒢` along the Hitchin section.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-hitchin-integrable-system. -/
def HiggsStack.cameralCover {Q : A.ChevalleyQuotient} {W : Type*} [Group W] [Finite W]
    (D : Q.CameralPresentation W) (a : HiggsStack p A) :
    Action (Over ((Over.pullback p).obj a.toBun.base).left) W :=
  ((Over.pullback (a.hitchin Q).left).mapAction W).obj D.cover

variable {p} (A) in
/-- The group `Γ(X ×_S T, 𝔤_P ⊗ ω)` of a torsor `P`: the `𝒢`-equivariant maps `θ : P → A`, the
kernel of `θ ↦ θ ∘ act_P - act_A ∘ (𝒢 × θ)`; the fibre of `Hitch_𝒢` at `P`.
See more: arinkin-gaitsgory-singular-support, §10.5.4.
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
def Scheme.Torsor.twistedSections {Y : Over X} (P : Scheme.Torsor 𝒢 Y) :
    AddSubgroup (P.tot ⟶ A.tot) :=
  (AddMonoidHom.mk' (fun θ => ModObj.smul (M := 𝒢) (X := P.tot) ≫ θ)
      (fun θ θ' => AddMonObj.comp_add _ _ _) -
    AddMonoidHom.mk' (fun θ => 𝒢 ◁ θ ≫ ModObj.smul (M := 𝒢) (X := A.tot)) fun θ θ' => by
      change 𝒢 ◁ (lift θ θ' ≫ σ[A.tot]) ≫ ModObj.smul (M := 𝒢) (X := A.tot) =
        lift (𝒢 ◁ θ ≫ ModObj.smul (M := 𝒢) (X := A.tot))
          (𝒢 ◁ θ' ≫ ModObj.smul (M := 𝒢) (X := A.tot)) ≫ σ[A.tot]
      rw [MonoidalCategory.whiskerLeft_comp_assoc, A.smul_add, ← Category.assoc, comp_lift,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        lift_fst, lift_snd]).ker

variable (A) in
/-- `Hitch_𝒢 → Bun_𝒢` (classical truncation): the group over `Bun_𝒢` whose lifts of `P` over `T` are
`Γ(X ×_S T, 𝔤_P ⊗ ω)`, as a presheaf of abelian groups on `Bun_𝒢` (pull-back of sections).
See more: arinkin-gaitsgory-singular-support, §10.5.4.
Catalogue: rt-con-hitchin-fibers-hitchin-bundle-group-scheme. -/
def Bun.hitchinGroup : (Bun p 𝒢)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj a := AddCommGrpCat.of (a.unop.torsor.twistedSections A)
  map {a b} f := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun θ => ⟨Bun.Hom.tot f.unop ≫ θ.1, by
      have hθ := θ.2
      simp only [Scheme.Torsor.twistedSections, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply,
        sub_eq_zero, AddMonoidHom.mk'_apply] at hθ ⊢
      have ht : ModObj.smul (M := 𝒢) (X := b.unop.torsor.tot) ≫ Bun.Hom.tot f.unop =
          𝒢 ◁ Bun.Hom.tot f.unop ≫ ModObj.smul (M := 𝒢) (X := a.unop.torsor.tot) :=
        IsModHom.smul_hom
      rw [reassoc_of% ht, hθ, MonoidalCategory.whiskerLeft_comp_assoc]⟩)
    fun θ θ' => Subtype.ext (AddMonObj.comp_add _ _ _))
  map_id _ := by ext θ; exact congrArg Over.Hom.left (Category.id_comp _)
  map_comp _ _ := by ext θ; exact congrArg Over.Hom.left (Category.assoc _ _ _)

end AlgebraicGeometry
