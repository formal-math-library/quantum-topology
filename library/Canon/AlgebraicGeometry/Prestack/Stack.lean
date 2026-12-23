import Canon.AlgebraicGeometry.Prestack.Truncation
import Canon.AlgebraicGeometry.Prestack.Descent
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify

universe w v u

open CategoryTheory Opposite Limits TopologicalSpace Topology
open scoped TensorProduct

namespace AlgebraicGeometry

/-- A `k`-space (or space) over a field `k`: an fpqc sheaf of sets on `k`-schemes, with
`Z(S) = Maps(S, Z)` for a `k`-scheme `S` and `Z(R) := Z(Spec R)` for a `k`-algebra `R`.
See more: Drinfeld–Gaitsgory, On a theorem of Braden, §1.1.1, unnumbered.
Catalogue: rt-def-fpqc-sheaf-sets. -/
abbrev KSpace (k : Type u) [Field k] : Type _ :=
  Sheaf (Scheme.fpqcTopology.over (Spec (CommRingCat.of k))) (Type w)

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- The flat maps of affine schemes, with no condition on the classical truncation.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §0.3.1, unnumbered.
Catalogue: rt-def-stack. -/
def flat : MorphismProperty M.AffineScheme := M.flatWithClassical ⊤

/-- `{f i : S i → S}` is a `P`-covering: finitely many maps in `P` whose classical
truncations `Spec H⁰(S i) → Spec H⁰(S)` are jointly surjective.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §0.3.1, unnumbered.
Catalogue: rt-def-stack. -/
def IsCovering (P : MorphismProperty M.AffineScheme) {S : M.AffineScheme} {ι : Type u}
    {Si : ι → M.AffineScheme} (f : ∀ i, Si i ⟶ S) : Prop :=
  Finite ι ∧ (∀ i, P (f i)) ∧ ∀ x : Spec (M.H0.obj S.unop).right,
    ∃ i, x ∈ Set.range (Spec.map (M.H0.map (f i).unop).right).base

/-- A prestack `Y` is a stack for the topology of `P`-coverings (`P` = `M.flat`, `M.ppf`,
`M.etale`, `M.zariski`): it satisfies descent for every `P`-covering family. Set-valued
(0-truncated) prestacks only: the source's prestacks are space-valued, with descent
`Y(S) ≃ Tot(Y(S'•/S))`, which needs homotopy limits. The ground field is any field: the source's characteristic `0` is dropped.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §2.3.1, unnumbered.
Catalogue: rt-def-stack. -/
def IsStackFor (P : MorphismProperty M.AffineScheme) (Y : M.Alg ⥤ Type u) : Prop :=
  ∀ (S : M.AffineScheme) (ι : Type u) (Si : ι → M.AffineScheme) (f : ∀ i, Si i ⟶ S),
    M.IsCovering P f → Presieve.IsSheafFor (unopUnop M.Alg ⋙ Y) (Presieve.ofArrows Si f)

/-- `Stk ⊂ PreStk`, the full subcategory of stacks for the topology of `P`-coverings, `P` one of
`M.flat`, `M.ppf`, `M.smooth`, `M.etale`, `M.zariski`. Set-valued stacks only (the source's
stacks are space-valued); the ground field is any field (the source's characteristic `0` is
dropped).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §§2.3.1–2.3.2.
Catalogue: rt-def-stack. -/
abbrev Stk (P : MorphismProperty M.AffineScheme) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (M.IsStackFor P)

/-- The sheafification `L : PreStk → Stk → PreStk`: the left adjoint of `Stk ↪ PreStk` (GR
Prop. 2.3.4, assumed here as `Reflective`) followed by the inclusion. This is the 0-truncated
(set-valued) sheafification: the source's `L` acts on space-valued prestacks.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §2.3.4.
Catalogue: rt-def-sheafification-functor. -/
def sheafify (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackFor P))] : (M.Alg ⥤ Type u) ⥤ (M.Alg ⥤ Type u) :=
  reflector (ObjectProperty.ι (M.IsStackFor P)) ⋙ ObjectProperty.ι (M.IsStackFor P)

/-- `Y ∈ ≤nStk`: an `n`-coconnective prestack satisfying descent for the `P`-coverings in
`≤nSch^aff` (families `S i → S` of `n`-coconnective affines that are `P`-coverings in `Sch^aff`).
Set-valued prestacks only: the source's `≤nPreStk` is space-valued, with descent
`Y(S) ≃ Tot(Y(S'•/S))` for single étale covers `S' → S`. Coverings here are finite families; not
claimed: that finite-family descent is single-cover descent with `Y(∅) = pt` and finite products.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §2.5.1, unnumbered.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
def IsStackForCoconnective (n : ℕ) (P : MorphismProperty M.AffineScheme)
    (Y : M.CoconnectivePrestack n) : Prop :=
  ∀ (S : (M.Coconn n)ᵒᵖ) (ι : Type u) (Si : ι → (M.Coconn n)ᵒᵖ) (f : ∀ i, Si i ⟶ S),
    M.IsCovering P (fun i => (M.ι n).op.map (f i)) →
      Presieve.IsSheafFor (unopUnop (M.Coconn n) ⋙ Y) (Presieve.ofArrows Si f)

/-- `≤nL : ≤nPreStk → ≤nStk → ≤nPreStk`: the localization onto `≤nStk` (assumed to exist, as
`Reflective`) followed by the inclusion: the 0-truncated (set-valued) case of the source's `≤nL`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §2.5.1, unnumbered.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
def sheafifyCoconnective (n : ℕ) (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackForCoconnective n P))] :
    M.CoconnectivePrestack n ⥤ M.CoconnectivePrestack n :=
  reflector (ObjectProperty.ι (M.IsStackForCoconnective n P)) ⋙
    ObjectProperty.ι (M.IsStackForCoconnective n P)

/-- A derived stack: a functor on connective commutative `k`-algebras that is a sheaf for the
étale topology, `X(A) ≃ lim X(B^{⊗_A •+1})` for étale covers `A → B` (here set-valued): a
0-truncated (set-valued) derived stack over a field; the source's functors take values in spaces.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.3, unnumbered (p. 14, prose).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.1.1, unnumbered.
Catalogue: rt-def-derived-stack. -/
abbrev IsDerivedStack (X : M.Alg ⥤ Type u) : Prop := M.IsStackFor M.etale X

end ConnectiveCommAlgebraModel

/-- The (Zariski) tangent space at `x` of `X` relative to `f : X ⟶ Y`: the `κ(x)`-dual of the
fibre `κ(x) ⊗ Ω_{O_{X,x}/O_{Y,f x}}` of the cotangent sheaf; `T_x X` for `Y = Spec k`. An
`abbrev`, so that it carries the `κ(x)`-vector-space structure of `Module.Dual`. Schemes only:
the source's `Z` is an algebraic space, which Mathlib does not have.
See more: Drinfeld–Gaitsgory, On a theorem of Braden, footnote 11, p. 12.
Catalogue: rt-def-tangent-space-algebraic-space-point. -/
noncomputable abbrev Scheme.Hom.TangentSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Type u :=
  letI := (f.stalkMap x).hom.toAlgebra
  Module.Dual (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (IsLocalRing.ResidueField (X.presheaf.stalk x) ⊗[X.presheaf.stalk x]
      KaehlerDifferential (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))

/-- `g : Y₁ → Y₂`, functors on `S`-schemes, is a local isomorphism: it induces an isomorphism of
étale sheafifications, i.e. it is locally injective and locally surjective in the étale topology.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 60, prose.
Catalogue: rt-def-local-isomorphism-functors. -/
def IsEtaleLocalIsomorphism {S : Scheme.{u}} {Y₁ Y₂ : (Over S)ᵒᵖ ⥤ Type v} (g : Y₁ ⟶ Y₂) :
    Prop :=
  Presheaf.IsLocallyInjective (Scheme.etaleTopology.over S) g ∧
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) g

/-- `Y` universally corepresents `F` via `φ`: for every `V → Y`, `V` corepresents the fibre
product `V ×_Y F` via its projection `p` to `V`, i.e. every map `V ×_Y F → Z` to an `S`-scheme is
`g ∘ p` for a unique `g : V → Z` (`CategoryTheory.Corepresents`, rt-def-corepresents-functor).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 60, prose.
Catalogue: rt-def-universally-corepresents-functor. -/
def UniversallyCorepresents {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {Y : Over S}
    (φ : F ⟶ yoneda.obj Y) : Prop :=
  ∀ (V : Over S) (h : V ⟶ Y) (Z : Over S),
    Function.Bijective fun g : V ⟶ Z => pullback.snd φ (yoneda.map h) ≫ yoneda.map g

/-- The category of locally constant sheaves of `R`-modules on `Z` whose stalks are all
free of rank `n` (`≅ R^n`; over the zero ring every sheaf qualifies).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
abbrev FreeLocalSystem (R : CommRingCat.{u}) (n : ℕ) (Z : TopCat.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : Z.Sheaf (ModuleCat.{u} R) =>
    F.IsLocallyConstant ∧ ∀ z, Nonempty (F.presheaf.stalk z ≃ₗ[R] (Fin n → R))

end AlgebraicGeometry

namespace TopCat.Sheaf

variable {R R' R'' : CommRingCat.{u}}

/-- Extension of scalars `F ↦ R' ⊗_R F` of sheaves of modules along `φ : R ⟶ R'`
(sectionwise `ModuleCat.extendScalars`, then sheafification).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable abbrev extendScalars (φ : R ⟶ R') (Z : TopCat.{u}) :
    Z.Sheaf (ModuleCat.{u} R) ⥤ Z.Sheaf (ModuleCat.{u} R') :=
  Sheaf.composeAndSheafify _ (ModuleCat.extendScalars φ.hom)

/-- Extension of scalars is left adjoint to (sectionwise) restriction of scalars.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def extendScalarsAdj (φ : R ⟶ R') (Z : TopCat.{u}) :
    extendScalars φ Z ⊣ sheafCompose _ (ModuleCat.restrictScalars φ.hom) :=
  Sheaf.adjunction _ (ModuleCat.extendRestrictScalarsAdj φ.hom)

/-- A natural isomorphism of functors of modules induces one of `sheafCompose`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def sheafComposeIso {Z : TopCat.{u}} {A B : CommRingCat.{u}}
    {F G : ModuleCat.{u} A ⥤ ModuleCat.{u} B} [(Opens.grothendieckTopology Z).HasSheafCompose F]
    [(Opens.grothendieckTopology Z).HasSheafCompose G] (e : F ≅ G) :
    sheafCompose (Opens.grothendieckTopology Z) F ≅ sheafCompose _ G where
  hom := sheafCompose_map _ e.hom
  inv := sheafCompose_map _ e.inv
  hom_inv_id := by rw [← sheafCompose_comp, e.hom_inv_id, sheafCompose_id]
  inv_hom_id := by rw [← sheafCompose_comp, e.inv_hom_id, sheafCompose_id]

/-- Extension of scalars along the identity does nothing (uniqueness of adjoints).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def extendScalarsIdIso (Z : TopCat.{u}) :
    extendScalars (𝟙 R) Z ≅ 𝟭 _ :=
  (extendScalarsAdj (𝟙 R) Z).leftAdjointUniq
    ((Adjunction.id).ofNatIsoRight ((Iso.refl _ : 𝟭 _ ≅ sheafCompose _ (𝟭 _)) ≪≫
      (sheafComposeIso (ModuleCat.restrictScalarsId' (𝟙 R : R ⟶ R).hom rfl)).symm))

/-- Extension of scalars along `φ ≫ ψ` is extension along `φ`, then along `ψ`
(uniqueness of adjoints).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def extendScalarsCompIso (φ : R ⟶ R') (ψ : R' ⟶ R'') (Z : TopCat.{u}) :
    extendScalars (φ ≫ ψ) Z ≅ extendScalars φ Z ⋙ extendScalars ψ Z :=
  (extendScalarsAdj (φ ≫ ψ) Z).leftAdjointUniq
    (((extendScalarsAdj φ Z).comp (extendScalarsAdj ψ Z)).ofNatIsoRight
      ((Iso.refl _ : sheafCompose _ _ ⋙ sheafCompose _ _ ≅ sheafCompose _ (_ ⋙ _)) ≪≫
        (sheafComposeIso (ModuleCat.restrictScalarsComp' φ.hom ψ.hom (φ ≫ ψ).hom rfl)).symm))

/-- Extension of scalars of a constant sheaf is constant (both sides are left adjoint to
the global sections followed by restriction of scalars).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def constantSheafCompExtendScalarsIso (φ : R ⟶ R') (Z : TopCat.{u}) :
    constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} R) ⋙ extendScalars φ Z ≅
      ModuleCat.extendScalars φ.hom ⋙ constantSheaf _ _ :=
  ((constantSheafAdj _ _ isTerminalTop).comp (extendScalarsAdj φ Z)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (constantSheafAdj _ _ isTerminalTop))

/-- The stalk of `R' ⊗_R F` at `z` is `R' ⊗_R F_z` (stalks are unchanged by
sheafification, and extension of scalars commutes with colimits).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def stalkExtendScalarsIso (φ : R ⟶ R') {Z : TopCat.{u}}
    (F : Z.Sheaf (ModuleCat.{u} R)) (z : Z) :
    ((extendScalars φ Z).obj F).presheaf.stalk z ≅
      (ModuleCat.extendScalars φ.hom).obj (F.presheaf.stalk z) :=
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z (ModuleCat.{u} R')
    (F.obj ⋙ ModuleCat.extendScalars φ.hom)
  (asIso ((TopCat.Presheaf.stalkFunctor _ z).map (toSheafify (Opens.grothendieckTopology Z)
    (F.obj ⋙ ModuleCat.extendScalars φ.hom)))).symm ≪≫
    (preservesColimitIso (ModuleCat.extendScalars φ.hom)
      ((OpenNhds.inclusion z).op ⋙ F.presheaf)).symm

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

variable {C : Type*} [Category.{u} C]

/-- Restricting along `e₂` and then along `e₁` is restricting along `e₁ ≫ e₂`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def sheafPullbackCompIso {A B D : TopCat.{u}} {e₁ : A ⟶ B} {e₂ : B ⟶ D}
    {e₃ : A ⟶ D} (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) (h₃ : IsOpenEmbedding e₃)
    (he : e₁ ≫ e₂ = e₃) :
    h₂.sheafPullback C ⋙ h₁.sheafPullback C ≅ h₃.sheafPullback C :=
  haveI := h₁.functor_isContinuous
  haveI := h₂.functor_isContinuous
  haveI := h₃.functor_isContinuous
  Functor.sheafPushforwardContinuousComp' (NatIso.ofComponents (fun U => eqToIso (Opens.ext (by
    change e₂ '' (e₁ '' (U : Set A)) = e₃ '' U
    rw [Set.image_image, ← he]; rfl))) (fun _ => Subsingleton.elim _ _)) _ _ _ _

/-- Restricting along the identity does nothing.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def sheafPullbackIdIso {A : TopCat.{u}} {e : A ⟶ A} (h : IsOpenEmbedding e)
    (he : e = 𝟙 A) : h.sheafPullback C ≅ 𝟭 _ :=
  haveI := h.functor_isContinuous
  Functor.sheafPushforwardContinuousId' (NatIso.ofComponents (fun U => eqToIso (Opens.ext (by
    change e '' (U : Set A) = U
    rw [he]; exact Set.image_id _))) (fun _ => Subsingleton.elim _ _)) _ _

variable (C) in
/-- The restriction of a constant sheaf along an open embedding is constant. Both sides
are left adjoint to the sections over `Z'` (restriction is left adjoint to `e_*`, and
`Γ(Z, e_* G) = Γ(Z', G)`).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def constantSheafCompSheafPullbackIso {Z Z' : TopCat.{u}} {e : Z' ⟶ Z}
    (he : IsOpenEmbedding e) [HasWeakSheafify (Opens.grothendieckTopology Z) C]
    [HasWeakSheafify (Opens.grothendieckTopology Z') C] :
    constantSheaf (Opens.grothendieckTopology Z) C ⋙ he.sheafPullback C ≅
      constantSheaf (Opens.grothendieckTopology Z') C :=
  haveI := he.functor_isContinuous
  (((constantSheafAdj _ C isTerminalTop).comp
    (Adjunction.sheafPushforwardContinuous (E := C) he.isOpenMap.adjunction _ _)).ofNatIsoRight
      (Iso.refl _)).leftAdjointUniq (constantSheafAdj _ C isTerminalTop)

/-- The stalk of `F|_{Z'}` at `z` is the stalk of `F` at `e z`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def stalkSheafPullbackIso [HasColimits C] {Z Z' : TopCat.{u}} {e : Z' ⟶ Z}
    (he : IsOpenEmbedding e) (F : Z.Sheaf C) (z : Z') :
    ((he.sheafPullback C).obj F).presheaf.stalk z ≅ F.presheaf.stalk (e z) :=
  AlgebraicGeometry.PresheafedSpace.restrictStalkIso ⟨Z, F.presheaf⟩ he z

/-- Extension of scalars commutes with restriction along an open embedding (both
composites are left adjoint to restriction of scalars followed by pushforward).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def sheafPullbackCompExtendScalarsIso {R R' : CommRingCat.{u}} (φ : R ⟶ R')
    {Z Z' : TopCat.{u}} {e : Z' ⟶ Z} (he : IsOpenEmbedding e) :
    he.sheafPullback (ModuleCat.{u} R) ⋙ TopCat.Sheaf.extendScalars φ Z' ≅
      TopCat.Sheaf.extendScalars φ Z ⋙ he.sheafPullback _ :=
  haveI := he.functor_isContinuous
  ((Adjunction.sheafPushforwardContinuous (E := ModuleCat.{u} R) he.isOpenMap.adjunction _ _).comp
    (TopCat.Sheaf.extendScalarsAdj φ Z')).leftAdjointUniq
    ((TopCat.Sheaf.extendScalarsAdj φ Z).comp
      (Adjunction.sheafPushforwardContinuous (E := ModuleCat.{u} R') he.isOpenMap.adjunction _ _))

end Topology.IsOpenEmbedding

namespace AlgebraicGeometry

/-- Restriction `E ↦ E|_{Z'}` of free local systems of rank `n` along an open embedding
`Z' → Z` (local constancy and the stalks are preserved).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def FreeLocalSystem.restrict (R : CommRingCat.{u}) (n : ℕ) {Z Z' : TopCat.{u}}
    {e : Z' ⟶ Z} (he : IsOpenEmbedding e) : FreeLocalSystem R n Z ⥤ FreeLocalSystem R n Z' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ he.sheafPullback _) fun F => by
    have hconst : ∀ {A B : TopCat.{u}} {j : B ⟶ A} (hj : IsOpenEmbedding j)
        {G : A.Sheaf (ModuleCat.{u} R)}, G.IsConstant (Opens.grothendieckTopology A) →
          ((hj.sheafPullback _).obj G).IsConstant (Opens.grothendieckTopology B) := by
      intro A B j hj G hG
      obtain ⟨X, ⟨i⟩⟩ := hG.mem_essImage
      exact ⟨X, ⟨(hj.constantSheafCompSheafPullbackIso _).symm.app X ≪≫
        (hj.sheafPullback _).mapIso i⟩⟩
    have hloc : ((he.sheafPullback _).obj F.obj).IsLocallyConstant := by
      intro z
      obtain ⟨W, hzW, hW⟩ := F.2.1 (e z)
      let W' : Opens Z' := (Opens.map e).obj W
      let j : TopCat.of W' ⟶ TopCat.of W := TopCat.ofHom ⟨fun x => ⟨e x.1, x.2⟩, by fun_prop⟩
      let ιW : TopCat.of W ⟶ Z := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let ιW' : TopCat.of W' ⟶ Z' := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      have hιW : IsOpenEmbedding ιW := W.isOpenEmbedding'
      have hιW' : IsOpenEmbedding ιW' := W'.isOpenEmbedding'
      have hcomm : ιW' ≫ e = j ≫ ιW := rfl
      have h₁ : IsOpenEmbedding (j ≫ ιW) := hcomm ▸ he.comp hιW'
      have hj : IsOpenEmbedding j := (IsOpenEmbedding.of_comp_iff _ hιW).1 h₁
      refine ⟨W', hzW, ?_⟩
      have hc : ((hιW.sheafPullback _ ⋙ hj.sheafPullback _).obj F.obj).IsConstant
          (Opens.grothendieckTopology W') := hconst hj hW
      exact Sheaf.isConstant_congr _ ((hj.sheafPullbackCompIso hιW h₁ rfl).app F.obj ≪≫
        (hιW'.sheafPullbackCompIso he h₁ hcomm).symm.app F.obj)
    exact ⟨hloc, fun z =>
      let ⟨l⟩ := F.2.2 (e z)
      ⟨(he.stalkSheafPullbackIso F.obj z).toLinearEquiv.trans l⟩⟩

/-- Base change `E ↦ R' ⊗_R E` of free local systems of rank `n` along `φ : R ⟶ R'`
(local constancy and the stalks `R' ⊗_R R^n ≅ R'^n` are preserved).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def FreeLocalSystem.extendScalars {R R' : CommRingCat.{u}} (φ : R ⟶ R') (n : ℕ)
    (Z : TopCat.{u}) : FreeLocalSystem R n Z ⥤ FreeLocalSystem R' n Z :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ TopCat.Sheaf.extendScalars φ Z) fun F => by
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain ⟨W, hzW, hW⟩ := F.2.1 z
      obtain ⟨A, ⟨i⟩⟩ := hW.mem_essImage
      exact ⟨W, hzW, ⟨_, ⟨
        (TopCat.Sheaf.constantSheafCompExtendScalarsIso φ (TopCat.of W)).symm.app A ≪≫
          (TopCat.Sheaf.extendScalars φ _).mapIso i ≪≫
          (W.isOpenEmbedding'.sheafPullbackCompExtendScalarsIso φ).app F.obj⟩⟩⟩
    · obtain ⟨l⟩ := F.2.2 z
      let _ := φ.hom.toAlgebra
      exact ⟨(TopCat.Sheaf.stalkExtendScalarsIso φ F.obj z ≪≫
        (ModuleCat.extendScalars φ.hom).mapIso l.toModuleIso).toLinearEquiv.trans
          (TensorProduct.piScalarRight R R' R' (Fin n))⟩

/-- The restriction `M⁰_B(X/S, n)(Y)(U) → M⁰_B(X/S, n)(Y)(U')` for `U' ⊆ U`, restricting
local systems along `f⁻¹(U') ⊆ f⁻¹(U)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def NaiveBettiModuli.map {X S : TopCat.{u}} (f : X ⟶ S) (n : ℕ) (Y : Scheme.{u})
    {U U' : Opens S} (i : U' ⟶ U) :
    Quotient (isIsomorphicSetoid (FreeLocalSystem (Y.presheaf.obj (op ⊤)) n
      ((Opens.toTopCat X).obj ((Opens.map f).obj U)))) →
    Quotient (isIsomorphicSetoid (FreeLocalSystem (Y.presheaf.obj (op ⊤)) n
      ((Opens.toTopCat X).obj ((Opens.map f).obj U')))) :=
  Quotient.map (FreeLocalSystem.restrict _ n (e := (Opens.toTopCat X).map ((Opens.map f).map i))
    (Opens.isOpenEmbedding_of_le ((Opens.map f).map i).le)).obj
    fun _ _ ⟨e⟩ => ⟨(FreeLocalSystem.restrict _ n _).mapIso e⟩

/-- `M⁰_B(X/S, n)(Y)`, the presheaf of sets on `S` sending `U` to the isomorphism classes of
locally constant sheaves of free `H⁰(Y, O_Y)`-modules of rank `n` on `f⁻¹(U)`, for `f : X → S`
(standing for `f^an`), with restriction along `f⁻¹(U') ⊆ f⁻¹(U)`. By our reading,
the source has sheaves of sets over S^an, with `Y` a `ℂ`-scheme. Wider than that reading: `Y` is
any scheme. Differs from that reading: this is only a presheaf on `Opens S`; the sheaf condition
is not claimed.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def NaiveBettiModuli.presheaf {X S : TopCat.{u}} (f : X ⟶ S) (n : ℕ)
    (Y : Scheme.{u}) : (Opens S)ᵒᵖ ⥤ Type (u + 1) where
  obj U := Quotient (isIsomorphicSetoid (FreeLocalSystem (Y.presheaf.obj (op ⊤)) n
    ((Opens.toTopCat X).obj ((Opens.map f).obj U.unop))))
  map i := TypeCat.ofHom (NaiveBettiModuli.map f n Y i.unop)
  map_id U := by
    ext q
    induction q using Quotient.inductionOn with | h F => ?_
    have h : IsOpenEmbedding ((Opens.toTopCat X).map ((Opens.map f).map (𝟙 U).unop)) :=
      Opens.isOpenEmbedding_of_le ((Opens.map f).map (𝟙 U).unop).le
    change Quotient.mk _ ((FreeLocalSystem.restrict _ n h).obj F) = Quotient.mk _ F
    refine Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      ((h.sheafPullbackIdIso ?_).app F.obj)⟩
    rw [unop_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp i j := by
    ext q
    induction q using Quotient.inductionOn with | h F => ?_
    have h₁ : IsOpenEmbedding ((Opens.toTopCat X).map ((Opens.map f).map j.unop)) :=
      Opens.isOpenEmbedding_of_le ((Opens.map f).map j.unop).le
    have h₂ : IsOpenEmbedding ((Opens.toTopCat X).map ((Opens.map f).map i.unop)) :=
      Opens.isOpenEmbedding_of_le ((Opens.map f).map i.unop).le
    have h₃ : IsOpenEmbedding ((Opens.toTopCat X).map ((Opens.map f).map (i ≫ j).unop)) :=
      Opens.isOpenEmbedding_of_le ((Opens.map f).map (i ≫ j).unop).le
    change Quotient.mk _ ((FreeLocalSystem.restrict _ n h₃).obj F) = Quotient.mk _
      ((FreeLocalSystem.restrict _ n h₁).obj ((FreeLocalSystem.restrict _ n h₂).obj F))
    refine Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      ((h₁.sheafPullbackCompIso h₂ h₃ ?_).app F.obj).symm⟩
    rw [unop_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- `M⁰_B(X/S, n)(Y)(U)`: the classes of sheaves of `H⁰(Y, O_Y)`-modules of rank `n` on
`f⁻¹(U)`, for `f : X → S` (standing for `f^an`); the value at `U` of the presheaf
`NaiveBettiModuli.presheaf f n Y`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
def NaiveBettiModuli {X S : TopCat.{u}} (f : X ⟶ S) (n : ℕ) (Y : Scheme.{u}) (U : Opens S) :
    Type (u + 1) :=
  (NaiveBettiModuli.presheaf f n Y).obj (op U)

/-- The base change `M⁰_B(X/S, n)(Y) → M⁰_B(X/S, n)(Y')` along `h : Y' ⟶ Y`, sending the
class of `E` to that of `Γ(Y', O) ⊗_{Γ(Y, O)} E`; natural in `U`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, Proposition 6.4, prose preceding the statement.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def NaiveBettiModuli.baseChange {X S : TopCat.{u}} (f : X ⟶ S) (n : ℕ)
    {Y Y' : Scheme.{u}} (h : Y' ⟶ Y) :
    NaiveBettiModuli.presheaf f n Y ⟶ NaiveBettiModuli.presheaf f n Y' where
  app U := TypeCat.ofHom (Quotient.map (FreeLocalSystem.extendScalars h.appTop n _).obj
    fun _ _ ⟨e⟩ => ⟨(FreeLocalSystem.extendScalars h.appTop n _).mapIso e⟩)
  naturality U U' i := by
    ext q
    induction q using Quotient.inductionOn with | h F => ?_
    have hi : IsOpenEmbedding ((Opens.toTopCat X).map ((Opens.map f).map i.unop)) :=
      Opens.isOpenEmbedding_of_le ((Opens.map f).map i.unop).le
    change Quotient.mk _ ((FreeLocalSystem.extendScalars _ n _).obj
        ((FreeLocalSystem.restrict _ n hi).obj F)) =
      Quotient.mk _ ((FreeLocalSystem.restrict _ n hi).obj
        ((FreeLocalSystem.extendScalars _ n _).obj F))
    exact Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      ((hi.sheafPullbackCompExtendScalarsIso h.appTop).app F.obj)⟩

/-- `M⁰_B(X/S, n)`, the functor from schemes to presheaves of sets on `S`. It sends `Y` to
`NaiveBettiModuli.presheaf f n Y`, that is `U ↦` a set of equivalence classes of rank-`n`
`H⁰(Y, O_Y)`-module data on `f⁻¹(U)`, where `f : X → S` stands for `f^an`. It sends `Y' ⟶ Y`
to base change along `H⁰(Y, O_Y) → H⁰(Y', O_{Y'})`.

The source has sheaves of sets over `S^an`, with `Y` a `ℂ`-scheme. This version is more
general: `Y` runs over all schemes. It also differs from the
source: the values are presheaves on `Opens S`, and the sheaf condition is not claimed.

See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
noncomputable def NaiveBettiModuli.functor {X S : TopCat.{u}} (f : X ⟶ S) (n : ℕ) :
    Scheme.{u}ᵒᵖ ⥤ (Opens S)ᵒᵖ ⥤ Type (u + 1) where
  obj Y := NaiveBettiModuli.presheaf f n Y.unop
  map h := NaiveBettiModuli.baseChange f n h.unop
  map_id Y := by
    ext U q
    induction q using Quotient.inductionOn with | h F => ?_
    change Quotient.mk _ ((FreeLocalSystem.extendScalars (𝟙 Y.unop : Y.unop ⟶ Y.unop).appTop
      n _).obj F) = Quotient.mk _ F
    rw [Scheme.Hom.id_appTop]
    exact Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      ((TopCat.Sheaf.extendScalarsIdIso _).app F.obj)⟩
  map_comp g h := by
    ext U q
    induction q using Quotient.inductionOn with | h F => ?_
    change Quotient.mk _ ((FreeLocalSystem.extendScalars (h.unop ≫ g.unop).appTop n _).obj F) =
      Quotient.mk _ ((FreeLocalSystem.extendScalars h.unop.appTop n _).obj
        ((FreeLocalSystem.extendScalars g.unop.appTop n _).obj F))
    rw [Scheme.Hom.comp_appTop]
    exact Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      ((TopCat.Sheaf.extendScalarsCompIso _ _ _).app F.obj)⟩

end AlgebraicGeometry
