import Canon.AlgebraicGeometry.FundamentalGroup.PartialFrobenius
import Canon.AlgebraicGeometry.Variety.RationalMapDomain
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Basis.Basic

universe u

open CategoryTheory Limits CartesianMonoidalCategory

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- The map `Frob_S × 1 : S × X ⟶ S × X`, the `p`-th power Frobenius on `S` times the identity.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
noncomputable def Scheme.frobeniusProdId (S : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0)
    (X : Scheme.{u}) : S ⨯ X ⟶ S ⨯ X :=
  prod.map (S.absoluteFrobenius p hS) (𝟙 X)

/-- `j = 1 × ι : S × N ⟶ S × X` commutes with `Frob_S × 1`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-level-structure-4. -/
theorem Scheme.frobeniusProdId_comm (S : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0)
    {X N : Scheme.{u}} (ι : N ⟶ X) :
    prod.map (𝟙 S) ι ≫ S.frobeniusProdId p hS X = S.frobeniusProdId p hS N ≫ prod.map (𝟙 S) ι := by
  simp only [Scheme.frobeniusProdId, prod.map_map, Category.id_comp, Category.comp_id]

/-- An open `U ⊆ Y` is fiberwise dense for `f : Y ⟶ S` if it is dense in every fiber `f⁻¹(s)`.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
def Scheme.Hom.IsFiberwiseDense {Y S : Scheme.{u}} (f : Y ⟶ S) (U : Y.Opens) : Prop :=
  ∀ s : S, Dense (((↑) : f ⁻¹' {s} → Y) ⁻¹' (U : Set Y))

namespace Scheme.Modules

variable {Y : Scheme.{u}}

/-- Two schematically dense opens meet in a schematically dense open.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
theorem _root_.ComplementaryLemmas.isSchematicallyDense_inf {U V : Y.Opens}
    (hU : Y.IsSchematicallyDense U) (hV : Y.IsSchematicallyDense V) :
    Y.IsSchematicallyDense (U ⊓ V) := fun W => by
  have h := (hU (V ⊓ W)).comp (hV W)
  refine Function.Injective.of_comp (f := Y.presheaf.map (homOfLE (inf_assoc U V W).ge).op) ?_
  simp only [← CommRingCat.hom_comp, ← RingHom.coe_comp, ← Functor.map_comp] at h ⊢
  exact h

/-- The map `Γ(M, V) ⟶ Γ(N, V)` that a morphism `f : M|_U ⟶ N|_U` gives on an open `V ≤ U`.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
noncomputable def _root_.ComplementaryLemmas.sectionMap {M N : Y.Modules} {U V : Y.Opens}
    (f : M.restrict U.ι ⟶ N.restrict U.ι) (h : V ≤ U) : Γ(M, V) ⟶ Γ(N, V) :=
  have e : U.ι ''ᵁ U.ι ⁻¹ᵁ V = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h]
  M.presheaf.map (eqToHom e).op ≫ f.app (U.ι ⁻¹ᵁ V) ≫ N.presheaf.map (eqToHom e.symm).op

/-- An isomorphism `M|_U ≅ N|_U` on a schematically dense open `U ⊆ Y`: a representative of a
meromorphic isomorphism `M ⇢ N`.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
structure _root_.ComplementaryLemmas.PartialIso (M N : Y.Modules) where
  /-- The open `U`. -/
  dom : Y.Opens
  isSchematicallyDense_dom : Y.IsSchematicallyDense dom
  /-- The isomorphism `M|_U ≅ N|_U`. -/
  iso : M.restrict dom.ι ≅ N.restrict dom.ι

/-- Two such isomorphisms represent the same meromorphic isomorphism when they agree on a
schematically dense open `W` of both domains, that is, on the sections over every open `V ≤ W`.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
instance _root_.ComplementaryLemmas.PartialIso.setoid (M N : Y.Modules) :
    Setoid (ComplementaryLemmas.PartialIso M N) where
  r f g := ∃ (W : Y.Opens) (_ : Y.IsSchematicallyDense W) (hf : W ≤ f.dom) (hg : W ≤ g.dom),
    ∀ (V : Y.Opens) (hV : V ≤ W), ComplementaryLemmas.sectionMap f.iso.hom (hV.trans hf) =
      ComplementaryLemmas.sectionMap g.iso.hom (hV.trans hg)
  iseqv := by
    refine ⟨fun f => ⟨f.dom, f.isSchematicallyDense_dom, le_rfl, le_rfl, fun _ _ => rfl⟩,
      fun ⟨W, hW, hf, hg, e⟩ => ⟨W, hW, hg, hf, fun V hV => (e V hV).symm⟩, ?_⟩
    rintro f g k ⟨W, hW, hf, hg, e⟩ ⟨W', hW', hg', hk, e'⟩
    exact ⟨W ⊓ W', ComplementaryLemmas.isSchematicallyDense_inf hW hW', inf_le_left.trans hf,
      inf_le_right.trans hk, fun V hV =>
        (e V (hV.trans inf_le_left)).trans (e' V (hV.trans inf_le_right))⟩

/-- A meromorphic isomorphism `M ⇢ N`: an isomorphism on a schematically dense open of `Y`, up to
agreement on a smaller one.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
def MeromorphicIso (M N : Y.Modules) : Type u :=
  Quotient (ComplementaryLemmas.PartialIso.setoid M N)

/-- `φ` is defined at `y`: it has a representative on an open that contains `y`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-leg-of-a-shtuka. -/
def MeromorphicIso.IsDefinedAt {M N : Y.Modules} (φ : MeromorphicIso M N) (y : Y) : Prop :=
  ∃ f : ComplementaryLemmas.PartialIso M N, ⟦f⟧ = φ ∧ y ∈ f.dom

/-- The isomorphism `j^*M ≅ j^*N` that an isomorphism `f : M|_U ≅ N|_U` gives for a morphism
`j : Z ⟶ Y` with image in `U`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-level-structure-4. -/
noncomputable def _root_.ComplementaryLemmas.PartialIso.pullbackIso {M N : Y.Modules}
    (f : ComplementaryLemmas.PartialIso M N) {Z : Scheme.{u}} (j : Z ⟶ Y)
    (h : Set.range j ⊆ Set.range f.dom.ι) : (pullback j).obj M ≅ (pullback j).obj N :=
  let l := IsOpenImmersion.lift f.dom.ι j h
  let e : pullback j ≅ restrictFunctor f.dom.ι ⋙ pullback l :=
    pullbackCongr (IsOpenImmersion.lift_fac f.dom.ι j h).symm ≪≫ (pullbackComp l f.dom.ι).symm ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback f.dom.ι).symm (pullback l)
  e.app M ≪≫ (pullback l).mapIso f.iso ≪≫ (e.app N).symm

/-- `M` is a vector bundle of rank `n`: locally it has a frame of exactly `n` sections.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
def IsVectorBundleOfRank (n : ℕ) (M : Y.Modules) : Prop :=
  ∃ q : SheafOfModules.LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧
    ∀ i, Nonempty ((q.generators i).I ≃ Fin n)

/-- The canonical isomorphism `f^* 𝒪^I ≅ 𝒪^I` (the pullback of a free module is free). The local
`have`s supply Mathlib's hypotheses: `f_*` is a right adjoint, and `Opens.map f.base` is final
because it preserves the terminal object `⊤`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-level-structure-4. -/
noncomputable def pullbackFreeIso {Z : Scheme.{u}} (f : Y ⟶ Z) (I : Type u) :
    (pullback f).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  have : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction f).isRightAdjoint
  have : (TopologicalSpace.Opens.map f.base).Final :=
    have : PreservesLimit (Functor.empty.{0} Z.Opens) (TopologicalSpace.Opens.map f.base) :=
      preservesTerminal_of_iso _
        { hom := terminal.from _
          inv := homOfLE le_top ≫ (TopologicalSpace.Opens.map f.base).map (terminal.from ⊤)
          hom_inv_id := Subsingleton.elim _ _
          inv_hom_id := Subsingleton.elim _ _ }
    inferInstance
  SheafOfModules.pullbackObjFreeIso _ I

end Scheme.Modules

open Scheme.Modules

/-- The canonical isomorphism `j^*(Frob_S × 1_X)^*E ≅ (Frob_S × 1_N)^*j^*E`, for `j = 1 × ι`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-level-structure-4. -/
noncomputable def _root_.ComplementaryLemmas.pullbackFrobeniusIso (S : Scheme.{u})
    (hS : (p : Γ(S, ⊤)) = 0) {X N : Scheme.{u}} (ι : N ⟶ X) (E : (S ⨯ X).Modules) :
    (Scheme.Modules.pullback (prod.map (𝟙 S) ι)).obj
        ((Scheme.Modules.pullback (S.frobeniusProdId p hS X)).obj E) ≅
      (Scheme.Modules.pullback (S.frobeniusProdId p hS N)).obj
        ((Scheme.Modules.pullback (prod.map (𝟙 S) ι)).obj E) :=
  (pullbackComp (prod.map (𝟙 S) ι) (S.frobeniusProdId p hS X) ≪≫
    pullbackCongr (S.frobeniusProdId_comm p hS ι) ≪≫
    (pullbackComp (S.frobeniusProdId p hS N) (prod.map (𝟙 S) ι)).symm).app E

/-- A shtuka of rank `n` over `S`: a rank-`n` vector bundle `E` on `S × X` with a meromorphic
isomorphism `φ : (Frob_S × 1)^*E ⇢ E` that is given by an isomorphism on an open subset which is
dense in every fiber over `S`.
See more: scholze-weinstein-berkeley, Definition 1.1.1.
Catalogue: nt-def-shtuka. -/
structure Shtuka (X : Scheme.{u}) (n : ℕ) (S : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0) where
  /-- The vector bundle on `S × X`. -/
  E : (S ⨯ X).Modules
  isVectorBundleOfRank : E.IsVectorBundleOfRank n
  /-- The meromorphic isomorphism `φ_E`. -/
  φ : MeromorphicIso ((Scheme.Modules.pullback (S.frobeniusProdId p hS X)).obj E) E
  isFiberwiseDense : ∃ f : ComplementaryLemmas.PartialIso _ E,
    ⟦f⟧ = φ ∧ (prod.fst : S ⨯ X ⟶ S).IsFiberwiseDense f.dom

variable {p} {X : Scheme.{u}} {n : ℕ} {S : Scheme.{u}} {hS : (p : Γ(S, ⊤)) = 0}

/-- A point `x ∈ X(k)` is a leg of a shtuka over `Spec k` if `φ` is undefined at its graph.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-leg-of-a-shtuka. -/
def Shtuka.IsLeg {k : Type u} [Field k] {hk : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0}
    (𝓔 : Shtuka p X n (Spec (CommRingCat.of k)) hk) (x : Spec (CommRingCat.of k) ⟶ X) : Prop :=
  ∃ z, ¬ 𝓔.φ.IsDefinedAt (prod.lift (𝟙 _) x z)

/-- A shtuka of rank `n` over `S` with legs `x_1, …, x_m ∈ X(S)`: a shtuka whose `φ` is defined
(an isomorphism) off the union of the graphs of the `x_i`.
See more: scholze-weinstein-berkeley, Definition 11.1.1.
Catalogue: nt-def-drinfeld-shtuka. -/
structure Shtuka.WithLegs (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (n : ℕ) (S : Scheme.{u})
    (hS : (p : Γ(S, ⊤)) = 0) (m : ℕ) extends Shtuka p X n S hS where
  /-- The legs. -/
  legs : Fin m → (S ⟶ X)
  isDefinedAt_of_notMem (y : ↥(S ⨯ X)) :
    (∀ i, y ∉ Set.range (prod.lift (𝟙 S) (legs i))) → toShtuka.φ.IsDefinedAt y

/-- A level-`N` structure on a rank-`n` shtuka, for a closed subscheme `ι : N ⟶ X` on which `φ` is
defined: an isomorphism `ψ : j^*E ≅ 𝒪^n` on `S × N` (`j = 1 × ι`) compatible with `φ`. That is,
`ψ ∘ j^*φ = (Frob_S × 1_N)^*ψ` as maps `j^*(Frob_S × 1_X)^*E ⟶ 𝒪^n`, for a representative of `φ`
whose domain contains `S × N`, with `j^*(Frob_S × 1_X)^* = (Frob_S × 1_N)^* j^*` and
`(Frob_S × 1_N)^*𝒪^n = 𝒪^n` canonical.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-level-structure-4. -/
structure Shtuka.LevelStructure (𝓔 : Shtuka p X n S hS) {N : Scheme.{u}} (ι : N ⟶ X)
    [IsClosedImmersion ι] where
  /-- The trivialisation `ψ : j^*E ≅ 𝒪^n` on `S × N`. -/
  ψ : (Scheme.Modules.pullback (prod.map (𝟙 S) ι)).obj 𝓔.E ≅ SheafOfModules.free (ULift.{u} (Fin n))
  compat : ∃ (f : ComplementaryLemmas.PartialIso _ 𝓔.E) (_ : ⟦f⟧ = 𝓔.φ)
    (h : Set.range (prod.map (𝟙 S) ι) ⊆ Set.range f.dom.ι),
    f.pullbackIso (prod.map (𝟙 S) ι) h ≪≫ ψ =
      ComplementaryLemmas.pullbackFrobeniusIso p S hS ι 𝓔.E ≪≫
        (Scheme.Modules.pullback (S.frobeniusProdId p hS N)).mapIso ψ ≪≫
        pullbackFreeIso (S.frobeniusProdId p hS N) (ULift.{u} (Fin n))

end AlgebraicGeometry

/-- The relative position `μ = (k₁ ≥ ⋯ ≥ kₙ)` of lattices `L, L'` (over `O ⊆ K`, uniformiser
`t`): some basis `e` of `L` has `t^{k_i} e_i` a basis of `L'`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-con-cocharacter-attached-to-a-shtuka-at-a-leg. -/
def Submodule.IsRelativePosition {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {n : ℕ} (t : K)
    (L L' : Submodule O V) (μ : Fin n → ℤ) : Prop :=
  Antitone μ ∧ ∃ e : Module.Basis (Fin n) O L,
    L' = Submodule.span O (Set.range fun i => t ^ μ i • (e i : V)) ∧
      LinearIndependent O fun i => t ^ μ i • (e i : V)

namespace AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]

/-- A system of partial Frobenii on `f : V ⟶ X_1 × ⋯ × X_m`: commuting `φ_i : V ⟶ V` over `F_i`
with cartesian squares (`F_i^*V ≅ V`) whose product is the Frobenius of `V`.
See more: scholze-weinstein-berkeley, §1.1, prose.
Catalogue: nt-def-system-of-partial-frobenii-and-1-u-m-partial-frob. -/
structure Scheme.PartialFrobeniusSystem {m : ℕ} [NeZero m] (Xs : Fin m → Scheme.{u})
    (hXs : ∀ i, (p : Γ(Xs i, ⊤)) = 0) {V : Scheme.{u}} (f : V ⟶ ∏ᶜ Xs) [Etale f] where
  /-- The partial Frobenii of `V`. -/
  φ : Fin m → (V ⟶ V)
  isPullback : ∀ i, IsPullback (φ i) f f (Scheme.partialFrobenius p Xs hXs i)
  comm : ∀ i j, φ i ≫ φ j = φ j ≫ φ i
  prod_eq : (List.ofFn (α := End V) φ).prod = V.absoluteFrobenius p (by
    rw [← map_natCast (f ≫ Pi.π Xs 0).appTop.hom, hXs 0, map_zero])

end AlgebraicGeometry
