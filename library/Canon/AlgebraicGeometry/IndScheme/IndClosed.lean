import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.IndScheme.FormalCompletion
import Canon.AlgebraicGeometry.Stack.Artin
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

/-- An ind-scheme `p : Y → S` over a scheme `S` is an ind-closed subscheme of `S` if for a
presentation `Y = colim_i Z(i)` each composite `Z(i) → Y → S` is a closed embedding.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.1.5, unnumbered.
Catalogue: rt-def-ind-closed-subscheme. -/
def IsIndClosedSubscheme {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, ∀ i, ∃ q : X.X.obj i ⟶ S,
    IsClosedImmersion q ∧ Scheme.affinePoints.map q = X.ι.app i ≫ p

/-- An ind-scheme `p : Y → S` over a scheme `S` is relatively ind-proper over `S` if for a
presentation `Y = colim_i Z(i)` each composite `Z(i) → Y → S` is proper.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.1.5, unnumbered.
Catalogue: rt-def-relatively-ind-proper-indscheme. -/
def IsRelativelyIndProper {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (p : Y ⟶ Scheme.affinePoints.obj S) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, ∀ i, ∃ q : X.X.obj i ⟶ S,
    IsProper q ∧ Scheme.affinePoints.map q = X.ι.app i ≫ p

/-- An ind-algebraic stack `colim_i Z_i` over `S`: a filtered system of quasi-compact Artin stacks
`Z_i = [U_i/R_i]` locally of finite type over `S` along closed embeddings (`U_i ⊂ U_j` closed and
invariant, `R_i` the restriction of `R_j`: cartesian over `src` and over `tgt`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §5.2.1, unnumbered.
Catalogue: rt-def-ind-algebraic-stack. -/
structure IndAlgebraicStack (S : Scheme.{u}) where
  /-- The filtered index category. -/
  I : Type u
  /-- The category structure on `I`. -/
  [cat : SmallCategory I]
  /-- `I` is filtered. -/
  [isFiltered : IsFiltered I]
  /-- The pieces `Z_i = [U_i/R_i]`. -/
  stack : I → ArtinStack S
  /-- The transitions `Z_i → Z_j`, morphisms of presentations on atlases and arrows. -/
  map ⦃i j : I⦄ (f : i ⟶ j) : (stack i).Hom (stack j)
  map_id_obj (i : I) : (map (𝟙 i)).obj = 𝟙 _
  map_id_arr (i : I) : (map (𝟙 i)).arr = 𝟙 _
  map_comp_obj ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k) : (map (f ≫ g)).obj = (map f).obj ≫ (map g).obj
  map_comp_arr ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k) : (map (f ≫ g)).arr = (map f).arr ≫ (map g).arr
  isClosedImmersion ⦃i j : I⦄ (f : i ⟶ j) : IsClosedImmersion (map f).obj
  isPullback_src ⦃i j : I⦄ (f : i ⟶ j) :
    IsPullback (map f).arr (stack i).src (stack j).src (map f).obj
  isPullback_tgt ⦃i j : I⦄ (f : i ⟶ j) :
    IsPullback (map f).arr (stack i).tgt (stack j).tgt (map f).obj
  compactSpace (i : I) : CompactSpace (stack i).obj
  locallyOfFiniteType (i : I) : LocallyOfFiniteType (stack i).toBase

attribute [instance] IndAlgebraicStack.cat IndAlgebraicStack.isFiltered

/-- The reduction `R ↦ R_red = R ⧸ nilradical R` of commutative rings.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §A.1.2, prose.
Catalogue: rt-def-formal-completion. -/
noncomputable def _root_.CommRingCat.reductionFunctor : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (R ⧸ nilradical R)
  map f := CommRingCat.ofHom (Ideal.quotientMap _ f.hom fun x hx =>
    mem_nilradical.2 ((mem_nilradical.1 hx).map f.hom))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The quotient maps `R → R_red`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §A.1.2, prose.
Catalogue: rt-def-formal-completion. -/
noncomputable def _root_.CommRingCat.reductionπ :
    𝟭 CommRingCat.{u} ⟶ CommRingCat.reductionFunctor where
  app R := CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R))
  naturality _ _ _ := rfl

namespace AffineScheme

/-- A map `f : Y₁ → Y₂` of prestacks is ind-schematic if for every affine test scheme `S → Y₂`
the base change `S ×_{Y₂} Y₁` is an ind-scheme.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.1.5, unnumbered.
Catalogue: rt-def-ind-schematic-map. -/
def IsIndSchematic : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) := fun _ Y₂ f =>
  ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] (s : Scheme.affinePoints.obj S ⟶ Y₂), IsIndScheme (pullback f s)

/-- A map `f : Y₁ → Y₂` of prestacks is an ind-closed embedding if for every affine test scheme
`S → Y₂` the base change `S ×_{Y₂} Y₁ → S` is an ind-closed subscheme of `S` (in particular an
ind-scheme, so `f` is ind-schematic).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §4.2.1.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.1.5, unnumbered.
Catalogue: rt-def-ind-closed-embedding. -/
def IsIndClosedEmbedding : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) := fun _ Y₂ f =>
  ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] (s : Scheme.affinePoints.obj S ⟶ Y₂),
    IsIndClosedSubscheme (pullback.snd f s)

/-- A map `f : Y₁ → Y₂` of prestacks is ind-proper if for every affine test scheme `S → Y₂` the
base change `S ×_{Y₂} Y₁ → S` is relatively ind-proper over `S` (so `f` is ind-schematic).
See more: Gaitsgory, The contractibility of the space of rational maps, §1.1.5, unnumbered.
Catalogue: rt-def-ind-proper-map. -/
def IsIndProper : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) := fun _ Y₂ f =>
  ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] (s : Scheme.affinePoints.obj S ⟶ Y₂),
    IsRelativelyIndProper (pullback.snd f s)

/-- The reduction `S ↦ S_red = Spec Γ(S)_red` of affine schemes.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §A.1.2, prose.
Catalogue: rt-def-formal-completion. -/
noncomputable def reductionFunctor : AffineScheme.{u} ⥤ AffineScheme.{u} :=
  equivCommRingCat.functor ⋙ CommRingCat.reductionFunctor.op ⋙ equivCommRingCat.inverse

/-- The closed embeddings `S_red → S`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §A.1.2, prose.
Catalogue: rt-def-formal-completion. -/
noncomputable def reductionι : reductionFunctor.{u} ⟶ 𝟭 AffineScheme.{u} :=
  Functor.whiskerLeft equivCommRingCat.functor
    (Functor.whiskerRight (NatTrans.op CommRingCat.reductionπ) equivCommRingCat.inverse) ≫
    equivCommRingCat.unitIso.inv

/-- The formal completion `W^∧_{W₀}` of a prestack `W` along `g : W₀ → W` (a map `W₀ → red W`
from a classical reduced prestack): `Maps(S, W^∧_{W₀}) = Maps(S, W) ×_{Maps(S_red, W)}
Maps(S_red, W₀)` for affine `S`. The map `W^∧_{W₀} → W` is `pullback.fst`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §A.1.2, prose.
Catalogue: rt-def-formal-completion. -/
noncomputable def formalCompletionAlongReduced {W₀ W : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (g : W₀ ⟶ W) : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  pullback (Functor.whiskerRight (NatTrans.op reductionι) W : W ⟶ reductionFunctor.op ⋙ W)
    (Functor.whiskerLeft reductionFunctor.op g)

end AffineScheme

namespace Scheme

variable {B X : Scheme.{u}} (p : X ⟶ B)

/-- The fibre power `X^I = X ×_B ⋯ ×_B X` of `p : X → B`, for a finite set `I`.
See more: Gaitsgory, The contractibility of the space of rational maps, §3.6.6, unnumbered.
Catalogue: rt-def-locus-i-tuples-points-containing-fixed-finite-set-formal-com. -/
noncomputable abbrev fiberPower (I : Type u) [Finite I] : Over B := ∏ᶜ fun _ : I => Over.mk p

/-- `X^I_{x^J}`: the preimage in `X^I` of the point `x^J = (x_j)_j ∈ X^J` (sections `x_j` of `p`)
under `Δ(φ) : X^I → X^J`, `(x_i)_i ↦ (x_{φ j})_j`, for `φ : J → I`, as an ideal sheaf on `X^I`.
See more: Gaitsgory, The contractibility of the space of rational maps, §3.6.6, unnumbered.
Catalogue: rt-def-locus-i-tuples-points-containing-fixed-finite-set-formal-com. -/
noncomputable def fiberPowerPreimage {I J : Type u} [Finite I] [Finite J] (φ : J → I)
    (x : J → (Over.mk (𝟙 B) ⟶ Over.mk p)) : IdealSheafData (fiberPower p I).left :=
  (Scheme.Hom.ker (Pi.lift x).left).comap (Pi.lift fun j => Pi.π _ (φ j) : fiberPower p I ⟶ _).left

/-- `X^{I,A} = ⋃_{ψ : A → I} Δ(ψ)⁻¹(x^A) ⊂ X^I`, the I-tuples of points containing `x^A`: the
scheme-theoretic union, i.e. the meet of the ideal sheaves `X^I_{x^A}` along the `ψ`.
See more: Gaitsgory, The contractibility of the space of rational maps, §3.6.6, unnumbered.
Catalogue: rt-def-locus-i-tuples-points-containing-fixed-finite-set-formal-com. -/
noncomputable def incidenceLocus (I : Type u) {A : Type u} [Finite I] [Finite A]
    (x : A → (Over.mk (𝟙 B) ⟶ Over.mk p)) : IdealSheafData (fiberPower p I).left :=
  ⨅ ψ : A → I, fiberPowerPreimage p ψ x

/-- `X̂^{I,A}`: the formal completion of `X^{I,A}` in `X^I`.
See more: Gaitsgory, The contractibility of the space of rational maps, §3.6.6, unnumbered.
Catalogue: rt-def-locus-i-tuples-points-containing-fixed-finite-set-formal-com. -/
noncomputable def incidenceLocusCompletion (I : Type u) {A : Type u} [Finite I] [Finite A]
    (x : A → (Over.mk (𝟙 B) ⟶ Over.mk p)) : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  (incidenceLocus p I x).formalCompletion

end Scheme

end AlgebraicGeometry
