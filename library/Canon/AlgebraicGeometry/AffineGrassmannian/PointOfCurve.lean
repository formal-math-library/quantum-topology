import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopAction
import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Canon.AlgebraicGeometry.RationalMap.Space
import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.AlgebraicGeometry.FunctionField

noncomputable section

universe w w' u

open CategoryTheory Limits Opposite HopfAlgebra MonoidalCategory ComplementaryLemmas

namespace AlgebraicGeometry

namespace Prestack

/-- A map `f : Y₁ → Y₂` of prestacks is a *formal isomorphism* if `Y₁` is its own formal
completion inside `Y₂`: the map `Y₁ → (Y₁)_dR ×_{(Y₂)_dR} Y₂` is an isomorphism, i.e. the
naturality square of `Y ↦ Y_dR` at `f` is a pullback.
See more: agkrrv-restricted-variation, §4.1.6, unnumbered.
Catalogue: rt-def-formal-isomorphism. -/
def IsFormalIso {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂) : Prop :=
  IsPullback ((toDeRham (Type u)).app Y₁) f ((deRham (Type u)).map f)
    ((toDeRham (Type u)).app Y₂)

end Prestack

variable (k : Type u) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The coset space `G(K)/G(O)` of a `k`-algebra map `O → K`; `AffineGrassmannian k H R`
is its value at `R[[t]] → R((t))`.
See more: ginzburg-perverse-loop-group, §1.5, unnumbered (p.10).
Catalogue: rt-def-affine-grassmannian-point-curve. -/
abbrev LocalAffineGrassmannian {O K : Type*} [CommRing O] [Algebra k O] [CommRing K]
    [Algebra k K] (ι : O →ₐ[k] K) : Type _ :=
  Points k H K ⧸ (pointsMap k H ι).range

/-- The `k`-algebra structure on a ring `A` under `Γ(X, ⊤)`, for `f : X → Spec k`.
See more: ginzburg-perverse-loop-group, §1.5, unnumbered (p.10).
See more: gaitsgory-contractibility-rational-maps, §0.1, unnumbered.
Catalogue: rt-def-affine-grassmannian-point-curve, rt-def-group-rational-maps-x-g. -/
abbrev Scheme.algebraOfSpecHom {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {A : CommRingCat.{u}}
    (g : Γ(X, ⊤) ⟶ A) : Algebra k A :=
  (g.hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)).toAlgebra

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `k`-algebra map `O_x → K_x = Frac O_x` from the local ring of `X` at `x`.
See more: ginzburg-perverse-loop-group, §1.5, unnumbered (p.10).
Catalogue: rt-def-affine-grassmannian-point-curve. -/
abbrev Scheme.stalkToFractionRing (x : X) :=
  letI := Scheme.algebraOfSpecHom k f (X.presheaf.germ ⊤ x trivial)
  IsScalarTower.toAlgHom k (X.presheaf.stalk x) (FractionRing (X.presheaf.stalk x))

/-- The affine Grassmannian `Gr_X = G(K_x)/G(O_x)` at a point `x` of `X → Spec k`: `O_x` the
local ring of `X` at `x`, `K_x` its field of fractions. Ginzburg: `X` a smooth compact complex
curve, `G` connected semisimple.
See more: ginzburg-perverse-loop-group, §1.5, unnumbered (p.10).
Catalogue: rt-def-affine-grassmannian-point-curve. -/
abbrev AffineGrassmannianAt (x : X) : Type _ :=
  letI := Scheme.algebraOfSpecHom k f (X.presheaf.germ ⊤ x trivial)
  LocalAffineGrassmannian k H (Scheme.stalkToFractionRing k f x)

/-- The affine Grassmannian `Gr_X` at a point `x` of `X → Spec k` as a functor of `k`-algebras,
`R ↦ G(R ⊗ K_x)/G(R ⊗ O_x)`. -/
abbrev _root_.ComplementaryLemmas.localGrassmannian (H : Type u) [CommRing H] [HopfAlgebra k H] (x : X) :
    CommAlgCat.{u} k ⥤ Type u :=
  letI := Scheme.algebraOfSpecHom k f (X.presheaf.germ ⊤ x trivial)
  cosetFunctor (tensorPointsMap k H (Scheme.stalkToFractionRing k f x))

/-- `P(Gr_X)`: the `G(O_x)`-equivariant objects of the heart `perv` (perverse sheaves) of
`D(Gr_X)`, for the left translations of the functor `R ↦ G(R ⊗ O_x)` on
`Gr_X : R ↦ G(R ⊗ K_x)/G(R ⊗ O_x)`, in a sheaf formalism `F` on the functors of `k`-algebras.
Ginzburg: perverse sheaves with compact support, `X` a smooth compact complex curve, `G` connected
semisimple; the formalism has no supports, so compact support is to be imposed through `perv`.
See more: ginzburg-perverse-loop-group, §1.5, unnumbered (p.10).
Catalogue: rt-def-affine-grassmannian-point-curve. -/
abbrev AffineGrassmannianAt.EquivariantPerverse (H : Type u) [CommRing H] [HopfAlgebra k H]
    (F : ShriekSheafFormalism.{w'} (CommAlgCat.{u} k ⥤ Type u)) [ShriekSheafFormalism.IsCoherent F]
    (x : X) (perv : ObjectProperty (F.D (localGrassmannian k f H x))) : Type _ :=
  letI := Scheme.algebraOfSpecHom k f (X.presheaf.germ ⊤ x trivial)
  letI := Mod.scalarRestriction
    (functorGrpMap (tensorPointsMap k H (Scheme.stalkToFractionRing k f x)))
    (localGrassmannian k f H x)
  F.CategoricalHecke (functorGrp (tensorPoints k H (X.presheaf.stalk x))).X perv

/-- The group `Maps(X, G)^rat` of rational maps from an integral `k`-scheme `X` to `G = Spec H`:
maps on dense opens of `X` up to restriction, i.e. the points `G(k(X))` over the function field.
See more: gaitsgory-contractibility-rational-maps, §0.1, unnumbered.
Catalogue: rt-def-group-rational-maps-x-g. -/
abbrev RationalMapsGroup [IsIntegral X] : Type _ :=
  letI := Scheme.algebraOfSpecHom k f (X.presheaf.germ ⊤ (genericPoint X) trivial)
  Points k H X.functionField

section Torsor

variable {S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- `Gr_{G,x}`: a point `(T, E)` of `Bun_𝒢` (`E` a `𝒢`-torsor on `X_T = X ×_S T`) with a
trivialisation `β` of `E` on `X_T ∖ x_T`, a section over the preimage of `X ∖ {x}`, for a closed
point `x`. Zhu: `X` a reduced connected curve over `k`, `x` smooth, `𝒢` smooth affine over `X`.
See more: zhu-intro-affine-grassmannians, (1.4.1).
Catalogue: rt-def-moduli-g-torsors-curve-trivialized-away-point. -/
structure Bun.TrivializationAway (x : X) (hx : IsClosed ({x} : Set X)) where
  /-- The `𝒢`-torsor `(T, E)`. -/
  toBun : Bun p 𝒢
  /-- The trivialisation `β`, a section of `E` over `X_T ∖ x_T`. -/
  triv : (pullback.snd toBun.base.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).toScheme ⟶
    toBun.torsor.tot.left
  triv_proj : triv ≫ toBun.torsor.proj.left = (pullback.snd toBun.base.hom p ⁻¹ᵁ
    ⟨{x}ᶜ, hx.isOpen_compl⟩).ι

end Torsor

namespace Prestack

variable {B : Scheme.{u}} (p : X ⟶ B) (𝒢 : Over X) [GrpObj 𝒢]

/-- `GRAS_G`, the big Grassmannian: at an affine `S` over `B`, a `𝒢`-torsor `P` on `S ×_B X`
with a rational section, the germ of a section `α : U → P` over an open `U ⊆ S ×_B X` whose fibre
over every point of `S` is non-empty (BD's `Y_rat`, §4.3.12). BD: `X` a smooth projective curve
over `ℂ`, `𝒢 = G × X` with `G` a connected algebraic group. This is `NaiveGrassmannian p 𝒢 S`
in BD's admissibility wording, which agrees with Gaitsgory's (`naiveRationalMaps_eq_rationalMaps`):
`bigGrassmannianEquivNaive` in the sanity module; morphisms are `NaiveGrassmannian.Hom` along it.
See more: beilinson-drinfeld-hitchin, §4.3.14, unnumbered.
Catalogue: rt-def-gras-g-big-grassmannian-g-torsors-rational-section. -/
structure BigGrassmannian (S : AffineOver B) where
  /-- The `𝒢`-torsor `P` on `S ×_B X`. -/
  torsor : Scheme.Torsor 𝒢 (Over.mk (pullback.snd S.hom p))
  /-- The germ of the rational section `α`, a germ of maps `U → P` over `B`. -/
  triv : (rationalMaps p ((Over.map p).obj torsor.tot)).obj (op S)
  triv_section : ∃ a, Quot.mk _ a = triv ∧ a.2.1 ≫ torsor.proj.left = a.1.1.ι

end Prestack

end AlgebraicGeometry
