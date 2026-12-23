import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.FiniteType

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Limits

namespace CategoryTheory.Triangulated.FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D)

section Heart

variable [∀ X, IsTriangulated (D X)] (t : ∀ X, TStructure (D X)) {X Y : C} (f : X ⟶ Y)

/-- The heart-level direct image `ᵗf_* := H^0 ∘ Rf_* ∘ ι`. For the natural t-structure
(perversity `0`) it is the sheaf-theoretic `R^0f_* = ᵒf_*`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §0.0, p.18.
Catalogue: rt-not-simplified-notation-four-functors-sheaf-theoretic-functors-m,
rt-not-notation-derived-sheaf-functors-perversity-zero-perverse-fun. -/
noncomputable def heartPushforward : (t X).heart.FullSubcategory ⥤ (t Y).heart.FullSubcategory :=
  (F.pushforward f).pHeart (t X) (t Y)

/-- The heart-level direct image with proper supports `ᵗf_! := H^0 ∘ Rf_! ∘ ι`. For the
natural t-structure (perversity `0`) it is the sheaf-theoretic `R^0f_! = ᵒf_!`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §0.0, p.18.
Catalogue: rt-not-simplified-notation-four-functors-sheaf-theoretic-functors-m,
rt-not-notation-derived-sheaf-functors-perversity-zero-perverse-fun. -/
noncomputable def heartPushforwardProper :
    (t X).heart.FullSubcategory ⥤ (t Y).heart.FullSubcategory :=
  (F.pushforwardProper f).pHeart (t X) (t Y)

/-- The heart-level inverse image `ᵗf^* := H^0 ∘ f^* ∘ ι`; `ᵒf^*` for perversity `0`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §0.0, p.18.
Catalogue: rt-not-notation-derived-sheaf-functors-perversity-zero-perverse-fun. -/
noncomputable def heartPullback : (t Y).heart.FullSubcategory ⥤ (t X).heart.FullSubcategory :=
  (F.pullback f).pHeart (t Y) (t X)

/-- The heart-level exceptional inverse image `ᵗf^! := H^0 ∘ f^! ∘ ι`; `ᵒf^!` for
perversity `0`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §0.0, p.18.
Catalogue: rt-not-notation-derived-sheaf-functors-perversity-zero-perverse-fun. -/
noncomputable def heartPullbackShriek :
    (t Y).heart.FullSubcategory ⥤ (t X).heart.FullSubcategory :=
  (F.pullbackShriek f).pHeart (t Y) (t X)

/-- For `u : Z ⟶ X` and `K` on `X`, `H^i(Z, K) := ℍ^i(Z, u^*K)`: the `i`-th cohomology, for a
t-structure `t` on `D(pt)`, of `Ra_* u^*K` with `a : Z ⟶ pt` the map to the terminal object.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (4.0.3).
Catalogue: rt-not-notation-h-i-hypercohomology-pulled-back-complex-x. -/
noncomputable def hypercohomology [HasTerminal C] (t : TStructure (D (⊤_ C))) {Z X : C}
    (u : Z ⟶ X) (K : D X) (i : ℤ) : t.heart.FullSubcategory :=
  (t.homology i).obj ((F.pushforward (terminal.from Z)).obj ((F.pullback u).obj K))

end Heart

/-- `τ° := τ^*[1] : D(Gr) ⥤ D(Gr_X)` for the trivialisation `τ : Gr_X ⟶ Gr` over `X = 𝔸¹`,
the shifted inverse image sending `K` to the constant family `K ⊠ k_X[1]`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §5, p. 18, prose.
Catalogue: rt-not-shifted-restriction-pushforward-functors-o-i-o. -/
def constantFamily {X Y : C} (τ : X ⟶ Y) : D Y ⥤ D X :=
  F.pullback τ ⋙ shiftFunctor (D X) (1 : ℤ)

/-- `i° := i^*[-1] : D(Gr_{X²}) ⥤ D(Gr_X)`, restriction to the diagonal `i : Gr_X ⟶ Gr_{X²}`
shifted by `-1`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §5, p. 18, prose.
Catalogue: rt-not-shifted-restriction-pushforward-functors-o-i-o. -/
def diagonalRestriction {X Y : C} (i : X ⟶ Y) : D Y ⥤ D X :=
  F.pullback i ⋙ shiftFunctor (D X) (-1 : ℤ)

end CategoryTheory.Triangulated.FourFunctorFormalism

namespace AlgebraicGeometry

/-- `H^i(X/S, F) := R^if_*F`, the `i`-th right derived functor of the direct image
`f_* : 𝒪_X-Mod ⥤ 𝒪_S-Mod` (coherent on coherent `F` when `f` is proper).
See more: Simpson, *Moduli of representations of the fundamental group of a smooth projective
variety I*, p. 59, prose (§ The notation H^i(X/S, F)).
Catalogue: rt-not-h-i-notation-direct-images. -/
noncomputable def Scheme.Modules.higherDirectImage {X S : Scheme.{u}} (f : X ⟶ S)
    [HasInjectiveResolutions X.Modules] (i : ℕ) : X.Modules ⥤ S.Modules :=
  (Scheme.Modules.pushforward f).rightDerived i

/-- A spread-out `H_S` of an object `H` over `ℂ`: a subring `A ⊆ ℂ` of finite type over `ℤ` and
an object `H_S` over `S = Spec A` whose base change to `ℂ` is `H`; objects over a scheme are a
presheaf `P` of types on schemes. Such an `H_S` is not unique.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §6.1.7, ⸢Notation⸣ (unnumbered).
Catalogue: rt-not-notation-h-s-h-t-spread-out-object. -/
structure SpreadOut (P : Scheme.{0}ᵒᵖ ⥤ Type u) (H : P.obj (Opposite.op (Spec (.of ℂ)))) where
  /-- The ring `A ⊆ ℂ`, with `S = Spec A`. -/
  base : Subring ℂ
  /-- `A` is of finite type over `ℤ`. -/
  finiteType : Algebra.FiniteType ℤ base
  /-- The object `H_S` over `S`. -/
  model : P.obj (Opposite.op (Spec (.of base)))
  /-- `H` is obtained from `H_S` by extension of scalars from `A` to `ℂ`. -/
  map_model : P.map (Spec.map (CommRingCat.ofHom base.subtype)).op model = H

/-- `H_T`, the pullback of `H_S` along a scheme `g : T ⟶ S` over `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §6.1.7, ⸢Notation⸣ (unnumbered).
Catalogue: rt-not-notation-h-s-h-t-spread-out-object. -/
noncomputable def SpreadOut.pullback {P : Scheme.{0}ᵒᵖ ⥤ Type u}
    {H : P.obj (Opposite.op (Spec (.of ℂ)))}
    (s : SpreadOut P H) {T : Scheme.{0}} (g : T ⟶ Spec (.of s.base)) : P.obj (Opposite.op T) :=
  P.map g.op s.model

end AlgebraicGeometry

namespace CategoryTheory

/-- The graded Hom `Hom^•(X, Y) := ⨁_{n ∈ ℤ} Hom(X, Y[n])`, whose degree-`n` part is
`Hom^n(X, Y) = ShiftedHom X Y n`; for a DG category, `H^•(Maps(X, Y))` computed in `Ho(C)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §1.5.2(vi').
Catalogue: rt-not-graded-hom-notation-hom. -/
abbrev GradedShiftedHom {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
    (X Y : C) : Type v₁ :=
  DirectSum ℤ fun n => ShiftedHom X Y n

end CategoryTheory
