import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.AlgebraicTopology.Spectrum.LSpectrum.BarResolution
import Mathlib.Topology.Homotopy.Contractible

universe v u w

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace CategoryTheory.Monad

variable {𝒞 : Type u} [Category.{v} 𝒞] {O C : Monad 𝒞} (θ : O ⟶ C)

/-- The free `C`-algebra functor as a right `O`-functor along `θ : O ⟶ C` (EKMM's `C` as an
`(C, O)`-bifunctor): the action `C O X ⟶ C X` is the map of free algebras `μ_X ∘ C θ_X`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 210–211.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8 (two-sided
monadic bar construction, (8.5)); §9, (9.4); Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def freeRightModule : RightModule O C.Algebra where
  F := C.free
  act :=
    { app X :=
        { f := C.map (θ.app X) ≫ C.μ.app X
          h := by
            have h : C.map (C.map (θ.app X)) ≫ C.μ.app (C.obj X) =
                C.μ.app (O.obj X) ≫ C.map (θ.app X) := C.μ.naturality (θ.app X)
            change C.map (C.map (θ.app X) ≫ C.μ.app X) ≫ C.μ.app X =
              C.μ.app (O.obj X) ≫ C.map (θ.app X) ≫ C.μ.app X
            rw [Functor.map_comp, Category.assoc, C.assoc, reassoc_of% h] }
      naturality X Y g := by
        ext
        have h : C.map (C.map g) ≫ C.μ.app Y = C.μ.app X ≫ C.map g := C.μ.naturality g
        change C.map (O.map g) ≫ C.map (θ.app Y) ≫ C.μ.app Y =
          (C.map (θ.app X) ≫ C.μ.app X) ≫ C.map g
        rw [← Functor.map_comp_assoc, θ.naturality, Functor.map_comp_assoc, h, Category.assoc] }
  unit X := by
    ext
    change C.map (O.η.app X) ≫ C.map (θ.app X) ≫ C.μ.app X = 𝟙 _
    rw [← Functor.map_comp_assoc, θ.app_η, C.right_unit]
  assoc X := by
    ext
    change C.map (O.μ.app X) ≫ C.map (θ.app X) ≫ C.μ.app X =
      (C.map (θ.app (O.obj X)) ≫ C.μ.app (O.obj X)) ≫ C.map (θ.app X) ≫ C.μ.app X
    have h : C.μ.app (O.obj X) ≫ C.map (θ.app X) =
        C.map (C.map (θ.app X)) ≫ C.μ.app (C.obj X) := (C.μ.naturality (θ.app X)).symm
    rw [← Functor.map_comp_assoc, θ.app_μ, θ.naturality]
    simp only [Functor.map_comp, Category.assoc]
    rw [C.assoc, reassoc_of% h]

/-- `VR = B(C, O, R)` for a map of monads `θ : O ⟶ C` and an `O`-algebra `R`: the realization
(along the lift `L` of realization to `C`-algebras) of the simplicial `C`-algebra
`B_*(C, O, R)`, levels `C Oᵠ R`, restricted to an `O`-algebra along `θ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 210–211.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8 (two-sided
monadic bar construction, (8.5)); §9, (9.4); Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 23.3.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def AlgebraRealization.barReplacement {real : SimplicialObject 𝒞 ⥤ 𝒞}
    {κ : ((SimplicialObject.whiskering _ _).obj C.forget ⋙ real) ⋙ C.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (C.forget ⋙ C.toFunctor) ⋙ real}
    (L : C.AlgebraRealization real κ) {R : O.Algebra} (B : O.TwoSidedBar R (freeRightModule θ)) :
    O.Algebra :=
  (algebraFunctorOfMonadHom θ).obj (L.functor.obj B.toSimplicialObject)

/-- `θ : O ⟶ C` as a morphism of right `O`-functors from `O` acting on itself by `μ` to `C` with
the restricted action `μ ∘ Cθ` (`RightModule.restrict θ (toRightModule C)`): levelwise, the map
`θ_{Oᵠ R} : O Oᵠ R ⟶ C Oᵠ R` of the comparison `B(O, O, R) ⟶ B(C, O, R)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 210–211.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8 (two-sided
monadic bar construction, (8.5)); §9, (9.4); Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 23.3.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def toRightModuleHom : toRightModule O ⟶ RightModule.restrict θ (toRightModule C) where
  τ := θ.toNatTrans
  comm X := by
    change O.μ.app X ≫ θ.app X = θ.app (O.obj X) ≫ C.map (θ.app X) ≫ C.μ.app X
    rw [θ.app_μ, θ.naturality, Category.assoc]

variable {θ} in
/-- The underlying simplicial object `B_*(C, O, R) ⋙ U` of the bar construction on free
`C`-algebras, as the bar construction `B_*(C, O, R)` in the base (`C` with the action `μ ∘ Cθ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 210–211.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8 (two-sided
monadic bar construction, (8.5)); §9, (9.4); Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 23.3.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def TwoSidedBar.forgetFree {R : O.Algebra} (B : O.TwoSidedBar R (freeRightModule θ)) :
    O.TwoSidedBar R (RightModule.restrict θ (toRightModule C)) where
  toSimplicialObject := B.toSimplicialObject ⋙ C.forget
  iso q := C.forget.mapIso (B.iso q)
  δ_eq k i := by
    refine (congrArg C.forget.map (B.δ_eq k i)).trans ?_
    simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv]
    congr 2
    cases i using Fin.cases <;> rfl
  σ_eq k j := (congrArg C.forget.map (B.σ_eq k j)).trans (by
    simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv]
    rfl)

/-- The comparison `B(O, O, R) ⟶ B(C, O, R) = VR` of the zig-zag `R ← B(O, O, R) ⟶ VR`, on
underlying objects: the realization of the levelwise maps `θ_{Oᵠ R} : O Oᵠ R ⟶ C Oᵠ R`
(`TwoSidedBar.map` along `toRightModuleHom θ`), followed by the identification `L.iso` of the
realization of `B_*(C, O, R) ⋙ U` with the underlying object of the `C`-algebra realization of
`B_*(C, O, R)`, which is the underlying object of `VR = barReplacement θ L B`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 210–211.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8 (two-sided
monadic bar construction, (8.5)); §9, (9.4); Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 23.3.
Catalogue: ht-con-the-bar-construction-spectrum-vr-for-an-operad-over-l. -/
def AlgebraRealization.barReplacementComparison {real : SimplicialObject 𝒞 ⥤ 𝒞}
    {κ : ((SimplicialObject.whiskering _ _).obj C.forget ⋙ real) ⋙ C.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (C.forget ⋙ C.toFunctor) ⋙ real}
    (L : C.AlgebraRealization real κ) {R : O.Algebra} (B₀ : O.TwoSidedBar R (toRightModule O))
    (B : O.TwoSidedBar R (freeRightModule θ)) :
    real.obj B₀.toSimplicialObject ⟶ (L.functor.obj B.toSimplicialObject).A :=
  real.map (B₀.map B.forgetFree (𝟙 R) (toRightModuleHom θ)) ≫
    (L.iso.app B.toSimplicialObject).inv

/-- A map of pair-monads `θ[1] : O[1] ⟶ C[1]` over `θ : O ⟶ C`: a map of monads on pairs whose
first coordinate is `θ` under the identifications `O X ⟶ O[1](X; Y)₁`, `C X ⟶ C[1](X; Y)₁` given by
the first coordinate of the unit of the free-module monads (invertible by `PairMonad.fst_isIso`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 211.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
structure PairMonad.Hom {𝒟 : Type u} [Category.{v} 𝒟] (P : O.PairMonad 𝒟) (P' : C.PairMonad 𝒟)
    where
  /-- The map of monads on pairs `θ[1]`. -/
  toHom : P.toMonad ⟶ P'.toMonad
  /-- Its first coordinate is `θ`. -/
  fst_comm (X : 𝒞) (Y : 𝒟) :
    (P.module.η.app (O.free.obj X, Y)).1.f ≫ (toHom.app (X, Y)).1 =
      θ.app X ≫ (P'.module.η.app (C.free.obj X, Y)).1.f

variable {θ} in
/-- `VM`, for a map of pair-monads `θ[1] : O[1] ⟶ C[1]` over `θ : O ⟶ C` and an `O[1]`-algebra
`(R; M)`: the second coordinate of `(VR; VM) = B(C[1], O[1], (R; M))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 211.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
def PairMonad.barReplacementModule {𝒟 : Type u} [Category.{v} 𝒟] {P : O.PairMonad 𝒟}
    {P' : C.PairMonad 𝒟} (Θ : PairMonad.Hom θ P P') {real : SimplicialObject (𝒞 × 𝒟) ⥤ 𝒞 × 𝒟}
    {κ : ((SimplicialObject.whiskering _ _).obj P'.toMonad.forget ⋙ real) ⋙ P'.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P'.toMonad.forget ⋙ P'.toMonad.toFunctor) ⋙ real}
    (L : P'.toMonad.AlgebraRealization real κ) {RM : P.toMonad.Algebra}
    (B : P.toMonad.TwoSidedBar RM (freeRightModule Θ.toHom)) : 𝒟 :=
  (L.barReplacement Θ.toHom B).A.2

variable {θ} in
/-- The second coordinate `B(O[1], O[1], (R; M))₂ ⟶ VM` of the comparison of pairs
`B(O[1], O[1], (R; M)) ⟶ (VR; VM)` (`barReplacementComparison` at `θ[1]`); its target is the
second coordinate of the realization of `B_*(C[1], O[1], (R; M))`, which is `VM`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 211.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-bar-construction-module-vm-for-an-operad-over-l. -/
def PairMonad.barReplacementModuleComparison {𝒟 : Type u} [Category.{v} 𝒟] {P : O.PairMonad 𝒟}
    {P' : C.PairMonad 𝒟} (Θ : PairMonad.Hom θ P P') {real : SimplicialObject (𝒞 × 𝒟) ⥤ 𝒞 × 𝒟}
    {κ : ((SimplicialObject.whiskering _ _).obj P'.toMonad.forget ⋙ real) ⋙ P'.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P'.toMonad.forget ⋙ P'.toMonad.toFunctor) ⋙ real}
    (L : P'.toMonad.AlgebraRealization real κ) {RM : P.toMonad.Algebra}
    (B₀ : P.toMonad.TwoSidedBar RM (toRightModule P.toMonad))
    (B : P.toMonad.TwoSidedBar RM (freeRightModule Θ.toHom)) :
    (real.obj B₀.toSimplicialObject).2 ⟶ (L.functor.obj B.toSimplicialObject).A.2 :=
  (L.barReplacementComparison Θ.toHom B₀ B).2

variable [HasColimitsOfShape WalkingReflexivePair 𝒞]
  [PreservesColimitsOfShape WalkingReflexivePair (C : 𝒞 ⥤ 𝒞)]

/-- `C`-algebras have reflexive coequalizers, created by the forgetful functor, when `C`
preserves those of the base.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, equation (5.9), p. 27.
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
instance hasColimitsOfShape_walkingReflexivePair_algebra :
    HasColimitsOfShape WalkingReflexivePair C.Algebra :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape C.forget

/-- The reflexive pair `Cξ, μ ∘ Cθ : C O A ⇉ C A` of free `C`-algebras, common section `C η`,
natural in the `O`-algebra `A`.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, equation (5.9), p. 27.
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
def extensionOfScalarsDiagram : O.Algebra ⥤ WalkingReflexivePair ⥤ C.Algebra where
  obj A := reflexivePair (C.free.map A.a) ((freeRightModule θ).act.app A.A)
    (C.free.map (O.η.app A.A)) (by rw [← Functor.map_comp, A.unit, Functor.map_id])
    ((freeRightModule θ).unit A.A)
  map {A A'} g := reflexivePair.mkNatTrans (C.free.map g.f) (C.free.map (O.map g.f))
    (by
      change C.free.map A.a ≫ C.free.map g.f = C.free.map (O.map g.f) ≫ C.free.map A'.a
      rw [← Functor.map_comp, ← Functor.map_comp, g.h])
    (((freeRightModule θ).act.naturality g.f).symm)
    (by
      change C.free.map (O.η.app A.A) ≫ C.free.map (O.map g.f) =
        C.free.map g.f ≫ C.free.map (O.η.app A'.A)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (O.η.naturality g.f).symm)
  map_id A := by
    ext x; cases x <;> simp only [Algebra.id_f, Functor.map_id, NatTrans.id_app] <;> rfl
  map_comp f g := by
    ext x; cases x <;> simp only [Algebra.comp_f, Functor.map_comp, NatTrans.comp_app] <;> rfl

/-- *Extension of scalars* `f_! : S[O] ⥤ S[C]` along `θ : O ⟶ C` (also `C ⊗_O A`): `f_! A` is the
coequalizer in `C`-algebras of `Cξ, μ ∘ Cθ : C O A ⇉ C A`, reflexive via `C η`.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, equation (5.9), p. 27.
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
def extensionOfScalars : O.Algebra ⥤ C.Algebra :=
  extensionOfScalarsDiagram θ ⋙ colim

/-- The quotient map `C A ⟶ f_! A` of free `C`-algebras.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, equation (5.9), p. 27.
Catalogue: ht-con-left-adjoint-f-to-restriction-of-scalars-along-a-map-of-oper. -/
def extensionOfScalarsπ (A : O.Algebra) : C.free.obj A.A ⟶ (extensionOfScalars θ).obj A :=
  colimit.ι ((extensionOfScalarsDiagram θ).obj A) WalkingReflexivePair.zero

/-- `C ⊗ V`, the free `C`-algebra `C V`.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Remark 5.12, p. 27.
Catalogue: ht-not-tensor-notation-c-v-and-d-c-a. -/
scoped notation:70 C " ⊗ₒ " V:71 =>
  Prefunctor.obj (CategoryTheory.Functor.toPrefunctor (CategoryTheory.Monad.free C)) V

/-- `D ⊗_C A`, the extension of scalars `f_! A` along `θ : C ⟶ D`.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Remark 5.12, p. 27.
Catalogue: ht-not-tensor-notation-c-v-and-d-c-a. -/
scoped notation:70 D " ⊗ₒ[" θ "] " A:71 =>
  Prefunctor.obj
    (CategoryTheory.Functor.toPrefunctor (CategoryTheory.Monad.extensionOfScalars (C := D) θ)) A

end CategoryTheory.Monad

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The spaces `C(n)` of an operad over `L` are *`E∞`*: every `C(n)` is contractible and `Σₙ` acts
freely on it.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Definition 5.17, p. 30.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
structure SigmaObjectOverL.IsEInfinity (C : SigmaObjectOverL.{u, w} U) : Prop where
  /-- Each `C(n)` is contractible. -/
  contractible : ∀ n, ContractibleSpace (C.ops n)
  /-- `Σₙ` acts freely on `C(n)`. -/
  free : ∀ {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n)), C.act c σ = c → σ = 1

variable (U) in
/-- An *`E∞` operad over `L`*: an operad `C` over `L`, with its unit and its composition, such that
every `C(n)` is contractible and `Σₙ` acts freely on it. Its algebras `S[C]` are those of its
free-algebra monad, an `OperadMonad`.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Definition 5.17, p. 30.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
structure EInfinityOperadOverL extends ComplementaryLemmas.OperadOverL.{u, w} U where
  /-- `C` is `E∞`. -/
  isEInfinity : toSigmaObjectOverL.IsEInfinity

end CoordinateFree

namespace ComplementaryLemmas.OperadMonad

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)

/-- Weak equivalences of `C`-algebras: maps whose underlying map of spectra is one.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Definition 5.17, p. 30.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
def weakEquivalences : MorphismProperty T.toMonad.Algebra :=
  fun _ _ f => Spectrum.IsWeakEquivalence f.f

/-- `ho S[C]`: `C`-algebras with the weak equivalences inverted.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Definition 5.17, p. 30.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
abbrev HomotopyCategory : Type _ :=
  T.weakEquivalences.Localization

end ComplementaryLemmas.OperadMonad

/-- `ho S[E∞] = ho S[C]` for the chosen `E∞` operad `C` over `L` and its free-algebra monad `T`.
That it is independent of the choice up to equivalence, ABGHR Corollary 5.16, is not shown here.
Original citation: Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra.
See more: ABGHR, Units of ring spectra, Definition 5.17, p. 30.
Catalogue: ht-def-the-homotopy-category-of-e-ring-spectra-ho-s-e. -/
abbrev CoordinateFree.EInfinityOperadOverL.HomotopyCategory {U : Type u} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (O : EInfinityOperadOverL U)
    (T : ComplementaryLemmas.OperadMonad.{u, v, w} O.toOperadOverL) : Type _ :=
  T.HomotopyCategory
