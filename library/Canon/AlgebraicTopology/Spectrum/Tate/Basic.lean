import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Spectrum.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.SingleObj

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction I.1.7.
Catalogue: ht-con-norm-map-7. -/
local instance homCategoryQCatTate (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- A *`G`-equivariant object* of an ∞-category `C`: a map `BG ⟶ C` from the classifying space
`BG = N(SingleObj G)` of the group `G`; they form `C^{BG} = localSystems BG C`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.1.2.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.2.1.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.2.4.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.1.5(i).
See more: Lurie, Higher Algebra, Example 6.1.6.2.
Catalogue: ht-def-g-equivariant-object-in-an-category. -/
abbrev EquivariantObject (G : Type u) [Group G] (C : SSet.{u}) : Type u :=
  nerve (SingleObj G) ⟶ C

/-- A *spectrum with `G`-action*: a `G`-equivariant object of the ∞-category of spectra
`Sp = SSet.infinityCategoryOfSpectra`, a map `BG ⟶ Sp` (`G` small, lifted to the universe of `Sp`).
See more: Nikolaus–Scholze, On topological cyclic homology, Remark I.1.4, p. 11.
Catalogue: ht-def-spectrum-with-g-action. -/
abbrev SpectrumWithGAction (G : Type u) [Group G] : Type (u + 1) :=
  EquivariantObject (ULift.{u + 1} G) infinityCategoryOfSpectra.{u}

/-- The *homotopy fixed points functor* `(-)^{hG} : C^{BG} ⟶ C`, `F ↦ lim_{BG} F`: the right
adjoint `R = C^*(BG; -)` of the constant functor `δ : C ⟶ C^{BG}` (`adj` a choice of it; only
`BG`-limits are assumed, no left adjoint).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.1.5(ii).
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.2.5.
Catalogue: ht-def-homotopy-fixed-points. -/
abbrev homotopyFixedPoints {G : Type u} [Group G] {C : QCat.{u}}
    {R : localSystems (nerve (SingleObj G)) C ⟶ C}
    (_adj : Bicategory.Adjunction (constLocalSystem _ C) R) :
    localSystems (nerve (SingleObj G)) C ⟶ C :=
  R

/-- The *homotopy fibre* `X ×_{Y × Y} Y^{Δ¹}` of `f : X ⟶ Y` over `y`: pairs of a vertex
`x` and a path `f x ⟶ y` (the homotopy fibre when `Y` is a Kan complex).
See more: Nikolaus–Scholze, On topological cyclic homology, §I.1, unnumbered prose, p. 12.
Catalogue: ht-def-1-truncated-map. -/
noncomputable def homotopyFiber {X Y : SSet.{u}} (f : X ⟶ Y) (y : Y _⦋0⦌) : SSet.{u} :=
  pullback (lift f (const y))
    (lift (evalAt Y (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌))
      (evalAt Y (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)))

/-- A map `f : X ⟶ Y` of Kan complexes is *`(-1)`-truncated*: every homotopy fibre is empty or
contractible (its map to `Δ⁰` is a trivial fibration).
See more: Nikolaus–Scholze, On topological cyclic homology, §I.1, unnumbered prose, p. 12.
Catalogue: ht-def-1-truncated-map. -/
def IsMinusOneTruncated {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) : Prop :=
  ∀ y : Y _⦋0⦌,
    IsEmpty ((homotopyFiber f y) _⦋0⦌) ∨ trivialFibrations (toUnit (homotopyFiber f y))

/-- `N : f_! ⟶ f_*` is the *norm map* `Nm_f` of a Kan fibration `f : X ⟶ Y` of Kan complexes
built from an equivalence `Nm_δ : δ_! ≅ δ_*` (Construction I.1.7): `p = f^*` with adjoints
`L ⊣ p ⊣ R`, `W = X ×_Y X` (a strict pullback, which is the homotopy pullback as `f` is a Kan
fibration) with projections `p₀, p₁`, the diagonal `δ`, and the family `p₀^* ⟶ p₁^*` of `N`
(`localSystemNormMate`) is `p₀^* ⟶ p₀^* δ^* δ_* = δ_* ≅ δ_! = p₁^* δ^* δ_! ⟶ p₁^*` (unit,
`Nm_δ⁻¹`, counit). Right adjointability of the square (HA Lemma 6.1.6.3) makes `N` unique.
Kan fibrations only. Not claimed: Construction I.1.7 for a map of Kan complexes that is not a Kan
fibration (e.g. for `G` nontrivial, the diagonal `BG ⟶ BG × BG`, the point `Δ⁰ ⟶ BG`): there
the predicate is false for every `N`, and the replacement of `f` by an equivalent Kan fibration
is not built in. Not proved here: existence and uniqueness of `N` (HA Lemma 6.1.6.3) beyond
`f = 𝟙`, and the invariance of `N` under fibrant replacement.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction I.1.7.
Catalogue: ht-con-norm-map-7. -/
def IsNormMap {X Y W : SSet.{u}} {C A : QCat.{u}} (f : X ⟶ Y) {p : A ⟶ localSystems X C}
    {L R : localSystems X C ⟶ A} (adjL : Bicategory.Adjunction L p)
    (adjR : Bicategory.Adjunction p R) {p₀ p₁ : W ⟶ X} (hπ : p₀ ≫ f = p₁ ≫ f)
    (hsq : p ≫ localSystemPullback p₀ C = p ≫ localSystemPullback p₁ C) {δ : X ⟶ W}
    (hδ₀ : δ ≫ p₀ = 𝟙 X) (hδ₁ : δ ≫ p₁ = 𝟙 X) (D : LocalSystemPushforward δ C)
    (Nmδ : D.pushLeft ≅ D.pushRight) (N : L ⟶ R) : Prop :=
  have h (q : W ⟶ X) (hq : δ ≫ q = 𝟙 X) :
      localSystemPullback q C ≫ localSystemPullback δ C = 𝟙 _ :=
    ObjectProperty.hom_ext _ (by
      change (pre q).app C.obj ≫ (pre δ).app C.obj = 𝟙 _
      rw [← NatTrans.comp_app, ← pre_map, hq, pre_id, NatTrans.id_app])
  KanComplex Y ∧ modelCategoryQuillen.J.rlp f ∧
    IsLocalSystemPullback f p ∧ Nonempty (IsLimit (PullbackCone.mk p₀ p₁ hπ)) ∧
    localSystemNormMate adjL adjR hsq N =
      (Bicategory.rightUnitor _).inv ≫ Bicategory.whiskerLeft _ D.rightAdj.unit ≫
        (Bicategory.associator _ _ _).inv ≫
        Bicategory.whiskerRight (eqToHom (h p₀ hδ₀)) _ ≫ (Bicategory.leftUnitor _).hom ≫
        Nmδ.inv ≫ (Bicategory.leftUnitor _).inv ≫
        Bicategory.whiskerRight (eqToHom (h p₁ hδ₁).symm) _ ≫
        (Bicategory.associator _ _ _).hom ≫ Bicategory.whiskerLeft _ D.leftAdj.counit ≫
        (Bicategory.rightUnitor _).hom

/-- `y` is the *Tate construction* `X^{tG} = cofib(Nm_G : X_{hG} ⟶ X^{hG})` of a vertex `X` of
`C^{BG}`, for `G` finite and `C` stable: a cofiber of the component at `X` (through a homotopy
`T` representing it, from `C_*(BG; -)` at `0` to `C^*(BG; -)` at `1` on the nose) of a norm map
`Nm_G : C_*(BG; -) ⟶ C^*(BG; -)` of `BG ⟶ *` (Construction I.1.7) for an equivalence `Nm_δ` of
the diagonal `δ : BG ⟶ BG × BG`, whose family over `BG × BG` is also `∫_e ρ dμ_e` for the
Kan-fibrant model `e : Fun(Δ¹, BG) ⟶ BG × BG` of `δ` (the path fibration, `δ = e ∘ const`),
`μ_e = Nm_e⁻¹` its ambidexterity transformation and `ρ` the class of path transport:
Intended, not proved: `Nm_δ` is `Nm_e` transported along `const : BG ≃ Fun(Δ¹, BG)`.
Absolute case only, objectwise: only the first sentence of Definition I.1.13 is declared; its
second, `(-)^{tG} : C^{BH} ⟶ C^{B(H/G)}`, `X ↦ cofib(Nm_f : f_! X ⟶ f_* X)` for `G` normal in `H`
and the projection `f : BH ⟶ B(H/G)`, is not. Not proved here: that the `Nm_G` satisfying these
conditions is unique and is the `Nm_G` of Definition I.1.10.
`Nm_δ` is existential; the code ties it to `Nm_e` only by equating the two families of `Nm_G`;
the transport along `const` is not proved. The `Nm_δ` of the `IsNormMap` conjunct is existential
and not itself pinned; only the family of `Nm_G` is fixed (by the `E.integral` clause).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.1.13.
See more: Lurie, Higher Algebra, Definition 6.1.6.24.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 4.4.14,
unnumbered.
Catalogue: ht-def-tate-construction. -/
def IsTateConstruction {G : Type u} [Group G] {C : QCat.{u}}
    (H : LocalSystemHomology (nerve (SingleObj G)) C)
    (X : (localSystems (nerve (SingleObj G)) C).obj _⦋0⦌) (y : C.obj _⦋0⦌) : Prop :=
  let B := nerve (SingleObj G)
  have hsq : constLocalSystem B C ≫ localSystemPullback (fst B B) C =
      constLocalSystem B C ≫ localSystemPullback (snd B B) C :=
    ObjectProperty.hom_ext _ (by
      change curry (snd _ _) ≫ (pre (fst _ _)).app _ = curry (snd _ _) ≫ (pre (snd _ _)).app _
      rw [curry_pre_app, curry_pre_app, whiskerRight_snd, whiskerRight_snd])
  Finite G ∧ IsStableCategory C.obj ∧
    ∃ (E : LocalSystemPushforward (pathFibration B) C) (Nme : E.pushLeft ≅ E.pushRight)
      (ρ : localSystemPullback (fst B B) C ≫ localSystemPullback (pathFibration B) C ⟶
        localSystemPullback (snd B B) C ≫ localSystemPullback (pathFibration B) C)
      (D : LocalSystemPushforward (lift (𝟙 B) (𝟙 B)) C) (Nmδ : D.pushLeft ≅ D.pushRight)
      (Nm : H.homology ⟶ H.cohomology) (T : (localSystems B C).obj ⊗ Δ[1] ⟶ C.obj),
      IsAmbidexterityTransformationAlong C (pathFibration B) (localSystemPullback _ C)
        E.leftAdj E.rightAdj Nme.inv ∧ IsHomotopyClassOf ρ (pathTransport B C) ∧
      IsNormMap (toUnit B) H.homologyAdj H.cohomologyAdj (toUnit_unique _ _) hsq
        (lift_fst (𝟙 B) (𝟙 B)) (lift_snd (𝟙 B) (𝟙 B)) D Nmδ Nm ∧
      localSystemNormMate H.homologyAdj H.cohomologyAdj hsq Nm = E.integral Nme.inv ρ ∧
      IsHomotopyClassOf Nm T ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ T = H.homology.hom ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ T = H.cohomology.hom ∧
      IsCofiberOf (Edge.mk' (yonedaEquiv (lift (const X) (𝟙 _) ≫ T))) y

/-- `F`, a vertex of `Fun(C^{BG}, C)`, is the *Tate construction functor*
`(-)^{tG} = cofib(Nm_G : (-)_{hG} ⟶ (-)^{hG}) : C^{BG} ⟶ C`, for `G` finite and `C` stable: a
cofiber in `Fun(C^{BG}, C)` of the edge `curry T` for a homotopy `T` representing the norm map
`Nm_G : C_*(BG; -) ⟶ C^*(BG; -)` (from `C_*(BG; -)` to `C^*(BG; -)` on the nose), with the same
conditions on `Nm_G` as in `IsTateConstruction` (its objectwise form: `y` a cofiber of the
component of `T` at `X`).
Absolute case only: only the first sentence of Definition I.1.13 is declared; its second, the
functor `C^{BH} ⟶ C^{B(H/G)}`, `X ↦ cofib(Nm_f : f_! X ⟶ f_* X)` for `G` normal in `H` and the
projection `f : BH ⟶ B(H/G)`, is not. Not proved here: that the `Nm_G` satisfying these
conditions is unique and is the `Nm_G` of Definition I.1.10, and that the component of `F` at `X`
satisfies `IsTateConstruction`.
`Nm_δ` is existential; the code ties it to `Nm_e` only by equating the two families of `Nm_G`;
the transport along `const` is not proved. The `Nm_δ` of the `IsNormMap` conjunct is existential
and not itself pinned; only the family of `Nm_G` is fixed (by the `E.integral` clause).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.1.13.
See more: Lurie, Higher Algebra, Definition 6.1.6.24.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 4.4.14,
unnumbered.
Catalogue: ht-def-tate-construction. -/
def IsTateFunctor {G : Type u} [Group G] {C : QCat.{u}}
    (H : LocalSystemHomology (nerve (SingleObj G)) C)
    (F : ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) _⦋0⦌) : Prop :=
  let B := nerve (SingleObj G)
  have hsq : constLocalSystem B C ≫ localSystemPullback (fst B B) C =
      constLocalSystem B C ≫ localSystemPullback (snd B B) C :=
    ObjectProperty.hom_ext _ (by
      change curry (snd _ _) ≫ (pre (fst _ _)).app _ = curry (snd _ _) ≫ (pre (snd _ _)).app _
      rw [curry_pre_app, curry_pre_app, whiskerRight_snd, whiskerRight_snd])
  Finite G ∧ IsStableCategory C.obj ∧
    ∃ (E : LocalSystemPushforward (pathFibration B) C) (Nme : E.pushLeft ≅ E.pushRight)
      (ρ : localSystemPullback (fst B B) C ≫ localSystemPullback (pathFibration B) C ⟶
        localSystemPullback (snd B B) C ≫ localSystemPullback (pathFibration B) C)
      (D : LocalSystemPushforward (lift (𝟙 B) (𝟙 B)) C) (Nmδ : D.pushLeft ≅ D.pushRight)
      (Nm : H.homology ⟶ H.cohomology) (T : (localSystems B C).obj ⊗ Δ[1] ⟶ C.obj),
      IsAmbidexterityTransformationAlong C (pathFibration B) (localSystemPullback _ C)
        E.leftAdj E.rightAdj Nme.inv ∧ IsHomotopyClassOf ρ (pathTransport B C) ∧
      IsNormMap (toUnit B) H.homologyAdj H.cohomologyAdj (toUnit_unique _ _) hsq
        (lift_fst (𝟙 B) (𝟙 B)) (lift_snd (𝟙 B) (𝟙 B)) D Nmδ Nm ∧
      localSystemNormMate H.homologyAdj H.cohomologyAdj hsq Nm = E.integral Nme.inv ρ ∧
      IsHomotopyClassOf Nm T ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ T = H.homology.hom ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ T = H.cohomology.hom ∧
      IsCofiberOf (Edge.mk' (yonedaEquiv (curry T))) F

end SSet

/-- A finite `G`-set is *free*: its action is free, Mathlib's `IsCancelSMul G X.V` (`g • x = x`
only for `g = 1`, `isCancelSMul_iff_eq_one_of_smul_eq`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 75, prose.
Catalogue: ht-def-category-of-finite-free-g-sets. -/
def Action.IsFree {G : Type u} [Group G] : ObjectProperty (Action FintypeCat.{u} G) :=
  fun X => IsCancelSMul G X.V

/-- The category `Free_G` of finite free `G`-sets (the source: `G = C_p`), full in the finite
`G`-sets `Action FintypeCat G`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 75, prose.
Catalogue: ht-def-category-of-finite-free-g-sets. -/
abbrev FiniteFreeGSet (G : Type u) [Group G] :=
  (Action.IsFree (G := G)).FullSubcategory

/-- The *orbit functor* `Free_G ⟶ Fin`, `S ↦ S/G = MulAction.orbitRel.Quotient G S` (written
`S̄` in the source), on maps `Quotient.map` of the underlying equivariant map.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 75, prose.
Catalogue: ht-def-category-of-finite-free-g-sets. -/
noncomputable def FiniteFreeGSet.orbitFunctor (G : Type u) [Group G] :
    FiniteFreeGSet G ⥤ FintypeCat.{u} where
  obj X := have := Fintype.ofFinite (MulAction.orbitRel.Quotient G X.obj.V)
    FintypeCat.of (MulAction.orbitRel.Quotient G X.obj.V)
  map {X Y} f := FintypeCat.homMk (Quotient.map f.hom.hom (by
    rintro a b ⟨g, rfl⟩
    exact ⟨g, (congrArg (fun k => k b) (f.hom.comm g)).symm⟩))
  map_id X := FintypeCat.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn
    rfl
  map_comp f g := FintypeCat.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn
    rfl

/-- A finite free `G`-set is a *`G`-torsor*: it is nonempty and the action is transitive (one
orbit), so it is non-canonically isomorphic to `G` acting on itself.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 80, prose (within the proof of
Proposition III.3.6).
Catalogue: ht-def-category-of-g-torsors. -/
def FiniteFreeGSet.IsTorsor {G : Type u} [Group G] : ObjectProperty (FiniteFreeGSet G) :=
  fun X => Nonempty X.obj.V ∧ MulAction.IsPretransitive G X.obj.V

/-- The category `Tor_G` of `G`-torsors, full in `Free_G` (the source: `G = C_p`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 80, prose (within the proof of
Proposition III.3.6).
Catalogue: ht-def-category-of-g-torsors. -/
abbrev TorsorCat (G : Type u) [Group G] :=
  (FiniteFreeGSet.IsTorsor (G := G)).FullSubcategory
