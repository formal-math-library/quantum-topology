import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Relative
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.AlgebraicTopology.Quasicategory.Operad.Unit
import Canon.AlgebraicTopology.Quasicategory.Operad.Nonunital
/-!
# Augmented algebras

Stable monoidal ∞-categories over an ∞-operad, augmented algebra objects in them with the
augmentation ideal functor, and augmented algebras over a commutative algebra with the free module
functors.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {O C : SSet.{u}}

/-- `q : C^⊗ ⟶ O^⊗` is a *coCartesian fibration of ∞-operads*: a coCartesian fibration,
with `C^⊗ ⟶ N(Fin∗)` an ∞-operad, carrying inert edges to inert edges.
See more: Lurie, Higher Algebra, Definition 7.3.4.1.
Catalogue: ht-def-stable-o-monoidal-category. -/
def IsCocartesianFibrationOfOperads (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) : Prop :=
  IsCocartesianFibration q ∧ IsInfinityOperad (q ≫ pO) ∧
    ∀ e, IsInertOver (q ≫ pO) e → IsInertOver pO (q.app _ e)

/-- `q : C^⊗ ⟶ O^⊗` is a *stable `O`-monoidal ∞-category*: `O^⊗` is an ∞-operad, `q` is a
coCartesian fibration of ∞-operads, each fibre `C_X` over a colour is stable, and for every
operation `α ∈ Mul_O({Xᵢ}, Y)` the functor `α_! : ∏ᵢ C_{Xᵢ} ⟶ C_Y` is exact in each variable
separately (no condition for `n = 0`).
See more: Lurie, Higher Algebra, Definition 7.3.4.1.
Catalogue: ht-def-stable-o-monoidal-category. -/
structure IsStableOMonoidal (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) : Prop where
  operad : IsInfinityOperad pO
  cocartesian : IsCocartesianFibrationOfOperads pO q
  stable (X : O _⦋0⦌) : pO.app _ X = finStarVertex 1 → IsStableCategory (fiber q X)
  exact (n : ℕ) (α : O _⦋1⦌) (X : Fin n → O _⦋0⦌) (ρ : Fin n → O _⦋1⦌)
    (P : ∏ᶜ (fun i => fiber q (X i)) ⟶ C) (F : ∏ᶜ (fun i => fiber q (X i)) ⟶ fiber q (O.δ 0 α)) :
    IsMultimorphism pO α → pO.app _ (O.δ 1 α) = finStarVertex n →
    (∀ i, O.δ 1 (ρ i) = O.δ 1 α ∧ O.δ 0 (ρ i) = X i ∧
      pO.app _ (ρ i) = finStarEdge (FinPointed.proj n i) ∧ IsInertOver pO (ρ i)) →
    (∀ i, ∃ H, IsCocartesianTransportOver q (ρ i) P
      (Pi.π _ i ≫ pullback.fst q (const (X := Δ[0]) (X i))) H) →
    (∃ H, IsCocartesianTransportOver q α P (F ≫ pullback.fst _ _) H) →
    ∀ (i : Fin n) (c : ∀ j, (fiber q (X j)) _⦋0⦌), IsExactFunctor (insertAt _ c i ≫ F)

/-- `Alg^aug_O(C)`: the full subcategory of `Fun(Δ¹, Alg_O(C))` on the *augmented `O`-algebra
objects*, the edges `A ⟶ A₀` whose target `A₀` is an initial object of `Alg_O(C)`.
See more: Lurie, Higher Algebra, Definition 7.3.4.3.
Catalogue: ht-def-augmented-algebra-object. -/
def augmentedAlgebrasOfInitial (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) :
    ((ihom Δ[1]).obj (algebraObjects q pO : SSet.{u})).Subcomplex :=
  fullSubcomplex _ fun v => IsHomInitial (algebraObjects q pO : SSet.{u})
    ((evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 1)).app _ v)

/-- `Fun_O(O, C)`, the maps `O = O^⊗_⟨1⟩ ⟶ C^⊗` over `O^⊗`.
See more: Lurie, Higher Algebra, Definition 7.3.4.3.
Catalogue: ht-def-augmentation-ideal-3. -/
abbrev underlyingSections (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) : SSet.{u} :=
  relativeFunctorSpace (underlyingι pO) q

/-- The restriction `θ : Alg_O(C) ⟶ Fun_O(O, C)` along `O ⟶ O^⊗`.
See more: Lurie, Higher Algebra, Definition 7.3.4.3.
Catalogue: ht-def-augmentation-ideal-3. -/
def algebraRestriction (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) :
    (algebraObjects q pO : SSet.{u}) ⟶ underlyingSections pO q :=
  Subcomplex.ι _ ≫ relativeFunctorSpace.precomp (underlyingι pO) (Category.comp_id _) q

/-- The edge `k : W ⟶ x` exhibits `W` as a *fiber* of `f : x ⟶ y`: a pullback square
`W ⟶ x ⟶ y`, `W ⟶ z ⟶ y` with `z` a zero object.
See more: Lurie, Higher Algebra, Definition 7.3.4.3.
Catalogue: ht-def-augmentation-ideal-3. -/
def IsFiberOf {S : SSet.{u}} (k f : S _⦋1⦌) : Prop :=
  ∃ (w x y z : S _⦋0⦌) (k' : Edge w x) (f' : Edge x y) (a : Edge w z) (b : Edge z y)
    (h : Edge w y) (τ₁ : Edge.CompStruct a b h) (τ₂ : Edge.CompStruct k' f' h),
    k'.edge = k ∧ f'.edge = f ∧ IsZeroVertex S z ∧ IsPullbackSquare τ₁ τ₂

/-- The *augmentation ideal* functor `Alg^aug_O(C) ⟶ Fun_O(O, C)` of a stable `O`-monoidal
`C^⊗`: a transformation `incl : I ⟶ θ ∘ ev₀` whose component at `A ⟶ A₀` exhibits `I(A)` as a
fiber of `θ(A) ⟶ θ(A₀)`.
See more: Lurie, Higher Algebra, Definition 7.3.4.3.
Catalogue: ht-def-augmentation-ideal-3. -/
structure AugmentationIdealFunctor (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) where
  stable : IsStableOMonoidal pO q
  /-- The inclusion of the augmentation ideals, a transformation from the augmentation ideal functor
  to the underlying functor of algebras. -/
  incl : (augmentedAlgebrasOfInitial pO q : SSet.{u}) ⊗ Δ[1] ⟶ underlyingSections pO q
  incl_one : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ incl =
    (augmentedAlgebrasOfInitial pO q).ι ≫ evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 0) ≫
      algebraRestriction pO q
  isFiber (v : (augmentedAlgebrasOfInitial pO q : SSet.{u}) _⦋0⦌) :
    IsFiberOf (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ incl))
      ((algebraRestriction pO q).app _
        (edgeOfArrowVertex ((augmentedAlgebrasOfInitial pO q).ι.app _ v)))

/-- The augmentation ideal functor `A ↦ I(A)`, the source of `incl`.
See more: Lurie, Higher Algebra, Definition 7.3.4.3.
Catalogue: ht-def-augmentation-ideal-3. -/
def AugmentationIdealFunctor.functor {pO : O ⟶ finPointedNerve.{u}} {q : C ⟶ O}
    (I : AugmentationIdealFunctor pO q) :
    (augmentedAlgebrasOfInitial pO q : SSet.{u}) ⟶ underlyingSections pO q :=
  lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ I.incl

/-- An *augmented `A`-algebra* in the ∞-category `X = CAlg` of E∞-rings (for `X` any
∞-category, e.g. `algebraObjects q (𝟙 _)` for `q : Sp^⊗ ⟶ N(Fin∗)`): an object `B` with
`A ⟶ B` and an augmentation `B ⟶ A` whose composite is `id_A`, a pointed object of `X_{/A}`.
See more: Lurie, Higher Algebra, §7.3.4, unnumbered prose.
Catalogue: ht-def-augmented-algebra-2. -/
structure AugmentedAlgebra {X : SSet.{u}} (A : X _⦋0⦌) where
  /-- The underlying algebra. -/
  obj : X _⦋0⦌
  /-- The map from `A` to the algebra. -/
  unit : Edge A obj
  /-- The augmentation. -/
  aug : Edge obj A
  /-- The augmentation after the map from `A` is the identity of `A`. -/
  retract : Edge.CompStruct unit aug (Edge.id A)

/-- The fat slice `X_{/A} = Fun(Δ¹, X) ×_X {A}` (arrows `B ⟶ A`).
See more: Lurie, Higher Algebra, §7.3.4, unnumbered prose.
Catalogue: ht-con-the-fiber-of-augmentation-functor-f-sp-calg-a-mod-a. -/
abbrev fatSliceOver (X : SSet.{u}) (A : X _⦋0⦌) : SSet.{u} :=
  fiber (evalAt (K := Δ[1]) X (stdSimplex.obj₀Equiv.symm 1)) A

/-- The identity arrow `id_x`, the constant vertex of `Fun(Δ¹, X)` at `x`.
See more: Lurie, Higher Algebra, §4.1.1, unnumbered (paragraph after Proposition 4.1.1.20).
Catalogue: ht-def-square-zero-extension-2. -/
def ihomIdArrowVertex {X : SSet.{u}} (x : X _⦋0⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (const x))

/-- Both ends of `id_x` are `x`.
See more: Lurie, Higher Algebra, §4.1.1, unnumbered (paragraph after Proposition 4.1.1.20).
Catalogue: ht-def-square-zero-extension-2. -/
theorem idArrowVertex_comp_evalArrow {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 2) :
    yonedaEquiv.symm (ihomIdArrowVertex x) ≫ evalArrow X i = const x := by
  rw [ihomIdArrowVertex, Equiv.symm_apply_apply, evalArrow, ← Category.assoc, comp_lift, comp_const,
    Category.comp_id, ← Category.id_comp (curry (const x)), ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_curry_ihom_ev_app, comp_const]

/-- `id_c` as a vertex of `K_O ×_{O^⊗} {c}`, given that it is semi-inert.
See more: Lurie, Higher Algebra, §4.1.1, unnumbered (paragraph after Proposition 4.1.1.20).
Catalogue: ht-def-square-zero-extension-2. -/
def operadIdArrowToOne (pO : O ⟶ finPointedNerve.{u}) (c : O _⦋0⦌)
    (h : ihomIdArrowVertex c ∈ (semiInertArrowCategory pO).obj (Opposite.op ⦋0⦌)) :
    (operadSemiInertArrowsToOne pO c) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm ⟨ihomIdArrowVertex c, h⟩) (𝟙 _) (by
    have h1 : yonedaEquiv.symm
          (⟨ihomIdArrowVertex c, h⟩ : (semiInertArrowCategory pO : SSet.{u}) _⦋0⦌) ≫
        (semiInertArrowCategory pO).ι = yonedaEquiv.symm (ihomIdArrowVertex c) :=
      yonedaEquiv_symm_comp _ _
    rw [reassoc_of% h1, idArrowVertex_comp_evalArrow, Category.id_comp]))

/-- The target of `id_c ∈ K_O ×_{O^⊗} {c}` is `c`.
See more: Lurie, Higher Algebra, §4.1.1, unnumbered (paragraph after Proposition 4.1.1.20).
Catalogue: ht-def-square-zero-extension-2. -/
theorem operadIdArrowToOne_target (pO : O ⟶ finPointedNerve.{u}) (c : O _⦋0⦌)
    (h : ihomIdArrowVertex c ∈ (semiInertArrowCategory pO).obj (Opposite.op ⦋0⦌)) :
    (operadSemiInertArrowsToOne.target pO c).app _ (operadIdArrowToOne pO c h) = c := by
  have h1 : yonedaEquiv.symm
        (⟨ihomIdArrowVertex c, h⟩ : (semiInertArrowCategory pO : SSet.{u}) _⦋0⦌) ≫
      (semiInertArrowCategory pO).ι = yonedaEquiv.symm (ihomIdArrowVertex c) :=
    yonedaEquiv_symm_comp _ _
  rw [operadIdArrowToOne, ← yonedaEquiv_comp, operadSemiInertArrowsToOne.target,
    pullback.lift_fst_assoc, reassoc_of% h1, idArrowVertex_comp_evalArrow, yonedaEquiv_const]

/-- The forgetful functor `Mod^O_A(C)_c ⟶ C_c`, the value of a module functor
`K_O ×_{O^⊗} {c} ⟶ C^⊗` at `id_c` (the underlying object of the module).
See more: Lurie, Higher Algebra, §4.1.1, unnumbered (paragraph after Proposition 4.1.1.20).
Catalogue: ht-def-square-zero-extension-2. -/
def operadModuleUnderlying (pO : O ⟶ finPointedNerve.{u}) (c : O _⦋0⦌)
    (h : ihomIdArrowVertex c ∈ (semiInertArrowCategory pO).obj (Opposite.op ⦋0⦌)) (q : C ⟶ O)
    (A : O ⟶ C) : operadModules pO c q A ⟶ fiber q c :=
  pullback.fst _ _ ≫ (operadPremodules pO c q).ι ≫
    relativeFunctorSpace.eval _ q (operadIdArrowToOne pO c h) ≫
      eqToHom (congrArg (fiber q) (operadIdArrowToOne_target pO c h))

/-- `U : CAlg(C) ⟶ C_⟨1⟩`, `A ↦ A(⟨1⟩)`: `θ` followed by `Fun_Comm(Comm, C) ≅ C_⟨1⟩`
(`Comm^⊗_⟨1⟩` is a point).
See more: Lurie, Higher Algebra, §7.3.4, unnumbered prose.
Catalogue: ht-con-the-fiber-of-augmentation-functor-f-sp-calg-a-mod-a. -/
def commAlgebraUnderlying (q : C ⟶ finPointedNerve.{u}) :
    (algebraObjects q (𝟙 finPointedNerve.{u}) : SSet.{u}) ⟶ fiber q (finStarVertex 1) :=
  (algebraObjects q (𝟙 _)).ι ≫ relativeFunctorSpace.eval (𝟙 _) q (finStarVertex 1)

/-- `V : Mod^Comm_A(C) ⟶ C_⟨1⟩`, the underlying object (value at `id_⟨1⟩`), given that
`id_⟨1⟩` is semi-inert in `Comm^⊗ = N(Fin∗)` (as in any ∞-operad).
See more: Lurie, Higher Algebra, §7.3.4, unnumbered prose.
Catalogue: ht-con-the-fiber-of-augmentation-functor-f-sp-calg-a-mod-a. -/
def commModuleUnderlying (q : C ⟶ finPointedNerve.{u}) (A : finPointedNerve.{u} ⟶ C)
    (h : ihomIdArrowVertex (finStarVertex 1) ∈
      (semiInertArrowCategory (𝟙 finPointedNerve.{u})).obj (Opposite.op ⦋0⦌)) :
    operadModules (𝟙 finPointedNerve.{u}) (finStarVertex 1) q A ⟶ fiber q (finStarVertex 1) :=
  operadModuleUnderlying _ _ h q A

/-- The *free module functor* `Free : C ⟶ Mod^O_A(C)`: a left adjoint of the forgetful functor
`forget : Mod^O_A(C) ⟶ C` (which exists for presentable stable `C`, HTT 5.5.2.9).
See more: Lurie, Higher Algebra, §7.3.5, unnumbered.
Catalogue: ht-con-free-module-functor-for-an-o-algebra. -/
structure FreeModuleFunctor {C M : QCat.{u}} (forget : M ⟶ C) where
  /-- The functor that sends an object to the free module on it. -/
  free : C ⟶ M
  /-- It is left adjoint to the forgetful functor. -/
  adj : Bicategory.Adjunction free forget

/-- `Free(1)`, the free `A`-module on the unit `1` of `C`.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered.
Catalogue: ht-con-free-module-functor-for-an-o-algebra. -/
def FreeModuleFunctor.freeUnit {C M : QCat.{u}} {forget : M ⟶ C} (F : FreeModuleFunctor forget)
    (one : C.obj _⦋0⦌) : M.obj _⦋0⦌ :=
  F.free.hom.app _ one

end SSet
