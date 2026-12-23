import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Pi.Basic
/-!
# Γ-objects and Segal conditions

Finite pointed sets, functors on them with values in a category, and the special ones among them;
localizations of functors with values in simplicial sets at a class of maps; the Segal conditions
for functors on the simplex category and on products of it.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u w

namespace CategoryTheory

/-- Segal's `Γ^op`: finite pointed sets `⟨n⟩ = {∗, 1, …, n}` (as `Option (Fin n)`) and basepoint-
preserving maps.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
abbrev FinPointed : Type :=
  InducedCategory Pointed.{0} fun n : ℕ => Pointed.of (none : Option (Fin n))

namespace FinPointed

/-- The object `⟨n⟩`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
abbrev of (n : ℕ) : FinPointed := n

/-- The pointed map `⟨m⟩ → ⟨n⟩` of a map `Fin m → Option (Fin n)` (`none` is `∗`). Each map
`⟨m⟩ → ⟨n⟩` is one of these, for exactly one `f`: `CategoryTheory.FinPointed.bijective_ofPartial`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) : of m ⟶ of n :=
  InducedCategory.homMk ⟨fun x => x.bind f, rfl⟩

/-- `f` is active: only the basepoint is sent to the basepoint.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.5.2.
Catalogue: qt-def-boundary-of-a-representable-space. -/
def IsActive {a b : FinPointed} (f : a ⟶ b) : Prop := ∀ i, f.hom.toFun i = none → i = none

/-- `φ_⟨ℓ⟩ : ⟨ℓ⟩ → ⟨1⟩`, every `i ≠ ∗` to `1`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def fold (l : ℕ) : of l ⟶ of 1 := ofPartial fun _ => some 0

/-- `δ_i : ⟨ℓ⟩ → ⟨1⟩`, `i` to `1` and every `j ≠ i` to `∗`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def proj (l : ℕ) (i : Fin l) : of l ⟶ of 1 := ofPartial fun j => if j = i then some 0 else none

/-- `⟨κ+ℓ⟩ → ⟨κ⟩` keeping the first `κ` elements (the Γ-map `⟨κ⟩ → ⟨κ+ℓ⟩` of `t_{κ,ℓ}`).
Keeping the first block is our choice.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def collapseLeft (k l : ℕ) : of (k + l) ⟶ of k := ofPartial (Fin.addCases some fun _ => none)

/-- `⟨κ+ℓ⟩ → ⟨ℓ⟩` keeping the last `ℓ` elements.
Keeps the last block, order-preserving, complementary to `collapseLeft`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def collapseRight (k l : ℕ) : of (k + l) ⟶ of l := ofPartial (Fin.addCases (fun _ => none) some)

/-- `∂⟨ℓ⟩ ⊆ Y_⟨ℓ⟩`: at `⟨m⟩`, the maps `⟨ℓ⟩ → ⟨m⟩` that are not active.
`FinPointed` is `Γᵒᵖ`, so `Y_⟨ℓ⟩ = coyoneda.obj (op l)` is a presheaf on `Γ`:
`PSh(Γ)` is `FinPointed ⥤ Type`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.5.2.
Catalogue: qt-def-boundary-of-a-representable-space. -/
def boundary (l : FinPointed) : Subfunctor (coyoneda.obj (op l)) where
  obj _ := {f | ¬ IsActive f}
  map g f hf h := hf fun i hi => h i (show g.hom.toFun (f.hom.toFun i) = none by
    rw [hi]; exact g.hom.map_point)

/-- The smash product `⟨k⟩ ∧ ⟨l⟩ = ⟨kl⟩` on `Γᵒᵖ`, `(f ∧ g)(i, j) = (f i, g j)`, `∗` if either
is `∗`.
`⟨kl⟩` is enumerated by `finProdFinEquiv` (lexicographically). `FinPointed` is `Γᵒᵖ`, `Γ` being
the opposite of finite pointed sets. Definition 2.2.3 only uses the smash product on `Γ`; it does
not define it. Not proved here: that `smash` is symmetric monoidal with unit `⟨1⟩`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.3, p. 9 (auxiliary; the
printed notion is `Fun⊗`, `SmoothMultisimplicialPresheaf.internalHom`).
See more: Lurie, Higher Algebra, Notation 2.2.5.1, p. 219 (defines `∧` on `Fin∗`, lexicographically).
Catalogue: qt-def-internal-hom-fun-via-day-convolution. -/
def smash : FinPointed × FinPointed ⥤ FinPointed where
  obj p := of (Nat.mul p.1 p.2)
  map {p q} f := ofPartial (m := Nat.mul p.1 p.2) (n := Nat.mul q.1 q.2)
    fun i => (f.1.hom.toFun (some (finProdFinEquiv.symm i).1)).bind fun a =>
      (f.2.hom.toFun (some (finProdFinEquiv.symm i).2)).map fun b => finProdFinEquiv (a, b)
  map_id p := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | i
    · rfl
    · simp only [Nat.mul_eq, ofPartial, prod_id_fst, InducedCategory.id_hom,
        Pointed.Hom.id_toFun', id_eq, prod_id_snd, Option.map_some, Option.bind_some, Prod.mk.eta,
        Equiv.apply_symm_apply, Option.bind_fun_some, InducedCategory.homMk_hom]))
  map_comp {p q r} f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    have h1 : g.1.hom.toFun none = none := g.1.hom.map_point
    have h2 : g.2.hom.toFun none = none := g.2.hom.map_point
    rcases o with _ | i
    · rfl
    · rcases hf : f.1.hom.toFun (some (finProdFinEquiv.symm i).1) with _ | a <;>
        rcases hg : f.2.hom.toFun (some (finProdFinEquiv.symm i).2) with _ | b <;>
        simp only [Nat.mul_eq, ofPartial, prod_comp, InducedCategory.comp_hom,
          Pointed.Hom.comp_toFun', Function.comp_apply, InducedCategory.homMk_hom,
          Option.bind_some, hf, hg, h1, h2, Option.map_none, Option.map_some,
          Option.bind_fun_none, Option.bind_none, Equiv.symm_apply_apply]))

end FinPointed

open FinPointed

/-- A Γ-object in `C`: a presheaf on Segal's Γ, i.e. a functor `Γ^op ⥤ C`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
abbrev GammaObject (C : Type*) [Category C] := FinPointed ⥤ C

namespace GammaObject

variable {C : Type*} [Category C]

/-- The multiplication `X(φ_⟨ℓ⟩) : X⟨ℓ⟩ → X⟨1⟩`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def multiplication (X : GammaObject C) (l : ℕ) : X.obj (of l) ⟶ X.obj (of 1) := X.map (fold l)

/-- `δ_⟨ℓ⟩ : X⟨ℓ⟩ → X⟨1⟩^{×ℓ}`, with components `X(δ_i)`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def segalMap [HasFiniteProducts C] (X : GammaObject C) (l : ℕ) :
    X.obj (of l) ⟶ ∏ᶜ fun _ : Fin l => X.obj (of 1) :=
  Pi.lift fun i => X.map (proj l i)

/-- The zigzag `X⟨1⟩^{×ℓ} ← X⟨ℓ⟩ → X⟨1⟩` as a span.
The span is built for every X and carries no equivalence.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-con-multiplicative-zigzag-encoding-symmetric-monoidal-structure. -/
def multiplicativeZigzag [HasFiniteProducts C] (X : GammaObject C) (l : ℕ) : WalkingSpan ⥤ C :=
  span (X.segalMap l) (X.multiplication l)

/-- Segal's special Γ-condition: `X⟨κ+ℓ⟩ → X⟨κ⟩ × X⟨ℓ⟩` and `X⟨0⟩ → ∗` are weak equivalences.
`X` is covariant on finite pointed sets (`Γ` is their opposite); the components are induced by
the collapses `collapseLeft k l` and `collapseRight k l`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def IsSpecial (X : GammaObject SSet.{u}) : Prop :=
  (∀ k l : ℕ, SSet.weakEquivalences
      (prod.lift (X.map (collapseLeft k l)) (X.map (collapseRight k l)))) ∧
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (X.obj (of 0)))

/-- Representable Γ-spaces `⟨κ⟩ ↦ Y_⟨κ⟩`, levelwise discrete.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11.
Catalogue: qt-def-model-structure-on-spaces. -/
def representable : FinPointedᵒᵖ ⥤ GammaObject SSet.{0} :=
  coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- `t_{κ,ℓ} : Y_⟨κ⟩ ⊔_{Y_⟨0⟩} Y_⟨ℓ⟩ → Y_⟨κ+ℓ⟩`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11.
Catalogue: qt-def-model-structure-on-spaces. -/
def segalLocalizer (k l : ℕ) :
    pushout (representable.map (ofPartial (m := k) (n := 0) fun _ => none).op)
      (representable.map (ofPartial (m := l) (n := 0) fun _ => none).op) ⟶
      representable.obj (op (of (k + l))) :=
  pushout.desc (representable.map (collapseLeft k l).op) (representable.map (collapseRight k l).op)
    (by
      have h0 : ∀ o o' : Option (Fin 0), o = o' := by
        rintro (_ | ⟨⟨_, ⟨⟩⟩⟩) (_ | ⟨⟨_, ⟨⟩⟩⟩); rfl
      simp only [← Functor.map_comp, ← op_comp]
      exact congrArg (fun f => representable.map (Quiver.Hom.op f))
        (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => h0 _ _))))

/-- The Γ-space model structure is the left Bousfield localisation of the injective one at the
`t_{κ,ℓ}` and `τ : ∅ → Y_⟨0⟩`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11.
Catalogue: qt-def-model-structure-on-spaces. -/
def localizingMaps : MorphismProperty (GammaObject SSet.{0}) :=
  MorphismProperty.ofHoms (fun p : ℕ × ℕ => segalLocalizer p.1 p.2) ⊔
    MorphismProperty.ofHoms fun _ : Unit => initial.to (representable.obj (op (of 0)))

/-- `x ∈ X⟨k⟩` is indecomposable: whenever `x = X(γ) y` with `γ` active there is an active `δ` with
`y = X(δ) x` and `δγ = id`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.5.4.
Catalogue: qt-def-indecomposable-element-of-a-presheaf-on. -/
def IsIndecomposable (X : GammaObject (Type w)) {k : FinPointed} (x : X.obj k) : Prop :=
  ∀ (m : FinPointed) (γ : m ⟶ k) (y : X.obj m), IsActive γ → X.map γ y = x →
    ∃ δ : k ⟶ m, IsActive δ ∧ X.map δ x = y ∧ δ ≫ γ = 𝟙 k

/-- The modified Eilenberg–Zilber property: every `x` is `X(σ) g`, `σ` active, `g` indecomposable,
and for another such `(g', σ')` there is a unique iso `δ` with `g = X(δ) g'`, and `δσ = σ'`.
See more: Grady–Pavlov, Extended field theories are local, Definition 3.5.6.
Catalogue: qt-def-modified-eilenberg-zilber-property. -/
def HasModifiedEilenbergZilber (X : GammaObject (Type w)) : Prop :=
  ∀ (k : FinPointed) (x : X.obj k), ∃ (l : FinPointed) (σ : l ⟶ k) (g : X.obj l),
    IsActive σ ∧ IsIndecomposable X g ∧ X.map σ g = x ∧
    ∀ (l' : FinPointed) (σ' : l' ⟶ k) (g' : X.obj l'), IsActive σ' → IsIndecomposable X g' →
      X.map σ' g' = x → ∃ δ : l' ≅ l, X.map δ.hom g' = g ∧ δ.hom ≫ σ = σ' ∧
        ∀ δ' : l' ≅ l, X.map δ'.hom g' = g → δ' = δ

end GammaObject

namespace SimplicialPresheaf

variable {J : Type u} [SmallCategory J]

/-- `Z` is an `S`-local fibrant object: it is injectively fibrant, and every `s : A ⟶ B` in `S`
induces weak equivalences `map(B, Z) ⟶ map(A, Z)` of homotopy function complexes, left, right and
two-sided, for all choices of resolutions:
`FurtherNotions.HomotopyFunctionComplex.isLocal_iff_isHomotopyFunctionMap`. For a fibrant `Z` the strict
mapping spaces `Map(-, Z)` are such complexes, and it is stated with these. This agrees with
locality by homotopy function complexes (`ComparisonTheorems.LocalObject.isLocal_iff_isLocalObject`). For
a set `S` these are the fibrant objects of the localisation at `S`, by Proposition 2.2.2; an
`S`-local object need not be fibrant.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.1, Proposition 2.2.2, p. 9.
Catalogue: qt-def-model-structure-on-spaces. -/
def IsLocal (S : MorphismProperty (J ⥤ SSet.{u})) (Z : J ⥤ SSet.{u}) : Prop :=
  injectiveFibrations J (terminal.from Z) ∧
    ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s → SSet.weakEquivalences (mappingSpacePrecomp s Z)

/-- Weak equivalences of the left Bousfield localisation at `S` of the injective structure.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11.
Catalogue: qt-def-model-structure-on-spaces. -/
def localWeakEquivalences (S : MorphismProperty (J ⥤ SSet.{u})) : MorphismProperty (J ⥤ SSet.{u}) :=
  fun _ _ f => ∀ Z, IsLocal S Z → SSet.weakEquivalences (mappingSpacePrecomp f Z)

/-- Fibrations of the localisation: lifting against monomorphisms that are local weak equivalences.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11.
Catalogue: qt-def-model-structure-on-spaces. -/
def localFibrations (S : MorphismProperty (J ⥤ SSet.{u})) : MorphismProperty (J ⥤ SSet.{u}) :=
  (injectiveCofibrations J ⊓ localWeakEquivalences S).rlp

/-- `X_{a+b} → X_a ×_{X_0} X_b` (terminal vertex of `[a]`, initial vertex of `[b]`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def deltaSegalMap (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (a b : ℕ) : X.obj (op ⦋a + b⦌) ⟶
    pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) :=
  pullback.lift (X.map (SimplexCategory.subinterval 0 a (by omega)).op)
    (X.map (SimplexCategory.subinterval a b le_rfl).op) (by
      simp only [← Functor.map_comp, ← op_comp, SimplexCategory.const_subinterval_eq]
      congr 3; ext
      simp only [Fin.val_last, zero_add, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero])

/-- Segal's special Δ-condition: an injectively fibrant replacement `X → R` has every `R_{a+b} → R_a
×_{R_0} R_b` a weak equivalence (X is local for every `φ_{a,b}`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def IsSegalSpecial (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∃ (R : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (j : X ⟶ R), injectiveWeakEquivalences _ j ∧
    injectiveFibrations _ (terminal.from R) ∧ ∀ a b : ℕ, SSet.weakEquivalences (deltaSegalMap R a b)

/-- Levelwise discrete Δ-spaces.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.12.
Catalogue: qt-def-complete-segal-space-model-structure. -/
def discrete : SSet.{0} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- `φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] → Y_[a+b]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.12.
Catalogue: qt-def-complete-segal-space-model-structure. -/
def deltaSegalLocalizer (a b : ℕ) :
    pushout (discrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))))
      (discrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0))) ⟶
      discrete.obj Δ[a + b] :=
  pushout.desc (discrete.map (SSet.stdSimplex.map (SimplexCategory.subinterval 0 a (by omega))))
    (discrete.map (SSet.stdSimplex.map (SimplexCategory.subinterval a b le_rfl))) (by
      have h : SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a) ≫
          SimplexCategory.subinterval (n := a + b) 0 a (by omega) =
          SimplexCategory.const ⦋0⦌ ⦋b⦌ 0 ≫ SimplexCategory.subinterval a b le_rfl := by
        rw [SimplexCategory.const_subinterval_eq, SimplexCategory.const_subinterval_eq]
        congr 1; ext
        simp only [Fin.val_last, zero_add, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]
      simp only [← Functor.map_comp]
      exact congrArg (fun f => discrete.map (SSet.stdSimplex.map f)) h)

/-- The maps at which Rezk's structure localises the injective (= Reedy) one on Δ-spaces: the
Segal maps `φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] → Y_[a+b]` for all `a`, `b`, and the map
`x : E → Y_[0]` from the nerve `E` of the walking isomorphism, made levelwise discrete, to the
terminal object.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.12.
Catalogue: qt-def-complete-segal-space-model-structure. -/
def rezkLocalizingMaps : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms (fun p : ℕ × ℕ => deltaSegalLocalizer p.1 p.2) ⊔
    MorphismProperty.ofHoms fun _ : Unit =>
      discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)

end SimplicialPresheaf

/-- The multisimplex category `Δ^{×d}`: the product of `d` copies of the simplex category, given
with its category structure, in which a map of multisimplices is one map of `Δ` in each direction
and identities and composites are formed direction by direction.  Its objects are the tuples
`([m₁], …, [m_d])`, and for `d = 0` it is the terminal category.
See more: Grady–Pavlov, Extended field theories are local, §2.1.1.
See more: Grady–Pavlov, The geometric cobordism hypothesis, §2.1, p. 7, prose.

See more: grady-pavlov-extended-field-theories-local p.7
See more: grady-pavlov-geometric-cobordism-hypothesis p.7
See more: grady-pavlov-extended-field-theories-local p.6
Convention: the category is written by its type of objects, which carries Mathlib's product category structure (`CategoryTheory.pi`); the directions are numbered from `0`. -/
abbrev Multisimplex (d : ℕ) : Type :=
  (⟨Fin d → SimplexCategory, CategoryTheory.pi fun _ => SimplexCategory⟩ :
    Bundled SmallCategory.{0}).α

end CategoryTheory
