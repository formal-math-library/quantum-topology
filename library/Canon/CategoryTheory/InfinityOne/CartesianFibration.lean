import Canon.CategoryTheory.InfinityOne.Cat
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- A morphism `α : d₀ → d₁` of `D` is *Cartesian over `C`* for a functor `F : D → C`: `F` is an
inner fibration and every horn `Λ[n, n] → D`, `n ≥ 2`, with last edge `α` over an `n`-simplex of
`C` fills over it; equivalently
`Maps(d'', d₀) → Maps(d'', d₁) ×_{Maps(F d'', F d₁)} Maps(F d'', F d₀)` is an equivalence for every
`d''`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1.
Catalogue: ht-def-cartesian-morphism-cartesian-arrow. -/
def IsCartesianMorphism {D C : SSet.{u}} (F : D ⟶ C) (α : D _⦋1⦌) : Prop :=
  InnerFibration F ∧ IsCartesianEdge F α

/-- The functor `t(i) ⟶ t(j)` of an `n`-simplex `t` of `Cat_∞` along its edge `i → j`: the value
of `t` at the vertex `{i, j}` of the path space `Map(i, j)` of the simplicial thickening.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
noncomputable def quasicategoryOfQuasicategories.pathHom {n : ℕ}
    (t : quasicategoryOfQuasicategories.{u} _⦋n⦌) (i j : Fin (n + 1)) (hij : i ≤ j) :
    t.obj ⟨⟨i⟩⟩ ⟶ t.obj ⟨⟨j⟩⟩ :=
  (SimplicialCategory.homEquiv' _ _).symm ((t.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app _
    (SimplicialCategory.homEquiv' _ _
      { I := {⟨i⟩, ⟨j⟩}, left := Or.inl rfl, right := Or.inr rfl
        left_le := by rintro k (rfl | rfl); exacts [le_rfl, hij]
        le_right := by rintro k (rfl | rfl); exacts [hij, le_rfl] }))

namespace quasicategoryOfQuasicategoriesOver

variable (C : quasicategoryOfQuasicategories.{u} _⦋0⦌)

/-- The structure edge `D → C` of `Cat_∞` of an object `(D, F)` of `1-Cat/C`: its transformation
`const D → const C` restricted to `[1] × ∗ × ∗`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
noncomputable def structureEdge (v : (quasicategoryOfQuasicategoriesOver C) _⦋0⦌) :
    quasicategoryOfQuasicategories.{u} _⦋1⦌ :=
  yonedaEquiv (lift (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)))
      (const (stdSimplex.obj₀Equiv.symm 0)) ≫
    MonoidalClosed.uncurry (yonedaEquiv.symm v ≫ toArrow C))

/-- The structure map `F : D ⟶ C` of an object `(D, F)` of `1-Cat/C`, a map of simplicial sets.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
noncomputable def structureMap (v : (quasicategoryOfQuasicategoriesOver C) _⦋0⦌) :
    ((structureEdge C v).obj ⟨⟨0⟩⟩).obj ⟶ ((structureEdge C v).obj ⟨⟨1⟩⟩).obj :=
  (quasicategoryOfQuasicategories.pathHom (structureEdge C v) 0 1 (Fin.zero_le _)).hom

/-- The full simplicial subset of `1-Cat/C` on the objects `(D, F)` with `P F`: the simplices all
of whose vertices satisfy `P`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
def fullOn (P : ∀ (D E : SSet.{u}), (D ⟶ E) → Prop) :
    (quasicategoryOfQuasicategoriesOver C).Subcomplex where
  obj n := {σ | ∀ i : ⦋0⦌ ⟶ n.unop,
    P _ _ (structureMap C ((quasicategoryOfQuasicategoriesOver C).map i.op σ))}
  map f σ hσ := by
    intro i
    have h := hσ (i ≫ f.unop)
    rwa [show (i ≫ f.unop).op = f ≫ i.op from rfl, Functor.map_comp_apply] at h

/-- `Cart/C`: the full subcategory of `1-Cat/C` on the Cartesian fibrations `F : D → C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
def cartesian : (quasicategoryOfQuasicategoriesOver C).Subcomplex :=
  fullOn C fun _ _ p => IsCartesianFibration p

/-- `0-Cart/C`: the full subcategory of `1-Cat/C` on the Cartesian fibrations in spaces (right
fibrations) `F : D → C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
def rightFibrations : (quasicategoryOfQuasicategoriesOver C).Subcomplex :=
  fullOn C fun _ _ p => IsRightFibration p

/-- An edge `G : (D, F) → (E, F')` of `1-Cat/C` is *strict*: `G`, transported along the
identifications of its endpoints with those of `F` and `F'`, carries `F`-Cartesian edges to
`F'`-Cartesian edges.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
def IsStrictEdge (ε : (quasicategoryOfQuasicategoriesOver C) _⦋1⦌) : Prop :=
  ∀ (h₀ : (structureEdge C ((quasicategoryOfQuasicategoriesOver C).δ 1 ε)).obj ⟨⟨0⟩⟩ =
      ((π C).app _ ε).obj ⟨⟨0⟩⟩)
    (h₁ : ((π C).app _ ε).obj ⟨⟨1⟩⟩ =
      (structureEdge C ((quasicategoryOfQuasicategoriesOver C).δ 0 ε)).obj ⟨⟨0⟩⟩) e,
    IsCartesianEdge (structureMap C ((quasicategoryOfQuasicategoriesOver C).δ 1 ε)) e →
      IsCartesianEdge (structureMap C ((quasicategoryOfQuasicategoriesOver C).δ 0 ε))
        ((eqToHom h₀ ≫ quasicategoryOfQuasicategories.pathHom ((π C).app _ ε) 0 1
          (Fin.zero_le _) ≫ eqToHom h₁).hom.app _ e)

/-- `(Cart/C)^strict`: the 1-full subcategory of `Cart/C` whose edges are strict.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.4.
Catalogue: ht-con-0-cart-c-cart-c-strict-cart-c-the-categories-of-cartesian-fi. -/
def cartesianStrict : (quasicategoryOfQuasicategoriesOver C).Subcomplex where
  obj n := {σ | σ ∈ (cartesian C).obj n ∧ ∀ e : ⦋1⦌ ⟶ n.unop,
    IsStrictEdge C ((quasicategoryOfQuasicategoriesOver C).map e.op σ)}
  map f σ hσ := ⟨(cartesian C).map f hσ.1, fun e => by
    have h := hσ.2 (e ≫ f.unop)
    rwa [show (e ≫ f.unop).op = f ≫ e.op from rfl, Functor.map_comp_apply] at h⟩

/-- `coCart/C`: the full subcategory of `1-Cat/C` on the coCartesian fibrations `F : D → C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.1.
Catalogue: ht-con-cocart-c-and-0-cocart-c-the-categories-of-cocartesian-fibrat. -/
def cocartesian : (quasicategoryOfQuasicategoriesOver C).Subcomplex :=
  fullOn C fun _ _ p => IsCocartesianFibration p

/-- `0-coCart/C`: the full subcategory of `1-Cat/C` on the coCartesian fibrations in spaces (left
fibrations) `F : D → C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4.1.
Catalogue: ht-con-cocart-c-and-0-cocart-c-the-categories-of-cocartesian-fibrat. -/
def leftFibrations : (quasicategoryOfQuasicategoriesOver C).Subcomplex :=
  fullOn C fun _ _ p => IsLeftFibration p

end quasicategoryOfQuasicategoriesOver

/-- The evaluation `Funct([1] × ∗, C) ⟶ Funct(∗, C) × Funct(∗, C)` at `0` and at `1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.5.1, equation (1.4).
Catalogue: ht-con-evaluation-functor-funct-1-c-c-c-viewed-as-a-cartesian-fibra. -/
noncomputable def arrowEvaluation (C : SSet.{u}) :
    (ihom (Δ[1] ⊗ Δ[0])).obj C ⟶ (ihom Δ[0]).obj C ⊗ (ihom Δ[0]).obj C :=
  lift (arrowEval Δ[0] C 0) (arrowEval Δ[0] C 1)

/-- The evaluation as a map over `Funct(∗, C) ≃ C`, from evaluation at `0` (source) to the first
projection: the morphism of Cartesian fibrations over `C` of §1.5.1.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.5.1, equation (1.4).
Catalogue: ht-con-evaluation-functor-funct-1-c-c-c-viewed-as-a-cartesian-fibra. -/
noncomputable def arrowEvaluationOver (C : SSet.{u}) :
    Over.mk (arrowEval Δ[0] C 0) ⟶ Over.mk (fst ((ihom Δ[0]).obj C) ((ihom Δ[0]).obj C)) :=
  Over.homMk (arrowEvaluation C) (lift_fst _ _)

end SSet
