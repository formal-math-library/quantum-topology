/-
Lines of bordisms and of their composites.
-/
import Canon.Bordism.Bicategory

/-!
# Lines of bordisms

The structure 2-cells of the oriented bordism bicategory are classes of mapping cylinders of
diffeomorphisms.  Conditions on lines fix such a diffeomorphism up to isotopy: it respects the
collar lines of a bordism, the segments of a product `[0, 1] × M`, and the lines which these form in
a composite.

## Main definitions

* `BordismB.IsProductOver S e`: the bordism `S` is a product over the map `e`.
* `BordismB.IsPieceMap Θ X i i'`: the map `Θ` matches the piece `X` of two bordisms.
* `BordismB.collarLines`, `BordismB.productLines`: the collar lines and the lines of a product.
* `BordismB.IsLineMap L L' Θ`: the map `Θ` follows lines.
* `BordismB.TwoBordism.Class.IsLineClass L L' c`: the class `c` is that of a diffeomorphism which
  follows lines.
* `BordismB.BicategoryCells.compLines`, `BordismB.BicategoryCells.productLines₂`,
  `BordismB.BicategoryCells.productLines₃`: the lines of a composite.
* `BordismB.BicategoryCells.SquareMap`: the diffeomorphisms behind a 2-cell `F ≫ P ⟶ Q ≫ G`.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The bordism `S` from `M` to `N` is a product `[0, 1] × M` whose outgoing end is read through
the map `e : α → β`, where the points of `M` are those of `α` and the points of `N` are those
of `β`. -/
def IsProductOver {M N : ClosedOrientedManifold m} (S : BordismB M N) {α β : Type} (e : α → β) :
    Prop :=
  ∃ (f : M.carrier → N.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier),
    HEq f e ∧ IsProduct S f c

/-- A map `Θ : A → B` matches the piece `X` of `A` and of `B`, included by `i : X → A` and by
`i' : X → B`: for some `ε > 0`, the map `Θ` carries `i p` to `i' p` for every point `p` of `X`
which is not a point of one of the two collars of `X` with half-line coordinate below `ε`. -/
def IsPieceMap {M N M₀ N₀ : ClosedOrientedManifold m} {A B : BordismB M N}
    (Θ : A.carrier → B.carrier) (X : BordismB M₀ N₀) (i : X.carrier → A.carrier)
    (i' : X.carrier → B.carrier) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p : X.carrier, p ∉ X.inCollar '' {q | q.1.1 0 < ε} →
    p ∉ X.outCollar '' {q | q.1.1 0 < ε} → Θ (i p) = i' p

/-- The collar lines of a bordism `S`: the point `p` lies on the line through `x` of the source,
read as `Sum.inl x`, when it is a point of the incoming collar over `x`, and on the line through
`y` of the target, read as `Sum.inr y`, when it is a point of the outgoing collar over `y`. -/
def collarLines {M N : ClosedOrientedManifold m} {S : BordismB M N} (p : S.carrier) :
    M.carrier ⊕ N.carrier → Prop :=
  Sum.elim (fun x => ∃ t, p = S.inCollar (t, x)) fun y => ∃ t, p = S.outCollar (t, y)

/-- The lines of a product: when `S` is a product `[0, 1] × M` whose outgoing end is read through
`f`, the point `(u, x)` lies on the line through `x` of the source and through `f x` of the
target; a bordism which is not a product has none. -/
def productLines {M N : ClosedOrientedManifold m} {S : BordismB M N} (p : S.carrier)
    (e : M.carrier ⊕ N.carrier) : Prop :=
  ∃ (f : M.carrier → N.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier)
    (u : Set.Icc (0 : ℝ) 1) (x : M.carrier),
    IsProduct S f c ∧ p = c (u, x) ∧ (e = Sum.inl x ∨ e = Sum.inr (f x))

/-- A map `Θ : A → B` between two bordisms with the same ends follows the lines `L` of `A` and
`L'` of `B`: it carries the line of `A` through each boundary point into the line of `B` through
the same boundary point. -/
def IsLineMap {M N : ClosedOrientedManifold m} {A B : BordismB M N}
    (L : A.carrier → M.carrier ⊕ N.carrier → Prop) (L' : B.carrier → M.carrier ⊕ N.carrier → Prop)
    (Θ : A.carrier → B.carrier) : Prop :=
  ∀ p e, L p e → L' (Θ p) e

/-- The class `c` of bordisms from `S` to `T` is the class of the mapping cylinder of a
diffeomorphism which follows the lines `L` of `S` and `L'` of `T`. -/
def TwoBordism.Class.IsLineClass {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (L : S.carrier → M.carrier ⊕ N.carrier → Prop)
    (L' : T.carrier → M.carrier ⊕ N.carrier → Prop) (c : Class S T) : Prop :=
  ∃ ψ : S.carrier → T.carrier, c.IsMappingCylinder ψ ∧ IsLineMap L L' ψ

namespace BicategoryCells

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C → ClosedOrientedManifold m}
  {hom : ∀ {a b : C}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : BicategoryCells m C obj hom hom₂)

/-- The lines of a composite `f ≫ g` out of lines `L` of `f` and `L'` of `g`: a line entering
`f` is a line of the composite, and where it crosses `f` from `x` to `y` it goes on as the line
of `g` entering at `y`; likewise backwards for the lines leaving `g`. -/
def compLines {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop)
    (L' : (hom g).carrier → (obj b).carrier ⊕ (obj c).carrier → Prop)
    (r : (hom (f ≫ g)).carrier) : (obj a).carrier ⊕ (obj c).carrier → Prop :=
  Sum.elim
    (fun x => (∃ p, r = K.inl f g p ∧ L p (Sum.inl x)) ∨
      ∃ q y, r = K.inr f g q ∧ L' q (Sum.inl y) ∧ ∃ p, L p (Sum.inl x) ∧ L p (Sum.inr y))
    fun z => (∃ q, r = K.inr f g q ∧ L' q (Sum.inr z)) ∨
      ∃ p y, r = K.inl f g p ∧ L p (Sum.inr y) ∧ ∃ q, L' q (Sum.inl y) ∧ L' q (Sum.inr z)

/-- The lines of a composite of two products. -/
def productLines₂ {a b c : C} {f : a ⟶ b} {g : b ⟶ c} :
    (hom (f ≫ g)).carrier → (obj a).carrier ⊕ (obj c).carrier → Prop :=
  K.compLines productLines productLines

/-- The lines of a composite of three products. -/
def productLines₃ {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} :
    (hom (f ≫ g ≫ h)).carrier → (obj a).carrier ⊕ (obj d).carrier → Prop :=
  K.compLines productLines K.productLines₂

/-- A diffeomorphism behind a 2-cell `η : F ≫ P ⟶ Q ≫ G`, where `P` and `Q` are products: the
class of `η` is the class of its mapping cylinder, and it carries the collar lines of `F`,
continued through `P`, into the collar lines of `G`, continued back through `Q`. -/
def SquareMap {a b c d : C} {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c} {G : c ⟶ d}
    (η : F ≫ P ⟶ Q ≫ G) :=
  {Θ : (hom (F ≫ P)).carrier → (hom (Q ≫ G)).carrier //
    (hom₂ η).IsMappingCylinder Θ ∧
      IsLineMap (K.compLines collarLines productLines) (K.compLines productLines collarLines) Θ}

variable {K} in
/-- A square map matches the piece `X` included in `F` by `i` and in `G` by `i'`. -/
def SquareMap.Matches {a b c d : C} {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c} {G : c ⟶ d}
    {η : F ≫ P ⟶ Q ≫ G} (Θ : K.SquareMap η) {M₀ N₀ : ClosedOrientedManifold m}
    (X : BordismB M₀ N₀) (i : X.carrier → (hom F).carrier)
    (i' : X.carrier → (hom G).carrier) : Prop :=
  IsPieceMap Θ.1 X (K.inl F P ∘ i) (K.inr Q G ∘ i')

end BicategoryCells

end BordismB
