/-
Vertical and horizontal composition of classes of bordisms between bordisms.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bordism.Unoriented.TwoClass
import Canon.Bordism.Unoriented.Gluing
import Canon.Manifold.HalfLine

/-!
# Vertical and horizontal composition of bordisms between bordisms

Bordisms between bordisms are glued in two ways.

*Vertically*: for bordisms `S`, `T`, `U` from `M` to `N`, a bordism `W₁` from `S` to `T` and a
bordism `W₂` from `T` to `U` are glued along `T`.  The result is a bordism from `S` to `U`; its
sides are obtained by gluing the sides of `W₁` and `W₂`, two copies of the cylinder over `M`
(and over `N`), to one cylinder.

*Horizontally*: for bordisms `S`, `T` from `M` to `N` and `S'`, `T'` from `N` to `P`, a bordism
`W` from `S` to `T` and a bordism `W'` from `S'` to `T'` are glued along their common side, the
cylinder over `N`.  The result is a bordism from a gluing of `S` and `S'` to a gluing of `T` and
`T'`.

Both compositions are stated for classes of bordisms, as relations: the class `h` is the
composite of the classes `f` and `g` when it contains a gluing of a bordism of `f` and a bordism
of `g`.  As for `Unoriented.BordismB.IsGluing`, a gluing is recognised: a proposition says when a
given bordism, with given maps from the two pieces, is a gluing of the two pieces.

The vertical composition depends on an identification of two segments `[0, 1]`, stacked end to
end, with one segment: the sides of a vertical gluing are two cylinders over `M` (and over `N`)
stacked, and they have to be a cylinder again.  The identification is fixed once and for all; it
is the pair of maps `k₁`, `k₂` from `[0, 1]` to itself, the first for the lower segment and the
second for the upper one, which all vertical notions below take as their first arguments.

## Main definitions

* `Unoriented.BordismB.TwoBordism.Class.IsVComp k₁ k₂ f g h`: the class `h` is the vertical
  composite of the classes `f` and `g`.
* `Unoriented.BordismB.TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g h`: the class `h` is the
  horizontal composite of the classes `f` and `g`.

They are stated with

* `Unoriented.BordismB.cylinderMap M k`: the self-map `(u, x) ↦ (k u, x)` of the cylinder over
  `M`;
* `Unoriented.BordismB.TwoBordism.verticalBicollar`, `horizontalBicollar`: the maps out of
  `ℝ × T` and `ℝ × ([0, 1] × N)` made of the two collars of the seam;
* `Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂`: `X` is a vertical gluing of
  `W₁` and `W₂`;
* `Unoriented.BordismB.TwoBordism.IsHGluing W W' X a₁ a₂ b₁ b₂ j j'`: `X` is a horizontal gluing
  of `W` and `W'`.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m}

/-- The self-map of the cylinder `[0, 1] × M` which applies `k` to the segment coordinate and
keeps the point of `M`: it sends `(u, x)` to `(k u, x)`. -/
def cylinderMap (M : ClosedManifold m) (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (c : (cylinder M).carrier) : (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm (k (cylinderDiffeomorph M c).1, (cylinderDiffeomorph M c).2)

namespace TwoBordism

section Vertical

variable {S T U : BordismB M N}

/-- The bicollar of the middle bordism `T` determined by maps `j₁ : W₁ → X` and `j₂ : W₂ → X`:
the point `(s, q)` of `ℝ × T` goes to `j₁ (W₁.targetCollar (-s, q))` when `s ≤ 0` and to
`j₂ (W₂.sourceCollar (s, q))` when `0 < s`.  Here `X` is any type. -/
def verticalBicollar (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) {X : Type*}
    (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X) (p : ℝ × T.carrier) : X :=
  if p.1 ≤ 0 then j₁ (W₁.targetCollar (Manifold.halfLineMk (-p.1), p.2))
  else j₂ (W₂.sourceCollar (Manifold.halfLineMk p.1, p.2))

/-- The bordism `X` from `S` to `U`, with the maps `j₁ : W₁ → X` and `j₂ : W₂ → X`, is a vertical
gluing of the bordism `W₁` from `S` to `T` and the bordism `W₂` from `T` to `U` along `T`:

* `j₁` and `j₂` are continuous and injective, and their images cover `X`;
* `j₁ w₁ = j₂ w₂` exactly when `w₁` and `w₂` are the same point `q` of `T`, seen in the target
  face of `W₁` and in the source face of `W₂`;
* off the target face of `W₁` the map `j₁` is a local diffeomorphism, and so is `j₂` off the
  source face of `W₂`;
* the bicollar `ℝ × T → X` is a local diffeomorphism at the points `(0, q)`;
* near the boundary, the collar of the source of `X` is that of `W₁` followed by `j₁`, and the
  collar of the target of `X` is that of `W₂` followed by `j₂`;
* the sides of `X` are the sides of `W₁` and `W₂`, glued by `k₁` and `k₂`: the maps
  `(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` present the cylinder over `M` as a gluing of two
  copies of itself, and likewise over `N`, and near the boundary the collar of the side of `X`
  over `M` at `(t, (k₁ u, x))` is `j₁` of the collar of the side of `W₁` at `(t, (u, x))`, at
  `(t, (k₂ u, x))` it is `j₂` of the collar of the side of `W₂` at `(t, (u, x))`, and likewise
  over `N`.

The gluing is recognised, not built: the collars of `T` in `W₁` and `W₂` make a smooth bicollar.
The pair `k₁`, `k₂` identifies two stacked segments with one; it sends `0` to `0` on the first
segment and `1` to `1` on the second.  When `M` and `N` are both empty there are no sides, and
`k₁`, `k₂` play no role. -/
def IsVGluing (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (W₁ : TwoBordism S T)
    (W₂ : TwoBordism T U) (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier)
    (j₂ : W₂.carrier → X.carrier) : Prop :=
  (Continuous j₁ ∧ Continuous j₂) ∧ (Injective j₁ ∧ Injective j₂) ∧
  (range j₁ ∪ range j₂ = univ ∧
    ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ q : T.carrier,
      w₁ = W₁.targetCollar (Manifold.halfLineMk 0, q) ∧
        w₂ = W₂.sourceCollar (Manifold.halfLineMk 0, q)) ∧
  (∀ w, w ∉ W₁.targetCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₁ w) ∧
  (∀ w, w ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₂ w) ∧
  (∀ q : T.carrier,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (verticalBicollar W₁ W₂ j₁ j₂) (0, q)) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
    j₁ (W₁.sourceCollar p) = X.sourceCollar p) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
    j₂ (W₂.targetCollar p) = X.targetCollar p) ∧
  IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
    (cylinderMap M k₁) (cylinderMap M k₂) ∧
  IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
    (cylinderMap N k₁) (cylinderMap N k₂) ∧
  ∃ ε : ℝ, 0 < ε ∧
    (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      j₁ (W₁.inCollar p) = X.inCollar (p.1, cylinderMap M k₁ p.2)) ∧
    (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      j₂ (W₂.inCollar p) = X.inCollar (p.1, cylinderMap M k₂ p.2)) ∧
    (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      j₁ (W₁.outCollar p) = X.outCollar (p.1, cylinderMap N k₁ p.2)) ∧
    ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      j₂ (W₂.outCollar p) = X.outCollar (p.1, cylinderMap N k₂ p.2)

/-- The class `h` is the vertical composite of the classes `f` and `g`, for the identification
`k₁`, `k₂` of two stacked segments with one: some bordism in `h` is a vertical gluing, along `T`,
of a bordism in `f` and a bordism in `g`, whose sides are glued by `k₁` and `k₂`.  For given
`k₁` and `k₂` the classes `f` and `g` have at most one vertical composite.

See more: schommer-pries-thesis-2d-extended-tqft p.208
See more: schommer-pries-thesis-2d-extended-tqft p.209
Convention: the operation is given by its graph, `h` is the composite of `f` and `g`; the diffeomorphism `I ∪ I ≅ I` which the source fixes once and for all is the pair `k₁`, `k₂` of maps of `I`, first and second copy; a composite is any bordism recognised as a gluing along `T` with a smooth bicollar. -/
def Class.IsVComp (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (f : Class S T) (g : Class T U)
    (h : Class S U) : Prop :=
  ∃ (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) (X : TwoBordism S U)
    (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
    Class.mk W₁ = f ∧ Class.mk W₂ = g ∧ Class.mk X = h ∧ IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂

end Vertical

section Horizontal

variable {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}

/-- The bicollar of the middle side `[0, 1] × N` determined by maps `j : W → X` and
`j' : W' → X`: the point `(s, c)` of `ℝ × ([0, 1] × N)` goes to `j (W.outCollar (-s, c))` when
`s ≤ 0` and to `j' (W'.inCollar (s, c))` when `0 < s`.  Here `X` is any type. -/
def horizontalBicollar (W : TwoBordism S T) (W' : TwoBordism S' T') {X : Type*}
    (j : W.carrier → X) (j' : W'.carrier → X) (p : ℝ × (BordismB.cylinder N).carrier) : X :=
  if p.1 ≤ 0 then j (W.outCollar (Manifold.halfLineMk (-p.1), p.2))
  else j' (W'.inCollar (Manifold.halfLineMk p.1, p.2))

/-- The bordism `X` from `A` to `B`, with the maps `j : W → X` and `j' : W' → X`, is a
horizontal gluing of the bordism `W` from `S` to `T` and the bordism `W'` from `S'` to `T'`
along their common side, the cylinder over `N`, where `a₁ : S → A`, `a₂ : S' → A` present `A` as
a gluing of `S` and `S'`, and `b₁ : T → B`, `b₂ : T' → B` present `B` as a gluing of `T` and
`T'`:

* `j` and `j'` are continuous and injective, and their images cover `X`;
* `j w = j' w'` exactly when `w` and `w'` are the same point `c` of `[0, 1] × N`, seen in the
  side of `W` over `N` and in the side of `W'` over `N`;
* off its side over `N` the map `j` is a local diffeomorphism, and so is `j'`;
* the bicollar `ℝ × ([0, 1] × N) → X` is a local diffeomorphism at the points `(0, c)`;
* near the boundary, the collar of the source of `X` at `(t, a₁ p)` is `j` of the collar of the
  source of `W` at `(t, p)`, at `(t, a₂ p')` it is `j'` of the collar of the source of `W'` at
  `(t, p')`, and likewise for the targets with `b₁` and `b₂`;
* near the boundary, the collar of the side of `X` over `M` is that of `W` followed by `j`, and
  the collar of the side of `X` over `P` is that of `W'` followed by `j'`.

The gluing is recognised, not built: the collars of the common side `[0, 1] × N` in `W` and `W'`
make a smooth bicollar; near the corners they are compatible with the collars of `S`, `T`, `S'`
and `T'`, as every `TwoBordism` requires. -/
def IsHGluing (W : TwoBordism S T) (W' : TwoBordism S' T') (X : TwoBordism A B)
    (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier) (b₁ : T.carrier → B.carrier)
    (b₂ : T'.carrier → B.carrier) (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier) :
    Prop :=
  (IsGluing S S' A a₁ a₂ ∧ IsGluing T T' B b₁ b₂) ∧
  (Continuous j ∧ Continuous j') ∧ (Injective j ∧ Injective j') ∧
  (range j ∪ range j' = univ ∧
    ∀ w w', j w = j' w' ↔ ∃ c : (BordismB.cylinder N).carrier,
      w = W.outCollar (Manifold.halfLineMk 0, c) ∧
        w' = W'.inCollar (Manifold.halfLineMk 0, c)) ∧
  (∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j w) ∧
  (∀ w, w ∉ W'.inCollar '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j' w) ∧
  (∀ c : (BordismB.cylinder N).carrier,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (horizontalBicollar W W' j j') (0, c)) ∧
  (∃ ε : ℝ, 0 < ε ∧
    (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      j (W.sourceCollar p) = X.sourceCollar (p.1, a₁ p.2)) ∧
    (∀ p : EuclideanHalfSpace 1 × S'.carrier, p.1.1 0 < ε →
      j' (W'.sourceCollar p) = X.sourceCollar (p.1, a₂ p.2)) ∧
    (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      j (W.targetCollar p) = X.targetCollar (p.1, b₁ p.2)) ∧
    ∀ p : EuclideanHalfSpace 1 × T'.carrier, p.1.1 0 < ε →
      j' (W'.targetCollar p) = X.targetCollar (p.1, b₂ p.2)) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
    j (W.inCollar p) = X.inCollar p) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < ε →
    j' (W'.outCollar p) = X.outCollar p

/-- The class `h` is the horizontal composite of the classes `f` and `g`, for the presentations
`a₁`, `a₂` of `A` as a gluing of `S` and `S'` and `b₁`, `b₂` of `B` as a gluing of `T` and `T'`:
some bordism in `h` is a horizontal gluing, along the cylinder over `N`, of a bordism in `f` and
a bordism in `g`.  For given presentations the classes `f` and `g` have at most one horizontal
composite.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the operation is given by its graph, `h` is the composite of `f` and `g`; a composite is any bordism recognised as a gluing along the cylinder over `N` with a smooth bicollar; the composite 1-bordisms are any gluings `A` of `S`, `S'` and `B` of `T`, `T'`, presented by `a₁`, `a₂`, `b₁`, `b₂`. -/
def Class.IsHComp (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
    (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier) (f : Class S T) (g : Class S' T')
    (h : Class A B) : Prop :=
  ∃ (W : TwoBordism S T) (W' : TwoBordism S' T') (X : TwoBordism A B)
    (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
    Class.mk W = f ∧ Class.mk W' = g ∧ Class.mk X = h ∧
      IsHGluing W W' X a₁ a₂ b₁ b₂ j j'

end Horizontal

end TwoBordism

end BordismB

end

end Unoriented
