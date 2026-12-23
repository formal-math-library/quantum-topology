/-
The surfaces, the diffeomorphisms and the classes of bordisms that belong to the circle.
-/
import Canon.Bordism.TwoDim
import Canon.Bordism.Bicategory

/-!
# Planar models of the surfaces of the circle

The circle is a balanced pseudomonoid of the oriented bordism bicategory.  Its multiplication is the
pair of pants and its unit is the disc; its associator, its two unitors, its braiding and its twist
are classes of mapping cylinders of diffeomorphisms between surfaces which are glued from pairs of
pants, discs and cylinders.  This file describes the pair of pants and the disc by their planar
models, the half twist and the Dehn twist, and the classes which commute with the reflections of the
surfaces, for a symmetric monoidal bicategory whose cells are bordisms (`BordismB.MonoidalCells`).

The reflection of a surface is complex conjugation in a standard planar model of each pair of pants
and of each disc, and a reflection `(u, x) ↦ (u, ρ x)` of each cylinder.

## Main definitions

* `BordismB.IsPlanarHalfTwist ε b`: the map `b` of the plane is a half twist of sense `ε`
  exchanging the discs of radius `1 / 8` about `-1 / 4` and `1 / 4`.
* `BordismB.IsDehnTwist ψ`: the map `ψ` of a cylinder over the circle is a positive Dehn twist.
* `BordismB.IsPantsModel W ι`, `BordismB.IsDiscModel W κ`: the standard planar models of a pair of
  pants and of a disc.
* `BordismB.IsLegExchange ι collar f c j ψ`: the map `ψ` exchanges the legs of a pair of pants
  clockwise.
* `BordismB.TwoBordism.Class.IsAssociatorClass`, `BordismB.TwoBordism.Class.IsUnitorClass`: the
  classes which commute with the reflections of the surfaces on the two sides.
* `BordismB.MonoidalCells.IsCircleCells cells m ι κ α l r β θ`: for planar models `ι`, `κ`, the
  given 1-cells and 2-cells are the pair of pants, the disc, the classes which commute with the
  reflections, the class of the half twist and that of the Dehn twist.

## Implementation notes

On a cylinder the reflection is `(u, x) ↦ (u, ρ x)` for one involution `ρ` at all heights, and the
pieces next to the cylinder force `ρ` to be complex conjugation on each circle.  The fixed points of
a reflection are arcs from boundary to boundary, and a diffeomorphism which respects the collars and
commutes with the reflections carries arcs to arcs, so it cannot twist about a cylinder.

The twist is the positive Dehn twist and the half twist turns clockwise.  The balance equation
of a balanced pseudomonoid says that the Dehn twist of the waist of the pair of pants is the
Dehn twists of the two legs followed by the square of the half twist, which holds with positive
twists for this sense.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace BordismB

/-- The map `b` of the plane is a *half twist* of sense `ε` exchanging the closed discs of
radius `1 / 8` about `-1 / 4` and `1 / 4`: it is the end of an isotopy `Φ` of the plane which
starts at the identity, fixes every point of norm at least `1 / 2` and moves the two discs by
translations, their centres being `-e^{iπεs} / 4` and `e^{iπεs} / 4` at time `s`.  So neither
disc rotates, and the two discs turn about the origin by half a turn, counterclockwise for
`ε = 1` and clockwise for `ε = -1`. -/
def IsPlanarHalfTwist (ε : ℝ) (b : ℂ → ℂ) : Prop :=
  ∃ Φ Ψ : ℝ × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
    (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧
    (∀ z, Φ (0, z) = z) ∧ (∀ z, Φ (1, z) = b z) ∧
    (∀ s z, 1 / 2 ≤ ‖z‖ → Φ (s, z) = z) ∧
    ∀ s z, ‖z‖ ≤ 1 / 8 →
      Φ (s, -1 / 4 + z) = -(Complex.exp (ε * Real.pi * s * Complex.I) / 4) + z ∧
      Φ (s, 1 / 4 + z) = Complex.exp (ε * Real.pi * s * Complex.I) / 4 + z

/-- The maps `r a` of the manifold `M` are the rotations of the circle: `M` is the circle, and
`r a` is the multiplication by `e^{ia}`. -/
def IsCircleRotation {M : ClosedOrientedManifold 1} (r : ℝ → M.carrier → M.carrier) : Prop :=
  M = circle ∧ HEq r fun (a : ℝ) (w : Circle) => Circle.exp a * w

/-- The map `ψ` of the bordism `S`, a cylinder `[0, 1] × S¹` over the circle, is a *Dehn twist*:
in the product structure of `S` it rotates the circle at height `u` by the angle `2π g(u)`, for
a smooth function `g` which is `0` near `0` and `1` near `1`.  For the orientation of the
cylinder this is the positive Dehn twist: seen in the plane through the orientation-preserving
map `(u, w) ↦ (1 + u) w`, the angle of rotation grows from `0` to `2π` with the radius, so that
a path which crosses the cylinder turns to its left. -/
def IsDehnTwist {M : ClosedOrientedManifold 1} {S : BordismB M M} (ψ : S.carrier → S.carrier) :
    Prop :=
  ∃ (r : ℝ → M.carrier → M.carrier) (f : M.carrier → M.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier)
    (g : ℝ → ℝ),
    IsCircleRotation r ∧ IsProduct S f c ∧ ContDiff ℝ ∞ g ∧ (∀ᶠ t in 𝓝 0, g t = 0) ∧
      (∀ᶠ t in 𝓝 1, g t = 1) ∧
      ∀ (u : Set.Icc (0 : ℝ) 1) (x : M.carrier), ψ (c (u, x)) = c (u, r (2 * Real.pi * g u) x)

/-- The class `a` of bordisms from a cylinder over the circle to itself is the class of the
*Dehn twist*: it is the class of the mapping cylinder of a positive Dehn twist of the
cylinder. -/
def TwoBordism.Class.IsDehnTwist {M : ClosedOrientedManifold 1} {S : BordismB M M}
    (a : TwoBordism.Class S S) : Prop :=
  ∃ ψ : S.carrier → S.carrier, a.IsMappingCylinder ψ ∧ BordismB.IsDehnTwist ψ

/-- The map `τ` of the bordism `S` is a *reflection of a product*: `S` is a product `[0, 1] × M`,
and in its product structure `τ` is of the form `(u, x) ↦ (u, ρ x)` for a reflection `ρ` of `M`,
a continuous involution which fixes no nonempty open set pointwise, the same at every height. -/
def IsFibrewise {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    (τ : S.carrier → S.carrier) : Prop :=
  ∃ (f : M.carrier → N.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier)
    (ρ : M.carrier → M.carrier),
    IsProduct S f c ∧ Continuous ρ ∧ Function.Involutive ρ ∧ Dense {x | ρ x ≠ x} ∧
      ∀ (u : Set.Icc (0 : ℝ) 1) (x : M.carrier), τ (c (u, x)) = c (u, ρ x)

/-- The class `a` of bordisms from `S` to `T` is the class of the mapping cylinder of a
diffeomorphism which commutes with the maps `τ` of `S` and `τ'` of `T`. -/
def TwoBordism.Class.IsEquivariant {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (a : TwoBordism.Class S T) (τ : S.carrier → S.carrier) (τ' : T.carrier → T.carrier) : Prop :=
  ∃ ψ : S.carrier → T.carrier, a.IsMappingCylinder ψ ∧ ∀ x, ψ (τ x) = τ' (ψ x)

/-- The map `τ` of `X` is made of two maps: on the piece `W₁`, included by `j₁`, it is a map of
`W₁` with the property `R₁`, and on the piece `W₂`, included by `j₂`, it is a map of `W₂` with the
property `R₂`. -/
def IsPiecewiseMap {W₁ W₂ X : Type*} (j₁ : W₁ → X) (j₂ : W₂ → X)
    (R₁ : (W₁ → W₁) → Prop) (R₂ : (W₂ → W₂) → Prop) (τ : X → X) : Prop :=
  ∃ (τ₁ : W₁ → W₁) (τ₂ : W₂ → W₂),
    R₁ τ₁ ∧ R₂ τ₂ ∧ (∀ p, τ (j₁ p) = j₁ (τ₁ p)) ∧ ∀ q, τ (j₂ q) = j₂ (τ₂ q)

/-- The class `a` of bordisms from `X` to `Z` is an *associator class* for the map `σ` of `W`.
The bordism `X` is made of `P` and `W` by `i₁` and `i₂`, and `P` of `W` and the cylinder `C` by
`il` and `ir`; the bordism `Z` is made of the product `R` and of `Y` by `l₁` and `l₂`, `Y` of `Q`
and `W` by `k₁` and `k₂`, and `Q` of `C` and `W` by `kl` and `kr`.  The class is the class of the
mapping cylinder of a diffeomorphism which carries the reflection of `X` to the reflection of
`Z`, a reflection being `σ` on each copy of `W` and a reflection of a product on `C` and on
`R` (`BordismB.IsFibrewise`). -/
def TwoBordism.Class.IsAssociatorClass {K K' K'' T₁ T₂ T A : ClosedOrientedManifold 1}
    {W : BordismB T A} {C : BordismB K K'} {P : BordismB T₁ K''} {Q : BordismB T₂ K''}
    {R : BordismB T₁ T₂} {Y : BordismB T₂ A} {X Z : BordismB T₁ A} (a : TwoBordism.Class X Z)
    (σ : W.carrier → W.carrier)
    (i₁ : P.carrier → X.carrier) (i₂ : W.carrier → X.carrier)
    (il : W.carrier → P.carrier) (ir : C.carrier → P.carrier)
    (l₁ : R.carrier → Z.carrier) (l₂ : Y.carrier → Z.carrier)
    (k₁ : Q.carrier → Y.carrier) (k₂ : W.carrier → Y.carrier)
    (kl : C.carrier → Q.carrier) (kr : W.carrier → Q.carrier) : Prop :=
  ∃ τ τ', a.IsEquivariant τ τ' ∧
    IsPiecewiseMap i₁ i₂ (IsPiecewiseMap il ir (· = σ) IsFibrewise) (· = σ) τ ∧
    IsPiecewiseMap l₁ l₂ IsFibrewise
      (IsPiecewiseMap k₁ k₂ (IsPiecewiseMap kl kr IsFibrewise (· = σ)) (· = σ)) τ'

/-- The class `a` of bordisms from `X` to the product `L` is a *unitor class* for the maps `σ` of
`W` and `δ` of `D`.  The bordism `X` is made of `P` and `W` by `i₁` and `i₂`, and `P` of `D` and
the cylinder `C` by `pd` and `pc`.  The class is the class of the mapping cylinder of a
diffeomorphism which carries the reflection of `X`, which is `σ` on `W`, `δ` on `D` and a
reflection of the product `C`, to a reflection of the product `L`.
The two unitors differ only in which summand of `P` is `D`. -/
def TwoBordism.Class.IsUnitorClass {E K K' K'' T₁ T A : ClosedOrientedManifold 1}
    {W : BordismB T A} {D : BordismB E K} {C : BordismB K' K} {P : BordismB T₁ K''}
    {X L : BordismB T₁ A} (a : TwoBordism.Class X L)
    (σ : W.carrier → W.carrier) (δ : D.carrier → D.carrier)
    (i₁ : P.carrier → X.carrier) (i₂ : W.carrier → X.carrier)
    (pd : D.carrier → P.carrier) (pc : C.carrier → P.carrier) : Prop :=
  ∃ τ τ', a.IsEquivariant τ τ' ∧
    IsPiecewiseMap i₁ i₂ (IsPiecewiseMap pd pc (· = δ) IsFibrewise) (· = σ) τ ∧ IsFibrewise τ'

/-- The map `ι` is a standard planar model of the bordism `W`, which is a pair of pants: the
ends of `W` are two circles and one circle, and `ι` identifies `W` with the closed unit disc
without the open discs of radius `1 / 12` about `-1 / 4` and `1 / 4`, with radial collars
(`BordismB.IsStandardPants`).  No particular bordism with such a model is singled out. -/
def IsPantsModel {M N : ClosedOrientedManifold 1} (W : BordismB M N) (ι : W.carrier → ℂ) : Prop :=
  M = circle.sum circle ∧ N = circle ∧
    ∃ (W₀ : BordismB (circle.sum circle) circle) (ι₀ : W₀.carrier → ℂ),
      IsStandardPants W₀ ι₀ ∧ HEq W W₀ ∧ HEq ι ι₀

/-- The map `κ` is a standard planar model of the bordism `W`, which is a disc: the ends of `W`
are the empty manifold and one circle, and `κ` identifies `W` with the closed unit disc, with a
radial collar (`BordismB.IsStandardDisc`). -/
def IsDiscModel {M N : ClosedOrientedManifold 1} (W : BordismB M N) (κ : W.carrier → ℂ) : Prop :=
  M = ClosedOrientedManifold.empty 1 ∧ N = circle ∧
    ∃ (W₀ : BordismB (ClosedOrientedManifold.empty 1) circle) (κ₀ : W₀.carrier → ℂ),
      IsStandardDisc W₀ κ₀ ∧ HEq W W₀ ∧ HEq κ κ₀

/-- The map `ψ` from `W` is the map `h` of the plane in the model `ι`, read through `j`, outside
the two open discs of radius `1 / 8` about `-1 / 4` and `1 / 4`: a point `p` which `ι` sends
outside these discs goes to `j q`, for every point `q` which `ι` sends to `h (ι p)`. -/
def IsPlanarMapOffLegs {W X : Type*} (ι : W → ℂ) (h : ℂ → ℂ) (ψ j : W → X) : Prop :=
  ∀ p q : W, 1 / 8 ≤ ‖ι p + 1 / 4‖ → 1 / 8 ≤ ‖ι p - 1 / 4‖ → ι q = h (ι p) → ψ p = j q

/-- The map `ψ` from `W` to `X` is a *clockwise exchange of the legs* of `W`.  Here `ι` is a
planar model of `W`, the two legs are the collar `collar` of the incoming end `L`, the map `f`
exchanges the circles of `L`, and `X` is a copy of `W`, included by `j`, behind the lines
`c (v, x)`, the line over `x` going on as the collar line of `W` over `f x`.  Outside the collars
of the legs `ψ` is a half twist of the plane of sense `-1`, so that the discs turn clockwise
about the origin without rotating; and it carries the collar line over `x` into the line of `X`
over `x`. -/
def IsLegExchange {L W X : Type*} (ι : W → ℂ) (collar : EuclideanHalfSpace 1 × L → W)
    (f : L → L) (c : Set.Icc (0 : ℝ) 1 × L → X) (j ψ : W → X) : Prop :=
  ∃ h : ℂ → ℂ, IsPlanarHalfTwist (-1) h ∧ IsPlanarMapOffLegs ι h ψ j ∧
    ∀ (t : EuclideanHalfSpace 1) (x : L),
      (∃ v, ψ (collar (t, x)) = c (v, x)) ∨ ∃ t', ψ (collar (t, x)) = j (collar (t', f x))

namespace MonoidalCells

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (cells : MonoidalCells 1 M obj @hom @hom₂)

/-- The 2-cell `β` from `m` to `b ≫ m` is a *braiding* of the circle, for a planar model `ι` of the
surface of `m` and a 1-cell `b` whose surface is a product, as is the braiding of the circle with
itself: its class is the class of the mapping cylinder of a diffeomorphism from the surface of `m`
to the surface of `b ≫ m` which exchanges the legs clockwise (`BordismB.IsLegExchange`), the lines
of the target being those of the product structure of `b`, continued in the surface of `m`. -/
def IsCircleBraiding {T A : M.carrier} (m : T ⟶ A) {b : T ⟶ T} (ι : (hom m).carrier → ℂ)
    (β : m ⟶ b ≫ m) : Prop :=
  ∃ (f : (obj T).carrier → (obj T).carrier)
    (c : (Set.Icc (0 : ℝ) 1 × (obj T).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ (hom b).carrier)
    (ψ : (hom m).carrier → (hom (b ≫ m)).carrier),
    IsProduct (hom b) f c ∧ (hom₂ β).IsMappingCylinder ψ ∧
      IsLegExchange ι (hom m).inCollar f (fun p => cells.inl b m (c p)) (cells.inr b m) ψ

variable {A : M.carrier} (m : M.monoidal.tensorObj A A ⟶ A)

/-- The 1-cells `m : A ⊗ A → A`, `u : I → A` and the 2-cells `α`, `l`, `r`, `β`, `θ` are *cells
of the circle* for the planar models `ι` of the surface of `m` and `κ` of the surface of `u`:
the models are standard models of a pair of pants and of a disc, complex conjugation in them is
the reflection `σ` of the pair of pants and `δ` of the disc, and

* `α`, from `(m ⊗ 1) ≫ m` to `a ≫ (1 ⊗ m) ≫ m`, and `l` and `r`, from `(u ⊗ 1) ≫ m` and from
  `(1 ⊗ u) ≫ m` to the unit equivalences of `A`, are an associator class and two unitor classes
  (`BordismB.TwoBordism.Class.IsAssociatorClass`, `BordismB.TwoBordism.Class.IsUnitorClass`):
  classes of mapping cylinders of diffeomorphisms which commute with the reflections of the
  surfaces; the reflection of a surface is `σ` on each pair of pants and `δ` on each disc of
  which it is glued, and a reflection of each cylinder as a product;
* `β` is the class of the mapping cylinder of the clockwise half twist of the two legs
  (`BordismB.MonoidalCells.IsCircleBraiding`);
* `θ` is the class of the mapping cylinder of the positive Dehn twist of the cylinder
  (`BordismB.TwoBordism.Class.IsDehnTwist`).

No equation between these cells is part of the condition. -/
def IsCircleCells (ι : (hom m).carrier → ℂ) {u : M.monoidal.tensorUnit.unit ⟶ A}
    (κ : (hom u).carrier → ℂ)
    (α : M.monoidal.tensorHom m (𝟙 A) ≫ m ⟶
      M.monoidal.assocApp A A A ≫ M.monoidal.tensorHom (𝟙 A) m ≫ m)
    (l : M.monoidal.tensorHom u (𝟙 A) ≫ m ⟶ M.monoidal.tensorUnit.lApp A)
    (r : M.monoidal.tensorHom (𝟙 A) u ≫ m ⟶ M.monoidal.tensorUnit.rApp A)
    (β : m ⟶ M.symmetric.braiding.bApp A A ≫ m) (θ : 𝟙 A ⟶ 𝟙 A) : Prop :=
  IsPantsModel (hom m) ι ∧ IsDiscModel (hom u) κ ∧
    ∃ (σ : (hom m).carrier → (hom m).carrier) (δ : (hom u).carrier → (hom u).carrier),
      (∀ p, ι (σ p) = conj (ι p)) ∧ (∀ d, κ (δ d) = conj (κ d)) ∧
      (hom₂ α).IsAssociatorClass σ (cells.inl _ m) (cells.inr _ m)
        (cells.sumInl m (𝟙 A)) (cells.sumInr m (𝟙 A))
        (cells.inl _ _) (cells.inr _ _) (cells.inl _ m) (cells.inr _ m)
        (cells.sumInl (𝟙 A) m) (cells.sumInr (𝟙 A) m) ∧
      (hom₂ l).IsUnitorClass σ δ (cells.inl _ m) (cells.inr _ m)
        (cells.sumInl u (𝟙 A)) (cells.sumInr u (𝟙 A)) ∧
      (hom₂ r).IsUnitorClass σ δ (cells.inl _ m) (cells.inr _ m)
        (cells.sumInr (𝟙 A) u) (cells.sumInl (𝟙 A) u) ∧
      cells.IsCircleBraiding m ι β ∧ (hom₂ θ).IsDehnTwist

end MonoidalCells

end BordismB
