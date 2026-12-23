/-
Open, closed and planar open topological quantum field theories in two dimensions.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Bordism.TQFT

/-!
# Open, closed and planar open TQFTs

The category of open-closed cobordisms has three monoidal subcategories of interest: the purely
open cobordisms, the purely closed ones, and the purely open ones that lie in the plane.  A
theory on the purely closed part is a two-dimensional TQFT in the usual sense.  For the two open
parts a theory is given on surfaces, in the same way as for
`OpenClosedTopologicalFieldTheory`.

## Main definitions

* `OpenClosedBorderedSurface.IsPurelyOpen S inc out`: `S` is a purely open cobordism from the
  intervals listed by `inc` to those listed by `out`.
* `OpenClosedBorderedSurface.IsPlanarOpen S inc out`: this cobordism moreover lies in the strip
  `ℝ × [0, 1]`, with its source intervals in order along the bottom and its target intervals in
  order along the top.
* `OpenClosedBorderedSurface.IsFunctorial`, `OpenClosedBorderedSurface.MapsUnionsToTensor`,
  `OpenClosedBorderedSurface.IsCoherent`: the laws of a strong monoidal functor given on
  surfaces.
* `OpenClosedCobordismCategory.PlanarOpenTQFT C`, `OpenClosedCobordismCategory.OpenTQFT C`,
  `OpenClosedCobordismCategory.ClosedTQFT C`.

## Implementation notes

An object of the open parts is a sequence of intervals, so it is a natural number, and the
tensor product of objects is addition.  The categories themselves are not built: their morphisms
are enumerated surfaces up to `OpenClosedTopologicalFieldTheory.IsEquivalent`, their composition
is `OpenClosedTopologicalFieldTheory.IsSewing`, their identities are the unions of half-strips
and their tensor product of morphisms is `OpenClosedBorderedSurface.IsFreeUnion`.  Without the
order along the two edges of the strip, the cobordism that exchanges two intervals would be
planar, two discs being planar surfaces, and the planar part would carry the symmetry.
-/

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe u v w

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory

/-- The sectors of a list of intervals, for a single boundary colour. -/
abbrev intervalSectors (m : ℕ) : Fin m → Option (Unit × Unit) := fun _ => some ((), ())

/-- The surface is a purely open cobordism from `m` intervals to `n` intervals: `inc` lists its
incoming and `out` its outgoing string boundaries, all of which are segments, no other piece of
the boundary is a string boundary, and every connected component has free boundary. -/
def IsPurelyOpen (S : OpenClosedBorderedSurface.{u} Unit) {m n : ℕ} (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) : Prop :=
  IsEnumeration S (intervalSectors m) (intervalSectors n) inc out ∧
    (∀ k, S.label k = none → k ∈ range inc ∪ range out) ∧
      ∀ x : S.W, ∃ k, S.label k ≠ none ∧ (connectedComponent x ∩ (S.piece k).carrier).Nonempty

/-- Under `e` the segment `p` is the interval of radius `1 / 4` about `i + 1` at the height `h`,
with its first end on the left. -/
def MapsToInterval {W : Type u} (e : W → ℝ × ℝ) (p : Piece W) (i : ℕ) (h : ℝ) : Prop :=
  ∃ I x y, p = (I, Sum.inr (x, y)) ∧
    e '' I = Icc ((i : ℝ) + 3 / 4) ((i : ℝ) + 5 / 4) ×ˢ {h} ∧
      e x = ((i : ℝ) + 3 / 4, h) ∧ e y = ((i : ℝ) + 5 / 4, h)

/-- A purely open cobordism is planar when it embeds in the strip `ℝ × [0, 1]` so that the
incoming intervals are the standard intervals on the bottom edge, the outgoing ones those on the
top edge, each with its first end on the left, and nothing else meets the two edges. -/
def IsPlanarOpen (S : OpenClosedBorderedSurface.{u} Unit) {m n : ℕ} (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) : Prop :=
  S.IsPurelyOpen inc out ∧ ∃ e : S.W → ℝ × ℝ, Topology.IsEmbedding e ∧
    (∀ x, (e x).2 ∈ Icc (0 : ℝ) 1) ∧
    (∀ i, MapsToInterval e (S.piece (inc i)) i 0) ∧
    (∀ j, MapsToInterval e (S.piece (out j)) j 1) ∧
    ∀ x, ((e x).2 = 0 → ∃ i, x ∈ (S.piece (inc i)).carrier) ∧
      ((e x).2 = 1 → ∃ j, x ∈ (S.piece (out j)).carrier)

/-- The surface `S` is the free union of `S₁` and `S₂`: the two lie in `S` as complementary
parts, their orientations, free boundary curves and labels are those of `S`, and the string
boundaries of `S₁` are listed before those of `S₂`. -/
def IsFreeUnion {L : Type w} (S₁ S₂ S : OpenClosedBorderedSurface.{u} L) {m₁ n₁ m₂ n₂ : ℕ}
    (inc₁ : Fin m₁ → Fin S₁.n) (out₁ : Fin n₁ → Fin S₁.n) (inc₂ : Fin m₂ → Fin S₂.n)
    (out₂ : Fin n₂ → Fin S₂.n) (inc : Fin (m₁ + m₂) → Fin S.n)
    (out : Fin (n₁ + n₂) → Fin S.n) : Prop :=
  ∃ (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W), Continuous j₁ ∧ Function.Injective j₁ ∧
    Continuous j₂ ∧ Function.Injective j₂ ∧
    (∀ x, x ∉ (𝓡∂ 2).boundary S₁.W → S₁.orientation.PreservesAt S.orientation j₁ x) ∧
    (∀ x, x ∉ (𝓡∂ 2).boundary S₂.W → S₂.orientation.PreservesAt S.orientation j₂ x) ∧
    IsCompl (range j₁) (range j₂) ∧
    (∀ i, S.piece (inc i) = Fin.append (fun l => (S₁.piece (inc₁ l)).map j₁)
      (fun l => (S₂.piece (inc₂ l)).map j₂) i) ∧
    (∀ i, S.piece (out i) = Fin.append (fun l => (S₁.piece (out₁ l)).map j₁)
      (fun l => (S₂.piece (out₂ l)).map j₂) i) ∧
    (∀ k c, S₁.label k = some c →
      ∃ k', S.label k' = some c ∧ (S.piece k').carrier = j₁ '' (S₁.piece k).carrier) ∧
    ∀ k c, S₂.label k = some c →
      ∃ k', S.label k' = some c ∧ (S.piece k').carrier = j₂ '' (S₂.piece k).carrier

section Laws

variable (P : ∀ (S : OpenClosedBorderedSurface.{u} Unit) {m n : ℕ},
    (Fin m → Fin S.n) → (Fin n → Fin S.n) → Prop)
  {C : Type v} [Category.{w} C] (obj : ℕ → C)
  (map : ∀ (S : OpenClosedBorderedSurface.{u} Unit) {m n : ℕ} {inc : Fin m → Fin S.n}
    {out : Fin n → Fin S.n}, P S inc out → (obj m ⟶ obj n))

/-- The assignment of an object to every number of intervals and of a morphism to every surface
that satisfies `P` is a functor: equivalent surfaces have the same image, the image of a sewn
surface is the composite, and a union of half-strips, each from an interval to the one with the
same place, goes to the identity. -/
def IsFunctorial : Prop :=
  (∀ (S S' : OpenClosedBorderedSurface.{u} Unit) (m n : ℕ) (inc : Fin m → Fin S.n)
    (out : Fin n → Fin S.n) (inc' : Fin m → Fin S'.n) (out' : Fin n → Fin S'.n)
    (h : P S inc out) (h' : P S' inc' out'),
    IsEquivalent S S' inc out inc' out' → map S h = map S' h') ∧
  (∀ (S₁ S₂ S : OpenClosedBorderedSurface.{u} Unit) (m n p : ℕ)
    (inc₁ : Fin m → Fin S₁.n) (out₁ : Fin n → Fin S₁.n) (inc₂ : Fin n → Fin S₂.n)
    (out₂ : Fin p → Fin S₂.n) (inc : Fin m → Fin S.n) (out : Fin p → Fin S.n)
    (h₁ : P S₁ inc₁ out₁) (h₂ : P S₂ inc₂ out₂) (h : P S inc out),
    IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out → map S h = map S₁ h₁ ≫ map S₂ h₂) ∧
  ∀ (S : OpenClosedBorderedSurface.{u} Unit) (m : ℕ) (inc out : Fin m → Fin S.n)
    (h : P S inc out), IsIdentity S (intervalSectors m) inc out → map S h = 𝟙 (obj m)

variable [MonoidalCategory C] (tensor : ∀ m n, obj m ⊗ obj n ≅ obj (m + n))
  (unit : 𝟙_ C ≅ obj 0)

/-- The comparison isomorphisms are natural: the image of a free union is the tensor product of
the images. -/
def MapsUnionsToTensor : Prop :=
  ∀ (S₁ S₂ S : OpenClosedBorderedSurface.{u} Unit) (m₁ n₁ m₂ n₂ : ℕ)
    (inc₁ : Fin m₁ → Fin S₁.n) (out₁ : Fin n₁ → Fin S₁.n) (inc₂ : Fin m₂ → Fin S₂.n)
    (out₂ : Fin n₂ → Fin S₂.n) (inc : Fin (m₁ + m₂) → Fin S.n)
    (out : Fin (n₁ + n₂) → Fin S.n)
    (h₁ : P S₁ inc₁ out₁) (h₂ : P S₂ inc₂ out₂) (h : P S inc out),
    IsFreeUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out →
      (tensor m₁ m₂).hom ≫ map S h = (map S₁ h₁ ⊗ₘ map S₂ h₂) ≫ (tensor n₁ n₂).hom

/-- The comparison isomorphisms are compatible with the associators and the unitors. -/
def IsCoherent : Prop :=
  (∀ l m n : ℕ,
    ((tensor l m).hom ▷ obj n) ≫ (tensor (l + m) n).hom ≫ eqToHom (by rw [Nat.add_assoc]) =
      (α_ (obj l) (obj m) (obj n)).hom ≫ (obj l ◁ (tensor m n).hom) ≫
        (tensor l (m + n)).hom) ∧
  (∀ n : ℕ,
    (unit.hom ▷ obj n) ≫ (tensor 0 n).hom ≫ eqToHom (by rw [Nat.zero_add]) =
      (λ_ (obj n)).hom) ∧
  ∀ n : ℕ,
    (obj n ◁ unit.hom) ≫ (tensor n 0).hom ≫ eqToHom (by rw [Nat.add_zero]) = (ρ_ (obj n)).hom

end Laws

end OpenClosedBorderedSurface

namespace OpenClosedCobordismCategory

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

/-- A **planar open TQFT** with values in a monoidal category `C`, which need not be symmetric:
a strong monoidal functor on the planar open cobordisms, given on surfaces.  To `n` intervals it
gives the object `obj n`, naturally isomorphic to the tensor product for a concatenation, and to
a planar open cobordism a morphism that depends only on the equivalence class, composes under
sewing and is the identity on unions of half-strips.

See more: lauda-pfeiffer-open-closed-strings p.42
See more: lauda-pfeiffer-open-closed-strings p.42
Convention: the subcategory is given by representatives, as in `OpenClosedTopologicalFieldTheory`: surfaces up to orientation-preserving diffeomorphism, sewing, unions of half-strips and free union; intervals are not parametrised; planar means embeddable in the strip with the source in order on the bottom edge and the target in order on the top edge, since otherwise the exchange of two intervals would be planar; the functor is strong monoidal, the allowed departure. -/
structure PlanarOpenTQFT (C : Type v) [Category.{w} C] [MonoidalCategory C] where
  /-- The image of a sequence of `n` intervals. -/
  obj : ℕ → C
  /-- The comparison isomorphism of two sequences and their concatenation. -/
  tensor (m n : ℕ) : obj m ⊗ obj n ≅ obj (m + n)
  /-- The comparison isomorphism for the empty sequence. -/
  unit : 𝟙_ C ≅ obj 0
  /-- The image of a cobordism. -/
  map : ∀ (S : OpenClosedBorderedSurface.{u} Unit) {m n : ℕ} {inc : Fin m → Fin S.n}
    {out : Fin n → Fin S.n}, S.IsPlanarOpen inc out → (obj m ⟶ obj n)
  /-- Equivalent cobordisms have the same image, sewing goes to composition and unions of
  half-strips to identities. -/
  functorial : IsFunctorial @OpenClosedBorderedSurface.IsPlanarOpen obj map
  /-- Free unions go to tensor products. -/
  map_union : MapsUnionsToTensor @OpenClosedBorderedSurface.IsPlanarOpen obj map tensor
  /-- The comparison isomorphisms are compatible with the associators and the unitors. -/
  coherent : IsCoherent obj tensor unit

/-- An **open TQFT** with values in a symmetric monoidal category `C`: a symmetric monoidal
functor on the purely open cobordisms, given on surfaces.  Besides the data and laws of a
strong monoidal functor it sends the symmetry, a union of `m + n` half-strips whose first `m`
targets are listed after the last `n`, to the braiding of `C`.

See more: lauda-pfeiffer-open-closed-strings p.42
See more: lauda-pfeiffer-open-closed-strings p.42
Convention: the subcategory is given by representatives, as in `OpenClosedTopologicalFieldTheory`: surfaces up to orientation-preserving diffeomorphism, sewing, unions of half-strips and free union; intervals are not parametrised; purely open means that all string boundaries are intervals and every component has free boundary; the functor is symmetric monoidal, the allowed departure. -/
structure OpenTQFT (C : Type v) [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C] where
  /-- The image of a sequence of `n` intervals. -/
  obj : ℕ → C
  /-- The comparison isomorphism of two sequences and their concatenation. -/
  tensor (m n : ℕ) : obj m ⊗ obj n ≅ obj (m + n)
  /-- The comparison isomorphism for the empty sequence. -/
  unit : 𝟙_ C ≅ obj 0
  /-- The image of a cobordism. -/
  map : ∀ (S : OpenClosedBorderedSurface.{u} Unit) {m n : ℕ} {inc : Fin m → Fin S.n}
    {out : Fin n → Fin S.n}, S.IsPurelyOpen inc out → (obj m ⟶ obj n)
  /-- Equivalent cobordisms have the same image, sewing goes to composition and unions of
  half-strips to identities. -/
  functorial : IsFunctorial @OpenClosedBorderedSurface.IsPurelyOpen obj map
  /-- Free unions go to tensor products. -/
  map_union : MapsUnionsToTensor @OpenClosedBorderedSurface.IsPurelyOpen obj map tensor
  /-- The comparison isomorphisms are compatible with the associators and the unitors. -/
  coherent : IsCoherent obj tensor unit
  /-- The symmetry of cobordisms goes to the braiding. -/
  map_symm {S : OpenClosedBorderedSurface.{u} Unit} {m n : ℕ} {inc : Fin (m + n) → Fin S.n}
    {out : Fin (n + m) → Fin S.n} (h : S.IsPurelyOpen inc out)
    (hS : IsIdentity S (intervalSectors (m + n)) inc fun i => out (finAddFlip i)) :
    (tensor m n).hom ≫ map S h = (β_ (obj m) (obj n)).hom ≫ (tensor n m).hom

/-- A **closed TQFT** with values in a symmetric monoidal category `C`: a symmetric monoidal
functor on the category of closed oriented one-manifolds and oriented two-dimensional
cobordisms, the category of purely closed cobordisms.

See more: lauda-pfeiffer-open-closed-strings p.42
See more: lauda-pfeiffer-open-closed-strings p.42
Convention: the category of purely closed cobordisms is taken with all closed oriented one-manifolds as objects, which is equivalent to its part on sequences of standard circles; the functor is symmetric monoidal, the allowed departure. -/
abbrev ClosedTQFT (C : Type v) [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C] :=
  BordismB.TQFT 1 C

end OpenClosedCobordismCategory

end
