import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# The smash product of a spectrum with a space

For a spectrum `X` and a pointed space `Z`, the spectrum `X ∧ Z` of Freed–Hopkins §6.1.1 has
`n`-th space `X_n ∧ Z`, with structure maps induced by those of `X`. The construction is made for
a space `Z` with a subset `A` to be collapsed, which gives `X ∧ (Z/A)`: this covers pointed
spaces (`A` a point), the circle `S¹ = I/{0, 1}` and the spheres `I^k/∂I^k`, and spaces with a
disjoint base point (`A` empty).

## Main definitions

* `SequentialSpectrum.smashPair X Z A z₀`: the spectrum `X ∧ (Z/A)`.
* `SequentialSpectrum.smash X Z z₀`: the smash product `X ∧ Z` with the pointed space `(Z, z₀)`,
  and `SequentialSpectrum.smashMk X Z z₀ n`: the quotient map `X_n × Z → X_n ∧ Z`.
* `SequentialSpectrum.smashPairMap`: the map `X ∧ (Z/A) → Y ∧ (Z/A)` induced by a map `X → Y`.
-/

universe u v

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u}) (Z : Type v) [TopologicalSpace Z] (A : Set Z)

/-- The points of `X_n × Z` that go to the base point of `X_n ∧ (Z/A)`: those in
`{base} × Z ∪ X_n × A`. -/
def IsCollapsed (n : ℕ) (p : X.space n × Z) : Prop :=
  p.1 = X.base n ∨ p.2 ∈ A

/-- The space `X_n ∧ (Z/A)`: the quotient of `X_n × Z` in which `{base} × Z ∪ X_n × A` is
collapsed to a point. -/
abbrev SmashSpace (n : ℕ) : Type (max u v) :=
  Quot fun p q : X.space n × Z => X.IsCollapsed Z A n p ∧ X.IsCollapsed Z A n q

variable {Z A} in
omit [TopologicalSpace Z] in
theorem smashSpace_eq_base {n : ℕ} {p : X.space n × Z} (z₀ : Z) (hp : X.IsCollapsed Z A n p) :
    (Quot.mk _ p : X.SmashSpace Z A n) = Quot.mk _ (X.base n, z₀) :=
  Quot.sound ⟨hp, Or.inl rfl⟩

/-- The spectrum `X ∧ (Z/A)`, for a space `Z` and a subset `A` of `Z`: its `n`-th space is
`X_n ∧ (Z/A)`, the quotient of `X_n × Z` collapsing `{base} × Z ∪ X_n × A`, and its structure
maps are induced by those of `X`. The point `z₀` of `Z` only serves to name the base point, the
class of `(base, z₀)`, which does not depend on `z₀`. -/
def smashPair (z₀ : Z) : SequentialSpectrum.{max u v} where
  space := X.SmashSpace Z A
  base n := Quot.mk _ (X.base n, z₀)
  structMap n := ⟨fun p => Quot.lift
      (fun q : X.space n × Z => (Quot.mk _ (X.structMap n (p.1, q.1), q.2) : X.SmashSpace Z A (n + 1)))
      (fun q q' h =>
        have key (r : X.space n × Z) (hr : X.IsCollapsed Z A n r) :
            X.IsCollapsed Z A (n + 1) (X.structMap n (p.1, r.1), r.2) :=
          hr.imp (fun h => (congrArg (fun x => X.structMap n (p.1, x)) h).trans
            (X.structMap_base n p.1)) id
        Quot.sound ⟨key q h.1, key q' h.2⟩) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      (((X.structMap n).continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))⟩
  structMap_zero n := Quot.ind fun q =>
    X.smashSpace_eq_base z₀ (Or.inl (X.structMap_zero n q.1))
  structMap_one n := Quot.ind fun q =>
    X.smashSpace_eq_base z₀ (Or.inl (X.structMap_one n q.1))
  structMap_base n t := X.smashSpace_eq_base z₀ (Or.inl (X.structMap_base n t))

/-- The smash product `X ∧ Z` of a spectrum `X` with a pointed space `(Z, z₀)`: the spectrum with
`n`-th space `X_n ∧ Z` and structure maps
`S¹ ∧ (X_n ∧ Z) ≅ (S¹ ∧ X_n) ∧ Z → X_{n+1} ∧ Z` induced by those of `X`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.40
See more: freed-hopkins-reflection-positivity-invertible-phases p.40 -/
def smash (z₀ : Z) : SequentialSpectrum.{max u v} :=
  X.smashPair Z {z₀} z₀

/-- The quotient map `X_n × Z → X_n ∧ Z`, sending a point `(x, z)` to its class `[x, z]`. -/
def smashMk (z₀ : Z) (n : ℕ) : C(X.space n × Z, (X.smash Z z₀).space n) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

variable {X} {Y : SequentialSpectrum.{u}}

/-- The map `X ∧ (Z/A) → Y ∧ (Z/A)` induced by a map of spectra `X → Y`. -/
def smashPairMap (f : X ⟶ Y) (z₀ : Z) : X.smashPair Z A z₀ ⟶ Y.smashPair Z A z₀ where
  app n := ⟨Quot.map (fun p : X.space n × Z => (Hom.app f n p.1, p.2)) fun p q h =>
      have key (r : X.space n × Z) (hr : X.IsCollapsed Z A n r) :
          Y.IsCollapsed Z A n (Hom.app f n r.1, r.2) :=
        hr.imp (fun h => (congrArg (Hom.app f n) h).trans (f.app_base n)) id
      ⟨key p h.1, key q h.2⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      (((Hom.app f n).continuous.comp continuous_fst).prodMk continuous_snd))⟩
  app_base n := congrArg (Quot.mk _) (Prod.ext (f.app_base n) rfl)
  app_structMap n t := Quot.ind fun q =>
    congrArg (Quot.mk _) (Prod.ext (f.app_structMap n t q.1) rfl)

end SequentialSpectrum
