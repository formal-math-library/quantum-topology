import Canon.DerivedGeometry.DModulePullback

/-!
# D-modules invariant along two maps

For a map `f : Y → X` of schemes over `k` the inverse image of a left D-module on `X` is the
target of the universal map of D-modules over `f`.  For two maps `a, p : Z → X` a D-module on `X`
is invariant along them when its two inverse images to `Z` agree; with `a` the action and `p`
the projection `G × X → X` of a connected group this is equivariance.

## Main definitions

* `DerivedGeometry.DModuleMap.IsUniversal`: a map over `f` exhibiting an inverse image.
* `ClassicalLanglands.IsInvariantAlong`: the inverse images along two maps agree.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry

namespace DerivedGeometry.DModuleMap

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- A map of D-modules `φ : M → N` over `f : Y → X` is universal, exhibiting `N` as the inverse
image of `M` along `f`, if every map over `f` out of `M` is its composite with one map of
`D_Y`-modules out of `N`, and with only one.  Here `X` and `Y` are any schemes over any commutative
ring; a standard treatment has smooth varieties over the complex numbers.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Miličić, Lectures on Algebraic Theory of D-Modules; Mustaţă, D-modules and singularities,
Section 6.1 (before Remark 6.1); Etingof, Introduction to algebraic D-modules
Convention: this is the underived inverse image; it is the derived one when `f` is flat, as actions and projections are. -/
def IsUniversal (φ : DModuleMap f M N) : Prop :=
  ∀ (N' : SheafOfModules.{u} (differentialOperatorSheaf Y)) (φ' : DModuleMap f M N'),
    ∃! g : N ⟶ N', ∀ (U : X.left.Opens) (m : DSections M U),
      (g.val.app (op (f.left ⁻¹ᵁ U))).hom (φ.app U m) = φ'.app U m

end DerivedGeometry.DModuleMap

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

/-- A D-module `M` on `X` is invariant along `a, p : Z → X` if one D-module on `Z` is an inverse
image of `M` along both, that is, if `a^*M ≅ p^*M`. With `a` the action and `p` the projection
`K × X → X` of a connected linear algebraic group this is `K`-equivariance: on smooth schemes in
characteristic zero a quasi-coherent `M` then has exactly one isomorphism `a^*M ≅ p^*M` that is the
identity at the unit of `K` and satisfies the cocycle condition.  The definition is made for any
schemes over any commutative ring.

See more: zhu-intro-affine-grassmannians p.58
Convention: for the action and the projection of a connected group this is equivariance, the cocycle condition then being automatic after normalising the isomorphism; D-modules take the place of perverse sheaves, as the source allows in characteristic zero; for other maps this is a stated default. -/
def IsInvariantAlong (a p : Z ⟶ X) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (φ : DModuleMap a M N)
    (ψ : DModuleMap p M N), φ.IsUniversal ∧ ψ.IsUniversal

end ClassicalLanglands

end
