import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The cotangent bundle of a scheme over a field

The points of the cotangent bundle `T*Y` of a scheme `Y` over a field `k`, which need not be smooth,
are the pairs of a rational point `y` of `Y` and an element of the fibre at `y` of the sheaf of
Kähler differentials. They carry a Zariski topology: a set of them is closed if every algebraic
family `∑ cᵢ(x) daᵢ(g(x))` of cotangent vectors meets it in a closed set of parameters `x`. For `k`
algebraically closed and `Y` locally of finite type the closed sets are those of the total space of
the sheaf of differentials.

## Main definitions

* `ComplementaryLemmas.CotangentVector Y`: the points of `T*Y`, with the Zariski topology.
* `ComplementaryLemmas.CotangentVector.differential g`: the differential of a function on `Y`.
* `ComplementaryLemmas.CotangentVectorAlong f`: the points of the pullback `X ×_Y T*Y` along `f : X ⟶ Y`.
* `ComplementaryLemmas.CotangentVectorAlong.pullback`: the codifferential `X ×_Y T*Y → T*X`.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

section Algebra

variable (k A : Type*) {B : Type*} [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing B] [IsLocalRing B] [Algebra k B]

/-- The fibre at the closed point of the module of Kähler differentials of a local ring. -/
abbrev DifferentialFiber : Type _ := Ω[A⁄k] ⧸ (maximalIdeal A • (⊤ : Submodule A Ω[A⁄k]))

variable {k A}

/-- A local homomorphism carries differentials to differentials, and so do its fibres. -/
def DifferentialFiber.map (φ : A →ₐ[k] B) [IsLocalHom φ.toRingHom] :
    DifferentialFiber k A →ₗ[k] DifferentialFiber k B :=
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  (Submodule.liftQ _ (((maximalIdeal B • (⊤ : Submodule B Ω[B⁄k])).mkQ.restrictScalars A) ∘ₗ
    KaehlerDifferential.map k k A B) (Submodule.smul_le.2 fun a ha x _ => by
      rw [LinearMap.mem_ker, map_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        ← IsScalarTower.algebraMap_smul B a, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.smul_mem_smul (map_nonunit φ.toRingHom a ha) trivial))).restrictScalars k

end Algebra

variable {k : Type u} [Field k]

/-- The rational points of a scheme `Y` over `k`: the sections of its structure morphism. -/
abbrev RationalPoint (Y : Over (Spec (.of k))) : Type u := 𝟙_ (Over (Spec (.of k))) ⟶ Y

namespace RationalPoint

variable {Y : Over (Spec (.of k))}

/-- The point of the underlying space at which a rational point lies. -/
def image (y : RationalPoint Y) : Y.left := y.left (closedPoint k)

/-- The value in `k` of a function at a rational point. -/
def value (y : RationalPoint Y) (c : Γ(Y.left, ⊤)) : k :=
  (Scheme.ΓSpecIso (.of k)).hom (y.left.appTop c)

/-- The Zariski topology on the set of rational points. -/
abbrev zariskiTopology (Y : Over (Spec (.of k))) : TopologicalSpace (RationalPoint Y) :=
  .induced image inferInstance

end RationalPoint

variable {Y : Over (Spec (.of k))}

/-- The inclusion of an open subscheme, as a morphism of schemes over `k`. -/
abbrev openInclusion (U : Y.left.Opens) : Over.mk (U.ι ≫ Y.hom) ⟶ Y := Over.homMk U.ι

/-- The local rings of a scheme over `k` are `k`-algebras. -/
abbrev stalkAlgebra (y : Y.left) : Algebra k (Y.left.presheaf.stalk y) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫ Y.left.presheaf.germ ⊤ y trivial).hom.toAlgebra

attribute [local instance] stalkAlgebra

/-- The cotangent space `T*_y Y` of a scheme at a rational point `y`: the fibre of the sheaf of
Kähler differentials. -/
def CotangentSpace (y : RationalPoint Y) : Type u :=
  DifferentialFiber k (Y.left.presheaf.stalk y.image)
deriving AddCommGroup, Module k

/-- The differential at a rational point of a function that is defined near it. -/
def differentialAt {U : Y.left.Opens} (g : Γ(Y.left, U)) (y : RationalPoint Y) (hy : y.image ∈ U) :
    CotangentSpace y :=
  Submodule.Quotient.mk (KaehlerDifferential.D k _ (Y.left.presheaf.germ U _ hy g))

/-- The map of local rings induced by a morphism of schemes over `k` is `k`-linear. -/
def stalkAlgHom {X : Over (Spec (.of k))} (f : X ⟶ Y) (x : X.left) :
    Y.left.presheaf.stalk (f.left x) →ₐ[k] X.left.presheaf.stalk x where
  toRingHom := (f.left.stalkMap x).hom
  commutes' c := by
    have h : Y.hom.appTop ≫ f.left.appTop = X.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, Over.w]
    change (f.left.stalkMap x).hom (Y.left.presheaf.germ ⊤ (f.left x) trivial
      (Y.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = X.left.presheaf.germ ⊤ x trivial
        (X.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
    rw [← h]
    exact Scheme.Hom.germ_stalkMap_apply f.left ⊤ x trivial _

/-- The codifferential `T*_{f(x)} Y → T*_x X` of a morphism `f : X ⟶ Y`. -/
def codifferential {X : Over (Spec (.of k))} (f : X ⟶ Y) (x : RationalPoint X) :
    CotangentSpace (x ≫ f : RationalPoint Y) →ₗ[k] CotangentSpace x :=
  let φ : Y.left.presheaf.stalk (RationalPoint.image (x ≫ f)) →ₐ[k] _ := stalkAlgHom f x.image
  haveI : IsLocalHom φ.toRingHom := inferInstanceAs (IsLocalHom (f.left.stalkMap x.image).hom)
  DifferentialFiber.map φ

/-- An algebraic family of cotangent vectors of `Y` along a morphism `g : X ⟶ Y`: functions `cᵢ` on
`X`, and functions `aᵢ` on an open subset of `Y` that contains the image of `g`. -/
structure CovectorFamily {X : Over (Spec (.of k))} (g : X ⟶ Y) where
  /-- An open subset of `Y`. -/
  domain : Y.left.Opens
  mem_domain (x : X.left) : g.left x ∈ domain
  /-- The number of terms of the sum. -/
  length : ℕ
  /-- The functions `aᵢ` on the open subset of `Y`. -/
  function : Fin length → Γ(Y.left, domain)
  /-- The functions `cᵢ` on `X`. -/
  coefficient : Fin length → Γ(X.left, ⊤)

/-- The member `∑ cᵢ(x) daᵢ(g(x))` of an algebraic family of cotangent vectors. -/
def CovectorFamily.eval {X : Over (Spec (.of k))} {g : X ⟶ Y} (ω : CovectorFamily g)
    (x : RationalPoint X) : CotangentSpace (x ≫ g : RationalPoint Y) :=
  ∑ i, x.value (ω.coefficient i) • differentialAt (ω.function i) (x ≫ g) (ω.mem_domain x.image)

variable (Y) in
/-- A point of the cotangent bundle `T*Y` of a scheme over `k`: a rational point and a cotangent
vector at it. -/
@[ext]
structure CotangentVector where
  /-- The base point. -/
  point : RationalPoint Y
  /-- The cotangent vector at the base point. -/
  covector : CotangentSpace point

namespace CotangentVector

/-- The Zariski topology of the cotangent bundle: a set of cotangent vectors is closed if every
algebraic family of cotangent vectors meets it in a closed set of parameters. -/
instance : TopologicalSpace (CotangentVector Y) :=
  ⨆ (X : Over (Spec (.of k))) (g : X ⟶ Y) (ω : CovectorFamily g),
    .coinduced (fun x : RationalPoint X => ⟨x ≫ g, ω.eval x⟩) (RationalPoint.zariskiTopology X)

/-- The differential of a function on `Y`, as a section of the cotangent bundle. -/
def differential (g : Γ(Y.left, ⊤)) (y : RationalPoint Y) : CotangentVector Y :=
  ⟨y, differentialAt g y trivial⟩

variable (Y) in
/-- The zero section of the cotangent bundle. -/
def zeroSection : Set (CotangentVector Y) := {v | v.covector = 0}

end CotangentVector

/-- A point of the pullback `X ×_Y T*Y` of the cotangent bundle along `f : X ⟶ Y`: a rational point
`x` of `X` and a cotangent vector of `Y` at `f(x)`. -/
@[ext]
structure CotangentVectorAlong {X : Over (Spec (.of k))} (f : X ⟶ Y) where
  /-- The point of `X`. -/
  point : RationalPoint X
  /-- The cotangent vector of `Y` at the image of that point. -/
  covector : CotangentSpace (point ≫ f : RationalPoint Y)

namespace CotangentVectorAlong

variable {X : Over (Spec (.of k))} {f : X ⟶ Y}

/-- The Zariski topology of the pullback of the cotangent bundle, defined by algebraic families as
for the cotangent bundle. -/
instance : TopologicalSpace (CotangentVectorAlong f) :=
  ⨆ (Z : Over (Spec (.of k))) (h : Z ⟶ X) (ω : CovectorFamily (h ≫ f)),
    .coinduced (fun z : RationalPoint Z => ⟨z ≫ h, ω.eval z⟩) (RationalPoint.zariskiTopology Z)

/-- The projection `X ×_Y T*Y → T*Y`. -/
def vector (v : CotangentVectorAlong f) : CotangentVector Y := ⟨v.point ≫ f, v.covector⟩

/-- The codifferential `X ×_Y T*Y → T*X`. -/
def pullback (v : CotangentVectorAlong f) : CotangentVector X :=
  ⟨v.point, codifferential f v.point v.covector⟩

end CotangentVectorAlong

end ComplementaryLemmas
