import Canon.ClassicalLanglands.DetCohomology
import Canon.ClassicalLanglands.VectorBundle

/-!
# The Weil pairing of line bundles on a family of curves

For line bundles `L`, `M` on `X × S` the line `W(L, M) = D(L ⊗ M) ⊗ D(L)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` on
`S`, with its functoriality in isomorphisms.

## Main definitions

* `AlgebraicGeometry.weilPairing`, `weilPairingMap`.
* `AlgebraicGeometry.IsDetBaseChangeTo`: base change of `D` followed by an identification.
* `AlgebraicGeometry.fromCurve`: a module on `X` pulled back to `X × S`.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

open DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

/-- `β` is the base change map of `D` along `φ` followed by the identification `u` of the pullback
of `E` with `E'`. -/
def IsDetBaseChangeTo (φ : S' ⟶ S) (E : (Total f S).Modules) {E' : (Total f S').Modules}
    (u : (pullback (totalMap f φ)).obj E ⟶ E')
    (β : (pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E') : Prop :=
  ∃ (v : (pullback (totalMap f φ)).obj E ≅ E')
    (β₀ : (pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((pullback (totalMap f φ)).obj E)),
    v.hom = u ∧ IsDetBaseChange φ E β₀ ∧ β = β₀ ≫ detCohomologyMap v

variable (f) in
/-- The pullback to `X × S` of a module on `X`. -/
abbrev fromCurve (S : Over (Spec (.of k))) (M : X.Modules) : (Total f S).Modules :=
  (pullback (Limits.pullback.fst f S.hom)).obj M

/-- The identification of the pullback along `S' → S` of a module coming from `X`. -/
def fromCurvePullback (φ : S' ⟶ S) (M : X.Modules) :
    (pullback (totalMap f φ)).obj (fromCurve f S M) ⟶ fromCurve f S' M :=
  (pullbackComp (totalMap f φ) (Limits.pullback.fst f S.hom)).hom.app M ≫
    (pullbackCongr (Limits.pullback.lift_fst _ _ _)).hom.app M

/-- The Weil pairing `W(L, M) = D(L ⊗ M) ⊗ D(L)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` of two line bundles on
`X × S`: a line bundle on `S`, the inverse of a line being its dual.

See more: glc-i-construction-functor p.11
Convention: the formula in determinants of cohomology is the definition; meant for line bundles on a family of a smooth projective curve; written for any `X` over `k` and any two modules, where nothing is claimed. -/
def weilPairing (L M : (Total f S).Modules) : S.left.Modules :=
  tensorObj
    (tensorObj
      (tensorObj (detCohomology f S (tensorObj L M)) (dual (detCohomology f S L)))
      (dual (detCohomology f S M)))
    (detCohomology f S (structureModule (Total f S)))

/-- The Weil pairing of two isomorphisms of line bundles. -/
def weilPairingMap {L L' M M' : (Total f S).Modules} (e : L ≅ L') (e' : M ≅ M') :
    weilPairing L M ⟶ weilPairing L' M' :=
  tensorMap
    (tensorMap
      (tensorMap (detCohomologyMap (tensorMapIso e e')) (dualMap (detCohomologyMap e.symm)))
      (dualMap (detCohomologyMap e'.symm)))
    (𝟙 _)

end AlgebraicGeometry
