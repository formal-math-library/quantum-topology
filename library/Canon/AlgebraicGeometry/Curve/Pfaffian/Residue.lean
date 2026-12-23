import Canon.AlgebraicGeometry.Curve.Pfaffian.Clifford
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality

/-!
# The Pfaffian of a family of `ω`-orthogonal bundles

A curve is covered by two affine opens `U₋` and `U₊`. Let `E` be a bundle on the product of the
curve with a scheme `S`, with a form `E ⊗ E → ω`. Over an affine open `V` of `S` the sections of `E`
on `(U₋ ∩ U₊) × V` have the form `(x, y) ↦ Res (x, y)`, and the sections on `U₊ × V` and on `U₋ × V`
are isotropic for it. The Pfaffian of `E` over `V` is that of these data.

## Main definitions

* `ComplementaryLemmas.ResidueCover`: the cover, with the residue.
* `ComplementaryLemmas.ResidueCover.form`: the form on the sections.
* `ComplementaryLemmas.ResidueCover.pfaffian`: the Pfaffian.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.DetCohomology ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A cover of a smooth curve `X` by two affine opens `U₋` and `U₊` with affine intersection, and a
non-zero linear functional on the differentials on `U₋ ∩ U₊` that vanishes on those that extend to
`U₋` or to `U₊`, as the sum of the residues at the points outside `U₋` does on a proper curve. The
cover takes the place of the finite set `S` of points of the source and their formal neighbourhoods.
See more: beilinson-drinfeld-hitchin, 4.2.13, equation (181).
Catalogue: rt-def-pfaffian-line-bundle-2. -/
structure ResidueCover (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] where
  /-- The open `U₋`. -/
  minus : X.Opens
  /-- The open `U₊`. -/
  plus : X.Opens
  isAffineOpen_minus : IsAffineOpen minus
  isAffineOpen_plus : IsAffineOpen plus
  isAffineOpen_inf : IsAffineOpen (minus ⊓ plus)
  sup_eq_top : minus ⊔ plus = ⊤
  /-- The functional on the differentials on `U₋ ∩ U₊`. -/
  residue : Γ(Scheme.canonicalBundle f, minus ⊓ plus) →+ k
  residue_smul (c : k) (w : Γ(Scheme.canonicalBundle f, minus ⊓ plus)) :
    residue (constants f (minus ⊓ plus) c • w) = c * residue w
  residue_minus (w : Γ(Scheme.canonicalBundle f, minus)) :
    residue (Scheme.Modules.res _ inf_le_left w) = 0
  residue_plus (w : Γ(Scheme.canonicalBundle f, plus)) :
    residue (Scheme.Modules.res _ inf_le_right w) = 0
  residue_ne_zero : residue ≠ 0

namespace ResidueCover

variable {f : X ⟶ Spec (.of k)} [IsSmoothProjectiveCurve f] (R : ResidueCover f)
  (S : Over (Spec (.of k))) (V : S.left.affineOpens)

/-- The residue extends in exactly one way to a linear functional on the differentials on
`(U₋ ∩ U₊) × V`. -/
theorem existsUnique_residueOn :
    ∃! r : Γ(fromCurve f S (Scheme.canonicalBundle f), box f S (R.minus ⊓ R.plus) V.1) →ₗ[
      Γ(S.left, V.1)] Γ(S.left, V.1),
      ∀ w, r (pullbackFst _ _ _ w) = constants S.hom V.1 (R.residue w) :=
  have := (Scheme.isVectorBundle_canonicalBundle f).isQuasicoherent
  letI : Module k Γ(Scheme.canonicalBundle f, R.minus ⊓ R.plus) :=
    Module.compHom _ (constants f _)
  (isBaseChangeMap_pullbackSection_fst (Scheme.canonicalBundle f) R.isAffineOpen_inf
    V.2).existsUnique _ ((constants S.hom V.1).toAddMonoidHom.comp R.residue) fun c w =>
      (congrArg (constants S.hom V.1) (R.residue_smul c w)).trans (map_mul _ _ _)

/-- The residue on the relative differentials on `(U₋ ∩ U₊) × V`, with values in the functions on
`V`: the linear extension of the residue.
See more: beilinson-drinfeld-hitchin, 4.2.14, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
def residueOn :
    Γ(fromCurve f S (Scheme.canonicalBundle f), box f S (R.minus ⊓ R.plus) V.1) →ₗ[
      Γ(S.left, V.1)] Γ(S.left, V.1) :=
  (R.existsUnique_residueOn S V).choose

variable {S} {E : (Total f S).Modules}
  (φ : Scheme.Modules.tensorObj E E ⟶ fromCurve f S (Scheme.canonicalBundle f))

/-- The bilinear form `(x, y) ↦ Res φ(x ⊗ y)` on the sections of `E` on `(U₋ ∩ U₊) × V`, for a form
`φ : E ⊗ E → ω`.
See more: beilinson-drinfeld-hitchin, 4.2.14, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
def form : LinearMap.BilinForm Γ(S.left, V.1) Γ(E, box f S (R.minus ⊓ R.plus) V.1) :=
  LinearMap.mk₂ _ (fun x y => R.residueOn S V (φ.app _ (Scheme.Modules.tmul x y)))
    (fun x x' y => by
      rw [Scheme.Modules.tmul, TensorProduct.add_tmul, map_add, map_add, map_add]
      rfl)
    (fun c x y => (congrArg _ ((congrArg _ (Scheme.Modules.smul_tmul_left _ _ _)).trans
      (app_smul_box φ c _))).trans (map_smul _ _ _))
    (fun x y y' => by
      rw [Scheme.Modules.tmul, TensorProduct.tmul_add, map_add, map_add, map_add]
      rfl)
    (fun c x y => (congrArg _ ((congrArg _ (Scheme.Modules.tmul_smul_right _ _ _)).trans
      (app_smul_box φ c _))).trans (map_smul _ _ _))

/-- The Pfaffian `Pf(E)` over `V` of a family `E` of bundles with a form `φ : E ⊗ E → ω`: that of
the sections on `(U₋ ∩ U₊) × V`, with the quadratic form `x ↦ Res φ(x ⊗ x)`, and of the submodules
`L₊` and `L₋` of the sections that extend to `U₊ × V` and to `U₋ × V`.
See more: beilinson-drinfeld-hitchin, 4.2.14, unnumbered.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
def pfaffian : Submodule Γ(S.left, V.1)
    (Module.Dual Γ(S.left, V.1) (CliffordAlgebra (R.form V φ).toQuadraticMap)) :=
  cliffordPfaffian _ (LinearMap.range (resBox (E := E) (V := V.1) inf_le_right))
    (LinearMap.range (resBox (E := E) (V := V.1) inf_le_left))

/-- The product in the Clifford algebra of a list of sections on `(U₋ ∩ U₊) × V`. -/
def product (x : List Γ(E, box f S (R.minus ⊓ R.plus) V.1)) :
    CliffordAlgebra (R.form V φ).toQuadraticMap :=
  (x.map (CliffordAlgebra.ι (R.form V φ).toQuadraticMap)).prod

end ResidueCover

end ComplementaryLemmas

end
