import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Canon.AlgebraicGeometry.Spectral.EllipticCurve
import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Basic
import Canon.AlgebraicGeometry.Spectral.MonoidAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# Toric varieties and the Tate curve over ring spectra

A fan in a lattice has a toric variety over each commutative ring spectrum `R`, glued from the
derived schemes `Spec R[σ∨]` of the monoid algebras of the dual cones. The Tate curve over `R⟦q⟧`
comes from the toric variety of an infinite fan in `ℤ × ℤ`: its formal completion along `q = 0` is
the quotient of the formal completion of this toric variety by a shear `τ`.

## Main definitions

* `AlgebraicGeometry.Spectral.ToricVariety`: toric varieties over ring spectra.
* `AlgebraicGeometry.Spectral.TateStacksOver`: the affine pieces of the Tate curve.
* `AlgebraicGeometry.Spectral.TateCurve`: the Tate curve.
-/

universe u

open CategoryTheory Limits Opposite Simplicial TopologicalSpace

noncomputable section

namespace PointedCone

variable {Λ : Type} [AddCommGroup Λ]

/-- The dual cone `σ∨ = {u ∈ Λ∨ | u(v) ≥ 0 for all v ∈ σ}` in `Λ∨ = Hom(Λ, ℤ)`.
See more: Lurie, A survey of elliptic cohomology, p. 32, prose (§4.2).
Catalogue: ht-con-toric-variety. -/
def latticeDual (σ : PointedCone ℤ Λ) : PointedCone ℤ (Module.Dual ℤ Λ) :=
  PointedCone.dual (LinearMap.id (R := ℤ) (M := Module.Dual ℤ Λ)).flip σ

/-- A rational polyhedral fan in a lattice `Λ`, by lattice points: a set of finitely generated,
saturated, salient cones, closed under faces, any two meeting in a face of each.
See more: Lurie, A survey of elliptic cohomology, p. 32, prose (§4.2).
Catalogue: ht-con-toric-variety. -/
structure RationalPolyhedralFan (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] where
  /-- The cones. -/
  cones : Set (PointedCone ℤ Λ)
  fg : ∀ σ ∈ cones, σ.FG
  saturated : ∀ σ ∈ cones, ∀ (n : ℕ) (v : Λ), n ≠ 0 → n • v ∈ σ → v ∈ σ
  salient : ∀ σ ∈ cones, ∀ v ∈ σ, -v ∈ σ → v = 0
  face_mem : ∀ σ ∈ cones, ∀ τ : PointedCone ℤ Λ, τ.IsFaceOf σ → τ ∈ cones
  inf_isFaceOf : ∀ σ ∈ cones, ∀ τ ∈ cones, (σ ⊓ τ).IsFaceOf σ

/-- The monoids `σ∨` for the cones `σ` of a set, written multiplicatively. For `σ ⊆ τ` there is the
inclusion `τ∨ ⊆ σ∨`. -/
def dualMonoids (S : Set (PointedCone ℤ Λ)) : Sᵒᵖ ⥤ CommMonCat.{0} where
  obj σ := CommMonCat.of (Multiplicative (latticeDual σ.unop.1))
  map {σ τ} h := CommMonCat.ofHom (AddMonoidHom.toMultiplicative (Submodule.inclusion
    (show latticeDual σ.unop.1 ≤ latticeDual τ.unop.1 from PointedCone.dual_anti
      (show (τ.unop.1 : Set Λ) ⊆ σ.unop.1 from leOfHom h.unop))).toAddMonoidHom)
  map_id _ := CommMonCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := CommMonCat.hom_ext (MonoidHom.ext fun _ => rfl)

end PointedCone

namespace ComplementaryLemmas.SpectralScheme

open FurtherNotions AlgebraicGeometry

/-- The derived schemes over a commutative ring spectrum `R`: the derived schemes `X` with a map
`R → Γ(X)`. -/
abbrev SchemeOver (R : CommutativeRingSpectrum) : Type 1 :=
  CostructuredArrow functions (op R)

namespace SchemeOver

variable {R : CommutativeRingSpectrum}

/-- The scheme over `π₀R` underlying a derived scheme over `R`. -/
def underlying : SchemeOver R ⥤ Over (Spec (homotopyRing.obj R)) :=
  (CostructuredArrow.proj _ _ ⋙ scheme).toOver _
    (fun X => toSpec.app X.left ≫ (homotopyRing.op ⋙ Scheme.Spec).map X.hom) fun {X _} f =>
      (toSpec.naturality_assoc f.left _).trans (congrArg (toSpec.app X.left ≫ ·)
        (((homotopyRing.op ⋙ Scheme.Spec).map_comp _ _).symm.trans
          (congrArg _ (CostructuredArrow.w f))))

/-- The map from `R` to the ring spectrum `O(W)` of an open set `W`. -/
def toSections (X : SchemeOver R) (W : Opens X.left.space) : R ⟶ X.left.space.presheaf.obj (op W) :=
  X.hom.unop ≫ X.left.space.presheaf.map W.leTop.op

end SchemeOver

end ComplementaryLemmas.SpectralScheme

namespace AlgebraicGeometry.Spectral

open ComplementaryLemmas SpectralScheme SchemeOver PointedCone FurtherNotions

/-- The toric variety `X_F` of a fan `F` over a commutative ring spectrum `R`: a derived scheme over
`R` that is glued from the affine open subschemes `U_σ = Spec R[σ∨]` for the cones `σ` of `F`, with
`U_σ ∩ U_τ = U_{σ ∩ τ}`.

See more: lurie-elliptic-survey p.32 -/
structure ToricVariety (R : CommutativeRingSpectrum) {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (F : RationalPolyhedralFan Λ) where
  /-- The derived scheme `X_F`. -/
  total : SchemeOver R
  /-- The open sets `U_σ`. -/
  chart : F.cones ⥤ Opens total.left.space
  isAffineFor (σ : F.cones) : IsAffineFor total.left.shadow.comparison (chart.obj σ)
  iSup_chart : ⨆ σ, chart.obj σ = ⊤
  chart_inf (ρ σ τ : F.cones) : (ρ : PointedCone ℤ Λ) = ↑σ ⊓ ↑τ →
    chart.obj ρ = chart.obj σ ⊓ chart.obj τ
  /-- The elements of `σ∨` as points of the ring spectrum `O(U_σ)`. -/
  character : dualMonoids F.cones ⟶ chart.op ⋙ total.left.space.presheaf ⋙ strictPoints
  isMonoidAlgebra (σ : F.cones) :
    IsMonoidAlgebra (total.toSections (chart.obj σ)) (character.app (op σ)).hom

/-- The cone `σₙ = {(a, b) | n a ≤ b ≤ (n + 1) a}` of `ℤ × ℤ`.
See more: Lurie, A survey of elliptic cohomology, p. 33, prose (§4.2).
Catalogue: ht-con-tate-curve. -/
def tateCone (n : ℤ) : PointedCone ℤ (ℤ × ℤ) where
  carrier := {v | n * v.1 ≤ v.2 ∧ v.2 ≤ (n + 1) * v.1}
  add_mem' {v w} hv hw := by
    change n * (v.1 + w.1) ≤ v.2 + w.2 ∧ v.2 + w.2 ≤ (n + 1) * (v.1 + w.1)
    constructor <;> nlinarith [hv.1, hv.2, hw.1, hw.2]
  zero_mem' := by
    change n * 0 ≤ 0 ∧ (0 : ℤ) ≤ (n + 1) * 0
    simp only [mul_zero, le_refl, and_self]
  smul_mem' c v hv := by
    obtain ⟨c, hc⟩ := c
    change n * (c * v.1) ≤ c * v.2 ∧ c * v.2 ≤ (n + 1) * (c * v.1)
    constructor <;> nlinarith [hv.1, hv.2]

/-- The Tate fan: the cones `σₙ`, `n ∈ ℤ`, with all their faces.
See more: Lurie, A survey of elliptic cohomology, p. 33, prose (§4.2).
Catalogue: ht-con-tate-curve. -/
def tateCones : Set (PointedCone ℤ (ℤ × ℤ)) :=
  {σ | ∃ n, σ.IsFaceOf (tateCone n)}

end AlgebraicGeometry.Spectral

namespace ComplementaryLemmas

open AlgebraicGeometry.Spectral PointedCone

/-- A cone of the Tate fan. -/
structure TateCone where
  /-- The cone. -/
  cone : PointedCone ℤ (ℤ × ℤ)
  mem : cone ∈ tateCones

namespace TateCone

/-- The power `τⁱ(a, b) = (a, b + i a)` of the automorphism `τ` of `ℤ × ℤ`. -/
def shear (i : ℤ) : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ :=
  (LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ + i • LinearMap.fst ℤ ℤ ℤ)

theorem shear_zero (v : ℤ × ℤ) : shear 0 v = v :=
  Prod.ext rfl ((congrArg (v.2 + ·) (zero_mul v.1)).trans (add_zero v.2))

theorem shear_add (i j : ℤ) (v : ℤ × ℤ) : shear (i + j) v = shear j (shear i v) :=
  Prod.ext rfl ((congrArg (v.2 + ·) (add_mul i j v.1)).trans (add_assoc _ _ _).symm)

/-- The maps `σ → σ'` of cones of the Tate fan are the powers `τⁱ` with `τⁱσ ⊆ σ'`. A diagram on
this category is a diagram on the fan with an action of the group `τ^ℤ`, and its colimit is the
quotient by this group of the colimit over the fan. -/
instance : Category TateCone where
  Hom σ σ' := {i : ℤ // ∀ v ∈ σ.cone, shear i v ∈ σ'.cone}
  id _ := ⟨0, fun v hv => (shear_zero v).symm ▸ hv⟩
  comp f g := ⟨f.1 + g.1, fun v hv => (shear_add f.1 g.1 v).symm ▸ g.2 _ (f.2 v hv)⟩
  id_comp f := Subtype.ext (zero_add f.1)
  comp_id f := Subtype.ext (add_zero f.1)
  assoc f g h := Subtype.ext (add_assoc f.1 g.1 h.1)

/-- The monoids `σ∨`, written multiplicatively. A map `τⁱ : σ → σ'` gives the homomorphism
`u ↦ u ∘ τⁱ` from `σ'∨` to `σ∨`. -/
def dual : TateConeᵒᵖ ⥤ CommMonCat.{0} where
  obj σ := CommMonCat.of (Multiplicative (latticeDual σ.unop.cone))
  map f := CommMonCat.ofHom (AddMonoidHom.toMultiplicative
    { toFun u := ⟨u.1.comp (shear f.unop.1), fun v hv => u.2 (f.unop.2 v hv)⟩
      map_zero' := Subtype.ext (LinearMap.zero_comp _)
      map_add' _ _ := Subtype.ext (LinearMap.add_comp _ _ _) })
  map_id _ := CommMonCat.hom_ext (MonoidHom.ext fun u =>
    Subtype.ext (LinearMap.ext fun v => congrArg u.1 (shear_zero v)))
  map_comp f g := CommMonCat.hom_ext (MonoidHom.ext fun u =>
    Subtype.ext (LinearMap.ext fun v => congrArg u.1 (shear_add g.unop.1 f.unop.1 v)))

/-- The element `q` of `σ∨`: the function `(a, b) ↦ a`, which is not negative on the cones of the
Tate fan. -/
def parameter (σ : TateCone) : dual.obj (op σ) :=
  Multiplicative.ofAdd ⟨LinearMap.fst ℤ ℤ ℤ, fun v hv => by
    obtain ⟨n, h⟩ := σ.mem
    have hn := h.le hv
    change 0 ≤ v.1
    have h1 : n * v.1 ≤ v.2 := hn.1
    have h2 : v.2 ≤ (n + 1) * v.1 := hn.2
    linarith⟩

end TateCone

end ComplementaryLemmas

namespace AlgebraicGeometry.Spectral

open ComplementaryLemmas SpectralScheme SchemeOver FurtherNotions

/-- The ring spectrum `R⟦q⟧` over a commutative ring spectrum `R`, and the affine derived schemes
over it from which the Tate curve is glued. The scheme of a cone `σ` of the Tate fan has as
functions the completion of `R[σ∨]` along `q`. Together these schemes are the formal completion
along `q = 0` of the toric variety of the fan, and the powers of `τ` act on them.

See more: lurie-elliptic-survey p.33 -/
structure TateStacksOver (R : CommutativeRingSpectrum) extends PowerSeriesRing R where
  /-- The affine scheme of a cone. -/
  chart : TateCone ⥤ SchemeOver ring
  isAffineFor (σ : TateCone) : IsAffineFor (chart.obj σ).left.shadow.comparison ⊤
  /-- The elements of `σ∨` as points of the ring spectrum of functions. -/
  character : TateCone.dual ⟶ (chart ⋙ CostructuredArrow.proj _ _ ⋙ functions).leftOp ⋙ strictPoints
  character_parameter (σ : TateCone) : (character.app (op σ)).hom σ.parameter =
    (strictPoints.map (chart.obj σ).hom.unop).hom parameter
  isCompletedMonoidAlgebra_chart (σ : TateCone) : IsCompletedMonoidAlgebra
    (ofBase ≫ (chart.obj σ).hom.unop) (character.app (op σ)).hom σ.parameter

/-- The Tate curve `T` over the ring spectrum `R⟦q⟧`: a flat derived scheme, proper over `R⟦q⟧`,
whose formal completion along `q = 0` is the quotient by `τ^ℤ` of the formal completion of the toric
variety of the Tate fan.

See more: lurie-elliptic-survey p.33
Convention: that a formal completion is a quotient is asked of the underlying schemes, which is enough since all schemes are flat modulo the powers of `q`. -/
structure TateCurve {R : CommutativeRingSpectrum} (A : TateStacksOver R) where
  /-- The Tate curve `T`, with the maps from the affine pieces of its formal completion. -/
  cocone : Cocone A.chart
  isFlatMap (W : Opens cocone.pt.left.space) :
    IsAffineFor cocone.pt.left.shadow.comparison W → IsFlatMap (cocone.pt.toSections W)
  isProper : IsProper (underlying.obj cocone.pt).hom
  locallyOfFinitePresentation : LocallyOfFinitePresentation (underlying.obj cocone.pt).hom
  /-- The closed subscheme `qⁿ = 0` of `T` is glued from those of the affine pieces. -/
  nonempty_isColimit (n : ℕ) : Nonempty (IsColimit ((underlying ⋙ MonoidalCategory.tensorRight
    ((FormalAffineScheme.exhaustion ![A.parameterClass]).obj n)).mapCocone cocone))

end AlgebraicGeometry.Spectral
