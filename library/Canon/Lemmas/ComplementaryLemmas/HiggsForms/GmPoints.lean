import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The points of the multiplicative group

The points of the multiplicative group over a scheme are the invertible functions, with their
product.

## Main definitions

* `ComplementaryLemmas.HiggsForms.gmOver p`: the multiplicative group over a scheme `X` over `Spec k`.
* `ComplementaryLemmas.HiggsForms.unitOf`: the invertible function of a point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct LaurentPolynomial

namespace ComplementaryLemmas.HiggsForms

variable {k : Type u}

theorem appTop_of_eq {Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    {g : Y ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of S)} {φ : R →+* S}
    (h : g = q ≫ Spec.map (CommRingCat.ofHom φ)) (r : R) :
    g.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      q.appTop ((Scheme.ΓSpecIso (.of S)).inv (φ r)) := by
  subst h
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg q.appTop (congrArg (fun t => t.hom r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

theorem hom_spec_ext {Y : Scheme.{u}} {R : Type u} [CommRing R] {f g : Y ⟶ Spec (.of R)}
    (h : ∀ r, f.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      g.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) : f = g := by
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso (.of R)).inv]
  ext r
  exact h r

variable (k) [CommRing k]

/-- The multiplicative group over `Spec k`. -/
abbrev gm : Over (Spec (.of k)) := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The coordinate of the multiplicative group. -/
def coord : Γ((gm k).left, ⊤) := (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (LaurentPolynomial.T 1)

variable {k}

/-- The inverse image of the coordinate under the multiplication of `𝔾_m` is the product of its
inverse images under the projections. -/
theorem appTop_mul_left : μ[gm k].left.appTop (coord k) =
    (fst (gm k) (gm k)).left.appTop (coord k) * (snd (gm k) (gm k)).left.appTop (coord k) := by
  refine (appTop_of_eq mul_spec_asOver_spec_left _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·)
    (appTop_of_eq (pullbackSpecIso_hom_fst k k[T;T⁻¹] k[T;T⁻¹]).symm _)
    (appTop_of_eq (pullbackSpecIso_hom_snd k k[T;T⁻¹] k[T;T⁻¹]).symm _)).symm
  let ψ : k[T;T⁻¹] ⊗[k] k[T;T⁻¹] →+* Γ((gm k ⊗ gm k).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of (k[T;T⁻¹] ⊗[k] k[T;T⁻¹]))).inv ≫
      (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom.appTop).hom
  have h : Coalgebra.comul (R := k) (LaurentPolynomial.T 1 : k[T;T⁻¹]) =
      (LaurentPolynomial.T 1 ⊗ₜ[k] 1) * (1 ⊗ₜ[k] LaurentPolynomial.T 1) := by
    rw [LaurentPolynomial.comul_T, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact (congrArg ψ h).trans (map_mul ψ _ _)

theorem appTop_mul {T : Over (Spec (.of k))} (f g : T ⟶ gm k) :
    (f * g).left.appTop (coord k) = f.left.appTop (coord k) * g.left.appTop (coord k) := by
  rw [Hom.mul_def, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_mul_left,
    map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left, lift_fst, lift_snd]

/-- The coordinate of the multiplicative group is invertible. -/
theorem isUnit_coord : IsUnit (coord k) :=
  (LaurentPolynomial.isUnit_T 1).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom

theorem laurent_ringHom_ext {R : Type u} [CommRing R] {φ ψ : k[T;T⁻¹] →+* R}
    (h : ∀ r, φ (algebraMap k k[T;T⁻¹] r) = ψ (algebraMap k k[T;T⁻¹] r))
    (hT : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1)) : φ = ψ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    (Polynomial.ringHom_ext (fun r => ?_) ?_)
  · simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using h r
  · simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using hT

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- The group structure of the inverse image of the multiplicative group. -/
@[instance_reducible]
def pullbackGrpObj : GrpObj ((Over.pullback p).obj (gm k)) :=
  ((Over.pullback p).mapGrp.obj ⟨gm k⟩).grp

/-- The multiplicative group over `X`. -/
def gmOver : Over X := (Over.pullback p).obj (gm k)

instance : GrpObj (gmOver p) := pullbackGrpObj p

instance flat_gmOver : Flat (gmOver p).hom := by
  have : Flat (gm k).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact inferInstanceAs (Flat (pullback.snd (gm k).hom p))

instance locallyOfFinitePresentation_gmOver : LocallyOfFinitePresentation (gmOver p).hom := by
  have : LocallyOfFinitePresentation (gm k).hom := by
    change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    rw [LocallyOfFinitePresentation.SpecMap_iff]
    have := IsLocalization.Away.finitePresentation (S := k[T;T⁻¹]) (Polynomial.X : Polynomial k)
    have : IsScalarTower k (Polynomial k) k[T;T⁻¹] :=
      .of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.trans k (Polynomial k) k[T;T⁻¹])
  exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (gm k).hom p))

variable {p} {T : Over X}

/-- The point of `𝔾_m` under a point of `𝔾_m × X`. -/
def toGm (f : T ⟶ (Over.pullback p).obj (gm k)) : Over.mk (T.hom ≫ p) ⟶ gm k :=
  Over.homMk (f.left ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Over.w f, Category.assoc]
    rfl)

attribute [local instance] pullbackGrpObj in
theorem toGm_mul (f g : T ⟶ (Over.pullback p).obj (gm k)) : toGm (f * g) = toGm f * toGm g := by
  ext1
  have h : (lift f g).left ≫ (Functor.LaxMonoidal.μ (Over.pullback p) (gm k) (gm k)).left ≫
      pullback.fst _ _ = (lift (toGm f) (toGm g)).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst]
      exact (pullback.lift_fst_assoc _ _ (f.w.trans g.w.symm) _).trans
        (pullback.lift_fst _ _ ((toGm f).w.trans (toGm g).w.symm)).symm
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd]
      exact (pullback.lift_snd_assoc _ _ (f.w.trans g.w.symm) _).trans
        (pullback.lift_snd _ _ ((toGm f).w.trans (toGm g).w.symm)).symm
  rw [Hom.mul_def, Hom.mul_def, Over.comp_left, ← h]
  change ((lift f g).left ≫ (Functor.LaxMonoidal.μ (Over.pullback p) (gm k) (gm k)).left ≫
    pullback.lift _ _ _) ≫ pullback.fst _ _ = _
  simp only [Category.assoc]
  congr 2
  exact pullback.lift_fst _ _ _

theorem toGm_injective {f g : T ⟶ (Over.pullback p).obj (gm k)}
    (h : (toGm f).left.appTop (coord k) = (toGm g).left.appTop (coord k)) : f = g := by
  ext1
  apply pullback.hom_ext
  · refine hom_spec_ext (R := k[T;T⁻¹]) fun r => ?_
    refine congrArg (fun φ : k[T;T⁻¹] →+* Γ(T.left, ⊤) => φ r) (laurent_ringHom_ext
      (φ := ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv ≫ (toGm f).left.appTop).hom)
      (ψ := ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv ≫ (toGm g).left.appTop).hom) (fun r => ?_) h)
    exact (appTop_of_eq (Over.w (toGm f)).symm r).symm.trans (appTop_of_eq (Over.w (toGm g)).symm r)
  · exact (Over.w f).trans (Over.w g).symm

theorem exists_toGm_eq {u : Γ(T.left, ⊤)} (hu : IsUnit u) :
    ∃ f : T ⟶ (Over.pullback p).obj (gm k), (toGm f).left.appTop (coord k) = u := by
  let φ : k[T;T⁻¹] →+* Γ(T.left, ⊤) := LaurentPolynomial.eval₂
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (T.hom ≫ p).appTop).hom hu.unit
  let g : T.left ⟶ (gm k).left := T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)
  have hg (r : k[T;T⁻¹]) : g.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv r) = φ r := by
    refine (appTop_of_eq (q := T.left.toSpecΓ) (S := Γ(T.left, ⊤)) rfl r).trans ?_
    rw [Scheme.toSpecΓ_appTop]
    exact congrArg (fun f => f.hom (φ r)) (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv_hom_id
  have hw : g ≫ (gm k).hom = T.hom ≫ p := by
    refine hom_spec_ext (R := k) fun r => ?_
    refine (appTop_of_eq (φ := algebraMap k k[T;T⁻¹]) rfl r).trans ((hg _).trans ?_)
    exact LaurentPolynomial.eval₂_C _ _ r
  refine ⟨Over.homMk (pullback.lift g T.hom hw) (pullback.lift_snd _ _ _), ?_⟩
  have h : pullback.lift g T.hom hw ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  refine (congrArg (fun f => f.appTop (coord k)) h).trans ((hg _).trans ?_)
  exact (LaurentPolynomial.eval₂_T _ _ 1).trans (by rw [zpow_one, IsUnit.unit_spec])

/-- The invertible function of a point of the multiplicative group. -/
def unitOf (f : T ⟶ gmOver p) : Γ(T.left, ⊤) :=
  (toGm f).left.appTop (coord k)

theorem isUnit_unitOf (f : T ⟶ gmOver p) : IsUnit (unitOf f) :=
  isUnit_coord.map (toGm f).left.appTop.hom

theorem unitOf_mul (f g : T ⟶ gmOver p) : unitOf (f * g) = unitOf f * unitOf g :=
  (congrArg (fun f => f.left.appTop (coord k)) (toGm_mul f g)).trans (appTop_mul _ _)

variable (T) in
theorem unitOf_one : unitOf (1 : T ⟶ gmOver p) = 1 := by
  refine (isUnit_unitOf (1 : T ⟶ gmOver p)).mul_left_cancel ?_
  rw [← unitOf_mul, mul_one, mul_one]

theorem unitOf_comp {T' : Over X} (h : T' ⟶ T) (f : T ⟶ gmOver p) :
    unitOf (h ≫ f) = h.left.appTop (unitOf f) := by
  rw [unitOf, unitOf, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  congr 2

theorem unitOf_injective : Function.Injective (unitOf (p := p) (T := T)) := fun _ _ =>
  toGm_injective

theorem exists_unitOf_eq {u : Γ(T.left, ⊤)} (hu : IsUnit u) : ∃ f : T ⟶ gmOver p, unitOf f = u :=
  exists_toGm_eq hu

theorem gmOver_mul_comm (f g : T ⟶ gmOver p) : f * g = g * f := by
  apply unitOf_injective
  rw [unitOf_mul, unitOf_mul, mul_comm]

end ComplementaryLemmas.HiggsForms
