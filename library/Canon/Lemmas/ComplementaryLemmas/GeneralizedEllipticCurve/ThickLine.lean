import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.ThickOrigin
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture

/-!
# The projective line with two thickened points

Two copies of the affine line with a thickened origin are glued along the multiplicative group, so
that the coordinates are inverse to one another.  The result is a projective line with one tangent
direction added at the origin and one at infinity.

## Main definitions

* `ComplementaryLemmas.thickLine`: the gluing datum; `ComplementaryLemmas.ThickLine.scheme`: the glued scheme.
* `ComplementaryLemmas.ThickLine.scale`: the map that multiplies the coordinate by a unit.

## Main results

* `ComplementaryLemmas.ThickLine.scale_comp`: how these maps compose.
* `ComplementaryLemmas.ThickLine.isPullback_scale`: the construction commutes with base change.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open LaurentPolynomial (T invert)
open FurtherNotions.StableMap WebsterWilliamson
open scoped LaurentPolynomial MonObj

noncomputable section

namespace ComplementaryLemmas

variable (K : Type u) [CommRing K]

/-- The projective line over `R`, with a tangent direction added at the origin and at infinity. -/
def thickLine (R : Type u) [CommRing R] [Algebra K R] : LineGluing K where
  A _ := ThickOrigin R
  L := R[T;T⁻¹]
  res i := ThickOrigin.restrict (![1, -1] i)
  coord _ := ThickOrigin.coord R
  isLocalization
    | 0 => ThickOrigin.isLocalization_restrict_one
    | 1 => ThickOrigin.isLocalization_restrict_neg_one
  mul_eq_one := by
    rw [ThickOrigin.restrict_coord, ThickOrigin.restrict_coord, ← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero

namespace ThickLine

variable {K} {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] [Algebra K R] [Algebra K S]
  [Algebra K U]

/-- The map of charts that covers `φ` and multiplies the coordinate by `w`. -/
def chartScale (φ : R →ₐ[K] S) (w : Sˣ) : ThickOrigin R →ₐ[K] ThickOrigin S :=
  ThickOrigin.lift ((ThickOrigin.const S K).comp φ)
    (ThickOrigin.const S K w * ThickOrigin.coord S) (ThickOrigin.eps S) (by
      rw [mul_assoc, ThickOrigin.coord_mul_eps, mul_zero]) (ThickOrigin.eps_sq S)

/-- The composite of two such maps. -/
theorem chartScale_comp (φ : R →ₐ[K] S) (w : Sˣ) (ψ : S →ₐ[K] U) (v : Uˣ) :
    (chartScale ψ v).comp (chartScale φ w) =
      chartScale (ψ.comp φ) (v * Units.map (ψ : S →* U) w) := by
  refine ThickOrigin.algHom_ext (AlgHom.ext fun r => ?_) ?_ ?_
  · simp [chartScale]
  · simp [chartScale]
    ring
  · simp [chartScale]

/-- The map of the overlaps that covers `φ` and multiplies the coordinate by `w`. -/
def overlapScale (φ : R →ₐ[K] S) (w : Sˣ) : R[T;T⁻¹] →ₐ[K] S[T;T⁻¹] :=
  laurentLift ((IsScalarTower.toAlgHom K S S[T;T⁻¹]).comp φ)
    (Units.map (algebraMap S S[T;T⁻¹] : S →* S[T;T⁻¹]) w * laurentUnit S)

/-- The image of a constant. -/
theorem overlapScale_C (φ : R →ₐ[K] S) (w : Sˣ) (r : R) :
    overlapScale φ w (LaurentPolynomial.C r) = LaurentPolynomial.C (φ r) :=
  laurentLift_C _ _ r

/-- The powers of the coordinate of the multiplicative group. -/
theorem val_laurentUnit_zpow (n : ℤ) : ((laurentUnit S ^ n : S[T;T⁻¹]ˣ) : S[T;T⁻¹]) = T n := by
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]
    exact congrArg _ (Units.inv_eq_of_mul_eq_one_right (by
      change T 1 * T (-1) = 1
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]))

/-- The image of a power of the coordinate. -/
theorem overlapScale_T (φ : R →ₐ[K] S) (w : Sˣ) (n : ℤ) :
    overlapScale φ w (T n) = LaurentPolynomial.C ((w ^ n : Sˣ) : S) * T n := by
  refine (LaurentPolynomial.eval₂_T _ _ _).trans ?_
  rw [mul_zpow, Units.val_mul, ← map_zpow, val_laurentUnit_zpow]
  rfl

/-- The maps of the charts agree with the map of the overlaps. -/
theorem res_comp_chartScale (φ : R →ₐ[K] S) (w : Sˣ) (i : Fin 2) :
    ((thickLine K S).res i).comp (chartScale φ (w ^ (![1, -1] i : ℤ))) =
      (overlapScale φ w).comp ((thickLine K R).res i) := by
  refine ThickOrigin.algHom_ext (AlgHom.ext fun r => ?_) ?_ ?_
  · change ThickOrigin.restrict _ (chartScale φ _ (ThickOrigin.const R K r)) =
      overlapScale φ w (ThickOrigin.restrict _ (ThickOrigin.const R K r))
    rw [chartScale, ThickOrigin.lift_const, ThickOrigin.restrict_const, overlapScale_C]
    exact ThickOrigin.restrict_const _ _
  · change ThickOrigin.restrict _ (chartScale φ _ (ThickOrigin.coord R)) =
      overlapScale φ w (ThickOrigin.restrict _ (ThickOrigin.coord R))
    rw [chartScale, ThickOrigin.lift_coord, ThickOrigin.restrict_coord, map_mul,
      ThickOrigin.restrict_const, ThickOrigin.restrict_coord, overlapScale_T]
  · change ThickOrigin.restrict _ (chartScale φ _ (ThickOrigin.eps R)) =
      overlapScale φ w (ThickOrigin.restrict _ (ThickOrigin.eps R))
    rw [chartScale, ThickOrigin.lift_eps, ThickOrigin.restrict_eps, ThickOrigin.restrict_eps,
      map_zero]

variable (K R) in
/-- The glued scheme. -/
def scheme : Scheme.{u} := (thickLine K R).glued

variable (K R) in
/-- The two charts of the thick line. -/
def incl (i : Fin 2) : Spec (.of (ThickOrigin R)) ⟶ scheme K R := (thickLine K R).chart i

/-- A map out of the thick line is determined by its restrictions to the charts. -/
theorem hom_ext {X : Scheme.{u}} {f g : scheme K R ⟶ X} (h : ∀ i, incl K R i ≫ f = incl K R i ≫ g) :
    f = g :=
  (thickLine K R).hom_ext h

variable (K) in
/-- The constants of the two charts agree on the overlap. -/
theorem res_comp_const : ((thickLine K R).res 0).comp (ThickOrigin.const R K) =
    ((thickLine K R).res 1).comp (ThickOrigin.const R K) :=
  AlgHom.ext fun r => (ThickOrigin.restrict_const _ r).trans (ThickOrigin.restrict_const _ r).symm

variable (K R) in
/-- The projection of the thick line over `R` to `Spec R`. -/
def toBase : scheme K R ⟶ Spec (.of R) :=
  (thickLine K R).toSpec (fun _ => ThickOrigin.const R K) (res_comp_const K)

variable (K R) in
/-- The projection on the charts. -/
@[reassoc (attr := simp)]
theorem incl_toBase (i : Fin 2) : incl K R i ≫ toBase K R =
    Spec.map (CommRingCat.ofHom (ThickOrigin.const R K).toRingHom) :=
  (thickLine K R).chart_toSpec (fun _ => ThickOrigin.const R K) (res_comp_const K) i

/-- The map of thick lines that covers `φ` and multiplies the coordinate by `w`. -/
def scale (φ : R →ₐ[K] S) (w : Sˣ) : scheme K S ⟶ scheme K R :=
  LineGluing.chartMap (D := thickLine K R) (D' := thickLine K S)
    (fun i => chartScale φ (w ^ (![1, -1] i : ℤ))) (overlapScale φ w) (res_comp_chartScale φ w)

/-- The map of thick lines on the charts. -/
@[reassoc (attr := simp)]
theorem incl_scale (φ : R →ₐ[K] S) (w : Sˣ) (i : Fin 2) : incl K S i ≫ scale φ w =
    Spec.map (CommRingCat.ofHom (chartScale φ (w ^ (![1, -1] i : ℤ))).toRingHom) ≫ incl K R i :=
  LineGluing.chart_chartMap (D := thickLine K R) (D' := thickLine K S)
    (fun i => chartScale φ (w ^ (![1, -1] i : ℤ))) (overlapScale φ w) (res_comp_chartScale φ w) i

/-- The map of spectra of a composite. -/
@[reassoc]
theorem specMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra K A]
    [Algebra K B] [Algebra K C] (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) :=
  (Spec.map_comp _ _).symm

/-- The map of thick lines covers the map of the bases. -/
@[reassoc]
theorem scale_toBase (φ : R →ₐ[K] S) (w : Sˣ) : scale φ w ≫ toBase K R =
    toBase K S ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  hom_ext fun i => by
    rw [incl_scale_assoc, incl_toBase, incl_toBase_assoc, specMap_comp, specMap_comp]
    refine congrArg (fun f : R →ₐ[K] ThickOrigin S => Spec.map (CommRingCat.ofHom f.toRingHom))
      (AlgHom.ext fun r => ?_)
    simp [chartScale]

/-- The composite of two maps of thick lines. -/
@[reassoc]
theorem scale_comp (φ : R →ₐ[K] S) (w : Sˣ) (ψ : S →ₐ[K] U) (v : Uˣ) :
    scale ψ v ≫ scale φ w = scale (ψ.comp φ) (v * Units.map (ψ : S →* U) w) :=
  hom_ext fun i => by
    rw [incl_scale_assoc, incl_scale, incl_scale, specMap_comp_assoc, chartScale_comp, mul_zpow,
      map_zpow]

/-- Multiplication by one is the identity. -/
theorem scale_id : scale (AlgHom.id K R) 1 = 𝟙 _ :=
  hom_ext fun i => by
    have h : chartScale (AlgHom.id K R) 1 = AlgHom.id K _ :=
      ThickOrigin.algHom_ext (AlgHom.ext fun r => by simp [chartScale]) (by simp [chartScale])
        (by simp [chartScale])
    rw [incl_scale, one_zpow, h, Category.comp_id]
    exact (congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)

/-- The image of a constant. -/
theorem chartScale_const (φ : R →ₐ[K] S) (w : Sˣ) (r : R) :
    chartScale φ w (ThickOrigin.const R K r) = ThickOrigin.const S K (φ r) :=
  ThickOrigin.lift_const _ _ _ _ _ r

/-- The image of the coordinate, for the unit one. -/
theorem chartScale_one_coord (φ : R →ₐ[K] S) :
    chartScale φ 1 (ThickOrigin.coord R) = ThickOrigin.coord S :=
  (ThickOrigin.lift_coord _ _ _ _ _).trans (by simp)

/-- The image of the nilpotent function. -/
theorem chartScale_eps (φ : R →ₐ[K] S) (w : Sˣ) :
    chartScale φ w (ThickOrigin.eps R) = ThickOrigin.eps S :=
  ThickOrigin.lift_eps _ _ _ _ _

/-- A map out of the thick origin over `S` is given by a map out of `S` and one out of the thick
origin over `R`. -/
theorem existsUnique_comp_chartScale (φ : R →ₐ[K] S) {B : Type u} [CommRing B]
    (f : ThickOrigin R →+* B) (g : S →+* B) (h : ∀ r, f (ThickOrigin.const R K r) = g (φ r)) :
    ∃! d : ThickOrigin S →+* B, (∀ x, d (chartScale φ 1 x) = f x) ∧
      ∀ x, d (ThickOrigin.const S K x) = g x := by
  let := g.toAlgebra
  have hab : f (ThickOrigin.coord R) * f (ThickOrigin.eps R) = 0 := by
    rw [← map_mul, ThickOrigin.coord_mul_eps, map_zero]
  have hb : f (ThickOrigin.eps R) ^ 2 = 0 := by
    rw [← map_pow, ThickOrigin.eps_sq, map_zero]
  let d := ThickOrigin.lift (K := S) (Algebra.ofId S B) _ _ hab hb
  have hd (x) : d (ThickOrigin.const S K x) = g x :=
    ThickOrigin.lift_const (Algebra.ofId S B) _ _ hab hb x
  refine ⟨d.toRingHom, ⟨fun x => ?_, hd⟩, fun e he => ThickOrigin.ringHom_ext (fun x => ?_) ?_ ?_⟩
  · refine DFunLike.congr_fun (ThickOrigin.ringHom_ext
      (g := d.toRingHom.comp (chartScale φ 1).toRingHom) (h := f) (fun r => ?_) ?_ ?_) x
    · exact (congrArg d (chartScale_const φ 1 r)).trans ((hd _).trans (h r).symm)
    · exact (congrArg d (chartScale_one_coord φ)).trans (ThickOrigin.lift_coord _ _ _ hab hb)
    · exact (congrArg d (chartScale_eps φ 1)).trans (ThickOrigin.lift_eps _ _ _ hab hb)
  · exact (he.2 x).trans (hd x).symm
  · rw [← chartScale_one_coord φ, he.1]
    exact ((congrArg d (chartScale_one_coord φ)).trans
      (ThickOrigin.lift_coord _ _ _ hab hb)).symm
  · rw [← chartScale_eps φ 1, he.1]
    exact ((congrArg d (chartScale_eps φ 1)).trans (ThickOrigin.lift_eps _ _ _ hab hb)).symm

/-- The ring of functions on the thick origin over `S` is the base change of the one over `R`. -/
theorem isPushout_chartScale (φ : R →ₐ[K] S) :
    IsPushout (CommRingCat.ofHom (ThickOrigin.const R K).toRingHom)
      (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom (chartScale φ 1).toRingHom)
      (CommRingCat.ofHom (ThickOrigin.const S K).toRingHom) := by
  have h (s : Limits.PushoutCocone (CommRingCat.ofHom (ThickOrigin.const R K).toRingHom)
      (CommRingCat.ofHom φ.toRingHom)) := existsUnique_comp_chartScale φ s.inl.hom s.inr.hom
    fun r => congrArg (fun m => m.hom r) s.condition
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext (chartScale_const φ 1))⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom (h s).choose)
    (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · exact CommRingCat.hom_ext (RingHom.ext (h s).choose_spec.1.1)
  · exact CommRingCat.hom_ext (RingHom.ext (h s).choose_spec.1.2)
  · exact CommRingCat.hom_ext ((h s).choose_spec.2 _
      ⟨fun x => congrArg (fun m => m.hom x) h₁, fun x => congrArg (fun m => m.hom x) h₂⟩)

/-- The thick line over `S` is the base change of the one over `R`. -/
theorem isPullback_scale (φ : R →ₐ[K] S) :
    IsPullback (scale φ 1) (toBase K S) (toBase K R)
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  have h (i : Fin 2) : (1 : Sˣ) ^ (![1, -1] i : ℤ) = 1 := one_zpow _
  exact LineGluing.isPullback_chartMap_toSpec (D := thickLine K R) (D' := thickLine K S)
    (fun i => chartScale φ (1 ^ (![1, -1] i : ℤ))) (overlapScale φ 1) (res_comp_chartScale φ 1)
    (fun i => (h i).symm ▸ chartScale_one_coord φ) (s := φ)
    (g := fun _ => ThickOrigin.const R K) (res_comp_const K)
    (g' := fun _ => ThickOrigin.const S K) (res_comp_const K)
    fun i => (h i).symm ▸ isPushout_chartScale φ

end ThickLine

end ComplementaryLemmas
