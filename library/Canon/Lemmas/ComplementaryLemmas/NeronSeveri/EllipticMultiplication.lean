/-
Complex multiplication on the curves `y² = x³ + ax`.
-/
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.EllipticCurve
import Canon.Lemmas.FurtherNotions.AbelianVariety.Properties

/-!
# Complex multiplication by a square root of `-1`

* `ComplementaryLemmas.NeronSeveri.exists_scaling`: a diagonal change of coordinates that preserves the
  equation of a Weierstrass curve is a morphism.
* `ComplementaryLemmas.NeronSeveri.exists_complexMultiplication`: `(x, y) ↦ (-x, iy)` is an endomorphism of
  the curve `y² = x³ + ax`, with square `-1`.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Limits
open FurtherNotions.WeierstrassScheme
open scoped WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

section Scaling

variable {R : Type u} [CommRing R] {W : WeierstrassCurve.Projective R} {c : Fin 3 → R}

/-- A change of coordinates that preserves the equation of a Weierstrass curve is a morphism. -/
theorem exists_scaling (hc : ∀ k, IsUnit (c k))
    (h : ∀ {B : Type u} [CommRing B] [Algebra R B] {P : Fin 3 → B}, (W⁄B).Equation P →
      (W⁄B).Equation fun k => algebraMap R B (c k) * P k) :
    ∃ r : curve W ⟶ curve W, ∀ {B : Type u} [CommRing B] [Algebra R B]
      {p : Spec (.of B) ⟶ scheme W} {P : Fin 3 → B}, HasCoord W p P →
      HasCoord W (p ≫ r.left) fun k => algebraMap R B (c k) * P k := by
  have key (i : Fin 2) : ∃ q, HasCoord W q fun k =>
      algebraMap R (ChartRing W i.succ) (c k) * chartCoord W i.succ k :=
    exists_hasCoord (i := i) (h (equation_chartCoord W _)) (by
      rw [chartCoord_self, _root_.mul_one]
      exact (hc _).map _)
  choose q hq using key
  have hq' : overlapInl W ≫ q 1 = overlapInr W ≫ q 0 := by
    let f := IsScalarTower.toAlgHom R (ChartRing W 2) (OverlapRing W 2 1)
    let g := (transition W 2 1).comp
      (IsScalarTower.toAlgHom R (ChartRing W 1) (OverlapRing W 1 2))
    have e : overlapInr W = Spec.map (CommRingCat.ofHom g.toRingHom) := (Spec.map_comp _ _).symm
    have hg (k : Fin 3) : overlapCoord W 2 1 1 * g (chartCoord W 1 k) = f (chartCoord W 2 k) := by
      refine Eq.trans ?_ (overlapCoord'_mul W 2 1 k)
      rw [← transition_overlapCoord]
      rfl
    have h0 : HasCoord W (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ q 0) (overlapCoord W 2 1 1 •
        g ∘ fun k => algebraMap R (ChartRing W 1) (c k) * chartCoord W 1 k) :=
      ((hq 0).map g).smul (isUnit_overlapCoord W 2 1)
    rw [e]
    refine ((hq 1).map f).unique (Eq.mp (congrArg (HasCoord W _) (funext fun k => ?_)) h0)
    change overlapCoord W 2 1 1 * g (_ * _) =
      f (algebraMap R (ChartRing W 2) (c k) * chartCoord W 2 k)
    rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_left_comm, hg]
  let r : scheme W ⟶ scheme W := pushout.desc (q 1) (q 0) hq'
  have hr (i : Fin 2) : chart W i ≫ r = q i :=
    match i with
    | 0 => pushout.inr_desc _ _ _
    | 1 => pushout.inl_desc _ _ _
  have hr' (i : Fin 2) : chart W i ≫ r ≫ structureMap W = chart W i ≫ structureMap W := by
    rw [← Category.assoc, hr, (hq i).comp_structureMap, chart_structureMap]
  refine ⟨Over.homMk r (pushout.hom_ext (hr' 1) (hr' 0)), fun {B _ _ p P} hp => ?_⟩
  obtain ⟨i, φ, hu, hP, rfl⟩ := hp
  change HasCoord W ((_ ≫ chart W i) ≫ r) _
  rw [Category.assoc, hr]
  rw [show (fun k => algebraMap R B (c k) * P k) = P i.succ • φ ∘ fun k =>
      algebraMap R (ChartRing W i.succ) (c k) * chartCoord W i.succ k from funext fun k => by
    rw [Pi.smul_apply, Function.comp_apply, map_mul, AlgHom.commutes, smul_eq_mul,
      mul_left_comm, hP]]
  exact ((hq i).map φ).smul hu

end Scaling

section Automorphism

variable {K : Type u} [Field K] (R : Type v) [CommRing R]
  (W : WeierstrassCurve.Projective K) [W.IsElliptic]

/-- **Complex multiplication by a root of `-1`**: `(x, y) ↦ (-x, iy)` on `y² = x³ + ax`. -/
theorem exists_complexMultiplication (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (h₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) :
    ∃ α : (ellipticCurve R W).toOver ⟶ (ellipticCurve R W).toOver, IsMonHom α ∧
      α ≫ α = (𝟙 (ellipticCurve R W).toOver)⁻¹ := by
  have hc (k : Fin 3) : IsUnit (![-1, i, 1] k) := by
    fin_cases k
    · exact isUnit_one.neg
    · exact .of_mul_eq_one (M := K) (a := i) (-i) (by linear_combination -hi)
    · exact isUnit_one
  obtain ⟨r, hr⟩ := exists_scaling (W := W) hc fun {B _ _ P} h => by
    have hi' : algebraMap K B i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    rw [equation_algebra_iff, h₁, h₂, h₃, h₆, map_zero] at h ⊢
    simp only [Matrix.cons_val, map_neg, map_one]
    linear_combination -h + P 1 ^ 2 * P 2 * hi'
  have h1 : zeroSection W ≫ r = zeroSection W := by
    ext1
    refine (hr (hasCoord_zeroSection W)).unique ?_
    have := (hasCoord_zeroSection W).smul (hc 1)
    rwa [show (fun k => algebraMap K K (![-1, i, 1] k) * ![0, 1, 0] k) = i • ![0, 1, 0] from
      funext fun k => by fin_cases k <;> simp]
  refine ⟨r, FurtherNotions.AbelianVariety.isMonHom_of_one_comp (A := (ellipticCurve R W).toOver)
    (B := (ellipticCurve R W).toOver) h1, ?_⟩
  have h2 : r ≫ r = neg W := hom_ext_of_toPoint W fun L _ _ t => by
    obtain ⟨P, hP⟩ := exists_hasCoord_left t
    have hi' : algebraMap K L i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hneg : (-toPoint t).point = ⟦(W⁄L).neg P⟧ := by
      rw [WeierstrassCurve.Projective.Point.neg_point, (toPoint_point_eq_iff t P).2 hP,
        WeierstrassCurve.Projective.negMap_eq]
    rw [toPoint_neg]
    ext1
    rw [hneg, toPoint_point_eq_iff]
    have h := hr (hr hP)
    rwa [show (fun k => algebraMap K L (![-1, i, 1] k) * (algebraMap K L (![-1, i, 1] k) * P k)) =
      (W⁄L).neg P from funext fun k => by
        fin_cases k
        · change algebraMap K L (-1) * (algebraMap K L (-1) * P 0) = P 0
          rw [map_neg, map_one]
          ring
        · change algebraMap K L i * (algebraMap K L i * P 1) =
            -P 1 - algebraMap K L W.a₁ * P 0 - algebraMap K L W.a₃ * P 2
          rw [h₁, h₃, map_zero]
          linear_combination P 1 * hi'
        · change algebraMap K L 1 * (algebraMap K L 1 * P 2) = P 2
          rw [map_one, _root_.one_mul, _root_.one_mul], Category.assoc] at h
  exact h2.trans (Category.id_comp _).symm

end Automorphism

end ComplementaryLemmas.NeronSeveri

end
