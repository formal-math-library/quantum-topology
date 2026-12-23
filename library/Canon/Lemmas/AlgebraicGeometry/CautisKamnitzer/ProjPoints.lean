/-
Points of projective space given by homogeneous coordinates.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Points of `ℙ^m` from homogeneous coordinates

A tuple over a `ℂ`-algebra with a unit entry gives a point of projective space; proportional
tuples give the same point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

theorem MvPolynomial.IsHomogeneous.aeval_mul_left {σ R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {g : MvPolynomial σ R} {k : ℕ} (hg : g.IsHomogeneous k) (u : A) (c : σ → A) :
    MvPolynomial.aeval (fun i => u * c i) g = u ^ k * MvPolynomial.aeval c g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support hg hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

namespace CautisKamnitzer

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {m : ℕ}

/-- The standard grading of the homogeneous coordinate ring of `ℙ^m`. -/
abbrev projGrading (m : ℕ) : ℕ → Submodule ℂ (MvPolynomial (Fin (m + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ

theorem X_mem_grading (a : Fin (m + 1)) : (X a : MvPolynomial (Fin (m + 1)) ℂ) ∈ projGrading m 1 :=
  isHomogeneous_X ℂ a

/-- The value of a homogeneous fraction at a tuple. -/
def pointHom (c : Fin (m + 1) → A) (f : MvPolynomial (Fin (m + 1)) ℂ)
    (hu : IsUnit (aeval c f)) : Away (projGrading m) f →+* A :=
  (IsLocalization.Away.lift f (g := (aeval c).toRingHom) hu).comp
    (algebraMap (Away (projGrading m) f) (Localization.Away f))

theorem pointHom_mk (c : Fin (m + 1) → A) {f : MvPolynomial (Fin (m + 1)) ℂ} {d : ℕ}
    (hf : f ∈ projGrading m d) (hu : IsUnit (aeval c f)) (k : ℕ) (g : MvPolynomial (Fin (m + 1)) ℂ)
    (hg : g ∈ projGrading m (k • d)) :
    pointHom c f hu (Away.mk (projGrading m) hf k g hg) * aeval c f ^ k = aeval c g := by
  rw [pointHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  have h : Localization.mk g (⟨f ^ k, k, rfl⟩ : Submonoid.powers f) *
      algebraMap _ (Localization.Away f) (f ^ k) = algebraMap _ _ g := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ g (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
  have := congrArg (IsLocalization.Away.lift f (g := (aeval c).toRingHom) hu) h
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  simpa using this

theorem eq_pointHom (c : Fin (m + 1) → A) {f : MvPolynomial (Fin (m + 1)) ℂ} {d : ℕ}
    (hf : f ∈ projGrading m d) (hu : IsUnit (aeval c f)) {ψ : Away (projGrading m) f →+* A}
    (h : ∀ k g hg, ψ (Away.mk (projGrading m) hf k g hg) * aeval c f ^ k = aeval c g) :
    ψ = pointHom c f hu := by
  refine RingHom.ext fun x => ?_
  obtain ⟨k, g, hg, rfl⟩ := Away.mk_surjective (projGrading m) hf x
  exact (hu.pow k).mul_right_cancel ((h k g hg).trans (pointHom_mk c hf hu k g hg).symm)

theorem pointHom_mul_left (c : Fin (m + 1) → A) {f : MvPolynomial (Fin (m + 1)) ℂ} {d : ℕ}
    (hf : f ∈ projGrading m d) (hu : IsUnit (aeval c f)) {u : A} (hu' : IsUnit u)
    (huc : IsUnit (aeval (fun i => u * c i) f)) :
    pointHom (fun i => u * c i) f huc = pointHom c f hu := by
  refine eq_pointHom c hf hu fun k g hg => ?_
  have h := pointHom_mk (fun i => u * c i) hf huc k g hg
  rw [IsHomogeneous.aeval_mul_left hf, IsHomogeneous.aeval_mul_left hg, mul_pow, ← pow_mul,
    smul_eq_mul, mul_comm k d] at h
  exact (hu'.pow (d * k)).mul_left_cancel (by rw [← mul_left_comm]; exact h)

theorem comp_pointHom (φ : A →ₐ[ℂ] B) (c : Fin (m + 1) → A)
    {f : MvPolynomial (Fin (m + 1)) ℂ} {d : ℕ} (hf : f ∈ projGrading m d) (hu : IsUnit (aeval c f))
    (hu' : IsUnit (aeval (φ ∘ c) f)) :
    φ.toRingHom.comp (pointHom c f hu) = pointHom (φ ∘ c) f hu' := by
  refine eq_pointHom _ hf hu' fun k g hg => ?_
  have h := congrArg φ (pointHom_mk c hf hu k g hg)
  have e (p : MvPolynomial (Fin (m + 1)) ℂ) : aeval (φ ∘ c) p = φ (aeval c p) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [map_mul, map_pow] at h
  rw [e, e]
  exact h

theorem pointHom_awayMap (c : Fin (m + 1) → A) {f g x : MvPolynomial (Fin (m + 1)) ℂ} {d d' : ℕ}
    (hf : f ∈ projGrading m d) (hg : g ∈ projGrading m d') (hx : x = f * g)
      (hu : IsUnit (aeval c x))
    (hu' : IsUnit (aeval c f)) :
    (pointHom c x hu).comp (awayMap (projGrading m) hg hx) = pointHom c f hu' := by
  refine eq_pointHom c hf hu' fun k p hp => ?_
  rw [RingHom.comp_apply, awayMap_mk]
  have hug : IsUnit (aeval c g) := by
    rw [hx, map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  refine (hug.pow k).mul_right_cancel ?_
  have h := pointHom_mk c (hx ▸ SetLike.mul_mem_graded hf hg) hu k (p * g ^ k)
    (by rw [smul_add]; exact SetLike.mul_mem_graded hp (SetLike.pow_mem_graded k hg))
  rw [map_mul, map_pow, show aeval c x = aeval c f * aeval c g by rw [hx, map_mul], mul_pow,
    ← mul_assoc] at h
  exact h

theorem pointHom_algebraMap (c : Fin (m + 1) → A) (f : MvPolynomial (Fin (m + 1)) ℂ)
    (hu : IsUnit (aeval c f)) (r : ℂ) :
    pointHom c f hu (fromZeroRingHom (projGrading m) _ (algebraMap ℂ ((projGrading m) 0) r)) =
      algebraMap ℂ A r := by
  rw [pointHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (projGrading m) (Submonoid.powers f)
    (algebraMap ℂ ((projGrading m) 0) r)).val =
      algebraMap _ (Localization.Away f) (C r : MvPolynomial (Fin (m + 1)) ℂ) := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.Away.lift_eq]
  exact aeval_C c r

/-- The point with homogeneous coordinates `c`, the entry at `a` being a unit. -/
def toProj (c : Fin (m + 1) → A) (a : Fin (m + 1)) (ha : IsUnit (c a)) :
    Spec (.of A) ⟶ Proj (projGrading m) :=
  Spec.map (CommRingCat.ofHom (pointHom c (X a) (by rwa [aeval_X]))) ≫
    Proj.awayι (projGrading m) (X a) (X_mem_grading a) Nat.one_pos

theorem toProj_eq (c : Fin (m + 1) → A) (a b : Fin (m + 1)) (ha : IsUnit (c a))
    (hb : IsUnit (c b)) : toProj c a ha = toProj c b hb := by
  have hu : IsUnit (aeval c (X a * X b : MvPolynomial (Fin (m + 1)) ℂ)) := by
    rw [map_mul, aeval_X, aeval_X]
    exact ha.mul hb
  rw [toProj, toProj,
    ← pointHom_awayMap c (X_mem_grading a) (X_mem_grading b) rfl hu,
    ← pointHom_awayMap c (X_mem_grading b) (X_mem_grading a) (mul_comm _ _) hu,
    CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

theorem toProj_mul_left (c : Fin (m + 1) → A) (a : Fin (m + 1)) (ha : IsUnit (c a)) {u : A}
    (hu : IsUnit u) : toProj (fun i => u * c i) a (hu.mul ha) = toProj c a ha := by
  rw [toProj, toProj, pointHom_mul_left c (X_mem_grading a) (by rwa [aeval_X]) hu]

theorem toProj_congr {c c' : Fin (m + 1) → A} (h : c = c') (a : Fin (m + 1))
    (ha : IsUnit (c a)) : toProj c a ha = toProj c' a (h ▸ ha) := by
  subst h
  rfl

theorem specMap_toProj (φ : A →ₐ[ℂ] B) (c : Fin (m + 1) → A) (a : Fin (m + 1))
    (ha : IsUnit (c a)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ toProj c a ha =
      toProj (φ ∘ c) a (ha.map φ) := by
  rw [toProj, toProj, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    comp_pointHom φ c (X_mem_grading a) _ (by rw [aeval_X]; exact ha.map φ)]

theorem toProj_over (c : Fin (m + 1) → A) (a : Fin (m + 1)) (ha : IsUnit (c a)) :
    toProj c a ha ≫ (complexProjectiveSpace m).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
  simp only [toProj, complexProjectiveSpace, Over.mk_hom, Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact pointHom_algebraMap c (X a : MvPolynomial (Fin (m + 1)) ℂ) (by rwa [aeval_X]) r

/-- The points lying over `D₊(X b)` are those whose coordinate at `b` is a unit. -/
theorem toProj_preimage (c : Fin (m + 1) → A) (a b : Fin (m + 1)) (ha : IsUnit (c a)) :
    toProj c a ha ⁻¹ᵁ Proj.basicOpen (projGrading m) (X b) = PrimeSpectrum.basicOpen (c b) := by
  have hu : IsUnit (aeval c (X a : MvPolynomial (Fin (m + 1)) ℂ)) := by rwa [aeval_X]
  have h := pointHom_mk c (X_mem_grading a) hu 1 (X b ^ 1)
    (by simpa using X_mem_grading b)
  simp only [map_pow, aeval_X, pow_one (c a), pow_one (c b)] at h
  rw [toProj, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (projGrading m) (X_mem_grading a) Nat.one_pos (X_mem_grading b)
      Nat.one_pos]
  refine TopologicalSpace.Opens.ext (Set.ext fun p => ?_)
  change pointHom c (X a) hu (Away.mk (projGrading m) (X_mem_grading a) 1 (X b ^ 1) _) ∉ p.asIdeal ↔
    c b ∉ p.asIdeal
  rw [← h, p.2.mul_mem_iff_mem_or_mem]
  exact ⟨fun hp => not_or.2 ⟨hp, fun hc => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ha)⟩,
    fun hp => (not_or.1 hp).1⟩

end CautisKamnitzer
