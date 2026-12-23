import Canon.Lemmas.ComplementaryLemmas.Torsor.Space
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The torsor of square roots

The square roots of an invertible element `a` of the base ring are a torsor under the square roots
of one.  It glues, and it is trivial over each algebra in which `a` is a square.  For `-1` over the
real numbers it has no real point.

## Main definitions

* `ComplementaryLemmas.Torsor.unitRoots`: the group of the square roots of one.
* `ComplementaryLemmas.Torsor.squareRoots a`: the functor of the square roots of `a`.

## Main results

* `ComplementaryLemmas.Torsor.existsUnique_smul_squareRoots`: the group acts simply transitively.
* `ComplementaryLemmas.Torsor.isTorsor_squareRoots`, `ComplementaryLemmas.Torsor.gluesPoints_squareRoots`: the
  square roots of `a` are a torsor whose points glue.
* `ComplementaryLemmas.Torsor.isEmpty_squareRoots_neg_one`: there is none of `-1` over the real numbers.
-/

universe u

open CategoryTheory AlgebraicGeometry.Prestack TensorProduct

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k]

/-- The group of the square roots of one. -/
def unitRoots (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map φ := GrpCat.ofHom (restrictRootsOfUnity φ.hom 2)
  map_id R := by
    ext
    rfl
  map_comp φ ψ := by
    ext
    rfl

/-- The functor of the square roots of an element of the base ring. -/
def squareRoots (a : k) : CommAlgCat.{u} k ⥤ Type u where
  obj R := {r : R // r * r = algebraMap k R a}
  map φ := TypeCat.ofHom fun r ↦ ⟨φ.hom r, by rw [← map_mul, r.2, φ.hom.commutes]⟩

/-- A square root of one as an element of the algebra. -/
abbrev unitRootsVal {R : CommAlgCat.{u} k} (g : (unitRoots k).obj R) : R :=
  ((show rootsOfUnity 2 R from g) : Rˣ)

theorem unitRootsVal_mul_self {R : CommAlgCat.{u} k} (g : (unitRoots k).obj R) :
    unitRootsVal g * unitRootsVal g = 1 := by
  have h := (mem_rootsOfUnity' 2 _).1 (show rootsOfUnity 2 R from g).2
  rwa [pow_two] at h

variable {a : k}

/-- The square roots of one act by multiplication. -/
instance (R : CommAlgCat.{u} k) : MulAction ((unitRoots k).obj R) ((squareRoots a).obj R) where
  smul g r := ⟨unitRootsVal g * r.1, by rw [mul_mul_mul_comm, unitRootsVal_mul_self, one_mul, r.2]⟩
  one_smul r := Subtype.ext (one_mul r.1)
  mul_smul g h r := Subtype.ext (mul_assoc (unitRootsVal g) (unitRootsVal h) r.1)

/-- The square roots of one act simply transitively on those of an invertible element. -/
theorem existsUnique_smul_squareRoots (ha : IsUnit a) (R : CommAlgCat.{u} k)
    (r s : (squareRoots a).obj R) : ∃! g : (unitRoots k).obj R, g • r = s := by
  have hr : IsUnit r.1 := isUnit_of_mul_isUnit_left (r.2 ▸ ha.map (algebraMap k R))
  obtain ⟨u, hu⟩ := hr
  obtain ⟨v, hv⟩ : IsUnit s.1 := isUnit_of_mul_isUnit_left (s.2 ▸ ha.map (algebraMap k R))
  have huv : u * u = v * v := Units.ext (by
    rw [Units.val_mul, Units.val_mul, hu, hv, r.2, s.2])
  have hg : v * u⁻¹ ∈ rootsOfUnity 2 R := by
    rw [mem_rootsOfUnity, mul_pow, inv_pow, pow_two, pow_two, huv, mul_inv_cancel]
  refine ⟨⟨v * u⁻¹, hg⟩, Subtype.ext ?_, fun g hg' ↦ Subtype.ext (Units.ext ?_)⟩
  · change ((v * u⁻¹ : Rˣ) : R) * r.1 = s.1
    rw [← hu, ← Units.val_mul, inv_mul_cancel_right, hv]
  · have h : unitRootsVal g * r.1 = s.1 := congrArg Subtype.val hg'
    change unitRootsVal g = ((v * u⁻¹ : Rˣ) : R)
    rw [Units.val_mul, hv, ← h, ← hu, mul_assoc, Units.mul_inv, mul_one]

/-- The square roots of an element glue. -/
theorem gluesPoints_squareRoots : GluesPoints (squareRoots a) := by
  intro R S φ hφ e he
  have hinj : Function.Injective φ.hom := RingHom.FaithfullyFlat.injective hφ
  obtain ⟨r, hr⟩ := mem_range_of_forall_eq hφ (s := e.1) fun T a b hab ↦
    congrArg Subtype.val (he a b hab)
  refine ⟨⟨r, hinj ?_⟩, Subtype.ext hr, fun e' he' ↦ Subtype.ext (hinj ?_)⟩
  · rw [map_mul, φ.hom.commutes]
    exact (congrArg₂ (· * ·) hr hr).trans e.2
  · exact (congrArg Subtype.val he').trans hr.symm

/-- The square roots of one glue. -/
theorem gluesPoints_unitRoots : GluesPoints (unitRoots k ⋙ forget GrpCat.{u}) := by
  intro R S φ hφ g hg
  have hone : ∀ {T : CommAlgCat.{u} k} (h : (unitRoots k).obj T),
      unitRootsVal h * unitRootsVal h = algebraMap k T 1 := fun h ↦ by
    rw [unitRootsVal_mul_self, map_one]
  obtain ⟨r, hr, hu⟩ := gluesPoints_squareRoots (a := (1 : k)) φ hφ ⟨unitRootsVal g, hone g⟩
    fun T a b hab ↦ Subtype.ext (congrArg unitRootsVal (hg a b hab))
  have hr1 : r.1 * r.1 = 1 := r.2.trans (map_one _)
  have hmem : (⟨r.1, r.1, hr1, hr1⟩ : Rˣ) ∈ rootsOfUnity 2 R := by
    rw [mem_rootsOfUnity, pow_two]
    exact Units.ext hr1
  refine ⟨⟨_, hmem⟩, Subtype.ext (Units.ext (congrArg Subtype.val hr)), fun g' hg' ↦
    Subtype.ext (Units.ext ?_)⟩
  exact congrArg Subtype.val (hu ⟨unitRootsVal g', hone g'⟩
    (Subtype.ext (congrArg unitRootsVal hg')))

/-- The map from the square roots of an element to the point. -/
def squareRootsProj (a : k) : squareRoots a ⟶ (Functor.const _).obj PUnit where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit

/-- An algebra gets a square root of `a` from one in which `a` is a square. -/
def squareRootsBaseChange {B : Type u} [CommRing B] [Algebra k B] {b : B}
    (hb : b * b = algebraMap k B a) (R : CommAlgCat.{u} k) :
    (squareRoots a).obj (CommAlgCat.of k (R ⊗[k] B)) :=
  ⟨1 ⊗ₜ b, by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hb, one_mul]
    exact (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B).commutes a⟩

/-- The square roots of an invertible element that is a square in a faithfully flat algebra are a
torsor under the square roots of one. -/
theorem isTorsor_squareRoots (ha : IsUnit a) {B : Type u} [CommRing B] [Algebra k B]
    [Module.FaithfullyFlat k B] {b : B} (hb : b * b = algebraMap k B a) :
    IsTorsor (unitRoots k) (squareRootsProj a) where
  map_smul φ g r := Subtype.ext (map_mul φ.hom (unitRootsVal g) r.1)
  app_smul _ _ := rfl
  locallyTrivial R _ := ⟨CommAlgCat.of k (R ⊗[k] B),
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance, squareRootsBaseChange hb R, rfl,
    fun S _ r _ ↦ existsUnique_smul_squareRoots ha S _ r⟩
  glues _ := gluesPoints_squareRoots.glues (fun _ _ _ _ x _ ↦ ⟨x, rfl, fun _ _ ↦ rfl⟩) _

/-- The negative number `-1` has no square root over a real algebra with a map to the real
numbers. -/
theorem isEmpty_squareRoots_neg_one {R : CommAlgCat.{0} ℝ} (f : R →ₐ[ℝ] ℝ) :
    IsEmpty ((squareRoots (-1 : ℝ)).obj R) :=
  ⟨fun r ↦ by
    have h : f r.1 * f r.1 = -1 := by rw [← map_mul, r.2, f.commutes]; rfl
    nlinarith [mul_self_nonneg (f r.1)]⟩

end ComplementaryLemmas.Torsor
