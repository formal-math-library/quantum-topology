import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Ideal

/-!
# The Zariski topology on affine schemes over a ring

On the opposite of the category of commutative algebras over `k`, a sieve covers `R` when it
contains the basic opens of a family of elements generating the unit ideal.
-/

universe v u

open CategoryTheory Opposite

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Covering by basic opens is local: a sieve that covers each member of a cover covers. -/
theorem span_eq_top_of_cover {R : (CommAlgCat.{v} k)ᵒᵖ} {S R' : Sieve R}
    (hS : Ideal.span {r : R.unop | ∀ (T : CommAlgCat.{v} k) (f : R.unop ⟶ T),
      IsUnit (f.hom r) → S.arrows f.op} = ⊤)
    (hR' : ∀ ⦃Y⦄ ⦃g : Y ⟶ R⦄, S.arrows g →
      Ideal.span {r : Y.unop | ∀ (T : CommAlgCat.{v} k) (f : Y.unop ⟶ T),
        IsUnit (f.hom r) → (R'.pullback g).arrows f.op} = ⊤) :
    Ideal.span {r : R.unop | ∀ (T : CommAlgCat.{v} k) (f : R.unop ⟶ T),
      IsUnit (f.hom r) → R'.arrows f.op} = ⊤ := by
  rw [← Ideal.radical_eq_top, eq_top_iff, ← hS, Ideal.span_le]
  intro r hr
  let ι : R.unop ⟶ CommAlgCat.of k (Localization.Away r) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R.unop (Localization.Away r))
  have h := hR' (hr _ ι (IsLocalization.Away.algebraMap_isUnit r))
  set J := Ideal.span {r : R.unop | ∀ (T : CommAlgCat.{v} k) (f : R.unop ⟶ T),
    IsUnit (f.hom r) → R'.arrows f.op}
  have hJ : J.map (algebraMap R.unop (Localization.Away r)) = ⊤ := by
    rw [eq_top_iff, ← h, Ideal.span_le]
    intro t ht
    obtain ⟨n, a, hat⟩ := IsLocalization.Away.surj r t
    have hu : IsUnit (algebraMap R.unop (Localization.Away r) r) :=
      IsLocalization.Away.algebraMap_isUnit r
    have ha : r * a ∈ J := Ideal.subset_span fun T f hf => by
      rw [map_mul] at hf
      have hfr : IsUnit (f.hom r) := isUnit_of_mul_isUnit_left hf
      let g : CommAlgCat.of k (Localization.Away r) ⟶ T :=
        CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom r hfr)
      have hfac : ι ≫ g = f := by
        ext x
        exact IsLocalization.Away.lift_eq r hfr x
      have hgt : IsUnit (g.hom t) := by
        have := congrArg g.hom hat
        rw [map_mul, map_pow] at this
        have h1 : g.hom (algebraMap R.unop (Localization.Away r) a) = f.hom a :=
          IsLocalization.Away.lift_eq r hfr a
        rw [h1] at this
        exact isUnit_of_mul_isUnit_left (this ▸ isUnit_of_mul_isUnit_right hf)
      have := ht T g hgt
      rw [← hfac]
      exact this
    have hm := Ideal.mem_map_of_mem (algebraMap R.unop (Localization.Away r)) ha
    rw [map_mul, ← hat, ← mul_assoc, mul_comm _ t, mul_assoc] at hm
    exact (Ideal.mul_unit_mem_iff_mem _ (hu.mul (hu.pow n))).mp hm
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers r) (Localization.Away r)).mp (show (1 : Localization.Away r) ∈ J.map _ by rw [hJ]; exact Submodule.mem_top)
  rw [one_mul] at hm
  obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers r) (Localization.Away r)).mp hm
  refine ⟨l + m, ?_⟩
  simp only [pow_add] at hl ⊢
  exact hl ▸ J.mul_mem_left _ ha

/-- The Zariski topology on affine `k`-schemes: a sieve on `R` covers when the elements `r` such
that it contains every map out of `R` inverting `r` generate the unit ideal.
See more: standard textbooks -/
def zariskiTopology : GrothendieckTopology (CommAlgCat.{v} k)ᵒᵖ where
  sieves R :=
    {S | Ideal.span {r : R.unop | ∀ (T : CommAlgCat.{v} k) (f : R.unop ⟶ T),
      IsUnit (f.hom r) → S.arrows f.op} = ⊤}
  top_mem' R := by simp
  pullback_stable' R R' S g hS := by
    rw [Set.mem_ofPred_eq] at hS ⊢
    rw [eq_top_iff, ← Ideal.map_top g.unop.hom, ← hS, Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨r, hr, rfl⟩ T f hf
    have := hr T (g.unop ≫ f) hf
    rwa [op_comp] at this
  transitive' R S hS R' hR' := span_eq_top_of_cover k hS hR'

end DerivedGeometry
