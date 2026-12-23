import Canon.Lemmas.ClassicalLanglands.Torsor.KernelFibre
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points
import Mathlib.Analysis.Real.Sqrt
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The torsor of square roots of two

Over `ℚ` the fibre over `2` of squaring on the multiplicative group is a torsor under the kernel
`μ₂` with a real point and no rational one.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.rootsOfTwo`: the torsor.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isEmpty_rootsOfTwo`: it has no section.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

/-- The multiplicative group over `ℚ`. -/
abbrev gmRat : Over (Spec (CommRingCat.of ℚ)) :=
  SplitTorus.scheme ℚ ℤ

/-- Squaring on the multiplicative group. -/
def squaring : gmRat ⟶ gmRat :=
  lift (𝟙 gmRat) (𝟙 gmRat) ≫ μ[gmRat]

instance isMonHom_squaring : IsMonHom squaring := by
  unfold squaring; infer_instance

/-- Squaring squares points. -/
theorem comp_squaring {T : Over (Spec (CommRingCat.of ℚ))} (x : T ⟶ gmRat) :
    x ≫ squaring = x * x := by
  rw [squaring, comp_lift_assoc, Category.comp_id, Hom.mul_def]

/-- The structure map of the spectrum of the base is the identity. -/
theorem specSelf_hom (k : Type) [CommRing k] :
    (SplitTorus.spec k k).hom = 𝟙 (Spec (CommRingCat.of k)) := by
  rw [show (SplitTorus.spec k k).hom = Spec.map (CommRingCat.ofHom (algebraMap k k)) from rfl]
  exact (congrArg Spec.map (CommRingCat.hom_ext Algebra.algebraMap_self)).trans (Spec.map_id _)

/-- The identity of the base lies over it. -/
theorem id_specSelf_hom (k : Type) [CommRing k] :
    𝟙 (Spec (CommRingCat.of k)) ≫ (SplitTorus.spec k k).hom =
      (𝟙_ (Over (Spec (CommRingCat.of k)))).hom := by
  rw [specSelf_hom k, Over.tensorUnit_hom]
  exact Category.id_comp _

/-- The spectrum of a field is a point. -/
theorem subsingleton_spec (K : Type) [Field K] : Subsingleton ↥(Spec (CommRingCat.of K)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum K))

/-- The spectrum of a field has a point. -/
theorem nonempty_spec (K : Type) [Field K] : Nonempty ↥(Spec (CommRingCat.of K)) :=
  inferInstanceAs (Nonempty (PrimeSpectrum K))

/-- The rational point as the spectrum of `ℚ`. -/
def toSpecRat : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ SplitTorus.spec ℚ ℚ :=
  Over.homMk (𝟙 (Spec (CommRingCat.of ℚ))) (id_specSelf_hom ℚ)

/-- The unit of `ℚ` given by two. -/
def twoUnit : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The point two of the multiplicative group. -/
def two : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ gmRat :=
  toSpecRat ≫ SplitTorus.pointsEquiv ℚ ℚ (zpowersHom _ twoUnit)

/-- The spectrum of an algebra goes to the rational point by the map of algebras. -/
theorem toUnit_toSpecRat (K : Type) [CommRing K] [Algebra ℚ K] :
    toUnit (SplitTorus.spec ℚ K) ≫ toSpecRat = SplitTorus.specMap ℚ (Algebra.ofId ℚ K) := by
  ext1
  exact Category.comp_id _

/-- There is a real square root of two. -/
theorem exists_real_point : Nonempty (SplitTorus.spec ℚ ℝ ⟶ Fibre squaring two) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  let r : ℝˣ := Units.mk0 (Real.sqrt 2) fun h => by norm_num [h] at hs
  refine ⟨pullback.lift (SplitTorus.pointsEquiv ℚ ℝ (zpowersHom _ r)) (toUnit _) ?_⟩
  rw [comp_squaring, ← map_mul, two, ← Category.assoc, toUnit_toSpecRat,
    SplitTorus.pointsEquiv_comp]
  congr 1
  refine MonoidHom.ext_mint (Units.ext ?_)
  change ((r ^ (1 : ℤ) * r ^ (1 : ℤ) : ℝˣ) : ℝ) = algebraMap ℚ ℝ ((twoUnit ^ (1 : ℤ) : ℚˣ) : ℚ)
  simp [r, twoUnit, hs]

/-- There is no rational square root of two. -/
theorem not_exists_rat_point :
    ¬ ∃ p : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ gmRat, p ≫ squaring = two := by
  rintro ⟨p, hp⟩
  have h := congrArg (toUnit (SplitTorus.spec ℚ ℚ) ≫ ·) hp
  simp only [two] at h
  rw [← Category.assoc, ← Category.assoc, comp_squaring, toUnit_toSpecRat,
    SplitTorus.pointsEquiv_comp] at h
  obtain ⟨u, hu⟩ := (SplitTorus.pointsEquiv ℚ ℚ).surjective (toUnit (SplitTorus.spec ℚ ℚ) ≫ p)
  rw [← hu, ← map_mul] at h
  have h' := congrArg Units.val (DFunLike.congr_fun ((SplitTorus.pointsEquiv ℚ ℚ).injective h)
    (Multiplicative.ofAdd 1))
  change ((u _ : ℚˣ) : ℚ) * ((u _ : ℚˣ) : ℚ) = algebraMap ℚ ℚ ((twoUnit ^ (1 : ℤ) : ℚˣ) : ℚ) at h'
  have : IsSquare (2 : ℚ) := ⟨_, by simpa [twoUnit] using h'.symm⟩
  obtain ⟨m, hm⟩ := (Rat.isSquare_iff.1 this).1
  norm_num at hm
  have h1 : m ≤ 1 := by nlinarith
  have h2 : -1 ≤ m := by nlinarith
  interval_cases m <;> simp at hm

instance locallyOfFiniteType_gmRat : LocallyOfFiniteType gmRat.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- The fibre is locally of finite type. -/
theorem locallyOfFiniteType_fibre (q : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ gmRat) :
    LocallyOfFiniteType (Fibre squaring q).hom := by
  have hq : LocallyOfFiniteType q.left := by
    have : LocallyOfFiniteType (q.left ≫ gmRat.hom) := by
      rw [Over.w q, Over.tensorUnit_hom]
      exact HasRingHomProperty.of_isOpenImmersion
        RingHom.finiteType_holdsForLocalizationAway.containsIdentities
    exact locallyOfFiniteType_of_comp _ gmRat.hom
  have : LocallyOfFiniteType (pullback.fst squaring q).left :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback squaring q).map (Over.forget _)).flip hq
  rw [← Over.w (pullback.fst squaring q)]
  exact locallyOfFiniteType_comp _ _

/-- The fibre is flat, surjective and locally of finite presentation. -/
theorem fppf_fibre : Flat (Fibre squaring two).hom ∧ Surjective (Fibre squaring two).hom ∧
    LocallyOfFinitePresentation (Fibre squaring two).hom := by
  have : Subsingleton ↥(Spec (CommRingCat.of ℚ)) := subsingleton_spec ℚ
  have := locallyOfFiniteType_fibre two
  obtain ⟨s⟩ := exists_real_point
  have : Nonempty (SplitTorus.spec ℚ ℝ).left := nonempty_spec ℝ
  have : Nonempty (Fibre squaring two).left := this.map s.left.base
  exact ⟨inferInstance, ⟨fun y => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩,
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance⟩

/-- The torsor of square roots of two under the square roots of unity. -/
def rootsOfTwo : SchemeTorsor (Kernel squaring) (𝟙_ (Over (Spec (CommRingCat.of ℚ)))) :=
  fibreTorsor squaring two fppf_fibre.1 fppf_fibre.2.1 fppf_fibre.2.2

/-- It has no section. -/
theorem isEmpty_rootsOfTwo :
    IsEmpty (𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ rootsOfTwo.tot) :=
  ⟨fun s => not_exists_rat_point (exists_point_of_section (φ := squaring) (q := two) s)⟩

end AlgebraicGeometry.SchemeTorsor
