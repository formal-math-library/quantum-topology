/-
Tests of the map from relative to absolute cohomology.
-/
import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.Lemmas.Bordism.TorusCohomology
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.StiefelWhitney
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.SingularCohomology.SphereClass
import Mathlib.Analysis.Complex.Circle

/-!
# Tests of the map from relative to absolute cohomology

* The map is linear (`isLinearMap`).
* The exact sequence of the pair: the image, the kernel and its beginning (`mem_range_iff`,
  `eq_zero_iff`, `injective_zero`).
* Relative to nothing the map is the identity (`relativeToAbsolute_empty`), the values on cycles
  stay (`evalChain_relativeToAbsolute`), and the map is natural (`relativeToAbsolute_map`).
* Examples: an isomorphism for the sphere and a point, and for the circle and a point, where the
  value on the loop stays; not injective for `D² × S²` and its boundary, not surjective for a point,
  and zero on the generator of the line relative to the punctured line.
-/

namespace FurtherTheory.RelativeToAbsoluteSanity

universe u v w

open AlgebraicTopology Set

section General

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] (M : Type v) [AddCommGroup M]
  [Module R M] (A : Set X)

/-- The map is linear. -/
theorem isLinearMap (n : ℕ) : IsLinearMap R (relativeToAbsolute R X M A n) :=
  (relativeCohomology.map R M n (ContinuousMap.id X) (mapsTo_empty _ A)).isLinear

/-- Exactness at `H^n(X; M)`: the classes of `X` that come from the pair are those that restrict
to zero on the subspace. -/
theorem mem_range_iff (n : ℕ) (c : relativeCohomology R X M (∅ : Set X) n) :
    c ∈ range (relativeToAbsolute R X M A n) ↔
      relativeCohomology.map R M n ((ContinuousMap.id X).restrict A)
        (fun _ h => h : MapsTo _ (Subtype.val ⁻¹' (∅ : Set X)) ∅) c = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact relativeCohomology.map_restrict_map_id R M n (mapsTo_empty _ _) _ a
  · exact relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R M n (mapsTo_empty _ _) _ c

/-- Exactness at `H^(n + 1)(X, A; M)`: the classes of the pair that vanish on `X` are the
coboundaries of classes of the subspace. -/
theorem eq_zero_iff (n : ℕ) (a : relativeCohomology R X M A (n + 1)) :
    relativeToAbsolute R X M A (n + 1) a = 0 ↔
      a ∈ range (relativeCohomology.connecting R M A (Subtype.val ⁻¹' (∅ : Set X)) n) := by
  constructor
  · exact relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R M n (mapsTo_empty _ _) a
  · rintro ⟨b, rfl⟩
    exact relativeCohomology.map_id_connecting R M n (mapsTo_empty _ _) b

/-- The sequence begins with `0 → H^0(X, A; M) → H^0(X; M)`. -/
theorem injective_zero : Function.Injective (relativeToAbsolute R X M A 0) := by
  refine (injective_iff_map_eq_zero
    (relativeCohomology.map R M 0 (ContinuousMap.id X) (mapsTo_empty _ A))).2 fun a ha => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at ha
  rw [relativeCohomology.mk_eq_zero_iff]
  exact ha

/-- Relative to nothing the map is the identity. -/
theorem relativeToAbsolute_empty (n : ℕ) :
    relativeToAbsolute R X M (∅ : Set X) n = id :=
  congrArg DFunLike.coe (relativeCohomology.map_id R M ∅ n (mapsTo_empty _ _))

/-- A class of the pair has the same value on a cycle of `X` as its image. -/
theorem evalChain_relativeToAbsolute {n : ℕ} (z : singularChain X n)
    (hz : singularChainBoundary X n z ∈ singularChainsIn X (∅ : Set X) (n - 1))
    (a : relativeCohomology R X M A n) :
    relativeCohomology.evalChain R M z hz (relativeToAbsolute R X M A n a) =
      relativeCohomology.evalChain R M z (singularChainsIn_mono (empty_subset A) _ hz) a := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

/-- The map is natural in the pair. -/
theorem relativeToAbsolute_map {Y : Type u} [TopologicalSpace Y] {B : Set Y} (f : C(X, Y))
    (hf : MapsTo f A B) (n : ℕ) (b : relativeCohomology R Y M B n) :
    relativeToAbsolute R X M A n (relativeCohomology.map R M n f hf b) =
      relativeCohomology.map R M n f (mapsTo_empty _ _) (relativeToAbsolute R Y M B n b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rfl

/-- In singular cohomology without a subspace the image is the class of the same cocycle. -/
theorem forget_relativeToAbsolute (n : ℕ) (a : relativeCohomology R X M A n) :
    relativeCohomology.forget R X M ∅ n (relativeToAbsolute R X M A n a) =
      relativeCohomology.forget R X M A n a :=
  relativeCohomology.forget_map_id R M n _ a

/-- The map is bijective exactly when the one to singular cohomology without a subspace is. -/
theorem bijective_iff_forget (n : ℕ) : Function.Bijective (relativeToAbsolute R X M A n) ↔
    Function.Bijective (relativeCohomology.forget R X M A n) := by
  rw [← (relativeCohomology.forget_empty_bijective R M (rfl : (∅ : Set X) = ∅) n).of_comp_iff']
  exact Iff.of_eq (congrArg _ (funext (forget_relativeToAbsolute R M A n)))

end General

/-- A subspace with the rational cohomology of a homology three-sphere in degrees one and two: the
map is an isomorphism in degree two. -/
theorem bijective_of_subsingleton (X : Type) [TopologicalSpace X] (A : Set X)
    [Subsingleton (singularCohomologyB ℚ ↥A ℚ 1)] [Subsingleton (singularCohomologyB ℚ ↥A ℚ 2)] :
    Function.Bijective (relativeToAbsolute ℚ X ℚ A 2) :=
  (bijective_iff_forget ℚ ℚ A 2).2
    (relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ (n := 1))

/-- The disc times `S²` and its boundary `S¹ × S²`: in degree two the map is not injective. -/
theorem not_injective_discTimesSphere :
    ¬ Function.Injective (relativeToAbsolute ℚ
      (Metric.closedBall (0 : ℂ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ
      {p | ‖(p.1 : ℂ)‖ = 1} 2) := by
  intro h
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let D := Metric.closedBall (0 : ℂ) 1
  have : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit D
  let eX : ContinuousMap.HomotopyEquiv (D × S) S :=
    (c.prodCongr (ContinuousMap.HomotopyEquiv.refl S)).trans
      ((Homeomorph.prodComm _ _).trans (Homeomorph.prodPUnit S)).toHomotopyEquiv
  have := subsingleton_singularCohomology_one_sphere ℚ ℚ (n := 2) le_rfl
  have : Subsingleton (singularCohomologyB ℚ (D × S) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 eX).toEquiv.symm.subsingleton
  let e : {p : D × S | ‖(p.1 : ℂ)‖ = 1} ≃ₜ S × Circle :=
    { toFun := fun p => (p.1.2, ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩)
      invFun := fun q => ⟨(⟨q.2, Metric.sphere_subset_closedBall q.2.2⟩, q.1), Circle.norm_coe _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : Nonempty S := ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  refine not_subsingleton_iff_nontrivial.2
    (nontrivial_singularCohomology_one_of_homeomorph_prod_circle e ℚ ℚ)
    (relativeCohomology.subsingleton_of_forget_injective ℚ ℚ (n := 1) ?_)
  exact (funext (forget_relativeToAbsolute ℚ ℚ {p : D × S | ‖(p.1 : ℂ)‖ = 1} 2)) ▸
    (relativeCohomology.forget_empty_bijective ℚ ℚ (rfl : (∅ : Set (D × S)) = ∅) 2).1.comp h

/-- The sphere relative to a point: in degree two the map is an isomorphism of groups that are
not zero. -/
theorem bijective_spherePoint (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Bijective (relativeToAbsolute ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ
        {x} 2) ∧
      Nontrivial (relativeCohomology ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ
        {x} 2) := by
  have h : ∀ m, m ≠ 0 →
      Subsingleton (singularCohomologyB ℤ ({x} : Set (Metric.sphere _ 1)) ℤ m) := fun m hm =>
    subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ hm
  have := h 1 one_ne_zero
  have := h (1 + 1) two_ne_zero
  have hb : Function.Bijective (relativeCohomology.forget ℤ _ ℤ {x} 2) :=
    relativeCohomology.forget_bijective_of_subsingleton ℤ ℤ (n := 1)
  have : Nontrivial (singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2) :=
    Module.nontrivial_of_finrank_eq_succ finrank_singularCohomology_two_sphere_two
  exact ⟨(bijective_iff_forget ℤ ℤ _ 2).2 hb, hb.2.nontrivial⟩

/-- The circle relative to a point: in degree one the map is an isomorphism, and it keeps the value
of a class on the loop, which runs from the point to itself. -/
theorem bijective_circlePoint :
    Function.Bijective (relativeToAbsolute ℤ Circle ℤ {Circle.exp 0} 1) ∧
      ∀ c : relativeCohomology ℤ Circle ℤ {Circle.exp 0} 1,
        singularCohomologyOneCircle ℤ ℤ (relativeCohomology.forget ℤ Circle ℤ ∅ 1
            (relativeToAbsolute ℤ Circle ℤ {Circle.exp 0} 1 c)) =
          relativeCohomology.evalPath ℤ ℤ {Circle.exp 0} rfl rfl (Circle.loop 0 1) c := by
  refine ⟨⟨(injective_iff_map_eq_zero (relativeCohomology.map ℤ ℤ 1 (ContinuousMap.id Circle)
    (mapsTo_empty _ _))).2 fun a ha => ?_, fun c => ?_⟩, fun c => ?_⟩
  · obtain ⟨b, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ 0
      (mapsTo_empty _ _) a ha
    have : PathConnectedSpace ({Circle.exp 0} : Set Circle) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_singleton _)
    obtain ⟨r, rfl, -⟩ := relativeCohomology.existsUnique_eq_smul_unitClass ℤ preimage_empty b
    rw [map_smul]
    exact (congrArg (r • ·) (relativeCohomology.connecting_map_restrict ℤ ℤ 0 (fun _ h => h)
      (relativeCohomology.unitClass ℤ (rfl : (∅ : Set Circle) = ∅)))).trans (smul_zero r)
  · have := subsingleton_singularCohomology_of_subsingleton ℤ ({Circle.exp 0} : Set Circle) ℤ
      one_ne_zero
    have := (relativeCohomology.forget_empty_bijective ℤ ℤ
      (preimage_empty : (Subtype.val ⁻¹' (∅ : Set Circle) : Set ({Circle.exp 0} : Set Circle)) = ∅)
      1).1.subsingleton
    exact relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ 1 (mapsTo_empty _ _)
      (fun _ h => h) c (Subsingleton.elim _ _)
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [forget_relativeToAbsolute]
    exact singularCohomologyOneCircle_mk _

/-- A point relative to itself: the unit class does not come from the pair. -/
theorem not_surjective_point : ¬ Function.Surjective (relativeToAbsolute ℚ Unit ℚ univ 0) := by
  intro h
  obtain ⟨c, hc⟩ := h (relativeCohomology.unitClass ℚ rfl)
  have h0 : c = 0 := by
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have : φ = 0 := funext fun σ => (mem_relativeCochains_iff_forall.1 hφ.1) σ fun _ => trivial
    subst this
    rfl
  have h1 := relativeCohomology.forget_smul_unitClass_eq_zero_iff (X := Unit) ℚ 1
  rw [one_smul, ← hc, h0, forget_relativeToAbsolute, map_zero] at h1
  exact one_ne_zero (h1.1 rfl)

/-- The line relative to the punctured line: the generator goes to zero. -/
theorem relativeToAbsolute_lineGenerator :
    relativeCohomology.lineGenerator ℚ ≠ 0 ∧
      relativeToAbsolute ℚ ℝ ℚ ({0}ᶜ : Set ℝ) 1 (relativeCohomology.lineGenerator ℚ) = 0 := by
  have h1 : Subsingleton (singularCohomologyB ℚ ℝ ℚ 1) :=
    subsingleton_singularCohomology_of_contractibleSpace (R := ℚ) (A := ℚ) ℝ one_ne_zero
  refine ⟨fun h0 => ?_,
    (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 1).1 (Subsingleton.elim _ _)⟩
  have hv := relativeCohomology.evalPath_lineGenerator ℚ (x := -1) (y := 1) (by norm_num)
    one_pos (PathConnectedSpace.somePath _ _)
  rw [h0, map_zero] at hv
  norm_num at hv

end FurtherTheory.RelativeToAbsoluteSanity
