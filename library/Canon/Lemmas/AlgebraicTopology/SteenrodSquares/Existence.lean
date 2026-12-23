/-
The Steenrod squares satisfy the requirements by which they are determined.
-/
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareBockstein
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareCartan
import Canon.Lemmas.AlgebraicTopology.SteenrodSquares.Requirements
import Canon.Lemmas.RelativeCohomology.ForgetEmpty
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.TopManifold.FlatModels

/-!
# The Steenrod squares have the seven properties

The squares `AlgebraicTopology.steenrodSq` of the spaces `X`, that is, of the pairs `(X, ∅)`, have
the seven properties of `AlgebraicTopology.IsSteenrodSquares`.  The fourth one, stability, follows
from the first and the third: for a class `e` of degree one with `e ⌣ e = 0`, such as the pull-back
of the generator of the circle to `S¹ × X`, the Cartan formula reads `Sqⁱ (e ⌣ a) = e ⌣ Sqⁱ a`.

## Main results

* `AlgebraicTopology.exists_isSphereClass_ulift_circle`: the class of the circle, in any universe.
* `AlgebraicTopology.steenrodSq_relativeCupProduct_of_degree_one`: `Sqⁱ (e ⌣ a) = e ⌣ Sqⁱ a`.
* `AlgebraicTopology.isSteenrodSquares_steenrodSq`: the seven properties.
-/

universe u w

open Metric Set Finset

namespace AlgebraicTopology

/-- A copy of the circle in any universe has a sphere class of degree one. -/
theorem exists_isSphereClass_ulift_circle (R : Type w) [CommRing R] :
    ∃ (x : singularCohomologyB R (ULift.{u} Circle) R 1) (e : ULift.{u} Circle),
      IsSphereClass R 1 x e := by
  let v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨h⟩ := EuclideanSpace.nonempty_homotopyEquiv_sphere_compl_pair 0 v
  let f : ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := Homeomorph.ulift
  have hc (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ContractibleSpace ↥(f ⁻¹' {p}ᶜ) := by
    have := contractibleSpace_sphere_compl_singleton p
    exact (f.subtype (p := fun x => x ∈ f ⁻¹' {p}ᶜ)
      (q := fun x => x ∈ ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      fun _ => Iff.rfl).contractibleSpace
  have := hc v
  have := hc (-v)
  have hne : -v ≠ v := (ne_neg_of_mem_unit_sphere ℝ v).symm
  let g : ↥(f ⁻¹' {v}ᶜ ∩ f ⁻¹' {-v}ᶜ) ≃ₜ
      ↥({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    f.subtype (p := fun x => x ∈ f ⁻¹' {v}ᶜ ∩ f ⁻¹' {-v}ᶜ)
      (q := fun x => x ∈ ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      fun _ => Iff.rfl
  obtain ⟨x, hx⟩ := IsSphereClass.exists_bool.{u} (R := R)
  let b : ULift.{u} Bool ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Homeomorph.ulift.trans (EuclideanSpace.sphereZeroHomeomorphBool w).symm
  obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv
    ((b.toHomotopyEquiv.trans h.symm).trans g.symm.toHomotopyEquiv)
  obtain ⟨z, hz⟩ := hy.exists_suspension (isOpen_compl_singleton.preimage f.continuous)
    (isOpen_compl_singleton.preimage f.continuous) (Set.eq_univ_iff_forall.2 fun p => by
      by_cases h : f p = v
      · exact Or.inr fun h' => hne ((Set.mem_singleton_iff.1 h').symm.trans h)
      · exact Or.inl h)
  obtain ⟨a, ha⟩ := hz.exists_of_homotopyEquiv
    ((f.trans Circle.homeomorphEuclideanSphere.symm).trans Homeomorph.ulift.symm).toHomotopyEquiv
  exact ⟨a, _, ha⟩

/-- The second cohomology of the circle is zero. -/
theorem relativeCohomology.subsingleton_ulift_circle_two (R : Type w) [CommRing R] :
    Subsingleton (relativeCohomology R (ULift.{u} Circle) R ∅ 2) := by
  obtain ⟨x, e, h⟩ := exists_isSphereClass_ulift_circle.{u} R
  have := h.subsingleton (j := 2) two_ne_zero (by decide)
  exact (forget_injective_of_eq_empty R R rfl 2).subsingleton

/-- The relative cup product is natural. -/
theorem relativeCohomology.map_relativeCupProduct {R : Type w} [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {S : Set X} {T : Set Y}
    (hf : MapsTo f S T) {p q : ℕ} (a : relativeCohomology R Y R T p)
    (b : relativeCohomology R Y R T q) :
    relativeCohomology.map R R (p + q) f hf (relativeCupProduct (LinearMap.mul R R) a b) =
      relativeCupProduct (LinearMap.mul R R) (relativeCohomology.map R R p f hf a)
        (relativeCohomology.map R R q f hf b) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (singularCochainMap_cochainCup f (LinearMap.mul R R) p q a.1 b.1))

/-- The Steenrod square of a class as a homogeneous element of the direct sum. -/
theorem of_steenrodSq {X : Type u} [TopologicalSpace X] (i : ℕ) (S : Set X) {n m : ℕ}
    (h : n + i = m) (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) S) m (steenrodSq i S h c) =
      DirectSum.of (relativeCohomology (ZMod 2) X (ZMod 2) S) (n + i) (steenrodSq i S rfl c) := by
  subst h
  rfl

/-- For a class `e` of degree one with `e ⌣ e = 0` one has `Sqⁱ (e ⌣ a) = e ⌣ Sqⁱ a`. -/
theorem steenrodSq_relativeCupProduct_of_degree_one {X : Type u} [TopologicalSpace X] (S : Set X)
    (i : ℕ) {n : ℕ} (h : 1 + n + i = 1 + (n + i)) (e : relativeCohomology (ZMod 2) X (ZMod 2) S 1)
    (a : relativeCohomology (ZMod 2) X (ZMod 2) S n)
    (he : relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) e e = 0) :
    steenrodSq i S h (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) e a) =
      relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) e (steenrodSq i S rfl a) := by
  apply DirectSum.of_injective (β := relativeCohomology (ZMod 2) X (ZMod 2) S) (1 + (n + i))
  rw [of_steenrodSq, steenrodSq_relativeCupProduct, sum_eq_single (0, i)]
  · rw [steenrodSq_zero]
    rfl
  · rintro ⟨j, k⟩ hj hne
    have hj' : j ≠ 0 := fun h => hne (by
      rw [mem_antidiagonal, h, zero_add] at hj
      rw [h, ← hj])
    have : steenrodSq j S rfl e = 0 := by
      obtain rfl | hj1 := eq_or_ne j 1
      · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ e
        exact (steenrodSq_self S rfl u).trans he
      · rw [steenrodSq_eq_zero_of_lt S rfl (by omega), LinearMap.zero_apply]
    rw [this, LinearMap.map_zero₂, map_zero]
  · simp

/-- The Steenrod squares of the cohomology modulo 2 of the spaces `X` have the seven properties by
which they are determined. -/
theorem isSteenrodSquares_steenrodSq :
    IsSteenrodSquares.{u} fun i _ _ h _ _ => steenrodSq i ∅ h where
  map f i _ _ h b := map_steenrodSq i h f _ b
  add _ _ _ _ _ _ := map_add _ _ _
  cup i _ _ a b := steenrodSq_relativeCupProduct i a b
  suspension := by
    rintro X _ x₀ i n _ rfl h' a b ⟨e, he, hb⟩
    refine ⟨e, he, ?_⟩
    rw [map_steenrodSq, hb, map_steenrodSq]
    exact steenrodSq_relativeCupProduct_of_degree_one ∅ i h' _ _ (by
      have := relativeCohomology.subsingleton_ulift_circle_two.{u} (ZMod 2)
      rw [← relativeCohomology.map_relativeCupProduct, Subsingleton.elim
        (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (p := 1) (q := 1) e e) 0, map_zero])
  self a := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact steenrodSq_self ∅ rfl a
  eq_zero_of_lt h hi a := by rw [steenrodSq_eq_zero_of_lt _ h hi, LinearMap.zero_apply]
  zero a := by rw [steenrodSq_zero, LinearMap.id_apply]
  bockstein z a b ha hb := by
    obtain ⟨a, ha'⟩ := a
    obtain rfl : a = fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (z τ) := funext ha
    exact steenrodSq_one_mk_castHom (mem_relativeCochains_iff_forall.2 fun _ hσ =>
      absurd (hσ (Classical.arbitrary _)) (Set.notMem_empty _)) hb

end AlgebraicTopology
