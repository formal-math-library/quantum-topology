import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.HemiIcosahedronModTwo
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Tests for singular homology with coefficients in a ring

The functor `AlgebraicTopology.singularHomologyB R q` is compared with the homology of the
singular chain complex `S_*(X; R)` (classes of cycles modulo boundaries, induced maps on classes)
and evaluated on a point, on contractible spaces, on spheres, on the circle with its power maps
and on the real projective plane, where the coefficients make a difference.
-/

namespace AlgebraicTopology

universe u v

open CategoryTheory

variable (R : Type v) [CommRing R]

section Chains

variable (X : Type u) [TopologicalSpace X]

/-- The value of the functor on a space `X` is the homology of the singular chain complex
`S_*(X; R)`. -/
theorem singularHomologyB_obj (q : ℕ) :
    (singularHomologyB R q).obj (TopCat.of X) = (singularChainComplexB R X).homology q :=
  rfl

/-- Every class of `H_{q+1}(X; R)` is the class of a singular chain with vanishing boundary. -/
theorem singularHomologyB_exists_cycle (q : ℕ)
    (z : (singularHomologyB R (q + 1)).obj (TopCat.of X)) :
    ∃ x : (singularChainComplexB R X).X (q + 1),
      ((singularChainComplexB R X).d (q + 1) q).hom x = 0 ∧
        cycleClass R (singularChainComplexB R X) (q + 1) x = z := by
  obtain ⟨x, hx, h⟩ := exists_cycleClass R (q + 1) (K := singularChainComplexB R X) z
  exact ⟨x, (isCycle_succ_iff R q x).1 hx, h⟩

/-- Every class of `H_0(X; R)` is the class of a singular `0`-chain. -/
theorem singularHomologyB_exists_zero_chain (z : (singularHomologyB R 0).obj (TopCat.of X)) :
    ∃ x : (singularChainComplexB R X).X 0,
      cycleClass R (singularChainComplexB R X) 0 x = z := by
  obtain ⟨x, -, h⟩ := exists_cycleClass R 0 (K := singularChainComplexB R X) z
  exact ⟨x, h⟩

/-- Two singular chains of degree `q + 1` with vanishing boundary have the same class in
`H_{q+1}(X; R)` exactly when they differ by the boundary of a chain of degree `q + 2`. -/
theorem singularHomologyB_cycleClass_eq_iff (q : ℕ)
    (x y : (singularChainComplexB R X).X (q + 1))
    (hx : ((singularChainComplexB R X).d (q + 1) q).hom x = 0)
    (hy : ((singularChainComplexB R X).d (q + 1) q).hom y = 0) :
    (cycleClass R (singularChainComplexB R X) (q + 1) x :
        (singularHomologyB R (q + 1)).obj (TopCat.of X)) =
      cycleClass R (singularChainComplexB R X) (q + 1) y ↔
      ∃ w : (singularChainComplexB R X).X (q + 2),
        ((singularChainComplexB R X).d (q + 2) (q + 1)).hom w = x - y := by
  have hx' := (isCycle_succ_iff R q x).2 hx
  have hy' := (isCycle_succ_iff R q y).2 hy
  have hxy : IsCycle R (singularChainComplexB R X) (q + 1) (x - y) := by
    rw [isCycle_succ_iff, map_sub, hx, hy, sub_zero]
  rw [← cycleClass_eq_zero_iff R (q + 1) (x - y) hxy, cycleClass_sub R (q + 1) x y hx' hy',
    sub_eq_zero]

/-- Two singular `0`-chains have the same class in `H_0(X; R)` exactly when they differ by the
boundary of a `1`-chain. -/
theorem singularHomologyB_zero_cycleClass_eq_iff (x y : (singularChainComplexB R X).X 0) :
    (cycleClass R (singularChainComplexB R X) 0 x :
        (singularHomologyB R 0).obj (TopCat.of X)) =
      cycleClass R (singularChainComplexB R X) 0 y ↔
      ∃ w : (singularChainComplexB R X).X 1,
        ((singularChainComplexB R X).d 1 0).hom w = x - y := by
  rw [← cycleClass_eq_zero_iff R 0 (x - y) (isCycle_zero R _),
    cycleClass_sub R 0 x y (isCycle_zero R _) (isCycle_zero R _), sub_eq_zero]

variable {X} {Y : Type u} [TopologicalSpace Y]

/-- The map induced by a continuous map `f` sends the class of a cycle `x` to the class of its
image under the chain map of `f`. -/
theorem singularHomologyB_map_cycleClass (f : C(X, Y)) (q : ℕ)
    (x : (singularChainComplexB R X).X (q + 1))
    (hx : ((singularChainComplexB R X).d (q + 1) q).hom x = 0) :
    ((singularHomologyB R (q + 1)).map (TopCat.ofHom f)).hom
        (cycleClass R (singularChainComplexB R X) (q + 1) x) =
      cycleClass R (singularChainComplexB R Y) (q + 1)
        (((singularChainMap R f).f (q + 1)).hom x) :=
  homologyMap_cycleClass R (singularChainMap R f) (q + 1) x ((isCycle_succ_iff R q x).2 hx)

/-- Homotopic continuous maps induce the same map on singular homology. -/
theorem singularHomologyB_map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (q : ℕ) :
    (singularHomologyB R q).map (TopCat.ofHom f) = (singularHomologyB R q).map (TopCat.ofHom g) :=
  singularHomologyFunctor_map_eq_of_homotopic _ q h

end Chains

section Values

/-- The zeroth homology of a path-connected space is the ring of coefficients. -/
theorem singularHomologyB_zero_of_pathConnected (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Nonempty ((singularHomologyB R 0).obj (TopCat.of X) ≃ₗ[R] R) :=
  ⟨(singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of R (ULift.{u} R)) X).trans
    ULift.moduleEquiv⟩

/-- The homology of a contractible space, for instance of a point, vanishes in positive
degrees. -/
theorem singularHomologyB_subsingleton_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] {q : ℕ} (hq : q ≠ 0) :
    Subsingleton ((singularHomologyB R q).obj (TopCat.of X)) :=
  subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of R (ULift.{u} R)) hq X

/-- The zeroth homology of a totally disconnected space `X`, for instance of the rationals, is
free on the points of `X`. -/
theorem singularHomologyB_zero_of_totallyDisconnected (X : Type u) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    Nonempty ((singularHomologyB R 0).obj (TopCat.of X) ≃ₗ[R] (X →₀ R)) :=
  ⟨(singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of R (ULift.{u} R)) X).trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)⟩

/-- The zeroth homology of a point is the ring of coefficients, so it does not vanish over a
nontrivial ring. -/
theorem singularHomologyB_zero_punit_nontrivial [Nontrivial R] :
    Nontrivial ((singularHomologyB R 0).obj (TopCat.of PUnit.{u + 1})) := by
  obtain ⟨e⟩ := singularHomologyB_zero_of_pathConnected R PUnit.{u + 1}
  exact e.toEquiv.nontrivial

/-- `H_d(S^d; R) ≅ R` for `d ≥ 1`. -/
theorem singularHomologyB_sphere_top {d : ℕ} (hd : d ≠ 0) :
    Nonempty ((singularHomologyB R d).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ≃ₗ[R] R) := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of R (ULift.{0} R)) hd
  exact ⟨e.trans ULift.moduleEquiv⟩

/-- `H_k(S^d; R) = 0` for `k` other than `0` and `d`. -/
theorem singularHomologyB_sphere_subsingleton {k d : ℕ} (hk : k ≠ 0) (hkd : k ≠ d) :
    Subsingleton ((singularHomologyB R k).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
  subsingleton_singularHomology_sphere (M := ModuleCat.of R (ULift.{0} R)) hk hkd

/-- The zeroth homology of the two-point sphere `S^0` is `R × R`. -/
theorem singularHomologyB_zero_sphere_zero :
    Nonempty ((singularHomologyB R 0).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) ≃ₗ[R] R × R) := by
  obtain ⟨e⟩ := nonempty_singularHomology_zero_sphere_zero_linearEquiv
    (ModuleCat.of R (ULift.{0} R))
  exact ⟨e.trans (ULift.moduleEquiv.prodCongr ULift.moduleEquiv)⟩

end Values

section Circle

/-- The source's first example: `H_1(S^1) ≅ ℤ`, and under this identification the map induced by
`z ↦ z ^ n` is the multiplication by `n`. -/
theorem singularHomologyB_one_circle :
    ∃ e : (singularHomologyB ℤ 1).obj (TopCat.of Circle) ≃ₗ[ℤ] ℤ,
      ∀ (n : ℤ) (x : (singularHomologyB ℤ 1).obj (TopCat.of Circle)),
        e (((singularHomologyB ℤ 1).map (TopCat.ofHom (Circle.zpowMap n))).hom x) = n * e x := by
  have key : ∃ e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) ≃ₗ[ℤ] ℤ,
      ∀ (n : ℤ) (x : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle))),
        e ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Circle.zpowMap n))).hom x) =
          n * e x :=
    ⟨Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv,
      fun n x => Hurewicz.circleHomologyOneEquiv_map_zpowMap
        (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv n x⟩
  exact key

/-- The power maps `z ↦ z ^ m` and `z ↦ z ^ n` of the circle induce different maps on `H_1` for
`m ≠ n`: the functor is not constant on maps. -/
theorem singularHomologyB_map_zpowMap_injective {m n : ℤ}
    (h : (singularHomologyB ℤ 1).map (TopCat.ofHom (Circle.zpowMap m)) =
      (singularHomologyB ℤ 1).map (TopCat.ofHom (Circle.zpowMap n))) : m = n := by
  obtain ⟨e, he⟩ := singularHomologyB_one_circle
  have h1 := he m (e.symm 1)
  have h2 := he n (e.symm 1)
  rw [h] at h1
  rw [h1, e.apply_symm_apply, mul_one, mul_one] at h2
  exact h2

end Circle

section ProjectivePlane

variable {Y : Type} [TopologicalSpace Y]
  {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y}

/-- The source's second example in degree `1`: for the real projective plane, the quotient of
the unit sphere of `ℝ³` that identifies antipodal points, `H_1(ℝP²)` has two elements. -/
theorem singularHomologyB_one_projectivePlane (hp : Topology.IsQuotientMap p)
    (hfib : ∀ v w, p v = p w ↔ v = w ∨ v = -w) :
    Nat.card ((singularHomologyB ℤ 1).obj (TopCat.of Y)) = 2 := by
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have hY : PathConnectedSpace Y := pathConnectedSpace_of_antipodal hp
  obtain ⟨v⟩ : Nonempty Y := inferInstance
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_two_of_card_eq_two
    (card_fundamentalGroup_of_antipodal hp hfib v)
  refine (Nat.card_congr (Hurewicz.homologyOneLinearEquivOfMulEquiv
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv e).toEquiv).trans ?_
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The source's second example in degree `0`: `H_0(ℝP²) ≅ ℤ`. -/
theorem singularHomologyB_zero_projectivePlane (hp : Topology.IsQuotientMap p) :
    Nonempty ((singularHomologyB ℤ 0).obj (TopCat.of Y) ≃ₗ[ℤ] ℤ) := by
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have hY : PathConnectedSpace Y := pathConnectedSpace_of_antipodal hp
  exact singularHomologyB_zero_of_pathConnected ℤ Y

/-- The source's second example in all degrees, on the triangulation of the real projective plane
with six vertices: `H_0 ≅ ℤ`, `H_1 ≅ ℤ/2` and `H_2 = 0`. -/
theorem singularHomologyB_hemiIcosahedron :
    Nonempty ((singularHomologyB ℤ 0).obj (TopCat.of HemiIcosahedron.Space) ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((singularHomologyB ℤ 1).obj (TopCat.of HemiIcosahedron.Space) ≃ₗ[ℤ] ZMod 2) ∧
        Subsingleton ((singularHomologyB ℤ 2).obj (TopCat.of HemiIcosahedron.Space)) := by
  have := HemiIcosahedron.pathConnectedSpace
  exact ⟨singularHomologyB_zero_of_pathConnected ℤ _,
    HemiIcosahedron.nonempty_homology_one_linearEquiv,
    HemiIcosahedron.subsingleton_homology_of_two_le le_rfl⟩

/-- The coefficients matter: with the integers modulo `2` the second homology of the triangulated
real projective plane has dimension `1`, although `H_2(ℝP²; ℤ) = 0`, so `H_q(X; R)` is not
`H_q(X; ℤ) ⊗ R`. -/
theorem singularHomologyB_two_hemiIcosahedron_modTwo :
    Module.finrank (ZMod 2)
      ((singularHomologyB (ZMod 2) 2).obj (TopCat.of HemiIcosahedron.Space)) = 1 := by
  rw [← HemiIcosahedron.finrank_singularHomology_two_zmod_two]
  exact (singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) (B := ModuleCat.of (ZMod 2) (ZMod 2))
      ULift.moduleEquiv 2 HemiIcosahedron.Space).finrank_eq

end ProjectivePlane

end AlgebraicTopology
