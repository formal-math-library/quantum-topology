/-
The Euler structure of an Euler chain of the triangulated circle which avoids a point.
-/
import Canon.Lemmas.EulerStructure.CircleBall
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.EulerStructure.TriangulatedCircleChain
import Canon.Lemmas.SingularHomology.CellComplement

/-!
# Euler chains of the triangulated circle avoiding a point

On the circle `ℝ / ℤ` triangulated by the boundary of a triangle, an Euler chain whose points are
the barycentres of the simplices and which is carried by the complement of a point `p` of the
first half of an edge, where the singular field points in the direction of increasing angles,
defines the same Euler structure as the chain of the three half-edges running from the midpoint
of each edge to its end point: both are carried by the complement of `p`, which is contractible.

## Main results

* `AlgebraicTopology.exists_d_eq_map_of_d_map_eq_zero`: a singular 1-chain of a contractible
  subspace whose image in the space is a cycle has a bounding image.
* `Manifold.FlatTorus.contractibleSpace_compl_singleton`: the complement of a point of the circle
  is contractible.
* `AbstractSimplicialComplex.mk_eq_mk_hollowTriangleEulerChain`: the Euler structure of such an
  Euler chain.
* `SmoothEulerStructure.apply_zero_pos_of_homologous_torusFrame`: a vector field on the circle
  homologous to the unit field in the direction of increasing angles points in this direction
  everywhere.
-/

universe u

open Set Topology CategoryTheory
open scoped Manifold

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The map induced on singular chains by the inclusion of a subspace is injective. -/
theorem injective_map_subtypeVal (U : Set X) (n : ℕ) :
    Function.Injective ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f n).hom :=
  SingularHomology.chainComplexMap_f_injective (ModuleCat.of ℤ (ULift.{u} ℤ))
    (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))) n
    (SingularHomology.injective_toSSet_map_app _ Subtype.val_injective _)

/-- A singular 1-chain of a contractible subspace whose image in the space has vanishing
boundary has a bounding image. -/
theorem exists_d_eq_map_of_d_map_eq_zero (U : Set X) [ContractibleSpace U]
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X 1)
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f 1).hom c) = 0) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f 1).hom c := by
  refine exists_d_eq_map_of_contractibleSpace ⟨Subtype.val, continuous_subtype_val⟩ c ?_
  apply injective_map_subtypeVal U 0
  rw [map_zero, ← hc]
  have h := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).comm 1 0
  exact (congrArg (fun f => f.hom c) h).symm

/-- The image in the space of a singular chain of a subspace is the image of a singular chain of
any larger subspace. -/
theorem exists_map_eq_of_subset {A U : Set X} (h : A ⊆ U) {n : ℕ}
    (ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥A)).X n) :
    ∃ ζ' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X n,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f n).hom ζ' =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)))).f n).hom ζ := by
  refine ⟨((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Set.inclusion h, continuous_inclusion h⟩ : C(↥A, ↥U)))).f n).hom ζ, ?_⟩
  have hcomp : TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) =
      TopCat.ofHom (⟨Set.inclusion h, continuous_inclusion h⟩ : C(↥A, ↥U)) ≫
        TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) := rfl
  rw [hcomp, Functor.map_comp]
  rfl

end AlgebraicTopology

namespace Manifold.FlatTorus

/-- The flat torus is connected. -/
theorem connectedSpace (d : ℕ) : ConnectedSpace (FlatTorus d) :=
  proj_surjective.connectedSpace continuous_proj

/-- The complement of a point of the circle is contractible: it is an open interval. -/
theorem contractibleSpace_compl_singleton (p : FlatTorus 1) :
    ContractibleSpace ↥({p}ᶜ : Set (FlatTorus 1)) := by
  obtain ⟨θ₀, rfl⟩ := angle_surjective p
  have hmem : ∀ t : Ioo θ₀ (θ₀ + 1), angle (t : ℝ) ∈ ({angle θ₀}ᶜ : Set (FlatTorus 1)) := by
    intro t h
    obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 (mem_singleton_iff.1 h)
    have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith [t.2.2]
    have h2 : (n : ℝ) < 0 := by rw [← hn]; linarith [t.2.1]
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 0 := by exact_mod_cast h2
    omega
  let f : Ioo θ₀ (θ₀ + 1) → ({angle θ₀}ᶜ : Set (FlatTorus 1)) := fun t => ⟨angle t, hmem t⟩
  have hcont : Continuous f := (continuous_angle.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    intro t t' h
    obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 (congrArg Subtype.val h)
    have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith [t.2.2, t'.2.1]
    have h2 : (n : ℝ) < 1 := by rw [← hn]; linarith [t.2.1, t'.2.2]
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero] at hn
    exact Subtype.ext (by linarith)
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨θ', rfl⟩ := angle_surjective q
    have hangle : angle θ' = angle (θ' - ⌊θ' - θ₀⌋) := by
      rw [sub_eq_add_neg, ← Int.cast_neg, angle_add_intCast]
    have h1 : θ₀ ≤ θ' - ⌊θ' - θ₀⌋ := by
      have := Int.floor_le (θ' - θ₀)
      linarith
    have h2 : θ' - ⌊θ' - θ₀⌋ < θ₀ + 1 := by
      have := Int.lt_floor_add_one (θ' - θ₀)
      linarith
    have h3 : θ₀ ≠ θ' - ⌊θ' - θ₀⌋ := by
      intro h
      apply hq
      rw [mem_singleton_iff, hangle, ← h]
    exact ⟨⟨θ' - ⌊θ' - θ₀⌋, lt_of_le_of_ne h1 h3, h2⟩, Subtype.ext hangle.symm⟩
  have hopen : IsOpenMap f := by
    intro V hV
    have h1 : IsOpen (angle '' (Subtype.val '' V)) :=
      isOpenMap_angle _ (isOpen_Ioo.isOpenMap_subtype_val _ hV)
    have h2 : f '' V = Subtype.val ⁻¹' (angle '' (Subtype.val '' V)) := by
      ext q
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hq⟩
        exact ⟨t, ht, Subtype.ext hq⟩
    rw [h2]
    exact h1.preimage continuous_subtype_val
  have : ContractibleSpace (Ioo θ₀ (θ₀ + 1)) :=
    (convex_Ioo θ₀ (θ₀ + 1)).contractibleSpace ⟨θ₀ + 1 / 2, by constructor <;> linarith⟩
  exact ((Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont
    hopen).symm.contractibleSpace

end Manifold.FlatTorus

namespace AbstractSimplicialComplex

open Manifold.FlatTorus Topology.CWComplex AlgebraicTopology

attribute [local instance] hollowTriangleCircleCW finite_hollowTriangleCircleCW

/-- Along the half-edges of the triangulated circle, from the midpoint of an edge to its end
point, the coefficient of the singular field is nowhere positive. -/
theorem circleProfile_hollowTriangleHalfEdge_nonpos (j : Fin 3) (w : stdSimplex ℝ (Fin 2)) :
    circleProfile (hollowTriangleHalfEdge j w) ≤ 0 := by
  have h0 : 0 ≤ (w : Fin 2 → ℝ) 1 := w.2.1 1
  have h1 : (w : Fin 2 → ℝ) 1 ≤ 1 := by
    have h := w.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => w.2.1 i) (Finset.mem_univ (1 : Fin 2))
  show circleProfile (angle ((((j + 1 : Fin 3) : ℕ) + (1 + (w : Fin 2 → ℝ) 1) / 2) / 3)) ≤ 0
  rw [circleProfile_angle]
  have h3 : 3 * ((((j + 1 : Fin 3) : ℕ) + (1 + (w : Fin 2 → ℝ) 1) / 2) / 3) =
      (1 + (w : Fin 2 → ℝ) 1) / 2 + (((j + 1 : Fin 3) : ℕ) : ℝ) := by ring
  rw [h3, Int.fract_add_natCast]
  rcases h1.lt_or_eq with h1 | h1
  · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    have ha : 0 ≤ (1 + (w : Fin 2 → ℝ) 1) / 2 * (1 - (1 + (w : Fin 2 → ℝ) 1) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hb : 1 - 2 * ((1 + (w : Fin 2 → ℝ) 1) / 2) ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos ha hb
    linarith
  · rw [h1]
    norm_num

/-- On the triangulated circle, an Euler chain whose points are the barycentres of the simplices
and which is carried by a set missing a point `p` where the coefficient of the singular field is
positive defines the same Euler structure as the chain of the three half-edges running from the
midpoints of the edges to their end points. -/
theorem mk_eq_mk_hollowTriangleEulerChain {ξ : EulerChain (Manifold.FlatTorus 1)}
    (hpt : ξ.point = hollowTriangleEulerChain.point) {p : Manifold.FlatTorus 1}
    (hp : 0 < circleProfile p) {A : Set (Manifold.FlatTorus 1)} (hA : p ∉ A)
    (hξ : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥A)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Manifold.FlatTorus 1)))).f 1).hom ζ =
        ξ.chain) :
    EulerStructure.mk ξ = EulerStructure.mk hollowTriangleEulerChain := by
  refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range hpt ?_)
  have := contractibleSpace_compl_singleton p
  obtain ⟨ζ, hζ⟩ := hξ
  obtain ⟨ζ', hζ'⟩ := exists_map_eq_of_subset (U := ({p}ᶜ : Set (Manifold.FlatTorus 1)))
    (fun q hq => fun h => hA (mem_singleton_iff.1 h ▸ hq)) ζ
  obtain ⟨η, hη⟩ := exists_map_eq_sum_simplexChain ({p}ᶜ : Set (Manifold.FlatTorus 1))
    hollowTriangleHalfEdge (fun j => by
      rintro _ ⟨w, rfl⟩ h
      have h2 := circleProfile_hollowTriangleHalfEdge_nonpos j w
      rw [mem_singleton_iff.1 h] at h2
      linarith)
  have hchain : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥({p}ᶜ : Set (Manifold.FlatTorus 1)), Manifold.FlatTorus 1)))).f 1).hom (ζ' - η) =
      ξ.chain - hollowTriangleEulerChain.chain := by
    rw [map_sub, hζ', hζ, hη]
    rfl
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_d_map_eq_zero ({p}ᶜ : Set (Manifold.FlatTorus 1))
    (ζ' - η) (by rw [hchain, map_sub, ξ.d_chain, hollowTriangleEulerChain.d_chain, hpt, sub_self])
  exact ⟨w, hw.trans hchain⟩

end AbstractSimplicialComplex

namespace SmoothEulerStructure

open Manifold.FlatTorus

/-- On the circle, a vector field homologous to the unit field in the direction of increasing
angles points in this direction at every point: its coefficient is positive. -/
theorem apply_zero_pos_of_homologous_torusFrame
    {u : ∀ q : Manifold.FlatTorus 1, TangentSpace (𝓡 1) q}
    (h : Homologous (𝓡 1) u (torusFrame (0 : Fin 1))) (p : Manifold.FlatTorus 1) :
    0 < (show EuclideanSpace ℝ (Fin 1) from u p) 0 := by
  have hne : angle 0 ≠ angle (1 / 2) := by
    intro h0
    obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 h0
    have h1 : (0 : ℝ) < n := by rw [← hn]; norm_num
    have h2 : (n : ℝ) < 1 := by rw [← hn]; norm_num
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  obtain ⟨x, hx⟩ : ∃ x : Manifold.FlatTorus 1, p ≠ x := by
    by_cases hp : p = angle 0
    · exact ⟨angle (1 / 2), hp ▸ hne⟩
    · exact ⟨angle 0, hp⟩
  have := connectedSpace 1
  obtain ⟨F, hF, hF', hF''⟩ := h x
  have hp : p ∈ connectedComponent x \ {x} :=
    ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ p, hx⟩
  have h1 : ContinuousOn (fun t : ℝ =>
      (⟨p, F t p⟩ : TangentBundle (𝓡 1) (Manifold.FlatTorus 1))) (Icc 0 1) :=
    hF.comp (f := fun t : ℝ => (t, p)) (by fun_prop) fun t ht => ⟨ht, hp⟩
  have h2 : ContinuousOn (fun t : ℝ => (show EuclideanSpace ℝ (Fin 1) from F t p)) (Icc 0 1) :=
    Manifold.continuousOn_tangent_const_base_iff.1 h1
  have h3 : ContinuousOn (fun t : ℝ => (show EuclideanSpace ℝ (Fin 1) from F t p) 0)
      (Icc 0 1) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn h2
  by_contra hneg
  rw [not_lt] at hneg
  have h0 : (show EuclideanSpace ℝ (Fin 1) from F 0 p) 0 ≤ 0 := by
    rw [(hF'' p hp).1]
    exact hneg
  have h1' : (0 : ℝ) ≤ (show EuclideanSpace ℝ (Fin 1) from F 1 p) 0 := by
    rw [(hF'' p hp).2, torusFrame_apply]
    simp
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one h3 ⟨h0, h1'⟩
  refine (hF' t ht p hp).1 ?_
  show (show EuclideanSpace ℝ (Fin 1) from F t p) = 0
  ext i
  fin_cases i
  exact ht0

end SmoothEulerStructure
