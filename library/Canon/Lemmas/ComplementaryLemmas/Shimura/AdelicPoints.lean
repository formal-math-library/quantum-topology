/-
The group of adelic points of an algebraic group is locally compact.
-/
import Canon.AlgebraicGeometry.Shimura.Variety
import Canon.Lemmas.ComplementaryLemmas.Shimura.FiniteAdeles
import Canon.Lemmas.ComplementaryLemmas.Shimura.TotallyDisconnectedQuotient

/-!
# The adelic points of an algebraic group

Let `G ⊆ GL(V)` be an algebraic group over `ℚ`. The group `P = G(ℝ) × G(𝔸_f)` is locally compact and
Hausdorff, and its neutral component is that of `G(ℝ)`, because the finite adeles are totally
disconnected. So a closed normal subgroup `N` of `P` that contains `G(ℚ)` and the neutral component
of `G(ℝ)` contains every `g` whose class lies in the connected component of the neutral class in
`G(ℚ)\P`.

* `ComplementaryLemmas.AdelicPoints.isClosed_points`: the points of an algebraic group are closed.
* `ComplementaryLemmas.AdelicPoints.locallyCompactSpace_adelicPoints`: `P` is locally compact.
* `ComplementaryLemmas.AdelicPoints.connectedComponentOfOne_adelicPoints_le`: the neutral component of `P`
  lies in that of `G(ℝ)`.
* `ComplementaryLemmas.AdelicPoints.mem_of_mem_connectedComponent`,
  `ComplementaryLemmas.AdelicPoints.mem_of_forall_connectedComponent_smul`: `N` contains the elements that
  fix the component of the neutral class, so those that act trivially on the components.
-/

open LinearMap LinearMap.GeneralLinearGroup Module.Free ShimuraDatum
open TensorProduct Topology Set
open scoped IsDedekindDomain.FiniteAdeleRing LinearMap.GeneralLinearGroup

noncomputable section

namespace ComplementaryLemmas.AdelicPoints

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

section GeneralLinearGroup

variable (V) (A : Type) [CommRing A] [Algebra ℚ A] [TopologicalSpace A]

open scoped Classical in
/-- `GL(A ⊗ V)` is homeomorphic to the group of invertible matrices. -/
def homeomorphGL : GeneralLinearGroup A (A ⊗[ℚ] V) ≃ₜ GL (ChooseBasisIndex ℚ V) A :=
  (toMatrixGL A).toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

/-- `GL(A ⊗ V)` is a Hausdorff space if `A` is one. -/
theorem t2Space_generalLinearGroup [T2Space A] : T2Space (GeneralLinearGroup A (A ⊗[ℚ] V)) := by
  classical
  exact (homeomorphGL V A).symm.t2Space

/-- `GL(A ⊗ V)` is totally disconnected if `A` is. -/
theorem totallyDisconnectedSpace_generalLinearGroup [TotallyDisconnectedSpace A] :
    TotallyDisconnectedSpace (GeneralLinearGroup A (A ⊗[ℚ] V)) := by
  classical
  have : TotallyDisconnectedSpace (Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A) :=
    inferInstanceAs (TotallyDisconnectedSpace (ChooseBasisIndex ℚ V → ChooseBasisIndex ℚ V → A))
  exact ⟨isTotallyDisconnected_of_image
    (Units.continuous_val.comp (homeomorphGL V A).continuous).continuousOn
    (Units.val_injective.comp (homeomorphGL V A).injective)
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- `GL(A ⊗ V)` is locally compact if `A` is. -/
theorem locallyCompactSpace_generalLinearGroup [IsTopologicalRing A] [T2Space A]
    [LocallyCompactSpace A] : LocallyCompactSpace (GeneralLinearGroup A (A ⊗[ℚ] V)) := by
  classical
  have : LocallyCompactSpace (Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A) :=
    inferInstanceAs (LocallyCompactSpace (ChooseBasisIndex ℚ V → ChooseBasisIndex ℚ V → A))
  exact (Units.isClosedEmbedding_embedProduct.comp
    (homeomorphGL V A).isClosedEmbedding).locallyCompactSpace

variable {V}

omit [TopologicalSpace A] in
open scoped Classical in
/-- The entries of the matrix of `g`. -/
theorem toMatrixGL_apply (g : GeneralLinearGroup A (A ⊗[ℚ] V)) (i j : ChooseBasisIndex ℚ V) :
    (toMatrixGL A g : Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A) i j =
      coord A g (i, j) := by
  have h : (toMatrixGL A g : Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A) =
      LinearMap.toMatrix' ((congrLinearEquiv
        (Algebra.TensorProduct.basis A (chooseBasis ℚ V)).equivFun g : GeneralLinearGroup A _) :
          Module.End A _) := rfl
  rw [h, LinearMap.toMatrix'_apply, congrLinearEquiv_apply]
  simp [coord, Module.Basis.equivFun_symm_apply]

/-- The entries of the matrix of `g` depend continuously on `g`. -/
theorem continuous_coord (ij : ChooseBasisIndex ℚ V × ChooseBasisIndex ℚ V) :
    Continuous fun g : GeneralLinearGroup A (A ⊗[ℚ] V) => coord A g ij := by
  classical
  simp only [← toMatrixGL_apply A _ ij.1 ij.2]
  exact (Units.continuous_val.comp (homeomorphGL V A).continuous).matrix_elem ij.1 ij.2

/-- The points of an algebraic group over a topological ring `A` form a closed subgroup of
`GL(A ⊗ V)`. -/
theorem isClosed_points (G : AlgebraicSubgroup ℚ V) [IsTopologicalRing A] [T1Space A] :
    IsClosed (G.points A : Set (GeneralLinearGroup A (A ⊗[ℚ] V))) := by
  have h : (G.points A : Set (GeneralLinearGroup A (A ⊗[ℚ] V))) =
      ⋂ f ∈ G.equations, {g | MvPolynomial.aeval (coord A g) f = 0} := by
    ext g
    simp only [mem_iInter]
    rfl
  rw [h]
  refine isClosed_biInter fun f _ => isClosed_singleton.preimage ?_
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_finsetProd _ fun ij _ => (continuous_coord A ij).pow _)

/-- A continuous homomorphism of rings induces a continuous map of the groups `GL`. -/
theorem continuous_glMap {B : Type} [CommRing B] [Algebra ℚ B] [TopologicalSpace B]
    {f : A →ₐ[ℚ] B} (hf : Continuous f) : Continuous (glMap (V := V) f) := by
  classical
  exact (homeomorphGL V B).symm.continuous.comp
    ((Continuous.units_map _ (continuous_id.matrix_map hf)).comp (homeomorphGL V A).continuous)

end GeneralLinearGroup

variable (G : AlgebraicSubgroup ℚ V)

/-- The real points form a closed subgroup of the complex ones. -/
theorem isClosed_realPoints :
    IsClosed (realPoints G : Set (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))) := by
  have := t2Space_generalLinearGroup V ℂ
  exact (isClosed_points ℂ G).inter
    (isClosed_eq (continuous_glMap ℂ Complex.continuous_conj) continuous_id)

/-- The group `P = G(ℝ) × G(𝔸_f)` is a Hausdorff space. -/
instance t2Space_adelicPoints : T2Space (adelicPoints G) := by
  have := t2Space_generalLinearGroup V ℂ
  have := t2Space_generalLinearGroup V 𝔸ᶠ[ℤ, ℚ]
  infer_instance

/-- The group `P = G(ℝ) × G(𝔸_f)` is locally compact. -/
instance locallyCompactSpace_adelicPoints : LocallyCompactSpace (adelicPoints G) := by
  have := locallyCompactSpace_generalLinearGroup V ℂ
  have := locallyCompactSpace_generalLinearGroup V 𝔸ᶠ[ℤ, ℚ]
  exact ((isClosed_realPoints G).prod (isClosed_points 𝔸ᶠ[ℤ, ℚ] G)).isClosedEmbedding_subtypeVal
    |>.locallyCompactSpace

/-- The neutral component of `G(ℝ) × G(𝔸_f)` lies in that of `G(ℝ)`. -/
theorem connectedComponentOfOne_adelicPoints_le :
    Subgroup.connectedComponentOfOne (adelicPoints G) ≤
      (((Subgroup.connectedComponentOfOne (realPoints G)).map (realPoints G).subtype).prod
        ⊥).subgroupOf (adelicPoints G) := by
  have := totallyDisconnectedSpace_generalLinearGroup V 𝔸ᶠ[ℤ, ℚ]
  intro g hg
  have h₁ : Continuous fun x : adelicPoints G => (⟨x.1.1, x.2.1⟩ : realPoints G) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have h₂ : Continuous fun x : adelicPoints G => x.1.2 := continuous_snd.comp continuous_subtype_val
  refine ⟨⟨_, h₁.mapsTo_connectedComponent 1 hg, rfl⟩, ?_⟩
  have h := h₂.mapsTo_connectedComponent 1 hg
  rwa [connectedComponent_eq_singleton] at h

/-- A closed normal subgroup `N` of `P = G(ℝ) × G(𝔸_f)` that contains the neutral component of
`G(ℝ)` and the rational points contains every `g` whose class lies in the connected component of the
neutral class in the space of cosets of the rational points. -/
theorem mem_of_mem_connectedComponent {N : Subgroup (adelicPoints G)} [N.Normal]
    (hN : IsClosed (N : Set (adelicPoints G)))
    (hR : (((Subgroup.connectedComponentOfOne (realPoints G)).map (realPoints G).subtype).prod
      ⊥).subgroupOf (adelicPoints G) ≤ N)
    (hQ : ((G.points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod
      (glMap (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ])))).subgroupOf (adelicPoints G) ≤ N) {g : adelicPoints G}
    (hg : (g : adelicPoints G ⧸ ((G.points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod
      (glMap (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ])))).subgroupOf (adelicPoints G)) ∈
        connectedComponent ((1 : adelicPoints G) : _ ⧸ _)) : g ∈ N :=
  TotallyDisconnected.mem_of_mem_connectedComponent hN
    ((connectedComponentOfOne_adelicPoints_le G).trans hR) hQ hg

/-- A closed normal subgroup `N` of `P = G(ℝ) × G(𝔸_f)` that contains the neutral component of
`G(ℝ)` and the rational points contains every `g` that acts trivially on the connected components of
the space of cosets of the rational points. -/
theorem mem_of_forall_connectedComponent_smul {N : Subgroup (adelicPoints G)} [N.Normal]
    (hN : IsClosed (N : Set (adelicPoints G)))
    (hR : (((Subgroup.connectedComponentOfOne (realPoints G)).map (realPoints G).subtype).prod
      ⊥).subgroupOf (adelicPoints G) ≤ N)
    (hQ : ((G.points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod
      (glMap (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ])))).subgroupOf (adelicPoints G) ≤ N) {g : adelicPoints G}
    (hg : ∀ x : adelicPoints G ⧸ ((G.points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod
      (glMap (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ])))).subgroupOf (adelicPoints G),
        connectedComponent (g • x) = connectedComponent x) : g ∈ N := by
  have h := hg ((1 : adelicPoints G) : _ ⧸ _)
  refine mem_of_mem_connectedComponent G hN hR hQ (h ▸ ?_)
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  exact mem_connectedComponent

end ComplementaryLemmas.AdelicPoints
