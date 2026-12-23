import Canon.AlgebraicTopology.TQFT.Extended.ChainLevel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

open CategoryTheory MonoidalCategory ClosedOrientedManifold ChainComplex Simplicial
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v

variable {n : ℕ} {C : OrientedBordismCategory.{u} n} {S : DisjointUnionMonoidal C} {W : Type u}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {hW : ¬ FiniteDimensional ℝ W}

namespace ContinuousChainTFT

variable {k : Type v} [Field k] {T : TopologicalBordismCategory C W hW}
  {Ch : TopologicalChainCategory k} (Z : ContinuousChainTFT k S T Ch)

/-- A unit point of `Hom(M, M)` goes to the vertex of the identity chain map of `Z(M)`.
Catalogue: qt-def-chain-complex-valued-tft-as-a-continuous-symmetric-monoidal. -/
theorem homIso_mapHom_id (M : ClosedOrientedManifold.{u} n)
    (p : (𝟙_ TopCat.{u + 1} : TopCat.{u + 1})) :
    (Ch.homIso _ _).hom (Z.mapHom M M (T.enriched.id M p)) =
      eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (𝟙 (Z.obj M))) := by
  rw [Z.map_id]
  exact Ch.homIso_id _

/-- `π₀ Z` factors through bordism classes: points of `Hom(M, N)` in the same class go to the same
path component of `K(Map(Z M, Z N))`.
Catalogue: qt-def-chain-complex-valued-tft-as-a-continuous-symmetric-monoidal. -/
theorem joined_of_toClass_eq (M N : ClosedOrientedManifold.{u} n) (p q : T.enriched.Hom M N)
    (h : (T.homEquiv M N p).toClass hW = (T.homEquiv M N q).toClass hW) :
    Joined ((Ch.homIso _ _).hom (Z.mapHom M N p)) ((Ch.homIso _ _).hom (Z.mapHom M N q)) := by
  have hp := Z.joined_vertex M N p
  have hq := Z.joined_vertex M N q
  rw [h] at hp
  exact hp.trans hq.symm

/-- `π₀ Z` is symmetric monoidal up to homotopy: for `r ∈ Hom(M ⊔ M', N ⊔ N')` in the class
`[p] ⊗ [q]`, `Z(r)` lies in the path component of the vertex of `Z[[p] ⊗ [q]]`, a chain map chain
homotopic to `μ ∘ (Z[p] ⊗ Z[q]) ∘ μ⁻¹`.
Catalogue: qt-def-chain-complex-valued-tft-as-a-continuous-symmetric-monoidal. -/
theorem joined_vertex_tensorHom (M N M' N' : S.Cob) (p : T.enriched.Hom M N)
    (q : T.enriched.Hom M' N') (r : T.enriched.Hom (M ⊗ M' : S.Cob) (N ⊗ N' : S.Cob))
    (h : @Eq ((M ⊗ M' : S.Cob) ⟶ (N ⊗ N' : S.Cob)) ((T.homEquiv _ _ r).toClass hW)
      (((T.homEquiv M N p).toClass hW : M ⟶ N) ⊗ₘ ((T.homEquiv M' N' q).toClass hW : M' ⟶ N'))) :
    Joined ((Ch.homIso _ _).hom (Z.mapHom _ _ r)) (eilenbergMacLaneSpace.vertex
      (internalHom.cycleOfHom (Z.chainMap (((T.homEquiv M N p).toClass hW : M ⟶ N) ⊗ₘ
        ((T.homEquiv M' N' q).toClass hW : M' ⟶ N'))))) ∧
    Nonempty (Homotopy (Z.chainMap (((T.homEquiv M N p).toClass hW : M ⟶ N) ⊗ₘ
        ((T.homEquiv M' N' q).toClass hW : M' ⟶ N')))
      ((Z.μ M M').inv ≫ HomologicalComplex.tensorHom
        (Z.chainMap ((T.homEquiv M N p).toClass hW : M ⟶ N))
        (Z.chainMap ((T.homEquiv M' N' q).toClass hW : M' ⟶ N')) ≫ (Z.μ N N').hom)) := by
  refine ⟨?_, ⟨?_⟩⟩
  · have hr := Z.joined_vertex _ _ r
    rw [h] at hr
    exact hr
  · refine ((Homotopy.ofEq (Category.id_comp _).symm).trans
      (((Z.μ M M').homotopyInvHomId.symm.compRight _).trans
        (Homotopy.ofEq (Category.assoc _ _ _)))).trans
      ((Z.μ_natural _ _).symm.compLeft (Z.μ M M').inv)

/-- Degenerate case: a point of `Hom(∅, ∅)` in the class of the empty bordism (the identity of
`∅`) goes to the path component of the vertex of the identity of `Z(∅)`.
Catalogue: qt-def-chain-complex-valued-tft-as-a-continuous-symmetric-monoidal. -/
theorem joined_id_of_toClass_eq_id (p : T.enriched.Hom (𝟙_ S.Cob) (𝟙_ S.Cob))
    (h : (T.homEquiv _ _ p).toClass hW = C.id (𝟙_ S.Cob)) :
    Joined ((Ch.homIso _ _).hom (Z.mapHom _ _ p))
      (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (𝟙 (Z.obj (𝟙_ S.Cob))))) := by
  have hp := Z.joined_vertex _ _ p
  have he := Z.joined_vertex _ _ (T.enriched.id (𝟙_ S.Cob) PUnit.unit)
  have hc : (T.homEquiv _ _ (T.enriched.id (𝟙_ S.Cob) PUnit.unit)).toClass hW =
      C.id (𝟙_ S.Cob) := T.toClass_id _ _
  rw [h] at hp
  have hi := Z.homIso_mapHom_id (𝟙_ S.Cob) PUnit.unit
  rw [hc] at he
  exact hp.trans (by rw [← hi]; exact he.symm)

end ContinuousChainTFT

namespace AlgebraicTopology.singularChains

variable (k : Type (u + 1)) [Field k] {X : Type (u + 1)} [TopologicalSpace X]

open Classical in
/-- The singular `0`-chain `1 · [x]` of a point is nonzero.
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
theorem point_ne_zero (x : X) : point k x ≠ 0 := by
  intro h
  let φ : ∀ _ : TopCat.toSSet.obj (TopCat.of X) _⦋0⦌, ModuleCat.of k k ⟶ ModuleCat.of k k :=
    fun j => if j = TopCat.toSSetObj₀Equiv.symm x then 𝟙 _ else 0
  have h1 : (Limits.Sigma.desc φ).hom (point k x) = 1 := by
    change (Limits.Sigma.ι (fun _ : TopCat.toSSet.obj (TopCat.of X) _⦋0⦌ => ModuleCat.of k k)
      (TopCat.toSSetObj₀Equiv.symm x) ≫ Limits.Sigma.desc φ).hom (1 : k) = 1
    rw [Limits.Sigma.ι_desc]
    simp only [φ, if_pos rfl, ModuleCat.hom_id, LinearMap.id_apply]
  rw [h] at h1
  exact zero_ne_one ((map_zero (Limits.Sigma.desc φ).hom).symm.trans h1)

end AlgebraicTopology.singularChains

namespace TQFT.ChainLevelLift

variable {k : Type (u + 1)} [Field k] {Z : S.Cob ⥤ GradedObject ℤ (ModuleCat.{u + 1} k)}
  [Z.Monoidal] {hZ : ∀ (Y Y' : S.Cob) (B : Cobordism (Y ⊗ Y' : S.Cob) (Y' ⊗ Y : S.Cob)),
    S.IsTwist B → Functor.LaxMonoidal.μ Z Y Y' ≫ Z.map B.toClass =
      (GradedObject.Monoidal.koszulBraiding (Z.obj Y) (Z.obj Y')).hom ≫
        Functor.LaxMonoidal.μ Z Y' Y}
  {ι : ∀ Y : ClosedOrientedManifold.{u} n, Y → W}
  {hι : ∀ Y, Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, W) ∞ (ι Y)}
  (L : TQFT.ChainLevelLift Z hZ ι hι hW)

/-- The chain maps `Z̃(p)`, `Z̃(q)` of two points of `B(M, N)` in the same bordism class induce the
same map `H_i Z̃(M) → H_i Z̃(N)` in every degree (both induce `Z([p])`), although the chain maps
themselves may differ.
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
theorem homologyMap_pointMap_eq_of_toClass_eq (M N : ClosedOrientedManifold.{u} n)
    (p q : BordismClassifyingSpace W (ι M) (ι N) hW) (h : p.toClass hW = q.toClass hW) (i : ℤ) :
    HomologicalComplex.homologyMap (L.pointMap M N p) i =
      HomologicalComplex.homologyMap (L.pointMap M N q) i := by
  rw [← cancel_mono (L.homologyIso N i).hom, L.homologyMap_pointMap, L.homologyMap_pointMap, h]

/-- A point of `B(M, M)` in the class of the identity bordism has a chain map inducing the
identity on `H_i` in every degree.
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
theorem homologyMap_pointMap_of_toClass_eq_id (M : ClosedOrientedManifold.{u} n)
    (p : BordismClassifyingSpace W (ι M) (ι M) hW) (h : p.toClass hW = C.id M) (i : ℤ) :
    HomologicalComplex.homologyMap (L.pointMap M M p) i = 𝟙 _ := by
  rw [← cancel_mono (L.homologyIso M i).hom, L.homologyMap_pointMap, h]
  erw [CategoryTheory.Functor.map_id]
  rw [GradedObject.categoryOfGradedObjects_id, Category.comp_id, Category.id_comp]

/-- On homology the point maps compose: for `r ∈ B(M, P)` in the class of the composite of
`p ∈ B(M, N)` and `q ∈ B(N, P)`, `H_i(Z̃(r)) = H_i(Z̃(q)) ∘ H_i(Z̃(p))` in every degree (on chains
`Z̃(r)` and `Z̃(q) ∘ Z̃(p)` need not agree).
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
theorem homologyMap_pointMap_of_toClass_eq_comp (M N P : ClosedOrientedManifold.{u} n)
    (p : BordismClassifyingSpace W (ι M) (ι N) hW) (q : BordismClassifyingSpace W (ι N) (ι P) hW)
    (r : BordismClassifyingSpace W (ι M) (ι P) hW)
    (h : r.toClass hW = C.comp (p.toClass hW) (q.toClass hW)) (i : ℤ) :
    HomologicalComplex.homologyMap (L.pointMap M P r) i =
      HomologicalComplex.homologyMap (L.pointMap M N p) i ≫
        HomologicalComplex.homologyMap (L.pointMap N P q) i := by
  rw [← cancel_mono (L.homologyIso P i).hom, Category.assoc, L.homologyMap_pointMap,
    L.homologyMap_pointMap, ← Category.assoc, L.homologyMap_pointMap, Category.assoc, h]
  erw [CategoryTheory.Functor.map_comp]
  rfl

/-- In degree `0`, `γ` is determined by the point maps: points with the same chain map `Z̃(p)`
have the same `γ(1 · [p])`.
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
theorem γ_point_eq_of_pointMap_eq (M N : ClosedOrientedManifold.{u} n)
    (p q : BordismClassifyingSpace W (ι M) (ι N) hW) (h : L.pointMap M N p = L.pointMap M N q) :
    ((L.γ M N).f 0).hom (AlgebraicTopology.singularChains.point k p) =
      ((L.γ M N).f 0).hom (AlgebraicTopology.singularChains.point k q) := by
  rw [L.γ_point, L.γ_point, h]

/-- Degenerate case: for non-cobordant ends `B(M, N)` is empty, so are its singular chains, and
`γ = 0`.
Catalogue: qt-def-chain-level-lift-of-a-topological-field-theory-condition-iii. -/
theorem γ_eq_zero_of_isEmpty (M N : ClosedOrientedManifold.{u} n)
    (h : IsEmpty (CobordismClass M N)) : L.γ M N = 0 := by
  have hB : IsEmpty (BordismClassifyingSpace W (ι M) (ι N) hW) := ⟨fun p => h.false (p.toClass hW)⟩
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  exact Limits.Sigma.hom_ext (f := fun _ : TopCat.toSSet.obj
      (TopCat.of (BordismClassifyingSpace W (ι M) (ι N) hW)) _⦋i⦌ => ModuleCat.of k k) _ _
    fun σ => (hB.false (TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj _).map (SimplexCategory.const ⦋0⦌ ⦋i⦌ 0).op σ))).elim

end TQFT.ChainLevelLift

