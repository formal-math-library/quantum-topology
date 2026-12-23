/-
The cellular chain complex of a regular covering, tensored with the integers over the group
ring, is the cellular chain complex of the base.
-/
import Canon.Lemmas.CWComplex.CyclicCoveringHomology

/-!
# `ℤ ⊗_{ℤ[G]} C_*(E)` is the cellular chain complex of the base

Let `p : E → X` be a quotient covering map, with group `G`, of a CW complex `X`.  The cellular
chain complex `C_*(E)` of the covering space is a complex of free modules over the group ring
`ℤ[G]`, with one basis element for each cell of `X`.  Let `ε : ℤ[G] → ℤ` be the augmentation,
the ring homomorphism that sends every element of `G` to `1`.  The projection `p` induces an
isomorphism of chain complexes from `ℤ ⊗_ε C_*(E)` to the cellular chain complex `C_*(X)` of
the base: the class `1 ⊗ ẽ` of a lifted cell goes to the class of the cell `p ∘ ẽ`.

## Main results

* `Topology.CWComplex.exists_iso_extendScalars_coveringCellularChainComplex`: the isomorphism
  of chain complexes `ℤ ⊗_ε C_*(E) ≅ C_*(X)`, with its values on the lifted cells.
* `Topology.CWComplex.exists_addEquiv_extendScalars_coveringCellularChainComplex`: the same
  degree by degree, as isomorphisms of abelian groups compatible with the differentials.
-/

open CategoryTheory Set Metric AlgebraicTopology

universe u w

namespace Topology.CWComplex

open Topology.RelCWComplex

section Projection

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

omit [TopologicalSpace E] in
/-- A map to a CW complex carries the preimage of each skeleton into the skeleton. -/
private theorem mapsTo_liftedSkeletonLT_id (p : E → X) (n : ℕ) :
    MapsTo p (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT (id : X → X) (univ : Set X) n) :=
  fun _ he => he

/-- The map induced by the projection on cellular chains does not see the action of the
group. -/
private theorem deckMap_filteredChainMap_proj (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (θ : C(E, X)) (hθ : ∀ e, θ e = p e)
    (hθs : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT (id : X → X) (univ : Set X) n)) (n : ℕ) (g : G) :
    deckMap ℤ (univ : Set X) G hp n g ≫
        filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) θ hθs n =
      filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) θ hθs n := by
  have h1 : θ.comp (smulMap G g) = θ :=
    ContinuousMap.ext fun e => (hθ _).trans ((hp g e).trans (hθ e).symm)
  exact (relativeHomology.map_comp ℤ (smulMap G g) θ _ _ _ _ _ _ _ n).symm.trans
    (relativeHomology.map_congr ℤ h1 _ _ _ _ _ _ n)

/-- The map induced by the projection from the cellular chains of the covering space, a module
over the group ring, to the cellular chains of the base, as an additive map. -/
private noncomputable def projChainMap (hp : ∀ (g : G) (e : E), p (g • e) = p e) (θ : C(E, X))
    (hθs : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT (id : X → X) (univ : Set X) n)) (n : ℕ) :
    (equivariantCellularComplex ℤ (univ : Set X) G hp).X n →+
      (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n where
  toFun x := (filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) θ hθs n).hom x
  map_zero' := map_zero _
  map_add' x y := map_add _ x y

/-- The map induced by the projection sends the translate of a chain by a group element to the
image of the chain. -/
private theorem projChainMap_of_smul (hp : ∀ (g : G) (e : E), p (g • e) = p e) (θ : C(E, X))
    (hθ : ∀ e, θ e = p e)
    (hθs : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT (id : X → X) (univ : Set X) n)) (n : ℕ) (g : G)
    (m : (equivariantCellularComplex ℤ (univ : Set X) G hp).X n) :
    projChainMap hp θ hθs n (MonoidAlgebra.of ℤ G g • m) = projChainMap hp θ hθs n m := by
  have h1 : (MonoidAlgebra.of ℤ G g • m : (deckRepresentation ℤ (univ : Set X) G hp n).asModule) =
      (deckMap ℤ (univ : Set X) G hp n g).hom m :=
    ((deckRepresentation ℤ (univ : Set X) G hp n).asModuleEquiv_symm_map_rho g m).symm
  refine (congrArg (projChainMap hp θ hθs n) h1).trans ?_
  exact congrArg (fun φ => φ.hom m) (deckMap_filteredChainMap_proj hp θ hθ hθs n g)

/-- The map induced by the projection is semilinear along a ring homomorphism `ε : ℤ[G] → ℤ`
that sends every group element to `1`. -/
private theorem projChainMap_smul (hp : ∀ (g : G) (e : E), p (g • e) = p e) (θ : C(E, X))
    (hθ : ∀ e, θ e = p e)
    (hθs : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT (id : X → X) (univ : Set X) n))
    (ε : MonoidAlgebra ℤ G →+* ℤ) (hε : ∀ g : G, ε (MonoidAlgebra.of ℤ G g) = 1) (n : ℕ)
    (s : MonoidAlgebra ℤ G) (m : (equivariantCellularComplex ℤ (univ : Set X) G hp).X n) :
    projChainMap hp θ hθs n (s • m) = ε s • projChainMap hp θ hθs n m := by
  induction s using MonoidAlgebra.induction_on with
  | of g => rw [hε, one_smul, projChainMap_of_smul hp θ hθ hθs n g m]
  | add x y hx hy =>
    rw [add_smul, map_add, hx, hy, map_add]
    exact (add_zsmul (projChainMap hp θ hθs n m) (ε x) (ε y)).symm
  | smul z x hx =>
    rw [smul_assoc, map_zsmul, hx, map_zsmul, smul_eq_mul]
    exact (mul_zsmul (projChainMap hp θ hθs n m) z (ε x)).symm

end Projection

section Covering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- In every degree, `ℤ ⊗_ε C_n(E)` is the group of cellular `n`-chains of the base: the map
induced by the projection is an isomorphism. -/
private theorem exists_iso_extendScalars_X (hp : IsQuotientCoveringMap p G)
    (ε : MonoidAlgebra ℤ G →+* ℤ) (hε : ∀ g : G, ε (MonoidAlgebra.of ℤ G g) = 1) (n : ℕ) :
    haveI := hp.toContinuousConstSMul
    ∃ F : (ExtendScalars.functor ε).obj
          ((equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g).X n) ≅
        (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n,
      ∀ m, F.hom.hom (ExtendScalars.mk ε m) =
        projChainMap (fun g _ => hp.map_smul g) ⟨p, hp.continuous⟩
          (mapsTo_liftedSkeletonLT_id p) n m := by
  have := hp.toContinuousConstSMul
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨B, hB⟩ := exists_basis_equivariantCellularComplex ℤ hp f n
  obtain ⟨B', hB'⟩ := exists_basis_cellularChainComplex_id ℤ (univ : Set X) n
  obtain ⟨F, hF1, hF2⟩ := ExtendScalars.exists_addEquiv_of_basis ε (RingEquiv.refl ℤ) B B'
    (projChainMap (fun g _ => hp.map_smul g) ⟨p, hp.continuous⟩ (mapsTo_liftedSkeletonLT_id p) n)
    (fun s m => (projChainMap_smul (fun g _ => hp.map_smul g) ⟨p, hp.continuous⟩ (fun _ => rfl)
      (mapsTo_liftedSkeletonLT_id p) ε hε n s m).trans (int_smul_eq_zsmul _ _ _).symm)
    fun i => by
      rw [hB, hB' i ((⟨p, hp.continuous⟩ : C(E, X)).comp (f.lift n i)) fun x => f.apply_lift n i x]
      refine filteredChainMap_cellClass ℤ p (id : X → X) (univ : Set X) (univ : Set X)
        ⟨p, hp.continuous⟩ _ n (f.lift n i) (fun x => ?_) (fun x hx => ?_)
      · unfold liftedSkeletonLT
        rw [mem_preimage, Nat.cast_add_one, f.apply_lift]
        exact closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩
      · unfold liftedSkeletonLT
        rw [mem_preimage, f.apply_lift]
        exact (map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)
  let L : (ExtendScalars.functor ε).obj
        ((equivariantCellularComplex ℤ (univ : Set X) G fun g _ => hp.map_smul g).X n) ≃ₗ[ℤ]
      (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n :=
    { F with map_smul' := hF2 }
  exact ⟨L.toModuleIso, hF1⟩

/-- **`ℤ ⊗_{ℤ[G]} C_*(E)` is the cellular chain complex of the base.**  Let `p : E → X` be a
quotient covering map, with group `G`, of a CW complex, and let `ε : ℤ[G] → ℤ` be a ring
homomorphism that sends every element of `G` to `1`, the augmentation.  Then the complex
`ℤ ⊗_ε C_*(E)`, obtained from the cellular chain complex of the covering by extension of scalars
along `ε`, is isomorphic to the cellular chain complex of `X`.  The isomorphism is induced by
the projection: for a cell `c` of `E`, a map of the closed `n`-ball into the preimage of the
`n`-skeleton that carries the sphere into the preimage of the `(n - 1)`-skeleton, it sends
`1 ⊗ c` to the cellular chain of the cell `p ∘ c` of `X`. -/
theorem exists_iso_extendScalars_coveringCellularChainComplex (hp : IsQuotientCoveringMap p G)
    (ε : MonoidAlgebra ℤ G →+* ℤ) (hε : ∀ g : G, ε (MonoidAlgebra.of ℤ G g) = 1) :
    haveI := hp.toContinuousConstSMul
    ∃ Φ : ExtendScalars.complex ε (coveringCellularChainComplex hp) ≅
        cellularChainComplexB ℤ (id : X → X) (univ : Set X),
      ∀ (n : ℕ) (c : C(closedBall (0 : Fin n → ℝ) 1, E)),
        (∀ x, c x ∈ liftedSkeletonLT p (univ : Set X) (n + 1)) →
        (∀ x : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
          c x ∈ liftedSkeletonLT p (univ : Set X) n) →
        (Φ.hom.f n).hom (ExtendScalars.mk ε
            (equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n c)) =
          cellClass ℤ (id : X → X) (univ : Set X) n ((⟨p, hp.continuous⟩ : C(E, X)).comp c) := by
  have := hp.toContinuousConstSMul
  choose F hF using fun n => exists_iso_extendScalars_X hp ε hε n
  have hd : ∀ n (m : (equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g).X (n + 1)),
      projChainMap (fun g _ => hp.map_smul g) ⟨p, hp.continuous⟩ (mapsTo_liftedSkeletonLT_id p) n
          (((equivariantCellularComplex ℤ (univ : Set X) G
            fun g _ => hp.map_smul g).d (n + 1) n).hom m) =
        ((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d (n + 1) n).hom
          (projChainMap (fun g _ => hp.map_smul g) ⟨p, hp.continuous⟩
            (mapsTo_liftedSkeletonLT_id p) (n + 1) m) := by
    intro n m
    refine (congrArg (projChainMap (fun g _ => hp.map_smul g) ⟨p, hp.continuous⟩
      (mapsTo_liftedSkeletonLT_id p) n)
      (equivariantCellularComplex_d_hom_apply ℤ (univ : Set X) G _ n m)).trans ?_
    refine Eq.trans ?_ (congrArg (fun φ => φ.hom (projChainMap (fun g _ => hp.map_smul g)
      ⟨p, hp.continuous⟩ (mapsTo_liftedSkeletonLT_id p) (n + 1) m))
      (cellularChainComplex_dB ℤ (id : X → X) (univ : Set X) n).symm)
    exact congrArg (fun φ => φ.hom m)
      (cellularDifferential_filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X)
        ⟨p, hp.continuous⟩ (mapsTo_liftedSkeletonLT_id p) n)
  have comm : ∀ n, (F (n + 1)).hom ≫
        (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d (n + 1) n =
      (ExtendScalars.functor ε).map ((equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g).d (n + 1) n) ≫ (F n).hom := by
    intro n
    refine ModuleCat.hom_ext (ExtendScalars.hom_ext ε fun m => ?_)
    change ((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d (n + 1) n).hom
        ((F (n + 1)).hom.hom (ExtendScalars.mk ε m)) =
      (F n).hom.hom (ExtendScalars.mk ε (((equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g).d (n + 1) n).hom m))
    rw [hF, hF, hd]
  refine ⟨HomologicalComplex.Hom.isoOfComponents F fun i j hij => ?_, fun n c hc hs => ?_⟩
  · obtain rfl : j + 1 = i := hij
    exact comm j
  · refine (hF n _).trans ?_
    exact filteredChainMap_cellClass ℤ p (id : X → X) (univ : Set X) (univ : Set X)
      ⟨p, hp.continuous⟩ (mapsTo_liftedSkeletonLT_id p) n c hc hs

/-- **`ℤ ⊗_{ℤ[G]} C_*(E)` is the cellular chain complex of the base, degree by degree.**  Let
`p : E → X` be a quotient covering map, with group `G`, of a CW complex, and `ε : ℤ[G] → ℤ` a
ring homomorphism that sends every element of `G` to `1`.  There are isomorphisms of abelian
groups `ℤ ⊗_ε C_n(E) ≃ C_n(X)`, one in each degree, that carry the differential
`1 ⊗ ∂` of `ℤ ⊗_ε C_*(E)` to the cellular differential of `X` and send `1 ⊗ c`, for a cell `c`
of `E`, to the cellular chain of the cell `p ∘ c` of `X`. -/
theorem exists_addEquiv_extendScalars_coveringCellularChainComplex
    (hp : IsQuotientCoveringMap p G) (ε : MonoidAlgebra ℤ G →+* ℤ)
    (hε : ∀ g : G, ε (MonoidAlgebra.of ℤ G g) = 1) :
    haveI := hp.toContinuousConstSMul
    ∃ F : ∀ n, ExtendScalars ε ((coveringCellularChainComplex hp).X n) ≃+
        (cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n,
      (∀ n x, F n (ExtendScalars.map ε ((coveringCellularChainComplex hp).d (n + 1) n).hom x) =
        ((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d (n + 1) n).hom (F (n + 1) x)) ∧
      ∀ (n : ℕ) (c : C(closedBall (0 : Fin n → ℝ) 1, E)),
        (∀ x, c x ∈ liftedSkeletonLT p (univ : Set X) (n + 1)) →
        (∀ x : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
          c x ∈ liftedSkeletonLT p (univ : Set X) n) →
        F n (ExtendScalars.mk ε
            (equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n c)) =
          cellClass ℤ (id : X → X) (univ : Set X) n ((⟨p, hp.continuous⟩ : C(E, X)).comp c) := by
  have := hp.toContinuousConstSMul
  obtain ⟨Φ, hΦ⟩ := exists_iso_extendScalars_coveringCellularChainComplex hp ε hε
  refine ⟨fun n => ((HomologicalComplex.eval _ _ n).mapIso Φ).toLinearEquiv.toAddEquiv,
    fun n x => ?_, hΦ⟩
  exact congrArg (fun φ => φ.hom x) (Φ.hom.comm (n + 1) n).symm

end Covering

end Topology.CWComplex
