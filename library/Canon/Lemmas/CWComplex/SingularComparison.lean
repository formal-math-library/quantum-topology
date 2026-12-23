import Canon.Lemmas.Algebra.Homology.FreeComparison
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# The cellular chains of a covering inside its singular chains

Let `p : E → X` be a regular covering, with group `G`, of a finite-dimensional CW complex.  The
singular chains of `E` are a complex of modules over the group algebra, and the cellular chain
complex maps to it by an equivariant chain map which is bijective on homology: the image of a
cell is a chain of its skeleton representing the cell modulo the skeleton below.  So the cellular
complexes of two CW structures on `X` are homotopy equivalent over the group algebra, without
cellular approximation.

## Main results

* `Topology.RelCWComplex.equivariantSingularComplex`: singular chains over the group algebra.
* `Topology.RelCWComplex.exists_chainMap_equivariantSingularComplex`: the comparison map.
-/

open CategoryTheory Limits Set AlgebraicTopology

universe u v w

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map induced on singular chains by an injective continuous map is injective. -/
theorem injective_singularChainMap_f (f : C(X, Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((singularChainMap R f).f n).hom := by
  set F := (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk n))
  have hF : Function.Injective F := fun a b h => by
    apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
    refine ContinuousMap.ext fun z => hf ?_
    exact congrArg (fun c => TopCat.toSSetObjEquiv (TopCat.of Y) _ c z) h
  have key : (singularChainLinearEquivFinsupp R Y n).toLinearMap ∘ₗ
      ((singularChainMap R f).f n).hom =
      Finsupp.lmapDomain R R F ∘ₗ (singularChainLinearEquivFinsupp R X n).toLinearMap := by
    refine singularChain_linearMap_ext R fun σ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
    rw [map_singularSimplexChain, singularChainLinearEquivFinsupp_singularSimplexChain,
      singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.mapDomain_single]
  intro a b h
  have h' := congrArg (singularChainLinearEquivFinsupp R Y n) h
  have ha := LinearMap.congr_fun key a
  have hb := LinearMap.congr_fun key b
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply] at ha hb
  rw [ha, hb] at h'
  exact (singularChainLinearEquivFinsupp R X n).injective (Finsupp.mapDomain_injective hF h')

/-- Relative chains are images of chains. -/
private theorem toRelativeChainComplex_f_surjective (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    Function.Surjective ((toRelativeChainComplex R A B h).f n).hom :=
  ((pairShortComplex_shortExact R A B h).map_of_exact
    (HomologicalComplex.eval _ _ n)).moduleCat_surjective_g

end AlgebraicTopology

namespace Topology.RelCWComplex

section Singular

variable (R : Type v) [CommRing R] (E : Type u) [TopologicalSpace E] (G : Type w) [Group G]
  [MulAction G E] [ContinuousConstSMul G E]

/-- The representation of `G` on the singular `n`-chains of a space on which it acts. -/
noncomputable def singularRepresentation (n : ℕ) :
    Representation R G ((singularChainComplexB R E).X n) where
  toFun g := ((singularChainMap R (smulMap G g : C(E, E))).f n).hom
  map_one' := by
    have h : (smulMap G (1 : G) : C(E, E)) = ContinuousMap.id E := by
      ext e
      exact one_smul G e
    rw [h, singularChainMap_id]
    rfl
  map_mul' g g' := by
    have h : (smulMap G (g * g') : C(E, E)) = (smulMap G g).comp (smulMap G g') := by
      ext e
      exact mul_smul g g' e
    rw [h, singularChainMap_comp]
    rfl

/-- The singular chain complex of a space with an action of `G`, as a complex of modules over
the group algebra. -/
noncomputable def equivariantSingularComplex :
    ChainComplex (ModuleCat.{max u v} (MonoidAlgebra R G)) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of (MonoidAlgebra R G) (singularRepresentation R E G n).asModule)
    (fun n => ModuleCat.ofHom
      { toFun := fun x => ((singularChainComplexB R E).d (n + 1) n).hom x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x =>
          Rep.to_Module_monoidAlgebra_map_aux _ _ (singularRepresentation R E G (n + 1))
            (singularRepresentation R E G n) ((singularChainComplexB R E).d (n + 1) n).hom
            (fun g => LinearMap.ext fun x => congrArg (fun f => f.hom x)
              ((singularChainMap R (smulMap G g : C(E, E))).comm (n + 1) n))
            r x })
    (fun n => by
      ext x
      exact congrArg (fun f => f.hom x) ((singularChainComplexB R E).d_comp_d (n + 2) (n + 1) n))

variable {R E G}

/-- An element of the equivariant singular complex as a singular chain. -/
noncomputable def singularChainOf {n : ℕ} (x : (equivariantSingularComplex R E G).X n) :
    (singularChainComplexB R E).X n :=
  (singularRepresentation R E G n).asModuleEquiv x

/-- The differential of the equivariant complex is that of the singular chains. -/
theorem singularChainOf_d {n : ℕ} (x : (equivariantSingularComplex R E G).X (n + 1)) :
    singularChainOf (((equivariantSingularComplex R E G).d (n + 1) n).hom x) =
      ((singularChainComplexB R E).d (n + 1) n).hom (singularChainOf x) := by
  unfold equivariantSingularComplex singularChainOf
  dsimp only
  rw [ChainComplex.of_d]
  rfl

end Singular

section Comparison

variable (R : Type v) [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)]

/-- The inclusion of a lifted skeleton, on singular chains. -/
noncomputable def skeletonChainMap (p : E → X) (n : ℕ) :
    singularChainComplexB R (liftedSkeletonLT p (univ : Set X) n) ⟶ singularChainComplexB R E :=
  singularChainMap R ⟨Subtype.val, continuous_subtype_val⟩

/-- The singular chain `ξ` of `E` carries the cellular chain `c`: it lies in the skeleton of `c`
and represents `c` modulo the skeleton below. -/
def Carries (p : E → X) (n : ℕ) (c : cellularChainGroup R p (univ : Set X) n)
    (ξ : (singularChainComplexB R E).X n) : Prop :=
  ∃ z, ((skeletonChainMap R p (n + 1)).f n).hom z = ξ ∧
    IsCycle R (relativeChainComplex R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) n)) n
      (((toRelativeChainComplex R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) n)).f n).hom
        z) ∧
    cycleClass R (relativeChainComplex R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) n)) n
      (((toRelativeChainComplex R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) n)).f n).hom
        z) = c

variable {R} {p : E → X}

/-- The inclusion of a lifted skeleton factors through the next one. -/
theorem skeletonChainMap_succ (n : ℕ) :
    inclusionChainMap R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) n) ≫
      skeletonChainMap R p (n + 1) = skeletonChainMap R p n := by
  unfold inclusionChainMap skeletonChainMap
  rw [← singularChainMap_comp]
  rfl

theorem skeletonChainMap_succ_apply (n k : ℕ)
    (w : (singularChainComplexB R (liftedSkeletonLT p (univ : Set X) n)).X k) :
    ((skeletonChainMap R p (n + 1)).f k).hom
        (((inclusionChainMap R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) n)).f k).hom w) =
      ((skeletonChainMap R p n).f k).hom w :=
  congrArg (fun f => (f.f k).hom w) (skeletonChainMap_succ n)

theorem injective_skeletonChainMap_f (n k : ℕ) :
    Function.Injective ((skeletonChainMap R p n).f k).hom :=
  injective_singularChainMap_f R _ Subtype.val_injective k

theorem Carries.zero (n : ℕ) : Carries R p n 0 0 :=
  ⟨0, map_zero _, by rw [map_zero]; exact map_zero _,
    by
    rw [map_zero]
    exact cycleClass_zero R n⟩

theorem Carries.add {n : ℕ} {c c' : cellularChainGroup R p (univ : Set X) n}
    {ξ ξ' : (singularChainComplexB R E).X n} (h : Carries R p n c ξ) (h' : Carries R p n c' ξ') :
    Carries R p n (c + c') (ξ + ξ') := by
  obtain ⟨z, rfl, hz, rfl⟩ := h
  obtain ⟨z', rfl, hz', rfl⟩ := h'
  refine ⟨z + z', map_add _ z z', ?_, ?_⟩
  · rw [map_add]
    exact hz.add R n hz'
  · rw [map_add]
    exact cycleClass_add R n _ _ hz hz'

theorem Carries.smul {n : ℕ} (r : R) {c : cellularChainGroup R p (univ : Set X) n}
    {ξ : (singularChainComplexB R E).X n} (h : Carries R p n c ξ) :
    Carries R p n (r • c) (r • ξ) := by
  obtain ⟨z, rfl, hz, rfl⟩ := h
  refine ⟨r • z, map_smul _ r z, ?_, ?_⟩
  · rw [map_smul]
    exact hz.smul R n r
  · rw [map_smul]
    exact cycleClass_smul R n r _ hz

/-- A chain of degree `n + 1` carrying `c` has boundary carrying the boundary of `c`. -/
theorem Carries.boundary {n : ℕ} {c : cellularChainGroup R p (univ : Set X) (n + 1)}
    {ξ : (singularChainComplexB R E).X (n + 1)} (h : Carries R p (n + 1) c ξ) :
    Carries R p n ((cellularDifferential R p (univ : Set X) n).hom c)
      (((singularChainComplexB R E).d (n + 1) n).hom ξ) := by
  obtain ⟨z, rfl, hz, rfl⟩ := h
  have hmem : ((singularChainComplexB R _).d (n + 1) n).hom z ∈
      LinearMap.range ((inclusionChainMap R _ _
        (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))).f n).hom := by
    rw [range_inclusionChainMap_f, LinearMap.mem_ker]
    have h1 := (toRelativeChainComplex R _ _
      (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))).comm (n + 1) n
    exact (congrArg (fun f => f.hom z) h1).symm.trans ((isCycle_succ_iff R n _).1 hz)
  obtain ⟨w, hw⟩ := hmem
  have hwcyc : IsCycle R (singularChainComplexB R _) n w :=
    isCycle_of_map_eq_d R (pairShortComplex_shortExact R _ _
      (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))) n z w hw
  refine ⟨w, ?_, isCycle_map R _ n w hwcyc, ?_⟩
  · rw [← skeletonChainMap_succ_apply, hw]
    exact (congrArg (fun f => f.hom z) ((skeletonChainMap R p (n + 2)).comm (n + 1) n)).symm
  · rw [← relativeHomology.fromAbsolute_cycleClass R _ _ _ n w hwcyc,
      ← relativeHomology.boundary_cycleClass R _ _ _ n z w hw]
    rfl

/-- Every cellular chain is carried. -/
theorem exists_carries (n : ℕ) (c : cellularChainGroup R p (univ : Set X) n) :
    ∃ ξ, Carries R p n c ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass R n c
  obtain ⟨z, rfl⟩ := toRelativeChainComplex_f_surjective R _ _
    (liftedSkeletonLT_subset_succ p (univ : Set X) n) n x
  exact ⟨_, z, rfl, hx, rfl⟩

/-- A cycle carrying a boundary bounds a chain carrying the bounded cellular chain. -/
theorem exists_carries_d_eq
    (hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1))
      (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT_subset_succ p univ n) k))
    {n : ℕ} (c : cellularChainGroup R p (univ : Set X) (n + 1))
    {η : (singularChainComplexB R E).X n}
    (hη : Carries R p n ((cellularDifferential R p (univ : Set X) n).hom c) η)
    (hcyc : IsCycle R (singularChainComplexB R E) n η) :
    ∃ ξ, Carries R p (n + 1) c ξ ∧ ((singularChainComplexB R E).d (n + 1) n).hom ξ = η := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_carries (n + 1) c
  obtain ⟨w₁, hw₁, -, hcl₁⟩ := hξ₀.boundary
  obtain ⟨w₂, rfl, -, hcl₂⟩ := hη
  have hc₁ : IsCycle R (singularChainComplexB R _) n w₁ := by
    cases n with
    | zero => exact isCycle_zero R w₁
    | succ k =>
      refine (isCycle_succ_iff R k _).2 (injective_skeletonChainMap_f (p := p) (k + 2) k ?_)
      refine ((congrArg (fun f => f.hom w₁)
        ((skeletonChainMap R p (k + 2)).comm (k + 1) k)).symm.trans ?_).trans
        (map_zero ((skeletonChainMap R p (k + 2)).f k).hom).symm
      refine (congrArg ((singularChainComplexB R E).d (k + 1) k).hom hw₁).trans ?_
      exact congrArg (fun f => f.hom ξ₀) ((singularChainComplexB R E).d_comp_d (k + 2) (k + 1) k)
  have hc₂ : IsCycle R (singularChainComplexB R _) n w₂ := by
    cases n with
    | zero => exact isCycle_zero R w₂
    | succ k =>
      refine (isCycle_succ_iff R k _).2 (injective_skeletonChainMap_f (p := p) (k + 2) k ?_)
      exact ((congrArg (fun f => f.hom w₂)
        ((skeletonChainMap R p (k + 2)).comm (k + 1) k)).symm.trans
        ((isCycle_succ_iff R k _).1 hcyc)).trans
        (map_zero ((skeletonChainMap R p (k + 2)).f k).hom).symm
  -- the two cycles are homologous in the skeleton
  have hsub : liftedSkeletonLT p (univ : Set X) n ⊆ liftedSkeletonLT p (univ : Set X) (n + 1) :=
    liftedSkeletonLT_subset_succ p univ n
  have h0 : (relativeHomology.fromAbsolute R _ _ hsub n).hom
      (cycleClass R (singularChainComplexB R _) n (w₂ - w₁)) = 0 := by
    rw [cycleClass_sub R n w₂ w₁ hc₂ hc₁, map_sub, sub_eq_zero,
      relativeHomology.fromAbsolute_cycleClass R _ _ hsub n w₂ hc₂,
      relativeHomology.fromAbsolute_cycleClass R _ _ hsub n w₁ hc₁]
    exact hcl₂.trans hcl₁.symm
  obtain ⟨y, hy⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _ hsub n _).1 h0
  have := subsingleton_homology_liftedSkeletonLT R hrel n n le_rfl
  rw [Subsingleton.elim y 0, map_zero, eq_comm,
    cycleClass_eq_zero_iff R n _ (hc₂.sub R n hc₁)] at hy
  obtain ⟨b, hb⟩ := hy
  obtain ⟨z₀, rfl, hz₀, hclz⟩ := hξ₀
  set i := inclusionChainMap R _ _ (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))
  refine ⟨((skeletonChainMap R p (n + 2)).f (n + 1)).hom (z₀ + (i.f (n + 1)).hom b),
    ⟨_, rfl, ?_⟩, ?_⟩
  · have hπ : ((toRelativeChainComplex R _ _
        (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))).f (n + 1)).hom
          ((i.f (n + 1)).hom b) = 0 :=
      congrArg (fun f : singularChainComplexB R _ ⟶ relativeChainComplex R _ _
          (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1)) => (f.f (n + 1)).hom b)
        (inclusionChainMap_toRelativeChainComplex R
          (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1)))
    rw [map_add, hπ, add_zero]
    exact ⟨hz₀, hclz⟩
  · rw [map_add, map_add, skeletonChainMap_succ_apply]
    have hd : ((singularChainComplexB R E).d (n + 1) n).hom
        (((skeletonChainMap R p (n + 1)).f (n + 1)).hom b) =
        ((skeletonChainMap R p (n + 1)).f n).hom (w₂ - w₁) :=
      (congrArg (fun f => f.hom b) ((skeletonChainMap R p (n + 1)).comm (n + 1) n)).trans
        (congrArg ((skeletonChainMap R p (n + 1)).f n).hom hb)
    rw [hd, map_sub, hw₁, add_sub_cancel]

/-- A carried cellular cycle and the singular cycle carrying it have corresponding classes. -/
theorem Carries.isCellularRepresentative {n : ℕ} {c : cellularChainGroup R p (univ : Set X) n}
    {ξ : (singularChainComplexB R E).X n} (h : Carries R p n c ξ)
    (hξ : IsCycle R (singularChainComplexB R E) n ξ) :
    IsCellularRepresentative R p n
      (cycleClass R (cellularChainComplexB R p (univ : Set X)) n c)
      (cycleClass R (singularChainComplexB R E) n ξ) := by
  obtain ⟨z, rfl, -, rfl⟩ := h
  have hz : IsCycle R (singularChainComplexB R _) n z := by
    cases n with
    | zero => exact isCycle_zero R z
    | succ k =>
      refine (isCycle_succ_iff R k _).2 (injective_skeletonChainMap_f (p := p) (k + 2) k ?_)
      exact ((congrArg (fun f => f.hom z)
        ((skeletonChainMap R p (k + 2)).comm (k + 1) k)).symm.trans
        ((isCycle_succ_iff R k _).1 hξ)).trans
        (map_zero ((skeletonChainMap R p (k + 2)).f k).hom).symm
  exact ⟨_, congrArg _ (relativeHomology.fromAbsolute_cycleClass R _ _ _ n z hz),
    homologyMap_cycleClass R _ n z hz⟩

end Comparison

section Equivariant

variable {R : Type v} [CommRing R] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E] {p : E → X}

/-- Translates of carrying chains carry the translates. -/
theorem Carries.deckMap (hp : ∀ (g : G) (e : E), p (g • e) = p e) (g : G) {n : ℕ}
    {c : cellularChainGroup R p (univ : Set X) n} {ξ : (singularChainComplexB R E).X n}
    (h : Carries R p n c ξ) :
    Carries R p n ((deckMap R (univ : Set X) G hp n g).hom c)
      (((singularChainMap R (smulMap G g : C(E, E))).f n).hom ξ) := by
  obtain ⟨z, rfl, hz, rfl⟩ := h
  have hA := mapsTo_smul_liftedSkeletonLT (univ : Set X) G hp g (n + 1)
  have hB := mapsTo_smul_liftedSkeletonLT (univ : Set X) G hp g n
  have hsub := liftedSkeletonLT_subset_succ p (univ : Set X) n
  have h1 : singularChainMap R (restrictPair (smulMap G g : C(E, E)) hA) ≫
      skeletonChainMap R p (n + 1) =
      skeletonChainMap R p (n + 1) ≫ singularChainMap R (smulMap G g : C(E, E)) := by
    unfold skeletonChainMap
    rw [← singularChainMap_comp, ← singularChainMap_comp]
    rfl
  have h2 : ((toRelativeChainComplex R _ _ hsub).f n).hom
      (((singularChainMap R (restrictPair (smulMap G g : C(E, E)) hA)).f n).hom z) =
      ((relativeChainMap R (smulMap G g) hsub hsub hA hB).f n).hom
        (((toRelativeChainComplex R _ _ hsub).f n).hom z) :=
    (congrArg (fun f => (f.f n).hom z)
      (toRelativeChainComplex_relativeChainMap R (smulMap G g) hsub hsub hA hB)).symm
  refine ⟨((singularChainMap R (restrictPair (smulMap G g : C(E, E)) hA)).f n).hom z,
    congrArg (fun f => (f.f n).hom z) h1, ?_, ?_⟩
  · exact (congrArg (IsCycle R _ n) h2).mpr (isCycle_map R _ n _ hz)
  · exact (congrArg (cycleClass R _ n) h2).trans (homologyMap_cycleClass R _ n _ hz).symm

variable (R) [RelCWComplex.FiniteDimensional (univ : Set X)]

/-- **The cellular chains map to the singular chains**: for a regular covering there is an
equivariant chain map which is bijective on homology. -/
theorem exists_chainMap_equivariantSingularComplex (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) :
    ∃ φ : equivariantCellularComplex R (univ : Set X) G (fun g _ => hp.map_smul g) ⟶
        equivariantSingularComplex R E G,
      ChainComplex.InjectiveOnHomology φ ∧ ChainComplex.SurjectiveOnHomology φ := by
  classical
  set D := equivariantCellularComplex R (univ : Set X) G (fun g _ => hp.map_smul g) with hD
  let und : ∀ n, D.X n → cellularChainGroup R p (univ : Set X) n := fun n c =>
    (deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) n).asModuleEquiv c
  have hrel : ∀ n k, k ≠ n → IsZero (relativeHomology R
      (liftedSkeletonLT p (univ : Set X) (n + 1)) (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT_subset_succ p univ n) k) :=
    fun n k hk => (relativeHomology_liftedSkeletonLT_succ R hp f n).1 k hk
  have hund : ∀ n (c : D.X (n + 1)), und n ((D.d (n + 1) n).hom c) =
      (cellularDifferential R p (univ : Set X) n).hom (und (n + 1) c) := fun n c => by
    exact congrArg (deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g)
      n).asModuleEquiv (equivariantCellularComplex_d_hom_apply R (univ : Set X) G
        (fun g _ => hp.map_smul g) n c)
  choose B _ using fun n => exists_basis_equivariantCellularComplex R hp f n
  -- carrying extends from the basis to the module
  have ext : ∀ n (φ : D.X n →ₗ[MonoidAlgebra R G] (equivariantSingularComplex R E G).X n),
      (∀ i, Carries R p n (und n (B n i)) (singularChainOf (φ (B n i)))) →
      ∀ c, Carries R p n (und n c) (singularChainOf (φ c)) := by
    intro n φ hφ c
    have hadd : ∀ a b, Carries R p n (und n a) (singularChainOf (φ a)) →
        Carries R p n (und n b) (singularChainOf (φ b)) →
        Carries R p n (und n (a + b)) (singularChainOf (φ (a + b))) := fun a b ha hb => by
      simp only [und, singularChainOf, map_add]
      exact ha.add hb
    have hsmul : ∀ (r : MonoidAlgebra R G) a, Carries R p n (und n a) (singularChainOf (φ a)) →
        Carries R p n (und n (r • a)) (singularChainOf (φ (r • a))) := by
      intro r
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        intro a ha
        have e₁ : und n (MonoidAlgebra.of R G g • a) =
            deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) n g (und n a) :=
          (Representation.asModuleEquiv_map_smul _ _ _).trans
            (LinearMap.congr_fun (Representation.asAlgebraHom_of _ g) _)
        have e₂ : singularChainOf (MonoidAlgebra.of R G g • φ a) =
            singularRepresentation R E G n g (singularChainOf (φ a)) :=
          (Representation.asModuleEquiv_map_smul _ _ _).trans
            (LinearMap.congr_fun (Representation.asAlgebraHom_of _ g) _)
        rw [map_smul, e₁, e₂]
        exact ha.deckMap (fun g _ => hp.map_smul g) g
      | add r r' hr hr' =>
        intro a ha
        rw [add_smul]
        exact hadd _ _ (hr a ha) (hr' a ha)
      | smul t r hr =>
        intro a ha
        have e₁ : und n ((t • r) • a) = t • und n (r • a) :=
          (Representation.asModuleEquiv_map_smul _ _ _).trans <|
            (LinearMap.congr_fun (map_smul _ t r) _).trans <|
              congrArg (t • ·) (Representation.asModuleEquiv_map_smul
                (deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g) n) r a).symm
        have e₂ : singularChainOf ((t • r) • φ a) = t • singularChainOf (r • φ a) :=
          (Representation.asModuleEquiv_map_smul _ _ _).trans <|
            (LinearMap.congr_fun (map_smul _ t r) _).trans <|
              congrArg (t • ·) (Representation.asModuleEquiv_map_smul
                (singularRepresentation R E G n) r (φ a)).symm
        have h := (hr a ha).smul t
        rw [map_smul] at h
        rw [map_smul, e₁, e₂]
        exact h
    have hmem : c ∈ Submodule.span (MonoidAlgebra R G) (Set.range (B n)) := by
      rw [(B n).span_eq]
      trivial
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hφ i
    | zero =>
      simp only [und, singularChainOf, map_zero]
      exact Carries.zero n
    | add a b _ _ ha hb => exact hadd a b ha hb
    | smul r a _ ha => exact hsmul r a ha
  let Good : ∀ n, (D.X n →ₗ[MonoidAlgebra R G] (equivariantSingularComplex R E G).X n) → Prop :=
    fun n φ => (∀ c, Carries R p n (und n c) (singularChainOf (φ c))) ∧
      ∀ y, ChainComplex.IsChainCycle D n y →
        IsCycle R (singularChainComplexB R E) n (singularChainOf (φ y))
  have base : ∃ φ, Good 0 φ := by
    choose ξ hξ using fun i => exists_carries 0 (und 0 (B 0 i))
    let F : cell (univ : Set X) 0 → (equivariantSingularComplex R E G).X 0 := fun i =>
      ((singularRepresentation R E G 0).asModuleEquiv.symm (ξ i) :)
    refine ⟨(B 0).constr ℕ F, ext 0 _ fun i => ?_, fun y _ => isCycle_zero R _⟩
    have e : singularChainOf ((B 0).constr ℕ F (B 0 i)) = ξ i :=
      (congrArg singularChainOf ((B 0).constr_basis ℕ F i)).trans
        (LinearEquiv.apply_symm_apply _ _)
    exact e.symm ▸ hξ i
  have step : ∀ n (φ : { φ // Good n φ }),
      ∃ φ' : D.X (n + 1) →ₗ[MonoidAlgebra R G] (equivariantSingularComplex R E G).X (n + 1),
        (∀ c, Carries R p (n + 1) (und (n + 1) c) (singularChainOf (φ' c))) ∧
        ∀ c, ((equivariantSingularComplex R E G).d (n + 1) n).hom (φ' c) =
          φ.1 ((D.d (n + 1) n).hom c) := by
    rintro n ⟨φ, hcar, hcyc⟩
    choose ξ hξ hdξ using fun i => exists_carries_d_eq hrel (und (n + 1) (B (n + 1) i))
      (η := singularChainOf (φ ((D.d (n + 1) n).hom (B (n + 1) i))))
      (by rw [← hund]; exact hcar _) (hcyc _ (ChainComplex.isChainCycle_d D n _))
    let F : cell (univ : Set X) (n + 1) → (equivariantSingularComplex R E G).X (n + 1) := fun i =>
      ((singularRepresentation R E G (n + 1)).asModuleEquiv.symm (ξ i) :)
    have e : ∀ i, singularChainOf ((B (n + 1)).constr ℕ F (B (n + 1) i)) = ξ i := fun i =>
      (congrArg singularChainOf ((B (n + 1)).constr_basis ℕ F i)).trans
        (LinearEquiv.apply_symm_apply _ _)
    refine ⟨(B (n + 1)).constr ℕ F, ext (n + 1) _ fun i => ?_, fun c => ?_⟩
    · exact (e i).symm ▸ hξ i
    · refine LinearMap.congr_fun
        (f := ((equivariantSingularComplex R E G).d (n + 1) n).hom ∘ₗ _)
        (g := φ ∘ₗ (D.d (n + 1) n).hom) ((B (n + 1)).ext fun i => ?_) c
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      apply (singularRepresentation R E G n).asModuleEquiv.injective
      refine (singularChainOf_d _).trans ?_
      rw [e i]
      exact hdξ i
  have good_succ : ∀ n (φ : { φ // Good n φ }), Good (n + 1) (step n φ).choose := by
    refine fun n φ => ⟨(step n φ).choose_spec.1, fun y hy => ?_⟩
    refine (isCycle_succ_iff R n _).2 ?_
    rw [← singularChainOf_d, (step n φ).choose_spec.2 y, show (D.d (n + 1) n).hom y = 0 from hy,
      map_zero]
    exact map_zero _
  let seq : ∀ n, { φ // Good n φ } :=
    Nat.rec ⟨base.choose, base.choose_spec⟩ fun n φ => ⟨(step n φ).choose, good_succ n φ⟩
  let Φ : D ⟶ equivariantSingularComplex R E G :=
    { f := fun n => ModuleCat.ofHom (seq n).1
      comm' := by
        intro i j hij
        obtain rfl : j + 1 = i := hij
        exact ModuleCat.hom_ext (LinearMap.ext fun x => (step j (seq j)).choose_spec.2 x) }
  -- the comparison with cellular homology
  have hcell : ∀ n (c : D.X n), ChainComplex.IsChainCycle D n c →
      IsCycle R (cellularChainComplexB R p (univ : Set X)) n (und n c) := by
    rintro (_ | k) c hc
    · exact isCycle_zero R _
    · refine (isCycle_succ_iff R k _).2 ?_
      rw [cellularChainComplex_dB]
      refine (hund k c).symm.trans
        ((congrArg (und k) (show (D.d (k + 1) k).hom c = 0 from hc)).trans ?_)
      exact map_zero _
  have hrep : ∀ n (c : D.X n), ChainComplex.IsChainCycle D n c →
      IsCellularRepresentative R p n
        (cycleClass R (cellularChainComplexB R p (univ : Set X)) n (und n c))
        (cycleClass R (singularChainComplexB R E) n (singularChainOf ((Φ.f n).hom c))) :=
    fun n c hc => ((seq n).2.1 c).isCellularRepresentative ((seq n).2.2 c hc)
  choose e he using fun n => exists_linearEquiv_isCellularRepresentative R hp f n
  refine ⟨Φ, fun n c hc ⟨w, hw⟩ => ?_, fun n r hr => ?_⟩
  · have hzero : cycleClass R (singularChainComplexB R E) n
        (singularChainOf ((Φ.f n).hom c)) = 0 := by
      rw [hw, singularChainOf_d, cycleClass_d]
    have h := (he n _ _).1 (hrep n c hc)
    rw [hzero, LinearEquiv.map_eq_zero_iff,
      cycleClass_eq_zero_iff R n _ (hcell n c hc)] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨((deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g)
      (n + 1)).asModuleEquiv.symm v :), (deckRepresentation R (univ : Set X) G
        (fun g _ => hp.map_smul g) n).asModuleEquiv.injective ?_⟩
    refine (hv.symm.trans ?_).trans (hund n _).symm
    simp only [und, cellularChainComplex_dB]
    exact congrArg _ (LinearEquiv.apply_symm_apply _ v).symm
  · have hr' : IsCycle R (singularChainComplexB R E) n (singularChainOf r) := by
      rcases n with _ | k
      · exact isCycle_zero R _
      · refine (isCycle_succ_iff R k _).2 ?_
        rw [← singularChainOf_d,
          show ((equivariantSingularComplex R E G).d (k + 1) k).hom r = 0 from hr]
        exact map_zero _
    obtain ⟨x, hx, hxa⟩ := exists_cycleClass R n
      ((e n).symm (cycleClass R (singularChainComplexB R E) n (singularChainOf r)))
    obtain ⟨c, rfl⟩ : ∃ c : D.X n, und n c = x := ⟨((deckRepresentation R (univ : Set X) G
      (fun g _ => hp.map_smul g) n).asModuleEquiv.symm x :), LinearEquiv.apply_symm_apply _ _⟩
    have hc : ChainComplex.IsChainCycle D n c := by
      rcases n with _ | k
      · trivial
      · apply (deckRepresentation R (univ : Set X) G (fun g _ => hp.map_smul g)
          k).asModuleEquiv.injective
        refine ((hund k c).trans ?_).trans (map_zero _).symm
        rw [← cellularChainComplex_dB]
        exact (isCycle_succ_iff R k _).1 hx
    have h := (he n _ _).1 (hrep n c hc)
    rw [hxa, LinearEquiv.apply_symm_apply] at h
    obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff R n _ _ hr' ((seq n).2.2 c hc)).1 h
    refine ⟨c, ((singularRepresentation R E G (n + 1)).asModuleEquiv.symm w :), hc,
      (singularRepresentation R E G n).asModuleEquiv.injective ?_⟩
    refine Eq.trans ?_ (map_add (singularRepresentation R E G n).asModuleEquiv _ _).symm
    refine (eq_add_of_sub_eq' hw.symm).trans ?_
    congr 1
    exact ((singularChainOf_d _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ w))).symm

end Equivariant

end Topology.RelCWComplex
