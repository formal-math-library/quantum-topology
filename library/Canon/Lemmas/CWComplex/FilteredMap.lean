/-
Cellular chain maps induced by maps of spaces filtered by the skeleta of two CW complexes.
-/
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# Cellular chain maps of filtered maps

Let `p : E → X` and `p' : E' → Y` be spaces over two CW complexes, filtered by the preimages of
the skeleta.  A continuous map `θ : E → E'` that carries each stage of the first filtration into
the same stage of the second induces a chain map of the cellular chain complexes.  It is used
for the identity of a space with two CW structures, one a subdivision of the other: the
skeleta of the coarse structure lie in the skeleta of the fine one.

## Main results

* `Topology.RelCWComplex.filteredChainMap`: the map induced on cellular chains, a chain map
  `filteredChainComplexMap`; over the group algebra `equivariantFilteredChainComplexMap`.
* `Topology.RelCWComplex.filteredChainMap_cellClass`: the image of the chain of a lifted cell.
* `Topology.RelCWComplex.IsCellularRepresentative.homologyMap_filtered`: the induced map
  on the homology of the cellular complexes corresponds to the map induced on singular
  homology.
-/

open CategoryTheory Limits AlgebraicTopology Set

universe u u' v w

namespace Topology.RelCWComplex

section Map

variable (R : Type v) [CommRing R] {E E' : Type u} {X Y : Type u'} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  (p : E → X) (p' : E' → Y) (C : Set X) {D : Set X} [RelCWComplex C D]
  (C' : Set Y) {D' : Set Y} [RelCWComplex C' D']

/-- The map induced on cellular `n`-chains by a continuous map `θ : E → E'` that carries the
preimages of the skeleta of `C` into the preimages of the skeleta of `C'`. -/
noncomputable def filteredChainMap (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n)) (n : ℕ) :
    cellularChainGroup R p C n ⟶ cellularChainGroup R p' C' n :=
  relativeHomology.map R θ _ _ (hθ (n + 1)) (hθ n) n

/-- The maps induced on cellular chains by a filtered map commute with the cellular
differentials. -/
theorem cellularDifferential_filteredChainMap (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n)) (n : ℕ) :
    cellularDifferential R p C n ≫ filteredChainMap R p p' C C' θ hθ n =
      filteredChainMap R p p' C C' θ hθ (n + 1) ≫ cellularDifferential R p' C' n := by
  have h1 := relativeHomology.boundary_naturality R θ
    (liftedSkeletonLT_subset_succ p C (n + 1)) (liftedSkeletonLT_subset_succ p' C' (n + 1))
    (hθ (n + 2)) (hθ (n + 1)) n
  have h2 := relativeHomology.fromAbsolute_naturality R θ
    (liftedSkeletonLT_subset_succ p C n) (liftedSkeletonLT_subset_succ p' C' n)
    (hθ (n + 1)) (hθ n) n
  exact ((Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h2).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _) h1).trans
      (Category.assoc _ _ _)))))

/-- The chain map of cellular chain complexes induced by a continuous map `θ : E → E'` that
carries the preimages of the skeleta of `C` into the preimages of the skeleta of `C'`. -/
noncomputable def filteredChainComplexMap (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n)) :
    cellularChainComplexB R p C ⟶ cellularChainComplexB R p' C' :=
  ChainComplex.ofHom (filteredChainMap R p p' C C' θ hθ) (fun n => by
    rw [cellularChainComplex_dB, cellularChainComplex_dB]
    exact (cellularDifferential_filteredChainMap R p p' C C' θ hθ n).symm)

/-- A filtered map sends the cellular chain of a cell `g` of `E`, a map of the closed ball into
the `n`-th stage that carries the sphere into the stage before, to the cellular chain of the
cell `θ ∘ g`. -/
theorem filteredChainMap_cellClass (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n)) (n : ℕ)
    (g : C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (hg : ∀ x, g x ∈ liftedSkeletonLT p C (n + 1))
    (hsph : ∀ x : Metric.closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      g x ∈ liftedSkeletonLT p C n) :
    (filteredChainMap R p p' C C' θ hθ n).hom (cellClass R p C n g) =
      cellClass R p' C' n (θ.comp g) :=
  relativeHomology.map_ofSimplex R (liftedSkeletonLT_subset_succ p C n) n θ
    (liftedSkeletonLT_subset_succ p' C' n) (hθ (n + 1)) (hθ n)
    (g.comp (stdSimplex.toClosedBall n)) (fun _ => hg _)
    (isCycle_toRelativeChainComplex_ofSimplex_of_boundary R _ n _ (fun _ => hg _)
      (fun z hz => hsph _ ((stdSimplex.norm_toClosedBall_eq_one_iff n z).2 hz)))

end Map

section Equivariant

variable (R : Type v) [CommRing R] {E E' : Type u} {X Y : Type u'} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {p : E → X} {p' : E' → Y} (C : Set X) {D : Set X} [RelCWComplex C D]
  (C' : Set Y) {D' : Set Y} [RelCWComplex C' D']
  (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E] [MulAction G E']
  [ContinuousConstSMul G E']

/-- The map induced on cellular chains by an equivariant filtered map commutes with the action
of the group. -/
theorem deckMap_filteredChainMap (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n))
    (hθG : ∀ (g : G) (e : E), θ (g • e) = g • θ e) (n : ℕ) (g : G) :
    deckMap R C G hp n g ≫ filteredChainMap R p p' C C' θ hθ n =
      filteredChainMap R p p' C C' θ hθ n ≫ deckMap R C' G hp' n g := by
  have h1 : θ.comp (smulMap G g) = (smulMap G g).comp θ := ContinuousMap.ext fun e => hθG g e
  exact ((relativeHomology.map_comp R (smulMap G g) θ _ _ _ _ _ _ _ n).symm.trans
    (relativeHomology.map_congr R h1 _ _ _ _ _ _ n)).trans
    (relativeHomology.map_comp R θ (smulMap G g) _ _ _ _ _ _ _ n)

/-- The map induced on the equivariant cellular chains by an equivariant filtered map, a linear
map over the group algebra. -/
noncomputable def equivariantFilteredChainMap (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n))
    (hθG : ∀ (g : G) (e : E), θ (g • e) = g • θ e) (n : ℕ) :
    (equivariantCellularComplex R C G hp).X n ⟶
      (equivariantCellularComplex R C' G hp').X n :=
  ModuleCat.ofHom
    { toFun := fun x => (filteredChainMap R p p' C C' θ hθ n).hom x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x =>
        Rep.to_Module_monoidAlgebra_map_aux _ _ (deckRepresentation R C G hp n)
          (deckRepresentation R C' G hp' n) (filteredChainMap R p p' C C' θ hθ n).hom
          (fun g => congrArg ModuleCat.Hom.hom
            (deckMap_filteredChainMap R C C' G hp hp' θ hθ hθG n g)) r x }

/-- The maps induced on the equivariant cellular chains commute with the differentials. -/
theorem equivariantFilteredChainMap_d (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n))
    (hθG : ∀ (g : G) (e : E), θ (g • e) = g • θ e) (n : ℕ)
    (x : (equivariantCellularComplex R C G hp).X (n + 1)) :
    (equivariantFilteredChainMap R C C' G hp hp' θ hθ hθG n).hom
        (((equivariantCellularComplex R C G hp).d (n + 1) n).hom x) =
      ((equivariantCellularComplex R C' G hp').d (n + 1) n).hom
        ((equivariantFilteredChainMap R C C' G hp hp' θ hθ hθG (n + 1)).hom x) := by
  refine (congrArg (equivariantFilteredChainMap R C C' G hp hp' θ hθ hθG n).hom
    (equivariantCellularComplex_d_hom_apply R C G hp n x)).trans ?_
  refine Eq.trans ?_ (equivariantCellularComplex_d_hom_apply R C' G hp' n _).symm
  exact congrArg (fun f => f.hom x) (cellularDifferential_filteredChainMap R p p' C C' θ hθ n)

/-- The chain map of equivariant cellular chain complexes induced by an equivariant filtered
map. -/
noncomputable def equivariantFilteredChainComplexMap (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C' n))
    (hθG : ∀ (g : G) (e : E), θ (g • e) = g • θ e) :
    equivariantCellularComplex R C G hp ⟶ equivariantCellularComplex R C' G hp' :=
  ChainComplex.ofHom (equivariantFilteredChainMap R C C' G hp hp' θ hθ hθG) (fun n => by
    ext x
    exact (equivariantFilteredChainMap_d R C C' G hp hp' θ hθ hθG n x).symm)

end Equivariant

section Comparison

variable (R : Type v) [CommRing R] {E E' X Y : Type u} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] {p : E → X} {p' : E' → Y}

/-- **The comparison of cellular and singular homology is natural.**  If a class `a` of the
cellular homology of `E` corresponds to the class `ξ` of the singular homology of `E`, then for
a filtered map `θ : E → E'` the image of `a` under the induced chain map of cellular chain
complexes corresponds to the image of `ξ` under `θ`. -/
theorem IsCellularRepresentative.homologyMap_filtered (θ : C(E, E'))
    (hθ : ∀ n, MapsTo θ (liftedSkeletonLT p (univ : Set X) n)
      (liftedSkeletonLT p' (univ : Set Y) n)) {n : ℕ}
    {a : (cellularChainComplexB R p (univ : Set X)).homology n}
    {ξ : (singularChainComplexB R E).homology n} (h : IsCellularRepresentative R p n a ξ) :
    IsCellularRepresentative R p' n
      ((HomologicalComplex.homologyMap
        (filteredChainComplexMap R p p' (univ : Set X) (univ : Set Y) θ hθ) n).hom a)
      ((HomologicalComplex.homologyMap (singularChainMap R θ) n).hom ξ) := by
  obtain ⟨y, rfl, rfl⟩ := h
  refine ⟨(HomologicalComplex.homologyMap
    (singularChainMap R (restrictPair θ (hθ (n + 1)))) n).hom y, ?_, ?_⟩
  · have h3 : (relativeHomology.map R θ (liftedSkeletonLT_subset_succ p (univ : Set X) n)
        (liftedSkeletonLT_subset_succ p' (univ : Set Y) n) (hθ (n + 1)) (hθ n) n).hom
          ((relativeHomology.fromAbsolute R (liftedSkeletonLT p (univ : Set X) (n + 1))
            (liftedSkeletonLT p (univ : Set X) n)
            (liftedSkeletonLT_subset_succ p (univ : Set X) n) n).hom y) =
        (relativeHomology.fromAbsolute R (liftedSkeletonLT p' (univ : Set Y) (n + 1))
          (liftedSkeletonLT p' (univ : Set Y) n)
          (liftedSkeletonLT_subset_succ p' (univ : Set Y) n) n).hom
            ((HomologicalComplex.homologyMap
              (singularChainMap R (restrictPair θ (hθ (n + 1)))) n).hom y) :=
      congrArg (fun f => f.hom y) (relativeHomology.fromAbsolute_naturality R θ
        (liftedSkeletonLT_subset_succ p (univ : Set X) n)
        (liftedSkeletonLT_subset_succ p' (univ : Set Y) n) (hθ (n + 1)) (hθ n) n)
    rw [← h3]
    exact (homologyMap_cycleClass.{u, v} R
      (filteredChainComplexMap R p p' (univ : Set X) (univ : Set Y) θ hθ) n _
      (isCycle_fromAbsolute R p n y)).symm
  · have h1 : singularChainMap R (restrictPair θ (hθ (n + 1))) ≫ singularChainMap R
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(liftedSkeletonLT p' (univ : Set Y) (n + 1), E')) =
        singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ :
            C(liftedSkeletonLT p (univ : Set X) (n + 1), E)) ≫ singularChainMap R θ := by
      rw [← singularChainMap_comp, ← singularChainMap_comp]
      rfl
    have h2 := congrArg (fun f => HomologicalComplex.homologyMap f n) h1
    simp only [HomologicalComplex.homologyMap_comp] at h2
    exact congrArg (fun f => f.hom y) h2

end Comparison

end Topology.RelCWComplex
