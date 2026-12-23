/-
Cellular chain complexes along maps of spaces over a CW complex.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.Torsion.MatrixComplex

/-!
# Cellular chain complexes along maps over the base

Let `p : E → X` and `p' : E' → X` be spaces over a CW complex `X`, filtered by the preimages of
the skeleta of `X`.  A continuous map `Φ : E → E'` over `X` induces maps of the cellular chain
groups that commute with the cellular differentials; if a group acts on `E` and `E'` over `X`
and `Φ` is equivariant, they are linear over the group algebra.  For a homeomorphism they carry
the chain of a lifted cell to the chain of its image, so the torsion of a fundamental family of
cells is carried along isomorphisms of coverings.

## Main results

* `Topology.RelCWComplex.cellularChainMapB`, `equivariantCellularChainMap`: the induced maps.
* `Topology.RelCWComplex.cellularChainMap_cellClass`: the image of the chain of a lifted cell.
* `Topology.CWComplex.FundamentalFamily.IsTorsion.of_homeomorph`: the torsion of
  `F ⊗_φ C_*(E)` based by a fundamental family is the torsion of `F ⊗_φ C_*(E')` based by the
  image family.
-/

open CategoryTheory Limits AlgebraicTopology

universe u u' v w

namespace Topology.RelCWComplex

section Map

variable (R : Type v) [CommRing R] {E E' E'' : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace E''] [TopologicalSpace X] [T2Space X]
  {p : E → X} {p' : E' → X} {p'' : E'' → X} (C : Set X) {D : Set X} [RelCWComplex C D]

omit [TopologicalSpace E] [TopologicalSpace E'] in
/-- A map over the base sends the preimage of a skeleton into the preimage of the skeleton. -/
theorem mapsTo_liftedSkeletonLT_of_comp_eq {Φ : E → E'} (hΦ : ∀ e, p' (Φ e) = p e)
    (n : ℕ) :
    Set.MapsTo Φ (liftedSkeletonLT p C n) (liftedSkeletonLT p' C n) := by
  intro e he
  unfold liftedSkeletonLT at he ⊢
  rw [Set.mem_preimage, hΦ]
  exact he

/-- The map induced on cellular `n`-chains by a continuous map `Φ : E → E'` over the base. -/
noncomputable def cellularChainMapB (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e) (n : ℕ) :
    cellularChainGroup R p C n ⟶ cellularChainGroup R p' C n :=
  relativeHomology.map R Φ _ _ (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ (n + 1))
    (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ n) n

/-- The identity induces the identity on cellular chains. -/
theorem cellularChainMap_id (n : ℕ) :
    cellularChainMapB R C (ContinuousMap.id E) (fun _ => rfl : ∀ e, p (ContinuousMap.id E e) = p e)
      n = 𝟙 _ :=
  relativeHomology.map_id R _ _ _ n

/-- The map induced on cellular chains by a composite is the composite of the induced maps. -/
theorem cellularChainMap_comp (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e) (Ψ : C(E', E''))
    (hΨ : ∀ e, p'' (Ψ e) = p' e) (n : ℕ) :
    cellularChainMapB R C (Ψ.comp Φ) (fun e => (hΨ (Φ e)).trans (hΦ e)) n =
      cellularChainMapB R C Φ hΦ n ≫ cellularChainMapB R C Ψ hΨ n :=
  relativeHomology.map_comp R Φ Ψ _ _ _ _ _ _ _ n

/-- Equal maps over the base induce equal maps on cellular chains. -/
theorem cellularChainMap_congr {Φ Ψ : C(E, E')} (h : Φ = Ψ) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΨ : ∀ e, p' (Ψ e) = p e) (n : ℕ) :
    cellularChainMapB R C Φ hΦ n = cellularChainMapB R C Ψ hΨ n := by
  subst h
  rfl

/-- The maps induced on cellular chains by a continuous map over the base commute with the
cellular differentials. -/
theorem cellularDifferential_cellularChainMap (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (n : ℕ) :
    cellularDifferential R p C n ≫ cellularChainMapB R C Φ hΦ n =
      cellularChainMapB R C Φ hΦ (n + 1) ≫ cellularDifferential R p' C n := by
  have h1 := relativeHomology.boundary_naturality R Φ
    (liftedSkeletonLT_subset_succ p C (n + 1)) (liftedSkeletonLT_subset_succ p' C (n + 1))
    (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ (n + 2))
    (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ (n + 1)) n
  have h2 := relativeHomology.fromAbsolute_naturality R Φ
    (liftedSkeletonLT_subset_succ p C n) (liftedSkeletonLT_subset_succ p' C n)
    (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ (n + 1))
    (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ n) n
  exact ((Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h2).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _) h1).trans
      (Category.assoc _ _ _)))))

/-- A continuous map over the base with a continuous inverse sends the cellular chain of a
lifted cell `f` to the cellular chain of the cell `Φ ∘ f`. -/
theorem cellularChainMap_cellClass (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e) (Ψ : C(E', E))
    (hΨΦ : ∀ e, Ψ (Φ e) = e) (hΦΨ : ∀ e, Φ (Ψ e) = e) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (cellularChainMapB R C Φ hΦ n).hom (cellClass R p C n f) =
      cellClass R p' C n (Φ.comp f) := by
  have hΨ : ∀ e, p (Ψ e) = p' e := fun e => by rw [← hΦ, hΦΨ]
  have hsub := liftedSkeletonLT_subset_succ p C n
  have hsub' := liftedSkeletonLT_subset_succ p' C n
  have hA := mapsTo_liftedSkeletonLT_of_comp_eq C hΦ (n + 1)
  have hB := mapsTo_liftedSkeletonLT_of_comp_eq C hΦ n
  have hA' := mapsTo_liftedSkeletonLT_of_comp_eq C hΨ (n + 1)
  have hB' := mapsTo_liftedSkeletonLT_of_comp_eq C hΨ n
  change (relativeHomology.map R Φ hsub hsub' hA hB n).hom
      (relativeHomology.ofSimplex R _ _ hsub n (f.comp (stdSimplex.toClosedBall n))) =
    relativeHomology.ofSimplex R _ _ hsub' n ((Φ.comp f).comp (stdSimplex.toClosedBall n))
  by_cases hs : ∀ x, (f.comp (stdSimplex.toClosedBall n)) x ∈ liftedSkeletonLT p C (n + 1)
  · have hs' : ∀ x, ((Φ.comp f).comp (stdSimplex.toClosedBall n)) x ∈
        liftedSkeletonLT p' C (n + 1) := fun x => hA (hs x)
    by_cases hc : IsCycle R (relativeChainComplex R _ _ hsub) n
        (((toRelativeChainComplex R _ _ hsub).f n).hom
          (singularChainComplexB.ofSimplex R n (corestrict _ _ hs)))
    · exact relativeHomology.map_ofSimplex R hsub n Φ hsub' hA hB _ hs hc
    · have hL : relativeHomology.ofSimplex R _ _ hsub n (f.comp (stdSimplex.toClosedBall n)) = 0 :=
        (relativeHomology.ofSimplex_of_mem R _ _ hsub n _ hs).trans
          (cycleClass_of_not_isCycle R n _ hc)
      refine ((congrArg (relativeHomology.map R Φ hsub hsub' hA hB n).hom hL).trans
        (relativeHomology.map R Φ hsub hsub' hA hB n).hom.map_zero).trans ?_
      refine Eq.symm ((relativeHomology.ofSimplex_of_mem R _ _ hsub' n _ hs').trans
        (cycleClass_of_not_isCycle R n _ fun hc' => hc ?_))
      have h1 := isCycle_map R (relativeChainMap R Ψ hsub' hsub hA' hB') n _ hc'
      have h2 := congrArg (fun φ => (φ.f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict _ _ hs')))
        (toRelativeChainComplex_relativeChainMap R Ψ hsub' hsub hA' hB')
      have h3 : ((singularChainMap R (restrictPair Ψ hA')).f n).hom
          (singularChainComplexB.ofSimplex R n (corestrict _ _ hs')) =
          singularChainComplexB.ofSimplex R n (corestrict _ _ hs) := by
        rw [singularChainComplexB.map_ofSimplex]
        congr 1
        ext x
        exact hΨΦ _
      have h4 : ((relativeChainMap R Ψ hsub' hsub hA' hB').f n).hom
          (((toRelativeChainComplex R _ _ hsub').f n).hom
            (singularChainComplexB.ofSimplex R n (corestrict _ _ hs'))) =
          ((toRelativeChainComplex R _ _ hsub).f n).hom
            (singularChainComplexB.ofSimplex R n (corestrict _ _ hs)) :=
        h2.trans (congrArg ((toRelativeChainComplex R _ _ hsub).f n).hom h3)
      rw [← h4]
      exact h1
  · have hs' : ¬ ∀ x, ((Φ.comp f).comp (stdSimplex.toClosedBall n)) x ∈
        liftedSkeletonLT p' C (n + 1) := fun h' =>
      hs fun x => by
        have := hA' (h' x)
        rwa [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hΨΦ] at this
    have hL : relativeHomology.ofSimplex R _ _ hsub n (f.comp (stdSimplex.toClosedBall n)) = 0 :=
      relativeHomology.ofSimplex_of_not_mem R _ _ hsub n _ hs
    exact ((congrArg (relativeHomology.map R Φ hsub hsub' hA hB n).hom hL).trans
      (relativeHomology.map R Φ hsub hsub' hA hB n).hom.map_zero).trans
      (relativeHomology.ofSimplex_of_not_mem R _ _ hsub' n _ hs').symm

end Map

section Equivariant

variable (R : Type v) [CommRing R] {E E' : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace X] [T2Space X]
  {p : E → X} {p' : E' → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E] [MulAction G E']
  [ContinuousConstSMul G E']

/-- The map induced on cellular chains by an equivariant continuous map over the base commutes
with the action of the group. -/
theorem deckMap_cellularChainMap (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) (n : ℕ) (g : G) :
    deckMap R C G hp n g ≫ cellularChainMapB R C Φ hΦ n =
      cellularChainMapB R C Φ hΦ n ≫ deckMap R C G hp' n g := by
  have h1 : Φ.comp (smulMap G g) = (smulMap G g).comp Φ := ContinuousMap.ext fun e => hΦG g e
  exact ((relativeHomology.map_comp R (smulMap G g) Φ _ _ _ _ _ _ _ n).symm.trans
    (relativeHomology.map_congr R h1 _ _ _ _ _ _ n)).trans
    (relativeHomology.map_comp R Φ (smulMap G g) _ _ _ _ _ _ _ n)

/-- The map induced on the equivariant cellular chains by an equivariant continuous map over
the base, a linear map over the group algebra. -/
noncomputable def equivariantCellularChainMap (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) (n : ℕ) :
    (equivariantCellularComplex R C G hp).X n ⟶
      (equivariantCellularComplex R C G hp').X n :=
  ModuleCat.ofHom
    { toFun := fun x => (cellularChainMapB R C Φ hΦ n).hom x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x =>
        Rep.to_Module_monoidAlgebra_map_aux _ _ (deckRepresentation R C G hp n)
          (deckRepresentation R C G hp' n) (cellularChainMapB R C Φ hΦ n).hom
          (fun g => congrArg ModuleCat.Hom.hom
            (deckMap_cellularChainMap R C G hp hp' Φ hΦ hΦG n g)) r x }

/-- The maps induced on the equivariant cellular chains commute with the differentials. -/
theorem equivariantCellularChainMap_d (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) (n : ℕ)
    (x : (equivariantCellularComplex R C G hp).X (n + 1)) :
    (equivariantCellularChainMap R C G hp hp' Φ hΦ hΦG n).hom
        (((equivariantCellularComplex R C G hp).d (n + 1) n).hom x) =
      ((equivariantCellularComplex R C G hp').d (n + 1) n).hom
        ((equivariantCellularChainMap R C G hp hp' Φ hΦ hΦG (n + 1)).hom x) := by
  refine (congrArg (equivariantCellularChainMap R C G hp hp' Φ hΦ hΦG n).hom
    (equivariantCellularComplex_d_hom_apply R C G hp n x)).trans ?_
  refine Eq.trans ?_ (equivariantCellularComplex_d_hom_apply R C G hp' n _).symm
  exact congrArg (fun f => f.hom x) (cellularDifferential_cellularChainMap R C Φ hΦ n)

/-- The map induced on the equivariant cellular chains by an equivariant continuous map over the
base with a continuous inverse sends the chain of a lifted cell `f` to the chain of `Φ ∘ f`. -/
theorem equivariantCellularChainMap_equivariantCellClass
    (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G) (e : E'), p' (g • e) = p' e) (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) (Ψ : C(E', E))
    (hΨΦ : ∀ e, Ψ (Φ e) = e) (hΦΨ : ∀ e, Φ (Ψ e) = e) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (equivariantCellularChainMap R C G hp hp' Φ hΦ hΦG n).hom
        (equivariantCellClass R C G hp n f) =
      equivariantCellClass R C G hp' n (Φ.comp f) :=
  cellularChainMap_cellClass R C Φ hΦ Ψ hΨΦ hΦΨ n f

end Equivariant

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [T2Space X] [CWComplex (Set.univ : Set X)] {p : E → X} {p' : E' → X} {G : Type w} [Group G]
  [MulAction G E] [MulAction G E'] {F : Type v} [Field F]

/-- **The torsion is carried along isomorphisms of coverings.** Let `Φ` be a homeomorphism
between the total spaces of two coverings of a CW complex `X` with the same group `G` of
covering transformations, over `X` and commuting with `G`. If `t` is the torsion of
`F ⊗_φ C_*(E)` based by a fundamental family `f` of cells of `E`, then `t` is also the torsion of
`F ⊗_φ C_*(E')` based by the family of the images under `Φ` of the cells of `f`, for the same
orientations and order of the cells, provided `X` has no cells of dimension above `m`. -/
theorem FundamentalFamily.IsTorsion.of_homeomorph {hp : IsQuotientCoveringMap p G}
    {hp' : IsQuotientCoveringMap p' G} {φ : MonoidAlgebra ℤ G →+* F}
    {f : FundamentalFamily p} {f' : FundamentalFamily p'}
    {o : ∀ n, cell (Set.univ : Set X) n → ℤˣ} {k : ℕ → ℕ}
    {ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n} {t : F}
    (h : f.IsTorsion hp φ o ord t) (m : ℕ) (hm : ∀ i, m < i → k i = 0)
    (Φ : E ≃ₜ E') (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e)
    (hf : ∀ n i v, f'.lift n i v = Φ (f.lift n i v)) :
    f'.IsTorsion hp' φ o ord t := by
  have := hp.toContinuousConstSMul
  have := hp'.toContinuousConstSMul
  obtain ⟨c, hc, rfl⟩ := h
  let Φc : C(E, E') := ⟨Φ, Φ.continuous⟩
  let Ψc : C(E', E) := ⟨Φ.symm, Φ.symm.continuous⟩
  have hΨ : ∀ e, p (Ψc e) = p' e := fun e => by
    rw [← hΦ]
    exact congrArg p' (Φ.apply_symm_apply e)
  have hΨG : ∀ (g : G) (e : E'), Ψc (g • e) = g • Ψc e := fun g e =>
    Φ.injective (by
      rw [hΦG]
      exact (Φ.apply_symm_apply _).trans (congrArg (g • ·) (Φ.apply_symm_apply e).symm))
  let a := fun n => RelCWComplex.equivariantCellularChainMap ℤ (Set.univ : Set X) G
    (fun g _ => hp.map_smul g) (fun g _ => hp'.map_smul g) Φc hΦ hΦG n
  let b := fun n => RelCWComplex.equivariantCellularChainMap ℤ (Set.univ : Set X) G
    (fun g _ => hp'.map_smul g) (fun g _ => hp.map_smul g) Ψc hΨ hΨG n
  have hab : ∀ n, a n ≫ b n = 𝟙 _ := fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    have h1 := RelCWComplex.cellularChainMap_comp ℤ (Set.univ : Set X) Φc hΦ Ψc hΨ n
    have h2 := RelCWComplex.cellularChainMap_congr ℤ (Set.univ : Set X)
      (show Ψc.comp Φc = ContinuousMap.id E from ContinuousMap.ext fun e => Φ.symm_apply_apply e)
      (fun e => (hΨ (Φc e)).trans (hΦ e)) (fun _ => rfl) n
    have h3 := RelCWComplex.cellularChainMap_id ℤ (p := p) (Set.univ : Set X) n
    exact congrArg (fun f => f.hom x) (h1.symm.trans (h2.trans h3)))
  have hba : ∀ n, b n ≫ a n = 𝟙 _ := fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    have h1 := RelCWComplex.cellularChainMap_comp ℤ (Set.univ : Set X) Ψc hΨ Φc hΦ n
    have h2 := RelCWComplex.cellularChainMap_congr ℤ (Set.univ : Set X)
      (show Φc.comp Ψc = ContinuousMap.id E' from
        ContinuousMap.ext fun e => Φ.apply_symm_apply e)
      (fun e => (hΦ (Ψc e)).trans (hΨ e)) (fun _ => rfl) n
    have h3 := RelCWComplex.cellularChainMap_id ℤ (p := p') (Set.univ : Set X) n
    exact congrArg (fun f => f.hom x) (h1.symm.trans (h2.trans h3)))
  let θ : ∀ n, (twistedCellularChainComplex hp φ).X n ≃ₗ[F]
      (twistedCellularChainComplex hp' φ).X n := fun n =>
    ((ExtendScalars.functor φ).mapIso ⟨a n, b n, hab n, hba n⟩).toLinearEquiv
  refine ⟨fun n => (c n).map (θ n), fun n j => ?_,
    Torsion.acyclicTorsion_eq_of_linearEquiv c θ (fun i x => ?_) m hm⟩
  · rw [Module.Basis.map_apply, hc]
    have h1 : (a n).hom (RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
        (fun g _ => hp.map_smul g) n (f.lift n (ord n j))) =
        RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
          (fun g _ => hp'.map_smul g) n (f'.lift n (ord n j)) := by
      have h2 : Φc.comp (f.lift n (ord n j)) = f'.lift n (ord n j) :=
        ContinuousMap.ext fun v => (hf n (ord n j) v).symm
      rw [← h2]
      exact RelCWComplex.equivariantCellularChainMap_equivariantCellClass ℤ (Set.univ : Set X) G
        _ _ Φc hΦ hΦG Ψc (fun e => Φ.symm_apply_apply e) (fun e => Φ.apply_symm_apply e) n _
    unfold FundamentalFamily.twistedCellClass
    rw [← h1, Units.smul_def, Units.smul_def, ← map_zsmul]
    exact ExtendScalars.map_mk φ (a n).hom _
  · have hS : (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
          (fun g _ => hp.map_smul g)).d (i + 1) i ≫ a i =
        a (i + 1) ≫ (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set X) G
          (fun g _ => hp'.map_smul g)).d (i + 1) i :=
      ModuleCat.hom_ext (LinearMap.ext fun y =>
        RelCWComplex.equivariantCellularChainMap_d ℤ (Set.univ : Set X) G
          (fun g _ => hp.map_smul g) (fun g _ => hp'.map_smul g) Φc hΦ hΦG i y)
    have hF := congrArg (ExtendScalars.functor φ).map hS
    rw [Functor.map_comp, Functor.map_comp] at hF
    exact congrArg (fun f => f.hom x) hF

end Topology.CWComplex
