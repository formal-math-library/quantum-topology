/-
Coordinates of the cells of a fundamental family in the twisted and in the integral cellular
chain complexes.
-/
import Canon.EulerStructure.Torsion
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Lemmas.CWComplex.TwistedFilteredMap
import Canon.Lemmas.CWComplex.CellCarrier
import Canon.Lemmas.CWComplex.CellSupport
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CircleTorsion
import Canon.Lemmas.CWComplex.LiftedCellCoordinates

/-!
# Coordinates of cells of fundamental families

Let `p : E → X` be a regular covering of a CW complex with group `G`, `f` a fundamental family
of cells, and `φ : ℤ[G] → F` a ring homomorphism to a field.  The twisted complex
`F ⊗_φ C_*(E)` is based by the cells of `f`, the integral cellular complex of `X` by their
projections.  A cellular chain of `E` that is carried by a subset which no non-trivial translate
of a given open cell of `f` meets has the same coordinate at that cell in both complexes.  This
applies to the boundary of a cell and, for a second covering `p' : E → Y` with finer skeleta, to
the cells of `f` seen in the twisted complex of `Y`.

## Main results

* `Topology.CWComplex.FundamentalFamily.repr_mk_map_eq_intCast_repr`: chains carried by a subset.
* `Topology.CWComplex.FundamentalFamily.repr_d_twistedCellClass`: boundary coefficients.
* `Topology.CWComplex.FundamentalFamily.repr_twistedFilteredMap_twistedCellClass`: coefficients
  of a coarse cell in the fine complex.
* `Topology.CWComplex.FundamentalFamily.twistedFilteredMap_twistedCellClass`: common cells.
-/

open CategoryTheory AlgebraicTopology Set Metric

universe u v w

namespace Topology.CWComplex

section One

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : C(E, X)} {G : Type w} [Group G] [MulAction G E]
  [ContinuousConstSMul G E] {F : Type v} [Field F]

/-- The cells of a fundamental family lie over the skeleton of their dimension. -/
theorem FundamentalFamily.lift_mem_liftedSkeletonLT (f : FundamentalFamily p) (n : ℕ)
    (i : cell (univ : Set X) n) (x : closedBall (0 : Fin n → ℝ) 1) :
    f.lift n i x ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) (n + 1) := by
  change p (f.lift n i x) ∈ (RelCWComplex.skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)
  rw [f.apply_lift, Nat.cast_add_one]
  exact RelCWComplex.closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩

/-- The boundary of a cell of a fundamental family lies over the lower skeleton. -/
theorem FundamentalFamily.lift_mem_liftedSkeletonLT_of_norm_eq_one (f : FundamentalFamily p)
    (n : ℕ) (i : cell (univ : Set X) n) (x : closedBall (0 : Fin n → ℝ) 1)
    (hx : ‖(x : Fin n → ℝ)‖ = 1) :
    f.lift n i x ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) n := by
  change p (f.lift n i x) ∈ (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ∞) : Set X)
  rw [f.apply_lift]
  exact (RelCWComplex.map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)

/-- **Coordinates of a chain carried by a subset.** A cellular chain of the covering that is
carried by a subset `A` of the preimage of the `n`-skeleton which misses the non-trivial
translates of the open cell number `l` of the family has, at that cell, the same coordinate in
the twisted complex as its projection has in the integral cellular complex of the base. -/
theorem FundamentalFamily.repr_mk_map_eq_intCast_repr (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (f : FundamentalFamily p) (o : ∀ n, cell (univ : Set X) n → ℤˣ)
    (n : ℕ) {N : ℕ} (ord : Fin N ≃ cell (univ : Set X) n)
    (c : Module.Basis (Fin N) F ((twistedCellularChainComplex hp φ).X n))
    (hc : ∀ l, c l = f.twistedCellClass hp φ o n (ord l))
    (d : Module.Basis (Fin N) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n))
    (hd : ∀ l, d l = o n (ord l) • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
      (p.comp (f.lift n (ord l))))
    {A B : Set E} (hBA : B ⊆ A) (hA : A ⊆ RelCWComplex.liftedSkeletonLT p (univ : Set X) (n + 1))
    (hB : B ⊆ RelCWComplex.liftedSkeletonLT p (univ : Set X) n)
    (y : relativeHomology ℤ A B hBA n) (l : Fin N)
    (hdisj : ∀ g : G, g ≠ 1 → ∀ v : closedBall (0 : Fin n → ℝ) 1, ‖(v : Fin n → ℝ)‖ < 1 →
      g • f.lift n (ord l) v ∉ A) :
    c.repr (ExtendScalars.mk φ ((RelCWComplex.deckRepresentation ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n).asModuleEquiv.symm
        ((relativeHomology.map ℤ (ContinuousMap.id E) hBA
          (RelCWComplex.liftedSkeletonLT_subset_succ p (univ : Set X) n) hA hB n).hom y))) l =
      ((d.repr ((RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
        (fun _ _ h => h) n).hom ((relativeHomology.map ℤ (ContinuousMap.id E) hBA
          (RelCWComplex.liftedSkeletonLT_subset_succ p (univ : Set X) n) hA hB n).hom y)) l :
        ℤ) : F) := by
  obtain ⟨b, hb⟩ := RelCWComplex.exists_basis_cellularChainComplex ℤ hp f n
  exact FundamentalFamily.repr_mk_eq_intCast_repr hp φ f o n ord b hb c hc d hd _ l
    (fun g hg => RelCWComplex.repr_map_eq_zero_of_disjoint ℤ hp f n b hb hBA hA hB (ord l) g
      (hdisj g hg) y)

/-- The vector of the twisted complex given by a cell of a fundamental family is the multiple
by the sign of `1 ⊗ ẽ`. -/
theorem FundamentalFamily.twistedCellClass_eq (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) (n : ℕ) (i : cell (univ : Set X) n) :
    f.twistedCellClass hp φ o n i = (((o n i : ℤˣ) : ℤ) : F) •
      ExtendScalars.mk φ ((RelCWComplex.deckRepresentation ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) n).asModuleEquiv.symm
          (RelCWComplex.cellClass ℤ p (univ : Set X) n (f.lift n i))) := by
  unfold FundamentalFamily.twistedCellClass
  rw [Units.smul_def, ExtendScalars.mk_zsmul]
  rfl

/-- The signed integral chain of a cell of the base is the projection of the chain of its lift
in a fundamental family. -/
theorem FundamentalFamily.filteredChainMap_cellClass_lift (f : FundamentalFamily p) (n : ℕ)
    (i : cell (univ : Set X) n) :
    (RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
      (fun _ _ h => h) n).hom (RelCWComplex.cellClass ℤ p (univ : Set X) n (f.lift n i)) =
      RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n (p.comp (f.lift n i)) :=
  RelCWComplex.filteredChainMap_cellClass ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
    (fun _ _ h => h) n (f.lift n i) (f.lift_mem_liftedSkeletonLT n i)
    (f.lift_mem_liftedSkeletonLT_of_norm_eq_one n i)

/-- **The signed cells of the base form a basis of its cellular chains.** For a fundamental
family `f` of a covering of a CW complex `X`, orientations `o` and a numbering `ord` of the
`n`-cells, the cellular chains of the projections of the cells of the family, multiplied by
the signs, form a basis of the cellular `n`-chains of `X` over any commutative ring. -/
theorem FundamentalFamily.exists_basis_cellClass_comp (R : Type*) [CommRing R]
    (f : FundamentalFamily p) (o : ∀ n, cell (univ : Set X) n → ℤˣ) (n : ℕ) {ι : Type*}
    (ord : ι ≃ cell (univ : Set X) n) :
    ∃ d : Module.Basis ι R
        ((RelCWComplex.cellularChainComplexB R (id : X → X) (univ : Set X)).X n),
      ∀ l, d l = (((o n (ord l) : ℤˣ) : ℤ) : R) •
        RelCWComplex.cellClass R (id : X → X) (univ : Set X) n (p.comp (f.lift n (ord l))) := by
  obtain ⟨b, hb⟩ := RelCWComplex.exists_basis_cellularChainComplex_id R (univ : Set X) n
  have hu : ∀ l : ι, IsUnit ((((o n (ord l) : ℤˣ) : ℤ) : R)) := fun l =>
    (o n (ord l)).isUnit.map (Int.castRingHom R)
  refine ⟨(b.reindex ord.symm).isUnitSMul hu, fun l => ?_⟩
  rw [Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
    hb (ord l) (p.comp (f.lift n (ord l))) (fun x => f.apply_lift n (ord l) x)]

/-- **The boundary coefficients of the twisted complex at cells met only once.** Let `l₀` be a
cell of dimension `n + 1` and `l` a cell of dimension `n` of a fundamental family such that no
non-trivial translate of the open cell `l` meets the boundary sphere of the cell `l₀`. Then the
coefficient of `∂ (1 ⊗ ẽ_{l₀})` at `1 ⊗ ẽ_l` in the twisted complex is the integral coefficient of
the boundary of the cell `l₀` of the base at the cell `l`. -/
theorem FundamentalFamily.repr_d_twistedCellClass (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (f : FundamentalFamily p) (o : ∀ n, cell (univ : Set X) n → ℤˣ)
    (n : ℕ) {N₁ N₀ : ℕ} (ord₁ : Fin N₁ ≃ cell (univ : Set X) (n + 1))
    (ord₀ : Fin N₀ ≃ cell (univ : Set X) n)
    (c₁ : Module.Basis (Fin N₁) F ((twistedCellularChainComplex hp φ).X (n + 1)))
    (hc₁ : ∀ l, c₁ l = f.twistedCellClass hp φ o (n + 1) (ord₁ l))
    (c₀ : Module.Basis (Fin N₀) F ((twistedCellularChainComplex hp φ).X n))
    (hc₀ : ∀ l, c₀ l = f.twistedCellClass hp φ o n (ord₀ l))
    (d₁ : Module.Basis (Fin N₁) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X (n + 1)))
    (hd₁ : ∀ l, d₁ l = o (n + 1) (ord₁ l) •
      RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) (n + 1)
        (p.comp (f.lift (n + 1) (ord₁ l))))
    (d₀ : Module.Basis (Fin N₀) ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n))
    (hd₀ : ∀ l, d₀ l = o n (ord₀ l) • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
      (p.comp (f.lift n (ord₀ l))))
    (l₀ : Fin N₁) (l : Fin N₀)
    (hdisj : ∀ g : G, g ≠ 1 → ∀ v : closedBall (0 : Fin n → ℝ) 1, ‖(v : Fin n → ℝ)‖ < 1 →
      g • f.lift n (ord₀ l) v ∉
        f.lift (n + 1) (ord₁ l₀) '' {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1}) :
    c₀.repr (((twistedCellularChainComplex hp φ).d (n + 1) n).hom (c₁ l₀)) l =
      ((d₀.repr (((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d
        (n + 1) n).hom (d₁ l₀)) l : ℤ) : F) := by
  obtain ⟨z, hz⟩ := RelCWComplex.exists_cellularDifferential_cellClass_eq_map ℤ p
    (univ : Set X) n (f.lift (n + 1) (ord₁ l₀)) (f.lift_mem_liftedSkeletonLT (n + 1) (ord₁ l₀))
    (fun x hx => f.lift_mem_liftedSkeletonLT_of_norm_eq_one (n + 1) (ord₁ l₀) x hx)
  have key := FundamentalFamily.repr_mk_map_eq_intCast_repr hp φ f o n ord₀ c₀ hc₀ d₀ hd₀
    (empty_subset _)
    (RelCWComplex.mapsTo_id_image_liftedSkeletonLT p (univ : Set X)
      (fun x hx => f.lift_mem_liftedSkeletonLT_of_norm_eq_one (n + 1) (ord₁ l₀) x hx))
    (empty_subset _) z l hdisj
  -- the twisted side
  have hL : ((twistedCellularChainComplex hp φ).d (n + 1) n).hom (c₁ l₀) =
      (((o (n + 1) (ord₁ l₀) : ℤˣ) : ℤ) : F) •
        ExtendScalars.mk φ ((RelCWComplex.deckRepresentation ℤ (univ : Set X) G
          (fun g _ => hp.map_smul g) n).asModuleEquiv.symm
            ((RelCWComplex.cellularDifferential ℤ p (univ : Set X) n).hom
              (RelCWComplex.cellClass ℤ p (univ : Set X) (n + 1)
                (f.lift (n + 1) (ord₁ l₀))))) := by
    rw [hc₁, f.twistedCellClass_eq]
    refine (((twistedCellularChainComplex hp φ).d (n + 1) n).hom.map_smul _ _).trans ?_
    refine congrArg (fun t => (((o (n + 1) (ord₁ l₀) : ℤˣ) : ℤ) : F) • t) ?_
    refine (twistedCellularChainComplex_d_mk hp φ n _).trans ?_
    exact congrArg (ExtendScalars.mk φ)
      (RelCWComplex.equivariantCellularComplex_d_hom_apply ℤ (univ : Set X) G
        (fun g _ => hp.map_smul g) n _)
  -- the integral side
  have hR : ((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d
      (n + 1) n).hom (d₁ l₀) = ((o (n + 1) (ord₁ l₀) : ℤˣ) : ℤ) •
        (RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
          (fun _ _ h => h) n).hom
            ((RelCWComplex.cellularDifferential ℤ p (univ : Set X) n).hom
              (RelCWComplex.cellClass ℤ p (univ : Set X) (n + 1)
                (f.lift (n + 1) (ord₁ l₀)))) := by
    rw [hd₁, Units.smul_def, map_zsmul, RelCWComplex.cellularChainComplex_dB,
      ← f.filteredChainMap_cellClass_lift]
    congr 1
    exact congrArg (fun g => g.hom (RelCWComplex.cellClass ℤ p (univ : Set X) (n + 1)
      (f.lift (n + 1) (ord₁ l₀))))
      (RelCWComplex.cellularDifferential_filteredChainMap ℤ p (id : X → X) (univ : Set X)
        (univ : Set X) p (fun _ _ h => h) n).symm
  have e2 : d₀.repr (((RelCWComplex.cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d
      (n + 1) n).hom (d₁ l₀)) l = ((o (n + 1) (ord₁ l₀) : ℤˣ) : ℤ) *
        d₀.repr ((RelCWComplex.filteredChainMap ℤ p (id : X → X) (univ : Set X) (univ : Set X) p
          (fun _ _ h => h) n).hom ((relativeHomology.map ℤ (ContinuousMap.id E) (empty_subset _)
            (RelCWComplex.liftedSkeletonLT_subset_succ p (univ : Set X) n)
            (RelCWComplex.mapsTo_id_image_liftedSkeletonLT p (univ : Set X)
              (fun x hx => f.lift_mem_liftedSkeletonLT_of_norm_eq_one (n + 1) (ord₁ l₀) x hx))
            (empty_subset _) n).hom z)) l := by
    rw [hR, hz]
    refine (congrArg (fun t => t l) (map_zsmul d₀.repr _ _)).trans ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
  rw [hL, hz, e2]
  refine (congrArg (fun t => t l) (c₀.repr.map_smul _ _)).trans ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
  exact congrArg (fun t => (((o (n + 1) (ord₁ l₀) : ℤˣ) : ℤ) : F) * t) key

end One

section Two

variable {E X Y : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]
  {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E] {p : C(E, X)} {p' : C(E, Y)}
  {F : Type v} [Field F]

/-- The chain map of two filtrations sends the vector of a cell of a fundamental family to the
vector of the same cell, when it also belongs to the second family with the same sign. -/
theorem FundamentalFamily.twistedFilteredMap_twistedCellClass
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)
    (φ : MonoidAlgebra ℤ G →+* F)
    (hθ : ∀ n, MapsTo (ContinuousMap.id E) (RelCWComplex.liftedSkeletonLT p (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT p' (univ : Set Y) n))
    (f : FundamentalFamily p) (f' : FundamentalFamily p')
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) (o' : ∀ n, cell (univ : Set Y) n → ℤˣ) (n : ℕ)
    (i : cell (univ : Set X) n) (j : cell (univ : Set Y) n) (hlift : f'.lift n j = f.lift n i)
    (ho : o' n j = o n i) :
    ((twistedFilteredMap hp hp' φ hθ).f n).hom (f.twistedCellClass hp φ o n i) =
      f'.twistedCellClass hp' φ o' n j := by
  rw [f.twistedCellClass_eq, f'.twistedCellClass_eq, hlift, ho]
  refine (((twistedFilteredMap hp hp' φ hθ).f n).hom.map_smul _ _).trans ?_
  refine congrArg (fun t => (((o n i : ℤˣ) : ℤ) : F) • t) ?_
  refine (twistedFilteredMap_mk hp hp' φ hθ n _).trans ?_
  exact congrArg (ExtendScalars.mk φ)
    (RelCWComplex.filteredChainMap_cellClass ℤ p p' (univ : Set X) (univ : Set Y)
      (ContinuousMap.id E) hθ n (f.lift n i) (f.lift_mem_liftedSkeletonLT n i)
      (f.lift_mem_liftedSkeletonLT_of_norm_eq_one n i))

/-- The chain map of the base sends the chain of the projection of a cell of a fundamental
family to the chain of its projection to the second base. -/
theorem FundamentalFamily.filteredChainMap_cellClass_comp (R : Type*) [CommRing R]
    (q : C(X, Y)) (hq : ∀ e, p' e = q (p e))
    (hsk : ∀ n : ℕ, MapsTo q (RelCWComplex.skeletonLT (univ : Set X) n)
      (RelCWComplex.skeletonLT (univ : Set Y) n))
    (f : FundamentalFamily p) (n : ℕ) (i : cell (univ : Set X) n) :
    (RelCWComplex.filteredChainMap R (id : X → X) (id : Y → Y) (univ : Set X) (univ : Set Y) q
      hsk n).hom (RelCWComplex.cellClass R (id : X → X) (univ : Set X) n (p.comp (f.lift n i))) =
      RelCWComplex.cellClass R (id : Y → Y) (univ : Set Y) n (p'.comp (f.lift n i)) := by
  have h1 := RelCWComplex.filteredChainMap_cellClass R (id : X → X) (id : Y → Y)
    (univ : Set X) (univ : Set Y) q hsk n (p.comp (f.lift n i))
    (f.lift_mem_liftedSkeletonLT n i) (f.lift_mem_liftedSkeletonLT_of_norm_eq_one n i)
  have h3 : q.comp (p.comp (f.lift n i)) = p'.comp (f.lift n i) :=
    ContinuousMap.ext fun v => (hq _).symm
  rw [h3] at h1
  exact h1

/-- **The coefficients of a coarse cell in the fine twisted complex at cells met only once.**
Let `E` cover two CW complexes `X` and `Y` compatibly with a map `q : X → Y` that carries
skeleta into skeleta.  Let `i` be a cell of `X` and `l` a cell of `Y` of the same dimension,
with lifts in fundamental families, such that no non-trivial translate of the open cell `l`
meets the closed cell `i`.  Then the coefficient of the image of `1 ⊗ ẽ_i` at `1 ⊗ ẽ_l` in the
twisted complex of `Y` is the integral coefficient of the image of the cell `i` at the cell
`l` in the cellular chain complex of `Y`. -/
theorem FundamentalFamily.repr_twistedFilteredMap_twistedCellClass
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)
    (φ : MonoidAlgebra ℤ G →+* F) (q : C(X, Y)) (hq : ∀ e, p' e = q (p e))
    (hsk : ∀ n : ℕ, MapsTo q (RelCWComplex.skeletonLT (univ : Set X) n)
      (RelCWComplex.skeletonLT (univ : Set Y) n))
    (hθ : ∀ n, MapsTo (ContinuousMap.id E) (RelCWComplex.liftedSkeletonLT p (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT p' (univ : Set Y) n))
    (f : FundamentalFamily p) (f' : FundamentalFamily p')
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) (o' : ∀ n, cell (univ : Set Y) n → ℤˣ) (n : ℕ)
    (i : cell (univ : Set X) n) {N' : ℕ} (ord' : Fin N' ≃ cell (univ : Set Y) n)
    (c' : Module.Basis (Fin N') F ((twistedCellularChainComplex hp' φ).X n))
    (hc' : ∀ l, c' l = f'.twistedCellClass hp' φ o' n (ord' l))
    (d' : Module.Basis (Fin N') ℤ
      ((RelCWComplex.cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).X n))
    (hd' : ∀ l, d' l = o' n (ord' l) • RelCWComplex.cellClass ℤ (id : Y → Y) (univ : Set Y) n
      (p'.comp (f'.lift n (ord' l))))
    (l : Fin N')
    (hdisj : ∀ g : G, g ≠ 1 → ∀ v : closedBall (0 : Fin n → ℝ) 1, ‖(v : Fin n → ℝ)‖ < 1 →
      g • f'.lift n (ord' l) v ∉ range (f.lift n i)) :
    c'.repr (((twistedFilteredMap hp hp' φ hθ).f n).hom (f.twistedCellClass hp φ o n i)) l =
      ((d'.repr (((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y)
        (univ : Set X) (univ : Set Y) q hsk).f n).hom
          (o n i • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
            (p.comp (f.lift n i)))) l : ℤ) : F) := by
  have hg' : ∀ v, f.lift n i v ∈ RelCWComplex.liftedSkeletonLT p' (univ : Set Y) (n + 1) :=
    fun v => hθ (n + 1) (f.lift_mem_liftedSkeletonLT n i v)
  have hsph' : ∀ v ∈ {v : closedBall (0 : Fin n → ℝ) 1 | ‖(v : Fin n → ℝ)‖ = 1},
      f.lift n i v ∈ RelCWComplex.liftedSkeletonLT p' (univ : Set Y) n :=
    fun v hv => hθ n (f.lift_mem_liftedSkeletonLT_of_norm_eq_one n i v hv)
  obtain ⟨y, hy⟩ := RelCWComplex.exists_cellClass_eq_map ℤ p' (univ : Set Y) n (f.lift n i)
    hg' hsph'
  have key := FundamentalFamily.repr_mk_map_eq_intCast_repr hp' φ f' o' n ord' c' hc' d' hd'
    (image_subset_range _ _) (RelCWComplex.mapsTo_id_range_liftedSkeletonLT p' (univ : Set Y) hg')
    (RelCWComplex.mapsTo_id_image_liftedSkeletonLT p' (univ : Set Y) hsph') y l hdisj
  rw [← hy] at key
  -- the twisted side
  have hL : ((twistedFilteredMap hp hp' φ hθ).f n).hom (f.twistedCellClass hp φ o n i) =
      (((o n i : ℤˣ) : ℤ) : F) •
        ExtendScalars.mk φ ((RelCWComplex.deckRepresentation ℤ (univ : Set Y) G
          (fun g _ => hp'.map_smul g) n).asModuleEquiv.symm
            (RelCWComplex.cellClass ℤ p' (univ : Set Y) n (f.lift n i))) := by
    rw [f.twistedCellClass_eq]
    refine (((twistedFilteredMap hp hp' φ hθ).f n).hom.map_smul _ _).trans ?_
    refine congrArg (fun t => (((o n i : ℤˣ) : ℤ) : F) • t) ?_
    refine (twistedFilteredMap_mk hp hp' φ hθ n _).trans ?_
    exact congrArg (ExtendScalars.mk φ)
      (RelCWComplex.filteredChainMap_cellClass ℤ p p' (univ : Set X) (univ : Set Y)
        (ContinuousMap.id E) hθ n (f.lift n i) (f.lift_mem_liftedSkeletonLT n i)
        (f.lift_mem_liftedSkeletonLT_of_norm_eq_one n i))
  -- the integral side
  have hR : ((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y)
      (univ : Set X) (univ : Set Y) q hsk).f n).hom
        (o n i • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
          (p.comp (f.lift n i))) = ((o n i : ℤˣ) : ℤ) •
        (RelCWComplex.filteredChainMap ℤ p' (id : Y → Y) (univ : Set Y) (univ : Set Y) p'
          (fun _ _ h => h) n).hom
            (RelCWComplex.cellClass ℤ p' (univ : Set Y) n (f.lift n i)) := by
    rw [Units.smul_def, map_zsmul]
    congr 1
    have h1 := RelCWComplex.filteredChainMap_cellClass ℤ (id : X → X) (id : Y → Y)
      (univ : Set X) (univ : Set Y) q hsk n (p.comp (f.lift n i))
      (f.lift_mem_liftedSkeletonLT n i) (f.lift_mem_liftedSkeletonLT_of_norm_eq_one n i)
    have h2 := RelCWComplex.filteredChainMap_cellClass ℤ p' (id : Y → Y)
      (univ : Set Y) (univ : Set Y) p' (fun _ _ h => h) n (f.lift n i) hg'
      (fun v hv => hsph' v hv)
    have h3 : q.comp (p.comp (f.lift n i)) = p'.comp (f.lift n i) :=
      ContinuousMap.ext fun v => (hq _).symm
    rw [h3] at h1
    exact h1.trans h2.symm
  have e2 : d'.repr (((RelCWComplex.filteredChainComplexMap ℤ (id : X → X) (id : Y → Y)
      (univ : Set X) (univ : Set Y) q hsk).f n).hom
        (o n i • RelCWComplex.cellClass ℤ (id : X → X) (univ : Set X) n
          (p.comp (f.lift n i)))) l = ((o n i : ℤˣ) : ℤ) *
        d'.repr ((RelCWComplex.filteredChainMap ℤ p' (id : Y → Y) (univ : Set Y) (univ : Set Y) p'
          (fun _ _ h => h) n).hom
            (RelCWComplex.cellClass ℤ p' (univ : Set Y) n (f.lift n i))) l := by
    rw [hR]
    refine (congrArg (fun t => t l) (map_zsmul d'.repr _ _)).trans ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
  rw [hL, e2]
  refine (congrArg (fun t => t l) (c'.repr.map_smul _ _)).trans ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
  exact congrArg (fun t => (((o n i : ℤˣ) : ℤ) : F) * t) key

end Two

end Topology.CWComplex
