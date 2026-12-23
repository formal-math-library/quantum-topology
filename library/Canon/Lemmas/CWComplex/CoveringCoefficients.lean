import Canon.Lemmas.CWComplex.CellularCoefficientChange
import Canon.Lemmas.CWComplex.TorsionQuotient
import Canon.Lemmas.EulerStructure.FamilyCoordinates

/-!
# Cellular chains of a quotient covering with coefficients in a ring

Let `p : E → X` and `p' : E' → X` be regular coverings of a CW complex with groups `G` and
`G'`, and `Φ : E → E'` a continuous map over `X`, equivariant along a homomorphism
`κ : G → G'`.  For a commutative ring `R`, the map induced by `Φ` on integral cellular chains
followed by the change of coefficients from `ℤ` to `R` is an additive map
`C_n(E; ℤ) → C_n(E'; R)` which commutes with the differentials, is semilinear along the ring
homomorphism `ℤ[G] → R[G']` induced by `κ`, and sends lifted cells to their images.  So the
matrices of the differentials of `C_*(E'; R)` over `R[G']`, in the bases of the images of the
cells of a fundamental family, are the images of the matrices of the differentials of
`C_*(E; ℤ)` over `ℤ[G]`.

## Main results

* `Topology.RelCWComplex.changeCoeff_cellClass_of_sphere`: change of coefficients along any
  ring homomorphism sends the chain of a cell to the chain of the same cell.
* `Topology.RelCWComplex.equivariantChangeCoeff`: change of coefficients from the integers on
  the cellular chains over a group ring; it is semilinear along `ℤ[G] → R[G]`
  (`equivariantChangeCoeff_smul`) and commutes with the differentials
  (`equivariantChangeCoeff_d`).
* `Module.Basis.repr_apply_of_semilinear`: coordinates under a semilinear map that sends a
  basis to a basis.
* `Topology.CWComplex.repr_d_eq_map_repr_d`: the matrices of the differentials of
  `C_*(E'; R)`.
-/

open CategoryTheory AlgebraicTopology Set Metric

universe u u' v w

/-- Let `Θ` be an additive map between modules over two rings, semilinear along a ring
homomorphism `π`, which sends the vectors of a basis `b` to the vectors of a basis `b'` with
the same indices.  The coordinates of `Θ y` are the images under `π` of those of `y`. -/
theorem Module.Basis.repr_apply_of_semilinear {Λ Λ' M M' ι : Type*} [Ring Λ] [Ring Λ']
    [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M'] (π : Λ →+* Λ') (Θ : M →+ M')
    (hΘ : ∀ (a : Λ) (x : M), Θ (a • x) = π a • Θ x) (b : Module.Basis ι Λ M)
    (b' : Module.Basis ι Λ' M') (hb : ∀ i, Θ (b i) = b' i) (y : M) (i : ι) :
    b'.repr (Θ y) i = π (b.repr y i) := by
  classical
  have h1 : Θ y = ∑ j ∈ (b.repr y).support, π (b.repr y j) • b' j := by
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hΘ, hb]
  rw [h1, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hi, map_zero]

namespace Topology.RelCWComplex

section CellClass

variable {R : Type v} {S : Type w} [CommRing R] [CommRing S] (ρ : R →+* S) {E : Type u}
  {X : Type u'} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] (p : E → X) (C : Set X)
  {D : Set X} [RelCWComplex C D] (n : ℕ)

/-- Change of coefficients along any ring homomorphism sends the cellular chain of a cell, a
map of the closed ball into the `n`-th stage that carries the sphere into the stage before, to
the cellular chain of the same cell. -/
theorem changeCoeff_cellClass_of_sphere (f : C(closedBall (0 : Fin n → ℝ) 1, E))
    (hf : ∀ x, f x ∈ liftedSkeletonLT p C (n + 1))
    (hsph : ∀ x : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      f x ∈ liftedSkeletonLT p C n) :
    relativeHomology.changeCoeff ρ (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n) n (cellClass R p C n f) =
      cellClass S p C n f := by
  have hc := isCycle_toRelativeChainComplex_ofSimplex_of_boundary R
    (liftedSkeletonLT_subset_succ p C n) n (f.comp (stdSimplex.toClosedBall n)) (fun _ => hf _)
    (fun z hz => hsph _ ((stdSimplex.norm_toClosedBall_eq_one_iff n z).2 hz))
  unfold cellClass
  rw [relativeHomology.ofSimplex_of_mem R _ _ _ n _ (fun _ => hf _),
    relativeHomology.ofSimplex_of_mem S _ _ _ n _ (fun _ => hf _),
    relativeHomology.changeCoeff_cycleClass ρ _ _ hc,
    singularChainComplexB.changeCoeff_ofSimplex]

end CellClass

section Equivariant

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] {p : E → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E]
  (hp : ∀ (g : G) (e : E), p (g • e) = p e)

/-- **Change of coefficients on equivariant cellular chains**: the additive map from the
cellular chains with integer coefficients, a module over `ℤ[G]`, to the cellular chains with
coefficients in a commutative ring `R`, a module over `R[G]`. -/
noncomputable def equivariantChangeCoeff (n : ℕ) :
    (equivariantCellularComplex ℤ C G hp).X n →+
      (equivariantCellularComplex R C G hp).X n :=
  relativeHomology.changeCoeff (Int.castRingHom R) (liftedSkeletonLT p C (n + 1))
    (liftedSkeletonLT p C n) (liftedSkeletonLT_subset_succ p C n) n

/-- Change of coefficients on equivariant cellular chains is semilinear along the ring
homomorphism `ℤ[G] → R[G]`. -/
theorem equivariantChangeCoeff_smul (n : ℕ) (r : MonoidAlgebra ℤ G)
    (x : (equivariantCellularComplex ℤ C G hp).X n) :
    equivariantChangeCoeff R C G hp n (r • x) =
      MonoidAlgebra.mapRingHom G (Int.castRingHom R) r • equivariantChangeCoeff R C G hp n x := by
  let θ : cellularChainGroup ℤ p C n →+ cellularChainGroup R p C n :=
    relativeHomology.changeCoeff (Int.castRingHom R) (liftedSkeletonLT p C (n + 1))
      (liftedSkeletonLT p C n) (liftedSkeletonLT_subset_succ p C n) n
  have hθ : ∀ (g : G) (y : cellularChainGroup ℤ p C n),
      θ ((deckRepresentation ℤ C G hp n) g y) = (deckRepresentation R C G hp n) g (θ y) :=
    fun g y => relativeHomology.changeCoeff_map (Int.castRingHom R) _ (smulMap G g) _ _ _ y
  have key : ∀ (r : MonoidAlgebra ℤ G) (y : cellularChainGroup ℤ p C n),
      θ ((deckRepresentation ℤ C G hp n).asAlgebraHom r y) =
        (deckRepresentation R C G hp n).asAlgebraHom
          (MonoidAlgebra.mapRingHom G (Int.castRingHom R) r) (θ y) := by
    intro r y
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact map_zero θ
    | add a b ha hb =>
      rw [map_add, map_add, map_add]
      exact (map_add θ _ _).trans (congrArg₂ (· + ·) ha hb)
    | single g a =>
      have e1 : (deckRepresentation ℤ C G hp n).asAlgebraHom (MonoidAlgebra.single g a) y =
          a • ((deckRepresentation ℤ C G hp n) g y) := by
        rw [Representation.asAlgebraHom_single]
        exact int_smul_eq_zsmul (cellularChainGroup ℤ p C n).isModule a _
      have e2 : (deckRepresentation R C G hp n).asAlgebraHom
          (MonoidAlgebra.single g (Int.castRingHom R a)) (θ y) =
          (Int.castRingHom R a) • ((deckRepresentation R C G hp n) g (θ y)) := by
        rw [Representation.asAlgebraHom_single]
        rfl
      rw [MonoidAlgebra.mapRingHom_single, e1, e2, map_zsmul, hθ]
      exact (Int.cast_smul_eq_zsmul R a _).symm
  exact key r x

/-- Change of coefficients on equivariant cellular chains commutes with the differentials. -/
theorem equivariantChangeCoeff_d (n : ℕ)
    (x : (equivariantCellularComplex ℤ C G hp).X (n + 1)) :
    equivariantChangeCoeff R C G hp n
        (((equivariantCellularComplex ℤ C G hp).d (n + 1) n).hom x) =
      ((equivariantCellularComplex R C G hp).d (n + 1) n).hom
        (equivariantChangeCoeff R C G hp (n + 1) x) := by
  refine (congrArg (equivariantChangeCoeff R C G hp n)
    (equivariantCellularComplex_d_hom_apply ℤ C G hp n x)).trans ?_
  refine Eq.trans ?_ (equivariantCellularComplex_d_hom_apply R C G hp n _).symm
  exact changeCoeff_cellularDifferential (Int.castRingHom R) p C n x

/-- Change of coefficients on equivariant cellular chains sends the chain of a cell, a map of
the closed ball into the `n`-th stage that carries the sphere into the stage before, to the
chain of the same cell. -/
theorem equivariantChangeCoeff_equivariantCellClass (n : ℕ)
    (f : C(closedBall (0 : Fin n → ℝ) 1, E)) (hf : ∀ x, f x ∈ liftedSkeletonLT p C (n + 1))
    (hsph : ∀ x : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      f x ∈ liftedSkeletonLT p C n) :
    equivariantChangeCoeff R C G hp n (equivariantCellClass ℤ C G hp n f) =
      equivariantCellClass R C G hp n f :=
  changeCoeff_cellClass_of_sphere (Int.castRingHom R) p C n f hf hsph

end Equivariant

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : C(E, X)} {p' : C(E', X)} {G : Type w} [Group G]
  [MulAction G E] [ContinuousConstSMul G E] {G' : Type w} [Group G'] [MulAction G' E']
  [ContinuousConstSMul G' E']

/-- **The matrices of the differentials of a quotient covering, with coefficients.**  Let
`p : E → X` and `p' : E' → X` be regular coverings of a CW complex with groups `G` and `G'`,
`Φ : E → E'` a continuous map over `X` that is equivariant along a homomorphism `κ : G → G'`,
`f` a fundamental family of cells of `E` and `f'` the family of their images in `E'`.  For a
commutative ring `R`, the matrix of the differential `C_{n+1}(E'; R) → C_n(E'; R)` over
`R[G']`, in the bases of the cells of `f'`, is the image under the ring homomorphism
`ℤ[G] → R[G']` induced by `κ` of the matrix of the differential `C_{n+1}(E; ℤ) → C_n(E; ℤ)`
over `ℤ[G]`, in the bases of the cells of `f`. -/
theorem repr_d_eq_map_repr_d (R : Type v) [CommRing R] (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e)
    (f : FundamentalFamily p) (f' : FundamentalFamily p')
    (hf : ∀ n i v, f'.lift n i v = Φ (f.lift n i v)) (n : ℕ)
    (b₁ : Module.Basis (cell (univ : Set X) (n + 1)) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X (n + 1)))
    (hb₁ : ∀ i, b₁ i = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) (n + 1) (f.lift (n + 1) i))
    (b₀ : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n))
    (hb₀ : ∀ i, b₀ i = RelCWComplex.equivariantCellClass ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n i))
    (b₁' : Module.Basis (cell (univ : Set X) (n + 1)) (MonoidAlgebra R G')
      ((RelCWComplex.equivariantCellularComplex R (univ : Set X) G'
        fun g _ => hp'.map_smul g).X (n + 1)))
    (hb₁' : ∀ i, b₁' i = RelCWComplex.equivariantCellClass R (univ : Set X) G'
      (fun g _ => hp'.map_smul g) (n + 1) (f'.lift (n + 1) i))
    (b₀' : Module.Basis (cell (univ : Set X) n) (MonoidAlgebra R G')
      ((RelCWComplex.equivariantCellularComplex R (univ : Set X) G'
        fun g _ => hp'.map_smul g).X n))
    (hb₀' : ∀ i, b₀' i = RelCWComplex.equivariantCellClass R (univ : Set X) G'
      (fun g _ => hp'.map_smul g) n (f'.lift n i))
    (i : cell (univ : Set X) (n + 1)) (j : cell (univ : Set X) n) :
    b₀'.repr (((RelCWComplex.equivariantCellularComplex R (univ : Set X) G'
        fun g _ => hp'.map_smul g).d (n + 1) n).hom (b₁' i)) j =
      MonoidAlgebra.mapRingHom G' (Int.castRingHom R) (MonoidAlgebra.mapDomainRingHom ℤ κ
        (b₀.repr (((coveringCellularChainComplex hp).d (n + 1) n).hom (b₁ i)) j)) := by
  -- the semilinear map from the integral chains of `E` to the chains of `E'` over `R`
  let Θ : ∀ k, (coveringCellularChainComplex hp).X k →+
      (RelCWComplex.equivariantCellularComplex R (univ : Set X) G'
        fun g _ => hp'.map_smul g).X k := fun k =>
    (RelCWComplex.equivariantChangeCoeff R (univ : Set X) G' (fun g _ => hp'.map_smul g) k).comp
      (coveringChainAddHom hp hp' Φ hΦ k)
  have hΘsmul : ∀ k (r : MonoidAlgebra ℤ G) (x : (coveringCellularChainComplex hp).X k),
      Θ k (r • x) = ((MonoidAlgebra.mapRingHom G' (Int.castRingHom R)).comp
        (MonoidAlgebra.mapDomainRingHom ℤ κ)) r • Θ k x := by
    intro k r x
    change RelCWComplex.equivariantChangeCoeff R (univ : Set X) G' (fun g _ => hp'.map_smul g) k
      (coveringChainAddHom hp hp' Φ hΦ k (r • x)) = _
    rw [coveringChainAddHom_smul hp hp' κ Φ hΦ hΦG k r x,
      RelCWComplex.equivariantChangeCoeff_smul]
    rfl
  have hΘcell : ∀ k (l : cell (univ : Set X) k),
      Θ k (RelCWComplex.equivariantCellClass ℤ (univ : Set X) G (fun g _ => hp.map_smul g) k
        (f.lift k l)) =
      RelCWComplex.equivariantCellClass R (univ : Set X) G' (fun g _ => hp'.map_smul g) k
        (f'.lift k l) := by
    intro k l
    have h1 := RelCWComplex.equivariantCellularChainAddHom_equivariantCellClass ℤ (univ : Set X)
      (fun g _ => hp.map_smul g) (fun g _ => hp'.map_smul g) Φ hΦ k (f.lift k l)
      (f.lift_mem_liftedSkeletonLT k l) (f.lift_mem_liftedSkeletonLT_of_norm_eq_one k l)
    have h2 : Φ.comp (f.lift k l) = f'.lift k l := ContinuousMap.ext fun v => (hf k l v).symm
    rw [h2] at h1
    change RelCWComplex.equivariantChangeCoeff R (univ : Set X) G' (fun g _ => hp'.map_smul g) k
      (coveringChainAddHom hp hp' Φ hΦ k _) = _
    refine (congrArg _ h1).trans ?_
    exact RelCWComplex.equivariantChangeCoeff_equivariantCellClass R (univ : Set X) G'
      (fun g _ => hp'.map_smul g) k (f'.lift k l) (f'.lift_mem_liftedSkeletonLT k l)
      (f'.lift_mem_liftedSkeletonLT_of_norm_eq_one k l)
  have hΘd : ∀ x : (coveringCellularChainComplex hp).X (n + 1),
      Θ n (((coveringCellularChainComplex hp).d (n + 1) n).hom x) =
        ((RelCWComplex.equivariantCellularComplex R (univ : Set X) G'
          fun g _ => hp'.map_smul g).d (n + 1) n).hom (Θ (n + 1) x) := by
    intro x
    change RelCWComplex.equivariantChangeCoeff R (univ : Set X) G' (fun g _ => hp'.map_smul g) n
      (coveringChainAddHom hp hp' Φ hΦ n _) = _
    rw [coveringChainAddHom_d hp hp' Φ hΦ n x]
    exact RelCWComplex.equivariantChangeCoeff_d R (univ : Set X) G' (fun g _ => hp'.map_smul g)
      n _
  have h1 : b₁' i = Θ (n + 1) (b₁ i) := by rw [hb₁', hb₁, hΘcell]
  rw [h1, ← hΘd]
  exact Module.Basis.repr_apply_of_semilinear _ (Θ n) (hΘsmul n) b₀ b₀'
    (fun l => by rw [hb₀, hb₀', hΘcell]) _ j

end Topology.CWComplex
