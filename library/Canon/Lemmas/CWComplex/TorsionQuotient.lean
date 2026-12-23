/-
Reidemeister torsion along a map of coverings that is equivariant over a homomorphism of groups.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.Algebra.ExtendScalars
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CoveringIso
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Lemmas.CWComplex.TwistedFilteredMap
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Lemmas.Torsion.MatrixComplex

/-!
# Reidemeister torsion of a quotient of a covering

Let `p : E → X` and `p' : E' → X` be regular coverings of a CW complex with groups `G` and `G'`,
and let `Φ : E → E'` be a continuous map over `X` that is equivariant along a homomorphism
`κ : G → G'`; for surjective `κ` the space `E'` is the quotient of `E` by the kernel of `κ`.
The map induced by `Φ` on cellular chains is semilinear along `ℤ[G] → ℤ[G']` and sends lifted
cells to lifted cells.  For a ring homomorphism `ψ : ℤ[G'] → F` to a field it induces an
isomorphism of based complexes `F ⊗_{ψ ∘ κ} C_*(E) ≅ F ⊗_ψ C_*(E')`, so the two complexes have
the same torsion.

## Main results

* `Topology.RelCWComplex.equivariantCellularChainAddHom_smul`: the induced map of cellular
  chains is semilinear.
* `Topology.CWComplex.twistedQuotientMap`: the induced map `F ⊗_{ψ ∘ κ} C_n(E) → F ⊗_ψ C_n(E')`.
* `Topology.CWComplex.FundamentalFamily.isTorsion_iff_of_equivariant`: the torsions of a
  fundamental family and of its image agree.
* `Topology.CWComplex.IsReidemeisterTorsion.iff_of_equivariant`: for surjective `κ`, the
  Reidemeister torsions computed in `E'` with `ψ` are those computed in `E` with `ψ ∘ κ`.
-/

open CategoryTheory Limits AlgebraicTopology Set

universe u u' v w

namespace Topology.RelCWComplex

section Equivariant

variable (R : Type v) [CommRing R] {E E' : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace X] [T2Space X]
  {p : E → X} {p' : E' → X} (C : Set X) {D : Set X} [RelCWComplex C D]
  {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  {G' : Type w} [Group G'] [MulAction G' E'] [ContinuousConstSMul G' E']

/-- The map induced on cellular chains by a continuous map over the base that is equivariant
along a homomorphism `κ` of the groups intertwines the action of `g` with that of `κ g`. -/
theorem deckMap_cellularChainMap_of_monoidHom (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G') (e : E'), p' (g • e) = p' e) (κ : G →* G') (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ)
    (g : G) :
    deckMap R C G hp n g ≫ cellularChainMapB R C Φ hΦ n =
      cellularChainMapB R C Φ hΦ n ≫ deckMap R C G' hp' n (κ g) := by
  have h1 : Φ.comp (smulMap G g) = (smulMap G' (κ g)).comp Φ :=
    ContinuousMap.ext fun e => hΦG g e
  exact ((relativeHomology.map_comp R (smulMap G g) Φ _ _ _ _ _ _ _ n).symm.trans
    (relativeHomology.map_congr R h1 _ _ _ _ _ _ n)).trans
    (relativeHomology.map_comp R Φ (smulMap G' (κ g)) _ _ _ _ _ _ _ n)

/-- The map induced on the equivariant cellular chains by a continuous map over the base, as an
additive map between the modules of chains over the two group algebras. -/
noncomputable def equivariantCellularChainAddHom (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G') (e : E'), p' (g • e) = p' e) (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (n : ℕ) :
    (equivariantCellularComplex R C G hp).X n →+
      (equivariantCellularComplex R C G' hp').X n :=
  (cellularChainMapB R C Φ hΦ n).hom.toAddMonoidHom

/-- The map induced on cellular chains by a continuous map over the base that is equivariant
along a homomorphism `κ : G → G'` is semilinear along the induced homomorphism of group
algebras. -/
theorem equivariantCellularChainAddHom_smul (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G') (e : E'), p' (g • e) = p' e) (κ : G →* G') (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ)
    (r : MonoidAlgebra R G) (x : (equivariantCellularComplex R C G hp).X n) :
    equivariantCellularChainAddHom R C hp hp' Φ hΦ n (r • x) =
      MonoidAlgebra.mapDomainRingHom R κ r •
        equivariantCellularChainAddHom R C hp hp' Φ hΦ n x := by
  have h1 := Rep.to_Module_monoidAlgebra_map_aux _ _ (deckRepresentation R C G hp n)
    ((deckRepresentation R C G' hp' n).comp κ) (cellularChainMapB R C Φ hΦ n).hom
    (fun g => congrArg ModuleCat.Hom.hom
      (deckMap_cellularChainMap_of_monoidHom R C hp hp' κ Φ hΦ hΦG n g)) r x
  have h2 : ∀ r : MonoidAlgebra R G,
      MonoidAlgebra.lift R _ G ((deckRepresentation R C G' hp' n).comp κ) r =
        MonoidAlgebra.lift R _ G' (deckRepresentation R C G' hp' n)
          (MonoidAlgebra.mapDomainRingHom R κ r) := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, ha, hb, map_add (MonoidAlgebra.mapDomainRingHom R κ), map_add]
    | single g a => simp
  exact h1.trans (congrArg (fun A => A ((cellularChainMapB R C Φ hΦ n).hom x)) (h2 r))

/-- The additive maps induced on the equivariant cellular chains commute with the
differentials. -/
theorem equivariantCellularChainAddHom_d (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G') (e : E'), p' (g • e) = p' e) (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (n : ℕ)
    (x : (equivariantCellularComplex R C G hp).X (n + 1)) :
    equivariantCellularChainAddHom R C hp hp' Φ hΦ n
        (((equivariantCellularComplex R C G hp).d (n + 1) n).hom x) =
      ((equivariantCellularComplex R C G' hp').d (n + 1) n).hom
        (equivariantCellularChainAddHom R C hp hp' Φ hΦ (n + 1) x) := by
  refine (congrArg (equivariantCellularChainAddHom R C hp hp' Φ hΦ n)
    (equivariantCellularComplex_d_hom_apply R C G hp n x)).trans ?_
  refine Eq.trans ?_ (equivariantCellularComplex_d_hom_apply R C G' hp' n _).symm
  exact congrArg (fun f => f.hom x) (cellularDifferential_cellularChainMap R C Φ hΦ n)

/-- The additive map induced on the equivariant cellular chains sends the chain of a lifted
cell `f`, a map of the closed ball into the `n`-th stage that carries the sphere into the stage
before, to the chain of `Φ ∘ f`. -/
theorem equivariantCellularChainAddHom_equivariantCellClass
    (hp : ∀ (g : G) (e : E), p (g • e) = p e)
    (hp' : ∀ (g : G') (e : E'), p' (g • e) = p' e) (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (n : ℕ) (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E))
    (hf : ∀ x, f x ∈ liftedSkeletonLT p C (n + 1))
    (hsph : ∀ x : Metric.closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      f x ∈ liftedSkeletonLT p C n) :
    equivariantCellularChainAddHom R C hp hp' Φ hΦ n (equivariantCellClass R C G hp n f) =
      equivariantCellClass R C G' hp' n (Φ.comp f) :=
  filteredChainMap_cellClass R p p' C C Φ (mapsTo_liftedSkeletonLT_of_comp_eq C hΦ) n f hf hsph

end Equivariant

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [T2Space X] [CWComplex (univ : Set X)] {p : E → X} {p' : E' → X} {G : Type w} [Group G]
  [MulAction G E] {G' : Type w} [Group G'] [MulAction G' E'] {F : Type v} [Field F]

/-- The additive map `C_n(E) → C_n(E')` induced on the cellular chains of two regular
coverings of `X` by a continuous map `Φ : E → E'` over `X`. -/
noncomputable def coveringChainAddHom (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e) (n : ℕ) :
    (coveringCellularChainComplex hp).X n →+ (coveringCellularChainComplex hp').X n :=
  haveI := hp.toContinuousConstSMul
  haveI := hp'.toContinuousConstSMul
  RelCWComplex.equivariantCellularChainAddHom ℤ (univ : Set X) (fun g _ => hp.map_smul g)
    (fun g _ => hp'.map_smul g) Φ hΦ n

/-- If `Φ` is equivariant along a homomorphism `κ : G → G'` of the groups of the coverings, the
induced map of cellular chains is semilinear along `ℤ[G] → ℤ[G']`. -/
theorem coveringChainAddHom_smul (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ)
    (r : MonoidAlgebra ℤ G) (x : (coveringCellularChainComplex hp).X n) :
    coveringChainAddHom hp hp' Φ hΦ n (r • x) =
      MonoidAlgebra.mapDomainRingHom ℤ κ r • coveringChainAddHom hp hp' Φ hΦ n x :=
  haveI := hp.toContinuousConstSMul
  haveI := hp'.toContinuousConstSMul
  RelCWComplex.equivariantCellularChainAddHom_smul ℤ (univ : Set X) _ _ κ Φ hΦ hΦG n r x

/-- The linear map `F ⊗_{ψ ∘ κ} C_n(E) → F ⊗_ψ C_n(E')`, `a ⊗ c ↦ a ⊗ Φ_*(c)`, induced by a
continuous map `Φ : E → E'` over `X` between the total spaces of two regular coverings with
groups `G` and `G'`, equivariant along a homomorphism `κ : G → G'`. -/
noncomputable def twistedQuotientMap (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') (ψ : MonoidAlgebra ℤ G' →+* F)
    (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ) :
    (twistedCellularChainComplex hp (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).X n →ₗ[F]
      (twistedCellularChainComplex hp' ψ).X n :=
  ExtendScalars.lift (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))
    ((ExtendScalars.mk ψ).comp (coveringChainAddHom hp hp' Φ hΦ n))
    (fun s m => (congrArg (ExtendScalars.mk ψ)
      (coveringChainAddHom_smul hp hp' κ Φ hΦ hΦG n s m)).trans (ExtendScalars.mk_smul ψ _ _))

/-- The map of twisted chains sends `1 ⊗ y` to `1 ⊗ Φ_*(y)`. -/
theorem twistedQuotientMap_mk (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') (ψ : MonoidAlgebra ℤ G' →+* F)
    (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ)
    (y : (coveringCellularChainComplex hp).X n) :
    twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n
        (ExtendScalars.mk (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) y) =
      ExtendScalars.mk ψ (coveringChainAddHom hp hp' Φ hΦ n y) :=
  ExtendScalars.lift_mk _ _ _ y

/-- The maps induced on the cellular chains of two coverings commute with the differentials. -/
theorem coveringChainAddHom_d (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e) (n : ℕ)
    (x : (coveringCellularChainComplex hp).X (n + 1)) :
    coveringChainAddHom hp hp' Φ hΦ n (((coveringCellularChainComplex hp).d (n + 1) n).hom x) =
      ((coveringCellularChainComplex hp').d (n + 1) n).hom
        (coveringChainAddHom hp hp' Φ hΦ (n + 1) x) :=
  haveI := hp.toContinuousConstSMul
  haveI := hp'.toContinuousConstSMul
  RelCWComplex.equivariantCellularChainAddHom_d ℤ (univ : Set X) _ _ Φ hΦ n x

/-- The maps of twisted chains commute with the differentials. -/
theorem twistedQuotientMap_d (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') (ψ : MonoidAlgebra ℤ G' →+* F)
    (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (n : ℕ)
    (x : (twistedCellularChainComplex hp
      (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).X (n + 1)) :
    twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n
        (((twistedCellularChainComplex hp
          (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).d (n + 1) n).hom x) =
      ((twistedCellularChainComplex hp' ψ).d (n + 1) n).hom
        (twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG (n + 1) x) := by
  have := hp.toContinuousConstSMul
  have := hp'.toContinuousConstSMul
  have key : (twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n).comp
        ((twistedCellularChainComplex hp
          (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).d (n + 1) n).hom =
      ((twistedCellularChainComplex hp' ψ).d (n + 1) n).hom.comp
        (twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG (n + 1)) := by
    refine ExtendScalars.hom_ext (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) fun y => ?_
    change twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n
        (((twistedCellularChainComplex hp
          (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).d (n + 1) n).hom
            (ExtendScalars.mk _ y)) =
      ((twistedCellularChainComplex hp' ψ).d (n + 1) n).hom
        (twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG (n + 1) (ExtendScalars.mk _ y))
    refine (congrArg (twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n)
      (twistedCellularChainComplex_d_mk hp _ n y)).trans ?_
    refine (twistedQuotientMap_mk hp hp' κ ψ Φ hΦ hΦG n _).trans ?_
    refine Eq.trans ?_ (congrArg ((twistedCellularChainComplex hp' ψ).d (n + 1) n).hom
      (twistedQuotientMap_mk hp hp' κ ψ Φ hΦ hΦG (n + 1) y)).symm
    refine Eq.trans ?_ (twistedCellularChainComplex_d_mk hp' ψ n _).symm
    exact congrArg (ExtendScalars.mk ψ) (coveringChainAddHom_d hp hp' Φ hΦ n y)
  exact congrArg (fun f => f x) key

/-- The map of twisted chains sends the vector `1 ⊗ (± ẽ)` of a cell `ẽ` of a fundamental
family of `E` to the vector of the cell `Φ ∘ ẽ` of `E'`, with the same sign. -/
theorem twistedQuotientMap_twistedCellClass (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (κ : G →* G') (ψ : MonoidAlgebra ℤ G' →+* F)
    (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e)
    (f : FundamentalFamily p) (f' : FundamentalFamily p')
    (hf : ∀ n i v, f'.lift n i v = Φ (f.lift n i v))
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) (n : ℕ) (i : cell (univ : Set X) n) :
    twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n
        (f.twistedCellClass hp (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) o n i) =
      f'.twistedCellClass hp' ψ o n i := by
  have := hp.toContinuousConstSMul
  have := hp'.toContinuousConstSMul
  have hmem : ∀ x, f.lift n i x ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) (n + 1) := by
    intro x
    change p (f.lift n i x) ∈
      (RelCWComplex.skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)
    rw [f.apply_lift, Nat.cast_add_one]
    exact RelCWComplex.closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩
  have hsph : ∀ x : Metric.closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ = 1 →
      f.lift n i x ∈ RelCWComplex.liftedSkeletonLT p (univ : Set X) n := by
    intro x hx
    change p (f.lift n i x) ∈ (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ∞) : Set X)
    rw [f.apply_lift]
    exact (RelCWComplex.map_mem_skeletonLT_iff i x.2).2 (mem_sphere_zero_iff_norm.2 hx)
  have h2 : Φ.comp (f.lift n i) = f'.lift n i := ContinuousMap.ext fun v => (hf n i v).symm
  have h3 := RelCWComplex.equivariantCellularChainAddHom_equivariantCellClass ℤ (univ : Set X)
    (fun g _ => hp.map_smul g) (fun g _ => hp'.map_smul g) Φ hΦ n (f.lift n i) hmem hsph
  rw [h2] at h3
  unfold FundamentalFamily.twistedCellClass
  refine (twistedQuotientMap_mk hp hp' κ ψ Φ hΦ hΦG n _).trans (congrArg (ExtendScalars.mk ψ) ?_)
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  exact congrArg (fun y => (o n i : ℤ) • y) h3

/-- **The torsion is carried along a map of coverings.**  Let `p : E → X` and `p' : E' → X` be
regular coverings of a CW complex with groups `G` and `G'`, and `Φ : E → E'` a continuous map
over `X` that is equivariant along a homomorphism `κ : G → G'`.  For a ring homomorphism
`ψ : ℤ[G'] → F`, a fundamental family `f` of cells of `E` and the family `f'` of their images
under `Φ`, the complexes `F ⊗_{ψ ∘ κ} C_*(E)` and `F ⊗_ψ C_*(E')`, based by the two families
with the same orientations and order, have the same torsion, provided `X` has no cells of
dimension above `m`. -/
theorem FundamentalFamily.isTorsion_iff_of_equivariant {hp : IsQuotientCoveringMap p G}
    {hp' : IsQuotientCoveringMap p' G'} (κ : G →* G') (ψ : MonoidAlgebra ℤ G' →+* F)
    (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e)
    {f : FundamentalFamily p} {f' : FundamentalFamily p'}
    (hf : ∀ n i v, f'.lift n i v = Φ (f.lift n i v))
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set X) n) (m : ℕ) (hm : ∀ i, m < i → k i = 0)
    (t : F) :
    f.IsTorsion hp (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) o ord t ↔
      f'.IsTorsion hp' ψ o ord t := by
  have := hp.toContinuousConstSMul
  have := hp'.toContinuousConstSMul
  obtain ⟨B, hB⟩ := RelCWComplex.exists_basis_extendScalars hp
    (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) f o ord
  obtain ⟨B', hB'⟩ := RelCWComplex.exists_basis_extendScalars hp' ψ f' o ord
  have hcell := twistedQuotientMap_twistedCellClass hp hp' κ ψ Φ hΦ hΦG f f' hf o
  let θ : ∀ n, (twistedCellularChainComplex hp
      (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).X n ≃ₗ[F]
      (twistedCellularChainComplex hp' ψ).X n := fun n => (B n).equiv (B' n) (Equiv.refl _)
  have hθ : ∀ n x, θ n x = twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n x := by
    intro n x
    have h1 : (θ n : _ →ₗ[F] _) = twistedQuotientMap hp hp' κ ψ Φ hΦ hΦG n := by
      refine (B n).ext fun j => ?_
      have h2 : θ n (B n j) = B' n j := (B n).equiv_apply j (B' n) (Equiv.refl _)
      refine h2.trans ?_
      rw [hB, hB']
      exact (hcell n (ord n j)).symm
    exact congrArg (fun g => g x) h1
  have hcomm : ∀ i (x : (twistedCellularChainComplex hp
      (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).X (i + 1)),
      θ i (((twistedCellularChainComplex hp
        (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ))).d (i + 1) i).hom x) =
        ((twistedCellularChainComplex hp' ψ).d (i + 1) i).hom (θ (i + 1) x) := by
    intro i x
    rw [hθ, hθ]
    exact twistedQuotientMap_d hp hp' κ ψ Φ hΦ hΦG i x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun n => (c n).map (θ n), fun n j => ?_,
      Torsion.acyclicTorsion_eq_of_linearEquiv c θ hcomm m hm⟩
    rw [Module.Basis.map_apply, hc, hθ]
    exact hcell n (ord n j)
  · rintro ⟨c', hc', rfl⟩
    refine ⟨fun n => (c' n).map (θ n).symm, fun n j => ?_,
      Torsion.acyclicTorsion_eq_of_linearEquiv c' (fun n => (θ n).symm) (fun i x => ?_) m hm⟩
    · rw [Module.Basis.map_apply, hc', LinearEquiv.symm_apply_eq, hθ]
      exact (hcell n (ord n j)).symm
    · refine (θ i).injective ?_
      rw [LinearEquiv.apply_symm_apply, hcomm, LinearEquiv.apply_symm_apply]

/-- **Reidemeister torsion is carried along a map of coverings.**  Let `p : E → X` and
`p' : E' → X` be regular coverings of a finite CW complex with groups `G` and `G'`, and
`Φ : E → E'` a continuous map over `X`, equivariant along a surjective homomorphism
`κ : G → G'`; so `E'` is the quotient of `E` by the kernel of `κ`.  Then for every ring
homomorphism `ψ : ℤ[G'] → F` to a field the Reidemeister torsions of `X` computed in `E'` with
`ψ` are those computed in `E` with `ψ ∘ κ`. -/
theorem IsReidemeisterTorsion.iff_of_equivariant [Finite (univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G') (κ : G →* G')
    (hκ : Function.Surjective κ) (ψ : MonoidAlgebra ℤ G' →+* F) (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (τ : F) :
    IsReidemeisterTorsion hp (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) τ ↔
      IsReidemeisterTorsion hp' ψ τ := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  have hk : ∀ (k : ℕ → ℕ) (_ : ∀ n, Fin (k n) ≃ cell (univ : Set X) n) (i : ℕ),
      m < i → k i = 0 := by
    intro k ord i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have push : ∀ f : FundamentalFamily p, ∃ f' : FundamentalFamily p',
      ∀ n i v, f'.lift n i v = Φ (f.lift n i v) := fun f =>
    ⟨FundamentalFamily.mk hp'.isCoveringMap (fun n i => Φ.comp (f.lift n i))
      (fun n i v => (hΦ _).trans (f.apply_lift n i v)), fun _ _ _ => rfl⟩
  constructor
  · rintro ⟨f, o, k, ord, h⟩
    obtain ⟨f', hf'⟩ := push f
    exact ⟨f', o, k, ord,
      (FundamentalFamily.isTorsion_iff_of_equivariant κ ψ Φ hΦ hΦG hf' o ord m (hk k ord) τ).1 h⟩
  · rintro ⟨f', o, k, ord, h⟩
    obtain ⟨f₀⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
    have key : ∀ (n : ℕ) (i : cell (univ : Set X) n), ∃ x : E,
        p x = map (C := (univ : Set X)) n i 0 ∧
          Φ x = f'.lift n i ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
      intro n i
      have h1 : p' (f'.lift n i ⟨0, Metric.mem_closedBall_self zero_le_one⟩) =
          p' (Φ (f₀.lift n i ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) := by
        rw [hΦ, f'.apply_lift, f₀.apply_lift]
      obtain ⟨g', hg'⟩ := hp'.apply_eq_iff_mem_orbit.1 h1
      obtain ⟨g, rfl⟩ := hκ g'
      refine ⟨g • f₀.lift n i ⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_, ?_⟩
      · rw [hp.map_smul, f₀.apply_lift]
      · rw [hΦG]
        exact hg'
    choose x hx1 hx2 using key
    obtain ⟨f, hf⟩ := (FundamentalFamily.existsUnique_lift_zero_eq hp.isCoveringMap x hx1).exists
    obtain ⟨f'', hf''⟩ := push f
    have heq : f'' = f' := FundamentalFamily.eq_of_lift_zero_eq fun n i => by
      rw [hf'', hf, hx2]
    subst heq
    exact ⟨f, o, k, ord,
      (FundamentalFamily.isTorsion_iff_of_equivariant κ ψ Φ hΦ hΦG hf'' o ord m (hk k ord) τ).2 h⟩

end Topology.CWComplex
