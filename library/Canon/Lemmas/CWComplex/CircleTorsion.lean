/-
The torsion of the cellular chain complex of the line over the circle.
-/
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.Algebra.ExtendScalars
import Canon.Lemmas.Torsion.TwoTerm

/-!
# The torsion of the universal covering of the circle

Let `G` be the group of the translations of the line by integers, `g` the translation by `1`,
and `φ : ℤ[G] → F` a ring homomorphism to a field, with `t = φ(g)`.  The complex
`F ⊗_φ C_*(ℝ)`, for the cellular chain complex of the line over the circle with one vertex and
one edge, is `F → F` with differential the multiplication by `± t ^ m (t - 1)` in the bases
given by a lift of the vertex and a lift of the edge.  Hence its torsion is
`± t ^ m (t - 1)⁻¹`, for `t ≠ 1`, and the complex is not acyclic for `t = 1`.

## Main results

* `Torsion.acyclicTorsion_of_rank_one`: the torsion of a based complex `F → F` in degrees `1`
  and `0` with differential the multiplication by `α` is `α⁻¹`.
* `UnitAddCircle.card_of_equiv_cell`: the numbers of cells of the circle;
  `UnitAddCircle.cellCount`, `UnitAddCircle.cellOrder`: a numbering of the cells.
* `UnitAddCircle.map_of_deck`: the image under `φ` of the translation by `k` is `t ^ k`.
* `UnitAddCircle.deckCharacter t`: the ring homomorphism `ℤ[G] → F` with `g ↦ t`.
* `UnitAddCircle.map_mk_equivariantCellClass_edgeLift`: the differential of `F ⊗_φ C_*(ℝ)`.
* `UnitAddCircle.exists_basis_extendScalars`: the cells of a fundamental family, with any
  orientations and orders, give bases of `F ⊗_φ C_*(ℝ)`.
* `UnitAddCircle.acyclicTorsion_extendScalars`: the torsion for these bases.
* `UnitAddCircle.acyclic_extendScalars_iff`: the complex is acyclic exactly when `t ≠ 1`.
* `UnitAddCircle.acyclicTorsion_extendScalars_of_d_eq`: the torsion of any covering space of
  the circle with a group acting on it, from the differential of a lift of the edge.
* `UnitAddCircle.d_equivariantCellClass_edgeLift_of_smul`,
  `UnitAddCircle.acyclicTorsion_extendScalars_of_smul`: the differential and the torsion for any
  group acting on the line by translations by integers, with an element acting as the translation
  by `1`; for instance the first homology group of the circle, for which the line is the
  maximal abelian covering.
-/

open CategoryTheory

namespace ExtendScalars

universe u v w

variable {S : Type w} [Ring S] {F : Type u} [CommRing F] (φ : S →+* F)

/-- A vector `1 ⊗ (n x)`, for an integer `n`, is the multiple of `1 ⊗ x` by `n`. -/
theorem mk_zsmul {M : Type v} [AddCommGroup M] [Module S M] (n : ℤ) (x : M) :
    mk φ (n • x) = (n : F) • mk φ x := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

end ExtendScalars

namespace Torsion

universe u v

variable {F : Type u} [Field F]

/-- The torsion of a based complex `F → F` in degrees `1` and `0`: if the complex vanishes
above degree `1`, its chain spaces of degrees `0` and `1` have bases of one vector, and the
differential sends the basis vector of degree `1` to `α` times that of degree `0`, then the
torsion is `α⁻¹`. -/
theorem acyclicTorsion_of_rank_one (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, 2 ≤ i → n i = 0) (h0 : n 0 = 1)
    (h1 : n 1 = 1) (α : F) (hα : ∀ (j : Fin (n 1)) (j' : Fin (n 0)),
      (C.d 1 0).hom (c 1 j) = α • c 0 j') :
    acyclicTorsion C c = α⁻¹ := by
  rw [acyclicTorsion_twoTerm C c hn]
  congr 1
  unfold bracket
  rw [dif_pos (h0.trans h1.symm)]
  have h2 : ((fun j => (C.d 1 0).hom (c 1 j)) ∘ Fin.cast (h0.trans h1.symm)) =
      fun j' : Fin (n 0) => α • c 0 j' := funext fun j' => hα _ j'
  rw [h2, (c 0).det.map_smul_univ (fun _ => α) (c 0), Module.Basis.det_self, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, h0, pow_one, smul_eq_mul, mul_one]

end Torsion

open AlgebraicTopology Topology.RelCWComplex Set

namespace UnitAddCircle

attribute [local instance] cwComplex uniqueCellZero uniqueCellOne continuousConstSMul_deck

universe u

variable {F : Type u} [Field F]
  (φ : MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) →+* F)

/-- The numbers of cells of the circle: a numbering of its cells in every dimension has one
vertex, one edge and no cells of dimension at least `2`. -/
theorem card_of_equiv_cell {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n) :
    k 0 = 1 ∧ k 1 = 1 ∧ ∀ n, 2 ≤ n → k n = 0 := by
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · have h := Fintype.card_congr (ord 0)
    rwa [Fintype.card_fin, Fintype.card_unique] at h
  · have h := Fintype.card_congr (ord 1)
    rwa [Fintype.card_fin, Fintype.card_unique] at h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 m]
    have h1 := isEmpty_cell_add_two m
    have h2 : IsEmpty (Fin (k (m + 2))) := (ord (m + 2)).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩

/-- The number of cells of the circle in each dimension: one vertex, one edge, and no cells
of dimension at least `2`. -/
def cellCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- The numbering of the cells of the circle in each dimension. -/
def cellOrder : ∀ n, Fin (cellCount n) ≃ cell (univ : Set UnitAddCircle) n
  | 0 => Equiv.ofUnique (Fin 1) (cell (univ : Set UnitAddCircle) 0)
  | 1 => Equiv.ofUnique (Fin 1) (cell (univ : Set UnitAddCircle) 1)
  | n + 2 =>
    haveI := isEmpty_cell_add_two n
    Equiv.equivOfIsEmpty (Fin 0) (cell (univ : Set UnitAddCircle) (n + 2))

/-- The image under `φ` of the translation by `k` is the `k`-th power of the image `t` of the
translation by `1`. -/
theorem map_of_deck (k : ℤ) :
    φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck k)) =
      φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^ k := by
  have h := congrArg Units.val (map_zpow ((φ : _ →* F).comp
    (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))).toHomUnits
    (deck 1) k)
  rw [Units.val_zpow_eq_zpow_val, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits,
    ← deck_eq_zpow] at h
  exact h

/-- The ring homomorphism from the group ring of the translations of the line by integers to a
field `F` that sends the translation by `1` to the unit `t` of `F`. -/
noncomputable def deckCharacter (t : Fˣ) :
    MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) →+* F :=
  (MonoidAlgebra.lift ℤ F (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
    ((Units.coeHom F).comp ((zpowersHom Fˣ t).comp deckEquiv.symm.toMonoidHom))).toRingHom

/-- The homomorphism `deckCharacter t` sends the translation by `1` to `t`. -/
theorem deckCharacter_of_deck_one (t : Fˣ) :
    deckCharacter t
      (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) = t := by
  have h : deckEquiv.symm (deck 1) = Multiplicative.ofAdd (1 : ℤ) :=
    deckEquiv.symm_apply_eq.2 rfl
  change MonoidAlgebra.lift ℤ F (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) _
    (MonoidAlgebra.of ℤ _ (deck 1)) = _
  rw [MonoidAlgebra.lift_of]
  change ((zpowersHom Fˣ t (deckEquiv.symm (deck 1)) : Fˣ) : F) = t
  rw [h, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- The cells of any fundamental family of cells of the line over the circle, with any
orientations and in any order, give bases of the complex `F ⊗_φ C_*(ℝ)` in every degree: the
vectors `1 ⊗ (± ẽ)`. -/
theorem exists_basis_extendScalars (a b : ℤ) (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ)
    {k : ℕ → ℕ} (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n) :
    ∃ c : ∀ n, Module.Basis (Fin (k n)) F
        ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul)).X n),
      ∀ n j, c n j = ExtendScalars.mk φ (o n (ord n j) •
        equivariantCellClass ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n
          ((fundamentalFamily a b).lift n (ord n j))) := by
  obtain ⟨B, hB⟩ := exists_basis_equivariantCellClass ℤ a b
  have hu : ∀ n (j : Fin (k n)), IsUnit (((o n (ord n j) : ℤ) : F)) := fun n j =>
    (o n (ord n j)).isUnit.map (Int.castRingHom F)
  have key : ∀ n (j : Fin (k n)),
      ((ExtendScalars.basis φ (B n)).reindex (ord n).symm).isUnitSMul (hu n) j =
        ExtendScalars.mk φ (o n (ord n j) •
          equivariantCellClass ℤ (univ : Set UnitAddCircle)
            (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n
            ((fundamentalFamily a b).lift n (ord n j))) := by
    intro n j
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      ExtendScalars.basis_apply, hB, Units.smul_def, ExtendScalars.mk_zsmul]
  exact ⟨fun n => ((ExtendScalars.basis φ (B n)).reindex (ord n).symm).isUnitSMul (hu n), key⟩

/-- The differential of `F ⊗_φ C_*(ℝ)` sends the vector `1 ⊗ ẽ` of the edge `[b, b + 1]` to
`(t - 1) t ^ (b - a)` times the vector `1 ⊗ ṽ` of the vertex `a`, where `t` is the image under
`φ` of the translation by `1`. -/
theorem map_mk_equivariantCellClass_edgeLift (a b : ℤ) :
    ExtendScalars.map φ ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom
      (ExtendScalars.mk φ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b))) =
    ((φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) - 1) *
      φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^
        (b - a)) •
    ExtendScalars.mk φ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a)) := by
  rw [ExtendScalars.map_mk, d_equivariantCellClass_edgeLift ℤ a b, ExtendScalars.mk_smul,
    map_mul, map_sub, map_one, map_of_deck φ (b - a)]

/-- The vector `1 ⊗ ṽ` of a vertex of the line is not zero in `F ⊗_φ C_0(ℝ)`: it is a basis. -/
theorem mk_equivariantCellClass_vertexLift_ne_zero (a : ℤ) :
    ExtendScalars.mk φ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a)) ≠ 0 := by
  have h := (ExtendScalars.basis φ (zeroCellBasis ℤ a (ι := Unit))).ne_zero ()
  rwa [ExtendScalars.basis_apply, zeroCellBasis_apply] at h

/-- The differential of `F ⊗_φ C_*(ℝ)` sends the vector of the edge `[b, b + 1]` to `r` times
the vector of the vertex `a` only for `r = (t - 1) t ^ (b - a)`. -/
theorem map_mk_equivariantCellClass_edgeLift_eq_smul_iff (a b : ℤ) (r : F) :
    ExtendScalars.map φ ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom
      (ExtendScalars.mk φ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b))) =
      r • ExtendScalars.mk φ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a)) ↔
    r = (φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) - 1) *
      φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^
        (b - a) := by
  rw [map_mk_equivariantCellClass_edgeLift φ a b, eq_comm]
  exact (smul_left_injective F (mk_equivariantCellClass_vertexLift_ne_zero φ a)).eq_iff

/-- The torsion of the complex `F ⊗_φ C_*(ℝ)` with the bases given by the vertex `a` and the edge
`[b, b + 1]` of the line, with orientations `o` and in any order: it is
`± t ^ (a - b) (t - 1)⁻¹`, where `t` is the image under `φ` of the translation by `1` and the
sign is the product of the two orientations.  For `t = 1` this value is `0`. -/
theorem acyclicTorsion_extendScalars (a b : ℤ)
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n)
    (c : ∀ n, Module.Basis (Fin (k n)) F
      ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul)).X n))
    (hc : ∀ n j, c n j = ExtendScalars.mk φ (o n (ord n j) •
      equivariantCellClass ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul n
        ((fundamentalFamily a b).lift n (ord n j)))) :
    Torsion.acyclicTorsion (ExtendScalars.complex φ
        (equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul)) c =
      ((o 0 vertex : ℤ) : F) * ((o 1 edge : ℤ) : F) *
        φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^
          (a - b) *
        (φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) -
          1)⁻¹ := by
  obtain ⟨h0, h1, hn⟩ := card_of_equiv_cell ord
  have hinv : ∀ u : ℤˣ, (((u : ℤ) : F))⁻¹ = ((u : ℤ) : F) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : F) * ((u : ℤ) : F) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hα : ∀ (j : Fin (k 1)) (j' : Fin (k 0)),
      ((ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul)).d 1 0).hom (c 1 j) =
      (((o 1 edge : ℤ) : F) *
        φ ((MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
          MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck (b - a))) *
        ((o 0 vertex : ℤ) : F)) • c 0 j' := by
    intro j j'
    have key : ExtendScalars.map φ ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul).d 1 0).hom
        (ExtendScalars.mk φ (o 1 (ord 1 j) •
          equivariantCellClass ℤ (univ : Set UnitAddCircle)
            (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1
            ((fundamentalFamily a b).lift 1 (ord 1 j)))) =
        (((o 1 edge : ℤ) : F) *
          φ ((MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
            MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck (b - a))) *
          ((o 0 vertex : ℤ) : F)) •
        ExtendScalars.mk φ (o 0 (ord 0 j') •
          equivariantCellClass ℤ (univ : Set UnitAddCircle)
            (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0
            ((fundamentalFamily a b).lift 0 (ord 0 j'))) := by
      rw [eq_edge (ord 1 j), eq_vertex (ord 0 j'), fundamentalFamily_lift_one,
        fundamentalFamily_lift_zero, Units.smul_def, Units.smul_def, ExtendScalars.map_mk,
        map_zsmul, d_equivariantCellClass_edgeLift ℤ a b, ExtendScalars.mk_zsmul,
        ExtendScalars.mk_smul, ExtendScalars.mk_zsmul, smul_smul, smul_smul,
        mul_assoc _ ((o 0 vertex : ℤ) : F), hsq, mul_one]
    have e1 := congrArg ((ExtendScalars.complex φ
      (equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul)).d 1 0).hom (hc 1 j)
    have e0 := congrArg (fun x => (((o 1 edge : ℤ) : F) *
        φ ((MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1) - 1) *
          MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck (b - a))) *
        ((o 0 vertex : ℤ) : F)) • x) (hc 0 j')
    exact e1.trans (key.trans e0.symm)
  rw [Torsion.acyclicTorsion_of_rank_one _ c hn h0 h1 _ hα, map_mul, map_sub, map_one,
    map_of_deck φ (b - a), mul_inv, mul_inv, mul_inv, hinv, hinv, ← zpow_neg, neg_sub]
  ring

/-- The complex `F ⊗_φ C_*(ℝ)` is acyclic exactly when the image `t` under `φ` of the
translation by `1` is not `1`. -/
theorem acyclic_extendScalars_iff :
    (ExtendScalars.complex φ (equivariantCellularComplex ℤ (univ : Set UnitAddCircle)
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul)).Acyclic ↔
      φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ≠ 1 := by
  have hfin := finite_cwComplex
  have hcell : ∀ n, Finite (cell (univ : Set UnitAddCircle) n) := fun n =>
    Topology.RelCWComplex.FiniteType.finite_cell n
  obtain ⟨c, hc⟩ := exists_basis_extendScalars φ 0 0 (fun _ _ => 1)
    (fun n => (Finite.equivFin (cell (univ : Set UnitAddCircle) n)).symm)
  have h := acyclicTorsion_extendScalars φ 0 0 (fun _ _ => 1)
    (fun n => (Finite.equivFin (cell (univ : Set UnitAddCircle) n)).symm) c hc
  obtain ⟨-, -, hn⟩ := card_of_equiv_cell
    (fun n => (Finite.equivFin (cell (univ : Set UnitAddCircle) n)).symm)
  have h2 := Torsion.acyclicTorsion_eq_zero_iff c 1 (fun i hi => hn i hi)
  rw [h] at h2
  rw [← not_iff_not, ← h2]
  simp [sub_eq_zero]

section Covering

universe w

variable {E : Type} [TopologicalSpace E] {p : E → UnitAddCircle}
  {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  (hp : ∀ (g : G) (e : E), p (g • e) = p e)

/-- The torsion of the complex `F ⊗_φ C_*(E)` of a covering space `E` of the circle, for a group
`G` acting on `E` over the circle, with the bases given by a lift `f₀` of the vertex and a lift
`f₁` of the edge, with orientations `o` and in any order: if the differential of the class of
`f₁` is `u` times the class of `f₀`, for an element `u` of the group ring, the torsion is
`± φ(u)⁻¹`, the sign being the product of the two orientations. -/
theorem acyclicTorsion_extendScalars_of_d_eq (φ : MonoidAlgebra ℤ G →+* F)
    (f₀ : C(Metric.closedBall (0 : Fin 0 → ℝ) 1, E))
    (f₁ : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E)) (u : MonoidAlgebra ℤ G)
    (hd : ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp).d 1 0).hom
        (equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp 1 f₁) =
      u • equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp 0 f₀)
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n)
    (c : ∀ n, Module.Basis (Fin (k n)) F
      ((ExtendScalars.complex φ
        (equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp)).X n))
    (hc0 : ∀ j, c 0 j = ExtendScalars.mk φ (o 0 vertex •
      equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp 0 f₀))
    (hc1 : ∀ j, c 1 j = ExtendScalars.mk φ (o 1 edge •
      equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp 1 f₁)) :
    Torsion.acyclicTorsion (ExtendScalars.complex φ
        (equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp)) c =
      ((o 0 vertex : ℤ) : F) * ((o 1 edge : ℤ) : F) * (φ u)⁻¹ := by
  obtain ⟨h0, h1, hn⟩ := card_of_equiv_cell ord
  have hinv : ∀ u : ℤˣ, (((u : ℤ) : F))⁻¹ = ((u : ℤ) : F) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : F) * ((u : ℤ) : F) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hα : ∀ (j : Fin (k 1)) (j' : Fin (k 0)),
      ((ExtendScalars.complex φ
        (equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp)).d 1 0).hom (c 1 j) =
      (((o 1 edge : ℤ) : F) * φ u * ((o 0 vertex : ℤ) : F)) • c 0 j' := by
    intro j j'
    have key : ExtendScalars.map φ
          ((equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp).d 1 0).hom
        (ExtendScalars.mk φ (o 1 edge •
          equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp 1 f₁)) =
        (((o 1 edge : ℤ) : F) * φ u * ((o 0 vertex : ℤ) : F)) •
        ExtendScalars.mk φ (o 0 vertex •
          equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp 0 f₀) := by
      rw [Units.smul_def, Units.smul_def, ExtendScalars.map_mk, map_zsmul, hd,
        ExtendScalars.mk_zsmul, ExtendScalars.mk_smul, ExtendScalars.mk_zsmul, smul_smul,
        smul_smul, mul_assoc _ ((o 0 vertex : ℤ) : F), hsq, mul_one]
    have e1 := congrArg ((ExtendScalars.complex φ
      (equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp)).d 1 0).hom (hc1 j)
    have e0 := congrArg (fun x => (((o 1 edge : ℤ) : F) * φ u * ((o 0 vertex : ℤ) : F)) • x)
      (hc0 j')
    exact e1.trans (key.trans e0.symm)
  rw [Torsion.acyclicTorsion_of_rank_one _ c hn h0 h1 _ hα, mul_inv, mul_inv, hinv, hinv]
  ring

end Covering

section Group

universe v w

variable {G : Type w} [Group G] [MulAction G ℝ] [ContinuousConstSMul G ℝ]
  (hp : ∀ (g : G) (e : ℝ), ((g • e : ℝ) : UnitAddCircle) = e)

omit [ContinuousConstSMul G ℝ] in
/-- If a group element acts on the line as the translation by `1`, its `k`-th power acts as the
translation by `k`. -/
theorem zpow_smul_of_smul (g₁ : G) (h₁ : ∀ x : ℝ, g₁ • x = x + 1) (k : ℤ) (x : ℝ) :
    g₁ ^ k • x = x + k := by
  have hinv : ∀ y : ℝ, g₁⁻¹ • y = y - 1 := fun y => by
    rw [inv_smul_eq_iff, h₁, sub_add_cancel]
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih => rw [zpow_add_one, mul_smul, h₁, ih]; push_cast; ring
  | pred i ih => rw [zpow_sub_one, mul_smul, hinv, ih]; push_cast; ring

/-- A group element acting on the line as the translation by the integer `k` moves the vertex
`l` to the vertex `l + k`. -/
theorem smulMap_comp_vertexLift_of_smul (g : G) (k : ℤ) (hg : ∀ x : ℝ, g • x = x + k) (l : ℤ) :
    (smulMap G g).comp (vertexLift l) = vertexLift (l + k) := by
  ext v
  change g • ((l : ℤ) : ℝ) = ((l + k : ℤ) : ℝ)
  rw [hg, Int.cast_add]

variable (R : Type v) [CommRing R]

/-- The differential of the class of the edge `[b, b + 1]` of the line, over the group ring of
any group `G` acting on the line by translations by integers, in terms of the class of the
vertex `a`: it is `(g₁ - 1) g₁ ^ (b - a)` times this class, for an element `g₁` of `G` acting as
the translation by `1`. -/
theorem d_equivariantCellClass_edgeLift_of_smul (g₁ : G) (h₁ : ∀ x : ℝ, g₁ • x = x + 1)
    (a b : ℤ) :
    ((equivariantCellularComplex R (univ : Set UnitAddCircle) G hp).d 1 0).hom
      (equivariantCellClass R (univ : Set UnitAddCircle) G hp 1 (edgeLift b)) =
    ((MonoidAlgebra.of R G g₁ - 1) * MonoidAlgebra.of R G (g₁ ^ (b - a))) •
      equivariantCellClass R (univ : Set UnitAddCircle) G hp 0 (vertexLift a) := by
  rw [mul_smul, of_smul_equivariantCellClass,
    smulMap_comp_vertexLift_of_smul (g₁ ^ (b - a)) (b - a) (zpow_smul_of_smul g₁ h₁ _),
    add_sub_cancel, sub_smul, one_smul, of_smul_equivariantCellClass,
    smulMap_comp_vertexLift_of_smul g₁ 1 (fun x => by rw [h₁, Int.cast_one])]
  refine (equivariantCellularComplex_d_hom_apply R (univ : Set UnitAddCircle) G hp 0
    _).trans ?_
  have h2 := congrArg (fun f => f.hom (cellClass R ((↑) : ℝ → UnitAddCircle)
    (univ : Set UnitAddCircle) 1 (edgeLift b))) (cellularChainComplex_dB R
    ((↑) : ℝ → UnitAddCircle) (univ : Set UnitAddCircle) 0)
  refine (h2.symm.trans (cellularChainComplex_d_edgeLift R b)).trans ?_
  rw [zeroBasis_apply, zeroBasis_apply]
  rfl

omit [MulAction G ℝ] [ContinuousConstSMul G ℝ] in
/-- A ring homomorphism from the group ring of a group to a field sends the `k`-th power of a
group element `g` to the `k`-th power of the image of `g`, for every integer `k`. -/
theorem map_of_zpow (φ : MonoidAlgebra ℤ G →+* F) (g : G) (k : ℤ) :
    φ (MonoidAlgebra.of ℤ G (g ^ k)) = φ (MonoidAlgebra.of ℤ G g) ^ k := by
  have h := congrArg Units.val (map_zpow ((φ : _ →* F).comp
    (MonoidAlgebra.of ℤ G)).toHomUnits g k)
  rw [Units.val_zpow_eq_zpow_val, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at h
  exact h

/-- The torsion of the complex `F ⊗_φ C_*(ℝ)` of the line over the circle, for any group `G`
acting on the line by translations by integers and an element `g₁` of `G` acting as the
translation by `1`, with the bases given by the vertex `a` and the edge `[b, b + 1]` of the
line, with orientations `o` and in any order: it is `± t ^ (a - b) (t - 1)⁻¹`, where `t` is the
image of `g₁` under `φ` and the sign is the product of the two orientations.  For `t = 1` this
value is `0`. -/
theorem acyclicTorsion_extendScalars_of_smul (g₁ : G) (h₁ : ∀ x : ℝ, g₁ • x = x + 1)
    (φ : MonoidAlgebra ℤ G →+* F) (a b : ℤ)
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n)
    (c : ∀ n, Module.Basis (Fin (k n)) F
      ((ExtendScalars.complex φ
        (equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp)).X n))
    (hc : ∀ n j, c n j = ExtendScalars.mk φ (o n (ord n j) •
      equivariantCellClass ℤ (univ : Set UnitAddCircle) G hp n
        ((fundamentalFamily a b).lift n (ord n j)))) :
    Torsion.acyclicTorsion (ExtendScalars.complex φ
        (equivariantCellularComplex ℤ (univ : Set UnitAddCircle) G hp)) c =
      ((o 0 vertex : ℤ) : F) * ((o 1 edge : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g₁) ^ (a - b) *
        (φ (MonoidAlgebra.of ℤ G g₁) - 1)⁻¹ := by
  rw [acyclicTorsion_extendScalars_of_d_eq hp φ (vertexLift a) (edgeLift b) _
    (d_equivariantCellClass_edgeLift_of_smul hp ℤ g₁ h₁ a b) o ord c
    (fun j => by rw [hc, eq_vertex (ord 0 j), fundamentalFamily_lift_zero])
    (fun j => by rw [hc, eq_edge (ord 1 j), fundamentalFamily_lift_one]),
    map_mul, map_sub, map_one, map_of_zpow φ g₁ (b - a), mul_inv, ← zpow_neg, neg_sub]
  ring

end Group

end UnitAddCircle
