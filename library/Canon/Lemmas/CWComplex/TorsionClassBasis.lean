/-
Every basis of lifted cells computes the Reidemeister torsion class of a CW complex.
-/
import Canon.Lemmas.CWComplex.TorsionClassUnique

/-!
# The Reidemeister torsion class in a given basis of lifted cells

Let `p : E → X` be a regular covering of a finite CW complex with group `G` and
`ρ : ℤ[G] → R` a ring homomorphism to a commutative ring.  If `X` has a Reidemeister torsion
with respect to `ρ`, computed from some lifts and orientations of the cells, then the based
complex `C_*(E) ⊗ R` given by any other lifts and orientations has a torsion as well, and the
Reidemeister torsion is its class: the two bases differ by units `± g`, which rescale a chain
contraction and multiply the torsion by a product of units `± ρ(g)`.

## Main results

* `Topology.CWComplex.IsReidemeisterTorsionClass.exists_isContractionTorsion`: the torsion in
  a given basis of lifted cells.
-/

universe u v w

namespace Topology.CWComplex

open Set

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {R : Type v} [CommRing R]

/-- **Every basis of lifted cells computes the Reidemeister torsion**: if `Δ` is the
Reidemeister torsion of `X` with respect to `ρ`, then for any lifts of the cells and any
orientations, with the basis `b` of the lifted cells, the based complex with the matrix of the
differentials in `b` has a torsion, and `Δ` is its class. -/
theorem IsReidemeisterTorsionClass.exists_isContractionTorsion [Finite (Set.univ : Set X)]
    [_root_.Finite (Σ n, cell (Set.univ : Set X) n)] [ContinuousConstSMul G E]
    {hp : IsQuotientCoveringMap p G} {ρ : MonoidAlgebra ℤ G →+* R}
    {Δ : Rˣ ⧸ reidemeisterIndeterminacy ρ} (h : IsReidemeisterTorsionClass hp ρ Δ)
    (f : FundamentalFamily p) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ)
    (b : ∀ n, Module.Basis (cell (Set.univ : Set X) n) (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n))
    (hb : ∀ n i, b n i = o n i • RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
      (fun g _ => hp.map_smul g) n (f.lift n i)) :
    ∃ u : Rˣ, Matrix.IsContractionTorsion (fun x : Σ n, cell (Set.univ : Set X) n => (x.1 : ℤ))
      ((coveringCellularChainComplex hp).totalMatrix b ρ) u ∧ Δ = QuotientGroup.mk u := by
  classical
  obtain ⟨f', o', b', u', hb', hu', rfl⟩ := h
  let _ : Fintype (Σ n, cell (Set.univ : Set X) n) := Fintype.ofFinite _
  choose g hg using fun n i => RelCWComplex.exists_lift_eq_smulMap_comp hp f' f n i
  let v : ∀ n, cell (Set.univ : Set X) n → (MonoidAlgebra ℤ G)ˣ := fun n i =>
    Units.map (Int.castRingHom (MonoidAlgebra ℤ G) : ℤ →* MonoidAlgebra ℤ G) (o n i * o' n i) *
      Units.map (MonoidAlgebra.of ℤ G) (toUnits (g n i))
  have hv : ∀ n i, b n i = v n i • b' n i := by
    intro n i
    have h1 : RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
        (fun g _ => hp.map_smul g) n (f'.lift n i) = o' n i • b' n i := by
      rw [hb', smul_smul, Int.units_mul_self, one_smul]
    rw [hb, hg, ← RelCWComplex.of_smul_equivariantCellClass, h1]
    simp only [v, Units.smul_def, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      eq_intCast, Int.cast_mul, val_toUnits_apply]
    rw [← Int.cast_smul_eq_zsmul (MonoidAlgebra ℤ G),
      ← Int.cast_smul_eq_zsmul (MonoidAlgebra ℤ G) (o' n i : ℤ), smul_smul, smul_smul, mul_assoc,
      ← (Int.cast_commute (o' n i : ℤ) (MonoidAlgebra.of ℤ G (g n i))).eq, mul_assoc]
  have hmem : ∀ x : Σ n, cell (Set.univ : Set X) n,
      Units.map (ρ : MonoidAlgebra ℤ G →* R) (v x.1 x.2) ∈ reidemeisterIndeterminacy ρ := by
    intro x
    rw [map_mul]
    refine Subgroup.mul_mem _ ?_ (toHomUnits_mem_reidemeisterIndeterminacy ρ (g x.1 x.2))
    rcases Int.units_eq_one_or (o x.1 x.2 * o' x.1 x.2) with h1 | h1
    · rw [h1, map_one, map_one]
      exact Subgroup.one_mem _
    · rw [h1]
      convert neg_one_mem_reidemeisterIndeterminacy ρ
      ext
      simp
  have h1 := Matrix.IsContractionTorsion.conj_units hu'
    (fun x => Units.map (ρ : MonoidAlgebra ℤ G →* R) (v x.1 x.2))
    (fun x y => HomologicalComplex.totalMatrix_of_apply_eq_units_smul _ b' ρ b v hv x y)
  refine ⟨_, h1, ?_⟩
  rw [QuotientGroup.eq, mul_assoc, inv_mul_cancel_left]
  exact Subgroup.mul_mem _ (Subgroup.prod_mem _ fun i _ => hmem i)
    (Subgroup.inv_mem _ (Subgroup.prod_mem _ fun i _ => hmem i))

end Topology.CWComplex
