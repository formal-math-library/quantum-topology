import Canon.AlgebraicGeometry.Variety.AffineAlgebraicSet

namespace ReynoldsWidening

open Representation MonoidAlgebra

section General

variable {R G N : Type*} [CommRing R] [Group G] [AddCommGroup N] [Module R N]

/-- For a finite group of invertible order, the kernel of averaging lies in the span of the
`g • v - v`.

See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
theorem averageMap_ker_le [Fintype G] [Invertible (Fintype.card G : R)]
    (ρ : Representation R G N) : LinearMap.ker ρ.averageMap ≤ Coinvariants.ker ρ := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have h : v - ρ.averageMap v = ⅟(Fintype.card G : R) • ∑ g : G, (v - ρ g v) := by
    rw [averageMap, GroupAlgebra.average, map_smul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      smul_sub, ← Nat.cast_smul_eq_nsmul R, smul_smul, invOf_mul_self, one_smul]
    simp only [asAlgebraHom_of]
  rw [← sub_zero v, ← hv, h]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨(g, v), rfl⟩)

/-- For a finite group of invertible order, averaging over the group is a Reynolds operator, over
any commutative ring, whatever its characteristic.

See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
noncomputable def averageReynolds [Fintype G] [Invertible (Fintype.card G : R)]
    (ρ : Representation R G N) : ReynoldsOperator ρ where
  toLinearMap := ρ.averageMap
  isProj := ρ.isProj_averageMap
  map_apply g v := by
    rw [averageMap, ← asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul,
      GroupAlgebra.mul_average_right]
  ker_le := averageMap_ker_le ρ

/-- A Reynolds operator kills the span of the `g • v - v`.

See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
theorem coinvariantsKer_le_ker {ρ : Representation R G N} (φ : ReynoldsOperator ρ) :
    Coinvariants.ker ρ ≤ LinearMap.ker φ.toLinearMap :=
  Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp, SetLike.mem_coe, LinearMap.mem_ker, map_sub, φ.map_apply, sub_self]

/-- For a Reynolds operator `∇`, `v - ∇ v` lies in the span of the `g • v - v`.

See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
theorem sub_apply_mem {ρ : Representation R G N} (φ : ReynoldsOperator ρ) (v : N) :
    v - φ.toLinearMap v ∈ Coinvariants.ker ρ :=
  φ.ker_le (by
    rw [LinearMap.mem_ker, map_sub, φ.isProj.map_id _ (φ.isProj.map_mem v), sub_self])

/-- Every Reynolds operator has the source's (ii) (naturality for equivariant linear maps) and
(iii) (linearity over the invariants for a product on which `G` acts multiplicatively): it is a
Reynolds operator in the source's form.

See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
def toNatural {ρ : Representation R G N} (φ : ReynoldsOperator ρ) :
    NaturalReynoldsOperator ρ where
  toReynoldsOperator := φ
  natural N' _ _ ρ' φ' f hf := by
    have hC : Coinvariants.ker ρ ≤ (Coinvariants.ker ρ').comap f :=
      Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
        rw [← hp, SetLike.mem_coe, Submodule.mem_comap, map_sub, hf]
        exact Submodule.subset_span ⟨(p.1, f p.2), rfl⟩
    ext v
    have h1 := coinvariantsKer_le_ker φ' (hC (sub_apply_mem φ v))
    have h2 : f (φ.toLinearMap v) ∈ ρ'.invariants := fun g => by
      rw [← hf, (φ.isProj.map_mem v) g]
    rw [LinearMap.mem_ker, map_sub, map_sub, φ'.isProj.map_id _ h2, sub_eq_zero] at h1
    exact h1
  map_mul μ hμ x hx y := by
    have hL : Coinvariants.ker ρ ≤ (Coinvariants.ker ρ).comap (μ x) :=
      Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
        rw [← hp, SetLike.mem_coe, Submodule.mem_comap, map_sub]
        exact Submodule.subset_span ⟨(p.1, μ x p.2), by dsimp only; rw [hμ, hx p.1]⟩
    have hR : Coinvariants.ker ρ ≤ (Coinvariants.ker ρ).comap (μ.flip x) :=
      Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
        rw [← hp, SetLike.mem_coe, Submodule.mem_comap, map_sub]
        exact Submodule.subset_span ⟨(p.1, μ.flip x p.2), by
          dsimp only; rw [LinearMap.flip_apply, LinearMap.flip_apply, hμ, hx p.1]⟩
    have hl : μ x (φ.toLinearMap y) ∈ ρ.invariants := fun g => by
      rw [hμ, hx g, (φ.isProj.map_mem y) g]
    have hr : μ (φ.toLinearMap y) x ∈ ρ.invariants := fun g => by
      rw [hμ, hx g, (φ.isProj.map_mem y) g]
    have h1 := coinvariantsKer_le_ker φ (hL (sub_apply_mem φ y))
    have h2 := coinvariantsKer_le_ker φ (hR (sub_apply_mem φ y))
    rw [LinearMap.mem_ker, map_sub, map_sub, φ.isProj.map_id _ hl, sub_eq_zero] at h1
    rw [LinearMap.mem_ker, map_sub, map_sub, LinearMap.flip_apply, LinearMap.flip_apply,
      φ.isProj.map_id _ hr, sub_eq_zero] at h2
    exact ⟨h1, h2⟩

end General

/-- The permutation representation of `S₂ = Perm (Fin 2)` on `(ZMod 3)² = (ZMod 3)[Fin 2]`,
swapping the two coordinates, over a field of characteristic `3`.
See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
noncomputable abbrev swapRepMod3 :
    Representation (ZMod 3) (Equiv.Perm (Fin 2)) (MonoidAlgebra (ZMod 3) (Fin 2)) :=
  ofMulAction (ZMod 3) (Equiv.Perm (Fin 2)) (Fin 2)

/-- The order `|S₂| = 2` is invertible in `ZMod 3`, with inverse `2`.
See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
instance instInvertibleCardPermFinTwoMod3 :
    Invertible (Fintype.card (Equiv.Perm (Fin 2)) : ZMod 3) where
  invOf := 2
  invOf_mul_self := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  mul_invOf_self := by rw [Fintype.card_perm, Fintype.card_fin]; decide

/-- Fact (1), for `ReynoldsOperator`: the swap representation of `S₂` over `ZMod 3`, a field of
characteristic `3`, has a Reynolds operator, the average over the group.
See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
noncomputable def reynoldsSwapMod3 : ReynoldsOperator swapRepMod3 :=
  averageReynolds swapRepMod3

/-- Fact (1), for `NaturalReynoldsOperator`: the same operator in the source's form, with its
(ii) and (iii).
See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
noncomputable def naturalReynoldsSwapMod3 : NaturalReynoldsOperator swapRepMod3 :=
  toNatural reynoldsSwapMod3

/-- The diagonal vector `e₀ + e₁` is invariant under both permutations of the coordinates.

See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
theorem single_add_single_mem_invariants :
    single (0 : Fin 2) (1 : ZMod 3) + single 1 1 ∈ swapRepMod3.invariants := by
  refine (mem_invariants _ _).2 fun g => ?_
  have h := Equiv.sum_comp g (fun i : Fin 2 => single i (1 : ZMod 3))
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [swapRepMod3, map_add, ofMulAction_single, Equiv.Perm.smul_def]
  exact h

/-- Fact (1), not degenerate: the Reynolds operator in the source's form over `ZMod 3` sends
`e₀` to `2 • (e₀ + e₁) = (e₀ + e₁) / 2` (as `2 * 2 = 1` in `ZMod 3`), so it is not the identity.
Proved from the fields alone: `∇ e₁ = ∇ (σ e₀) = ∇ e₀` and `∇ (e₀ + e₁) = e₀ + e₁`.
See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
theorem naturalReynoldsSwapMod3_single_zero :
    naturalReynoldsSwapMod3.toLinearMap (single (0 : Fin 2) (1 : ZMod 3)) =
      (2 : ZMod 3) • (single 0 1 + single 1 1) := by
  have hσ : swapRepMod3 (Equiv.swap 0 1) (single (0 : Fin 2) (1 : ZMod 3)) = single 1 1 := by
    simp only [swapRepMod3, ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_left]
  have h1 : naturalReynoldsSwapMod3.toLinearMap (single (1 : Fin 2) (1 : ZMod 3)) =
      naturalReynoldsSwapMod3.toLinearMap (single 0 1) := by
    rw [← hσ]; exact naturalReynoldsSwapMod3.map_apply _ _
  have h2 : naturalReynoldsSwapMod3.toLinearMap (single (0 : Fin 2) (1 : ZMod 3) + single 1 1) =
      single 0 1 + single 1 1 :=
    naturalReynoldsSwapMod3.isProj.map_id _ single_add_single_mem_invariants
  rw [map_add, h1, ← two_smul (ZMod 3)] at h2
  rw [← h2, smul_smul, show (2 * 2 : ZMod 3) = 1 from by decide, one_smul]

/-- Fact (2), the dropped assumption negated at the same instance: the print's field has
characteristic zero, and `ZMod 3` does not (`3 = 0` in it).
See more: sikora-sln-character-varieties-graphs, p. 26, prose (in the proof of Proposition 5.10(3)).
Catalogue: qt-def-reynolds-operator. -/
theorem not_charZero_zmod_three : ¬ CharZero (ZMod 3) := fun _ => by
  have h : ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by decide
  exact absurd (Nat.cast_injective h) (by decide)

end ReynoldsWidening
