import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Mathlib.Analysis.InnerProductSpace.l2Space

open CoordinateFree Module

noncomputable section

namespace IndexingSetWidening

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
abbrev rInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem orthonormal_lpSingle : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem isUniverse_rInfty : IsUniverse rInfty :=
  ⟨(rank_span orthonormal_lpSingle.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_lpSingle.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe a finite-dimensional space embeds isometrically into `Wᗮ`, `W` finite-dimensional.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem exists_isometry_perp {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ U) [FiniteDimensional ℝ W] : ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of `G`: the `G`-trivial universe, for any group `G` with a
topology.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
def trivU (G : Type) [Group G] [TopologicalSpace G] : GUniverse G rInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_rInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_lpSingle.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_perp _ _ _ isUniverse_rInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- The source's standing assumption fails: the discrete group `ℤ` is not compact (a compact
discrete space is finite).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  not_finite (Multiplicative ℤ)

/-- The declaration at the named instance: the indexing spaces of the trivial `ℤ`-universe `ℝ^∞`
are exactly its finite-dimensional subspaces (every subspace is invariant).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem indexingSet_trivU_int : (trivU (Multiplicative ℤ)).indexingSet.carrier =
    {V : Submodule ℝ rInfty | FiniteDimensional ℝ V} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ hv => hv⟩⟩

/-- At the same instance `ℝ^∞` itself is not an indexing space: it is invariant but of infinite
dimension.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem top_not_mem_indexingSet_trivU_int :
    (⊤ : Submodule ℝ rInfty) ∉ (trivU (Multiplicative ℤ)).indexingSet.carrier := by
  rintro ⟨h, -⟩
  have : FiniteDimensional ℝ rInfty := Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  exact (Module.rank_lt_aleph0 ℝ rInfty).ne isUniverse_rInfty.rank_eq_aleph0

/-- The two facts together: a universe over the non-compact group `ℤ` whose indexing
spaces are the finite-dimensional subspaces of `ℝ^∞`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem widening_witness :
    ¬ CompactSpace (Multiplicative ℤ) ∧ (trivU (Multiplicative ℤ)).indexingSet.carrier =
      {V : Submodule ℝ rInfty | FiniteDimensional ℝ V} :=
  ⟨not_compactSpace_int, indexingSet_trivU_int⟩

/-- The printed case given back: over the finite group `ℤˣ` (compact, a Lie group of dimension
`0`) the same universe has the same indexing spaces.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem printed_case_units :
    CompactSpace ℤˣ ∧
      (trivU ℤˣ).indexingSet.carrier = {V : Submodule ℝ rInfty | FiniteDimensional ℝ V} :=
  ⟨inferInstance, Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ hv => hv⟩⟩⟩

end IndexingSetWidening
