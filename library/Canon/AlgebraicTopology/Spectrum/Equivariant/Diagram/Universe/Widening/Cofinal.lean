import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Mathlib.Analysis.InnerProductSpace.l2Space

open CoordinateFree GInnerProductSpace Module

noncomputable section

namespace CofinalWidening

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
abbrev rInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem orthonormal_lpSingle : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem isUniverse_rInfty : IsUniverse rInfty :=
  ⟨(rank_span orthonormal_lpSingle.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_lpSingle.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe a finite-dimensional space embeds isometrically into `Wᗮ`, `W` finite-dimensional.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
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

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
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
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  not_finite (Multiplicative ℤ)

/-- The sign line of `ℤ`: `ℝ`, the generator acting by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
abbrev zsign : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := zpowersHom _ (LinearIsometryEquiv.neg ℝ),
    continuous_act := fun _ => continuous_of_discreteTopology }

/-- The trivial line of `ℤ`: `ℝ` with the trivial action.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
abbrev trivZ : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := 1, continuous_act := fun _ => continuous_const }

/-- The named instance: `V(ℝ^∞)` of the trivial `ℤ`-universe as a cofinal subcollection of itself.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
abbrev cofinalInt : (trivU (Multiplicative ℤ)).CofinalSubcollection.{0, 0, 0} :=
  (trivU (Multiplicative ℤ)).repsCofinal

/-- The span of `e₀, …, eₙ₋₁` in `ℝ^∞` is an indexing space of the trivial `ℤ`-universe of
dimension `n`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem span_first_mem_and_finrank (n : ℕ) :
    Submodule.span ℝ (Set.range fun i : Fin n =>
        (⟨lp.single 2 i 1, Submodule.subset_span (Set.mem_range_self _)⟩ : rInfty)) ∈
      (trivU (Multiplicative ℤ)).indexingSet.carrier ∧
    finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin n =>
        (⟨lp.single 2 i 1, Submodule.subset_span (Set.mem_range_self _)⟩ : rInfty))) = n := by
  have hli : LinearIndependent ℝ fun i : Fin n =>
      (⟨lp.single 2 i 1, Submodule.subset_span (Set.mem_range_self _)⟩ : rInfty) :=
    LinearIndependent.of_comp rInfty.subtype
      (orthonormal_lpSingle.linearIndependent.comp _ Fin.val_injective)
  exact ⟨⟨FiniteDimensional.span_of_finite ℝ (Set.finite_range _), fun _ _ hv => hv⟩,
    (finrank_span_eq_card hli).trans (Fintype.card_fin n)⟩

/-- A trivial `V` of the dimension of a pointwise-fixed indexing space `W` lies in `V(U)`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem mem_reps_of_fixed {G : Type} [Group G] [TopologicalSpace G] {U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)
    (V : GInnerProductSpace.{0, 0} G) (hV : ∀ g x, V.act g x = x) (W : Submodule ℝ U)
    (hW : W ∈ 𝒰.indexingSet.carrier) (hfix : ∀ g, ∀ x ∈ W, 𝒰.act g x = x)
    (h : finrank ℝ V = finrank ℝ W) : V ∈ 𝒰.reps := by
  have : FiniteDimensional ℝ W := hW.1
  refine ⟨W, hW, (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr h),
    fun g x => ?_⟩
  rw [hV, hfix g _ (Subtype.mem _)]

/-- The declaration at the named instance: `cofinalInt` holds the trivial line, not the sign line,
and a member of each finite dimension `n`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem cofinalInt_members : trivZ ∈ cofinalInt.carrier ∧ zsign ∉ cofinalInt.carrier ∧
    ∀ n : ℕ, ∃ V ∈ cofinalInt.carrier, finrank ℝ V = n := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · obtain ⟨h1, h2⟩ := span_first_mem_and_finrank 1
    exact mem_reps_of_fixed _ _ (fun _ _ => rfl) _ h1 (fun _ _ _ => rfl)
      ((Module.finrank_self ℝ).trans h2.symm)
  · rintro ⟨W, -, e, he⟩
    have h1 := he (Multiplicative.ofAdd 1) 1
    have hs : zsign.act (Multiplicative.ofAdd 1) (1 : ℝ) = -1 := by
      change (LinearIsometryEquiv.neg ℝ ^ (1 : ℤ)) (1 : ℝ) = -1
      rw [zpow_one]
      rfl
    rw [hs] at h1
    have : (-1 : ℝ) = 1 := e.injective (Subtype.ext h1)
    norm_num at this
  · obtain ⟨h1, h2⟩ := span_first_mem_and_finrank n
    exact ⟨(trivU (Multiplicative ℤ)).subRep _ h1,
      ⟨_, h1, LinearIsometryEquiv.refl ℝ _, fun _ _ => rfl⟩, h2⟩

/-- The two facts together: a cofinal subcollection of a universe over the non-compact
group `ℤ`, with the trivial line in it and the sign line out of it.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Variant 2.2.
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem widening_witness : ¬ CompactSpace (Multiplicative ℤ) ∧
    trivZ ∈ cofinalInt.carrier ∧ zsign ∉ cofinalInt.carrier :=
  ⟨not_compactSpace_int, cofinalInt_members.1, cofinalInt_members.2.1⟩

end CofinalWidening
