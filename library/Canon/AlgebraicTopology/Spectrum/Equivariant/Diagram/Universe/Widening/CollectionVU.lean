import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Mathlib.Analysis.InnerProductSpace.l2Space

open CoordinateFree GInnerProductSpace Module

universe v

noncomputable section

namespace CollectionVUWidening

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
abbrev rInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem orthonormal_lpSingle : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem isUniverse_rInfty : IsUniverse rInfty :=
  ⟨(rank_span orthonormal_lpSingle.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_lpSingle.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe a finite-dimensional space embeds isometrically into `Wᗮ`, `W` finite-dimensional.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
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

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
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
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  not_finite (Multiplicative ℤ)

/-- The sign line of `ℤ`: `ℝ`, the generator acting by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
abbrev zsign : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := zpowersHom _ (LinearIsometryEquiv.neg ℝ),
    continuous_act := fun _ => continuous_of_discreteTopology }

/-- The trivial line of `ℤ`: `ℝ` with the trivial action.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
abbrev trivZ : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := 1, continuous_act := fun _ => continuous_const }

/-- A trivial line of `ℤ` carried by a type of `Type 1`: `ℝ^{ULift (Fin 1)}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
abbrev trivZ1 : GInnerProductSpace.{0, 1} (Multiplicative ℤ) :=
  { carrier := EuclideanSpace ℝ (ULift.{1} (Fin 1)), act := 1,
    continuous_act := fun _ => continuous_const }

/-- The declaration `GInnerProductSpace` (and its coercion to types) at the named instance: the
generator of the non-compact group `ℤ` acts on the type `zsign = ℝ` by `x ↦ -x`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem zsign_act_ofAdd_one (x : zsign) : zsign.act (Multiplicative.ofAdd 1) x = -x := by
  change (LinearIsometryEquiv.neg ℝ ^ (1 : ℤ)) x = -x
  rw [zpow_one]
  rfl

/-- `IsEquivariant` at the named instance: the identity `zsign → trivZ` is not `ℤ`-equivariant,
while doubling `zsign → zsign` is.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, p. 30.
Catalogue: ht-not-the-collection-v-u. -/
theorem isEquivariant_zsign :
    ¬ IsEquivariant zsign trivZ (fun x : ℝ => x) ∧
      IsEquivariant zsign zsign (fun x : ℝ => 2 * x) := by
  refine ⟨fun h => ?_, fun g x => ?_⟩
  · have h1 := h (Multiplicative.ofAdd 1) 1
    rw [zsign_act_ofAdd_one] at h1
    change (-1 : ℝ) = 1 at h1
    norm_num at h1
  · change (2 : ℝ) * zsign.act g x = zsign.act g (2 * x)
    rw [← smul_eq_mul, ← smul_eq_mul, map_smul]

/-- A trivial `V` of the dimension of a pointwise-fixed indexing space `W` lies in `V(U)`, at any
universe level of `V`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem mem_reps_of_fixed {G : Type} [Group G] [TopologicalSpace G] {U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)
    (V : GInnerProductSpace.{0, v} G) (hV : ∀ g x, V.act g x = x) (W : Submodule ℝ U)
    (hW : W ∈ 𝒰.indexingSet.carrier) (hfix : ∀ g, ∀ x ∈ W, 𝒰.act g x = x)
    (h : finrank ℝ V = finrank ℝ W) : V ∈ 𝒰.reps := by
  have : FiniteDimensional ℝ W := hW.1
  refine ⟨W, hW, (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr h),
    fun g x => ?_⟩
  rw [hV, hfix g _ (Subtype.mem _)]

/-- The line spanned by `e₀` in `ℝ^∞`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
abbrev line : Submodule ℝ rInfty :=
  ℝ ∙ (⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩ : rInfty)

/-- The line `ℝ e₀` is an indexing space of the trivial `ℤ`-universe, of dimension `1`.

See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem line_mem_and_finrank :
    line ∈ (trivU (Multiplicative ℤ)).indexingSet.carrier ∧ finrank ℝ line = 1 :=
  ⟨⟨inferInstance, fun _ _ hv => hv⟩, finrank_span_singleton fun h =>
    orthonormal_lpSingle.ne_zero 0 (congrArg Subtype.val h)⟩

/-- `reps` at the named instance: over the trivial `ℤ`-universe `ℝ^∞` the trivial line is a member
of `V(U)` and the sign line is not.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem reps_trivU_int :
    trivZ ∈ (trivU (Multiplicative ℤ)).reps ∧ zsign ∉ (trivU (Multiplicative ℤ)).reps := by
  refine ⟨mem_reps_of_fixed _ _ (fun _ _ => rfl) line line_mem_and_finrank.1
    (fun _ _ _ => rfl) ?_, ?_⟩
  · rw [line_mem_and_finrank.2]
    exact Module.finrank_self ℝ
  · rintro ⟨W, -, e, he⟩
    have h1 := he (Multiplicative.ofAdd 1) 1
    rw [zsign_act_ofAdd_one] at h1
    have : (-1 : ℝ) = 1 := e.injective (Subtype.ext h1)
    norm_num at this

/-- The second width of the note: a member of `V(U)` carried by a type of `Type 1` while the
universe `U = ℝ^∞` lies in `Type`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem trivZ1_mem_reps : trivZ1 ∈ (trivU (Multiplicative ℤ)).reps.{0, 0, 1} := by
  refine mem_reps_of_fixed _ _ (fun _ _ => rfl) line line_mem_and_finrank.1
    (fun _ _ _ => rfl) ?_
  rw [line_mem_and_finrank.2]
  change finrank ℝ (EuclideanSpace ℝ (ULift.{1} (Fin 1))) = 1
  rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]

/-- The two facts together: `V(U)` of a universe over the non-compact group `ℤ`, with the
trivial line in it and the sign line out of it.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 1.1 (Chapter II).
Catalogue: ht-not-the-collection-v-u. -/
theorem widening_witness : ¬ CompactSpace (Multiplicative ℤ) ∧
    trivZ ∈ (trivU (Multiplicative ℤ)).reps ∧ zsign ∉ (trivU (Multiplicative ℤ)).reps :=
  ⟨not_compactSpace_int, reps_trivU_int⟩

end CollectionVUWidening
