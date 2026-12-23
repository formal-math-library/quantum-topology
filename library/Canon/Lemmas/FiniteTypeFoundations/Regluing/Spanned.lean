import Canon.Lemmas.FiniteTypeFoundations.Regluing.CutPaste
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Interior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The pushed piece of a spanned twist model

A spanned twist model has its knot on the boundary of a piece `B` of the surface pushed to level
`-1/2`.  The pushed closed piece has path connected complement, and the pushed open piece has a
collar in the complement of the knot, inside the first piece.

## Main definitions

* `cutSet`: the pushed closed piece;
* `pushMap`: the collar of the pushed open piece.
-/

open Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- The closed piece at level `-1/2`. -/
def cutSet (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂)) : Set M :=
  c '' (closure B ×ˢ {(-1 / 2 : ℝ)})

/-- The levels of the collar of the pushed piece, an interval about `-1/2`. -/
def pushLevel (s : ℝ) : ℝ :=
  -1 / 2 + Real.arctan s / (2 * π)

theorem pushLevel_mem (s : ℝ) : pushLevel s ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by
  obtain ⟨h1, h2⟩ := Real.range_arctan.subset (mem_range_self s)
  have hπ := Real.pi_pos
  have e1 : -(1 / 4 : ℝ) < Real.arctan s / (2 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have e2 : Real.arctan s / (2 * π) < (1 / 4 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  constructor <;> simp only [pushLevel] <;> linarith

theorem pushLevel_eq_iff {s : ℝ} : pushLevel s = -1 / 2 ↔ s = 0 := by
  constructor
  · intro h
    have h' : Real.arctan s / (2 * π) = 0 := by simp only [pushLevel] at h; linarith
    exact Real.arctan_injective (by simpa [Real.pi_ne_zero] using h')
  · rintro rfl
    simp [pushLevel]

theorem isOpenEmbedding_pushLevel : IsOpenEmbedding pushLevel := by
  have hm : StrictMono pushLevel := fun a b h => by
    have := div_lt_div_of_pos_right (Real.arctan_strictMono h) (by positivity : (0 : ℝ) < 2 * π)
    simp only [pushLevel]
    linarith
  have hc : Continuous pushLevel := continuous_const.add (Real.continuous_arctan.div_const _)
  have hr : (range pushLevel).OrdConnected :=
    (isPreconnected_range hc).ordConnected
  refine ⟨hm.isEmbedding_of_ordConnected hr, ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s, rfl⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds (hm (sub_one_lt s)) (hm (lt_add_one s)))
    (Ioo_subset_Icc_self.trans (hr.out (mem_range_self _) (mem_range_self _)))

/-- The collar of the pushed open piece. -/
def pushMap (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂)) (p : B × ℝ) : M :=
  c (p.1, pushLevel p.2)

variable {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)}

theorem isOpenEmbedding_pushMap (hc : IsBicollar H₁ H₂ c) (hB : IsOpen B) :
    IsOpenEmbedding (pushMap c B) :=
  hc.isOpenEmbedding.comp (hB.isOpenEmbedding_subtypeVal.prodMap isOpenEmbedding_pushLevel)

/-- The pushed collar is inside the first piece. -/
theorem pushMap_mem_interior (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) (p : B × ℝ) : pushMap c B p ∈ interior H₁ := by
  have := (pushLevel_mem p.2).2
  rw [interior_fst_eq hs]
  exact ⟨(hc.mem_fst_iff _ _).2 (by linarith), fun h => by
    linarith [(hc.mem_snd_iff (p.1 : ↥(H₁ ∩ H₂)) _).1 h]⟩

/-- A point of the collar outside the level `-1/2` or outside the closed piece is not cut. -/
theorem notMem_cutSet (hc : IsBicollar H₁ H₂ c) {z : ↥(H₁ ∩ H₂)} {t : ℝ}
    (h : t ≠ -1 / 2 ∨ z ∉ closure B) : c (z, t) ∉ cutSet c B := by
  rintro ⟨p, ⟨hp, hp'⟩, he⟩
  obtain rfl := hc.isOpenEmbedding.injective he
  exact h.elim (fun h => h hp') fun h => h hp

/-- The cut is inside the first piece. -/
theorem cutSet_subset_interior (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) : cutSet c B ⊆ interior H₁ := by
  rintro _ ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
  rw [interior_fst_eq hs]
  exact ⟨(hc.mem_fst_iff _ _).2 (by norm_num), fun h => by
    linarith [(hc.mem_snd_iff z _).1 h]⟩

/-- The cut is closed. -/
theorem isClosed_cutSet [T2Space M] (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) : IsClosed (cutSet c B) :=
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hs.2.2.2.1
  ((isClosed_closure.isCompact.prod isCompact_singleton).image
    hc.isOpenEmbedding.continuous).isClosed

/-- The complement of the cut is path connected. -/
theorem isPathConnected_compl_cutSet [T2Space M] [PathConnectedSpace M]
    [PathConnectedSpace ↥(H₁ ∩ H₂)] (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) (hB : closure B ≠ univ) : IsPathConnected (cutSet c B)ᶜ := by
  obtain ⟨z₀, hz₀⟩ := (ne_univ_iff_exists_notMem _).1 hB
  let O : Set (↥(H₁ ∩ H₂) × ℝ) := {p | p.2 ≠ -1 / 2 ∨ p.1 ∉ closure B}
  have hseg : ∀ (z : ↥(H₁ ∩ H₂)) (a b : ℝ), z ∉ closure B → JoinedIn O (z, a) (z, b) :=
    fun z a b hz =>
      ⟨(Path.refl z).prod (PathConnectedSpace.somePath a b), fun t => Or.inr (by simpa using hz)⟩
  have hrow : ∀ (z : ↥(H₁ ∩ H₂)) (a : ℝ), a ≠ -1 / 2 → JoinedIn O (z, a) (z₀, a) :=
    fun z a ha => ⟨(PathConnectedSpace.somePath z z₀).prod (Path.refl a),
      fun t => Or.inl (by simpa using ha)⟩
  have hO : IsPathConnected O := by
    refine ⟨(z₀, 0), Or.inr hz₀, fun {p} hp => ?_⟩
    obtain ⟨z, t⟩ := p
    refine (JoinedIn.symm ?_)
    by_cases ht : t = -1 / 2
    · have hz : z ∉ closure B := hp.resolve_left (not_not_intro ht)
      exact (hseg z t 0 hz).trans (hrow z 0 (by norm_num))
    · exact (hrow z t ht).trans (hseg z₀ t 0 hz₀)
  refine isPathConnected_of_cover (isClosed_cutSet hs hc).isOpen_compl
    hc.isOpenEmbedding.isOpen_range ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ cutSet c B
    · exact Or.inr (image_subset_range _ _ hx)
    · exact Or.inl hx
  · have : (cutSet c B)ᶜ ∩ range c = c '' O := by
      ext x
      constructor
      · rintro ⟨hx, ⟨z, t⟩, rfl⟩
        refine ⟨(z, t), ?_, rfl⟩
        by_contra hh
        obtain ⟨h1, h2⟩ := not_or.1 hh
        exact hx ⟨(z, t), ⟨not_not.1 h2, not_not.1 h1⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨notMem_cutSet hc hp, mem_range_self p⟩
    rw [this]
    exact hO.image hc.isOpenEmbedding.continuous

omit [TopologicalSpace M] in
/-- The collar at level zero is the pushed open piece. -/
theorem image_pushMap_zero : pushMap c B '' {p | p.2 = 0} = c '' (B ×ˢ {(-1 / 2 : ℝ)}) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨b, s⟩, rfl, rfl⟩
    exact ⟨((b : ↥(H₁ ∩ H₂)), pushLevel 0), ⟨b.2, pushLevel_eq_iff.2 rfl⟩, rfl⟩
  · rintro _ ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    exact ⟨(⟨z, hz⟩, 0), rfl, congrArg (fun t => c (z, t)) (pushLevel_eq_iff.2 rfl)⟩

/-- The closed piece is the open piece and its frontier. -/
theorem cutSet_diff (hc : IsBicollar H₁ H₂ c) (hB : IsOpen B) :
    cutSet c B \ c '' (frontier B ×ˢ {(-1 / 2 : ℝ)}) = c '' (B ×ˢ {(-1 / 2 : ℝ)}) := by
  rw [cutSet, ← image_sdiff hc.isOpenEmbedding.injective, hB.frontier_eq]
  congr 1
  ext ⟨z, t⟩
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by_contra fun h => h3 ⟨⟨h1, h⟩, h2⟩, h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨subset_closure h1, h2⟩, fun h => h.1.2 h1⟩⟩

end FiniteTypeFoundations.Regluing

end
