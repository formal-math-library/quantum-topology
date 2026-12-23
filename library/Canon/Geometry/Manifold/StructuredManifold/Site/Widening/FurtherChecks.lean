import Canon.Geometry.Manifold.StructuredManifold.Site


open CategoryTheory Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace CartesianSpace.FurtherChecks

section Opens

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

def opensPartialDiffeo (W : Opens M) (w : W) :
    PartialDiffeomorph (𝓡 d) (𝓡 d) W M ∞ where
  toPartialEquiv := (W.openPartialHomeomorphSubtypeCoe ⟨w⟩).toPartialEquiv
  open_source := (W.openPartialHomeomorphSubtypeCoe ⟨w⟩).open_source
  open_target := (W.openPartialHomeomorphSubtypeCoe ⟨w⟩).open_target
  contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
  contMDiffOn_invFun y hy := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(W.openPartialHomeomorphSubtypeCoe ⟨w⟩).open_target.mem_nhds hy] with z hz
    exact (W.openPartialHomeomorphSubtypeCoe ⟨w⟩).right_inv hz

theorem isLocalDiffeomorph_subtype_val (W : Opens M) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (Subtype.val : W → M) := fun w =>
  ⟨opensPartialDiffeo W w, by simp only [opensPartialDiffeo,
      Opens.openPartialHomeomorphSubtypeCoe_source, Set.mem_univ], fun _ _ => rfl⟩

def diffeoOfIsOpenEmbedding (g : EuclideanSpace ℝ (Fin d) → M) (hg : IsOpenEmbedding g)
    (hl : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ g) (W : Opens M) (hW : Set.range g = W) :
    Diffeomorph (𝓡 d) (𝓡 d) (EuclideanSpace ℝ (Fin d)) W ∞ :=
  let F : EuclideanSpace ℝ (Fin d) → W := fun x =>
    ⟨g x, by rw [← SetLike.mem_coe, ← hW]; exact Set.mem_range_self x⟩
  have hF : Function.Bijective F :=
    ⟨fun _ _ h => hg.injective (congrArg Subtype.val h), fun w => by
      obtain ⟨x, hx⟩ : (w : M) ∈ Set.range g := by rw [hW]; exact w.2
      exact ⟨x, Subtype.ext hx⟩⟩
  { toEquiv := Equiv.ofBijective F hF
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff W F).mp hl.contMDiff
    contMDiff_invFun := by
      intro w
      have hx : g ((Equiv.ofBijective F hF).symm w) = w :=
        congrArg Subtype.val ((Equiv.ofBijective F hF).apply_symm_apply w)
      have hlx := hl ((Equiv.ofBijective F hF).symm w)
      have hc := hlx.localInverse_contMDiffAt
      rw [hx] at hc
      refine (hc.comp w contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
      have hs : (Subtype.val : W → M) ⁻¹' hlx.localInverse.source ∈ 𝓝 w :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (hlx.localInverse_open_source.mem_nhds (by rw [← hx]; exact hlx.localInverse_mem_source))
      filter_upwards [hs] with w' hw'
      apply hF.1
      change F ((Equiv.ofBijective F hF).symm w') = F (hlx.localInverse (w' : M))
      rw [Equiv.ofBijective_apply_symm_apply F hF]
      exact Subtype.ext (hlx.localInverse_right_inv hw').symm }

theorem dim_eq_of_diffeomorph {n : ℕ} (W : Opens M) (hW : (W : Set M).Nonempty)
    (Φ : Diffeomorph (𝓡 d) (𝓡 n) W (EuclideanSpace ℝ (Fin n)) ∞) : n = d := by
  obtain ⟨w, hw⟩ := hW
  have e := Φ.mfderivToContinuousLinearEquiv (by simp) ⟨w, hw⟩
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := e.toLinearEquiv.finrank_eq
  simpa only [finrank_euclideanSpace_fin] using h.symm

end Opens

theorem mem_goodOpenCover_iff (U : CartesianSpace) (R : Presieve U) :
    R ∈ goodOpenCover U ↔
      (∀ ⦃V⦄ (f : V ⟶ U), R f →
        IsOpenEmbedding f ∧ IsLocalDiffeomorph (𝓡 V.dim) (𝓡 U.dim) ∞ f) ∧
      (⋃ (V : CartesianSpace) (f : V ⟶ U) (_ : R f), Set.range f) = Set.univ ∧
      ∀ (k : ℕ) (V : Fin (k + 1) → CartesianSpace) (f : ∀ i, V i ⟶ U), (∀ i, R (f i)) →
        (⋂ i, Set.range (f i)) = ∅ ∨ ∃ (n : ℕ) (hW : IsOpen (⋂ i, Set.range (f i))),
          Nonempty (Diffeomorph (𝓡 U.dim) (𝓡 n) (⟨⋂ i, Set.range (f i), hW⟩ : Opens U.carrier)
            (EuclideanSpace ℝ (Fin n)) ∞) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, Set.eq_univ_of_forall fun x => ?_, fun k V f hf => ?_⟩
    · obtain ⟨V, f, hf, hx⟩ := h2 x
      exact Set.mem_iUnion.2 ⟨V, Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨hf, hx⟩⟩⟩
    · rcases h3 k V f hf with h | ⟨g, hg, hl, hr⟩
      · exact Or.inl h
      · have hO : IsOpen (⋂ i, Set.range (f i)) := by rw [← hr]; exact hg.isOpen_range
        exact Or.inr ⟨U.dim, hO, ⟨(diffeoOfIsOpenEmbedding g hg hl ⟨_, hO⟩ hr).symm⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x => ?_, fun k V f hf => ?_⟩
    · have hx : x ∈ ⋃ (V : CartesianSpace) (f : V ⟶ U) (_ : R f), Set.range f :=
        h2 ▸ Set.mem_univ x
      simp only [Set.mem_iUnion] at hx
      obtain ⟨V, f, hf, hx⟩ := hx
      exact ⟨V, f, hf, hx⟩
    · rcases h3 k V f hf with h | ⟨n, hW, ⟨Φ⟩⟩
      · exact Or.inl h
      · by_cases he : (⋂ i, Set.range (f i)) = ∅
        · exact Or.inl he
        · right
          obtain rfl := dim_eq_of_diffeomorph _ (Set.nonempty_iff_ne_empty.2 he) Φ
          refine ⟨Subtype.val ∘ Φ.symm, (Opens.isOpenEmbedding' _).comp
            Φ.symm.toHomeomorph.isOpenEmbedding, fun x => IsLocalDiffeomorphAt.comp
              (hf := Φ.symm.isLocalDiffeomorph x)
              (hg := isLocalDiffeomorph_subtype_val _ (Φ.symm x)), ?_⟩
          rw [Set.range_comp]
          ext x
          constructor
          · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
            exact (Φ.symm y).2
          · intro hx
            exact ⟨⟨x, hx⟩, ⟨Φ ⟨x, hx⟩, Φ.symm_apply_apply _⟩, rfl⟩

end CartesianSpace.FurtherChecks
