import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Twist
import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum

universe u

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint Filter Topology

/-- The map `B ↦ A ⊕ B` from `O(m)` to `O(k)` is continuous. -/
theorem continuous_blockOrth_right {n m k : ℕ} (h : n + m = k)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Continuous fun B : Matrix.orthogonalGroup (Fin m) ℝ => blockOrth h A B := by
  apply Continuous.subtype_mk
  exact (continuous_const.matrix_fromBlocks continuous_const continuous_const
    continuous_subtype_val).matrix_reindex _ _

/-- The action `(A, v) ↦ A v` of `O(m)` on `Sᵐ = ℝᵐ ∪ {∞}` is jointly continuous. -/
theorem continuous_sphereAct (m : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin m) ℝ × OnePoint (Fin m → ℝ) =>
      OnePoint.map ((p.1 : Matrix (Fin m) (Fin m) ℝ).mulVec) p.2 := by
  have := compactSpace_orthogonalGroup m
  rw [continuous_iff_continuousAt]
  rintro ⟨A, v⟩
  induction v using OnePoint.rec with
  | infty =>
    change Tendsto _ (𝓝 (A, (∞ : OnePoint (Fin m → ℝ)))) (𝓝 ∞)
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    let L : Set (Fin m → ℝ) :=
      (fun q : Matrix.orthogonalGroup (Fin m) ℝ × (Fin m → ℝ) =>
        ((q.1⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).mulVec q.2) ''
        (Set.univ ×ˢ s)
    have hL : IsCompact L := (isCompact_univ.prod hs).image
      (Continuous.matrix_mulVec (continuous_subtype_val.comp (continuous_inv.comp continuous_fst))
        continuous_snd)
    have hN : ((↑) '' L : Set (OnePoint (Fin m → ℝ)))ᶜ ∈ 𝓝 (∞ : OnePoint (Fin m → ℝ)) :=
      (isOpen_compl_image_coe.2 ⟨hL.isClosed, hL⟩).mem_nhds infty_notMem_image_coe
    filter_upwards [prod_mem_nhds univ_mem hN] with p hp
    obtain ⟨B, w⟩ := p
    have hw := hp.2
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      refine Or.inl ⟨(B : Matrix (Fin m) (Fin m) ℝ).mulVec w, fun hBw => hw ⟨w, ?_, rfl⟩, rfl⟩
      refine ⟨(B, (B : Matrix (Fin m) (Fin m) ℝ).mulVec w), ⟨Set.mem_univ _, hBw⟩, ?_⟩
      change ((B⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).mulVec
        ((B : Matrix (Fin m) (Fin m) ℝ).mulVec w) = w
      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact Matrix.one_mulVec w
  | coe v =>
    have e := (IsOpenEmbedding.id.prodMap (isOpenEmbedding_coe (X := Fin m → ℝ))).continuousAt_iff
      (g := fun p : Matrix.orthogonalGroup (Fin m) ℝ × OnePoint (Fin m → ℝ) =>
        OnePoint.map ((p.1 : Matrix (Fin m) (Fin m) ℝ).mulVec) p.2) (x := (A, v))
    refine e.1 ?_
    exact (continuous_coe.comp (Continuous.matrix_mulVec
      (continuous_subtype_val.comp continuous_fst) continuous_snd)).continuousAt

variable {G : Type} [Group G] [TopologicalSpace G] (X : GSpectrum.{u} G) {m : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- For a continuous `ρ` and an action of `G` continuous on each `G × Xₙ`, the action of `G` on
`(sh_V X)ₙ = X_{n+m}` is continuous on `G × X_{n+m}`. -/
theorem continuous_shiftGAct (hρ : Continuous ρ)
    (hX : ∀ n, Continuous fun p : G × X.V.X n => (X.ρ p.1).f n p.2) (n : ℕ) :
    Continuous fun p : G × X.V.X (n + m) => shiftGAct X ρ p.1 n p.2 :=
  (X.V.continuous_act (n + m)).comp
    (((continuous_blockOrth_right rfl 1).comp (hρ.comp continuous_fst)).prodMk (hX (n + m)))

/-- For a locally compact `G`, a continuous `ρ` and an action of `G` continuous on each `G × Xₙ`,
the diagonal action of `G` on `(X ∧ S^V)ₙ = Xₙ ∧ Sᵐ` is continuous on `G × (Xₙ ∧ Sᵐ)`. -/
theorem continuous_smashGAct [LocallyCompactSpace G] (hρ : Continuous ρ)
    (hX : ∀ n, Continuous fun p : G × X.V.X n => (X.ρ p.1).f n p.2) (n : ℕ) :
    Continuous fun p : G × SmashLevel X.V m n => smashGAct X ρ p.1 n p.2 := by
  refine (isQuotientMap_smashLevel X.V m n).continuous_lift_prod_right
    (g := fun p : G × SmashLevel X.V m n => smashGAct X ρ p.1 n p.2) ?_
  exact continuous_quot_mk.comp
    (((hX n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_sphereAct m).comp
        ((hρ.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))

end OrthogonalSpectrum.ShiftBuild
