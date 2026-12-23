/-
Relations between drawings pass to the fillings which show them in one embedded column.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap

/-!
# Relations in an embedded column

Fillings on connecting manifolds of one double whose figures in `X × ℝ` are a common rest and
drawings in one embedded column satisfy every linear relation of the values of the drawings.

## Main results

* `DefectTQFT.FRS.sum_smul_fillingVector_eq_zero_of_spaceMap`: the relation.
-/

open CategoryTheory Set DGGPR
open RibbonGraphB (Figure Boundary Diagram unitSquare)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold

noncomputable section

universe w v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

include hθ hd in
/-- **Drawings with a relation in one column give fillings with that relation.** -/
theorem sum_smul_fillingVector_eq_zero_of_spaceMap {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hΦ : IsSpaceMap D Φ U) {B B' : Boundary C} (hB : B.IsCentred)
    (hB' : B'.IsCentred) {ι : Type w} [Fintype ι] {F : ι → Diagram B B'}
    (hF : ∀ o c, ∀ q ∈ unitSquare, ((F o).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((F o).plaque c) q (0, 1) = (0, 0, s))
    (c : ι → k) (hsum : ∑ o, c o • (F o).presentedVal hθ.1.2 hB hB' = 0)
    {R : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)}
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ Φ '' columnSlab) (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ Φ '' column)
    {M : ι → DecoratedCobordism DecoratedSurface.empty D.surface} (hw : ∀ o, (M o).weight = 0)
    {j : ∀ o, (M o).toBordismB.carrier → X.carrier × ℝ}
    (hj : ∀ o, D.IsConnectingManifold (M o).toBordismB (j o))
    (hfig : ∀ o, readFigure (j o) (M o).graph.figure =
      R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (drawingColumn B B' (F o).figure)) :
    ∑ o, c o • fillingVector Z.map Z.unit (M o) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun o _ => isEmptyElim o
  obtain ⟨o₀⟩ := ‹Nonempty ι›
  have he' := hj o₀
  have hcU := hΦ.column_subset
  have hsU : columnSlab ⊆ U := DGGPR.Spanning.columnSlab_subset_column.trans hcU
  obtain ⟨χ, hχ, hU⟩ := exists_spaceChart_of_embedding he' hΦ.isOpen
    ⟨_, hcU (show ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ column from
      ⟨⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, by norm_num, zero_le_two⟩)⟩
    hΦ.contMDiffOn hΦ.injOn hΦ.positive fun p hp => (hΦ.inside p hp).2
  have hχe : ∀ p ∈ U, (j o₀) (χ p) = Φ p := fun p hp => (hU p hp).1
  -- the common rest, lifted to one filling
  let R' : BordismFigure C (M o₀).toBordismB.carrier :=
    ({z ∈ (M o₀).graph.figure.1 |
      (⟨(j o₀) z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (j o₀) z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (j o₀) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ R.1},
      {w ∈ (M o₀).graph.figure.2 | ((j o₀) ∘ w.1, w.2) ∈ R.2})
  have hR' : readFigure (j o₀) R' = R := by
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · have : z ∈ (readFigure (j o₀) (M o₀).graph.figure).1 := by
        rw [hfig o₀]
        exact Or.inl hz
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · have : w ∈ (readFigure (j o₀) (M o₀).graph.figure).2 := by
        rw [hfig o₀]
        exact Or.inl hw
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, ⟨hy, hw⟩, rfl⟩
  have hR'₁ : ∀ z ∈ R'.1, z.1 ∉ χ '' columnSlab := fun z hz ⟨p, hp, hpz⟩ =>
    hR₁ _ hz.2 ⟨p, hp, (hχe p (hsU hp)).symm.trans (congrArg (j o₀) hpz)⟩
  have hR'₂ : ∀ w ∈ R'.2, ∀ q, w.1 q ∉ χ '' column := fun w hw q ⟨p, hp, hpw⟩ =>
    hR₂ _ hw.2 q ⟨p, hp, (hχe p (hcU hp)).symm.trans (congrArg (j o₀) hpw)⟩
  have hsplit : ∀ (T : BordismFigure C (M o₀).toBordismB.carrier) (o : ι),
      readFigure (j o₀) T =
        R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (drawingColumn B B' (F o).figure) →
      T = R' ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn B B' (F o).figure) := fun T o h => by
    apply readFigure_injective he'
    rw [h, readFigure_sup, hR', readFigure_image he' hχ hχe _
      (fun z hz => hsU (RT.drawingColumn_mem_columnSlab hz))
      (fun w hw q => hcU (RT.drawingColumn_coupon_mem_column _ hw q))]
  have himg₁ : ∀ o, ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn B B' (F o).figure)).1,
      z.1 ∈ χ '' columnSlab := by
    rintro o _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem χ (RT.drawingColumn_mem_columnSlab hz)
  have himg₂ : ∀ o, ∀ w ∈ (Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn B B' (F o).figure)).2,
      ∀ q, w.1 q ∈ χ '' column := by
    rintro o w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
    exact ⟨_, RT.drawingColumn_coupon_mem_column _ hw₀ (ρ q), (hρ q).symm⟩
  refine Z.sum_smul_vector_drawings_eq_zero (n := 0) hB hB' hθ hd F hF c hsum hχ hcU hR'₁ hR'₂
    fun o => ?_
  obtain ⟨ψ, hψo, hψe, hψout⟩ := (hj o).exists_diffeomorph he'
  have hMfig := hsplit _ o ((readFigure_map he' ψ hψe _).trans (hfig o))
  obtain ⟨ψ', hψ', hfig'⟩ := exists_isBordismEquiv_of_rest ψ hψo hψout
    (K := χ '' column) (K₁ := χ '' columnSlab)
    (DGGPR.Spanning.isCompact_column.image_of_continuousOn (hχ.contMDiffOn.continuousOn.mono hcU))
    (by rintro _ ⟨p, hp, rfl⟩; exact (hU p (hcU hp)).2)
    (image_mono DGGPR.Spanning.columnSlab_subset_column) hR'₁ hR'₂
    (himg₁ o) (himg₂ o) (himg₁ o₀) (himg₂ o₀) hMfig (hsplit _ o₀ (hfig o₀))
  exact ⟨ψ', hψ', hw o, hfig'⟩

end DefectTQFT.FRS

end
