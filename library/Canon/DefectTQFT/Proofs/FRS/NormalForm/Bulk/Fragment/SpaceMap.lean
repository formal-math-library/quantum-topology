/-
Networks which differ by drawings of one value in one embedded column give the same vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Disc

/-!
# Drawings in an embedded column

A positive embedding of a neighbourhood of the column into the inside of the connecting manifold
lifts to a space chart of every filling.  Two networks whose figures are a common rest and
drawings of one value in that column therefore give one vector.

## Main results

* `DefectTQFT.FRS.IsSpaceMap`: such an embedding.
* `DefectTQFT.FRS.fillingVector_eq_of_spaceMap`: the networks give one vector.
-/

open CategoryTheory Set DGGPR
open RibbonGraphB (Figure Boundary Diagram unitSquare spaceOrientation)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- A positive embedding of a neighbourhood of the column into the inside of the connecting
manifold. -/
structure IsSpaceMap (D : Double X) (Φ : ℝ × ℝ × ℝ → X.carrier × ℝ) (U : Set (ℝ × ℝ × ℝ)) :
    Prop where
  /-- The neighbourhood is open. -/
  isOpen : IsOpen U
  /-- It contains the column. -/
  column_subset : column ⊆ U
  /-- The map is smooth on it. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ U
  /-- It is injective on it. -/
  injOn : InjOn Φ U
  /-- It preserves the orientation. -/
  positive : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
    (X.orientation.prod realLine) Φ p
  /-- Its values lie inside. -/
  inside : ∀ p ∈ U, (Φ p).1 ∈ (𝓡∂ 2).interior X.carrier ∧ (Φ p).2 ^ 2 < D.height (Φ p).1

include hθ hd in
/-- **Networks which show drawings of one value in one column, and the same outside, give one
vector.** -/
theorem fillingVector_eq_of_spaceMap {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hΦ : IsSpaceMap D Φ U) {B B' : Boundary C} (hB : B.IsCentred) (hB' : B'.IsCentred)
    {d₀ d₁ : Diagram B B'}
    (hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s))
    (hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s))
    (hval : d₀.presentedVal hθ.1.2 hB hB' = d₁.presentedVal hθ.1.2 hB hB')
    {R : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → X.carrier × ℝ) × Arrow C)}
    (hR₁ : ∀ z ∈ R.1, z.1 ∉ Φ '' columnSlab) (hR₂ : ∀ w ∈ R.2, ∀ q, w.1 q ∉ Φ '' column)
    {N N' : Network X}
    (hN : (N.strandFigure D.height, N.couponFigure) =
      R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (drawingColumn B B' d₀.figure))
    (hN' : (N'.strandFigure D.height, N'.couponFigure) =
      R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (drawingColumn B B' d₁.figure))
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D N M)
    (hM' : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  obtain ⟨hw, e, he, h1, h2⟩ := hM
  obtain ⟨hw', e', he', h1', h2'⟩ := hM'
  have hcU := hΦ.column_subset
  have hsU : columnSlab ⊆ U := DGGPR.Spanning.columnSlab_subset_column.trans hcU
  obtain ⟨χ, hχ, hU⟩ := exists_spaceChart_of_embedding he' hΦ.isOpen
    ⟨_, hcU (show ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ column from
      ⟨⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, by norm_num, zero_le_two⟩)⟩
    hΦ.contMDiffOn hΦ.injOn hΦ.positive fun p hp => (hΦ.inside p hp).2
  have hχe : ∀ p ∈ U, e' (χ p) = Φ p := fun p hp => (hU p hp).1
  obtain ⟨ψ, hψo, hψe, hψout⟩ := he.exists_diffeomorph he'
  have hT : readFigure e' (M.graph.figure.map ψ) = (N.strandFigure D.height, N.couponFigure) :=
    (readFigure_map he' ψ hψe _).trans (Prod.ext h1 h2)
  have hT' : readFigure e' M'.graph.figure = (N'.strandFigure D.height, N'.couponFigure) :=
    Prod.ext h1' h2'
  -- the common rest, lifted to the filling
  let R' : BordismFigure C M'.toBordismB.carrier :=
    ({z ∈ M'.graph.figure.1 | (⟨e' z.1, mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ R.1},
      {w ∈ M'.graph.figure.2 | (e' ∘ w.1, w.2) ∈ R.2})
  have hR' : readFigure e' R' = R := by
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · have : z ∈ (readFigure e' M'.graph.figure).1 := by
        rw [hT', hN']
        exact Or.inl hz
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy.2
    · have : w ∈ (readFigure e' M'.graph.figure).2 := by
        rw [hT', hN']
        exact Or.inl hw
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, ⟨hy, hw⟩, rfl⟩
  have hR'₁ : ∀ z ∈ R'.1, z.1 ∉ χ '' columnSlab := fun z hz ⟨p, hp, hpz⟩ =>
    hR₁ _ hz.2 ⟨p, hp, (hχe p (hsU hp)).symm.trans (congrArg e' hpz)⟩
  have hR'₂ : ∀ w ∈ R'.2, ∀ q, w.1 q ∉ χ '' column := fun w hw q ⟨p, hp, hpw⟩ =>
    hR₂ _ hw.2 q ⟨p, hp, (hχe p (hcU hp)).symm.trans (congrArg e' hpw)⟩
  have hsplit : ∀ (T : BordismFigure C M'.toBordismB.carrier) (d : Diagram B B'),
      readFigure e' T =
        R ⊔ Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (drawingColumn B B' d.figure) →
      T = R' ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn B B' d.figure) := fun T d h => by
    apply readFigure_injective he'
    rw [h, readFigure_sup, hR', readFigure_image he' hχ hχe _
      (fun z hz => hsU (RT.drawingColumn_mem_columnSlab hz))
      (fun w hw q => hcU (RT.drawingColumn_coupon_mem_column _ hw q))]
  have hMfig := hsplit _ d₀ (hT.trans hN)
  have hM'fig := hsplit _ d₁ (hT'.trans hN')
  have himg₁ : ∀ (F : Figure C), (∀ z ∈ F.1, z.1 ∈ columnSlab) →
      ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) χ F).1, z.1 ∈ χ '' columnSlab := by
    rintro F hF _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem χ (hF z hz)
  have himg₂ : ∀ (F : Figure C), (∀ w ∈ F.2, ∀ q, w.1 q ∈ column) →
      ∀ w ∈ (Figure.image (𝓡∂ (2 + 1)) χ F).2, ∀ q, w.1 q ∈ χ '' column := by
    rintro F hF w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
    exact ⟨_, hF w₀ hw₀ (ρ q), (hρ q).symm⟩
  obtain ⟨ψ', hψ', hfig⟩ := exists_isBordismEquiv_of_rest ψ hψo hψout
    (K := χ '' column) (K₁ := χ '' columnSlab)
    (DGGPR.Spanning.isCompact_column.image_of_continuousOn (hχ.contMDiffOn.continuousOn.mono hcU))
    (by rintro _ ⟨p, hp, rfl⟩; exact (hU p (hcU hp)).2)
    (image_mono DGGPR.Spanning.columnSlab_subset_column) hR'₁ hR'₂
    (himg₁ _ fun _ hz => RT.drawingColumn_mem_columnSlab hz)
    (himg₂ _ fun _ hw => RT.drawingColumn_coupon_mem_column _ hw)
    (himg₁ _ fun _ hz => RT.drawingColumn_mem_columnSlab hz)
    (himg₂ _ fun _ hw => RT.drawingColumn_coupon_mem_column _ hw) hMfig hM'fig
  exact Z.vector_eq_of_presentedVal_eq hB hB' hθ hd hd₀ hd₁ hval hχ hcU hR'₁ hR'₂
    ⟨ψ', hψ', hw, hfig⟩
    ⟨Diffeomorph.refl _ _ _, ⟨fun x => M'.toBordismB.orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, hw',
      (figure_map_id _).trans hM'fig⟩

end DefectTQFT.FRS

end
