/-
The determinants of one block on the charts of the stack of semistable bundles.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentRatios
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentValues
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBlocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas

/-!
# Ratios of the determinants of one block

On the charts of the stack of semistable bundles the determinants of the values in one block for two
systems of covectors have a ratio, and these ratios change as those of sections of a line bundle do.

## Main definitions

* `ComplementaryLemmas.SemistableModuli.IsBlockRatio`: functions on the charts that are these ratios.

## Main results

* `ComplementaryLemmas.SemistableModuli.exists_isBlockRatio`: they exist.
* `ComplementaryLemmas.SemistableModuli.IsBlockRatio.isRatio`: they change as ratios of sections do.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry BundleQuotient ClassicalLanglands
open BundleQuotient.Setting
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_model_hom)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace ComplementaryLemmas.SemistableModuli

section Frame

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {D : Setting C H} {b : ℕ} {T : TwoChartTorsor H C R}
  {l₁ l₂ l₃ : Fin (D.r * D.e) → Fin D.r → k} {w w' : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}

/-- The determinants for another frame are multiples by one unit. -/
theorem exists_blockTheta_eq (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    (hw : D.IsThetaFrame l₁ T w) (hw' : D.IsThetaFrame l₂ T w') :
    ∃ d : R, IsUnit d ∧ ∀ l, blockTheta D b w' l = d * blockTheta D b w l := by
  obtain ⟨M, hM, hM₀, h⟩ := exists_isUnit_matrix hw.isFrame hw'.isFrame hw.component_eq_self
    hw'.component_eq_self
  refine ⟨_, ?_, blockTheta_changeFrame hb hM₀ h⟩
  have hu := isUnit_blockTheta hb hw'
  rw [blockTheta_changeFrame hb hM₀ h] at hu
  exact (IsUnit.mul_iff.1 hu).1

/-- The ratios of the determinants are multiplicative and do not depend on the frame. -/
theorem eq_mul_of_blockTheta (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    (hw : D.IsThetaFrame l₁ T w) (hw' : D.IsThetaFrame l₂ T w') {r₁₂ r₁₃ r₂₃ : R}
    (h₁₂ : r₁₂ * blockTheta D b w l₁ = blockTheta D b w l₂)
    (h₁₃ : r₁₃ * blockTheta D b w l₁ = blockTheta D b w l₃)
    (h₂₃ : r₂₃ * blockTheta D b w' l₂ = blockTheta D b w' l₃) : r₁₃ = r₁₂ * r₂₃ := by
  obtain ⟨d, hd, h⟩ := exists_blockTheta_eq hb hw hw'
  rw [h, h, mul_left_comm, hd.mul_right_inj] at h₂₃
  refine (isUnit_blockTheta hb hw).mul_right_cancel ?_
  rw [h₁₃, ← h₂₃, ← h₁₂]
  ring

/-- The ratios of the determinants of a family are mapped to those of its inverse images. -/
theorem map_blockRatio (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    {R' : Type u} [CommRing R'] [Algebra k R'] {T' : TwoChartTorsor H C R'} {x : R →ₐ[k] R'}
    (ψ : TwoChartTorsor.Hom x T T') {r : R} (h : r * blockTheta D b w l₁ = blockTheta D b w l₂) :
    x r * blockTheta D b (ψ.mapPair ∘ w) l₁ = blockTheta D b (ψ.mapPair ∘ w) l₂ := by
  have h' := congrArg x h
  rwa [map_mul, ← blockTheta_mapPair hb ψ, ← blockTheta_mapPair hb ψ] at h'

end Frame

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing L] [HopfAlgebra k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {D : Setting C.toTwoChartCurve H} {g : Fin D.a → Fin D.a → L} {ι : Type u}
  {l : ι → Fin (D.r * D.e) → Fin D.r → k}
  {A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
    Bun.toBase) ι} {b : ℕ}

variable (l A b) in
/-- The functions on the charts are the ratios of the determinants of a block. -/
def IsBlockRatio (t : ∀ i, ι → A.B i) : Prop :=
  ∀ i, ∃ (U : TwoChartTorsor H C.toTwoChartCurve (A.B i))
    (v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c) (M : Model U) (f : M.obj ≅ (A.obj i).obj),
    Bun.toBase.map f.hom ≫ (A.base i).hom = 𝟙 _ ∧ D.IsUniversal (l i) U v ∧
      ∀ j, t i j * blockTheta D b v (l i) = blockTheta D b v (l j)

/-- They exist. -/
theorem exists_isBlockRatio (hA : D.IsThetaAtlas l g A)
    (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1) :
    ∃ t, IsBlockRatio l A b t := by
  choose U v M f hf hU _ _ using hA.exists_model
  refine ⟨fun i j ↦ blockTheta D b (v i) (l j) * ↑(isUnit_blockTheta hb (hU i).isThetaFrame).unit⁻¹,
    fun i ↦ ⟨U i, v i, M i, f i, hf i, hU i, fun j ↦ ?_⟩⟩
  exact Units.inv_mul_cancel_right _ _

variable {t : ∀ i, ι → A.B i}

/-- **They change as the ratios of sections of a line bundle do.** -/
theorem IsBlockRatio.isRatio (ht : IsBlockRatio l A b t)
    (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1) : IsRatio A t where
  self i := by
    obtain ⟨U, v, M, f, hf, hU, h⟩ := ht i
    exact (isUnit_blockTheta hb hU.isThetaFrame).mul_right_cancel ((h i).trans (one_mul _).symm)
  mul {R _ _ z} e {i j f f' x x'} hf hf' m := by
    obtain ⟨U, v, M, φ, hφ, hU, h⟩ := ht i
    obtain ⟨U', v', M', φ', hφ', hU', h'⟩ := ht j
    obtain ⟨T, N, u, hu⟩ := exists_model_hom C z.obj e.inv
    obtain ⟨ψ⟩ := nonempty_hom_of_liesOver M φ hφ N u hu hf
    obtain ⟨ψ'⟩ := nonempty_hom_of_liesOver M' φ' hφ' N u hu hf'
    exact eq_mul_of_blockTheta hb (hU.isThetaFrame.map ψ) (hU'.isThetaFrame.map ψ')
      (map_blockRatio hb ψ (h j)) (map_blockRatio hb ψ (h m)) (map_blockRatio hb ψ' (h' m))

/-- **A family with a frame maps to a chart**, and the ratios are those of its determinants. -/
theorem IsBlockRatio.exists_liesOver (ht : IsBlockRatio l A b t)
    (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1) {R : Type u} [CommRing R]
    [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T)
    (hM : Bun.HasSemistableAdjoint M.obj) {i w} (h : D.IsThetaFrame (l i) T w) :
    ∃ (f : (⟨M.obj, hM⟩ : ObjectProperty.FullSubcategory _) ⟶ A.obj i) (x : A.B i →ₐ[k] R),
      A.LiesOver (Iso.refl _) f x ∧
        ∀ j, x (t i j) * blockTheta D b w (l i) = blockTheta D b w (l j) := by
  obtain ⟨U, v, M₀, φ, hφ, hU, hr⟩ := ht i
  obtain ⟨x, ψ, hψ⟩ := (hU.existsUnique R T w h).exists
  obtain rfl : ψ.mapPair ∘ v = w := funext hψ
  exact (exists_liesOver_of_hom M₀ φ hφ M hM ψ).imp fun f hf ↦
    ⟨x, hf, fun j ↦ map_blockRatio hb ψ (hr j)⟩

end ComplementaryLemmas.SemistableModuli
