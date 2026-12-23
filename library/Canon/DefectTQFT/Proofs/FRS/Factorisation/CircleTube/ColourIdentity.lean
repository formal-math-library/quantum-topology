/-
The identity at one colour of the new core.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingSubstitution
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnJoining
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.DrawingValues
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PictureTails
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingDrawing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldDrawing

/-!
# The identity at one colour of the new core

The fillings on the surgery which show in the tube the pictures of the sheets that are cut, with
the fields of dual bases, sum with the dimensions as weights to a multiple of the filling which
shows there the picture of the sheet with the core of that colour.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.sum_smul_vector_fieldFigures`: the identity.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real Filter DGGPR BordismB
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open RibbonDiagramB (boundary isCentred_boundary rowEval)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  {A : C} [FrobeniusObj A]

/-- **The identity at one colour of the new core.** -/
theorem sum_smul_vector_fieldFigures (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hμΔ : CategoryStruct.comp (ComonObj.comul (X := A)) MonObj.mul = 𝟙 A)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) {I : Type} [Fintype I] (U : I → C)
    (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ) (hU : ∀ i, Simple (U i))
    (hall : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) (j : I)
    (P : ∀ i, bulkFields k A (U i) (U j) →ₗ[k] bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k)
    (hP : letI := fun i => handlePairing θ (e i)
      ∀ i φ φ', copairedValue (bulkFieldsEquivCentral k (U i) (U j) φ).1
        (bulkFieldsEquivCentral k (U (bar i)) (U (bar j)) φ').1 =
          (TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j) / D *
            P i φ φ') • 𝟙 (𝟙_ C))
    {n : I → ℕ} (b : ∀ i, Module.Basis (Fin (n i)) k (bulkFields k A (U i) (U j)))
    (b' : ∀ i, Fin (n i) → bulkFields k A (U (bar i)) (U (bar j)))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : _ → k) a')
    {S : DecoratedSurface C} {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (Sg : RT.TubeSurgery W τ) {ε l R s₀ w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hw : 0 < w) (hwR : w < 3 / 5 * R)
    (hs₀' : ∀ s ∈ Ioo (0 : ℝ) (1 / 4), 1 - √(1 - s) < s₀) (hs₀1 : s₀ < 1)
    (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256)
    (Out : BordismFigure C Sg.manifold.carrier)
    (hO₁ : ∀ z ∈ Out.1, z.1 ∈ range Sg.newTube →
      ∃ c a, 1 < |a| ∧ z.1 = tubePlace Sg (capAngle c, a, 0))
    (hO₂ : ∀ w ∈ Out.2, ∀ q, w.1 q ∈ range Sg.newTube →
      ∃ a b, |b| + 1 / 2 ≤ |a| ∧ w.1 q = tubePlace Sg (π, a, b)) (wt : ℤ)
    (M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) Sg.manifold)
    (hM : M.figure = BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (ringPicture A (e j).hom l R l (ε / 4000) w (π + 12 * ε) (π + 16 * ε) ⊔
          (∅, {(lowerSquare (ε / 4000) R,
            Arrow.mk ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv))})))
        (tubeBall Sg 1) ⊔ Out)
    (Γ : ∀ i, Fin (n i) →
      CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) Sg.manifold)
    (hΓ : ∀ i a, ∃ s ∈ Ioo (0 : ℝ) (1 / 4), ∃ δ ∈ Ioo (0 : ℝ) 1,
      (Γ i a).figure = BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (fieldPicture A (b i a).1 (b' i a).1
            ((TensorCat.ribbonScalarDim k θ (U i))⁻¹ • (e i).inv) l s₀ s δ ⊔
          (∅, {(lowerSquare s δ,
            Arrow.mk ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv))})))
        (tubeBall Sg 1) ⊔ Out) :
    ∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ a, fillingVector Z.map Z.unit
        (⟨Sg.manifold, Γ i a, wt⟩ : DecoratedCobordism DecoratedSurface.empty S) =
      (TensorCat.ribbonScalarDim k θ (U j) / D) • fillingVector Z.map Z.unit
        (⟨Sg.manifold, M, wt⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  classical
  have hRε : R ≤ ε / 32 := by linarith
  have hs' : ε / 4000 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  have hs₀s : s₀ ∈ Ioo (1 - √(1 - ε / 4000)) 1 := ⟨hs₀' _ hs', hs₀1⟩
  obtain ⟨dM, hdM, hvM, hcM⟩ := exists_ringDrawing hθ.1.2 (A := A) hε hε1 hR hRl hlε
    (by linarith : R ≤ l) le_rfl hs' hw hwR (e j).hom
  choose dF hdF hvF hcF using fun i (a : Fin (n i)) => exists_fieldDrawing hθ.1.2 hμΔ hε hε1 hl hlε
    hs'.1 le_rfl hR hRε hs₀s hs₀ε (e i) (b i a) (b' i a)
    (TensorCat.ribbonScalarDim k θ (U i))⁻¹
  obtain ⟨H₁, hH₁, hfix₁, hval₁⟩ := exists_columnPull Sg hε hε1 hR hRε
  obtain ⟨H₂, hH₂, hfix₂, hval₂⟩ := exists_valleyPull Sg hε hε1
  -- the two pictures and what they have in the plane of the poles
  have out : ∀ {z : ℝ × ℝ × ℝ}, |z.2.1| + |z.2.2| ≤ 2 * ε ∨ ((z.1 = 0 ∨ z.1 = π) ∧ z.2.2 = 0) →
      1 < z.2.1 ^ 2 + z.2.2 ^ 2 → (z.1 = 0 ∨ z.1 = π) ∧ z.2.2 = 0 := fun {z} h h1 =>
    h.resolve_left fun h2 => h1.not_ge (sq_add_sq_le_one (by linarith))
  have hL : ∀ q : unitSquare, (lowerSquare (ε / 4000) R q).2.1 ^ 2 +
      (lowerSquare (ε / 4000) R q).2.2 ^ 2 ≤ 1 ∧
      (lowerSquare (ε / 4000) R q).1 ∈ Ioo (π + 3 / 5) (2 * π - 3 / 5) := fun q => by
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := q.2
    have h3 := pi_gt_three
    have h4 := pi_lt_four
    have hb : |(q : ℝ × ℝ).1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [lowerSquare]
    · have : (R * ((q : ℝ × ℝ).1 - 1 / 2)) ^ 2 ≤ R ^ 2 * (1 / 2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2) (sq_nonneg R)
      nlinarith [mul_le_mul_of_nonneg_left (show R ≤ 1 by linarith) hR.le]
    · nlinarith [mul_le_mul_of_nonneg_left b1 (mul_nonneg pi_pos.le hs'.1.le)]
    · nlinarith [mul_le_mul_of_nonneg_left b0 (mul_nonneg pi_pos.le hs'.1.le)]
  obtain ⟨hshow, hr₁, hr₂⟩ := hcM.map_ball_sup_outside hε hε1
    (fun q hq => (Horseshoe.risingPull_spec hε hε1 hR hRε hq).1)
    (fun q hq => (Horseshoe.risingPull_spec hε hε1 hR hRε hq).2)
    (fun z hz => out (near_of_mem_ringPicture A hl hlε hR (by linarith) le_rfl _ hz))
    (fun v hv => ringPicture_coupon_mem A hε1 hl hlε (abs_le.2 ⟨by linarith, by linarith⟩) _ hv)
    (L := (lowerSquare (ε / 4000) R,
      Arrow.mk ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv)))
    hL hO₁ hO₂ hfix₁ (fun q hq => hval₁ q hq.1 hq.2.le)
  -- the members and their drawings
  let o : Option (Σ i, Fin (n i)) →
      Diagram (boundary (up (U j) ⊗ up (U (bar j)))) (boundary (up A ⊗ up A)) :=
    fun o => o.elim dM fun m => dF m.1 m.2
  let c : Option (Σ i, Fin (n i)) → k := fun o =>
    o.elim (-(TensorCat.ribbonScalarDim k θ (U j) / D)) fun m =>
      TensorCat.ribbonScalarDim k θ (U m.1)
  let V : Option (Σ i, Fin (n i)) → DecoratedCobordism DecoratedSurface.empty S := fun o =>
    o.elim ⟨Sg.manifold, M, wt⟩ fun m => ⟨Sg.manifold, Γ m.1 m.2, wt⟩
  have hd : ∀ o' a, ∀ q ∈ unitSquare, ((o o').plaque a q).1 = 1 / 2 ∧
      ∃ t : ℝ, 0 < t ∧ fderiv ℝ ((o o').plaque a) q (0, 1) = (0, 0, t) := by
    rintro (_ | ⟨i, a⟩)
    exacts [hdM, hdF i a]
  have hsum : ∑ o', c o' • (o o').presentedVal hθ.1.2 (isCentred_boundary _)
      (isCentred_boundary _) = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    have h := sum_fieldValues_eq_ringValue hθ hD hμΔ hA U bar e hU hall j P hP b b' hb
    simp only [Finset.smul_sum] at h
    simp only [o, c, Option.elim, hvM, hvF]
    rw [h, neg_smul, neg_add_cancel]
  have hV : ∀ o', ∃ ψ : (V o').toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      Sg.manifold.carrier, CGP.IsBordismEquiv (V o').toBordismB Sg.manifold ψ ∧
        (V o').weight = wt ∧ (V o').graph.figure.map ψ =
          (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
            (({z ∈ (ringPicture A (e j).hom l R l (ε / 4000) w (π + 12 * ε) (π + 16 * ε)).1 |
                z.1.2.1 ^ 2 + z.1.2.2 ^ 2 ≤ 1 ∧
                  Horseshoe.loopUndo ε z.1 ∉ Horseshoe.columnCoord ε '' columnSlab},
              {(lowerSquare (ε / 4000) R, Arrow.mk
                ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv))}) : Figure C) ⊔ Out) ⊔
            Figure.image (𝓡∂ (2 + 1)) (tubeColumn Sg ε)
              (drawingColumn (boundary (up (U j) ⊗ up (U (bar j)))) (boundary (up A ⊗ up A))
                (o o').figure) := by
    rintro (_ | ⟨i, a⟩)
    · exact ⟨H₁, hH₁, rfl, (congrArg (BordismFigure.map H₁) hM).trans hshow⟩
    obtain ⟨s, hs, δ, hδ, hfig⟩ := hΓ i a
    obtain ⟨K, g, m, hK, hKfix, hg, h1, h2, h3, h4, hper, hcore, hsq⟩ :=
      exists_handleStretch Sg hs hδ hs' ⟨hR, show R < 1 by linarith⟩
    obtain ⟨hfld, -, -⟩ := (hcF i a).map_ball_sup_outside hε hε1
      (fun q hq => (Horseshoe.valleyPull_spec hε hε1 hq).1)
      (fun q hq => (Horseshoe.valleyPull_spec hε hε1 hq).2)
      (fun z hz => out (near_of_mem_fieldPicture A hl hlε hs₀1 _ _ _ hz))
      (fun v hv => fieldPicture_coupon_mem A hε1 hl hlε (abs_le.2 ⟨by linarith, by linarith⟩)
        _ _ _ hv)
      (L := (lowerSquare (ε / 4000) R,
        Arrow.mk ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv)))
      hL hO₁ hO₂ hfix₂ (fun q hq => hval₂ q hq.1 hq.2.le)
    have hstr := map_fieldPicture_stretch A hKfix hg h1 h2 h3 h4 hper hcore hsq (l := l)
      hs hs' hs₀1 (by linarith) (b i a).1 (b' i a).1
      ((TensorCat.ribbonScalarDim k θ (U i))⁻¹ • (e i).inv)
      ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv)
    have hKO : BordismFigure.map K Out = Out := by
      refine (BordismFigure.map_congr (g := id) (fun z hz => hKfix _ ?_) fun W hW q =>
        (hKfix _ ?_).self_of_nhds).trans (BordismFigure.map_id_eq Out)
      · rintro ⟨p, ⟨-, hp⟩, hpz⟩
        obtain ⟨c', a', ha', hz'⟩ := hO₁ z hz ⟨_, hpz⟩
        obtain ⟨-, h2⟩ := (tubePlace_eq_iff Sg).1 (hpz.trans hz')
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
        simp only at e1 e2
        have h3 : 1 ≤ a' ^ 2 := by
          rw [← sq_abs]
          nlinarith
        rw [e1] at hp
        linarith [sq_nonneg p.2.2]
      · rintro ⟨p, ⟨-, hp⟩, hpz⟩
        obtain ⟨a', b', hab, hz'⟩ := hO₂ W hW q ⟨_, hpz⟩
        obtain ⟨-, h2⟩ := (tubePlace_eq_iff Sg).1 (hpz.trans hz')
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
        simp only at e1 e2
        rw [e1, e2] at hp
        nlinarith [sq_abs a', abs_nonneg b', sq_nonneg b']
    refine ⟨K.trans H₂, hK.trans hH₂, rfl, ?_⟩
    show (Γ i a).figure.map (H₂ ∘ K) = _
    rw [← BordismFigure.map_map_eq K H₂ _ (K.mdifferentiable (by simp))
      (H₂.mdifferentiable (by simp)), hfig, BordismFigure.map_sup K, hstr, hKO, hfld]
    refine congrArg (fun T => (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
      ((T, _) : Figure C) ⊔ Out) ⊔ _) ?_
    have hT := ringPicture_offSlab_eq A hε hε1 hR (by linarith : R ≤ l) le_rfl hlε hs' hs₀s hs₀ε
      (w := w) (δ := R) (b i a).1 (b' i a).1 (e j).hom
      ((TensorCat.ribbonScalarDim k θ (U i))⁻¹ • (e i).inv)
    ext z
    have := Set.ext_iff.1 hT z
    simp only [mem_ofPred_eq] at this ⊢
    tauto
  obtain ⟨hcO, hcU, hcS, hcI, hcP⟩ := isChart_tubeColumn Sg hε hε1
  have h0 := Z.sum_smul_vector_drawings_eq_zero (n := wt) (isCentred_boundary _)
    (isCentred_boundary _) hθ hD o hd c hsum (W := V) ⟨hcO, hcS, hcI, hcP⟩ hcU hr₁ hr₂ hV
  rw [Fintype.sum_option, Fintype.sum_sigma] at h0
  simp only [c, V, Option.elim, neg_smul, ← Finset.smul_sum, neg_add_eq_zero] at h0
  exact h0.symm

end DefectTQFT.FRS

end
