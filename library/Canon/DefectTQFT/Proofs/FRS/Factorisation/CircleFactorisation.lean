/-
The factorisation identity of a circle.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Members
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColourIdentity
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingMember
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SpherePairing

/-!
# The identity of a circle

One surgery along the tube over a circle shows the correlator of the sheet and all glued values of
the circle.  The line across the core becomes the colours of the new core, and at each colour the
pictures of the sheets that are cut sum to that of the sheet.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.sum_circleGluing_of_copairedValue`: the identity.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real DGGPR BordismB
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **The identity of the circle**, from the values of the pairing. -/
theorem sum_circleGluing_of_copairedValue (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hμΔ : CategoryStruct.comp (ComonObj.comul (X := A)) MonObj.mul = 𝟙 A)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) {I : Type} [Fintype I] (U : I → C)
    (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ) (hU : ∀ i, Simple (U i))
    (hall : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}
    (hf : IsCircleCollar X f r) (Xd : Double X)
    (P : ∀ i j, bulkFields k A (U i) (U j) →ₗ[k] bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k)
    (hP : letI := fun i => handlePairing θ (e i)
      ∀ i j φ φ', copairedValue (FrobeniusNetwork.bareField A (φ : bulkFields k A (U i) (U j)).1)
        (FrobeniusNetwork.bareField A (φ' : bulkFields k A (U (bar i)) (U (bar j))).1) =
          (TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j) / D *
            P i j φ φ') • 𝟙 (𝟙_ C))
    (G : ∀ i j, bulkFields k A (U i) (U j) →ₗ[k] bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k]
      Z.obj Xd.surface)
    (hG : ∀ i j φ φ' w, w = G i j φ φ' ↔ IsCircleValue Z Xd f r (e i) (e j) φ φ' w)
    (n : I → I → ℕ) (b : ∀ i j, Module.Basis (Fin (n i j)) k (bulkFields k A (U i) (U j)))
    (b' : ∀ i j, Module.Basis (Fin (n i j)) k (bulkFields k A (U (bar i)) (U (bar j))))
    (hb : ∀ i j α β, P i j (b i j α) (b' i j β) = (Pi.single α 1 : _ → k) β) :
    IsCorrelator Z Xd (∑ i, ∑ j,
      (TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j)) •
        ∑ α, G i j (b i j α) (b' i j α)) := by
  classical
  have hπ := pi_gt_three
  have hs₀ε : (1 - (1 - √(1 / 256000))) ^ 2 ≤ (1 / 1000 : ℝ) / 256 := by
    rw [sub_sub_cancel, sq_sqrt (by norm_num)]
    norm_num
  set s₀ : ℝ := 1 - √(1 / 256000) with hs₀
  have hs₀1 : s₀ < 1 := by
    rw [hs₀]
    linarith [sqrt_pos.2 (show (0 : ℝ) < 1 / 256000 by norm_num)]
  obtain ⟨M, τ, Sg, Out, ⟨hw, hcor⟩, ⟨hτe, hτl, hint, hax⟩, ⟨hline, hcoup, hends⟩, ⟨hO₁, hO₂⟩,
      ⟨hin, hout, hsides⟩, hmem⟩ :=
    exists_circleMembers Z hf Xd (J := Σ p : I × I, Fin (n p.1 p.2))
      (fun m => b m.1.1 m.1.2 m.2) (fun m => b' m.1.1 m.1.2 m.2) (fun m => e m.1.1)
      (fun m => e m.1.2) (l := 1 / 64000) (s₀ := s₀) (by norm_num) le_rfl hs₀1
      (hs₀ε.trans (by norm_num))
  obtain ⟨R₀, hR₀, hcol⟩ := exists_coreColours hθ hD Z U bar e hU hall hτe hτl hint Sg hax
    M.graph (by norm_num : (0 : ℝ) < 1 / 64000) A hline hcoup hends
  set R := min R₀ (1 / 2048000) with hRdef
  have hR : 0 < R := lt_min hR₀ (by norm_num)
  have hRl : R ≤ 1 / 2048000 := min_le_right _ _
  obtain ⟨T, hT, hv⟩ := hcol R ⟨hR, min_le_left _ _⟩ (s := 1 / 4000000) (δ := R) (w := R / 2)
    (top := π + 12 * (1 / 1000)) (bot := π + 16 * (1 / 1000)) (by norm_num) (by norm_num) hR
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith [pi_lt_four]) 0
  have hbare : ∀ {V W : C} (φ : bulkFields k A V W),
      (bulkFieldsEquivCentral k V W φ).1 = FrobeniusNetwork.bareField A φ.1 := fun φ =>
    bulkFieldsEquivCentral_eq_bareField φ
  have hMfig : ∀ j, (T j).figure = BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
      (ringPicture A (e j).hom (1 / 64000) R (1 / 64000) (1 / 4000000) (R / 2)
          (π + 12 * (1 / 1000)) (π + 16 * (1 / 1000)) ⊔
        ((∅, {(lowerSquare (1 / 4000000) R,
          Arrow.mk ((TensorCat.ribbonScalarDim k θ (U j))⁻¹ • (e j).inv))}) : Figure C)))
      (tubeBall Sg 1) ⊔ Out := fun j => by
    obtain ⟨h1, h2⟩ := ringMember_inside A Sg (e j) (TensorCat.ribbonScalarDim k θ (U j))
      (R := R) (δ := R) (w := R / 2) (top := π + 12 * (1 / 1000)) (bot := π + 16 * (1 / 1000))
      (s := 1 / 4000000) (by norm_num) (by norm_num) hR (by linarith) le_rfl
      ⟨by norm_num, by norm_num⟩ ⟨hR, by linarith⟩ (by linarith) (by linarith) (by linarith)
      (by linarith) (by nlinarith [pi_lt_four]) _ hin
    rw [hT j]
    refine Eq.trans ?_ (congrArg₂ (· ⊔ ·) h1 (h2.trans hout))
    refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) (Set.ext fun w => ⟨fun hz => ?_, ?_⟩)
    · by_cases h : z.1 ∈ tubeBall Sg 1
      exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩]
    · rintro (h | h) <;> exact h.1
    · rcases hz with (hz | hz) | hz
      · rcases hsides w hz with h | h
        exacts [Or.inl ⟨Or.inl (Or.inl hz), h⟩, Or.inr ⟨Or.inl (Or.inl hz), h⟩]
      · exact hz.elim
      · refine Or.inl ⟨Or.inr hz, fun q => ?_⟩
        rcases hz with ⟨-, σ, hσ, -⟩ | ⟨-, σ, hσ, -⟩ <;> rw [hσ q, newTube_mem_tubeBall_iff] <;>
          obtain ⟨⟨q1, q2⟩, -⟩ := (σ q).2 <;>
          rw [Complex.norm_real, norm_eq_abs, abs_le] <;> constructor <;>
          nlinarith [hR, hRl, q1, q2]
    · rintro (h | h) <;> exact h.1
  choose s hs δ hδ Γ hval hΓ using hmem
  have key : ∀ j, ∑ i, TensorCat.ribbonScalarDim k θ (U i) •
      ∑ α, G i j (b i j α) (b' i j α) = (TensorCat.ribbonScalarDim k θ (U j) / D) •
        fillingVector Z.map Z.unit
          (⟨Sg.manifold, T j, 0⟩ : DecoratedCobordism DecoratedSurface.empty Xd.surface) :=
      fun j => by
    rw [← sum_smul_vector_fieldFigures Z hθ hD hμΔ hA U bar e hU hall j (fun i => P i j)
      (fun i φ φ' => by simpa only [hbare] using hP i j φ φ') (fun i => b i j)
      (fun i α => b' i j α) (fun i => hb i j) Sg (ε := 1 / 1000) (l := 1 / 64000) (R := R)
      (s₀ := s₀) (w := R / 2) (by norm_num) le_rfl (by norm_num) (by norm_num) hR (by linarith)
      (by linarith) (by linarith) (fun s hs => ?_) hs₀1 hs₀ε Out hO₁ hO₂ 0 (T j)
      (by convert hMfig j using 5 <;> norm_num) (fun i α => Γ ⟨(i, j), α⟩)
      fun i α => ⟨_, hs ⟨(i, j), α⟩, _, hδ ⟨(i, j), α⟩, hΓ ⟨(i, j), α⟩⟩]
    · exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (Finset.sum_congr rfl fun α _ =>
        ((hG i j _ _ _).2 (hval ⟨(i, j), α⟩)).symm)
    · rw [hs₀]
      have : √(1 / 256000) < √(1 - s) := sqrt_lt_sqrt (by norm_num) (by linarith [hs.2])
      linarith
  rw [Finset.sum_comm]
  convert hcor using 1
  refine (Eq.trans ?_ hv.symm).trans (by rw [show (⟨M.toBordismB, M.graph, 0⟩ :
    DecoratedCobordism DecoratedSurface.empty Xd.surface) = M by rw [← hw]])
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (TensorCat.ribbonScalarDim k θ (U j) • ·) (key j)
  simp only [Finset.smul_sum, smul_smul] at h ⊢
  convert h using 1
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  · rw [sq, div_eq_mul_inv]
    congr 1
    ring

end DefectTQFT.FRS

end
