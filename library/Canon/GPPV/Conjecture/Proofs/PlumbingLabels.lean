import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.LinkingFormFacts
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Presentation

/-!
# The labels of a plumbed manifold and its first homology

The linking matrix `B` of a plumbing tree presents the first homology of the plumbed manifold, with
the linking form `-xᵀ B⁻¹ y`.  If its order is odd, then every class of the homology is the class of
a label, and two labels are equivalent if and only if their classes are equal.  So a bijection of a
set with the homology numbers the labels up to equivalence.

## Main results

* `Plumbing.Graph.exists_presentation_linkingForm`: the homology and its linking form.
* `Plumbing.Graph.exists_labels_of_odd_det`: the labels of a bijection with the homology.
-/

open Matrix Metric
open ConjectureProofs.GPPV (H1)
open scoped Manifold ContDiff

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s}

section Labels

variable {G : Type*} [AddCommGroup G] {μ : (Fin s → ℤ) →+ G}

/-- If the determinant is odd, two labels are equivalent if and only if they have the same class. -/
theorem sameSpinCLabel_iff_of_odd_det (hdet : Odd Γ.linkingMatrix.det)
    (hker : ∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x) {x y : Fin s → ℤ}
    (hx : Γ.IsSpinCLabel x) (hy : Γ.IsSpinCLabel y) : Γ.SameSpinCLabel x y ↔ μ x = μ y := by
  refine ⟨fun ⟨n, hn⟩ => (sub_eq_zero.1 ?_).symm, fun h => ?_⟩
  · rw [← map_sub, hn, map_nsmul, (hker _).2 ⟨n, rfl⟩, smul_zero]
  obtain ⟨n, hn⟩ := (hker (y - x)).1 (by rw [map_sub, h, sub_self])
  have h2 : ∀ v, (2 : ℤ) ∣ n v := fun v => by
    refine (Int.isCoprime_two_left.2 hdet).dvd_of_dvd_mul_left ?_
    have h1 : Γ.linkingMatrix.det * n v = (Γ.linkingMatrix.adjugate *ᵥ (y - x)) v := by
      rw [← hn, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      rfl
    rw [h1]
    show (2 : ℤ) ∣ ∑ w, Γ.linkingMatrix.adjugate v w * (y - x) w
    exact Finset.dvd_sum fun w _ =>
      (Int.modEq_iff_dvd.1 ((hx w).trans (hy w).symm)).mul_left _
  choose m hm using h2
  refine ⟨m, ?_⟩
  rw [← hn, ← mulVec_smul]
  exact congrArg _ (funext fun v => by simp [hm])

/-- If the determinant is odd, every class is the class of a label. -/
theorem exists_isSpinCLabel_of_odd_det (hdet : Odd Γ.linkingMatrix.det)
    (hμ : Function.Surjective μ) (hker : ∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x) (h : G) :
    ∃ x, Γ.IsSpinCLabel x ∧ μ x = h := by
  obtain ⟨y, rfl⟩ := hμ h
  let d : Fin s → ℤ := fun v => Γ.degree v - y v
  have hd : Γ.linkingMatrix *ᵥ (Γ.linkingMatrix.adjugate *ᵥ d) = Γ.linkingMatrix.det • d := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  refine ⟨y + Γ.linkingMatrix.det • d, fun v => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hdet
    refine Int.modEq_iff_dvd.2 ⟨-(k * d v), ?_⟩
    simp only [hk, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [map_add, (hker _).2 ⟨_, hd⟩, add_zero]

/-- **The labels of a bijection with the homology.**  If the determinant is odd, every element of
`E` has a label with the class that the bijection gives it, and every label is equivalent to exactly
one of these. -/
theorem exists_labels_of_odd_det (hdet : Odd Γ.linkingMatrix.det) (hμ : Function.Surjective μ)
    (hker : ∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x) {E : Type*} (ι : E ≃ G) :
    ∃ b : E → Fin s → ℤ, (∀ e, Γ.IsSpinCLabel (b e)) ∧ (∀ e, μ (b e) = ι e) ∧
      ∀ x, Γ.IsSpinCLabel x → ∃! e, Γ.SameSpinCLabel (b e) x := by
  choose b hb hμb using fun e => exists_isSpinCLabel_of_odd_det hdet hμ hker (ι e)
  refine ⟨b, hb, hμb, fun x hx => ⟨ι.symm (μ x), ?_, fun e he => ?_⟩⟩
  · exact (sameSpinCLabel_iff_of_odd_det hdet hker (hb _) hx).2 (by rw [hμb, ι.apply_symm_apply])
  · rw [← (sameSpinCLabel_iff_of_odd_det hdet hker (hb e) hx).1 he, hμb, ι.symm_apply_apply]

end Labels

/-- The values `xᵀ B⁻¹ y` from the adjugate. -/
theorem dotProduct_inv_mulVec_cast (B : Matrix (Fin s) (Fin s) ℤ) (x y : Fin s → ℤ) :
    (-(x ⬝ᵥ (B.adjugate *ᵥ y) : ℤ) / B.det : ℚ) =
      -((fun v => (x v : ℚ)) ⬝ᵥ ((B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun v => (y v : ℚ))) := by
  have hd : (B.map (Int.cast : ℤ → ℚ)).det = B.det := ((Int.castRingHom ℚ).map_det B).symm
  have ha : (B.map (Int.cast : ℤ → ℚ)).adjugate = B.adjugate.map (Int.cast : ℤ → ℚ) :=
    ((Int.castRingHom ℚ).map_adjugate B).symm
  rw [inv_def, hd, ha, smul_mulVec, dotProduct_smul, Ring.inverse_eq_inv', smul_eq_mul, neg_div,
    div_eq_inv_mul]
  simp [dotProduct, mulVec]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

omit [T2Space M] in
/-- A plumbed manifold is the result of surgery on the framed link of the tree. -/
theorem IsPlumbingPresentation.isSurgery (h : Γ.IsPlumbingPresentation T o φ) :
    Kirby.IsSurgery ⟨L, Γ.weight⟩ M o := by
  obtain ⟨hf, ⟨e, he⟩, hg, ho⟩ := h.2.2.isSurgeryExterior h.1.2
  exact ⟨inferInstance, T, hf, e, φ, he, hg, ho⟩

/-- **The first homology of a plumbed rational homology sphere and its linking form.**  The linking
matrix `B` is invertible and presents the homology, and the classes of `x` and `y` have the linking
`-xᵀ B⁻¹ y`. -/
theorem exists_presentation_linkingForm [CompactSpace M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (h : Γ.IsPlumbingPresentation T o φ) :
    ∃ μ : (Fin s → ℤ) →+ H1 M, Function.Surjective μ ∧
      (∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x) ∧
      ∀ lk : H1 M → H1 M → ℚ,
        (∀ y z x, Manifold.IsLinkingValue o y z x ↔ x = (lk y z : AddCircle (1 : ℚ))) →
        ∀ x y : Fin s → ℤ, (lk (μ x) (μ y) : AddCircle (1 : ℚ)) =
          ((-((fun v => (x v : ℚ)) ⬝ᵥ ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
            fun v => (y v : ℚ))) : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨μ, hμ, hker, hdet, hlk⟩ :=
    ConjectureProofs.GPPV.exists_presentation_lk hM h.isSurgery
  have hB : L.linkingMatrix Γ.weight = Γ.linkingMatrix := h.2.1
  change (L.linkingMatrix Γ.weight).det ≠ 0 at hdet
  simp only [hB] at hker hdet hlk
  refine ⟨μ, hμ, hker, fun lk h' x y => ?_⟩
  rw [hlk lk h' x y (Γ.linkingMatrix.adjugate *ᵥ y) _ hdet
    (by rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]), dotProduct_inv_mulVec_cast]

end Plumbing.Graph
