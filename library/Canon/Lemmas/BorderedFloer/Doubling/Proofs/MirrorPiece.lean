/-
The splitting of a manifold with the reversed orientation by the mirror image of a diagram.
-/
import Canon.Lemmas.BorderedFloer.Doubling.Mirror
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedSplitting
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Reversed

/-!
# The mirror image of a splitting

With the orientation reversed a represented manifold is split by the mirror image of its diagram,
along the same surface into the same bodies.

## Main results

* `BorderedFloer.Gluing.IsCutPiece.mirror`.
-/

open scoped Manifold ContDiff Real
open Set Metric Function Module Published3 Published3.ConjugateSurface
  BorderedFloer.PointedMatchedCircle

noncomputable section

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {e : H.Surface → Y} {Hα Hβ : Set Y} {t : ℝ → ℝ}

omit [T2Space Y] in
/-- The mirror image of the surface is cooriented for the reversed orientation. -/
theorem isCooriented_mirror (h : H.IsCooriented o e Hβ)
    (he : ∀ x ≠ H.puncture, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) e x) :
    H.mirror.IsCooriented (-o) (e ∘ (of H.Surface).symm) Hβ := by
  intro (x : ConjugateSurface H.Surface) hx
  obtain ⟨γ, b, hγ0, hγ, hγd, h2, h0, h1, hb⟩ := h ((of H.Surface).symm x) hx
  have hd : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (e ∘ (of H.Surface).symm) x =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e ((of H.Surface).symm x)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    ((he _ hx).hasMFDerivAt.comp x (hasMFDerivAt_of_symm x)).mfderiv
  have hd1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (e ∘ (of H.Surface).symm) x (1 : ℂ) :
      EuclideanSpace ℝ (Fin 3)) = b (Fin.cast finrank_euclideanSpace_fin.symm 0) :=
    (DFunLike.congr_fun hd (1 : ℂ)).trans <| (congrArg _ (map_one (starRingEnd ℂ))).trans h0.symm
  have hdI : (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (e ∘ (of H.Surface).symm) x Complex.I :
      EuclideanSpace ℝ (Fin 3)) = -b (Fin.cast finrank_euclideanSpace_fin.symm 1) :=
    (DFunLike.congr_fun hd Complex.I).trans <| (congrArg _ Complex.conj_I).trans <|
      (map_neg _ _).trans (congrArg Neg.neg h1.symm)
  set w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝˣ :=
    update 1 (Fin.cast finrank_euclideanSpace_fin.symm 1) (-1) with hw
  have hu : ∀ i : Fin 3, i ≠ 1 → b.unitsSMul w (i.cast finrank_euclideanSpace_fin.symm) =
      b (i.cast finrank_euclideanSpace_fin.symm) := fun i hi => by
    rw [Basis.unitsSMul_apply, hw, update_of_ne fun h => hi (Fin.cast_injective _ h), Pi.one_apply,
      one_smul]
  refine ⟨γ, b.unitsSMul w, hγ0, hγ, hγd, (hu 2 (by decide)).trans h2,
    (hu 0 (by decide)).trans hd1.symm, Eq.trans ?_ hdI.symm, ?_⟩
  · refine (Basis.unitsSMul_apply _).trans ?_
    rw [hw, update_self, Units.neg_smul, one_smul]
  · rw [Basis.orientation_neg_single, hb]
    rfl

/-- The turn of the mirror image: the turn backwards. -/
theorem isTurn_mirror (h : AnalyticBorderedDiagram.IsTurn H.angle t) :
    AnalyticBorderedDiagram.IsTurn H.mirror.angle fun s => -t (1 - s) - 2 * π := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨((h.1.comp (by fun_prop) hI).neg).sub continuousOn_const, fun s hs s' hs' hss => ?_,
    ?_, ?_, fun q => ?_⟩
  · have := h.2.1 (hI s' hs') (hI s hs) (by linarith)
    show -t (1 - s') - 2 * π < -t (1 - s) - 2 * π
    linarith
  · simp [h.2.2.2.1]
  · simp [h.2.2.1]
  · have hq := turn_middle h q.rev
    rw [middle_rev] at hq
    show -t (1 - _) - 2 * π = -H.angle q.rev - 2 * π
    rw [← hq, middle]
    push_cast
    rfl

omit [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] in
/-- A part of the reversed surface under the parametrisation by conjugation. -/
theorem image_conj_symm {c : Z.Surface ≃ₜ Z.reverse.Surface} (hc : ⇑c = Surface.conj Z)
    (P : Set Z.Surface) : (φ ∘ c.symm) '' (Surface.conj Z '' P) = φ '' P := by
  rw [image_comp, ← hc]
  exact congrArg (φ '' ·) (c.toEquiv.symm_image_image P)

/-- **The mirror image of a splitting** splits the manifold with the reversed orientation. -/
theorem IsPiece.mirror (h : IsPiece H o φ e Hα Hβ t) {c : Z.Surface ≃ₜ Z.reverse.Surface}
    (hc : ⇑c = Surface.conj Z) : IsPiece H.mirror (-o) (φ ∘ c.symm) (e ∘ (of H.Surface).symm)
      Hα Hβ fun s => -t (1 - s) - 2 * π where
  bordered := FurtherProofs.BorderedNice.isBorderedManifold_neg h.bordered hc
  regular (x : ConjugateSurface H.Surface) hx := by
    obtain ⟨h1, h2, h3⟩ := h.regular ((of H.Surface).symm x) hx
    have hd : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (e ∘ (of H.Surface).symm) x =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e ((of H.Surface).symm x)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      ((h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (hasMFDerivAt_of_symm x)).mfderiv
    refine ⟨h1, h2.comp x contMDiff_of_symm.contMDiffAt, ?_⟩
    refine (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Injective L) hd).mpr ?_
    exact h3.comp Complex.conjCLE.injective
  isEmbedding := h.isEmbedding.comp ((of H.Surface).symm.subtype fun _ => Iff.rfl).isEmbedding
  isTurn := isTurn_mirror h.isTurn
  continuousOn_end := by
    refine (h.continuousOn_end.comp (f := fun v : ℝ × ℝ => (1 - v.1, v.2)) (by fun_prop)
      fun v hv => ⟨⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩, hv.2⟩).congr fun v hv => ?_
    refine if_congr Iff.rfl (congrArg φ (c.symm_apply_eq.2 ?_)) ?_
    · rw [hc, conj_markedCircle, sub_sub_cancel]
    · refine congrArg (fun z => e (H.endChart.symm z)) ?_
      show starRingEnd ℂ (v.2 * Complex.exp ((-t (1 - v.1) - 2 * π : ℝ) * Complex.I)) =
        v.2 * Complex.exp (t (1 - v.1) * Complex.I)
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      simp [Complex.exp_neg]
  union_eq := h.union_eq
  inter_eq := by
    rw [h.inter_eq]
    refine congrArg₂ _ rfl ?_
    rw [show (range fun t => φ (Surface.markedCircle Z t)) =
      φ '' range (Surface.markedCircle Z) from range_comp φ _, ← image_conj_symm hc,
      image_conj_markedCircle, ← range_comp]
    rfl
  fst_boundary := by
    rw [c.symm.surjective.range_comp, h.fst_boundary, ← image_conj_symm hc]
    exact congrArg _ (image_conj_polar (Z := Z) (Icc (1 / 2) 1))
  snd_boundary := by
    rw [c.symm.surjective.range_comp, h.snd_boundary, ← image_conj_symm hc]
    exact congrArg _ (image_conj_polar (Z := Z) (Icc 0 (1 / 2)))
  isCompact_fst := h.isCompact_fst
  isCompact_snd := h.isCompact_snd
  cooriented := isCooriented_mirror h.cooriented fun x hx =>
    (h.regular x hx).2.1.mdifferentiableAt (by simp)

/-- **The mirror image of a cut splitting**, with the discs carried by conjugation. -/
theorem IsCutPiece.mirror {κ μ : E2 → Z.Surface} {ed : Fin (2 * k) × Bool → ℝ → E2}
    (h : IsCutPiece H o φ κ μ ed e Hα Hβ t) {c : Z.Surface ≃ₜ Z.reverse.Surface}
    (hc : ⇑c = Surface.conj Z) :
    IsCutPiece H.mirror (-o) (φ ∘ c.symm) (Surface.conj Z ∘ κ) (Surface.conj Z ∘ μ) ed
      (e ∘ (of H.Surface).symm) Hα Hβ fun s => -t (1 - s) - 2 * π := by
  have hφ : ∀ ν : E2 → Z.Surface, (φ ∘ c.symm) ∘ (Surface.conj Z ∘ ν) = φ ∘ ν := fun ν => by
    funext x
    simp [← hc]
  have hO : (φ ∘ c.symm) '' Surface.markedComplement Z.reverse = φ '' Surface.markedComplement Z :=
    (congrArg _ (image_conj_polar (Z := Z) (Icc (1 / 2) 1)).symm).trans (image_conj_symm hc _)
  have hD : (φ ∘ c.symm) '' Surface.markedDisc Z.reverse = φ '' Surface.markedDisc Z :=
    (congrArg _ (image_conj_polar (Z := Z) (Icc 0 (1 / 2))).symm).trans (image_conj_symm hc _)
  have hα : alphaCurve H.mirror (e ∘ (of H.Surface).symm) (φ ∘ c.symm) = alphaCurve H e φ := by
    funext i
    rcases i with i | i
    · rfl
    · exact congrArg (e '' (range (H.arc i) \ {H.puncture}) ∪ ·)
        ((congrArg _ (image_conj_handleCore i).symm).trans (image_conj_symm hc _))
  refine ⟨h.isPiece.mirror hc, ?_, ?_⟩
  · rw [hO, hα, hφ]
    exact h.fst_cut
  · rw [hD, hφ]
    exact h.snd_cut

end BorderedFloer.Gluing
