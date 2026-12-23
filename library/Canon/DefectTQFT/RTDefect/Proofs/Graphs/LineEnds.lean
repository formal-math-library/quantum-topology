/-
Framed segments of the lines over the marks of a wall model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureEnds
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Canon.Lemmas.FieldTheoryResults.RTDefect.EmbeddedPieces

/-!
# Segments of the lines over the marks

The line over the mark of a circle, run through affinely between two depths, is an immersed curve
with a smooth framing along the fibres.  Marked points of the middle of a bicollar which continue
such lines are recorded by their depths and speeds.

## Main definitions

* `FieldTheoryResults.RTDefect.IsLineEnd`: a marked point of a bicollar at which a line goes on.

## Main results

* `FieldTheoryResults.RTDefect.contMDiffOn_endLine_affine`, `FieldTheoryResults.RTDefect.contMDiffOn_endFrame_affine`,
  `FieldTheoryResults.RTDefect.linearIndependent_endLine`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  (P : CircleModel θ S) (P' : CircleModel θ S') (V : BordismB S.surface S'.surface)

/-- The bicollar `β` takes the marked point `p` of its middle along the line over the mark of the
circle `b` from the depth `d` at the speed `κ`, and its vector to positive multiples of the framing
of that line. -/
structure IsLineEnd {L : BordismB.ClosedOrientedManifold 2} (β : ℝ × L.carrier → V.carrier)
    (δ : ℝ) (p : MarkedPoint C L) (b : Fin P.count ⊕ Fin P'.count) (d κ : ℝ) : Prop where
  line : ∀ u ∈ Icc 0 δ, β (u, p.pt) = endLine P P' V b (d + κ * u)
  frame : ∃ r > (0 : ℝ), ∃ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 δ,
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => β (u, y)) p.pt p.vec : EuclideanSpace ℝ (Fin (2 + 1))) =
      (r * (1 + l * u)) • endFrame P P' V b (d + κ * u)

/-- The collar over the circle `b` as a map of the depth and the annulus. -/
def endMap (b : Fin P.count ⊕ Fin P'.count) (p : EuclideanHalfSpace 1 × (Circle × ℝ)) :
    V.carrier :=
  endCollar P P' V b p.1 p.2

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The collar over a circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endMap (b : Fin P.count ⊕ Fin P'.count) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (𝓡∂ (2 + 1)) ∞ (endMap P P' V b) := by
  rcases b with i | i
  · exact fun p => (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph _)
      (P.isLocalDiffeomorph i p.2)).comp _ _ (V.isLocalDiffeomorph_inCollar _)
  · exact fun p => (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph _)
      (P'.isLocalDiffeomorph i p.2)).comp _ _ (V.isLocalDiffeomorph_outCollar _)

/-- An affine path in the half-line is smooth. -/
theorem contMDiffOn_halfLineMk_affine {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun s => halfLineMk (d₀ + s * (d₁ - d₀))) (Icc 0 1) := by
  rw [contMDiffOn_iff_halfLineCoord_comp]
  refine (show ContDiff ℝ ∞ fun s : ℝ => d₀ + s * (d₁ - d₀) by fun_prop).contMDiff.contMDiffOn.congr
    fun s hs => halfLineCoord_mk_of_nonneg ?_
  nlinarith [mul_nonneg hs.1 h₁, mul_nonneg (sub_nonneg.2 hs.2) h₀]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A segment of a line is smooth. -/
theorem contMDiffOn_endLine_affine (b : Fin P.count ⊕ Fin P'.count) {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀)
    (h₁ : 0 ≤ d₁) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞
      (fun s => endLine P P' V b (d₀ + s * (d₁ - d₀))) (Icc 0 1) :=
  (isLocalDiffeomorph_endMap P P' V b).contMDiff.comp_contMDiffOn
    ((contMDiffOn_halfLineMk_affine h₀ h₁).prodMk contMDiffOn_const)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A smooth multiple of the framing along a segment is smooth. -/
theorem contMDiffOn_endFrame_affine (b : Fin P.count ⊕ Fin P'.count) {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀)
    (h₁ : 0 ≤ d₁) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨endLine P P' V b (d₀ + s * (d₁ - d₀)),
        (φ s • endFrame P P' V b (d₀ + s * (d₁ - d₀)) : EuclideanSpace ℝ (Fin (2 + 1)))⟩ :
          TangentBundle (𝓡∂ (2 + 1)) V.carrier)) (Icc 0 1) := by
  intro s hs
  have h := contMDiffWithinAt_vector_collar (c := endMap P P' V b)
    (isLocalDiffeomorph_endMap P P' V b).contMDiff (contMDiffOn_halfLineMk_affine h₀ h₁ s hs)
    ((1 : Circle), (0 : ℝ)) ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))
  have hzero := (Bundle.contMDiff_zeroSection (F := EuclideanSpace ℝ (Fin (2 + 1)))
    (IB := 𝓡∂ (2 + 1)) ℝ
    (TangentSpace (𝓡∂ (2 + 1)) : V.carrier → Type _) (n := ∞)).contMDiffAt.comp_contMDiffWithinAt s
      (contMDiffOn_endLine_affine P P' V b h₀ h₁ s hs)
  refine (contMDiffWithinAt_vector_smul_add hs (hφ.contMDiff.contMDiffAt.contMDiffWithinAt) h
    (w := fun _ => 0) hzero).congr (fun t _ => ?_) ?_ <;>
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    simp only [add_zero]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The velocity and the framing of a segment are independent. -/
theorem linearIndependent_endLine (b : Fin P.count ⊕ Fin P'.count) {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀)
    (h₁ : 0 ≤ d₁) (hne : d₀ ≠ d₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {f : ℝ} (hf : f ≠ 0) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => endLine P P' V b (d₀ + t * (d₁ - d₀))) (Icc 0 1) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))),
      f • endFrame P P' V b (d₀ + s * (d₁ - d₀))] := by
  set c : ℝ → EuclideanHalfSpace 1 := fun t => halfLineMk (d₀ + t * (d₁ - d₀))
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)
  have hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) c (Icc 0 1) s :=
    (contMDiffOn_halfLineMk_affine h₀ h₁ s hs).mdifferentiableWithinAt (by simp)
  have hΦ := isLocalDiffeomorph_endMap P P' V b
  set p : EuclideanHalfSpace 1 × (Circle × ℝ) := (c s, ((1 : Circle), (0 : ℝ)))
  let L : EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (𝓡∂ (2 + 1)) (endMap P P' V b) p
  let w : EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) c (Icc 0 1) s (1 : ℝ)
  have hw : w ≠ 0 := fun h => by
    have hev : halfLineCoord ∘ c =ᶠ[𝓝[Icc 0 1] s] fun t => d₀ + t * (d₁ - d₀) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact halfLineCoord_mk_of_nonneg
        (by nlinarith [mul_nonneg ht.1 h₁, mul_nonneg (sub_nonneg.2 ht.2) h₀])
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (halfLineCoord ∘ c) (Icc 0 1) s (1 : ℝ) =
        (show EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ from
          mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (c s)) w :=
      congrArg (fun T => T (1 : ℝ)) (mfderiv_comp_mfderivWithin s
        (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hc hu)
    rw [hev.mfderivWithin_eq (hev.eq_of_nhdsWithin hs), h, map_zero,
      mfderivWithin_eq_fderivWithin] at h1
    have hd : HasDerivAt (fun t : ℝ => d₀ + t * (d₁ - d₀)) (d₁ - d₀) s := by
      simpa using ((hasDerivAt_id s).mul_const (d₁ - d₀)).const_add d₀
    erw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)] at h1
    erw [ContinuousLinearMap.toSpanSingleton_apply] at h1
    exact sub_ne_zero.2 hne.symm ((one_smul ℝ (d₁ - d₀)).symm.trans h1)
  have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun t => endLine P P' V b (d₀ + t * (d₁ - d₀))) (Icc 0 1) s (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) = L (w, 0) := by
    refine (congrArg (fun T => T (1 : ℝ)) (mfderiv_comp_mfderivWithin s
      (g := endMap P P' V b) (f := fun t => (c t, ((1 : Circle), (0 : ℝ))))
      (hΦ.contMDiff.mdifferentiableAt (by simp)) (hc.prodMk mdifferentiableWithinAt_const)
      hu)).trans ?_
    rw [mfderivWithin_prodMk hc mdifferentiableWithinAt_const hu, mfderivWithin_const]
    rfl
  have hfr : endFrame P P' V b (d₀ + s * (d₁ - d₀)) =
      L (0, ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) :=
    ((mfderiv_prod_eq_add_apply (p := p)
      (v := ((0, ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) × ℝ)))
      (hΦ.contMDiff.mdifferentiableAt (by simp))).trans
        ((congrArg (· + _) (map_zero _)).trans (zero_add _))).symm
  rw [hvel, hfr]
  refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin (2 + 1)))).2
    fun x y hxy => ?_
  rw [smul_smul, ← map_smul, ← map_smul, ← map_add, ← map_zero L] at hxy
  have h2 := ((hΦ p).mfderivToContinuousLinearEquiv (by simp)).injective hxy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one]
    at h2
  exact ⟨(smul_eq_zero.1 (congrArg Prod.fst h2)).resolve_right hw,
    (mul_eq_zero.1 (congrArg (fun q => q.2.2) h2)).resolve_right hf⟩

end FieldTheoryResults.RTDefect

end
