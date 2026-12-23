/-
The canonical loop of a framed diffeomorphism up to isotopy.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.EdgeCocycles

/-!
# Canonical loops

An isotopy of framed diffeomorphisms gives a family over the square whose two vertical sides are
degenerate at the marked vertex. So a multiplicative function on edges has one value on the
canonical loops of isotopic framed diffeomorphisms.

## Main results

* `BraidedDualizability.FFT.canonicalFamily`: the family whose time line is the canonical loop.
* `BraidedDualizability.FFT.IsEdgeCocycle.canonical_congr`: isotopic diffeomorphisms.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherBord.PBordFrGamma HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

/-- A value strictly between two bounds in each of two convex combined families is strictly
between the combined bounds. -/
theorem between_convex {c l₀ l₁ u₀ u₁ x₀ x₁ : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (h₀ : l₀ < x₀ ∧ x₀ < u₀) (h₁ : l₁ < x₁ ∧ x₁ < u₁) :
    (1 - c) * l₀ + c * l₁ < (1 - c) * x₀ + c * x₁ ∧
      (1 - c) * x₀ + c * x₁ < (1 - c) * u₀ + c * u₁ := by
  rcases hc₁.eq_or_lt with rfl | hc
  · simpa using h₁
  · constructor
    · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 h₀.1), mul_nonneg hc₀ (sub_pos.2 h₁.1).le]
    · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 h₀.2), mul_nonneg hc₀ (sub_pos.2 h₁.2).le]

/-- Clamping the reversed time is reversing the clamped time. -/
theorem projIcc_one_sub (t : ℝ) :
    projIcc (0 : ℝ) 1 zero_le_one (1 - t) = unitInterval.symm (projIcc 0 1 zero_le_one t) := by
  refine Subtype.ext ?_
  simp only [coe_projIcc, unitInterval.coe_symm_eq]
  rcases le_total t 0 with h | h
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_right (by linarith),
      max_eq_left h, sub_zero]
  rcases le_total t 1 with h' | h'
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h', max_eq_right h]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h',
      max_eq_right zero_le_one, sub_self]

variable {n r : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
  (hp : PBordFrGamma.IsClosedFramedManifold p M F) (h : PBordFrGamma.IsMarking p M F j)

/-- The family over the plane of the isotopies from the marking to its composites with a family
of framed diffeomorphisms: the first coordinate is the time, the second the index of the
family. -/
def isotopyFamily (Φ : ℝ → Manifold.FramedDiffeo hF)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞
      fun q : ℝ × M => (Φ q.1).toHomeomorph q.2)
    (hc : Continuous fun q : ℝ × unitInterval × M => (Φ q.1).homotopy q.2) :
    PlanarFamily n (r + (r + n)) (fun i => (K i).len) M where
  map q := isotopy j (Φ q.1.2) q.1.1 q.2
  smooth := by
    have h₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n))
        𝓘(ℝ, ℝ × (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)))) ∞
        fun q : (ℝ × ℝ) × M =>
          (Real.smoothTransition q.1.1, (j q.2, j ((Φ q.1.2).toHomeomorph q.2))) :=
      ((Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff.comp
        contMDiff_fst).prodMk_space ((h.1.comp contMDiff_snd).prodMk_space
          (h.1.comp (hs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))))
    have h₂ := (contDiff_mix r n).comp_contMDiff h₁
    simp only [Function.comp_def] at h₂
    unfold isotopy
    exact h₂
  injective q := injective_isotopy (Φ q.2) h.2.1 q.1
  immersive q := injective_mfderiv_isotopy (Φ q.2) h.1 h.2.2.1 q.1
  bounded := by
    have hcont : Continuous fun q : unitInterval × M × M =>
        (mix r n (q.1 : ℝ) (j q.2.1, j q.2.2)).1 :=
      ((contDiff_mix r n).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((h.1.continuous.comp continuous_snd.fst).prodMk
          (h.1.continuous.comp continuous_snd.snd)))).fst
    exact (isCompact_range hcont).isBounded.subset (range_subset_iff.2 fun q =>
      ⟨(⟨_, Real.smoothTransition.nonneg q.1.1, Real.smoothTransition.le_one q.1.1⟩, q.2,
        (Φ q.1.2).toHomeomorph q.2), rfl⟩)
  matrix := ⟨fun q => (Φ q.1.2).homotopy (projIcc 0 1 zero_le_one (1 - q.1.1), q.2),
    hc.comp (continuous_fst.snd.prodMk ((continuous_projIcc.comp
      (continuous_const.sub continuous_fst.fst)).prodMk continuous_snd))⟩
  level := hp.1
  lo i b _ := (p.1.1 i).a b (ExtSimplex.vertex 0)
  hi i b _ := (p.1.1 i).b b (ExtSimplex.vertex 0)
  smooth_lo _ _ := contDiff_const
  smooth_hi _ _ := contDiff_const
  lt i b _ := (p.1.1 i).lt b _
  lo_mono i b b' hb _ := (p.1.1 i).a_mono b b' hb _
  hi_mono i b b' hb _ := (p.1.1 i).b_mono b b' hb _
  between q x i := by
    have e := between_convex (Real.smoothTransition.nonneg q.1) (Real.smoothTransition.le_one q.1)
      (IsMarking.between h hp x i) (IsMarking.between h hp ((Φ q.2).toHomeomorph x) i)
    simp only [isotopy, mix_snd]
    constructor
    · linarith [e.1]
    · linarith [e.2]

/-- The family whose time line is the canonical loop of a framed diffeomorphism. -/
def canonicalFamily (φ : Manifold.FramedDiffeo hF) :
    PlanarFamily n (r + (r + n)) (fun i => (K i).len) M :=
  isotopyFamily hp h (fun _ => φ) (φ.smooth.comp contMDiff_snd)
    (φ.homotopy.continuous.comp continuous_snd)

/-- The canonical loop of a framed diffeomorphism. -/
def canonicalLoop (φ : Manifold.FramedDiffeo hF) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ :=
  (canonicalFamily hp h φ).simplex hF timeLine

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The isotopy starts at the marking. -/
theorem extendZeroProd_isotopy_zero (φ : Manifold.FramedDiffeo hF) (x : M) :
    extendZeroProd (r + (r + n)) n (isotopy j φ 0 x) = extendZeroProd r n (j x) := by
  rw [isotopy, Real.smoothTransition.zero, (mix_zero_one r n _ _).1]
  exact extendZeroProd_padProd (Nat.le_add_right _ _) n _

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The isotopy ends at the marking after the diffeomorphism. -/
theorem extendZeroProd_isotopy_one (φ : Manifold.FramedDiffeo hF) (x : M) :
    extendZeroProd (r + (r + n)) n (isotopy j φ 1 x) =
      extendZeroProd r n (j (φ.toHomeomorph x)) := by
  rw [isotopy, Real.smoothTransition.one, (mix_zero_one r n _ _).2]
  exact extendZeroProd_padProd (Nat.le_add_right _ _) n _

/-- At the times `0` and `1` the family of isotopies is the marked vertex. -/
theorem isVertexAt_isotopyFamily (Φ : ℝ → Manifold.FramedDiffeo hF)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞
      fun q : ℝ × M => (Φ q.1).toHomeomorph q.2)
    (hc : Continuous fun q : ℝ × unitInterval × M => (Φ q.1).homotopy q.2) (t s : ℝ)
    (ht : t = 0 ∨ t = 1) :
    (isotopyFamily hp h Φ hs hc).IsVertexAt F p j (t, s) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rcases ht with rfl | rfl
  · refine ⟨id, surjective_id, mdifferentiable_id, fun x => extendZeroProd_isotopy_zero _ x,
      fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) id x (F x (((Φ s).homotopy
      (projIcc 0 1 zero_le_one (1 - 0), x)).val v)) = F x v
    rw [sub_zero, projIcc_right, mfderiv_id]
    exact congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ =>
      F x (u.val v)) ((Φ s).homotopy_one x)
  · refine ⟨(Φ s).toHomeomorph, (Φ s).toHomeomorph.surjective,
      (Φ s).smooth.mdifferentiable (by simp), fun x => extendZeroProd_isotopy_one _ x,
      fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) (Φ s).toHomeomorph x (F x (((Φ s).homotopy
      (projIcc 0 1 zero_le_one (1 - 1), x)).val v)) = _
    rw [sub_self, projIcc_left]
    exact (Φ s).homotopy_zero x v

variable {hp h}

/-- A multiplicative function has one value on the canonical loops of isotopic framed
diffeomorphisms. -/
theorem IsEdgeCocycle.canonical_congr {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ)
    {φ φ' : Manifold.FramedDiffeo hF} (hiso : Manifold.FramedDiffeo.Isotopic φ φ') :
    μ (canonicalLoop hp h φ) = μ (canonicalLoop hp h φ') := by
  obtain ⟨Φ, hs, hc, rfl, rfl⟩ := hiso
  have hsum : ∀ s : ExtSimplex 1, s.1 0 + s.1 1 = 1 := fun s => by
    simpa [Fin.sum_univ_two] using s.2
  have e₀ : canonicalLoop hp h (Φ 0) = (isotopyFamily hp h Φ hs hc).simplex hF timeLine :=
    PlanarFamily.simplex_congr hF (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl
  have e₁ : canonicalLoop hp h (Φ 1) = (isotopyFamily hp h Φ hs hc).simplex hF topLine := by
    refine PlanarFamily.simplex_congr hF (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun s x => ?_) fun s x => ?_
    · change extendZeroProd _ n (isotopy j (Φ 1) (s.1 1) x) =
        extendZeroProd _ n (isotopy j (Φ (s.1 0 + s.1 1)) (s.1 1) x)
      rw [hsum]
    · change (Φ 1).homotopy (projIcc 0 1 zero_le_one (1 - s.1 1), x) =
        (Φ (s.1 0 + s.1 1)).homotopy (projIcc 0 1 zero_le_one (1 - s.1 1), x)
      rw [hsum]
  rw [e₀, e₁]
  exact hμ.square hp h hF _ (isVertexAt_isotopyFamily hp h Φ hs hc)

end BraidedDualizability.FFT
