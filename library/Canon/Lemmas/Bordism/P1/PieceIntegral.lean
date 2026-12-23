/-
Integrals over a gluing along a piece of the boundary.
-/
import Canon.Bordism.SignatureGluing.Piece
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Pontryagin.DataLocality

/-!
# Integrals over a piece gluing

The integral of a form over the gluing of two bounding manifolds along a piece of their boundaries
is the sum of the integrals over the two manifolds, when the form vanishes near their boundaries.

## Main results

* `Manifold.integral_piecewise_image_eq`: the part of a form over an embedded open set.
* `BordismB.IsPieceGluing.integral_eq_add`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A smooth form is nonzero on an open set. -/
theorem IsSmoothForm.isOpen_ne_zero {η : (x : N) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm I η) : IsOpen {x | η x ≠ 0} := isOpen_iff_mem_nhds.2 fun x hx => by
  have h1 : Tendsto (extChartAt I x) (𝓝 x) (𝓝[range I] (extChartAt I x x)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt x, Eventually.of_forall fun y => by
      simp [extChartAt]⟩
  have h2 := (hη.contDiffWithinAt x).continuousWithinAt
  rw [ContinuousWithinAt, formInChart_extChartAt_self] at h2
  filter_upwards [h1.eventually (h2.eventually_ne hx), extChartAt_source_mem_nhds (I := I) x]
    with y hy hys h0
  refine hy ?_
  ext v
  rw [formInChart_apply, (extChartAt I x).left_inv hys, h0]
  rfl

omit [IsManifold I ∞ N] [IsManifold I₂ ∞ M] in
/-- A form vanishes at the image of a point under a local diffeomorphism if its pull-back vanishes
at the point. -/
theorem eq_zero_of_pullback_apply_eq_zero {f : N → M} {x : N}
    (hf : IsLocalDiffeomorphAt I I₂ ∞ f x) {η : (y : M) → TangentSpace I₂ y [⋀^Fin k]→L[ℝ] V}
    (h : pullback I I₂ f η x = 0) : η (f x) = 0 := by
  ext v
  obtain ⟨u, rfl⟩ : ∃ u : Fin k → TangentSpace I x, (fun i => mfderiv I I₂ f x (u i)) = v :=
    ⟨fun i => ((isInvertible_mfderiv hf).bijective.2 (v i)).choose,
      funext fun i => ((isInvertible_mfderiv hf).bijective.2 (v i)).choose_spec⟩
  exact DFunLike.congr_fun h u

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E₂] [BorelSpace E₂] [T2Space N] [CompactSpace N] [T2Space M] [CompactSpace M]

open scoped Classical in
/-- **The part of a form over an embedded open set** `U`, when its pull-back vanishes off a compact
subset `K` of `U`: cut off outside the image of `K` the form is smooth, with the integral of the
pull-back. -/
theorem integral_piecewise_image_eq (o : Orientation I N) (o₂ : Orientation I₂ M) {f : N → M}
    {U K : Set N} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hint : ∀ x ∈ U, I.IsInteriorPoint x) (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I I₂ ∞ f x)
    (hinj : InjOn f U) (ho : ∀ x ∈ U, o.PreservesAt o₂ f x)
    {η : (y : M) → TangentSpace I₂ y [⋀^Fin k]→L[ℝ] V} (hη : IsSmoothForm I₂ η)
    {ξ : (x : N) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hξ : ∀ x ∈ U, pullback I I₂ f η x = ξ x) (h0 : ∀ x ∉ K, ξ x = 0) :
    IsSmoothForm I₂ ((f '' K).piecewise η 0) ∧
      integral I₂ o₂ ((f '' K).piecewise η 0) = integral I o ξ := by
  have hfc : ContMDiffOn I I₂ ∞ f U := fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt
  have hs : IsSmoothForm I₂ ((f '' K).piecewise η 0) := by
    refine isSmoothForm_piecewise_of_eq_zero hη (isOpen_image_of_preservesAt o o₂ hU hint hfc ho)
      (hK.image_of_continuousOn (hfc.continuousOn.mono hKU)).isClosed (image_mono hKU) ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
    exact eq_zero_of_pullback_apply_eq_zero (hf x hx)
      ((hξ x hx).trans (h0 x fun h => hxK (mem_image_of_mem f h)))
  refine ⟨hs, (integral_eq_integral_of_injOn o o₂ hU hK hKU hint hfc hinj ho hs (fun x hx => ?_) h0
    fun y hy => piecewise_eq_of_notMem _ _ _ hy).symm⟩
  by_cases hxK : x ∈ K
  · rw [← hξ x hx]
    ext v
    rw [pullback_apply, pullback_apply, piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hxK)]
  · have hfx : f x ∉ f '' K := fun ⟨x', hx', h⟩ => hxK (hinj (hKU hx') hx h ▸ hx')
    rw [h0 x hxK]
    ext v
    rw [pullback_apply, piecewise_eq_of_notMem _ _ _ hfx]
    rfl

end Manifold

namespace BordismB.IsPieceGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {oA : Manifold.Orientation I PA}
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H PB] [IsManifold I ∞ PB]
  {oB : Manifold.Orientation I PB}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Bounding I PA oA} {B : Bounding I PB oB} {Z : Bounding I P o} {e : F → PA} {e' : F → PB}
  {j : A.carrier → Z.carrier} {j' : B.carrier → Z.carrier}
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)]

/-- **The integral over a gluing along a piece** of a form vanishing near the boundaries of the two
manifolds is the sum of the integrals over these. -/
theorem integral_eq_add {k : ℕ}
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (A.collar ∘ Prod.map id e) (B.collar ∘ Prod.map id e')
      A.orientation B.orientation Z.orientation j j')
    {η : (x : Z.carrier) → TangentSpace ((𝓡∂ 1).prod I) x [⋀^Fin k]→L[ℝ] ℝ}
    {ηA : (x : A.carrier) → TangentSpace ((𝓡∂ 1).prod I) x [⋀^Fin k]→L[ℝ] ℝ}
    {ηB : (x : B.carrier) → TangentSpace ((𝓡∂ 1).prod I) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm ((𝓡∂ 1).prod I) η)
    (hA : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      pullback ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) j η a = ηA a)
    (hB : ∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
      pullback ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) j' η b = ηB b)
    (hA0 : ∀ a ∈ ((𝓡∂ 1).prod I).boundary A.carrier, ∀ᶠ x in 𝓝 a, ηA x = 0)
    (hB0 : ∀ b ∈ ((𝓡∂ 1).prod I).boundary B.carrier, ∀ᶠ x in 𝓝 b, ηB x = 0) :
    integral ((𝓡∂ 1).prod I) Z.orientation η =
      integral ((𝓡∂ 1).prod I) A.orientation ηA +
        integral ((𝓡∂ 1).prod I) B.orientation ηB := by
  classical
  obtain ⟨⟨hjc, hjc'⟩, ⟨hji, hji'⟩, ⟨hcov, hglue⟩, hjl, hjl', -⟩ := hj
  have hfaceA : (A.collar ∘ Prod.map id e) '' {p | p.1.1 0 = 0} ⊆
      ((𝓡∂ 1).prod I).boundary A.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    exact A.boundary_eq.ge ⟨_, hp, rfl⟩
  have hfaceB : (B.collar ∘ Prod.map id e') '' {p | p.1.1 0 = 0} ⊆
      ((𝓡∂ 1).prod I).boundary B.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    exact B.boundary_eq.ge ⟨_, hp, rfl⟩
  set KA : Set A.carrier := closure {a | ηA a ≠ 0}
  set KB : Set B.carrier := closure {b | ηB b ≠ 0}
  have hKA : KA ⊆ (((𝓡∂ 1).prod I).boundary A.carrier)ᶜ := fun a ha hab =>
    mem_closure_iff_frequently.1 ha ((hA0 a hab).mono fun x hx h => h hx)
  have hKB : KB ⊆ (((𝓡∂ 1).prod I).boundary B.carrier)ᶜ := fun b hb hbb =>
    mem_closure_iff_frequently.1 hb ((hB0 b hbb).mono fun x hx h => h hx)
  have hKA0 : ∀ a ∉ KA, ηA a = 0 := fun a ha => not_not.1 fun h => ha (subset_closure h)
  have hKB0 : ∀ b ∉ KB, ηB b = 0 := fun b hb => not_not.1 fun h => hb (subset_closure h)
  obtain ⟨hsA, hiA⟩ := integral_piecewise_image_eq A.orientation Z.orientation
    (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl
    isClosed_closure.isCompact hKA
    (fun a ha => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint a).resolve_right ha)
    (fun a ha => (hjl a fun h => ha (hfaceA h)).1) hji.injOn
    (fun a ha => (hjl a fun h => ha (hfaceA h)).2) hη hA hKA0
  obtain ⟨hsB, hiB⟩ := integral_piecewise_image_eq B.orientation Z.orientation
    (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl
    isClosed_closure.isCompact hKB
    (fun b hb => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint b).resolve_right hb)
    (fun b hb => (hjl' b fun h => hb (hfaceB h)).1) hji'.injOn
    (fun b hb => (hjl' b fun h => hb (hfaceB h)).2) hη hB hKB0
  -- the form vanishes off the two images
  have hzero : ∀ x ∉ j '' KA ∪ j' '' KB, η x = 0 := by
    set O : Set Z.carrier := {x | η x ≠ 0} ∩ (j '' KA ∪ j' '' KB)ᶜ
    have hO : IsOpen O := hη.isOpen_ne_zero.inter
      ((isClosed_closure.isCompact.image hjc).isClosed.union
        (isClosed_closure.isCompact.image hjc').isClosed).isOpen_compl
    intro x hx
    by_contra hne
    rcases hcov.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨a', ⟨ha'0, ha'K⟩, ha'⟩ := (((𝓡∂ 1).prod I).dense_interior
        (M := A.carrier)).inter_open_nonempty _ (hO.preimage hjc) ⟨a, hne, hx⟩
      rw [← ModelWithCorners.compl_boundary] at ha'
      exact ha'0 (eq_zero_of_pullback_apply_eq_zero (hjl a' fun h => ha' (hfaceA h)).1
        ((hA a' ha').trans (hKA0 a' fun h => ha'K (Or.inl (mem_image_of_mem j h)))))
    · obtain ⟨b', ⟨hb'0, hb'K⟩, hb'⟩ := (((𝓡∂ 1).prod I).dense_interior
        (M := B.carrier)).inter_open_nonempty _ (hO.preimage hjc') ⟨b, hne, hx⟩
      rw [← ModelWithCorners.compl_boundary] at hb'
      exact hb'0 (eq_zero_of_pullback_apply_eq_zero (hjl' b' fun h => hb' (hfaceB h)).1
        ((hB b' hb').trans (hKB0 b' fun h => hb'K (Or.inr (mem_image_of_mem j' h)))))
  have hdisj : ∀ x ∈ j '' KA, x ∉ j' '' KB := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, -, hb⟩
    obtain ⟨y, rfl, -⟩ := (hglue a b).1 hb.symm
    exact hKA ha (hfaceA ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  have hsum : η = fun x => (j '' KA).piecewise η 0 x + (j' '' KB).piecewise η 0 x :=
    funext fun x => by
      by_cases hxA : x ∈ j '' KA
      · rw [piecewise_eq_of_mem _ _ _ hxA, piecewise_eq_of_notMem _ _ _ (hdisj x hxA)]
        exact (add_zero _).symm
      · rw [piecewise_eq_of_notMem _ _ _ hxA]
        by_cases hxB : x ∈ j' '' KB
        · rw [piecewise_eq_of_mem _ _ _ hxB]
          exact (zero_add _).symm
        · rw [piecewise_eq_of_notMem _ _ _ hxB, hzero x (by simp [hxA, hxB])]
          exact (zero_add _).symm
  rw [← hiA, ← hiB]
  by_cases hk : k = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × E)
  · conv_lhs => rw [hsum]
    exact integral_add_of_continuousInCharts _ _ hsA.continuousInCharts hsB.continuousInCharts hk
  · rw [integral, integral, integral, dif_neg hk, dif_neg hk, dif_neg hk, add_zero]

end BordismB.IsPieceGluing

end
