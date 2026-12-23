/-
A parametrix made of the angular form and two image charges.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ImagePullback
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairRegion
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.CutOffExistence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.Manifold.BoundaryKernel.Periods

/-!
# The parametrix with image charges

For a union `S` of components of the boundary the pull-back `Π` of the angular form by the
difference of an embedding, cut off near the diagonal, minus its images for `S` at the first point
and for the other components at the second, satisfies both boundary conditions and is normalised;
its differential extends to a closed smooth form with these conditions.  Near the diagonal of the
interior it is `Π` plus a smooth form, whatever `S` is.

## Main results

* `FieldTheoryResults.BVBFV.exists_imageParametrix`: the parametrix.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {N : ℕ} (A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- The pull-back of the angular form by the difference of two maps. -/
def angularPullback (f g : P.M → EuclideanSpace ℝ (Fin N)) : P.PairForm n :=
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference f g) A₀.angular

/-- The pull-back of the Thom form by the difference of two maps. -/
def thomPullback (f g : P.M → EuclideanSpace ℝ (Fin N)) : P.PairForm (n + 1) :=
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference f g) A₀.thom

section Calculus

variable {f g : P.M → EuclideanSpace ℝ (Fin N)}
  (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
  (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g)

include hf hg in
/-- The differential of a pull-back of the angular form is minus that of the Thom form. -/
theorem extDeriv_angularPullback {q : P.M × P.M} (hq : A₀.proj q.2 (f q.1 - g q.2) ≠ 0) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (angularPullback A₀ f g) q =
      (-1 : ℝ) • thomPullback A₀ f g q := by
  rw [angularPullback, Manifold.extDeriv_pullback_apply
    (Eventually.of_forall fun q' => contMDiff_mapDifference hf hg q')
    ((A₀.contDiffWithinAt_angular (q := mapDifference f g q) hq).differentiableWithinAt (by simp))]
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [Manifold.pullback_apply, A₀.extDeriv_angular (q := mapDifference f g q) hq,
    ContinuousAlternatingMap.smul_apply, thomPullback, Manifold.pullback_apply]
  show -(A₀.thom (mapDifference f g q) _) = (-1 : ℝ) * _
  rw [neg_one_mul]

include hf hg in
/-- The pull-back of the Thom form is smooth. -/
theorem isSmoothForm_thomPullback :
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (thomPullback A₀ f g) :=
  A₀.isSmoothForm_thom.pullback (contMDiff_mapDifference hf hg)

include hf hg in
/-- The pull-back of the Thom form is closed. -/
theorem extDeriv_thomPullback :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (thomPullback A₀ f g) = 0 := by
  rw [thomPullback, Manifold.extDeriv_pullback A₀.isSmoothForm_thom
    (contMDiff_mapDifference hf hg), A₀.extDeriv_thom, Manifold.pullback_zero]

/-- Pull-backs by two differences that agree on a manifold mapped into the pairs agree there. -/
theorem pullback_pullback_eq {k : ℕ} {X : Type*} [TopologicalSpace X] {EX : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    {J : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] {j : X → P.M × P.M} {x : X}
    (hj : MDifferentiableAt J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j x)
    {f' g' : P.M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g)
    (hf' : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f')
    (hg' : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g')
    (h : mapDifference f g ∘ j = mapDifference f' g' ∘ j)
    (α : (z : P.M × EuclideanSpace ℝ (Fin N)) →
      TangentSpace ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) z [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference f g) α) x =
      Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference f' g') α) x := by
  rw [← Manifold.BoundaryKernel.pullback_comp_apply
      ((contMDiff_mapDifference hf hg _).mdifferentiableAt (by simp)) hj,
    ← Manifold.BoundaryKernel.pullback_comp_apply
      ((contMDiff_mapDifference hf' hg' _).mdifferentiableAt (by simp)) hj, h]

end Calculus

/-- An open neighbourhood of the diagonal on which differences of the embedding are not normal. -/
theorem exists_diagonalRegion :
    ∃ O : Set (P.M × P.M), IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧
      ∀ q ∈ O, q.1 ≠ q.2 →
        ¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) A₀.e q.2 v) (A₀.e q.1 - A₀.e q.2) = 0 := by
  have hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) A₀.e x) := A₀.injective_mfderiv
  choose V hV hVn using fun x => exists_nhds_eq_of_orthogonal P A₀.contMDiff_e hinj x
  refine ⟨⋃ x, interior (V x) ×ˢ interior (V x),
    isOpen_iUnion fun x => isOpen_interior.prod isOpen_interior, fun x => mem_iUnion.2
      ⟨x, mem_interior_iff_mem_nhds.2 (hV x), mem_interior_iff_mem_nhds.2 (hV x)⟩,
    fun q hq hne horth => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := mem_iUnion.1 hq
  exact hne (hVn x q.1 (interior_subset hx1) q.2 (interior_subset hx2) horth)

/-- The cut-off near the diagonal and the cut-offs of the two images: for open sets `WA`, `WB`
around the pairs `(z, z)` with `z` on the boundary they are supported there, the first image is at
full strength and the second absent where the first point lies in `S`, and conversely where the
second lies in the complement. -/
theorem exists_imageCutOffs {S : Set P.N} (hS : IsClopen S) {O₀ : Set (P.M × P.M)}
    (hO₀ : IsOpen O₀) (hd₀ : ∀ x, (x, x) ∈ O₀) {WA WB : Set (P.M × P.M)} (hWA : IsOpen WA)
    (hWB : IsOpen WB) (hdA : boundaryDiagonal P ⊆ WA) (hdB : boundaryDiagonal P ⊆ WB) :
    ∃ (χ fA fB : P.M × P.M → ℝ) (UA UB : Set (P.M × P.M)),
      ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ χ ∧
      ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ fA ∧
      ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ fB ∧
      tsupport χ ⊆ O₀ ∧ tsupport fA ⊆ WA ∧ tsupport fB ⊆ WB ∧
      (∀ x, ∀ᶠ q in 𝓝 (x, x), χ q = 1) ∧
      (∀ z ∈ S, ∀ y, fA (P.incl z, y) = χ (P.incl z, y) ∧ fB (P.incl z, y) = 0) ∧
      (∀ z ∈ Sᶜ, ∀ x, fB (x, P.incl z) = χ (x, P.incl z) ∧ fA (x, P.incl z) = 0) ∧
      IsOpen UA ∧ (∀ z ∈ S, (P.incl z, P.incl z) ∈ UA) ∧ UA ⊆ WA ∧
      (∀ q ∈ UA, χ q = 1 ∧ fA q = 1 ∧ fB q = 0 ∧ q.1 ∉ P.incl '' Sᶜ) ∧
      IsOpen UB ∧ (∀ z ∈ Sᶜ, (P.incl z, P.incl z) ∈ UB) ∧ UB ⊆ WB ∧
      ∀ q ∈ UB, χ q = 1 ∧ fA q = 0 ∧ fB q = 1 ∧ q.2 ∉ P.incl '' S := by
  classical
  set I := 𝓡∂ (n + 1)
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set A := P.incl '' S
  set B := P.incl '' Sᶜ
  have hAc : IsClosed A := (hS.1.isCompact.image P.smooth_incl.continuous).isClosed
  have hBc : IsClosed B := (hS.2.isClosed_compl.isCompact.image P.smooth_incl.continuous).isClosed
  have hAB : Disjoint A B :=
    Set.disjoint_image_of_injective (injective_incl P) disjoint_compl_right
  obtain ⟨UA, UB, hUAo, hUBo, hAU, hBU, hUAB⟩ := normal_separation hAc hBc hAB
  set OA := {x : P.M | (x, x) ∈ WA} ∩ UA
  set OB := {x : P.M | (x, x) ∈ WB} ∩ UB
  have hOAo : IsOpen OA := (hWA.preimage (continuous_id.prodMk continuous_id)).inter hUAo
  have hOBo : IsOpen OB := (hWB.preimage (continuous_id.prodMk continuous_id)).inter hUBo
  have hAO : A ⊆ OA := fun x hx => ⟨hdA ⟨rfl, by
    obtain ⟨z, -, rfl⟩ := hx; exact isBoundaryPoint_incl P z⟩, hAU hx⟩
  have hBO : B ⊆ OB := fun x hx => ⟨hdB ⟨rfl, by
    obtain ⟨z, -, rfl⟩ := hx; exact isBoundaryPoint_incl P z⟩, hBU hx⟩
  obtain ⟨μA, hμA0, hμA1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hOAo.isClosed_compl hAc (disjoint_left.2 fun x hx hx' => hx (hAO hx'))
  obtain ⟨μB, hμB0, hμB1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hOBo.isClosed_compl hBc (disjoint_left.2 fun x hx hx' => hx (hBO hx'))
  set KA := tsupport (μA : P.M → ℝ)
  set KB := tsupport (μB : P.M → ℝ)
  have hKA : KA ⊆ OA := fun x hx => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hμA0) x h) hx
  have hKB : KB ⊆ OB := fun x hx => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hμB0) x h) hx
  set R : Set (P.M × P.M) :=
    (KA ×ˢ univ) \ WA ∪ (univ ×ˢ KB) \ WB ∪ (A ×ˢ KB ∪ KA ×ˢ B) with hR
  have hRc : IsClosed R :=
    ((((isClosed_tsupport _).prod isClosed_univ).inter hWA.isClosed_compl).union
      ((isClosed_univ.prod (isClosed_tsupport _)).inter hWB.isClosed_compl)).union
      ((hAc.prod (isClosed_tsupport _)).union ((isClosed_tsupport _).prod hBc))
  have hOd : ∀ x, (x, x) ∈ O₀ \ R := fun x => by
    refine ⟨hd₀ x, ?_⟩
    rintro ((⟨⟨h, -⟩, h'⟩ | ⟨⟨-, h⟩, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩))
    · exact h' (hKA h).1
    · exact h' (hKB h).1
    · exact disjoint_left.1 hUAB (hAU h) (hKB h').2
    · exact disjoint_left.1 hUAB (hKA h).2 (hBU h')
  obtain ⟨χf, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) II
    (hO₀.sdiff hRc).isClosed_compl isClosed_diagonal (disjoint_left.2 fun q hq hq' => hq (by
      obtain ⟨a, b⟩ := q
      obtain rfl : a = b := hq'
      exact hOd a))
  set χ : P.M × P.M → ℝ := ⇑χf
  have hχO : tsupport χ ⊆ O₀ \ R := fun q hq => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hχ0) q h) hq
  have hone : ∀ x, ∀ᶠ q in 𝓝 (x, x), χ q = 1 := fun x =>
    (eventually_nhdsSet_iff_forall.1 hχ1) (x, x) rfl
  have hA1 : ∀ x ∈ A, ∀ᶠ x' in 𝓝 x, μA x' = 1 := eventually_nhdsSet_iff_forall.1 hμA1
  have hB1 : ∀ x ∈ B, ∀ᶠ x' in 𝓝 x, μB x' = 1 := eventually_nhdsSet_iff_forall.1 hμB1
  refine ⟨χ, fun q => χ q * μA q.1, fun q => χ q * μB q.2,
    (interior {q | χ q = 1} ∩ WA) ∩ (Prod.fst ⁻¹' (interior {x | μA x = 1} ∩ Bᶜ) ∩
      Prod.snd ⁻¹' KBᶜ),
    (interior {q | χ q = 1} ∩ WB) ∩ (Prod.snd ⁻¹' (interior {x | μB x = 1} ∩ Aᶜ) ∩
      Prod.fst ⁻¹' KAᶜ), χf.contMDiff, χf.contMDiff.mul (μA.contMDiff.comp contMDiff_fst),
    χf.contMDiff.mul (μB.contMDiff.comp contMDiff_snd), fun q hq => (hχO hq).1, fun q hq => ?_,
    fun q hq => ?_, hone, fun z hz y => ⟨?_, ?_⟩, fun z hz x => ⟨?_, ?_⟩, ?_, fun z hz => ?_,
    fun q hq => hq.1.2, fun q hq => ⟨?_, ?_, ?_, hq.2.1.2⟩, ?_, fun z hz => ?_, fun q hq => hq.1.2,
    fun q hq => ⟨?_, ?_, ?_, hq.2.1.2⟩⟩
  · have h : q ∈ tsupport χ ∩ Prod.fst ⁻¹' KA := closure_minimal (fun q'
      (hq' : χ q' * μA q'.1 ≠ 0) => (show q' ∈ tsupport χ ∩ Prod.fst ⁻¹' KA from
        ⟨subset_tsupport _ (left_ne_zero_of_mul hq'),
          subset_tsupport _ (right_ne_zero_of_mul hq')⟩))
      ((isClosed_tsupport _).inter ((isClosed_tsupport _).preimage continuous_fst)) hq
    by_contra hW
    exact (hχO h.1).2 (Or.inl (Or.inl (show q ∈ (KA ×ˢ univ) \ WA from
      ⟨⟨h.2, mem_univ _⟩, hW⟩)))
  · have h : q ∈ tsupport χ ∩ Prod.snd ⁻¹' KB := closure_minimal (fun q'
      (hq' : χ q' * μB q'.2 ≠ 0) => (show q' ∈ tsupport χ ∩ Prod.snd ⁻¹' KB from
        ⟨subset_tsupport _ (left_ne_zero_of_mul hq'),
          subset_tsupport _ (right_ne_zero_of_mul hq')⟩))
      ((isClosed_tsupport _).inter ((isClosed_tsupport _).preimage continuous_snd)) hq
    by_contra hW
    exact (hχO h.1).2 (Or.inl (Or.inr (show q ∈ (univ ×ˢ KB) \ WB from
      ⟨⟨mem_univ _, h.2⟩, hW⟩)))
  · show χ _ * μA (P.incl z) = _
    rw [(hA1 _ (mem_image_of_mem _ hz)).self_of_nhds, mul_one]
  · show χ _ * μB y = 0
    by_contra h
    exact (hχO (subset_tsupport _ (left_ne_zero_of_mul h))).2
      (Or.inr (Or.inl ⟨mem_image_of_mem _ hz, subset_tsupport _ (right_ne_zero_of_mul h)⟩))
  · show χ _ * μB (P.incl z) = _
    rw [(hB1 _ (mem_image_of_mem _ hz)).self_of_nhds, mul_one]
  · show χ _ * μA x = 0
    by_contra h
    exact (hχO (subset_tsupport _ (left_ne_zero_of_mul h))).2
      (Or.inr (Or.inr ⟨subset_tsupport _ (right_ne_zero_of_mul h), mem_image_of_mem _ hz⟩))
  · exact (isOpen_interior.inter hWA).inter
      (((isOpen_interior.inter hBc.isOpen_compl).preimage continuous_fst).inter
        ((isClosed_tsupport _).isOpen_compl.preimage continuous_snd))
  · have hx := mem_image_of_mem P.incl hz
    exact ⟨⟨mem_interior_iff_mem_nhds.2 (hone _), (hAO hx).1⟩,
      ⟨mem_interior_iff_mem_nhds.2 (hA1 _ hx), fun h => disjoint_left.1 hAB hx h⟩,
      fun h => disjoint_left.1 hUAB (hAU hx) (hKB h).2⟩
  · exact interior_subset (s := {q | χ q = 1}) hq.1.1
  · show χ q * μA q.1 = 1
    rw [show χ q = 1 from interior_subset (s := {q | χ q = 1}) hq.1.1,
      show μA q.1 = 1 from interior_subset (s := {x | μA x = 1}) hq.2.1.1, one_mul]
  · show χ q * μB q.2 = 0
    rw [image_eq_zero_of_notMem_tsupport hq.2.2, mul_zero]
  · exact (isOpen_interior.inter hWB).inter
      (((isOpen_interior.inter hAc.isOpen_compl).preimage continuous_snd).inter
        ((isClosed_tsupport _).isOpen_compl.preimage continuous_fst))
  · have hx := mem_image_of_mem P.incl hz
    exact ⟨⟨mem_interior_iff_mem_nhds.2 (hone _), (hBO hx).1⟩,
      ⟨mem_interior_iff_mem_nhds.2 (hB1 _ hx), fun h => disjoint_left.1 hAB h hx⟩,
      fun h => disjoint_left.1 hUAB (hKA h).2 (hBU hx)⟩
  · exact interior_subset (s := {q | χ q = 1}) hq.1.1
  · show χ q * μA q.1 = 0
    rw [image_eq_zero_of_notMem_tsupport hq.2.2, mul_zero]
  · show χ q * μB q.2 = 1
    rw [show χ q = 1 from interior_subset (s := {q | χ q = 1}) hq.1.1,
      show μB q.2 = 1 from interior_subset (s := {x | μB x = 1}) hq.2.1.1, one_mul]

/-- A form with equal multiples, one subtracted, of two forms that pull back alike pulls back to
zero. -/
theorem pullback_eq_zero_of_eq_sub {k : ℕ} {X : Type*} [TopologicalSpace X] {EX : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
    {J : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] {j : X → P.M × P.M} {x : X}
    {η a b : P.PairForm k} {c : ℝ} (hη : η (j x) = c • a (j x) - c • b (j x))
    (h : Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j a x =
      Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j b x) :
    Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) j η x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h' := DFunLike.congr_fun h v
  rw [Manifold.pullback_apply, Manifold.pullback_apply] at h'
  rw [Manifold.pullback_apply, hη, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
  exact sub_eq_zero_of_eq (congrArg (c • ·) h')

/-- Off the diagonal, where a form is the pull-back of the angular form plus a smooth form, its
differential is minus the pull-back of the Thom form plus that of the smooth form. -/
theorem extDeriv_eq_of_eq_add {η γ : P.PairForm n} {U : Set (P.M × P.M)} (hU : IsOpen U)
    {q : P.M × P.M} (hq : q ∈ U)
    (hdom : ∀ q' ∈ U, A₀.proj q'.2 (A₀.e q'.1 - A₀.e q'.2) ≠ 0)
    (hγ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U γ)
    (h : ∀ q' ∈ U, η q' = angularPullback A₀ A₀.e A₀.e q' + γ q') :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q =
      (-1 : ℝ) • thomPullback A₀ A₀.e A₀.e q +
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ q := by
  have hs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U
      (angularPullback A₀ A₀.e A₀.e) := fun q' hq' =>
    contDiffWithinAt_pullback_angular A₀ A₀.contMDiff_e A₀.contMDiff_e (hdom q' hq')
  rw [Manifold.extDeriv_congr_of_eventuallyEq (η' := angularPullback A₀ A₀.e A₀.e + γ)
      (eventually_of_mem (hU.mem_nhds hq) h), hs.extDeriv_add hγ hq,
    extDeriv_angularPullback A₀ A₀.contMDiff_e A₀.contMDiff_e (hdom q hq)]

/-- A form that near every point is a closed smooth form is smooth and closed. -/
theorem isSmoothForm_and_closed_of_local {k : ℕ} {D : P.PairForm k}
    (h : ∀ q, ∃ (U : Set (P.M × P.M)) (T : P.PairForm k), IsOpen U ∧ q ∈ U ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U T ∧
      (∀ q' ∈ U, Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) T q' = 0) ∧
      ∀ q' ∈ U, D q' = T q') :
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 := by
  refine ⟨Manifold.IsSmoothFormOn.isSmoothForm fun q _ => ?_, funext fun q => ?_⟩
  · obtain ⟨U, T, hU, hqU, hT, -, hDT⟩ := h q
    exact hT.congr hU hDT q hqU
  · obtain ⟨U, T, hU, hqU, -, hTd, hDT⟩ := h q
    rw [Manifold.extDeriv_congr_of_eqOn hU hDT hqU]
    exact hTd q hqU

/-- **The normalisation** of a cut-off pull-back of the angular form plus a form that is smooth
near the diagonal of the interior. -/
theorem tendsto_integral_spherePair_cutOff_add (hor : A₀.orientation = P.orientation)
    {χ : P.M × P.M → ℝ} {γ : P.PairForm n} {U : Set (P.M × P.M)} (hU : IsOpen U) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) (hχ : ∀ᶠ q in 𝓝 (y, y), χ q = 1)
    (hyU : (y, y) ∈ U) (hcut : IsSmoothOnTwoPoints P (cutOffPullback P A₀.e χ A₀.angular))
    (hγ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U γ) :
    Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r)
        (cutOffPullback P A₀.e χ A₀.angular + γ))) (𝓝[>] 0) (𝓝 1) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨β, hβ0, hβ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) II
    hU.isClosed_compl (isClosed_singleton (x := (y, y)))
    (disjoint_left.2 fun q hq hq' => hq (hq'.symm ▸ hyU))
  have hβU : tsupport (β : P.M × P.M → ℝ) ⊆ U := fun q hq => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hβ0) q h) hq
  set γ' : P.PairForm n := (-1 : ℝ) • fun q => β q • γ q with hγ'
  have hγ's : Manifold.IsSmoothForm II γ' := (Manifold.IsSmoothFormOn.isSmoothForm
    (Manifold.IsSmoothFormOn.fun_smul (W := univ) (hγ.mono inter_subset_right) β.contMDiff hβU
      )).const_smul (-1)
  have hinj : Function.Injective (mvfderiv (𝓡∂ (n + 1)) A₀.e y) := A₀.injective_mfderiv y
  have hΩ : ∀ u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) A₀.e y v) u = 0) → (y, u) ∈ A₀.domain :=
    fun u h h0 => h fun v => (A₀.inner_proj y v u).symm.trans (by
      rw [show A₀.proj y u = 0 from h0, inner_zero_right])
  have h2 := (tendsto_integral_spherePair_cutOffPullback P A₀.contMDiff_e hy hinj hχ hΩ
    (A₀.contDiffOn_polar y).continuousOn
    (fun p hp hw hr => A₀.polar_eq y ⟨hp, hw⟩ hr 0)).const_mul (chartSign P y)
  have h1 : A₀.chartSign y = chartSign P y := by
    rw [AngularForm.Data.chartSign, hor]
    rfl
  have h3 : chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n)
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) y y,
            mvfderiv (𝓡∂ (n + 1)) A₀.e y (v : EuclideanSpace ℝ (Fin (n + 1))))) (A₀.polar y)) =
      1 := by
    refine (congrArg (chartSign P y * ·) (A₀.integral_polar_sphere y)).trans ?_
    rw [h1, chartSign_mul_self]
  rw [h3] at h2
  refine (tendsto_integral_spherePair_sub hcut hγ's hy h2).congr' ?_
  have hnear : ∀ᶠ a in 𝓝 (extChartAt (𝓡∂ (n + 1)) y y),
      β ((extChartAt (𝓡∂ (n + 1)) y).symm a, y) = 1 := by
    have hc : Tendsto (fun a => ((extChartAt (𝓡∂ (n + 1)) y).symm a, y))
        (𝓝 (extChartAt (𝓡∂ (n + 1)) y y)) (𝓝 (y, y)) := by
      have := (continuousAt_extChartAt_symm (I := 𝓡∂ (n + 1)) y).tendsto
      rw [extChartAt_to_inv] at this
      exact this.prodMk_nhds tendsto_const_nhds
    exact hc.eventually ((eventually_nhdsSet_iff_forall.1 hβ1) (y, y) rfl)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  refine congrArg (chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) ·) ?_
  funext u
  have hu : β (spherePair P y r u) = 1 := hρball _ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_of_nonneg hr.1.le]
    exact hr.2)
  refine Manifold.BoundaryKernel.pullback_congr_apply ?_
  show _ - (-1 : ℝ) • (β _ • γ _) = _ + γ _
  rw [hu, one_smul, neg_one_smul, sub_neg_eq_add]

/-- **The parametrix with image charges.** -/
theorem exists_imageParametrix (hor : A₀.orientation = P.orientation)
    {er : P.M → EuclideanSpace ℝ (Fin N)}
    (hers : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er)
    (hA : IsReflectedPair A₀ er A₀.e) (hB : IsReflectedPair A₀ A₀.e er)
    {S : Set P.N} (hS : IsClopen S) :
    ∃ (η γ : P.PairForm n) (D : P.PairForm (n + 1)) (U : Set (P.M × P.M)),
      IsSmoothOnTwoPoints P η ∧
      (∀ z ∈ S, ∀ y, P.incl z ≠ y → Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) η (z, y) = 0) ∧
      (∀ z ∈ Sᶜ, ∀ x, x ≠ P.incl z → Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) η (x, z) = 0) ∧
      (∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
        Tendsto (fun r => chartSign P y *
          Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
            (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
          (𝓝[>] 0) (𝓝 1)) ∧
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) ∧
      (∀ z ∈ S, ∀ y, Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) D (z, y) = 0) ∧
      (∀ z ∈ Sᶜ, ∀ x, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) D (x, z) = 0) ∧
      IsOpen U ∧ (∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ U) ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U γ ∧
      ∀ q ∈ U, η q = angularPullback A₀ A₀.e A₀.e q + γ q := by
  classical
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hes := A₀.contMDiff_e
  have hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) A₀.e x) := A₀.injective_mfderiv
  obtain ⟨WA, hWAo, hWAd, hWAne, hWAs⟩ := exists_imageRegion A₀ hers hes hA
  obtain ⟨WB, hWBo, hWBd, hWBne, hWBs⟩ := exists_imageRegion A₀ hes hers hB
  obtain ⟨O₀, hO₀, hd₀, hu₀⟩ := exists_diagonalRegion A₀
  obtain ⟨χ, fA, fB, UA, UB, hχ, hfA, hfB, hsχ, hsA, hsB, hone, hvA, hvB, hUAo, hUAd, hUAW, hUAv,
    hUBo, hUBd, hUBW, hUBv⟩ := exists_imageCutOffs hS hO₀ hd₀ hWAo hWBo hWAd hWBd
  have hΩ : ∀ y u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) A₀.e y v) u = 0) → (y, u) ∈ A₀.domain :=
    fun y u h h0 => h fun v => (A₀.inner_proj y v u).symm.trans (by
      rw [show A₀.proj y u = 0 from h0, inner_zero_right])
  have hdom : ∀ q ∈ O₀, q.1 ≠ q.2 → A₀.proj q.2 (A₀.e q.1 - A₀.e q.2) ≠ 0 := fun q hq hne =>
    hΩ _ _ (hu₀ q hq hne)
  let L₀ := angularPullback A₀ A₀.e A₀.e
  let LA := angularPullback A₀ er A₀.e
  let LB := angularPullback A₀ A₀.e er
  let cut : P.PairForm n := cutOffPullback P A₀.e χ A₀.angular
  have hcuts : IsSmoothOnTwoPoints P cut :=
    isSmoothOnTwoPoints_cutOffPullback P hes hinj hχ hΩ
      (fun q hq => A₀.contDiffWithinAt_angular hq) (fun q hq hne => hdom q (hsχ hq) hne)
      fun x₀ => ⟨A₀.polar x₀, A₀.contDiffOn_polar x₀,
        fun p hp hw hr => A₀.polar_eq x₀ ⟨hp, hw⟩ hr 0⟩
  let γ : P.PairForm n :=
    (-1 : ℝ) • ((fun q => fA q • LA q) + fun q => fB q • LB q)
  have hγ2 : IsSmoothOnTwoPointsIn P univ γ :=
    ((hWAs.fun_smul_of_tsupport hWAo hfA hsA).add
      (hWBs.fun_smul_of_tsupport hWBo hfB hsB)).smul (-1)
  let η : P.PairForm n := cut + γ
  have hηs : IsSmoothOnTwoPoints P η := isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 hcuts).add hγ2)
  have hγs : Manifold.IsSmoothFormOn II (boundaryDiagonal P)ᶜ γ :=
    ((Manifold.IsSmoothFormOn.fun_smul (U := WA) (fun q hq => contDiffWithinAt_pullback_angular A₀
        hers hes (hWAne q hq.2 hq.1)) hfA hsA).add
      (Manifold.IsSmoothFormOn.fun_smul (U := WB) (fun q hq => contDiffWithinAt_pullback_angular A₀
        hes hers (hWBne q hq.2 hq.1)) hfB hsB)).smul (-1)
  have hval : ∀ q, η q = χ q • L₀ q + (-1 : ℝ) • (fA q • LA q + fB q • LB q) := fun q => rfl
  have hj₁ : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) II ∞ (Prod.map P.incl (id : P.M → P.M)) :=
    P.smooth_incl.prodMap contMDiff_id
  have hj₂ : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) II ∞ (Prod.map (id : P.M → P.M) P.incl) :=
    contMDiff_id.prodMap P.smooth_incl
  have hcA : mapDifference A₀.e A₀.e ∘ Prod.map P.incl id =
      mapDifference er A₀.e ∘ Prod.map P.incl id := funext fun w => Prod.ext rfl
    (congrArg (· - A₀.e w.2) (hA.1 _ (isBoundaryPoint_incl P w.1)).symm)
  have hcB : mapDifference A₀.e A₀.e ∘ Prod.map id P.incl =
      mapDifference A₀.e er ∘ Prod.map id P.incl := funext fun w => Prod.ext rfl
    (congrArg (A₀.e w.1 - ·) (hB.1 _ (isBoundaryPoint_incl P w.2)))
  have hη0A : ∀ z ∈ S, ∀ y, Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) II
      (Prod.map P.incl id) η (z, y) = 0 := fun z hz y => by
    refine pullback_eq_zero_of_eq_sub (a := L₀) (b := LA) (c := χ (P.incl z, y)) ?_
      (pullback_pullback_eq ((hj₁ _).mdifferentiableAt (by simp)) hes hes hers hes hcA A₀.angular)
    show η (P.incl z, y) = χ _ • L₀ (P.incl z, y) - χ _ • LA (P.incl z, y)
    rw [hval, (hvA z hz y).1, (hvA z hz y).2, zero_smul ℝ (LB _), add_zero,
      neg_one_smul ℝ (χ (P.incl z, y) • LA _)]
    exact (sub_eq_add_neg _ _).symm
  have hη0B : ∀ z ∈ Sᶜ, ∀ x, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) II
      (Prod.map id P.incl) η (x, z) = 0 := fun z hz x => by
    refine pullback_eq_zero_of_eq_sub (a := L₀) (b := LB) (c := χ (x, P.incl z)) ?_
      (pullback_pullback_eq ((hj₂ _).mdifferentiableAt (by simp)) hes hes hes hers hcB A₀.angular)
    show η (x, P.incl z) = χ _ • L₀ (x, P.incl z) - χ _ • LB (x, P.incl z)
    rw [hval, (hvB z hz x).1, (hvB z hz x).2, zero_smul ℝ (LA _), zero_add,
      neg_one_smul ℝ (χ (x, P.incl z) • LB _)]
    exact (sub_eq_add_neg _ _).symm
  -- the differential
  let Θ₀ := thomPullback A₀ A₀.e A₀.e
  let TA : P.PairForm (n + 1) := (-1 : ℝ) • Θ₀ + thomPullback A₀ er A₀.e
  let TB : P.PairForm (n + 1) := (-1 : ℝ) • Θ₀ + thomPullback A₀ A₀.e er
  let TI : P.PairForm (n + 1) := (-1 : ℝ) • Θ₀ + Manifold.extDeriv II γ
  let D : P.PairForm (n + 1) := fun q => if q.1 ≠ q.2 then Manifold.extDeriv II η q
    else if q.1 ∈ P.incl '' S then TA q
      else if q.1 ∈ P.incl '' Sᶜ then TB q else TI q
  have hDoff : ∀ q : P.M × P.M, q.1 ≠ q.2 → D q = Manifold.extDeriv II η q := fun q hq =>
    if_pos hq
  have hne : IsOpen {q : P.M × P.M | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  set UI : Set (P.M × P.M) :=
    (interior {q | χ q = 1} ∩ O₀) ∩ Prod.fst ⁻¹' {x | (𝓡∂ (n + 1)).IsInteriorPoint x}
  have hUIo : IsOpen UI := (isOpen_interior.inter hO₀).inter
    ((ModelWithCorners.isOpen_interior (I := 𝓡∂ (n + 1)) (M := P.M) (n := ∞) (by simp)).preimage
      continuous_fst)
  have hγI : Manifold.IsSmoothFormOn II UI γ := hγs.mono fun q hq h =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hq.2 h.2
  have hχI : ∀ q ∈ UI, χ q = 1 := fun q hq => interior_subset (s := {q | χ q = 1}) hq.1.1
  have hηI : ∀ q ∈ UI, η q = L₀ q + γ q := fun q hq => by
    rw [hval, hχI q hq, one_smul]
    rfl
  have hDI : ∀ q ∈ UI, D q = TI q := fun q hq => by
    by_cases hqd : q.1 = q.2
    · have hnb : ¬(𝓡∂ (n + 1)).IsBoundaryPoint q.1 :=
        ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hq.2
      simp only [D]
      rw [if_neg (not_not.2 hqd), if_neg, if_neg]
      all_goals
        rintro ⟨z, -, hz⟩
        exact hnb (hz ▸ isBoundaryPoint_incl P z)
    · rw [hDoff q hqd, extDeriv_eq_of_eq_add A₀ (U := UI ∩ {q | q.1 ≠ q.2})
        (hUIo.inter hne) ⟨hq, hqd⟩ (fun q' hq' => hdom q' hq'.1.1.2 hq'.2)
        (hγI.mono inter_subset_left) fun q' hq' => hηI q' hq'.1]
      rfl
  have himage : ∀ {f g : P.M → EuclideanSpace ℝ (Fin N)},
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f →
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g → ∀ {U : Set (P.M × P.M)},
      IsOpen U → U ⊆ interior {q | χ q = 1} ∩ O₀ →
      (∀ q ∈ U, q ∉ boundaryDiagonal P → A₀.proj q.2 (f q.1 - g q.2) ≠ 0) →
      (∀ q ∈ U, γ q = (-1 : ℝ) • angularPullback A₀ f g q) →
      ∀ q ∈ U, q ∉ boundaryDiagonal P → D q = ((-1 : ℝ) • Θ₀ + thomPullback A₀ f g) q := by
    intro f g hf hg U hU hsub hnz hval' q hq hqb
    have hdγ : Manifold.extDeriv II γ q = thomPullback A₀ f g q := by
      rw [Manifold.extDeriv_congr_of_eventuallyEq (η' := (-1 : ℝ) • angularPullback A₀ f g)
        (eventually_of_mem (hU.mem_nhds hq) hval'), Manifold.extDeriv_smul, Pi.smul_apply,
        extDeriv_angularPullback A₀ hf hg (hnz q hq hqb), smul_smul]
      simp
    by_cases hqd : q.1 = q.2
    · rw [hDI q ⟨hsub hq, ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2
        fun h => hqb ⟨hqd, h⟩⟩]
      show _ + Manifold.extDeriv II γ q = _ + thomPullback A₀ f g q
      rw [hdγ]
    · rw [hDoff q hqd, extDeriv_eq_of_eq_add A₀ (U := U ∩ {q | q.1 ≠ q.2}) (hU.inter hne)
        ⟨hq, hqd⟩ (fun q' hq' => hdom q' (hsub hq'.1).2 hq'.2)
        (hγs.mono fun q' hq' h => hq'.2 h.1) (fun q' hq' => by
          rw [hval, show χ q' = 1 from interior_subset (s := {q | χ q = 1}) (hsub hq'.1).1,
            one_smul]
          rfl), hdγ]
      rfl
  set VA := UA ∩ (interior {q | χ q = 1} ∩ O₀)
  set VB := UB ∩ (interior {q | χ q = 1} ∩ O₀)
  have hVAo : IsOpen VA := hUAo.inter (isOpen_interior.inter hO₀)
  have hVBo : IsOpen VB := hUBo.inter (isOpen_interior.inter hO₀)
  have hdiag : ∀ x, (x, x) ∈ interior {q | χ q = 1} ∩ O₀ := fun x =>
    ⟨mem_interior_iff_mem_nhds.2 (hone x), hd₀ x⟩
  have hpart : ∀ x, (𝓡∂ (n + 1)).IsBoundaryPoint x → x ∈ P.incl '' S ∨ x ∈ P.incl '' Sᶜ :=
    fun x hx => by
      have h : x ∈ range P.incl := by rw [P.isBoundary.2.2.1]; exact hx
      obtain ⟨z, rfl⟩ := h
      exact (em (z ∈ S)).imp (mem_image_of_mem _) (mem_image_of_mem _)
  have hDA : ∀ q ∈ VA, D q = TA q := fun q hq => by
    by_cases hqb : q ∈ boundaryDiagonal P
    · simp only [D]
      rw [if_neg (not_not.2 hqb.1), if_pos ((hpart _ hqb.2).resolve_right (hUAv q hq.1).2.2.2)]
    refine himage hers hes hVAo (fun _ h => h.2) (fun q' hq' => hWAne q' (hUAW hq'.1))
      (fun q' hq' => ?_) q hq hqb
    show (-1 : ℝ) • (fA q' • LA q' + fB q' • LB q') = _
    rw [(hUAv q' hq'.1).2.1, (hUAv q' hq'.1).2.2.1, one_smul, zero_smul, add_zero]
  have hDB : ∀ q ∈ VB, D q = TB q := fun q hq => by
    by_cases hqb : q ∈ boundaryDiagonal P
    · have h1 : q.1 ∉ P.incl '' S := fun h => (hUBv q hq.1).2.2.2 (hqb.1 ▸ h)
      simp only [D]
      rw [if_neg (not_not.2 hqb.1), if_neg h1, if_pos ((hpart _ hqb.2).resolve_left h1)]
    refine himage hes hers hVBo (fun _ h => h.2) (fun q' hq' => hWBne q' (hUBW hq'.1))
      (fun q' hq' => ?_) q hq hqb
    show (-1 : ℝ) • (fA q' • LA q' + fB q' • LB q') = _
    rw [(hUBv q' hq'.1).2.1, (hUBv q' hq'.1).2.2.1, one_smul, zero_smul, zero_add]
  have hΘ₀ : Manifold.IsSmoothForm II ((-1 : ℝ) • Θ₀) :=
    (isSmoothForm_thomPullback A₀ hes hes).const_smul (-1)
  have hΘ₀d : ∀ q, Manifold.extDeriv II ((-1 : ℝ) • Θ₀) q = 0 := fun q => by
    rw [Manifold.extDeriv_smul, extDeriv_thomPullback A₀ hes hes, smul_zero]
    rfl
  obtain ⟨hDs, hDd⟩ := isSmoothForm_and_closed_of_local (D := D) fun q => by
    by_cases hqd : q.1 = q.2
    swap
    · have hoff : Manifold.IsSmoothFormOn II {q : P.M × P.M | q.1 ≠ q.2} η :=
        fun q hq => hηs.contDiffWithinAt q hq
      exact ⟨_, _, hne, hqd, hoff.extDeriv hne,
        fun q' hq' => Manifold.extDeriv_extDeriv_apply hne hoff hq', hDoff⟩
    obtain ⟨x, y⟩ := q
    obtain rfl : x = y := hqd
    by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
    · refine ⟨UI, TI, hUIo, ⟨hdiag x, hx⟩, (hΘ₀.isSmoothFormOn UI).add (hγI.extDeriv hUIo),
        fun q' hq' => ?_, hDI⟩
      rw [show TI = (-1 : ℝ) • Θ₀ + Manifold.extDeriv II γ from rfl,
        (hΘ₀.isSmoothFormOn UI).extDeriv_add (hγI.extDeriv hUIo) hq', hΘ₀d,
        Manifold.extDeriv_extDeriv_apply hUIo hγI hq', add_zero]
    rcases hpart x (not_not.1 fun h =>
      hx (((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 h)) with ⟨z, hz, rfl⟩ |
        ⟨z, hz, rfl⟩
    · refine ⟨VA, TA, hVAo, ⟨hUAd z hz, hdiag _⟩, (hΘ₀.isSmoothFormOn _).add
        ((isSmoothForm_thomPullback A₀ hers hes).isSmoothFormOn _), fun q' hq' => ?_, hDA⟩
      rw [show TA = (-1 : ℝ) • Θ₀ + thomPullback A₀ er A₀.e from rfl,
        (hΘ₀.isSmoothFormOn VA).extDeriv_add
        ((isSmoothForm_thomPullback A₀ hers hes).isSmoothFormOn VA) hq', hΘ₀d,
        extDeriv_thomPullback A₀ hers hes, zero_add]
      rfl
    · refine ⟨VB, TB, hVBo, ⟨hUBd z hz, hdiag _⟩, (hΘ₀.isSmoothFormOn _).add
        ((isSmoothForm_thomPullback A₀ hes hers).isSmoothFormOn _), fun q' hq' => ?_, hDB⟩
      rw [show TB = (-1 : ℝ) • Θ₀ + thomPullback A₀ A₀.e er from rfl,
        (hΘ₀.isSmoothFormOn VB).extDeriv_add
        ((isSmoothForm_thomPullback A₀ hes hers).isSmoothFormOn VB) hq', hΘ₀d,
        extDeriv_thomPullback A₀ hes hers, zero_add]
      rfl
  refine ⟨η, γ, D, UI, hηs, fun z hz y _ => hη0A z hz y, fun z hz x _ => hη0B z hz x,
    fun y hy => tendsto_integral_spherePair_cutOff_add A₀ hor hUIo hy (hone y) ⟨hdiag y, hy⟩
      hcuts hγI, hDs, hDd, fun q hq => (hDoff q hq).symm, fun z hz y => ?_, fun z hz x => ?_,
    hUIo, fun x hx => ⟨hdiag x, hx⟩, hγI, hηI⟩
  · by_cases hy : P.incl z = y
    · subst hy
      refine pullback_eq_zero_of_eq_sub (a := Θ₀) (b := thomPullback A₀ er A₀.e) (c := (-1 : ℝ)) ?_
        (pullback_pullback_eq ((hj₁ _).mdifferentiableAt (by simp)) hes hes hers hes hcA A₀.thom)
      show D (P.incl z, P.incl z) = _
      rw [hDA _ ⟨hUAd z hz, hdiag _⟩, neg_one_smul ℝ (thomPullback A₀ er A₀.e _), sub_neg_eq_add]
      rfl
    · refine (Manifold.BoundaryKernel.pullback_congr_apply ?_).trans
        (pullback_extDeriv_eq_zero (η := η) hj₁ (x := (z, y)) (hηs.contDiffWithinAt _ hy)
          (eventually_of_mem ((hS.2.preimage continuous_fst).mem_nhds hz) fun w hw =>
            hη0A w.1 hw w.2))
      exact hDoff _ hy
  · by_cases hx : x = P.incl z
    · subst hx
      refine pullback_eq_zero_of_eq_sub (a := Θ₀) (b := thomPullback A₀ A₀.e er) (c := (-1 : ℝ)) ?_
        (pullback_pullback_eq ((hj₂ _).mdifferentiableAt (by simp)) hes hes hes hers hcB A₀.thom)
      show D (P.incl z, P.incl z) = _
      rw [hDB _ ⟨hUBd z hz, hdiag _⟩, neg_one_smul ℝ (thomPullback A₀ A₀.e er _), sub_neg_eq_add]
      rfl
    · refine (Manifold.BoundaryKernel.pullback_congr_apply ?_).trans
        (pullback_extDeriv_eq_zero (η := η) hj₂ (x := (x, z)) (hηs.contDiffWithinAt _ hx)
          (eventually_of_mem ((hS.1.isOpen_compl.preimage continuous_snd).mem_nhds hz) fun w hw =>
            hη0B w.2 hw w.1))
      exact hDoff _ hx

end FieldTheoryResults.BVBFV
