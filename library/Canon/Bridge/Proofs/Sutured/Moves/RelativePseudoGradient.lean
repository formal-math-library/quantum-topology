/-
Relative fields from fields on the model.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativeLimits

/-!
# Relative fields

A pseudo-gradient on the model that is the given field outside a compact set is a relative field,
fields that are linear near the critical points are glued from local ones, and so every relative
Morse height has a relative field.

## Main results

* `Sutured.Moves.exists_isRelField_of_pullField`: a relative field from one on the model.
* `Sutured.Moves.exists_linearField_of_finite`: gluing with linear charts.
* `Sutured.Moves.IsRelFunction.exists_isRelField`: every relative height has a relative field.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

/-- Local fields that increase `f` are glued to one that is linear on given closed sets in
disjoint normal charts and equal to a given field on a given set. -/
theorem exists_linearField_of_finite {n : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] [T2Space P]
    [SigmaCompactSpace P] {f : P → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {κ : Type*} [Finite κ] {c : κ → P} {i : κ → ℕ}
    {e : κ → OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsNormalChart f (c q) (i q) (e q)) (hcrit : ∀ q, IsCriticalPoint (𝓡 n) f (c q))
    (hcov : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ q, c q = p)
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    {K : κ → Set P} (hKc : ∀ q, IsClosed (K q)) (hK : ∀ q, K q ⊆ (e q).source)
    (hcK : ∀ q, c q ∈ K q) {L : Set P} (hL : ∀ q, Disjoint (e q).source L)
    (X₀ : P → EuclideanSpace ℝ (Fin n))
    (hloc : ∀ x₀, ¬IsCriticalPoint (𝓡 n) f x₀ → ∃ W ∈ 𝓝 x₀, ∃ V : (x : P) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) P)) W ∧
      ∀ y ∈ W, (¬IsCriticalPoint (𝓡 n) f y → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y)) ∧
        (y ∈ L → V y = X₀ y)) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X₀ L ∧
      ∀ q, ∀ x ∈ K q, differential (𝓡 n) (𝓡 n) (e q) x (Z x) = linField (i q) (e q x) := by
  let t : (x : P) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | (¬ IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v) ∧
      (x ∈ L → v = X₀ x) ∧
      ∀ q, x ∈ K q → differential (𝓡 n) (𝓡 n) (e q) x v = linField (i q) (e q x)}
  have key : ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin n)),
      L (a • u + b • v) = a • L u + b • L v := fun L a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨fun hx => lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.1 hx) (hv.1 hx) ha hb hab)
        (key _ a b u v).symm,
      fun hx => (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin n) => a • p + b • q) (hu.2.1 hx)
          (hv.2.1 hx)).trans (Convex.combo_self hab _),
      fun q hq => (key _ a b u v).trans (by
        rw [hu.2.2 q hq, hv.2.2 q hq, ← add_smul, hab, one_smul])⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : P → Type _) t ht fun x₀ => by
    by_cases h₀ : ∃ q, x₀ ∈ K q
    · obtain ⟨q, hq⟩ := h₀
      obtain ⟨V, hV, hVd⟩ := exists_chartField (he q).mem_atlas (contDiff_linField (i q))
      refine ⟨(e q).source, (e q).open_source.mem_nhds (hK q hq), V, hV, fun y hy =>
        ⟨fun hyc => ?_, fun hyL => absurd hyL ((hL q).notMem_of_mem_left hy), fun q' hq' => ?_⟩⟩
      · rw [(hVd y hy).2 f (hf.mdifferentiableAt (by simp))]
        exact (he q).fderiv_pos y hy fun h => hyc (h ▸ hcrit q)
      · obtain rfl : q' = q := by_contra fun hne =>
          (hdis q' q hne).notMem_of_mem_left (hK q' hq') hy
        exact (hVd y hy).1
    · push Not at h₀
      obtain ⟨W, hW, V, hV, hVp⟩ := hloc x₀ fun h => by
        obtain ⟨q, rfl⟩ := hcov x₀ h
        exact h₀ q (hcK q)
      have hKn : ∀ᶠ x in 𝓝 x₀, ∀ q, x ∉ K q :=
        eventually_all.2 fun q => (hKc q).isOpen_compl.mem_nhds (h₀ q)
      exact ⟨_, Filter.inter_mem hW hKn, V, hV.mono inter_subset_left,
        fun y hy => ⟨(hVp y hy.1).1, (hVp y hy.1).2, fun q hq => absurd hq (hy.2 q)⟩⟩
  refine ⟨fun x => s x, ⟨s.contMDiff, fun p hp => ?_, fun x => (hs x).1⟩, fun x => (hs x).2.1,
    fun q x => (hs x).2.2 q⟩
  obtain ⟨q, rfl⟩ := hcov p hp
  have h := (hs (c q)).2.2 q (hcK q)
  rw [(he q).map_center, show linField (i q) (0 : EuclideanSpace ℝ (Fin n)) = 0 by
    ext; simp [linField]] at h
  have h' := MorseDynamics.mfderiv_symm_differential (he q).mem_atlas (he q).mem_source (s (c q))
  rw [h, map_zero] at h'
  exact h'.symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v w : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

omit [CompactSpace M] [T2Space M] [T2Space P] [IsManifold (𝓡∂ 3) ∞ M]
  [IsManifold (𝓡 3) ∞ P] in
/-- The pulled segment of two fields is the segment of the pulled fields. -/
theorem pullField_segment (hι : IsInteriorModel (n := 3) ι) (u : ℝ) (v w : M → EuclideanSpace ℝ (Fin 3))
    (y : P) : pullField ι (fun q => (1 - u) • v q + u • w q) y =
      (1 - u) • pullField ι v y + u • pullField ι w y := by
  apply hι.injective_mfderiv y
  refine (hι.mfderiv_pullField _ y).trans ?_
  refine Eq.trans ?_ (map_add _ _ _).symm
  refine congrArg₂ (· + ·) (Eq.trans ?_ (map_smul _ _ _).symm) (Eq.trans ?_ (map_smul _ _ _).symm)
  · exact congrArg ((1 - u) • ·) (hι.mfderiv_pullField v y).symm
  · exact congrArg (u • ·) (hι.mfderiv_pullField w y).symm

omit [T2Space P] [CompactSpace M] in
/-- A pseudo-gradient on the model that is the given field outside a compact set comes from a
relative field. -/
theorem exists_isRelField_of_pullField (hB : IsBoundaryPair ι v₀ g)
    {Z : P → EuclideanSpace ℝ (Fin 3)} (hZ : IsPseudoGradient (f ∘ ι) Z)
    (hZ₀ : ∀ᶠ y in cocompact P, Z y = pullField ι v₀ y) :
    ∃ v, IsRelField ι v₀ f v ∧ pullField ι v = Z := by
  have hι := hB.isInteriorModel
  obtain ⟨K, hK, hKZ⟩ := mem_cocompact.1 hZ₀
  set D : P → EuclideanSpace ℝ (Fin 3) := fun y => Z y - pullField ι v₀ y
  have hD : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, D y⟩ : TangentBundle (𝓡 3) P) :=
    hZ.contMDiff_field.sub_section (hι.contMDiff_pullField hB.contMDiff_field)
  have hD0 : ∀ y ∉ K, D y = 0 := fun y hy => sub_eq_zero.2 (hKZ hy)
  have hpull : pullField ι (fun q => v₀ q + extendField ι D q) = Z := funext fun y => by
    refine (hι.pullField_add v₀ (extendField ι D) y).trans ?_
    rw [hι.pullField_extendField]
    simp [D]
  refine ⟨fun q => v₀ q + extendField ι D q,
    ⟨hB.contMDiff_field.add_section (hι.contMDiff_extendField hD hK hD0), ?_, hpull ▸ hZ⟩, hpull⟩
  refine eventuallyEq_iff_exists_mem.2 ⟨(ι '' K)ᶜ,
    (hK.image hι.contMDiff.continuous).isClosed.isOpen_compl.mem_nhdsSet.2 fun q hq ⟨y, _, hy⟩ => ?_,
    fun q hq => by simp [hι.extendField_eq_zero hD0 hq]⟩
  have := hι.mem_interior y
  rw [hy, ← ModelWithCorners.compl_boundary] at this
  exact this hq

namespace IsRelFunction

omit [T2Space M] in
/-- At the critical points there are disjoint normal charts that miss a given closed set. -/
theorem exists_normalCharts (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f) {L : Set P}
    (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 3) (f ∘ ι) p → p ∉ L) :
    ∃ (i : {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p} → ℕ)
      (e : {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p} →
        OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 3))),
      (∀ q, i q ≤ 3 ∧ IsNormalChart (f ∘ ι) q.1 (i q) (e q) ∧
        ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
          ∀ v, chartHessian (𝓡 3) (f ∘ ι) q.1 v v = 2 * morseForm (i q) (A v)) ∧
      (∀ q q', q ≠ q' → Disjoint (e q).source (e q').source) ∧
      ∀ q, Disjoint (e q).source L := by
  obtain ⟨U, hU, hdis⟩ := (hf.finite_critical hB).t2_separation
  choose i e hi he hA using fun q : {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p} =>
    hf.isMorse.exists_isNormalChart q.2
  have ho : ∀ q : {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p}, IsOpen (U q.1 ∩ Lᶜ) := fun q =>
    (hU q.1).2.inter hLc.isOpen_compl
  have hs : ∀ q, ((e q).restr (U q.1 ∩ Lᶜ)).source = (e q).source ∩ (U q.1 ∩ Lᶜ) := fun q =>
    (e q).restr_source' _ (ho q)
  refine ⟨i, fun q => (e q).restr (U q.1 ∩ Lᶜ),
    fun q => ⟨hi q, (he q).restr (ho q) ⟨(hU q.1).1, hL _ q.2⟩, hA q⟩, fun q q' hne => ?_,
    fun q => ?_⟩
  · simp only [hs]
    exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2.1) fun _ h => h.2.1
  · simp only [hs]
    exact Set.disjoint_left.2 fun x hx => hx.2.2

/-- Every relative Morse height has a relative field. -/
theorem exists_isRelField (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f) :
    ∃ v, IsRelField ι v₀ f v := by
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hB.isInteriorModel
  obtain ⟨K₀, hK₀, hK₀p⟩ := mem_cocompact.1 (hB.eventually_pos hf.eventuallyEq)
  obtain ⟨K₁, hK₁, hK₀₁⟩ := exists_compact_superset hK₀
  have hL : ∀ p, IsCriticalPoint (𝓡 3) (f ∘ ι) p → p ∉ (interior K₁)ᶜ := fun p hp hp' => by
    have h : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) p (pullField ι v₀ p) :=
      hK₀p fun hm => hp' (hK₀₁ hm)
    rw [differential, hp.2] at h
    exact lt_irrefl (0 : ℝ) h
  obtain ⟨i, e, he, hdis, heL⟩ := hf.exists_normalCharts hB isOpen_interior.isClosed_compl hL
  have : Finite {p // IsCriticalPoint (𝓡 3) (f ∘ ι) p} := (hf.finite_critical hB).to_subtype
  obtain ⟨Z, hZ, hZL, -⟩ := exists_linearField_of_finite hf.isMorse.1 (fun q => (he q).2.1)
    (fun q => q.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1})
    (fun q => isClosed_singleton) (fun q => singleton_subset_iff.2 (he q).2.1.mem_source)
    (fun q => rfl) heL (pullField ι v₀) fun x₀ hx₀ => by
      by_cases hx : x₀ ∈ K₀
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hf.isMorse.1 hx₀
        exact ⟨_, inter_mem hW (isOpen_interior.mem_nhds (hK₀₁ hx)), V, hV.mono inter_subset_left,
          fun y hy => ⟨fun _ => hVp y hy.1, fun hyL => absurd hy.2 hyL⟩⟩
      · exact ⟨K₀ᶜ, hK₀.isClosed.isOpen_compl.mem_nhds hx, fun y => pullField ι v₀ y,
          (hB.isInteriorModel.contMDiff_pullField hB.contMDiff_field).contMDiffOn,
          fun y hy => ⟨fun _ => hK₀p hy, fun _ => rfl⟩⟩
  obtain ⟨v, hv, -⟩ := exists_isRelField_of_pullField hB hZ
    (mem_cocompact.2 ⟨K₁, hK₁, fun y hy => hZL fun h => hy (interior_subset h)⟩)
  exact ⟨v, hv⟩

end IsRelFunction

end Sutured.Moves
