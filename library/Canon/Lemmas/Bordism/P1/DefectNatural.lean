/-
Hirzebruch defects under diffeomorphisms and of disjoint unions.
-/
import Canon.Lemmas.Bordism.BoundingPrecomp
import Canon.Lemmas.Bordism.P1.DefectData
import Canon.Lemmas.Bordism.P1.Sum
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumSignature
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.SignatureDiffeomorph

/-!
# Naturality and additivity of the Hirzebruch defect

The Hirzebruch defect of a p₁-structure does not change under diffeomorphisms that preserve
orientation, and it is additive under disjoint unions.

## Main results

* `BordismB.IsHirzebruchDefect.comap`: diffeomorphisms.
* `BordismB.IsHirzebruchDefect.sum`: disjoint unions.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace BordismB

section Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {W : Bounding I P o}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'} {W' : Bounding I P' o'}

/-- The signature of a disjoint union of bounding manifolds is the sum of the signatures. -/
theorem Bounding.isSignature_sum (hE : finrank ℝ E = 3) {n n' : ℤ}
    (hn : IsSignature 1 W.orientation n) (hn' : IsSignature 1 W'.orientation n') :
    IsSignature 1 (W.sum W').orientation (n + n') :=
  ((Bounding.isSignature_sum_iff hE (U := ⊤) (U₁ := ⊤) (U₂ := ⊤) isClosed_univ (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) _).2 ⟨n, n', rfl,
      hn.map_diffeomorph _ W.orientation.preserves_diffeomorphOpensTop rfl,
      hn'.map_diffeomorph _ W'.orientation.preserves_diffeomorphOpensTop rfl⟩).map_diffeomorph _
    (W.sum W').orientation.preserves_diffeomorphOpensTop.diffeomorph_symm rfl

end Signature

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α : P1Lift o 0}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] [T2Space M'] {o' : Manifold.Orientation (𝓡 3) M'} {β : P1Lift o' 0}
  {s s' : ℝ}

omit [T2Space M] [T2Space M'] in
/-- The pull-back of a smooth p₁-structure is smooth. -/
theorem IsSmoothP1.comap (hβ : IsSmoothP1 β) {f : M → M'} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hfo : o.Preserves o' f) (hfc : ContMDiff (𝓡 3) (𝓡 3) 1 f) :
    IsSmoothP1 (β.comap hfo hfc β.add_finrank) :=
  P1Lift.isSmoothFamily_const_iff.1 ((isSmoothFamily_const hβ).of_eq hf fun _ _ _ => rfl)

/-- **Diffeomorphisms which preserve orientation respect the Hirzebruch defect.** -/
theorem IsHirzebruchDefect.comap (h : IsHirzebruchDefect β s) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M')
    (hφ : o.Preserves o' φ) (hc : ContMDiff (𝓡 3) (𝓡 3) 1 φ) :
    IsHirzebruchDefect (β.comap hφ hc β.add_finrank) s := by
  borelize BoundingModel
  obtain ⟨γ, hγ, W, n, m, D, hβγ, hn, hD, rfl⟩ := h.exists_isAdapted
  have hb : (𝓡 3).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  exact (isHirzebruchDefect_of_isAdapted (W := W.precomp φ hφ) (hγ.comap φ.contMDiff hφ hc) one_pos
    (fun p hp => hD.agreeAt_comap_of_eq φ.isLocalDiffeomorph (fun _ _ _ _ => rfl)
      (W.precomp φ hφ).isLocalDiffeomorph_collar (fun _ => rfl) hp) hn).of_homotopic
    (hβγ.comap hφ hc _ (by simp [hb]))

omit [T2Space M'] in
/-- Adapted data on a filling and on a filling of a larger manifold have the same integral over the
smaller one, when the p₁-structure of the larger manifold restricts to that of the smaller. -/
theorem integral_pullback_form_eq [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
    (hα : IsSmoothP1 α) (hβ : IsSmoothP1 β) {f : M → M'} (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (hfo : o.Preserves o' f) (hfc : ContMDiff (𝓡 3) (𝓡 3) 1 f)
    (h : (β.comap hfo hfc β.add_finrank).Homotopic α) {W : Bounding (𝓡 3) M o}
    {W' : Bounding (𝓡 3) M' o'} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
    {D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G)}
    {D' : TangentData boundingCorners W'.carrier ((Fin 4 → ℂ) × G')} {R R' : ℝ} (hR : 0 < R)
    (hR' : 0 < R') (hD : D.IsAdapted (isSmoothFamily_const hα) R)
    (hD' : D'.IsAdapted (isSmoothFamily_const hβ) R') {j : W.carrier → W'.carrier}
    (hj : IsLocalDiffeomorph boundingCorners boundingCorners ∞ j)
    (hjf : ∀ p, j (W.collar p) = W'.collar (p.1, f p.2)) :
    integral boundingCorners W.orientation (pullback boundingCorners boundingCorners j D'.form) =
      integral boundingCorners W.orientation D.form := by
  rw [funext (D'.pullback_form_comap hj)]
  exact (hD'.comap (hβ := isSmoothFamily_const (hβ.comap hf.contMDiff hfo hfc)) hj hf hjf
    fun _ _ _ _ => rfl).integral_form_eq_of_homotopic h hR' hR hD

/-- **The Hirzebruch defect is additive** under disjoint unions. -/
theorem IsHirzebruchDefect.sum (h : IsHirzebruchDefect α s) (h' : IsHirzebruchDefect β s') :
    IsHirzebruchDefect (α.sum β) (s + s') := by
  borelize BoundingModel
  obtain ⟨α₁, hα₁, W, n, k, D, hα, hn, hD, rfl⟩ := h.exists_isAdapted
  obtain ⟨β₁, hβ₁, W', n', k', D', hβ, hn', hD', rfl⟩ := h'.exists_isAdapted
  have := W.compactSpace_boundary
  have := W'.compactSpace_boundary
  have hb : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      (𝓡 3).boundary N = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨γ, hγ, hγs, -⟩ := P1Lift.Smoothing.exists_homotopic_smooth (α.sum β) (S := ∅)
    (U := ∅) isClosed_empty isOpen_empty Subset.rfl hb.subset fun q hq => hq.elim
  obtain ⟨m, E, hE⟩ := Manifold.exists_isAdapted (W.sum W') (isSmoothFamily_const hγs) 1
  have hl : α = (α.sum β).comap (Manifold.Orientation.preserves_inl o o') ContMDiff.inl
      α.add_finrank := P1Lift.eq_comap _ _ fun x u => by
    rw [mfderiv_sumInl (p := (Sum.inl x : M ⊕ M'))]
    rfl
  have hr : β = (α.sum β).comap (Manifold.Orientation.preserves_inr o o') ContMDiff.inr
      β.add_finrank := P1Lift.eq_comap _ _ fun x u => by
    rw [mfderiv_sumInr]
    rfl
  have heq : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] {q : Manifold.Orientation (𝓡 3) N},
      Equivalence (P1Lift.Homotopic : P1Lift q 0 → P1Lift q 0 → Prop) :=
    P1Lift.homotopic_equivalence
  have h₁ := integral_pullback_form_eq hα₁ hγs (fun x => isLocalDiffeomorphAt_inl x)
    (Manifold.Orientation.preserves_inl o o') ContMDiff.inl (heq.trans
      (heq.symm (hγ.comap _ ContMDiff.inl _ (by simp [hb]))) (hl ▸ hα))
    one_pos one_pos hD hE (j := Sum.inl) (fun x => isLocalDiffeomorphAt_inl x) fun _ => rfl
  have h₂ := integral_pullback_form_eq hβ₁ hγs (fun x => isLocalDiffeomorphAt_inr x)
    (Manifold.Orientation.preserves_inr o o') ContMDiff.inr (heq.trans
      (heq.symm (hγ.comap _ ContMDiff.inr _ (by simp [hb]))) (hr ▸ hβ))
    one_pos one_pos hD' hE (j := Sum.inr) (fun x => isLocalDiffeomorphAt_inr x) fun _ => rfl
  have h₃ : integral boundingCorners (W.sum W').orientation E.form = _ :=
    integral_sum_pullback W.orientation W'.orientation
      (IsSmoothForm.continuousInCharts _ E.isSmoothForm_form)
  convert (isHirzebruchDefect_of_isAdapted hγs one_pos hE
    (Bounding.isSignature_sum (by simp) hn hn')).of_homotopic hγ using 1
  rw [h₃, ← h₁, ← h₂, Int.cast_add, mul_add, add_sub_add_comm]
  rfl

end BordismB

end
