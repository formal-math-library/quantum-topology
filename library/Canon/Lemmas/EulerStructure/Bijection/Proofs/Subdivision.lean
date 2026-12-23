/-
Turaev's correspondence is compatible with subdivisions of the triangulation.
-/
import Canon.Lemmas.EulerStructure.Bijection.Basic
import Canon.Lemmas.EulerStructure.Bijection.Proofs.SubdivisionDiffer
import Canon.Lemmas.EulerStructure.Bijection.Proofs.SubdivisionFields
import Canon.Lemmas.EulerStructure.Bijection.Proofs.SubdivisionSpiders
import Canon.Lemmas.Links2.Proofs.TriangulatedSpace.LinearSubdivision

/-!
# Turaev's correspondence and subdivisions

The combinatorial Euler structures of a `C¹` triangulation and of a linear subdivision of it which
correspond to the same smooth Euler structure of the manifold are images of each other under the
canonical bijection of the subdivision.  So the combinatorial Euler structures of the manifold are
those of all these triangulations, identified with each other, and correspond to the smooth ones.

## Main results

* `SmoothEulerStructure.IsCanonical.isSubdivisionImage`
* `SmoothEulerStructure.exists_equiv_isSubdivisionImage_iff`
-/

universe u

open Set Filter Bundle AlgebraicTopology VectorFieldTrace Topology Topology.CWComplex Module
  SpineCalculus.Singular
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Fields which are nowhere opposite over a compact set remain so when the same small field is
added to both. -/
theorem eventually_segment_add_ne_zero {v v' w : ∀ x : M, TangentSpace I x}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hv' : Continuous fun x => (⟨x, v' x⟩ : TangentBundle I M))
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M)) {A : Set M} (hA : IsCompact A)
    (h : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • v x + t • v' x ≠ 0) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ A ×ˢ Icc (0 : ℝ) 1,
      (1 - z.2) • (v z.1 + η • w z.1) + z.2 • (v' z.1 + η • w z.1) ≠ 0 := by
  refine (hA.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz => ?_
  have key {v : ∀ x : M, TangentSpace I x}
      (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M)) : Continuous fun z : ℝ × M × ℝ =>
      (⟨z.2.1, v z.2.1 + z.1 • w z.2.1⟩ : TangentBundle I M) := by
    have := Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M × ℝ => z.2.1)
      (hv.comp (f := fun z : ℝ × M × ℝ => z.2.1) (by fun_prop))
      (hw.comp (f := fun z : ℝ × M × ℝ => z.2.1) (by fun_prop))
      (continuous_const (y := (1 : ℝ))) continuous_fst
    simpa using this
  have h1 : IsOpen {z : ℝ × M × ℝ | (1 - z.2.2) • (v z.2.1 + z.1 • w z.2.1) +
      z.2.2 • (v' z.2.1 + z.1 • w z.2.1) ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := fun z : ℝ × M × ℝ => z.2.1)
      (Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M × ℝ => z.2.1)
        (key hv) (key hv') (by fun_prop) (by fun_prop))
  exact h1.mem_nhds (by simpa using h z.1 hz.1 z.2 hz.2)

variable [IsManifold I ∞ M] {T A : TriangulationB M} {cw cw' : CWComplex (univ : Set M)}
  {fin : @CWComplex.Finite M _ univ ∅ (@instRelCWComplex M _ univ cw)}
  {fin' : @CWComplex.Finite M _ univ ∅ (@instRelCWComplex M _ univ cw')} {ℓ : E →L[ℝ] ℝ}
  (hI : range I = {y | 0 ≤ ℓ y})
  (hA : Published2.TriangulatedSpace.IsLinearSubdivision A T)

include hI hA in
/-- **The correspondence is compatible with subdivisions.**  If combinatorial Euler structures of a
triangulation and of a linear subdivision correspond to the same smooth structure, then the second
is the image of the first under the canonical bijection of the subdivision. -/
theorem IsCanonical.isSubdivisionImage [FiniteDimensional ℝ E] {e : @EulerStructure M _ cw fin}
    {e' : @EulerStructure M _ cw' fin'} {σ : SmoothEulerStructure I M}
    (h : IsCanonical I T (cw := cw) (fin := fin) e σ)
    (h' : IsCanonical I A (cw := cw') (fin := fin') e' σ) :
    EulerStructure.IsSubdivisionImage e e' := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  have hL := (Published2.Links.TriangulatedSpace.isLinearSubdivision_iff T A).2 hA
  obtain ⟨hT, hcell, hface, -⟩ := id h
  obtain ⟨hT', hcell', hface', -⟩ := id h'
  obtain ⟨v, hvc, hv⟩ := hT.exists_continuous_isCanonicalFieldOn
  obtain ⟨v', hvc', hv'⟩ := hT'.exists_continuous_isCanonicalFieldOn
  obtain ⟨a, ha, has, hseg⟩ := hT.exists_forall_segment_ne_zero hL hv hv'
  set V := ⋃ s ∈ T.faces, T.smallStar a s
  have hV : IsOpen V := isOpen_biUnion fun s _ => TriangulationB.isOpen_smallStar
  have hsegV : ∀ x ∈ Vᶜ, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • v x + t • v' x ≠ 0 := fun x hx =>
    hseg x fun h => hx (mem_iUnion₂.2 ⟨_, supportFace_mem T x, h⟩)
  obtain ⟨w₀, hw₀, hw₀b⟩ := exists_contMDiff_isOutward I M
  obtain ⟨ξ, rfl, hξ, h1⟩ := h.exists_eventually_differ (cw := cw) (fin := fin) hI hvc hv
    hw₀.continuous hw₀b hV fun x hx => by simpa using hsegV x hx 0 (by simp)
  obtain ⟨ξ', rfl, hξ', h2⟩ := h'.exists_eventually_differ (cw := cw') (fin := fin') hI hvc' hv'
    hw₀.continuous hw₀b hV fun x hx => by simpa using hsegV x hx 1 (by simp)
  obtain ⟨η, ⟨⟨w, hw, hwv, q, hq, hdq, hu⟩, ⟨w', hw', hwv', q', hq', hdq', hu'⟩⟩, hη⟩ :=
    ((h1.and h2).and ((eventually_segment_add_ne_zero hvc hvc' hw₀.continuous
      hV.isClosed_compl.isCompact hsegV).filter_mono nhdsWithin_le_nhds)).exists
  choose s hs _ hsc using fun c : Σ n, cw.cell n => hcell c.1 c.2
  choose s' hs' _ hsc' using fun c : Σ n, cw'.cell n => hcell' c.1 c.2
  -- the barycentres of the subdivision lie near the interiors of the simplices
  have hp (c' : Σ n, cw'.cell n) : @EulerChain.point M _ cw' fin' ξ' c' ∈ T.smallStar a
      (supportFace T (@EulerChain.point M _ cw' fin' ξ' c')) := by
    by_contra h3
    refine hseg _ h3 1 (by simp) ?_
    rw [sub_self, zero_smul, zero_add, one_smul]
    exact hT'.eq_zero_of_isBarycentre hv' (hξ' c' _ (hs' c') (hsc' c'))
  obtain ⟨ξ₁, hξ₁, hsub, hc⟩ := exists_isSubdivisionImage_of_smallStar (fin' := fin') ha has hL
    (fun c x => @TriangulationB.mem_openCell_iff_supportFace_eq M _ T cw hcell hface _ (hs c) _ _
      (hsc c) x)
    (fun t ht => by
      obtain ⟨n, i, -, hi⟩ := hface t ht
      exact ⟨⟨n, i⟩, TriangulationB.eq_of_simplex_eq (hs _) ht ((hsc ⟨n, i⟩).symm.trans hi)⟩)
    (fun c' x => (@TriangulationB.mem_openCell_iff_supportFace_eq M _ A cw' hcell' hface' _ (hs' c')
      _ _ (hsc' c') x).1)
    (fun c => hξ c _ (hs c) (hsc c)) (@EulerChain.point_mem M _ cw' fin' ξ') hp
  suffices h3 : @EulerStructure.mk M _ cw' fin' ξ₁ = @EulerStructure.mk M _ cw' fin' ξ' from
    h3 ▸ hsub
  refine Quot.sound (@EulerChain.isQuotient_zero_of_sub_mem_range M _ cw' fin' _ _ (funext hξ₁) ?_)
  have hd : ((intChains M).d 1 0).hom (@EulerChain.chain M _ cw' fin' ξ₁) =
      ((intChains M).d 1 0).hom (@EulerChain.chain M _ cw' fin' ξ') := by
    rw [@EulerChain.d_chain M _ cw' fin' ξ₁, @EulerChain.d_chain M _ cw' fin' ξ', funext hξ₁]
  have h3 : Differ w w' (@EulerChain.chain M _ cw' fin' ξ₁ - @EulerChain.chain M _ cw fin ξ +
      (q' - q)) := .of_forall_mem_range hw hw' hV
    (fun c hc => TriangulationB.mem_range_of_mem_carriedChains_smallStar ha hc)
    (fun x hx t ht => by
      rw [hwv x hx, hwv' x hx]
      exact hη (x, t) ⟨hx, ht⟩) (add_mem hc (Submodule.sub_mem _ hq' hq)) (by
      rw [map_add, map_sub, map_sub, hdq, hdq', hd]
      abel)
  induction σ using Quotient.inductionOn with
  | h u =>
    have h4 := (((hu u.1 u.2 rfl).trans h3).trans (hu' u.1 u.2 rfl).symm).sub_mem (.refl u.1)
    convert h4 using 1
    abel

include hI hA in
/-- **The combinatorial Euler structures of a manifold.**  For a `C¹` triangulation of a compact
manifold of dimension at least two, possibly with boundary, and a linear subdivision, the
correspondences with the smooth Euler structures are bijections, and two combinatorial structures
correspond to the same smooth one exactly if the canonical bijection of the subdivision identifies
them. -/
theorem exists_equiv_isSubdivisionImage_iff (hE : 1 < finrank ℝ E) (hT : T.IsOfClass I 1)
    (hT' : A.IsOfClass I 1) :
    letI cw := T.cwComplex
    letI cw' := A.cwComplex
    ∃ (Θ : @EulerStructure M _ cw T.finite_cwComplex ≃ SmoothEulerStructure I M)
      (Θ' : @EulerStructure M _ cw' A.finite_cwComplex ≃ SmoothEulerStructure I M),
      (∀ e σ, IsCanonical I T (cw := cw) (fin := T.finite_cwComplex) e σ ↔ Θ e = σ) ∧
      (∀ e' σ, IsCanonical I A (cw := cw') (fin := A.finite_cwComplex) e' σ ↔ Θ' e' = σ) ∧
      ∀ e e', EulerStructure.IsSubdivisionImage e e' ↔ Θ e = Θ' e' := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have key {T : TriangulationB M} (hT : T.IsOfClass I 1) :=
    exists_equiv_isCanonical_iff_of_boundary (T := T) (cw := T.cwComplex)
      (fin := T.finite_cwComplex) hE hI hT
      (fun n j => ⟨j.down.1, j.down.2.1, j.down.2.2, T.closedCell_cwComplex j.down⟩)
      fun s hs => by
        have hn := Finset.card_pos.2 (T.nonempty_of_mem s hs)
        exact ⟨s.card - 1, ⟨s, hs, by omega⟩, by omega, T.closedCell_cwComplex _⟩
  obtain ⟨Θ, hΘ⟩ := key hT
  obtain ⟨Θ', hΘ'⟩ := key hT'
  have himage {e} {e'} (h : Θ e = Θ' e') : EulerStructure.IsSubdivisionImage e e' :=
    IsCanonical.isSubdivisionImage hI hA ((hΘ e _).2 h) ((hΘ' e' _).2 rfl)
  refine ⟨Θ, Θ', hΘ, hΘ', fun e e' => ⟨fun h => ?_, himage⟩⟩
  have h1 := himage (Θ'.apply_symm_apply (Θ e)).symm
  rw [h.unique h1, Θ'.apply_symm_apply]

end SmoothEulerStructure
