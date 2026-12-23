/-
Regular vector fields between two given ones.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Linked

/-!
# Transversality for vector fields

A smooth vector field whose zeros form a compact set in the interior of the manifold is changed near
this set so that all its zeros are nondegenerate.  So two nonsingular fields which agree off a
compact set in `V ∪ W` have a regular field between them: it differs from the first one only in `V`
and from the second one only in `W`.

## Main results

* `VectorFieldTrace.exists_isRegular_of_forall_mem`: transversality.
* `VectorFieldTrace.exists_regularOff_between`: the field between two others.
-/

open Set Filter
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  [T2Space M] {w₀ w w' : ∀ x : M, TangentSpace I x} {C : Set M}

/-- **Transversality.**  A smooth vector field whose zeros lie in a compact subset of an open set of
interior points is changed inside a compact subset of this open set to a regular field. -/
theorem exists_isRegular_of_forall_mem
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) {Z O : Set M}
    (hZ : IsCompact Z) (hO : IsOpen O) (hZO : Z ⊆ O) (hOi : O ⊆ I.interior M)
    (h : ∀ x, w x = 0 → x ∈ Z) :
    ∃ g : ∀ x : M, TangentSpace I x, IsRegular I g ∧
      ∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, g x = w x := by
  -- more and more zeros become nondegenerate
  have key : ∀ (w : ∀ x : M, TangentSpace I x) (D : Set M), IsOpen D →
      ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) →
      (∀ x ∈ D, w x = 0 → index I w x ≠ 0) →
      ∃ (g : ∀ x : M, TangentSpace I x) (D' : Set M), IsOpen D' ∧ D ∪ Z ⊆ D' ∧
        ContMDiff I I.tangent ∞ (fun x => (⟨x, g x⟩ : TangentBundle I M)) ∧
        (∀ x ∈ D', g x = 0 → index I g x ≠ 0) ∧ ∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, g x = w x := by
    refine hZ.induction_on ?_ (fun s t hst ht w D hD hw h => ?_) (fun s t hs ht w D hD hw h => ?_)
      fun x hx => ?_
    · exact fun w D hD hw h => ⟨w, D, hD, (union_empty D).subset, hw, h, ∅, empty_subset _,
        isCompact_empty, fun _ _ => rfl⟩
    · obtain ⟨g, D', h1, h2, h3⟩ := ht w D hD hw h
      exact ⟨g, D', h1, (union_subset_union_right D hst).trans h2, h3⟩
    · obtain ⟨g, D', h1, h2, h3, h4, K, hK, hKc, hg⟩ := hs w D hD hw h
      obtain ⟨g', D'', h1', h2', h3', h4', K', hK', hKc', hg'⟩ := ht g D' h1 h3 h4
      refine ⟨g', D'', h1', ?_, h3', h4', K ∪ K', union_subset hK hK', hKc.union hKc',
        fun x hx => ?_⟩
      · rw [← union_assoc]
        exact (union_subset_union_left t h2).trans h2'
      · exact (hg' x fun h => hx (Or.inr h)).trans (hg x fun h => hx (Or.inl h))
    · obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
        (hO.mem_nhds (hZO hx))
      refine ⟨Function.support f, nhdsWithin_le_nhds f.support_mem_nhds, fun w D hD hw h => ?_⟩
      obtain ⟨s, hs⟩ := exists_index_replace_ne_zero (finite_singleton w)
        (fun v hv => hv ▸ hw) hD (fun v hv => hv ▸ h) f.contMDiff (fun x => f.nonneg)
        f.tsupport_subset_extChartAt_source (hf.trans hOi)
      exact ⟨replace I x f s w, D ∪ Function.support f, hD.union f.isOpen_support, subset_rfl,
        contMDiff_replace f.contMDiff f.tsupport_subset_extChartAt_source hw,
        fun y hy => hs w rfl y hy, tsupport f, hf, f.hasCompactSupport,
        fun y hy => replace_of_eq_zero (image_eq_zero_of_notMem_tsupport hy)⟩
  obtain ⟨g, D, -, hD, hg, hgD, K, hK, hKc, hgw⟩ := key w Zᶜ hZ.isClosed.isOpen_compl hw
    fun x hx h0 => (hx (h x h0)).elim
  refine ⟨g, ⟨hg, fun x hx => ?_, fun x => hgD x (hD ((em (x ∈ Z)).symm))⟩, K, hK, hKc, hgw⟩
  by_cases hxK : x ∈ K
  · exact hOi (hK hxK)
  · exact hOi (hZO (h x ((hgw x hxK).symm.trans hx)))

variable [CompactSpace M]

/-- **A regular field between two others**: it is the first one outside a compact subset of `V` and
the second one outside a compact subset of `W`. -/
theorem exists_regularOff_between (hCi : C ⊆ I.interior M) (hw : w ∈ regularOff w₀ C)
    (hw' : w' ∈ regularOff w₀ C) (h0 : ∀ x, w x ≠ 0) (h0' : ∀ x, w' x ≠ 0) {K V W : Set M}
    (hK : IsCompact K) (hV : IsOpen V) (hW : IsOpen W) (hKVW : K ⊆ V ∪ W) (hVC : V ∪ W ⊆ C)
    (h : ∀ x ∉ K, w x = w' x) :
    ∃ g ∈ regularOff w₀ C, ∃ K₁ ⊆ V, ∃ K₂ ⊆ W, IsCompact K₁ ∧ IsCompact K₂ ∧
      (∀ x ∉ K₁, w x = g x) ∧ ∀ x ∉ K₂, g x = w' x := by
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    (hK.diff hW).isClosed (hK.diff hV).isClosed
    (disjoint_left.2 fun x hx hx' => (hKVW hx.1).elim hx'.2 hx.2)
  let g₀ : ∀ x : M, TangentSpace I x := fun x => φ x • w x + (1 - φ x) • w' x
  have hg₀ : ContMDiff I I.tangent ∞ fun x => (⟨x, g₀ x⟩ : TangentBundle I M) :=
    (φ.contMDiff.smul_section hw.1.contMDiff).add_section
      ((contMDiff_const.sub φ.contMDiff).smul_section hw'.1.contMDiff)
  let A₁ := K \ interior {x | φ x = 1}
  let A₂ := K \ interior {x | φ x = 0}
  have hA₁ : A₁ ⊆ V := fun x hx => by
    by_contra hxV
    have hx' : x ∈ K \ V := ⟨hx.1, hxV⟩
    exact hx.2 (mem_interior_iff_mem_nhds.2 (hφ1.filter_mono (nhds_le_nhdsSet hx')))
  have hA₂ : A₂ ⊆ W := fun x hx => by
    by_contra hxW
    have hx' : x ∈ K \ W := ⟨hx.1, hxW⟩
    exact hx.2 (mem_interior_iff_mem_nhds.2 (hφ0.filter_mono (nhds_le_nhdsSet hx')))
  have h₁ : ∀ x ∉ A₁, g₀ x = w x := fun x hx => by
    by_cases hxK : x ∈ K
    · have h1 : φ x = 1 := interior_subset (s := {x | φ x = 1}) (not_not.1 fun h => hx ⟨hxK, h⟩)
      simp [g₀, h1]
    · simp only [g₀, ← h x hxK]
      rw [← add_smul, add_sub_cancel, one_smul]
  have h₂ : ∀ x ∉ A₂, g₀ x = w' x := fun x hx => by
    by_cases hxK : x ∈ K
    · have h1 : φ x = 0 := interior_subset (s := {x | φ x = 0}) (not_not.1 fun h => hx ⟨hxK, h⟩)
      simp [g₀, h1]
    · simp only [g₀, h x hxK]
      rw [← add_smul, add_sub_cancel, one_smul]
  obtain ⟨g, hg, K₃, hK₃, hK₃c, hgg₀⟩ := exists_isRegular_of_forall_mem hg₀
    ((hK.diff isOpen_interior).inter (hK.diff isOpen_interior)) (hV.inter hW)
    (inter_subset_inter hA₁ hA₂) (inter_subset_left.trans (subset_union_left.trans (hVC.trans hCi)))
    fun x hx => ⟨not_not.1 fun h => h0 x ((h₁ x h).symm.trans hx),
      not_not.1 fun h => h0' x ((h₂ x h).symm.trans hx)⟩
  have hV₁ : A₁ ∪ K₃ ⊆ V := union_subset hA₁ (hK₃.trans inter_subset_left)
  have hg₁ : ∀ x ∉ A₁ ∪ K₃, w x = g x := fun x hx =>
    ((hgg₀ x fun h => hx (Or.inr h)).trans (h₁ x fun h => hx (Or.inl h))).symm
  exact ⟨g, ⟨hg, fun x hx => (hg₁ x fun h => hx (hVC (Or.inl (hV₁ h)))).symm.trans (hw.2 x hx)⟩,
    A₁ ∪ K₃, hV₁, A₂ ∪ K₃, union_subset hA₂ (hK₃.trans inter_subset_right),
    (hK.diff isOpen_interior).union hK₃c, (hK.diff isOpen_interior).union hK₃c, hg₁, fun x hx =>
      (hgg₀ x fun h => hx (Or.inr h)).trans (h₂ x fun h => hx (Or.inl h))⟩

end VectorFieldTrace
