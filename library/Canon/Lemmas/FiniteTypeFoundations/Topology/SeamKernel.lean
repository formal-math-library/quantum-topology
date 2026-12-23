/-
Classes of the two pieces of a glued manifold agree only through the seam.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology

/-!
# The kernel at a seam

The two pieces of a space glued along a seam, each thickened by a neighbourhood of the seam in the
other, are an open cover whose intersection deforms into the seam.  So, by the Mayer–Vietoris
sequence, a class of one piece agrees with one of the other in the glued space only when both
come from one class of the seam.

## Main results

* `FiniteTypeFoundations.IsSeamGluing.exists_of_map_eq`.
-/

open Set Topology CategoryTheory AlgebraicTopology SingularHomology

noncomputable section

namespace FiniteTypeFoundations.IsSeamGluing

variable {F A B P : Type} [TopologicalSpace F] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] {α : C(F, A)} {β : C(F, B)} {jA : C(A, P)} {jB : C(B, P)}

/-- A piece with a neighbourhood of the seam in the other piece deforms into the piece. -/
theorem deformsInto_thickened (h : IsSeamGluing α β jA jB) {Q : Set B}
    (hβQ : range β ⊆ Q) (hd : Q.DeformsInto (range β)) :
    (range jA ∪ jB '' Q).DeformsInto (range jA) := by
  have hr : jB '' range β = range (jA.comp α) := by
    rw [← range_comp]
    exact congrArg range (funext fun p => (h.glue p).symm)
  have hd' := (deformsInto_of_subset (subset_refl (range jA))).union (A := range jA)
    (B := range jB) h.isClosedEmbedding_left.isClosed_range
    h.isClosedEmbedding_right.isClosed_range (subset_refl _) (image_subset_range _ _)
    (subset_refl _) (image_mono hβQ) ?_ (hd.image h.isClosedEmbedding_right.isEmbedding)
  · rwa [hr, union_eq_left.2 (show range (jA.comp α) ⊆ range jA from
      range_comp_subset_range α jA)] at hd'
  · rintro x ⟨⟨⟨u, hu⟩, v, hv⟩, -⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    obtain ⟨p, -, rfl⟩ := h.meet u v (hu.trans hv.symm)
    exact ⟨β p, mem_range_self p, hv⟩

/-- **Classes of the two pieces which agree in the glued space come from the seam.** -/
theorem exists_of_map_eq [PathConnectedSpace F] (h : IsSeamGluing α β jA jB) {u : integralH1 A}
    {v : integralH1 B} (e : integralH1.map jA u = integralH1.map jB v) :
    ∃ z, integralH1.map α z = u ∧ integralH1.map β z = v := by
  obtain ⟨Q₁, hQ₁, hαQ, hd₁⟩ := h.left.exists_deformsInto
  obtain ⟨Q₂, hQ₂, hβQ, hd₂⟩ := h.right.exists_deformsInto
  have he₁ := h.isClosedEmbedding_left
  have he₂ := h.isClosedEmbedding_right
  let S : C(F, P) := jA.comp α
  let U := range jA ∪ jB '' Q₂
  let V := range jB ∪ jA '' Q₁
  let W := jA '' Q₁ ∪ jB '' Q₂
  have hUo : IsOpen U := Set.isOpen_union_image he₂ h.range_union hQ₂ fun y ⟨x, hx⟩ => by
    obtain ⟨p, -, rfl⟩ := h.meet x y hx
    exact hβQ (mem_range_self p)
  have hVo : IsOpen V := Set.isOpen_union_image he₁ ((union_comm _ _).trans h.range_union) hQ₁
    fun x ⟨y, hy⟩ => by
      obtain ⟨p, rfl, -⟩ := h.meet x y hy.symm
      exact hαQ (mem_range_self p)
  have hr₂ : jB '' range β = range S := by
    rw [← range_comp]
    exact congrArg range (funext fun p => (h.glue p).symm)
  have hsA : range S ⊆ jA '' Q₁ := (range_comp jA α).subset.trans (image_mono hαQ)
  have hcap : range jA ∩ range jB ⊆ range S := by
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨p, rfl, -⟩ := h.meet x y hy.symm
    exact mem_range_self p
  have hsq : IsCoverSquare W U V univ := by
    refine ⟨hUo, hVo, subset_antisymm ?_ ?_, univ_subset_iff.1 fun x _ =>
      (h.range_union.symm.subset (mem_univ x)).imp Or.inl Or.inl⟩
    · rintro x ⟨hU | hU, hV | hV⟩
      · exact Or.inl (hsA (hcap ⟨hU, hV⟩))
      · exact Or.inl hV
      · exact Or.inr hU
      · exact Or.inl hV
    · exact union_subset (fun x hx => ⟨Or.inl (image_subset_range _ _ hx), Or.inr hx⟩)
        fun x hx => ⟨Or.inr hx, Or.inl (image_subset_range _ _ hx)⟩
  have hdW : W.DeformsInto (range S) := by
    have hr₁ : jA '' range α = range S := (range_comp jA α).symm
    have h' := (hd₁.image he₁.isEmbedding).union (A := range jA) (B := range jB)
      he₁.isClosed_range he₂.isClosed_range (image_subset_range _ _) (image_subset_range _ _)
      (image_mono hαQ) (image_mono hβQ) (fun x hx => ⟨hr₁.symm ▸ hcap hx.1, hr₂.symm ▸ hcap hx.1⟩)
      (hd₂.image he₂.isEmbedding)
    rwa [hr₁, hr₂, union_self] at h'
  -- the models of the three members of the cover
  let gW : C(F, W) := ⟨fun p => ⟨S p, Or.inl (hsA (mem_range_self p))⟩, S.continuous.subtype_mk _⟩
  let gU : C(A, U) := ⟨fun x => ⟨jA x, Or.inl (mem_range_self x)⟩, jA.continuous.subtype_mk _⟩
  let gV : C(B, V) := ⟨fun x => ⟨jB x, Or.inl (mem_range_self x)⟩, jB.continuous.subtype_mk _⟩
  have bW := bijective_map_of_deformsInto (ModuleCat.of ℤ (ULift.{0} ℤ))
    (he₁.isEmbedding.comp h.left.isEmbedding) hdW gW (fun _ => rfl) 1
  have bU := bijective_map_of_deformsInto (ModuleCat.of ℤ (ULift.{0} ℤ)) he₁.isEmbedding
    (h.deformsInto_thickened hβQ hd₂) gU (fun _ => rfl) 1
  have bV := bijective_map_of_deformsInto (ModuleCat.of ℤ (ULift.{0} ℤ)) he₂.isEmbedding
    (h.symm.deformsInto_thickened hαQ hd₁) gV (fun _ => rfl) 1
  let iU : C(U, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let iV : C(V, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have e' : subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) hsq.left_subset 1
      (integralH1.map gU u) =
      subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) hsq.right_subset 1
      (integralH1.map gV v) := by
    apply (univHomologyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).injective
    rw [univHomologyEquiv_incl, univHomologyEquiv_incl]
    change integralH1.map iU (integralH1.map gU u) = integralH1.map iV (integralH1.map gV v)
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
    exact e
  obtain ⟨z, hz, hz'⟩ := (hsq.incl_eq_incl_iff _ 1 _ _).1 e'
  obtain ⟨p, rfl⟩ := bW.2 z
  have cU : (ContinuousMap.inclusion hsq.subset_left).comp gW = gU.comp α :=
    ContinuousMap.ext fun _ => rfl
  have cV : (ContinuousMap.inclusion hsq.subset_right).comp gW = gV.comp β :=
    ContinuousMap.ext fun q => Subtype.ext (h.glue q)
  refine ⟨p, bU.1 ?_, bV.1 ?_⟩
  · refine Eq.trans ?_ hz
    change integralH1.map gU (integralH1.map α p) =
      integralH1.map (ContinuousMap.inclusion hsq.subset_left) (integralH1.map gW p)
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, cU]
  · refine Eq.trans ?_ hz'
    change integralH1.map gV (integralH1.map β p) =
      integralH1.map (ContinuousMap.inclusion hsq.subset_right) (integralH1.map gW p)
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, cV]

end FiniteTypeFoundations.IsSeamGluing

end
