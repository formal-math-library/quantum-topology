/-
Homeomorphisms of three-manifolds with boundary smoothed relative to a regular closed set.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothUpgrade
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Relative smoothing of homeomorphisms

A homeomorphism of compact smooth three-manifolds with boundary which is a local diffeomorphism
near a closed set containing the boundary is isotopic, relative to this set, to a diffeomorphism
which agrees with it there.  So questions about a submanifold up to diffeomorphism only need
homeomorphisms which are smooth near it.

## Main results

* `DefectTQFT.exists_diffeomorph_rel`: the diffeomorphism, with the isotopy.
* `DefectTQFT.preserves_of_meets_components`: it preserves orientation if it does so at a point
  in every component.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

omit [CompactSpace N] in
/-- **Relative smoothing.**  A homeomorphism which is a local diffeomorphism at the points of a
closed set `A` containing the boundary becomes, after an isotopy that fixes a neighbourhood of
`A`, a diffeomorphism. -/
theorem exists_diffeomorph_rel (e : M ≃ₜ N) {A : Set M} (hA : IsClosed A)
    (hbd : (𝓡∂ 3).boundary M ⊆ A)
    (hreg : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ e x) :
    ∃ (d : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N) (T : M ≃ₜ M),
      Canon.IsIsotopicToIdRel A T ∧ (∀ x, d x = e (T x)) ∧
        ∀ x ∈ A, (d : M → N) =ᶠ[𝓝 x] e := by
  set O : Set M := {x | IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ e x} with hOdef
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨Φ, hxΦ, he⟩ := hx
    exact mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun z hz => ⟨Φ, hz, he⟩
  obtain ⟨X, _, _, _, _, ιM, hιM, hιMe, hιMr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) M
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨Y, _, _, _, _, ιN, hιN, hιNe, hιNr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) N
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have hint : ∀ {x : M}, x ∈ range ιM ↔ x ∉ (𝓡∂ 3).boundary M := fun {x} => by
    rw [hιMr, ← ModelWithCorners.compl_boundary, mem_compl_iff]
  have hint' : ∀ {y : N}, y ∈ range ιN ↔ y ∉ (𝓡∂ 3).boundary N := fun {y} => by
    rw [hιNr, ← ModelWithCorners.compl_boundary, mem_compl_iff]
  have hrange : range (e ∘ ιM) = range ιN := ext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [range_comp, e.injective.mem_set_image, hint, hint',
      Manifold3.mem_boundary_iff_of_homeomorph]
  let f : X ≃ₜ Y := (e.isOpenEmbedding.comp hιMe).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hιNe.isEmbedding.toHomeomorph.symm)
  have hf : ∀ x, ιN (f x) = e (ιM x) := fun x =>
    congrArg Subtype.val (hιNe.isEmbedding.toHomeomorph.apply_symm_apply _)
  obtain ⟨O₁, hO₁, hA₁, hO₁O⟩ := normal_exists_closure_subset hA hO hreg
  obtain ⟨O₂, hO₂, hA₂, hO₂O₁⟩ := normal_exists_closure_subset hA hO₁ hA₁
  have hcpt : ∀ W : Set M, IsOpen W → A ⊆ W → IsCompact (ιM ⁻¹' Wᶜ) :=
    fun W hW hAW => hιMe.isInducing.isCompact_preimage' hW.isClosed_compl.isCompact
      fun p hp => hint.2 fun h => hp (hAW (hbd h))
  have hK : ιM ⁻¹' closure O₁ ⊆ Canon.Smoothing.regularSet f := fun x hx =>
    (hιN (f x)).of_comp f.continuous.continuousAt
      (((hιM x).comp (K := 𝓡∂ 3) (P := N) (hO₁O hx)).congr_of_eventuallyEq
        (Eventually.of_forall hf))
  obtain ⟨φ, hφ, -, hφreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (hcpt O₁ hO₁ hA₁) (isClosed_closure.preimage hιMe.continuous) hK
    (U := ιM ⁻¹' (closure O₂)ᶜ) (isClosed_closure.isOpen_compl.preimage hιMe.continuous)
    fun x hx h => hx (hO₂O₁ h)
  obtain ⟨T, hT, hTj, hTout⟩ := hφ.exists_extend hιMe (hcpt O₂ hO₂ hA₂)
    fun x hx => .inl fun h => hx fun h' => h (subset_closure h')
  have hcl : IsClosed (ιM '' (ιM ⁻¹' O₂ᶜ)) :=
    ((hcpt O₂ hO₂ hA₂).image hιMe.continuous).isClosed
  have hnear : ∀ x ∈ A, ∀ᶠ z in 𝓝 x, T z = z := fun x hx => by
    filter_upwards [hcl.isOpen_compl.mem_nhds (x := x)
      (by rintro ⟨y, hy, rfl⟩; exact hy (hA₂ hx))] with z hz
    exact hTout z hz
  have hall : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (T.trans e) := fun x => by
    by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · refine (hreg x (hbd hx)).congr_of_eventuallyEq ?_
      filter_upwards [hnear x (hbd hx)] with z hz
      exact congrArg e hz
    · obtain ⟨y, rfl⟩ := hint.2 hx
      refine (hιM y).of_comp_right ?_
      have hy : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans f) y := hφreg (by
        by_cases h : ιM y ∈ O₁
        · exact .inr (subset_closure h)
        · exact .inl h)
      refine (hy.comp (K := 𝓡∂ 3) (P := N) (hιN _)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      show e (T (ιM z)) = ιN (f (φ z))
      rw [hTj, hf]
  refine ⟨hall.diffeomorphOfBijective (T.trans e).bijective, T,
    ⟨?_, fun x => rfl, fun x hx => ?_⟩⟩
  · obtain ⟨F, hF, hF0, hF1, hFA⟩ := hT
    refine ⟨F, hF, hF0, hF1, fun s x hx => hFA s x (.inl ?_)⟩
    rintro ⟨y, hy, rfl⟩
    exact hy (hA₂ hx)
  · filter_upwards [hnear x hx] with z hz
    exact congrArg e hz

omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] in
/-- A local diffeomorphism which preserves orientation at a point in every component preserves
orientation. -/
theorem preserves_of_meets_components {o : Manifold.Orientation (𝓡∂ 3) M}
    {o' : Manifold.Orientation (𝓡∂ 3) N} {d : M → N}
    (hd : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ d)
    (h : ∀ x, ∃ y ∈ connectedComponent x, o.PreservesAt o' d y) : o.Preserves o' d := by
  have hopen : IsOpen {x | o.PreservesAt o' d x} :=
    isOpen_iff_eventually.2 fun x hx => hx.eventually ((hd x).contMDiffAt.of_le (by simp))
  have hclosed : IsClosed {x | o.PreservesAt o' d x} :=
    isClosed_of_closure_subset fun x hx =>
      Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (hd x) hx
  intro x
  obtain ⟨y, hy, hyd⟩ := h x
  exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hyd
    (connectedComponent_eq hy ▸ mem_connectedComponent)

end DefectTQFT
