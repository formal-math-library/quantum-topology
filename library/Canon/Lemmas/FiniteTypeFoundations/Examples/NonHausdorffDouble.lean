/-
A manifold with boundary and its double, glued along the open interior.
-/
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.DoubleOrientationExists

/-!
# A compact space which looks like a manifold with boundary and is not Hausdorff

Glue a compact oriented 3-manifold `M` to its double along the open interior of `M`.  The result
is compact and connected, its boundary is that of `M`, and its interior is the double, which is
oriented compatibly with `M`.  A boundary point of `M` and its copy in the double have no
disjoint neighbourhoods.

* `FiniteTypeFoundations.exists_not_t2Space_extension`: this space.
-/

open AlgebraicTopology Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

section Glue

variable {M D : Type} [TopologicalSpace M] [TopologicalSpace D] (j : M → D) (B : Set M)

open Classical in
/-- The first space in the gluing of `M` to `D` along the complement of `B`. -/
def glueAlongCompl (x : M) : D ⊕ B :=
  if h : x ∈ B then Sum.inr ⟨x, h⟩ else Sum.inl (j x)

omit [TopologicalSpace M] [TopologicalSpace D] in
theorem glueAlongCompl_of_notMem {x : M} (h : x ∉ B) : glueAlongCompl j B x = Sum.inl (j x) :=
  dif_neg h

omit [TopologicalSpace M] [TopologicalSpace D] in
theorem glueAlongCompl_of_mem {x : M} (h : x ∈ B) : glueAlongCompl j B x = Sum.inr ⟨x, h⟩ :=
  dif_pos h

/-- The gluing of `M` to `D` along the complement of `B`: a set is open when both its traces
are. -/
abbrev glueTopology : TopologicalSpace (D ⊕ B) :=
  .coinduced (glueAlongCompl j B) inferInstance ⊔ .coinduced Sum.inl inferInstance

variable {j B}

/-- The two spaces are open in the gluing. -/
theorem isOpenEmbedding_glue (hB : IsClosed B)
    (hj : IsOpenEmbedding (j ∘ (Subtype.val : ↥Bᶜ → M))) :
    letI := glueTopology j B
    IsOpenEmbedding (glueAlongCompl j B) ∧ IsOpenEmbedding (Sum.inl : D → D ⊕ B) := by
  let := glueTopology j B
  have hopen : ∀ s : Set (D ⊕ B), IsOpen s ↔
      IsOpen (glueAlongCompl j B ⁻¹' s) ∧ IsOpen (Sum.inl ⁻¹' s) := fun s => Iff.rfl
  have hinj : Function.Injective (glueAlongCompl j B) := fun x y e => by
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · rw [glueAlongCompl_of_mem j B hx, glueAlongCompl_of_mem j B hy] at e
      exact congrArg Subtype.val (Sum.inr_injective e)
    · rw [glueAlongCompl_of_mem j B hx, glueAlongCompl_of_notMem j B hy] at e
      exact absurd e Sum.inr_ne_inl
    · rw [glueAlongCompl_of_notMem j B hx, glueAlongCompl_of_mem j B hy] at e
      exact absurd e Sum.inl_ne_inr
    · rw [glueAlongCompl_of_notMem j B hx, glueAlongCompl_of_notMem j B hy] at e
      exact congrArg Subtype.val
        (hj.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Sum.inl_injective e))
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_def.2 fun s hs => ((hopen s).1 hs).1) hinj fun V hV => ?_,
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_def.2 fun s hs => ((hopen s).1 hs).2) Sum.inl_injective fun U hU => ?_⟩
  · refine (hopen _).2 ⟨by rwa [hinj.preimage_image], ?_⟩
    have : Sum.inl ⁻¹' (glueAlongCompl j B '' V) =
        (j ∘ (Subtype.val : ↥Bᶜ → M)) '' (Subtype.val ⁻¹' V) := by
      ext d
      constructor
      · rintro ⟨x, hx, e⟩
        by_cases h : x ∈ B
        · rw [glueAlongCompl_of_mem j B h] at e
          exact absurd e Sum.inr_ne_inl
        · rw [glueAlongCompl_of_notMem j B h] at e
          exact ⟨⟨x, h⟩, hx, Sum.inl_injective e⟩
      · rintro ⟨⟨x, h⟩, hx, rfl⟩
        exact ⟨x, hx, glueAlongCompl_of_notMem j B h⟩
    rw [this]
    exact hj.isOpenMap _ (hV.preimage continuous_subtype_val)
  · refine (hopen _).2 ⟨?_, by rwa [Sum.inl_injective.preimage_image]⟩
    have : glueAlongCompl j B ⁻¹' (Sum.inl '' U) =
        Subtype.val '' ((j ∘ (Subtype.val : ↥Bᶜ → M)) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨d, hd, e⟩
        by_cases h : x ∈ B
        · rw [glueAlongCompl_of_mem j B h] at e
          exact absurd e Sum.inl_ne_inr
        · rw [glueAlongCompl_of_notMem j B h] at e
          exact ⟨⟨x, h⟩, show j x ∈ U by rw [← Sum.inl_injective e]; exact hd, rfl⟩
      · rintro ⟨⟨y, h⟩, hy, rfl⟩
        exact ⟨_, hy, (glueAlongCompl_of_notMem j B h).symm⟩
    rw [this]
    exact hB.isOpen_compl.isOpenMap_subtype_val _ (hU.preimage hj.continuous)

end Glue

variable {M : Type} [TopologicalSpace M]

/-- An orientation orients the complement of the boundary. -/
theorem exists_rOrientation_compl_boundary (o : TopManifold.Orientation 3 M) {S : Set M}
    (hS : S = manifoldInterior 3 M) :
    ∃ μ : ROrientation ℤ 3 S, ∀ p : S, (homologyAlong.map ℤ Subtype.val continuous_subtype_val
      Subtype.val_injective p 3).hom (μ.toFun p).val = localClass o p := by
  subst hS
  obtain ⟨μ, hμ⟩ := ROrientation.exists_of_isLocallyConsistent _
    (fun p => (o.toFun p).span_eq_top) (isLocallyConsistent_orientation o)
  exact ⟨μ, fun p => by rw [hμ]; exact localClass_eq o p⟩

/-- **A compact oriented space with the boundary of `M` which is not Hausdorff.**  It contains `M`
as an open subset, with the same boundary and compatible orientations. -/
theorem exists_not_t2Space_extension [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) {b : M}
    (hb : b ∈ boundary 3 M) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : ConnectedSpace X)
      (i : C(M, X)) (hi : IsOpenEmbedding i) (o' : TopManifold.Orientation 3 X),
      ¬ T2Space X ∧ boundary 3 X = i '' boundary 3 M ∧
      ∀ x ∈ manifoldInterior 3 M, i x ∈ manifoldInterior 3 X ∧
        (homologyAlong.map ℤ i i.continuous hi.injective x 3).hom (localClass o x) =
          localClass o' (i x) := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  let B := boundary 3 M
  have hB : IsClosed B := hM.isClosed_boundary
  have hdense : Dense Bᶜ := dense_compl_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
  -- the double
  obtain ⟨h₁, h₂, hc, hj⟩ := GluedCopies.isGlued_quotient hB
  let D := Quotient (GluedCopies.setoid B)
  let j₁ : M → D := fun x => Quotient.mk _ (Sum.inl x)
  let j₂ : M → D := fun x => Quotient.mk _ (Sum.inr x)
  have hD : IsClosedManifold 3 D := isClosedManifold_of_glued hM h₁ h₂ hc hj
  have : T2Space D := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have : CompactSpace D :=
    ⟨by rw [← hc]; exact (isCompact_range h₁.continuous).union (isCompact_range h₂.continuous)⟩
  have : ConnectedSpace D := connectedSpace_iff_univ.2 <| hc ▸
    (isConnected_range h₁.continuous).union
      ⟨j₁ b, ⟨b, rfl⟩, b, ((hj b b).2 ⟨rfl, hb⟩).symm⟩ (isConnected_range h₂.continuous)
  have hchart := exists_chart_of_glued hM.exists_halfSpace_chart h₁ h₂ hc hj
  have hj₁ : IsOpenEmbedding (j₁ ∘ (Subtype.val : ↥Bᶜ → M)) :=
    GluedCopies.isOpenEmbedding_comp_val h₁ h₂ hc hj
  -- the gluing
  let : TopologicalSpace (D ⊕ B) := glueTopology j₁ B
  obtain ⟨hi, hk⟩ := isOpenEmbedding_glue (j := j₁) hB hj₁
  let i : C(M, D ⊕ B) := ⟨glueAlongCompl j₁ B, hi.continuous⟩
  have hcover : range i ∪ range (Sum.inl : D → D ⊕ B) = univ := eq_univ_of_forall fun
    | Sum.inl d => Or.inr ⟨d, rfl⟩
    | Sum.inr c => Or.inl ⟨c, glueAlongCompl_of_mem j₁ B c.2⟩
  obtain ⟨x₀, hx₀⟩ := hdense.nonempty (h := ⟨b⟩)
  have : CompactSpace (D ⊕ B) :=
    ⟨by rw [← hcover]; exact (isCompact_range i.continuous).union (isCompact_range hk.continuous)⟩
  have : ConnectedSpace (D ⊕ B) := connectedSpace_iff_univ.2 <| hcover ▸
    (isConnected_range i.continuous).union
      ⟨i x₀, ⟨x₀, rfl⟩, j₁ x₀, (glueAlongCompl_of_notMem j₁ B hx₀).symm⟩
      (isConnected_range hk.continuous)
  have hbdD : ∀ d : D, Sum.inl d ∉ boundary 3 (D ⊕ B) := fun d h => by
    have h' := (mem_boundary_iff_of_isOpenEmbedding hk d).1 h
    rw [boundary_eq_empty_of_forall_exists_chart hchart] at h'
    exact h'
  have hbd : boundary 3 (D ⊕ B) = i '' B := by
    refine subset_antisymm (fun z hz => ?_) ?_
    · rcases z with d | c
      · exact absurd hz (hbdD d)
      · exact ⟨c, c.2, glueAlongCompl_of_mem j₁ B c.2⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (mem_boundary_iff_of_isOpenEmbedding hi x).2 hx
  have hint : manifoldInterior 3 (D ⊕ B) = range (Sum.inl : D → D ⊕ B) := by
    ext z
    constructor
    · intro hz
      rcases z with d | c
      · exact ⟨d, rfl⟩
      · exact absurd (hbd ▸ ⟨c, c.2, glueAlongCompl_of_mem j₁ B c.2⟩ :
          (Sum.inr c : D ⊕ B) ∈ boundary 3 (D ⊕ B)) hz
    · rintro ⟨d, rfl⟩ _
      exact hbdD d
  have : T2Space ↥(manifoldInterior 3 (D ⊕ B)) := by
    rw [hint]
    exact hk.isEmbedding.toHomeomorph.t2Space
  have : T1Space (D ⊕ B) := ⟨fun z => by
    refine isOpen_compl_iff.1 ⟨?_, ?_⟩
    · exact (Subsingleton.isClosed (subsingleton_singleton.preimage hi.injective)).isOpen_compl
    · exact (Subsingleton.isClosed (subsingleton_singleton.preimage hk.injective)).isOpen_compl⟩
  -- the orientation
  obtain ⟨μ, hμ⟩ := exists_rOrientation_compl_boundary o (S := Bᶜ)
    (Set.ext fun x => ⟨fun hx => fun {_} => hx, fun hx => hx⟩)
  obtain ⟨ν, hν₁, -⟩ := ROrientation.exists_of_glued hM.exists_halfSpace_chart h₁ h₂ hc hj
    (h₁.continuous.comp continuous_subtype_val) (h₁.injective.comp Subtype.val_injective)
    (h₂.continuous.comp continuous_subtype_val) (h₂.injective.comp Subtype.val_injective) μ
  let ρ : ClassFamily 3 D := fun d => (ν.toFun d).val
  obtain ⟨ρ', hρ'⟩ := homologyAlong.exists_family_map_eq (R := ℤ) (Sum.inl : D → D ⊕ B)
    hk.continuous hk.injective ρ
  have hu : IsOpenEmbedding (Subtype.val : ↥(univ : Set D) → D) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hu ρ
  have hfam : IsFamilyOn ρ univ := by
    refine ⟨isOpen_univ, fun d _ => ?_, ω, ν.isLocallyConsistent.of_map_eq _ hu hω,
      fun p => ?_, hω⟩
    · obtain ⟨Ψ, hΨ⟩ := hchart d
      exact ⟨Ψ.trans Homeomorph.ulift.symm.toOpenPartialHomeomorph, by simpa using hΨ⟩
    · refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hu p 3) _).1 ?_
      rw [hω]
      exact (ν.toFun p).span_eq_top
  have hcar : ∀ d ∈ (univ : Set D), Carries ρ ρ' Sum.inl d := fun d _ =>
    Carries.intro hu ⟨d, mem_univ d⟩ (hk.continuous.comp continuous_subtype_val)
      (hk.injective.comp Subtype.val_injective) (ω ⟨d, mem_univ d⟩) (hω _)
      ((homologyAlong.map_map ℤ (Subtype.val : ↥(univ : Set D) → D) hu.continuous hu.injective
        Sum.inl hk.continuous hk.injective ⟨d, mem_univ d⟩ 3 _).symm.trans
          ((congrArg _ (hω _)).trans (hρ' d)))
  have hfam' := hfam.image (hk.comp hu) hcar
  rw [image_univ, ← hint] at hfam'
  obtain ⟨o', ho'⟩ := exists_orientation_of_t2Space hfam'
  refine ⟨D ⊕ B, inferInstance, inferInstance, inferInstance, i, hi, o', fun hT => ?_, hbd,
    fun x hx => ?_⟩
  · have e : ⇑i = Sum.inl ∘ j₁ := Continuous.ext_on hdense i.continuous
      (hk.continuous.comp h₁.continuous) fun x hx => glueAlongCompl_of_notMem j₁ B hx
    exact Sum.inr_ne_inl ((glueAlongCompl_of_mem j₁ B hb).symm.trans (congrFun e b))
  · have hxB : x ∉ B := hx
    have hix : i x = Sum.inl (j₁ x) := glueAlongCompl_of_notMem j₁ B hxB
    have hmem : i x ∈ manifoldInterior 3 (D ⊕ B) := by
      rw [hix, hint]
      exact ⟨_, rfl⟩
    refine ⟨hmem, ?_⟩
    let p : ↥Bᶜ := ⟨x, hxB⟩
    let e₁ : ↥Bᶜ → D ⊕ B := Sum.inl ∘ (j₁ ∘ (Subtype.val : ↥Bᶜ → M))
    let e₂ : ↥Bᶜ → D ⊕ B := i ∘ (Subtype.val : ↥Bᶜ → M)
    have he : e₁ = e₂ := funext fun q => (glueAlongCompl_of_notMem j₁ B q.2).symm
    have h1 : (homologyAlong.map ℤ e₁ (hk.continuous.comp hj₁.continuous)
        (hk.injective.comp hj₁.injective) p 3).hom (μ.toFun p).val = ρ' (e₁ p) :=
      (homologyAlong.map_map ℤ (j₁ ∘ Subtype.val) hj₁.continuous hj₁.injective Sum.inl
        hk.continuous hk.injective p 3 _).symm.trans ((congrArg _ (hν₁ p)).trans (hρ' _))
    have h2 := (map_eq_of_funext he _ _ (i.continuous.comp continuous_subtype_val)
      (hi.injective.comp Subtype.val_injective) p (μ.toFun p).val ρ').1 h1
    rw [ho' (i x) hmem, ← hμ p]
    exact (homologyAlong.map_map ℤ (Subtype.val : ↥Bᶜ → M) continuous_subtype_val
      Subtype.val_injective i i.continuous hi.injective p 3 _).trans h2

end FiniteTypeFoundations

end
