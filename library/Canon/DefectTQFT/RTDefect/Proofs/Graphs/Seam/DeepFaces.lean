/-
The deep faces of a shadow replaced inside a box.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Lemmas.FieldTheoryResults.RTDefect.Seam.BoxFaces

/-!
# Deep faces after a replacement

Beyond the depth `1` of a collar the sheet is an open surface without boundary, and the faces of a
set through the line of depth `1` are the components there.  So discs stay discs when the set is
replaced inside a box beyond that line.

## Main results

* `FieldTheoryResults.RTDefect.mem_shadow_of_depth_eq_one`: shifted boundaries lie on their shadows.
* `FieldTheoryResults.RTDefect.hasDiscFaces_of_replaced`: the faces stay discs.
* `FieldTheoryResults.RTDefect.hasDiscFaces_of_shadow_eq`: the same for a splice in an open box.
-/

open Set Function Topology CategoryTheory MonoidalCategory DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} [IsEmpty X.Bulk]

/-- Without bulk insertions the line of depth `1` of a shifted boundary lies on the shadow. -/
theorem mem_shadow_of_depth_eq_one {N : Network X} {d : X.carrier → ℝ} {π : X.carrier → X.carrier}
    (h : N.IsShiftedBoundary d π) {x : X.carrier} (hx : d x = 1) : x ∈ N.shadow := by
  rcases h.1 x hx with ⟨r, -, hr⟩ | ⟨c, -, hc⟩
  · exact Or.inr (mem_iUnion₂.2 ⟨r, fun p => isEmptyElim p, hr⟩)
  · exact Or.inl (mem_iUnion.2 ⟨c, hc⟩)

/-- Without bulk insertions shadows are closed. -/
theorem isClosed_shadow (N : Network X) : IsClosed N.shadow := by
  have h : N.shadow = N.trace := by
    refine congrArg (_ ∪ ·) (iUnion_congr fun r => ?_)
    simp [Network.IsPlanar]
  exact h ▸ N.isClosed_trace

end

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Points of the model half plane off its edge lie in a plane. -/
theorem exists_openPartialHomeomorph_halfSpace :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 2) ℂ,
      e.source = {q | 0 < q.1 0} := by
  let h : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := 𝓡∂ 2
      invFun := (𝓡∂ 2).symm
      source := {q | 0 < q.1 0}
      target := {v | 0 < v 0}
      map_source' := fun q hq => hq
      map_target' := fun v hv => by
        have hv' : v ∈ range (𝓡∂ 2) := by
          rw [range_modelWithCornersEuclideanHalfSpace]
          exact (show (0 : ℝ) < v 0 from hv).le
        show 0 < (𝓡∂ 2) ((𝓡∂ 2).symm v) 0
        rw [(𝓡∂ 2).right_inv hv']
        exact hv
      left_inv' := fun q _ => (𝓡∂ 2).left_inv q
      right_inv' := fun v hv => (𝓡∂ 2).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact (show (0 : ℝ) < v 0 from hv).le)
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := (𝓡∂ 2).continuous.continuousOn
      continuousOn_invFun := (𝓡∂ 2).continuous_symm.continuousOn }
  exact ⟨h.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    by simp [h]⟩

/-- The open part beyond depth `1` has charts to the plane. -/
theorem hasPlaneCharts_deep {d : X → ℝ} (hd : IsBoundaryDefining d) :
    Port.HasPlaneCharts {x | 1 < d x} := by
  intro x
  let U : TopologicalSpace.Opens X := ⟨{x | 1 < d x},
    isOpen_lt continuous_const hd.contMDiff.continuous⟩
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_halfSpace
  have hint : (𝓡∂ 2).IsInteriorPoint x.1 := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have h0 := (hd.eq_zero_iff x.1).2 hb
    have h1 : 1 < d x.1 := x.2
    linarith
  have hq : 0 < (chartAt (EuclideanHalfSpace 2) x.1 x.1).1 0 := by
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at hint
    exact hint
  have : Nonempty U := ⟨x⟩
  exact ⟨((U.openPartialHomeomorphSubtypeCoe this).trans
    ((chartAt (EuclideanHalfSpace 2) x.1).trans e)), by
      simp only [OpenPartialHomeomorph.trans_source,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage,
        mem_inter_iff, he]
      exact ⟨mem_chart_source _ x.1, hq⟩⟩

/-- **Deep faces stay discs** when a set through the line of depth `1` is replaced inside a box
beyond it, whose margin both sets cross in the same vertical lines through its bases only, by a
set which is connected inside. -/
theorem hasDiscFaces_of_replaced [T2Space X] {d : X → ℝ} (hd : IsBoundaryDefining d)
    {g : ℝ × ℝ → X} (hg : IsOpenEmbedding g) (hdeep : ∀ q, 1 < d (g q))
    {S S' : Set X} (hS : IsClosed S) (hS' : IsClosed S')
    (hline : ∀ x, d x = 1 → x ∈ S) (hfaces : HasDiscFaces d S)
    {a b c e δ : ℝ} (hab : a < b) (hce : c < e) (hδ : 0 < δ)
    (hout : S \ g '' (Ioo a b ×ˢ Ioo c e) = S' \ g '' (Ioo a b ×ˢ Ioo c e))
    (hside : ∀ q : ℝ × ℝ, q.1 ≤ a + δ ∨ b - δ ≤ q.1 → g q ∉ S ∪ S')
    {lo hi : Finset ℝ}
    (hlo : ∀ q : ℝ × ℝ, q.2 ∈ Icc (c - δ) (c + δ) →
      (g q ∈ S ↔ q.1 ∈ lo) ∧ (g q ∈ S' ↔ q.1 ∈ lo))
    (hhi : ∀ q : ℝ × ℝ, q.2 ∈ Icc (e - δ) (e + δ) →
      (g q ∈ S ↔ q.1 ∈ hi) ∧ (g q ∈ S' ↔ q.1 ∈ hi))
    (hne : (lo ∪ hi).Nonempty)
    (hconn : IsConnected (g ⁻¹' S' ∩ Icc a b ×ˢ Icc c e)) :
    HasDiscFaces d S' := by
  have hdc : Continuous d := hd.contMDiff.continuous
  set Y : Set X := {x | 1 < d x}
  have hY : IsOpen Y := isOpen_lt continuous_const hdc
  have hline' : ∀ x, d x = 1 → x ∈ S' := fun x hx =>
    (hout.subset ⟨hline x hx, fun ⟨q, _, h⟩ => (hdeep q).ne' (h ▸ hx)⟩).1
  -- the deep faces of a set through the line are those in the open part
  have key : ∀ (T : Set X), (∀ x, d x = 1 → x ∈ T) → ∀ y : Y, y.1 ∉ T →
      Nonempty (connectedComponentIn (Subtype.val ⁻¹' T : Set Y)ᶜ y ≃ₜ
        connectedComponentIn Tᶜ y.1) := by
    intro T hT y hy
    have hsub : connectedComponentIn Tᶜ y.1 ⊆ Y := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hY
        (isOpen_lt hdc (continuous_const (y := (1 : ℝ)))) (disjoint_left.2 fun z h1 h2 =>
          lt_irrefl (1 : ℝ) (LT.lt.trans h1 h2)) (fun z hz => ?_)
        ⟨y.1, mem_connectedComponentIn hy, y.2⟩
      rcases lt_trichotomy (d z) 1 with h | h | h
      exacts [Or.inr h, absurd (hT z h) (connectedComponentIn_subset _ _ hz), Or.inl h]
    refine ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_)⟩
    refine Subset.antisymm ?_ fun z hz => ⟨⟨z, hsub hz⟩, ?_, rfl⟩
    · exact (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hy, rfl⟩
        (by
          rintro _ ⟨w, hw, rfl⟩
          have h := connectedComponentIn_subset _ _ hw
          exact h)
    · have hp : IsPreconnected ((Subtype.val : Y → X) ⁻¹' connectedComponentIn Tᶜ y.1) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 hsub]
        exact isPreconnected_connectedComponentIn
      exact hp.subset_connectedComponentIn (mem_connectedComponentIn hy)
        (fun w hw => connectedComponentIn_subset Tᶜ y.1 hw) hz
  set g₁ : ℝ × ℝ → Y := fun q => ⟨g q, hdeep q⟩
  have hg₁ : IsOpenEmbedding g₁ :=
    IsOpenEmbedding.of_comp g₁ hY.isOpenEmbedding_subtypeVal hg
  have himg : ∀ s : Set (ℝ × ℝ), g₁ '' s = (Subtype.val : Y → X) ⁻¹' (g '' s) := fun s => by
    refine Set.ext fun y => ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, congrArg Subtype.val e⟩,
      fun ⟨q, hq, e⟩ => ⟨q, hq, Subtype.ext e⟩⟩
  intro x hx hxd
  obtain ⟨φ⟩ := key S' hline' ⟨x, hxd⟩ hx
  obtain ⟨ψ⟩ := nonempty_homeomorph_replacedFace (hasPlaneCharts_deep hd) hg₁
    (hS.preimage continuous_subtype_val) (hS'.preimage continuous_subtype_val)
    (fun y hy => by
      obtain ⟨φ₀⟩ := key S hline y hy
      obtain ⟨ψ₀⟩ := hfaces y.1 hy y.2
      exact ⟨φ₀.trans ψ₀⟩)
    hab hce hδ (by rw [himg, ← preimage_sdiff, ← preimage_sdiff, hout]) hside hlo hhi hne hconn
    ⟨x, hxd⟩ hx
  exact ⟨φ.symm.trans ψ⟩

/-- A continuous injection of the plane beyond the depth `1` is an open embedding. -/
theorem isOpenEmbedding_of_deep {d : X → ℝ} (hd : IsBoundaryDefining d) {g : ℝ × ℝ → X}
    (hg : Continuous g) (hi : Injective g) (hdeep : ∀ q, 1 < d (g q)) : IsOpenEmbedding g := by
  set e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  refine .of_continuous_injective_isOpenMap hg hi fun V hV => ?_
  have hopen : IsOpen ((fun z => (⟨g (e z), hdeep (e z)⟩ : {x | 1 < d x})) '' (e ⁻¹' V)) :=
    Port.isOpen_image_of_planeCharts Port.hasPlaneCharts_plane (hasPlaneCharts_deep hd)
      (hV.preimage e.continuous) ((hg.comp e.continuous).subtype_mk _).continuousOn
      (Injective.injOn fun z z' h => e.injective (hi (congrArg Subtype.val h)))
  have := (isOpen_lt continuous_const hd.contMDiff.continuous).isOpenMap_subtype_val _ hopen
  rw [image_image] at this
  convert this using 1
  exact Set.ext fun x => ⟨fun ⟨q, hq, h⟩ => ⟨e.symm q, by simpa using hq, by simpa using h⟩,
    fun ⟨z, hz, h⟩ => ⟨e z, hz, h⟩⟩

/-- **Deep faces after a splice.**  Inside the open box over `(a, b)` and `(c, e)` the set `S'` is
`F`, outside it is `S`; next to the bases the lines agree, along the sides there is nothing. -/
theorem hasDiscFaces_of_shadow_eq [T2Space X] {d : X → ℝ} (hd : IsBoundaryDefining d)
    {g : ℝ × ℝ → X} (hg : Continuous g) (hi : Injective g) (hdeep : ∀ q, 1 < d (g q))
    {S F S' : Set X} (hS : IsClosed S) (hS' : IsClosed S')
    (hline : ∀ x, d x = 1 → x ∈ S) (hfaces : HasDiscFaces d S)
    {a b c e δ : ℝ} (hab : a < b) (hce : c < e) (hδ : 0 < δ)
    (heq : S' = F ∩ g '' (Ioo a b ×ˢ Ioo c e) ∪ S \ g '' (Ioo a b ×ˢ Ioo c e))
    (hside : ∀ q : ℝ × ℝ, q.1 ≤ a + δ ∨ b - δ ≤ q.1 →
      g q ∉ S ∧ (q ∈ Ioo a b ×ˢ Ioo c e → g q ∉ F))
    {lo top : Finset ℝ}
    (hlo : ∀ q : ℝ × ℝ, q.2 ∈ Icc (c - δ) (c + δ) →
      (g q ∈ S ↔ q.1 ∈ lo) ∧ (q ∈ Ioo a b ×ˢ Ioo c e → (g q ∈ F ↔ q.1 ∈ lo)))
    (htop : ∀ q : ℝ × ℝ, q.2 ∈ Icc (e - δ) (e + δ) →
      (g q ∈ S ↔ q.1 ∈ top) ∧ (q ∈ Ioo a b ×ˢ Ioo c e → (g q ∈ F ↔ q.1 ∈ top)))
    (hne : (lo ∪ top).Nonempty)
    (hconn : IsConnected (g ⁻¹' S' ∩ Icc a b ×ˢ Icc c e)) :
    HasDiscFaces d S' := by
  have hmem : ∀ q, g q ∈ S' ↔ (q ∈ Ioo a b ×ˢ Ioo c e ∧ g q ∈ F) ∨
      (q ∉ Ioo a b ×ˢ Ioo c e ∧ g q ∈ S) := fun q => by
    rw [heq]
    simp only [mem_union, mem_inter_iff, mem_sdiff, hi.mem_set_image]
    tauto
  have hband : ∀ (q : ℝ × ℝ) (m : Finset ℝ), ((g q ∈ S ↔ q.1 ∈ m) ∧
      (q ∈ Ioo a b ×ˢ Ioo c e → (g q ∈ F ↔ q.1 ∈ m))) →
      (g q ∈ S ↔ q.1 ∈ m) ∧ (g q ∈ S' ↔ q.1 ∈ m) := fun q m ⟨h1, h2⟩ => by
    refine ⟨h1, ?_⟩
    rw [hmem]
    by_cases hb : q ∈ Ioo a b ×ˢ Ioo c e
    · simp [hb, h2 hb]
    · simp [hb, h1]
  refine hasDiscFaces_of_replaced hd (isOpenEmbedding_of_deep hd hg hi hdeep) hdeep hS hS'
    hline hfaces hab hce hδ ?_ (fun q hq => ?_) (fun q hq => hband q lo (hlo q hq))
    (fun q hq => hband q top (htop q hq)) hne hconn
  · rw [heq, union_sdiff_distrib, sdiff_eq_empty.2 inter_subset_right, empty_union,
      sdiff_idem]
  · obtain ⟨h1, h2⟩ := hside q hq
    rintro (h | h)
    · exact h1 h
    · rcases (hmem q).1 h with ⟨hb, hF⟩ | ⟨-, hS⟩
      exacts [h2 hb hF, h1 hS]

end FieldTheoryResults.RTDefect

end
