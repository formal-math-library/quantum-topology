import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Geometry.Manifold.Corners.CriticalPoint.Sanity
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set
open scoped Manifold ContDiff Topology

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace CornerAtlas

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
  [ChartedSpace (EuclideanQuadrant m) X] [ChartedSpace (EuclideanQuadrant m) Y]

/-- A map smooth for corner atlases in the extension form (`CornerAtlas.IsSmoothMap`) is smooth in
Mathlib's sense (`ContMDiff` on the model `ℝ^m_+`, smoothness within the quadrant), where the
atlases are the charted spaces' own. The converse needs Seeley's extension theorem, which Mathlib
lacks; it is not claimed here.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-diffeomorphism-of-n-manifolds. -/
theorem contMDiff_of_isSmoothMap (A : CornerAtlas X m) (B : CornerAtlas Y m)
    (hA : A.charts = atlas _ X) (hB : B.charts = atlas _ Y) {f : X → Y}
    (h : A.IsSmoothMap B f) : ContMDiff (𝓠 m) (𝓠 m) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨h.1.continuousAt, ?_⟩
  set φ := _root_.chartAt (EuclideanQuadrant m) x
  set ψ := _root_.chartAt (EuclideanQuadrant m) (f x)
  have hφ : φ ∈ A.charts := hA ▸ chart_mem_atlas _ x
  have hψ : ψ ∈ B.charts := hB ▸ chart_mem_atlas _ (f x)
  obtain ⟨W, g, hW, hS, hg, hgf⟩ := h.2 φ hφ ψ hψ
  have hxS : φ x ∈ φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) := by
    refine ⟨φ.map_source (mem_chart_source _ x), ?_⟩
    rw [mem_preimage, φ.left_inv (mem_chart_source _ x)]
    exact mem_chart_source _ (f x)
  have hSn : φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) ∈ 𝓝 (φ x) := by
    refine Filter.inter_mem (φ.open_target.mem_nhds hxS.1) ?_
    refine (φ.continuousAt_symm hxS.1).preimage_mem_nhds ?_
    rw [φ.left_inv (mem_chart_source _ x)]
    exact h.1.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source _ (f x)))
  have hN : (𝓠 m).symm ⁻¹' (φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)) ∈
      𝓝 (extChartAt (𝓠 m) x x) := by
    refine (𝓠 m).continuous_symm.continuousAt.preimage_mem_nhds ?_
    rw [extChartAt_coe, Function.comp_apply, (𝓠 m).left_inv]
    exact hSn
  have hgx : ContDiffAt ℝ ∞ g (extChartAt (𝓠 m) x x) :=
    hg.contDiffAt (hW.mem_nhds (hS ⟨φ x, hxS, rfl⟩))
  refine hgx.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with z hz hzr
    have hz' : ((𝓠 m).symm z).1 = z := (𝓠 m).right_inv hzr
    simp only [extChartAt_coe, extChartAt_coe_symm, Function.comp_apply]
    conv_rhs => rw [← hz']
    exact (hgf _ hz).symm
  · simp only [extChartAt_coe, extChartAt_coe_symm, Function.comp_apply,
      ModelWithCorners.left_inv]
    exact (hgf _ hxS).symm

end CornerAtlas

namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- One direction of the comparison of compatibility forms: if the transition `ψ ∘ φ⁻¹` is the
restriction to `ℝ^m_+` of a diffeomorphism `G` between open subsets of `ℝ^m` (the source of the
transition being the trace of the source of `G` on the quadrant), then `φ` and `ψ` are compatible
in the extension form (`G` and `G⁻¹` are the two extensions). The converse needs the inverse
function theorem near a closed embedded set; it is not claimed here.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
theorem cornerCompatible_of_exists_diffeo {φ ψ : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (h : ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      Subtype.val ⁻¹' G.source = (φ.symm.trans ψ).source ∧
      ∀ y ∈ (φ.symm.trans ψ).source, G y.1 = (φ.symm.trans ψ y).1) :
    φ.CornerCompatible ψ := by
  obtain ⟨G, hG, hGs, hsrc, hval⟩ := h
  refine ⟨⟨G.source, G, G.open_source, ?_, hG, hval⟩,
    ⟨G.target, G.symm, G.open_target, ?_, hGs, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hsrc] at hy
    exact hy
  · rintro _ ⟨z, hz, rfl⟩
    simp only [trans_source, symm_source, mem_inter_iff, mem_preimage] at hz
    have hy : φ (ψ.symm z) ∈ (φ.symm.trans ψ).source := by
      simp only [trans_source, symm_source, mem_inter_iff, mem_preimage]
      exact ⟨φ.map_source hz.2, by rw [φ.left_inv hz.2]; exact ψ.map_target hz.1⟩
    have hw : (φ (ψ.symm z)).1 ∈ G.source := by
      rw [← hsrc] at hy
      exact hy
    have hGw := hval _ hy
    rw [coe_trans, Function.comp_apply, φ.left_inv hz.2, ψ.right_inv hz.1] at hGw
    rw [← hGw]
    exact G.map_source hw
  · intro z hz
    simp only [trans_source, symm_source, mem_inter_iff, mem_preimage] at hz
    have hy : φ (ψ.symm z) ∈ (φ.symm.trans ψ).source := by
      simp only [trans_source, symm_source, mem_inter_iff, mem_preimage]
      exact ⟨φ.map_source hz.2, by rw [φ.left_inv hz.2]; exact ψ.map_target hz.1⟩
    have hw : (φ (ψ.symm z)).1 ∈ G.source := by
      rw [← hsrc] at hy
      exact hy
    have hGw := hval _ hy
    rw [coe_trans, Function.comp_apply, φ.left_inv hz.2, ψ.right_inv hz.1] at hGw
    rw [← hGw, G.left_inv hw]
    rfl

end OpenPartialHomeomorph

namespace CriticalPointFurtherChecks

open CriticalPointSanity

/-- The atlas `{x ↦ x²}` of `ℝ^1_+` and the identity atlas define different smooth structures with
corners. Equivalent atlases share the property that, around each point of the target of each
chart, the inverse of the chart has a `C^∞` extension on an open subset of `ℝ^1` (a local
property, carried through a chart of the other atlas at the point), so it is a property of the
class; the identity atlas has it, the atlas `{x ↦ x²}` does not (`√` has no `C^∞` extension
around `0`).
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
theorem sqAtlas_smoothStructure_ne : sqAtlas.smoothStructure ≠ (reflAtlas 1).smoothStructure := by
  classical
  let P : CornerAtlas (EuclideanQuadrant 1) 1 → Prop := fun A =>
    ∀ φ ∈ A.charts, ∀ y ∈ φ.target, ∃ (W : Set (EuclideanSpace ℝ (Fin 1)))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsOpen W ∧ y.1 ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
        ∀ z ∈ φ.target, z.1 ∈ W → g z.1 = (φ.symm z).1
  have transfer : ∀ A B : CornerAtlas (EuclideanQuadrant 1) 1,
      (∀ φ ∈ A.charts, ∀ ψ ∈ B.charts,
        EuclideanQuadrant.SmoothOnSubset (φ.symm.trans ψ).source (φ.symm.trans ψ)) →
      P B → P A := by
    intro A B hAB hPB φ hφ y hy
    obtain ⟨ψ, hψ, hx⟩ := B.exists_mem_source (φ.symm y)
    obtain ⟨W₂, g₂, hW₂, hy₂, hg₂, hgf₂⟩ := hPB ψ hψ (ψ (φ.symm y)) (ψ.map_source hx)
    obtain ⟨W₁, g₁, hW₁, hS₁, hg₁, hgf₁⟩ := hAB φ hφ ψ hψ
    obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.1 (φ.symm.trans ψ).open_source
    have hyT : y ∈ (φ.symm.trans ψ).source := by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage]
      exact ⟨hy, hx⟩
    refine ⟨(W₁ ∩ g₁ ⁻¹' W₂) ∩ O, g₂ ∘ g₁,
      (hg₁.continuousOn.isOpen_inter_preimage hW₁ hW₂).inter hO, ⟨⟨hS₁ ⟨y, hyT, rfl⟩, ?_⟩, ?_⟩,
      ?_, ?_⟩
    · rw [mem_preimage, hgf₁ y hyT]
      exact hy₂
    · rw [← hOT] at hyT
      exact hyT
    · exact hg₂.comp (hg₁.mono fun w hw => hw.1.1) fun w hw => hw.1.2
    · intro z hz hzW
      have hzT : z ∈ (φ.symm.trans ψ).source := by
        rw [← hOT]
        exact hzW.2
      have hz₁ := hgf₁ z hzT
      have hzψ : φ.symm z ∈ ψ.source := by
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hzT
        exact hzT.2
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hz₁
      have hW : (ψ (φ.symm z)).1 ∈ W₂ := by
        rw [← hz₁]
        exact hzW.1.2
      rw [Function.comp_apply, hz₁, hgf₂ _ (ψ.map_source hzψ) hW, ψ.left_inv hzψ]
  let Pq : SmoothCornerStructure (EuclideanQuadrant 1) 1 → Prop :=
    Quot.lift P fun A B hAB => propext
      ⟨transfer B A fun φ hφ ψ hψ => (hAB ψ hψ φ hφ).2,
        transfer A B fun φ hφ ψ hψ => (hAB φ hφ ψ hψ).1⟩
  have hrefl : P (reflAtlas 1) := by
    intro φ hφ y _
    change φ = OpenPartialHomeomorph.refl _ at hφ
    subst hφ
    exact ⟨univ, id, isOpen_univ, mem_univ _, contDiffOn_id, fun z _ _ => rfl⟩
  have hsq : ¬P sqAtlas := by
    intro hP
    obtain ⟨W, g, hW, h0, hg, hgf⟩ := hP _ rfl 0 (mem_univ _)
    let g' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun v =>
      if v ∈ W then g v else EuclideanSpace.single 0 √(v 0)
    refine not_smooth_extension_sqrt (g := g') hW h0 (hg.congr fun v hv => if_pos hv) fun y => ?_
    by_cases hy : y.1 ∈ W
    · change (if y.1 ∈ W then g y.1 else _) 0 = _
      rw [if_pos hy, hgf y (mem_univ _) hy]
      exact quadrantPt_apply _ (Real.sqrt_nonneg _)
    · change (if y.1 ∈ W then g y.1 else _) 0 = _
      rw [if_neg hy]
      simp
  intro heq
  have h2 : Pq sqAtlas.smoothStructure = Pq (reflAtlas 1).smoothStructure := congrArg Pq heq
  change P sqAtlas = P (reflAtlas 1) at h2
  exact hsq (h2 ▸ hrefl)

open TopologicalSpace in
/-- Transitions compose through an atlas: if every transition from `φ` into a chart of `B`, and
every transition from a chart of `B` into `χ`, is smooth in the extension form, so is the
transition from `φ` into `χ`. Near each point the two extensions compose (through a chart of `B`
at that point); the local extensions are glued by a smooth partition of unity on an open subset
of `ℝ^m`. A helper of `CornerAtlas.isEquivalent_equivalence`.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered (auxiliary).
Catalogue: qt-def-manifold-with-corners. -/
theorem smoothOnSubset_trans_of_atlas {X : Type*} [TopologicalSpace X] {m : ℕ}
    {φ χ : OpenPartialHomeomorph X (EuclideanQuadrant m)} (B : CornerAtlas X m)
    (h₁ : ∀ ψ ∈ B.charts,
      EuclideanQuadrant.SmoothOnSubset (φ.symm.trans ψ).source (φ.symm.trans ψ))
    (h₂ : ∀ ψ ∈ B.charts,
      EuclideanQuadrant.SmoothOnSubset (ψ.symm.trans χ).source (ψ.symm.trans χ)) :
    EuclideanQuadrant.SmoothOnSubset (φ.symm.trans χ).source (φ.symm.trans χ) := by
  classical
  have hloc : ∀ s : (φ.symm.trans χ).source, ∃ (N : Set (EuclideanSpace ℝ (Fin m)))
      (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      IsOpen N ∧ s.1.1 ∈ N ∧ ContDiffOn ℝ ∞ g N ∧
        ∀ s' ∈ (φ.symm.trans χ).source, s'.1 ∈ N → g s'.1 = ((φ.symm.trans χ) s').1 := by
    rintro ⟨s, hs⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hs
    obtain ⟨ψ, hψ, hx⟩ := B.exists_mem_source (φ.symm s)
    obtain ⟨W₁, g₁, hW₁, hS₁, hg₁, hgf₁⟩ := h₁ ψ hψ
    obtain ⟨W₂, g₂, hW₂, hS₂, hg₂, hgf₂⟩ := h₂ ψ hψ
    obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.1 (φ.symm.trans ψ).open_source
    have hsT : s ∈ (φ.symm.trans ψ).source := by
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage]
      exact ⟨hs.1, hx⟩
    have key : ∀ s' ∈ (φ.symm.trans χ).source, s' ∈ (φ.symm.trans ψ).source →
        g₁ s'.1 = (ψ (φ.symm s')).1 ∧ ψ (φ.symm s') ∈ (ψ.symm.trans χ).source := by
      intro s' hs' hs'T
      have h1 := hgf₁ s' hs'T
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply] at h1
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] at hs' hs'T ⊢
      refine ⟨h1, ψ.map_source hs'T.2, ?_⟩
      rw [ψ.left_inv hs'T.2]
      exact hs'.2
    refine ⟨(W₁ ∩ g₁ ⁻¹' W₂) ∩ O, g₂ ∘ g₁,
      (hg₁.continuousOn.isOpen_inter_preimage hW₁ hW₂).inter hO, ⟨⟨hS₁ ⟨s, hsT, rfl⟩, ?_⟩, ?_⟩,
      hg₂.comp (hg₁.mono fun w hw => hw.1.1) (fun w hw => hw.1.2), ?_⟩
    · rw [mem_preimage, (key s ⟨hs.1, hs.2⟩ hsT).1]
      exact hS₂ ⟨_, (key s ⟨hs.1, hs.2⟩ hsT).2, rfl⟩
    · rw [← hOT] at hsT
      exact hsT
    · intro s' hs' hs'N
      have hs'T : s' ∈ (φ.symm.trans ψ).source := by
        rw [← hOT]
        exact hs'N.2
      obtain ⟨k₁, k₂⟩ := key s' hs' hs'T
      rw [Function.comp_apply, k₁, hgf₂ _ k₂, OpenPartialHomeomorph.coe_trans,
        Function.comp_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        ψ.left_inv]
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] at hs'T
      exact hs'T.2
  choose N g hN hsN hg hgv using hloc
  let U : Opens (EuclideanSpace ℝ (Fin m)) := ⟨⋃ s, N s, isOpen_iUnion hN⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let t : U → Set (EuclideanSpace ℝ (Fin m)) := fun y =>
    {v | ∀ s ∈ (φ.symm.trans χ).source, s.1 = y.1 → v = ((φ.symm.trans χ) s).1}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y a ha b hb μ ν _ _ hμν s hs hsy
    rw [ha s hs hsy, hb s hs hsy, ← add_smul, hμν, one_smul]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (n := ⊤) ht fun y => by
      obtain ⟨s₀, hy⟩ := mem_iUnion.1 y.2
      refine ⟨Subtype.val ⁻¹' N s₀, ((hN s₀).preimage continuous_subtype_val).mem_nhds hy,
        fun z => g s₀ z.1, ?_, ?_⟩
      · exact (hg s₀).contMDiffOn.comp contMDiff_subtype_val.contMDiffOn fun z hz => hz
      · intro z hz s hs hsz
        change g s₀ z.1 = _
        rw [← hsz]
        exact hgv s₀ s hs (hsz ▸ hz)
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun v =>
    if h : v ∈ U then G ⟨v, h⟩ else 0
  have hFG : (fun x : U => F x) = G := by
    funext x
    simp only [F, dif_pos x.2]
  refine ⟨U, F, U.isOpen, ?_, fun v hv => ?_, fun s hs => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hsN ⟨s, hs⟩⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (fun x : U => F x) ⟨v, hv⟩ := by
      rw [hFG]
      exact G.contMDiff _
    exact (contMDiffAt_subtype_iff.1 h1).contDiffAt.contDiffWithinAt
  · have hsU : s.1 ∈ U := mem_iUnion.2 ⟨⟨s, hs⟩, hsN ⟨s, hs⟩⟩
    simp only [F, dif_pos hsU]
    exact hG ⟨s.1, hsU⟩ s hs rfl

end CriticalPointFurtherChecks

namespace CornerAtlas

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Equivalence of corner atlases (`CornerAtlas.IsEquivalent`) is an equivalence
relation. Transitivity glues local extensions of the transitions by a smooth partition of unity
on an open subset of `ℝ^m`; no hypothesis on `X` is needed.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
theorem isEquivalent_equivalence : Equivalence (CornerAtlas.IsEquivalent (X := X) (m := m)) :=
  ⟨fun A φ hφ ψ hψ => A.compatible φ hφ ψ hψ, fun h φ hφ ψ hψ => (h ψ hψ φ hφ).symm,
    fun {_ B _} hAB hBC φ hφ χ hχ =>
      ⟨CriticalPointFurtherChecks.smoothOnSubset_trans_of_atlas B (fun ψ hψ => (hAB φ hφ ψ hψ).1)
          (fun ψ hψ => (hBC ψ hψ χ hχ).1),
        CriticalPointFurtherChecks.smoothOnSubset_trans_of_atlas B (fun ψ hψ => (hBC ψ hψ χ hχ).2)
          (fun ψ hψ => (hAB φ hφ ψ hψ).2)⟩⟩

/-- Two atlases define the same smooth structure with corners iff they are equivalent: the
quotient identifies no atlases beyond the source's classes.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
theorem smoothStructure_eq_iff {A B : CornerAtlas X m} :
    A.smoothStructure = B.smoothStructure ↔ A.IsEquivalent B :=
  ⟨fun h => isEquivalent_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

end CornerAtlas
