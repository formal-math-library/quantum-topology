/-
Nice bordered diagrams carried along homeomorphisms.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Bordered diagrams along homeomorphisms

A homeomorphism of manifolds that commutes with the parametrisations of the boundaries carries a
nice bordered diagram with its code to one with the same code, so it keeps `CFD`.

## Main statements

* `BorderedFloer.DiagramTransport.isBorderedDiagram_image`: the diagram carried along.
* `BorderedFloer.DiagramTransport.isBorderedCodeAt_image`: its code.
* `BorderedFloer.DiagramTransport.isCFD_of_homeomorph`: the type D structure is kept.
-/

open Set Topology HeegaardFloer

noncomputable section

namespace BorderedFloer.DiagramTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {g m : ℕ} (Ψ : M ≃ₜ M')
  {S : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}

/-- A chart of a surface carried to its image. -/
def imageChart (c : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph (Ψ '' S) ℂ :=
  (Ψ.image S).symm.transOpenPartialHomeomorph c

/-- The inverse of the chart carried along. -/
theorem coe_imageChart_symm (c : OpenPartialHomeomorph S ℂ) (z : ℂ) :
    ((imageChart Ψ c).symm z : M') = Ψ (c.symm z : M) :=
  rfl

/-- The chart carried along has the same target. -/
theorem imageChart_target (c : OpenPartialHomeomorph S ℂ) : (imageChart Ψ c).target = c.target := by
  simp [imageChart]

/-- Its corners are the images of the corners. -/
theorem cornerSet_imageChart (c : OpenPartialHomeomorph S ℂ) (j : ZMod 4) :
    cornerSet (imageChart Ψ c) j = Ψ '' cornerSet c j := by
  simp only [cornerSet, image_image, coe_imageChart_symm]

/-- The range of a map carried along. -/
theorem range_comp_eq {ι : Type*} (f : ι → M) : range (fun u => Ψ (f u)) = Ψ '' range f :=
  range_comp Ψ f

/-- Regions are carried to regions. -/
theorem region_image (T : Set M) (y : M) : region (Ψ '' S) (Ψ '' T) (Ψ y) = Ψ '' region S T y := by
  rw [region, region, ← image_sdiff Ψ.injective]
  by_cases hy : y ∈ S \ T
  · rw [Ψ.image_connectedComponentIn hy]
  · rw [connectedComponentIn_eq_empty hy,
      connectedComponentIn_eq_empty (mt Ψ.injective.mem_set_image.1 hy), image_empty]

/-- A crossing chart carried along. -/
theorem isCrossingChart_image {A B : Set M} {p : M} {c : OpenPartialHomeomorph S ℂ}
    (h : Manifold3.IsCrossingChart S A B p c) :
    Manifold3.IsCrossingChart (Ψ '' S) (Ψ '' A) (Ψ '' B) (Ψ p) (imageChart Ψ c) := by
  refine ⟨(imageChart_target Ψ c).trans h.1, by rw [coe_imageChart_symm, h.2.1], fun z hz => ?_⟩
  simpa [coe_imageChart_symm, Ψ.injective.mem_set_image] using h.2.2 z hz

/-- **A code carried along a homeomorphism.** -/
theorem isBorderedCodeAt_image {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    IsBorderedCodeAt (Ψ '' S) (fun i u => Ψ (a i u)) (fun j u => Ψ (b j u))
      (fun s u => Ψ (l s u)) p₀ edge low up P (fun p => Ψ (pt p))
      (fun p => imageChart Ψ (c p)) (Ψ w) := by
  obtain ⟨⟨hinj, h0, h0B, hiff⟩, hlu, hc, ⟨ε, hε, hl⟩, hcoh, hedge, hw, hP⟩ := h
  simp only [IsBorderedCodeAt, range_comp_eq, ← image_iUnion, ← image_union,
    region_image, cornerSet_imageChart]
  refine ⟨⟨Ψ.injective.comp hinj, congrArg Ψ h0, mt Ψ.injective.mem_set_image.1 h0B, fun y => ?_⟩,
    fun p hp => ?_, fun p => ?_, ⟨ε, hε, fun t ht => ?_⟩, fun p q => ?_, fun d => ?_,
    image_mono hw, fun d => (hP d).trans (image_subset_image_iff Ψ.injective).symm⟩
  · obtain ⟨y, rfl⟩ := Ψ.surjective y
    have := hiff y
    simp only [mem_range, Ψ.injective.eq_iff, mem_inter_iff, Ψ.injective.mem_set_image] at this ⊢
    exact this
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := hlu p hp
    refine ⟨⟨u, ?_⟩, v, congrArg Ψ hv⟩
    rcases hlp : low p with i | s <;> rw [hlp] at hu <;> exact congrArg Ψ hu
  · obtain ⟨ht, h0', hz⟩ := hc p
    refine ⟨(imageChart_target Ψ _).trans ht, by rw [coe_imageChart_symm, h0'], fun z hzb => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hz z hzb
    split_ifs at h1 h2 ⊢ with hpp <;>
      simp only [coe_imageChart_symm, Ψ.injective.mem_set_image] <;>
      exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨⟨r, hr, hr'⟩, r', hrr, hr''⟩ := hl t ht
    exact ⟨⟨r, hr, congrArg Ψ hr'⟩, r', hrr, congrArg Ψ hr''⟩
  · obtain ⟨k, hk, hkS, hkc⟩ := hcoh p q
    refine ⟨fun t z => Ψ (k t z), Ψ.continuous.comp_continuousOn hk, fun t ht =>
      ⟨Ψ.injective.comp_injOn (hkS t ht).1, fun z hz => mem_image_of_mem Ψ ((hkS t ht).2 hz)⟩,
      fun z hz => ?_⟩
    exact ⟨congrArg Ψ (hkc z hz).1, congrArg Ψ (hkc z hz).2⟩
  · obtain ⟨h1, h2, k, hk, hk0, hk1, hint, ⟨ε₀, hε₀, hs⟩, ⟨ε₁, hε₁, he⟩, hcor⟩ := hedge d
    refine ⟨h1, h2, fun t s => Ψ (k t s), Ψ.continuous.comp_continuousOn hk, congrArg Ψ hk0,
      congrArg Ψ hk1, fun t ht => ⟨mem_image_of_mem Ψ (hint t ht).1, fun hp => (hint t ht).2 ?_⟩, ⟨ε₀, hε₀, fun t ht => ?_⟩,
      ⟨ε₁, hε₁, fun t ht => ?_⟩, fun s hs' => ?_⟩
    · exact Ψ.injective.mem_set_image.1 hp
    · obtain ⟨r, hr, hr'⟩ := hs t ht
      exact ⟨r, hr, congrArg Ψ hr'⟩
    · obtain ⟨r, hr, hr'⟩ := he t ht
      exact ⟨r, hr, congrArg Ψ hr'⟩
    · obtain ⟨g0, g1, g2⟩ := hcor s hs'
      exact ⟨mem_image_of_mem Ψ g0, mem_image_of_mem Ψ g1, fun t ht => by
        simpa [← image_sdiff Ψ.injective, Ψ.injective.mem_set_image] using g2 t ht⟩

/-- A nice diagram carried along. -/
theorem isNiceBorderedDiagram_image (h : IsNiceBorderedDiagram S a b l) :
    IsNiceBorderedDiagram (Ψ '' S) (fun i u => Ψ (a i u)) (fun j u => Ψ (b j u))
      fun s u => Ψ (l s u) := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, hcode, hdisc, hsmall⟩ := h
  refine ⟨m, p₀, edge, low, up, P, _, _, _, isBorderedCodeAt_image Ψ hcode, ?_, hsmall⟩
  intro y hy hyw
  obtain ⟨y, rfl⟩ := Ψ.surjective y
  have hcurves : (((⋃ i, range fun u => Ψ (a i u)) ∪ ⋃ s, range fun u => Ψ (l s u)) ∪
      ⋃ j, range fun u => Ψ (b j u)) =
      Ψ '' (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) := by
    simp only [range_comp_eq, image_iUnion, image_union]
  have hregion := congrArg (fun T => region (Ψ '' S) T (Ψ y)) hcurves
  simp only [region_image] at hregion
  rw [hcurves, ← image_sdiff Ψ.injective, Ψ.injective.mem_set_image] at hy
  rw [hregion, Ψ.injective.mem_set_image] at hyw
  obtain ⟨⟨e⟩, d, hd⟩ := hdisc y hy hyw
  refine ⟨⟨(Homeomorph.setCongr hregion).trans ((Ψ.image _).symm.trans e)⟩, d, ?_⟩
  rw [cornerSet_imageChart, hregion]
  exact image_mono hd

/-- **A diagram carried along a homeomorphism that commutes with the parametrisations.** -/
theorem isBorderedDiagram_image [T2Space M] [T2Space M'] {bd : Set M} {bd' : Set M'}
    {φ : ℝ × ℝ → M} {φ' : ℝ × ℝ → M'} {C U : Set M} (hφ' : IsBorderedStructure bd' φ')
    (hΨ : ∀ x, Ψ (φ x) = φ' x) (h : IsBorderedDiagramOf bd φ g C U a b l) :
    IsBorderedDiagramOf bd' φ' g (Ψ '' C) (Ψ '' U) (fun i u => Ψ (a i u)) (fun j u => Ψ (b j u))
      fun s u => Ψ (l s u) := by
  have hbd : bd' = Ψ '' bd := by
    rw [← hφ'.range_eq, ← h.parametrisation.2.1, ← range_comp_eq]
    exact congrArg range (funext fun x => (hΨ x).symm)
  subst hbd
  refine IsBorderedDiagramOf.of_curves hφ'
    (by rw [← image_union, h.union_eq_univ, image_univ, Ψ.surjective.range_eq])
    (Ψ.isClosedMap _ h.isClosed) ?_ (disjoint_image_of_injective Ψ.injective h.disjoint_boundary)
    (fun j => ⟨Ψ.isEmbedding.comp (h.upper_isEmbedding j).1, ?_⟩) (fun j j' hj => ?_)
    (fun j => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨e, he⟩ := h.exists_homeomorph
    refine ⟨(Ψ.image U).symm.trans e, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (Ψ.image U).surjective x
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← he x]
    exact Ψ.injective.mem_set_image
  · rw [range_comp_eq, ← image_inter Ψ.injective]
    exact image_mono (h.upper_isEmbedding j).2
  · simp only [range_comp_eq]
    exact disjoint_image_of_injective Ψ.injective (h.upper_disjoint hj)
  · obtain ⟨F, hF, hFU, hFC, hFb⟩ := h.upper_bounds j
    exact ⟨Ψ ∘ F, Ψ.isEmbedding.comp hF, by rw [range_comp]; exact image_mono hFU,
      fun z => Ψ.injective.mem_set_image.trans (hFC z), fun z u hu => congrArg Ψ (hFb z u hu)⟩
  · rw [show (⋃ j, range fun u => Ψ (b j u)) = Ψ '' ⋃ j, range (b j) by
      simp only [range_comp_eq, image_iUnion], ← image_inter Ψ.injective,
      ← image_sdiff Ψ.injective]
    exact h.upper_connected.image _ Ψ.continuous.continuousOn
  · refine ⟨fun i => ⟨Ψ.isEmbedding.comp (h.lower_isEmbedding.1 i).1, ?_⟩,
      fun s => ⟨Ψ.isEmbedding.comp (h.lower_isEmbedding.2 s).1, ?_⟩⟩ <;>
      rw [range_comp_eq, ← image_inter Ψ.injective]
    · exact image_mono (h.lower_isEmbedding.1 i).2
    · exact image_mono (h.lower_isEmbedding.2 s).2
  · obtain ⟨ha, hal, hll, hl⟩ := h.lower_disjoint
    simp only [range_comp_eq]
    refine ⟨fun i i' hi => disjoint_image_of_injective Ψ.injective (ha hi),
      fun i s => disjoint_image_of_injective Ψ.injective (hal i s), ?_, congrArg Ψ hl⟩
    rw [← image_inter Ψ.injective, hll, image_singleton]
  · obtain ⟨D, G, hD, hDd, hDG, hG, hG01, ⟨hball⟩⟩ := h.exists_cut
    refine ⟨fun i z => Ψ (D i z), fun s x => Ψ (G s x), fun i => ?_, fun i i' hi => ?_,
      fun i s => ?_, fun s => ?_, fun x y => ?_, ⟨?_⟩⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hD i
      refine ⟨Ψ.isEmbedding.comp h1, by rw [range_comp_eq]; exact image_mono h2,
        by rw [range_comp_eq]; exact disjoint_image_of_injective Ψ.injective h3,
        fun z => Ψ.injective.mem_set_image.trans (h4 z), fun z u hu => congrArg Ψ (h5 z u hu)⟩
    · simp only [range_comp_eq]
      exact disjoint_image_of_injective Ψ.injective (hDd hi)
    · simp only [range_comp_eq]
      exact disjoint_image_of_injective Ψ.injective (hDG i s)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG s
      exact ⟨Ψ.isEmbedding.comp h1, by rw [range_comp_eq]; exact image_mono h2,
        fun u r => Ψ.injective.mem_set_image.trans (h3 u r),
        fun u r => Ψ.injective.mem_set_image.trans (h4 u r), fun u => congrArg Ψ (h5 u),
        fun t => (congrArg Ψ (h6 t)).trans (hΨ _)⟩
    · exact Ψ.injective.eq_iff.trans (hG01 x y)
    · refine (Homeomorph.setCongr ?_).trans ((Ψ.image _).symm.trans hball)
      simp only [range_comp_eq, image_iUnion, image_union, image_sdiff Ψ.injective]
  · obtain ⟨⟨c, hc⟩, hy⟩ := h.transverse
    simp only [range_comp_eq, ← image_iUnion, ← image_union, ← image_inter Ψ.injective]
    rw [← image_inter Ψ.injective]
    refine ⟨⟨_, isCrossingChart_image Ψ hc⟩, ?_⟩
    rintro _ ⟨y, hy', rfl⟩
    obtain ⟨hne, c, hc⟩ := hy y hy'
    exact ⟨Ψ.injective.ne hne, _, isCrossingChart_image Ψ hc⟩
  · simp only [range_comp_eq, ← image_iUnion, ← image_union]
    rw [← image_inter Ψ.injective, ← image_sdiff Ψ.injective]
    exact h.lower_connected.image _ Ψ.continuous.continuousOn

/-- **`CFD` is kept by a homeomorphism that commutes with the parametrisations.** -/
theorem isCFD_of_homeomorph [T2Space M] [T2Space M'] {bd : Set M} {bd' : Set M'}
    {φ : ℝ × ℝ → M} {φ' : ℝ × ℝ → M'} {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    (hφ' : IsBorderedStructure bd' φ') (hΨ : ∀ x, Ψ (φ x) = φ' x) (h : IsCFD bd φ N) :
    IsCFD bd' φ' N := by
  obtain ⟨-, g, C, U, a, b, l, m, p₀, edge, low, up, P, N', hd, hn, ⟨pt, c, w, hc⟩, hrest⟩ := h
  refine ⟨hφ', g, Ψ '' C, Ψ '' U, _, _, _, m, p₀, edge, low, up, P, N',
    isBorderedDiagram_image Ψ hφ' hΨ hd, ?_, ?_, hrest⟩
  · rw [← image_inter Ψ.injective]
    exact isNiceBorderedDiagram_image Ψ hn
  · rw [← image_inter Ψ.injective]
    exact ⟨_, _, _, isBorderedCodeAt_image Ψ hc⟩

end BorderedFloer.DiagramTransport
