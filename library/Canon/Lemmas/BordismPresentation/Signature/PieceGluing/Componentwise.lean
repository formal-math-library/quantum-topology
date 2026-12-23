/-
Componentwise boundaries of manifolds glued along a piece of their boundaries.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.BoundingRestrict

/-!
# Componentwise maps and gluing along a piece

Let `A` and `B` be spaces with componentwise maps `iA : PA → A` and `iB : PB → B` and let `X` be
`A` and `B` glued along a space `F`, embedded in `PA` and in `PB`.  If each component of `F`
contains exactly one component of the subspace along which `F` leaves `PA` and `PB` for the
boundary `P` of `X`, then `P → X` is componentwise: for the bounding manifolds of the
componentwise-signature bordism bicategory, each component of the glued piece has a connected
non-empty boundary.

## Main results

* `BordismPresentation.Signature.isComponentwise_of_gluing`.
-/

open Set Function Topology BordismB

namespace BordismPresentation.Signature

/-- A continuous function on a space covered by two closed subsets. -/
theorem exists_continuous_of_cover {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {f : β → α} {g : γ → α} (hf : IsClosedEmbedding f)
    (hg : IsClosedEmbedding g) (hfg : range f ∪ range g = univ) {u : β → δ} {v : γ → δ}
    (hu : Continuous u) (hv : Continuous v) (huv : ∀ b c, f b = g c → u b = v c) :
    ∃ w : α → δ, Continuous w ∧ (∀ b, w (f b) = u b) ∧ ∀ c, w (g c) = v c := by
  classical
  have hmem : ∀ a, ∃ d, (∀ b, f b = a → u b = d) ∧ ∀ c, g c = a → v c = d := fun a => by
    rcases (hfg.symm ▸ mem_univ a : a ∈ range f ∪ range g) with ⟨b, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨u b, fun b' hb' => by rw [hf.injective hb'], fun c hc => (huv b c hc.symm).symm⟩
    · exact ⟨v c, fun b hb => huv b c hb, fun c' hc' => by rw [hg.injective hc']⟩
  choose w hwf hwg using hmem
  refine ⟨w, continuous_iff_isClosed.2 fun C hC => ?_, fun b => (hwf _ b rfl).symm,
    fun c => (hwg _ c rfl).symm⟩
  have : w ⁻¹' C = f '' (u ⁻¹' C) ∪ g '' (v ⁻¹' C) := by
    ext a
    refine ⟨fun ha => ?_, ?_⟩
    · rcases (hfg.symm ▸ mem_univ a : a ∈ range f ∪ range g) with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact Or.inl ⟨b, show u b ∈ C by rw [hwf _ b rfl]; exact ha, rfl⟩
      · exact Or.inr ⟨c, show v c ∈ C by rw [hwg _ c rfl]; exact ha, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩)
      · show w (f b) ∈ C
        rw [← hwf _ b rfl]
        exact hb
      · show w (g c) ∈ C
        rw [← hwg _ c rfl]
        exact hc
  rw [this]
  exact (hf.isClosedMap _ (hC.preimage hu)).union (hg.isClosedMap _ (hC.preimage hv))

variable {A B X P PA PB F Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace PA] [TopologicalSpace PB]
  [TopologicalSpace F] [TopologicalSpace Y]

/-- On one side of a gluing a locally constant function of the new boundary extends to the old
piece, with prescribed values on the glued piece. -/
theorem exists_isLocallyConstant_side [LocallyConnectedSpace A] {δ : Type*} {iA : PA → A}
    (hA : IsComponentwise iA) (hiA : Continuous iA) {jA : F → PA} (hjA : IsClosedEmbedding jA)
    {k : A → X} (hk : Continuous k) {i : P → X} (hi : IsClosedEmbedding i)
    (hcover : ∀ x, x ∈ range jA ∨ k (iA x) ∈ range i) {μ : P → δ} (hμ : IsLocallyConstant μ)
    {ψ : F → δ} (hψ : IsLocallyConstant ψ)
    (hagree : ∀ y p, k (iA (jA y)) = i p → ψ y = μ p) :
    ∃ g : A → δ, IsLocallyConstant g ∧ (∀ y, g (iA (jA y)) = ψ y) ∧
      ∀ x p, k (iA x) = i p → g (iA x) = μ p := by
  let _ : TopologicalSpace δ := ⊥
  have : DiscreteTopology δ := ⟨rfl⟩
  set S : Set PA := (k ∘ iA) ⁻¹' range i
  have hS : IsClosedEmbedding (Subtype.val : S → PA) :=
    (hi.isClosed_range.preimage (hk.comp hiA)).isClosedEmbedding_subtypeVal
  have hinv : Continuous fun x : S => hi.isEmbedding.toHomeomorph.symm ⟨k (iA x.1), x.2⟩ :=
    hi.isEmbedding.toHomeomorph.symm.continuous.comp
      (((hk.comp hiA).comp continuous_subtype_val).subtype_mk _)
  have hval : ∀ x : S, i (hi.isEmbedding.toHomeomorph.symm ⟨k (iA x.1), x.2⟩) = k (iA x.1) :=
    fun x => congrArg Subtype.val
      (hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨k (iA x.1), x.2⟩)
  obtain ⟨φ, hφ, hφj, hφS⟩ := exists_continuous_of_cover hjA hS
    (eq_univ_of_forall fun x => (hcover x).imp id fun hx => ⟨⟨x, hx⟩, rfl⟩)
    (IsLocallyConstant.iff_continuous _ |>.1 hψ)
    ((IsLocallyConstant.iff_continuous _ |>.1 hμ).comp hinv)
    (fun y x hyx => hagree y _ (by rw [hyx]; exact (hval x).symm))
  obtain ⟨g, hg, hgi⟩ := hA.exists_isLocallyConstant ((IsLocallyConstant.iff_continuous φ).2 hφ)
  refine ⟨g, hg, fun y => (hgi _).trans (hφj y), fun x p hxp => (hgi x).trans ?_⟩
  have hx : x ∈ S := ⟨p, hxp.symm⟩
  refine (hφS ⟨x, hx⟩).trans (congrArg μ (hi.injective ?_))
  exact (hval ⟨x, hx⟩).trans hxp

omit [TopologicalSpace P] in
/-- On one side of a gluing every point is connected to a point of the new boundary. -/
theorem exists_mem_connectedComponent_side {iA : PA → A} (hA : IsComponentwise iA)
    (hiA : Continuous iA) {jA : F → PA} (hjA : Continuous jA) {d : Y → F}
    (hd : IsComponentwise d) {k : A → X} (hk : Continuous k) {i : P → X}
    (hcover : ∀ x, x ∈ range jA ∨ k (iA x) ∈ range i)
    (hY : ∀ z, k (iA (jA (d z))) ∈ range i) (c : A) : ∃ p, i p ∈ connectedComponent (k c) := by
  obtain ⟨x, hx⟩ := hA.1 c
  have hkx : k (iA x) ∈ connectedComponent (k c) :=
    hk.image_connectedComponent_subset c (mem_image_of_mem k hx)
  rcases hcover x with ⟨y, rfl⟩ | ⟨p, hp⟩
  · obtain ⟨z, hz⟩ := hd.1 y
    obtain ⟨p, hp⟩ := hY z
    refine ⟨p, ?_⟩
    rw [hp, connectedComponent_eq hkx]
    exact (hk.comp (hiA.comp hjA)).image_connectedComponent_subset y
      (mem_image_of_mem (k ∘ iA ∘ jA) hz)
  · exact ⟨p, by rw [hp]; exact hkx⟩

/-- **Gluing along a piece keeps componentwise boundaries.**  Let `X` be `A` and `B` glued along
`F`, a subspace of `PA` and of `PB`, by the maps `k₁` and `k₂`, and let `i : P → X` be a map
which covers every point of `PA` and of `PB` outside `F`, and of `F` exactly the points of `Y`.
If `iA`, `iB` and `d : Y → F` are componentwise, then so is `i`. -/
theorem isComponentwise_of_gluing [LocallyConnectedSpace A] [LocallyConnectedSpace B]
    [LocallyConnectedSpace F] [LocallyConnectedSpace P] {iA : PA → A} (hA : IsComponentwise iA)
    (hiA : Continuous iA) {iB : PB → B} (hB : IsComponentwise iB) (hiB : Continuous iB)
    {jA : F → PA} (hjA : IsClosedEmbedding jA) {jB : F → PB} (hjB : IsClosedEmbedding jB)
    {d : Y → F} (hd : IsComponentwise d) (hdc : Continuous d)
    {k₁ : A → X} (hk₁ : IsClosedEmbedding k₁) {k₂ : B → X} (hk₂ : IsClosedEmbedding k₂)
    (hcover : range k₁ ∪ range k₂ = univ)
    (hglue : ∀ a b, k₁ a = k₂ b ↔ ∃ y, a = iA (jA y) ∧ b = iB (jB y))
    {i : P → X} (hi : IsClosedEmbedding i)
    (hP : ∀ p, i p ∈ range (k₁ ∘ iA) ∪ range (k₂ ∘ iB))
    (hPA : ∀ x, x ∈ range jA ∨ k₁ (iA x) ∈ range i)
    (hPB : ∀ x, x ∈ range jB ∨ k₂ (iB x) ∈ range i)
    (hF : ∀ y, k₁ (iA (jA y)) ∈ range i ↔ y ∈ range d) :
    IsComponentwise i := by
  have hseam : ∀ y, k₁ (iA (jA y)) = k₂ (iB (jB y)) := fun y => (hglue _ _).2 ⟨y, rfl, rfl⟩
  refine ⟨fun w => ?_, fun p q hpq => ?_⟩
  · -- every point of the glued space is connected to a point of the new boundary
    have hY : ∀ z, k₁ (iA (jA (d z))) ∈ range i := fun z => (hF (d z)).2 ⟨z, rfl⟩
    rcases (hcover.symm ▸ mem_univ w : w ∈ range k₁ ∪ range k₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact exists_mem_connectedComponent_side hA hiA hjA.continuous hd hk₁.continuous hPA hY a
    · exact exists_mem_connectedComponent_side hB hiB hjB.continuous hd hk₂.continuous hPB
        (fun z => by rw [← hseam]; exact hY z) b
  · -- the component of the new boundary is a locally constant function of the glued space
    let _ : TopologicalSpace (ConnectedComponents P) := ⊥
    have : DiscreteTopology (ConnectedComponents P) := ⟨rfl⟩
    have hmk : IsLocallyConstant (ConnectedComponents.mk : P → ConnectedComponents P) :=
      (IsLocallyConstant.iff_exists_open _).2 fun x =>
        ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent,
          fun x' hx' => (ConnectedComponents.coe_eq_coe').2 hx'⟩
    have hzmem : ∀ z : Y, ∃ p, i p = k₁ (iA (jA (d z))) := fun z => (hF (d z)).2 ⟨z, rfl⟩
    choose e he using hzmem
    have hec : Continuous e := by
      rw [hi.isEmbedding.continuous_iff, show i ∘ e = _ from funext he]
      exact hk₁.continuous.comp (hiA.comp (hjA.continuous.comp hdc))
    obtain ⟨ψ, hψ, hψd⟩ := hd.exists_isLocallyConstant (hmk.comp_continuous hec)
    have hagree : ∀ y p', k₁ (iA (jA y)) = i p' → ψ y = ConnectedComponents.mk p' := by
      intro y p' hy
      obtain ⟨z, rfl⟩ := (hF y).1 ⟨p', hy.symm⟩
      refine (hψd z).trans ?_
      show ConnectedComponents.mk (e z) = _
      rw [hi.injective ((he z).trans hy)]
    obtain ⟨g₁, hg₁, hg₁F, hg₁P⟩ := exists_isLocallyConstant_side hA hiA hjA hk₁.continuous hi
      hPA hmk hψ hagree
    obtain ⟨g₂, hg₂, hg₂F, hg₂P⟩ := exists_isLocallyConstant_side hB hiB hjB hk₂.continuous hi
      hPB hmk hψ (fun y p' hy => hagree y p' ((hseam y).trans hy))
    obtain ⟨g, hg, hgk₁, hgk₂⟩ := exists_continuous_of_cover hk₁ hk₂ hcover
      (IsLocallyConstant.iff_continuous _ |>.1 hg₁) (IsLocallyConstant.iff_continuous _ |>.1 hg₂)
      (fun a b hab => by
        obtain ⟨y, rfl, rfl⟩ := (hglue a b).1 hab
        rw [hg₁F, hg₂F])
    have hgi : ∀ p', g (i p') = ConnectedComponents.mk p' := fun p' => by
      rcases hP p' with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [← hx]
        exact (hgk₁ _).trans (hg₁P x p' hx)
      · rw [← hx]
        exact (hgk₂ _).trans (hg₂P x p' hx)
    have hconst : g (i q) = g (i p) :=
      ((IsLocallyConstant.iff_continuous g).2 hg).apply_eq_of_isPreconnected
        isPreconnected_connectedComponent hpq mem_connectedComponent
    rw [hgi, hgi] at hconst
    exact ConnectedComponents.coe_eq_coe'.1 hconst

end BordismPresentation.Signature
