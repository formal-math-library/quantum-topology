/-
Maps with bounded derivatives and relatively compact values.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient

/-!
# Bounded maps

## Main definitions

* `EmbeddedContact.IsBoundedMap Ω O f`: the map `f` has bounded derivatives of all orders on `Ω`,
  and its values lie in a compact part of `O`.

## Main results

* `EmbeddedContact.IsBoundedMap.comp`: compositions with smooth maps.
-/

open Set FloerAnalysis
open scoped ContDiff Topology

namespace EmbeddedContact

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The map `f` has bounded derivatives of all orders on `Ω`, and its values lie in a compact part
of `O`. -/
structure IsBoundedMap (Ω : Set X) (O : Set Y) (f : X → Y) : Prop where
  hasUniformDerivBounds : HasUniformDerivBounds ⊤ (fun _ : Unit => f) Ω
  exists_isCompact : ∃ C ⊆ O, IsCompact C ∧ MapsTo f Ω C

namespace IsBoundedMap

variable {Ω Ω' : Set X} {O O' : Set Y} {P : Set Z} {f f' : X → Y} {g : Y → Z}

theorem contDiffOn (h : IsBoundedMap Ω O f) : ContDiffOn ℝ ∞ f Ω := h.1.1 ()

theorem mapsTo (h : IsBoundedMap Ω O f) : MapsTo f Ω O :=
  let ⟨_, hC, _, hf⟩ := h.2
  hf.mono_right hC

theorem exists_norm_le (h : IsBoundedMap Ω O f) (hΩ : IsOpen Ω) (n : ℕ) :
    ∃ K, ∀ x ∈ Ω, ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ K := by
  obtain ⟨K, -, hK⟩ := h.1.exists_forall_le n le_top
  refine ⟨K, fun x hx k hk => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hΩ hx]
  exact hK k hk () x hx

theorem congr (h : IsBoundedMap Ω O f) (hf : EqOn f' f Ω) : IsBoundedMap Ω O f' :=
  ⟨h.1.congr fun _ => hf, h.2.imp fun _ hC => ⟨hC.1, hC.2.1, hC.2.2.congr hf.symm⟩⟩

theorem mono (h : IsBoundedMap Ω O f) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hs : Ω' ⊆ Ω)
    (hO : O ⊆ O') : IsBoundedMap Ω' O' f :=
  ⟨h.1.mono hs hΩ'.uniqueDiffOn hΩ.uniqueDiffOn,
    h.2.imp fun _ hC => ⟨hC.1.trans hO, hC.2.1, hC.2.2.mono_left hs⟩⟩

theorem prodMk {g : X → Z} (hf : IsBoundedMap Ω O f) (hg : IsBoundedMap Ω P g) (hΩ : IsOpen Ω) :
    IsBoundedMap Ω (O ×ˢ P) fun x => (f x, g x) := by
  obtain ⟨C, hC, hC', hCf⟩ := hf.2
  obtain ⟨D, hD, hD', hDg⟩ := hg.2
  exact ⟨hf.1.prodMk hg.1 hΩ.uniqueDiffOn, C ×ˢ D, prod_mono hC hD, hC'.prod hD',
    fun x hx => ⟨hCf hx, hDg hx⟩⟩

/-- A smooth map on a compact set. -/
theorem of_isCompact {C : Set X} (hf : ContDiffOn ℝ ∞ f Ω') (hΩ' : IsOpen Ω') (hC : IsCompact C)
    (hC' : C ⊆ Ω') (hΩ : IsOpen Ω) (hs : Ω ⊆ C) (hm : MapsTo f C O) : IsBoundedMap Ω O f :=
  ⟨.of_contDiffOn_isCompact hf hΩ'.uniqueDiffOn hC hC' hs hΩ.uniqueDiffOn, f '' C,
    image_subset_iff.2 hm, hC.image_of_continuousOn (hf.continuousOn.mono hC'),
    (mapsTo_image f C).mono_left hs⟩

/-- Compositions with smooth maps. -/
theorem comp [FiniteDimensional ℝ Y] (hf : IsBoundedMap Ω O f) (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ g O) (hO : IsOpen O) (hm : MapsTo g O P) :
    IsBoundedMap Ω P fun x => g (f x) := by
  obtain ⟨C, hC, hC', hCf⟩ := hf.2
  have := FiniteDimensional.proper_real Y
  obtain ⟨U, hU, hCU, hUO, hU'⟩ := exists_open_between_and_isCompact_closure hC' hO hC
  exact ⟨HasUniformDerivBounds.comp (φ := fun _ : Unit => g)
    (.of_contDiffOn_isCompact hg hO.uniqueDiffOn hU' hUO subset_closure hU.uniqueDiffOn) hf.1
      hU.uniqueDiffOn hΩ.uniqueDiffOn fun _ x hx => hCU (hCf hx), g '' C,
    image_subset_iff.2 (hm.mono_left hC), hC'.image_of_continuousOn (hg.continuousOn.mono hC),
    fun x hx => mem_image_of_mem g (hCf hx)⟩

/-- In a space of finite dimension bounded sets lie in compact ones. -/
theorem of_hasUniformDerivBounds [FiniteDimensional ℝ Y]
    (h : HasUniformDerivBounds ⊤ (fun _ : Unit => f) Ω) : IsBoundedMap Ω univ f := by
  have := FiniteDimensional.proper_real Y
  obtain ⟨K, -, hK⟩ := h.exists_norm_le
  exact ⟨h, Metric.closedBall 0 K, subset_univ _, isCompact_closedBall 0 K,
    fun x hx => mem_closedBall_zero_iff.2 (hK () x hx)⟩

/-- The derivative is bounded. -/
theorem fderiv [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (h : IsBoundedMap Ω O f)
    (hΩ : IsOpen Ω) : IsBoundedMap Ω univ (fderiv ℝ f) :=
  (of_hasUniformDerivBounds (h.1.fderivWithin hΩ.uniqueDiffOn le_top)).congr fun _ hx =>
    (fderivWithin_of_isOpen hΩ hx).symm

/-- Compositions with affine maps of the source. -/
theorem comp_affine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Θ : Set W}
    (h : IsBoundedMap Ω O f) (hΩ : IsOpen Ω) (hΘ : IsOpen Θ) (L : W →L[ℝ] X) (c : X)
    (hm : ∀ x ∈ Θ, c + L x ∈ Ω) : IsBoundedMap Θ O fun x => f (c + L x) :=
  ⟨h.1.comp_affine hΩ.uniqueDiffOn hΘ.uniqueDiffOn (fun _ => L) (fun _ => c) (fun _ => le_rfl)
    fun _ => hm, h.2.imp fun _ hC => ⟨hC.1, hC.2.1, fun x hx => hC.2.2 (hm x hx)⟩⟩

end IsBoundedMap

end EmbeddedContact
