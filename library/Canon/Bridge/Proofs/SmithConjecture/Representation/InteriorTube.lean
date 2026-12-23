/-
Tubes at the interior fibres of a bordered Seifert fibration.
-/
import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts

/-!
# Tubes at interior fibres

The union of the fibres over the interior of the space of fibres is open and has no boundary, so
every such fibre is the core of an open tube inside any neighbourhood of its image.  A tube of
type `(p, 1)` trivialises the fibration, so the tubes at exceptional fibres have `q ≥ 2`.

## Main results

* `SmithConjecture.exists_tube_chart_of_mem_baseInterior`: the tubes.
* `SmithConjecture.two_le_of_mem_exceptional`: their multiplicities.
-/

open Set Topology Manifold3
open NormalSurfaces.SeifertBase (baseInterior exceptional isOpen_baseInterior)

noncomputable section

namespace SmithConjecture

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- A fibre over the interior is the core of an open tube over any neighbourhood of its image. -/
theorem exists_tube_chart_of_mem_baseInterior {b : Quotient S.fibres} (hb : b ∈ baseInterior S)
    {V : Set (Quotient S.fibres)} (hV : IsOpen V) (hbV : b ∈ V) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (c : ℂ → Quotient S.fibres),
      S.IsTube p q φ ∧ IsOpenEmbedding c ∧ (∀ a, c (tubeProj p q a) = S.fibreMk (φ a)) ∧
        S.fibreMk ⁻¹' range c = range φ ∧ range c ⊆ V ∧ c 0 = b := by
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  set O := S.fibreMk ⁻¹' baseInterior S
  have hO : IsOpen O := (isOpen_baseInterior S).preimage S.continuous_fibreMk
  have hsat : ∀ a ∈ O, ∀ c, S.fibres.r a c → c ∈ O := fun a ha c hc => by
    show S.fibreMk c ∈ baseInterior S
    rw [← S.fibreMk_eq_iff.2 hc]
    exact ha
  set S' := S.restrict O hO hsat
  have hbd : TopManifold.boundary 3 O = ∅ := by
    rw [TopManifold.boundary_subtype_of_isOpen hO]
    exact eq_empty_of_forall_notMem fun y hy => y.2 ⟨y.1, hy, rfl⟩
  have hW : Subtype.val ⁻¹' (S.fibreMk ⁻¹' V) ∈ 𝓝ˢ {y : O | S'.fibres.r y ⟨x, hb⟩} :=
    mem_nhdsSet_iff_forall.2 fun y hy =>
      ((hV.preimage S.continuous_fibreMk).preimage continuous_subtype_val).mem_nhds
        (show S.fibreMk y.1 ∈ V by rwa [S.fibreMk_eq_iff.2 (show S.fibres.r y.1 x from hy)])
  obtain ⟨p, q, φ, hφ, hφV, hφx⟩ := S'.exists_isTube hbd ⟨x, hb⟩ hW
  have htube : S.IsTube p q (Subtype.val ∘ φ) := by
    refine ⟨hO.isOpenEmbedding_subtypeVal.comp hφ.isOpenEmbedding, hφ.isCoprime, hφ.ne_zero,
      fun a z => ⟨fun h => ?_, fun ⟨θ, hθ⟩ => ?_⟩⟩
    · obtain ⟨θ, hθ⟩ := (hφ.rel_iff a ⟨z, hsat _ (φ a).2 z h⟩).1 h
      exact ⟨θ, congrArg Subtype.val hθ⟩
    · subst hθ
      exact (hφ.rel_iff a _).2 ⟨θ, rfl⟩
  obtain ⟨c, hc, hcφ, hcr⟩ := htube.exists_chart
  refine ⟨p, q, _, c, htube, hc, hcφ, hcr, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) hφ.ne_zero v
    rw [hcφ]
    exact hφV (mem_range_self a)
  · rw [← (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).2 (rfl : ((0, 1) : ℂ × Circle).1 = 0), hcφ]
    exact congrArg (fun y : O => S.fibreMk y.1) hφx

variable {S}

/-- The tube at an exceptional fibre has `q ≥ 2`. -/
theorem two_le_of_mem_exceptional {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} (hφ : S.IsTube p q φ)
    {a : ℂ × Circle} (he : S.fibreMk (φ a) ∈ exceptional S) : 2 ≤ q := by
  by_contra h
  obtain rfl : q = 1 := by have := hφ.ne_zero; omega
  obtain ⟨ψ, hψ, hr, -⟩ := hφ.exists_untwist
  obtain ⟨c, hc, hcψ, hcr⟩ := hψ.exists_chart
  have : Nonempty ℂ := ⟨0⟩
  let ec := hc.toOpenPartialHomeomorph c
  let eψ := hψ.isOpenEmbedding.toOpenPartialHomeomorph ψ
  have hback : ∀ z, ec.symm (c z) = z := fun z => hc.toOpenPartialHomeomorph_left_inv
  have hcoord : ∀ x, eψ.symm (ψ x) = x := fun x =>
    hψ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hproj : ∀ x, c x.1 = S.fibreMk (ψ x) := fun x => by rw [← hcψ]; simp [tubeProj]
  let e : Bundle.Trivialization Circle S.fibreMk :=
    { toFun := fun y => (S.fibreMk y, (eψ.symm y).2)
      invFun := fun w => ψ (ec.symm w.1, w.2)
      source := S.fibreMk ⁻¹' range c
      target := range c ×ˢ univ
      map_source' := fun y hy => ⟨hy, mem_univ _⟩
      map_target' := fun w _ => hcr.superset ⟨_, rfl⟩
      left_inv' := fun y hy => by
        obtain ⟨x, rfl⟩ := hcr.subset hy
        rw [hcoord, ← hproj, hback]
      right_inv' := fun w hw => by
        obtain ⟨z, hz⟩ := hw.1
        refine Prod.ext ?_ ?_
        · rw [← hproj]
          exact (congrArg c (by rw [← hz, hback])).trans hz
        · simp only [hcoord]
      open_source := hc.isOpen_range.preimage S.continuous_fibreMk
      open_target := hc.isOpen_range.prod isOpen_univ
      continuousOn_toFun := S.continuous_fibreMk.continuousOn.prodMk
        (continuous_snd.comp_continuousOn
          (eψ.continuousOn_symm.mono (hcr.subset.trans fun y hy => by simpa [eψ] using hy)))
      continuousOn_invFun := hψ.isOpenEmbedding.continuous.comp_continuousOn
        (((ec.continuousOn_symm.mono fun y hy => by simpa [ec] using hy).comp continuousOn_fst
          fun (w : Quotient S.fibres × Circle) (hw : w ∈ range c ×ˢ univ) => hw.1).prodMk
            continuousOn_snd)
      baseSet := range c
      open_baseSet := hc.isOpen_range
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun y _ => rfl }
  exact he e (show φ a ∈ S.fibreMk ⁻¹' range c from hcr.superset (hr ▸ mem_range_self a))

end SmithConjecture
