/-
Bordered diagrams moved by a homeomorphism of the compression body.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram

/-!
# Moving the lower curves of a bordered diagram

A bijection of the ambient space that restricts to a homeomorphism of the compression body `C`,
keeping the surface and the boundary, moves the lower curves, the discs and the annuli of a
bordered diagram.  The moved curves and the old upper curves make a diagram of any parametrisation
that agrees on the axes with the moved one, once their crossings are transverse.  The bijection
need not be continuous on the handlebody: Dehn twists of the surface are the main example.

## Main results

* `BorderedFloer.GeometricTwist.isBorderedDiagram_of_equiv`: the moved diagram.
-/

open Set Topology

noncomputable section

namespace BorderedFloer.GeometricTwist

variable {M : Type*} [TopologicalSpace M] {C : Set M}

/-- A bijection continuous both ways on a set it keeps gives homeomorphisms of complements. -/
def sdiffHomeomorph (e : M ≃ M) (hC : ∀ y, e y ∈ C ↔ y ∈ C) (hc : ContinuousOn e C)
    (hc' : ContinuousOn e.symm C) (X : Set M) : ↥(C \ X) ≃ₜ ↥(C \ e '' X) where
  toEquiv := e.subtypeEquiv fun y => by simp [hC]
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.1 (hc.mono sdiff_subset)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.1 (hc'.mono sdiff_subset)).subtype_mk _

/-- An embedding into a set stays one after a map that is continuous both ways on that set. -/
theorem isEmbedding_equiv_comp {X : Type*} [TopologicalSpace X] (e : M ≃ M)
    (hC : ∀ y, e y ∈ C ↔ y ∈ C) (hc : ContinuousOn e C) (hc' : ContinuousOn e.symm C)
    {f : X → M} (hf : IsEmbedding f) (hfC : ∀ x, f x ∈ C) : IsEmbedding fun x => e (f x) :=
  let h : C ≃ₜ C :=
    { toEquiv := e.subtypeEquiv fun y => (hC y).symm
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hc').subtype_mk _ }
  IsEmbedding.subtypeVal.comp (h.isEmbedding.comp (hf.codRestrict C hfC))

/-- **The moved diagram.**  A bijection that is a homeomorphism of the compression body and keeps
the surface and the boundary carries the lower curves of a diagram to those of a diagram with the
same upper curves, of any parametrisation agreeing with the moved one on the axes, as soon as the
new crossings are transverse. -/
theorem isBorderedDiagram_of_equiv [T2Space M] {bd : Set M} {φ φ' : ℝ × ℝ → M} {g : ℕ}
    {U : Set M} {α : Fin g → Circle → M} {β : Fin (g + 1) → Circle → M}
    {l : Fin 2 → Circle → M} (hd : IsBorderedDiagramOf bd φ g C U α β l) (e : M ≃ M)
    (hC : ∀ y, e y ∈ C ↔ y ∈ C) (hc : ContinuousOn e C) (hc' : ContinuousOn e.symm C)
    (hU : ∀ y, e y ∈ U ↔ y ∈ U) (hbd : ∀ y, e y ∈ bd ↔ y ∈ bd)
    (hφ' : Continuous φ' ∧ range φ' = bd ∧
      ∀ x y, φ' x = φ' y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)))
    (haxis : ∀ s t, e (φ (axisPoint s t)) = φ' (axisPoint s t))
    {α' : Fin g → Circle → M} {l' : Fin 2 → Circle → M} (hα : ∀ i u, α' i u = e (α i u))
    (hl : ∀ s u, l' s u = e (l s u))
    (htr : (∃ c, Manifold3.IsCrossingChart (C ∩ U) (range (l' 0)) (range (l' 1)) (l' 0 1) c) ∧
      ∀ y ∈ ((⋃ i, range (α' i)) ∪ ⋃ s, range (l' s)) ∩ ⋃ j, range (β j), y ≠ l' 0 1 ∧
        ∃ c, Manifold3.IsCrossingChart (C ∩ U) ((⋃ i, range (α' i)) ∪ ⋃ s, range (l' s))
          (⋃ j, range (β j)) y c) :
    IsBorderedDiagramOf bd φ' g C U α' β l' := by
  obtain ⟨hαe, hle⟩ := hd.lower_isEmbedding
  obtain ⟨hαα, hαl, hll, hl1⟩ := hd.lower_disjoint
  obtain ⟨D, G, hD, hDD, hDG, hG, hmeet, ⟨eball⟩⟩ := hd.exists_cut
  obtain rfl : α' = fun i u => e (α i u) := funext fun i => funext (hα i)
  obtain rfl : l' = fun s u => e (l s u) := funext fun s => funext (hl s)
  have hr : ∀ {X : Type _} (f : X → M), range (fun x => e (f x)) = e '' range f :=
    fun f => range_comp e f
  refine .of_curves (hd.isBorderedStructure.of_parametrisation hφ') hd.union_eq_univ hd.isClosed
    hd.exists_homeomorph hd.disjoint_boundary hd.upper_isEmbedding hd.upper_disjoint hd.upper_bounds
    hd.upper_connected ⟨fun i => ?_, fun s => ?_⟩
    ⟨fun i i' h => ?_, fun i s => ?_, ?_, congrArg e hl1⟩
    ⟨fun i z => e (D i z), fun s x => e (G s x), fun i => ?_, fun i i' h => ?_, fun i s => ?_,
      fun s => ?_, fun x y => ?_, ?_⟩ htr ?_
  · refine ⟨isEmbedding_equiv_comp e hC hc hc' (hαe i).1 fun u => ((hαe i).2 ⟨u, rfl⟩).1, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨(hC _).2 ((hαe i).2 ⟨u, rfl⟩).1, (hU _).2 ((hαe i).2 ⟨u, rfl⟩).2⟩
  · refine ⟨isEmbedding_equiv_comp e hC hc hc' (hle s).1 fun u => ((hle s).2 ⟨u, rfl⟩).1, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨(hC _).2 ((hle s).2 ⟨u, rfl⟩).1, (hU _).2 ((hle s).2 ⟨u, rfl⟩).2⟩
  · show Disjoint (range fun u => e (α i u)) (range fun u => e (α i' u))
    rw [hr, hr]
    exact disjoint_image_of_injective e.injective (hαα h)
  · exact hr (α i) ▸ hr (l s) ▸ disjoint_image_of_injective e.injective (hαl i s)
  · rw [hr, hr, ← image_inter e.injective, hll, image_singleton]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hD i
    refine ⟨isEmbedding_equiv_comp e hC hc hc' h1 fun z => h2 ⟨z, rfl⟩, ?_, ?_,
      fun z => (hU _).trans (h4 z), fun z u h => congrArg e (h5 z u h)⟩
    · rintro _ ⟨z, rfl⟩
      exact (hC _).2 (h2 ⟨z, rfl⟩)
    · rw [disjoint_left]
      rintro _ ⟨z, rfl⟩ h
      exact disjoint_left.1 h3 ⟨z, rfl⟩ ((hbd _).1 h)
  · show Disjoint (range fun z => e (D i z)) (range fun z => e (D i' z))
    rw [hr, hr]
    exact disjoint_image_of_injective e.injective (hDD h)
  · exact hr (D i) ▸ hr (G s) ▸ disjoint_image_of_injective e.injective (hDG i s)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG s
    refine ⟨isEmbedding_equiv_comp e hC hc hc' h1 fun x => h2 ⟨x, rfl⟩, ?_,
      fun u r => (hU _).trans (h3 u r), fun u r => (hbd _).trans (h4 u r),
      fun u => congrArg e (h5 u), fun t => (congrArg e (h6 t)).trans (haxis s t)⟩
    rintro _ ⟨x, rfl⟩
    exact (hC _).2 (h2 ⟨x, rfl⟩)
  · rw [e.injective.eq_iff, hmeet]
  · have hX : e '' (U ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s)) =
        U ∪ bd ∪ (⋃ i, range fun z => e (D i z)) ∪ ⋃ s, range fun x => e (G s x) := by
      have hfix : ∀ X : Set M, (∀ y, e y ∈ X ↔ y ∈ X) → e '' X = X := fun X hX => by
        rw [e.image_eq_preimage_symm]
        ext y
        simpa using (hX (e.symm y)).symm
      simp only [image_union, image_iUnion, hfix U hU, hfix bd hbd, hr]
    exact ⟨(hX ▸ sdiffHomeomorph e hC hc hc' _).symm.trans eball⟩
  · have hS : e '' (C ∩ U) = C ∩ U := by
      rw [e.image_eq_preimage_symm]
      ext y
      simpa using and_congr (hC (e.symm y)).symm (hU (e.symm y)).symm
    simp only [hr, ← image_iUnion, ← image_union]
    rw [← hS, ← image_sdiff e.injective]
    exact hd.lower_connected.image _ (hc.mono fun y hy => hy.1.1)

end BorderedFloer.GeometricTwist
