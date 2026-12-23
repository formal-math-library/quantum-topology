/-
Duals of triangulated bordisms next to a given one.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.NumberedDual
import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.DefectTQFT.Orbifold.DualMove
import Canon.Lemmas.DefectTQFT.Orbifold.Exchange
import Canon.Lemmas.DefectTQFT.Orbifold.SideBordisms

/-!
# A move from every dual

From the decorated dual of a triangulated bordism with points there is the dual of an oriented
Pachner move: a new vertex in a top simplex.

## Main results

* `DefectTQFT.OrbifoldDatum.exists_move`: a move from the dual of a triangulated bordism, and back.
-/

open Finset Pachner CategoryTheory
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT

universe u w

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {X Y : BordismB.ClosedOrientedManifold m}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]

/-- A triangulation of class `C¹` of a manifold with points has a top simplex. -/
theorem BordismTriangulation.exists_top {W : BordismB X Y} [Nonempty W.carrier]
    (t : BordismTriangulation W τ₁ τ₂) :
    ∃ s ∈ t.toTriangulation.complex.faces, s.card = m + 2 := by
  let y := t.toTriangulation.toHomeomorph.symm (Classical.arbitrary W.carrier)
  obtain ⟨r, hr, -⟩ := Set.mem_iUnion₂.1 y.2
  obtain ⟨s, hs, hc, -⟩ := t.isOfClass.exists_top_containing hr
  rw [finrank_euclideanSpace_fin] at hc
  exact ⟨s, hs, hc⟩

/-- **A move from the dual of every triangulated bordism with points**, and back: a new vertex in a
top simplex. -/
theorem OrbifoldDatum.exists_move (O : OrbifoldDatum Z) (Δ : O.toOrbifoldLabels.Decoration)
    {W : BordismB X Y} [Nonempty W.carrier] (t : BordismTriangulation W τ₁ τ₂) :
    ∃ f, O.toOrbifoldLabels.Move (Δ.bordism t).toHom f ∧
      O.toOrbifoldLabels.Move f (Δ.bordism t).toHom := by
  classical
  obtain ⟨s, hs, hcard⟩ := t.exists_top
  let φ : Fin t.toTriangulation.numVertices ↪ ℕ := Fin.valEmbedding
  have hK := t.isFilling φ
  have hω := t.isOrientation φ
  obtain ⟨σ, hσ⟩ := exists_natSign_push φ t.sign
  set K := rename φ (baseFaces t.toTriangulation.complex)
  set B := rename φ (insert ∅ t.endFaces)
  let A := s.image φ
  let a := t.toTriangulation.numVertices
  have hAK : A ∈ K := ⟨s, Or.inr hs, rfl⟩
  have hAc : A.card = m + 2 := (card_image_of_injective s φ.injective).trans hcard
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hAB : A ∉ B := fun h => by
    have := (hK.isSphere_link_bound A h hAne).1
    omega
  have ha : ∀ r ∈ K, a ∉ r := by
    rintro _ ⟨r, -, rfl⟩ h
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact i.2.ne hi
  have hex := isExchange_singleton hAne hAK ha
  have hadm : IsAdmissible (some (m + 1 + 1)) K A {a} := by
    intro d hd
    obtain rfl := Option.mem_some.1 hd
    refine ⟨by rw [hAc, card_singleton], fun w hw _ hm => ?_⟩
    have := hK.card_le _ hm
    rw [card_union_of_disjoint hw, hAc] at this
    exact card_eq_zero.1 (by omega)
  obtain ⟨ω', hω', hag, hbd⟩ := hω.exists_of_isExchange hK.isFiniteComplex
    hK.isFiniteComplex_bound hK.bound_subset hex hadm hAB
  obtain ⟨σ', hσ'⟩ := exists_natSign_eq hω'.alternating hω'.natAbs_eq
  have hL : IsFilling (m + 1) B (exchange K A {a}) := hK.of_boundedMove
    ⟨hK.isFiniteComplex, hK.bound_subset, fun r hr => ⟨fun h =>
      hAB (hK.isFiniteComplex_bound.mem_of_subset hr h), Or.inl (hK.bound_subset hr)⟩, A, {a}, hex,
      hadm, hAB, fun h => ha _ (hK.bound_subset h) (mem_singleton_self a), rfl⟩
  have h₁ : StrictMono (φ ∘ t.inVertex) := Fin.val_strictMono.comp t.strictMono_inVertex
  have h₂ : StrictMono (φ ∘ t.outVertex) := Fin.val_strictMono.comp t.strictMono_outVertex
  obtain ⟨V, hVi, hVo, hV⟩ := O.exists_bordism_of_filling (Δ.obj_complex τ₁) (Δ.obj_complex τ₂) t φ
    h₁ h₂ hL hω' hbd hσ'
  have hi : (Δ.bordism t).inMap = numberedBarycentre (φ ∘ t.inVertex) :=
    (Δ.bordism_inMap t).trans (endBarycentre_eq _)
  have ho : (Δ.bordism t).outMap = numberedBarycentre (φ ∘ t.outVertex) :=
    (Δ.bordism_outMap t).trans (endBarycentre_eq _)
  have hB := t.rename_endFaces_eq_union φ
  have h : O.toOrbifoldLabels.Move (Δ.bordism t).toHom V.toHom := by
    refine O.move_of_exchange hK.isFiniteComplex hK.isFiniteComplex_bound hK.bound_subset hex hadm
      hAB hω hω' hag hbd hσ hσ' (Δ.bordism t) V ?_ hV ?_ ?_ ?_ ?_
    · exact (Δ.bordism_complex t).trans
        (O.toOrbifoldLabels.dualComplex_extendSign_eq_natDual (c := 0) rfl t.sign _ hσ)
    · rw [hVi, hi]
      exact Set.eqOn_refl _ _
    · rw [hVo, ho]
      exact Set.eqOn_refl _ _
    · exact fun v hv => hi ▸ hB.ge (Or.inl
        (OrbifoldLabels.equivBitIndices_numberedBarycentre_mem (Δ.obj_complex τ₁) _ hv))
    · exact fun v hv => ho ▸ hB.ge (Or.inr
        (OrbifoldLabels.equivBitIndices_numberedBarycentre_mem (Δ.obj_complex τ₂) _ hv))
  exact ⟨V.toHom, h, h.symm⟩

end DefectTQFT

end
