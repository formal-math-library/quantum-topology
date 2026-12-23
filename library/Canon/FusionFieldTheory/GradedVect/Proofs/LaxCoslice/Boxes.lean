import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# Attaching a box along two overlapping ranges

If in one direction the part of a box that is already present consists of the faces below a
bound `b` and those above a bound `c ≤ b`, attaching the box is local.

## Main results

* `FusionFieldTheory.Codiagonal.isLocal_attach_twoRanges`.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Face part part_mono IsLocal IsBox IsConvex faceVertices faceLabels
  faceIndex embFace topFace pullFaces)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {N r : ℕ} {k : Fin N → SimplexCategory}

/-- Attaching a box with all labels to a set of faces which meets it, in the direction `e`, in
the faces with all vertices at most `b` and those with all vertices at least `c`, where `c ≤ b`,
is local. -/
theorem isLocal_attach_twoRanges {s t : LowerSet (Face r k)} (hle : s ≤ t) {G : Face r k}
    (hne : ∀ i, (G.1 i).Nonempty) (hbox : IsBox G) (hGt : G ∈ t)
    (hcover : ∀ H ∈ t, (∀ i, (H.1 i).Nonempty) → H ∈ s ∨ H ≤ G) (e : Fin N) {b c : ℕ}
    (hcb : c ≤ b)
    (hmem : ∀ H, H ≤ G → (∀ i, (H.1 i).Nonempty) →
      (H ∈ s ↔ (∀ x ∈ H.1 e, x.val ≤ b) ∨ ∀ x ∈ H.1 e, c ≤ x.val)) :
    IsLocal (CobordismLow.Local.Sub.homOfLE (part_mono hle)) := by
  classical
  let s' := s ⊔ LowerSet.Iic G
  have hs't : s' ≤ t := sup_le hle fun H hH ↦ t.lower hH hGt
  have hrest : IsLocal (CobordismLow.Local.Sub.homOfLE (part_mono hs't)) :=
    CobordismLow.Local.isLocal_homOfLE_part hs't (CobordismLow.Local.part_congr fun H hH ↦
      ⟨fun h ↦ hs't h, fun h ↦ hcover H h hH⟩)
  rw [← CobordismLow.Local.Sub.homOfLE_comp (part_mono (le_sup_left : s ≤ s')) (part_mono hs't)]
  refine IsLocal.comp ?_ hrest
  have htop := CobordismLow.Local.embFace_faceVertices G hne
  refine CobordismLow.Local.isLocal_part_attach (faceVertices G hne) (faceLabels G) le_sup_left
    (Or.inr htop.le) (fun H hH ↦ hH.imp id fun hH ↦ hH.trans htop.ge) ?_
  let v := faceVertices G hne e
  let u : LowerSet (Face G.2.card (faceIndex G)) :=
    { carrier := {H | (∀ x ∈ H.1 e, (v x).val ≤ b) ∨ ∀ x ∈ H.1 e, c ≤ (v x).val}
      lower' := fun _ _ hle h ↦ h.imp (fun h x hx ↦ h x (hle.1 e hx))
        fun h x hx ↦ h x (hle.1 e hx) }
  have hu : part (pullFaces (faceVertices G hne) (faceLabels G) s) = part u := by
    refine CobordismLow.Local.part_congr fun H hH ↦ ?_
    refine (hmem (embFace (faceVertices G hne) (faceLabels G) H) ?_ fun i ↦ (hH i).map).trans ?_
    · exact (CobordismLow.Local.embFace_mono _ _ (CobordismLow.Local.le_topFace H)).trans htop.le
    · refine or_congr ?_ ?_ <;>
        exact ⟨fun h x hx ↦ h _ (Finset.mem_map_of_mem _ hx), fun h x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          exact h y hy⟩
  rw [hu]
  refine CobordismLow.Local.isLocal_part_of_short (fun H hH a a' ha ha' ↦ ?_) fun H hH ↦ ?_
  · refine hH.imp (fun h x hx ↦ ?_) fun h x hx ↦ ?_
    · exact (Fin.val_le_of_le (v.monotone (Finset.mem_Icc.1 hx).2)).trans (h _ (ha' e))
    · exact (h _ (ha e)).trans (Fin.val_le_of_le (v.monotone (Finset.mem_Icc.1 hx).1))
  · by_contra hno
    have hno' : ¬((∀ x ∈ H.1 e, (v x).val ≤ b) ∨ ∀ x ∈ H.1 e, c ≤ (v x).val) := hno
    push Not at hno'
    obtain ⟨⟨x, hx, hxb⟩, y, hy, hyc⟩ := hno'
    have hadj := hH.2 e y hy x hx
    have hyx : y < x := v.lt_iff_lt.1 (show (v y).val < (v x).val by omega)
    have hbk : b < (k e).len + 1 := by have := (v x).isLt; omega
    have hbG : (⟨b, hbk⟩ : Fin ((k e).len + 1)) ∈ G.1 e :=
      hbox e _ (Finset.orderEmbOfFin_mem _ _ y) _ (Finset.orderEmbOfFin_mem _ _ x)
        (Finset.mem_Icc.2 ⟨Fin.le_def.2 (show (v y).val ≤ b by omega),
          Fin.le_def.2 (show b ≤ (v x).val by omega)⟩)
    rw [← congrFun (congrArg Prod.fst htop) e] at hbG
    obtain ⟨z, -, hz⟩ := Finset.mem_map.1 hbG
    have hzval : (v z).val = b := congrArg Fin.val hz
    have h1 : z < x := v.lt_iff_lt.1 (show (v z).val < (v x).val by omega)
    have h2 : y < z := v.lt_iff_lt.1 (show (v y).val < (v z).val by omega)
    have h1' : z.val < x.val := h1
    have h2' : y.val < z.val := h2
    omega

end FusionFieldTheory.Codiagonal
