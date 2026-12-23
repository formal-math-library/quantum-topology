/-
Motions of a column apart that keep a disc outside which two surfaces agree.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.AgreeingMotions
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion

/-!
# Marks of a column apart

Let two surfaces agree outside a disc and let motions of one column apart from it, one of each
surface, keep the disc.  Outside the disc the motions agree at the points over its rim and at the
marks of the column, and carry each component alike as sets.

## Main results

* `FloerLinks.LocalMaps.planeMap_eq_on_rim`: the motions agree on the rim.
* `FloerLinks.LocalMaps.spaceMap_hole_eq`: they agree at the marks outside.
* `FloerLinks.LocalMaps.spaceMap_mem_image_range`, `exists_spaceMap_eq`: components alike.
-/

noncomputable section

open Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

variable {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁} {c x c₀ c₀' : ℝ × ℝ}
  {r r' ρ₀ ρ₀' s t : ℝ} (hag : AgreeOff G G' c r (Icc s t)) (hst : s < t)
  (M : G.ColumnMotion x r' c₀ ρ₀ s t) (M' : G'.ColumnMotion x r' c₀' ρ₀' s t)
  (hkeep : ∀ u y, ((M.planeFlow u y).1 ∈ Canon.openRoundDisc c r ↔ y.1 ∈ Canon.openRoundDisc c r) ∧
    ((M.planeFlow u y).1 ∈ Canon.roundDisc c r ↔ y.1 ∈ Canon.roundDisc c r))
  (hkeep' : ∀ u y,
    ((M'.planeFlow u y).1 ∈ Canon.openRoundDisc c r ↔ y.1 ∈ Canon.openRoundDisc c r) ∧
    ((M'.planeFlow u y).1 ∈ Canon.roundDisc c r ↔ y.1 ∈ Canon.roundDisc c r))
  {X X' Y' : Canon.DrawnDiagram} (hs : G.IsSliceAt s X.link) (hs' : G'.IsSliceAt s X'.link)
include hag hst hkeep hkeep' hs

/-- The two motions agree at the shadows of the link on the rim of the disc. -/
theorem planeMap_eq_on_rim (hdisj : Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r))
    {n : ℕ} {l : Fin n → Canon.PictureEnd} (hl : X.link.IsRimList c r l) {i : Fin _} {v : ℝ}
    (hv : ((X.link.shadow i v).1 - c.1) ^ 2 + ((X.link.shadow i v).2 - c.2) ^ 2 = r ^ 2) :
    M.planeMap (X.link.shadow i v) = M'.planeMap (X.link.shadow i v) := by
  obtain ⟨j, hj⟩ := hl.2.1 i v hv
  have hout : ((l j).1 0, (l j).1 1) ∉ Canon.openRoundDisc x r' := fun h =>
    disjoint_left.1 hdisj (le_of_lt (α := ℝ) h) (hl.mem_roundDisc j)
  have h := hag.spaceMap_eq_of_isRimList hst.le hs M M' (fun u y => not_congr (hkeep' u y).1) hl
    (fun u y => and_congr (hkeep u y).2 (not_congr (hkeep u y).1))
    (fun u y => and_congr (hkeep' u y).2 (not_congr (hkeep' u y).1)) j
    (hl.notMem_openRoundDisc j) hout
  rw [show X.link.shadow i v = ((l j).1 0, (l j).1 1) by rw [hj]; rfl, ← M.spaceMap_shadow,
    ← M'.spaceMap_shadow, h]

include hs'

omit hkeep' hs in
/-- The two motions agree at the ends at the holes of a cut of the column that are outside. -/
theorem spaceMap_hole_eq (K' : G'.ColumnCut x r' s t X'.drawing Y'.drawing)
    (i : Fin (1 + K'.numOutside)) (j : Fin (K'.numEnds i))
    (hout : ((K'.hole i j).1 0, (K'.hole i j).1 1) ∉ Canon.openRoundDisc c r) :
    M'.spaceMap (K'.hole i j).1 = M.spaceMap (K'.hole i j).1 := by
  have h := K'.isPiece.isHoleList i
  induction i using Fin.addCases with
  | left z =>
    obtain rfl := Subsingleton.elim z 0
    rw [K'.region_hole_disc] at h
    exact hag.symm.spaceMap_eq_of_isRimList hst.le hs' M' M
      (fun u y => not_congr (hkeep u y).1) h
      (fun u y => and_congr (M'.mem_roundDisc_iff u y)
        (not_congr (M'.mem_openRoundDisc_iff u y)))
      (fun u y => and_congr (M.mem_roundDisc_iff u y) (not_congr (M.mem_openRoundDisc_iff u y)))
      j hout (h.notMem_openRoundDisc j)
  | right z =>
    rw [K'.region_hole_outside] at h
    have hP : ((K'.hole (Fin.natAdd 1 z) j).1 0, (K'.hole (Fin.natAdd 1 z) j).1 1) =
        K'.outside z := h.shadow_eq j
    exact hag.symm.spaceMap_eq_of_isSlotList hst.le hs' M' M (fun u y => not_congr (hkeep u y).1)
      X'.drawing h (fun hlt => hout (hP ▸ hlt))
      (fun hlt => K'.outside_notMem z (le_of_lt (α := ℝ) hlt)) j

omit hkeep' hs in
/-- A point of a component outside both discs is carried by the one motion onto the image of the
component by the other. -/
theorem spaceMap_mem_image_range {i : Fin X'.link.numComponents}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range (X'.link.curve i))
    (hout : (p 0, p 1) ∉ Canon.openRoundDisc c r)
    (hout' : (p 0, p 1) ∉ Canon.openRoundDisc x r') :
    M.spaceMap p ∈ M'.spaceMap '' range (X'.link.curve i) := by
  have h := hag.symm.flow_mem hst.le hs' M (fun u y => not_congr (hkeep u y).1)
    (mem_iUnion.2 ⟨i, hp⟩) hout hout'
  exact ⟨_, M'.spaceMap_symm_mem_range_of_path hs' hst.le
    (x := fun σ => (M.flow (σ - s) (p, s)).1)
    ((M.contDiff_flow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).fst).continuousOn
    (fun σ hσ => (h σ hσ).1) (fun σ hσ => (h σ hσ).2) (by simpa [M.flow_zero] using hp),
    M'.spaceMap.apply_symm_apply _⟩

/-- And conversely, from a point outside both. -/
theorem exists_spaceMap_eq {Y : Canon.DrawnDiagram} (ht : G.IsSliceAt t Y.link)
    (ht' : G'.IsSliceAt t Y'.link) {i : Fin X'.link.numComponents}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range (X'.link.curve i))
    (hout : (p 0, p 1) ∉ Canon.openRoundDisc c r)
    (hout' : (p 0, p 1) ∉ Canon.openRoundDisc x r') :
    ∃ y ∈ range (X'.link.curve i), (y 0, y 1) ∉ Canon.openRoundDisc c r ∧
      M.spaceMap y = M'.spaceMap p := by
  obtain ⟨y, hy⟩ := M.spaceMap.surjective (M'.spaceMap p)
  have hsh : M.planeMap (y 0, y 1) = M'.planeMap (p 0, p 1) := by
    rw [← M.spaceMap_shadow, ← M'.spaceMap_shadow, hy]
  have hc : (y 0, y 1) ∉ Canon.openRoundDisc c r := fun hlt => hout <| by
    have h := (hkeep (t - s) ((y 0, y 1), s)).1.2 hlt
    rw [show (M.planeFlow (t - s) ((y 0, y 1), s)).1 = M.planeMap (y 0, y 1) from rfl, hsh] at h
    exact (hkeep' (t - s) ((p 0, p 1), s)).1.1 h
  have hx : (y 0, y 1) ∉ Canon.openRoundDisc x r' := fun hlt => hout' <| by
    rwa [← M.planeMap_mem_openRoundDisc_iff, hsh, M'.planeMap_mem_openRoundDisc_iff] at hlt
  have hnew : M'.spaceMap p ∈ Y'.link.image :=
    (M'.spaceMap_mem_image_iff hst hs' ht' (.inl hout')).2 (mem_iUnion.2 ⟨i, hp⟩)
  have hnewc : ((M'.spaceMap p) 0, (M'.spaceMap p) 1) ∉ Canon.openRoundDisc c r := by
    rw [M'.spaceMap_shadow]
    exact fun h => hout ((hkeep' (t - s) ((p 0, p 1), s)).1.1 h)
  have hyX : y ∈ X.link.image := (M.spaceMap_mem_image_iff hst hs ht (.inl hx)).1 <| by
    rw [hy]
    exact ((hag.agreesOn ht ht' (right_mem_Icc.2 hst.le)).mem_iff _ hnewc).1 hnew
  obtain ⟨k, hk⟩ := mem_iUnion.1
    (((hag.agreesOn hs hs' (left_mem_Icc.2 hst.le)).mem_iff y hc).2 hyX)
  obtain ⟨q, hq, hqe⟩ := spaceMap_mem_image_range hag hst M M' hkeep hs' hk hc hx
  rw [hy] at hqe
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, hb⟩ := hq
  obtain ⟨rfl, -⟩ := X'.link.eq_imp k i b a (hb.trans (M'.spaceMap.injective hqe))
  exact ⟨y, hk, hc, hy⟩

end FloerLinks.LocalMaps

end
