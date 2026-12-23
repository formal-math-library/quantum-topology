/-
The surgery at a node read as a tangle, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeCommute
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeStraight
import Canon.Bridge.Proofs.Clasper.SlabCommutator.DegreeCommute
import Canon.Lemmas.Clasper.RootedSlab.NodeCaps
import Canon.Lemmas.Clasper.RootedSlab.SlotRegions

/-!
# The picture at a node

The surgery at a node is that of the edge followed by those of the two pictures.  A motion into
the layers and a straightening bring the lines after the surgery of the edge into vertical lines
through the layers, with caps below and above; the straightening passes through the surgeries of
the layers.  So the picture at the node is congruent to the straight tangle modulo the sum of
the two degrees, and isotopic to it if no line passes the hole at the far end of the edge.

## Main results

* `Clasper.RootedSlab.isCongruent_nodePicture`
* `Clasper.RootedSlab.isIsotopic_nodePicture`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {ι ι' : Type*} {a b : ℕ} {τA : ι → ℝ × ℂ → ℝ × ℂ} {rA : ι} {ZA : Set ℂ}
  {fA : ℝ × ℂ → ℝ × ℂ} {τB : ι' → ℝ × ℂ → ℝ × ℂ} {rB : ι'} {ZB : Set ℂ} {fB : ℝ × ℂ → ℝ × ℂ}

/-- A point outside the contents of a node is, seen from a slot, outside its disc and band. -/
theorem slotCoord_mem_outer_of_notMem_slotContent {k : Fin 3} (hk : k ≠ 0) {u : ℂ}
    (hu : u ∉ slotContent) : slotCoord k u ∈ outer := by
  refine slotCoord_mem_outer fun h => hu ?_
  refine Or.inr (mem_iUnion₂.2 ⟨k, ?_, _, h, slotDir_mul_slotCoord k u⟩)
  exact (show ∀ j : Fin 3, j ≠ 0 → j ∈ ({1, 2} : Set (Fin 3)) by decide) k hk

/-- A line that passes the hole at the far end of an edge is far from the discs and bands of the
slots `1` and `2`. -/
theorem re_ge_of_flip_mem_hole {u : ℂ} (hu : 26 / 5 - u ∈ hole) : 7 / 2 ≤ u.re := by
  have h := hu.2
  norm_num at h
  linarith

/-- **Lines at a node.**  A line over a band point of one of the two pictures, over the hole at
the far end of the edge or outside is, seen from a slot, over a band point there, outside, or
over the hole at the far end; over a band point or outside it is left alone by the edge. -/
theorem line_cases (hA : IsRootPicture a τA rA ZA fA) (hB : IsRootPicture b τB rB ZB fB) {u : ℂ}
    (hu : (u ∈ (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB) ∨
      26 / 5 - u ∈ hole ∨ u ∉ slotContent ∧ 206 / 100 < ‖21 / 5 - u‖)
    (hH : 26 / 5 - u ∉ hole) :
    slotCoord 1 u ∈ ZA ∪ outer ∧ slotCoord 2 u ∈ ZB ∪ outer ∧
      21 / 10 < ‖u - 1‖ ∧ 206 / 100 < ‖21 / 5 - u‖ := by
  have hband : ∀ {k : Fin 3}, k ≠ 0 → ∀ {v : ℂ}, v ∈ band →
      21 / 10 < ‖slotDir k * v - 1‖ ∧ 206 / 100 < ‖21 / 5 - slotDir k * v‖ := fun hk v hv => by
    refine ⟨(slotDir_mul_mem_outer hk hv).1, ?_⟩
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    have := re_slotDir_mul_lt hk hv
    rw [Complex.sub_re, show (21 / 5 : ℂ).re = 21 / 5 by norm_num]
    linarith
  rcases hu with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | h | ⟨h1, h2⟩
  · have e : slotCoord 1 (slotDir 1 * v) = v := conj_slotDir_mul_cancel 1 v
    exact ⟨.inl (by rwa [e]), .inr (band_subset_outer_slot (j := 1) (by decide)
      (by rw [e]; exact hA.subset_band hv)), hband (by decide) (hA.subset_band hv)⟩
  · have e : slotCoord 2 (slotDir 2 * v) = v := conj_slotDir_mul_cancel 2 v
    exact ⟨.inr (band_subset_outer_slot (j := 2) (by decide)
      (by rw [e]; exact hB.subset_band hv)), .inl (by rwa [e]),
      hband (by decide) (hB.subset_band hv)⟩
  · exact absurd h hH
  · refine ⟨.inr (slotCoord_mem_outer_of_notMem_slotContent (by decide) h1),
      .inr (slotCoord_mem_outer_of_notMem_slotContent (by decide) h1), ?_, h2⟩
    refine not_le.1 fun hle => h1 (Or.inl ?_)
    rwa [mem_closedBall_iff_norm]

/-- The cores of a picture turned to its slot and lifted lie in its layer, and no line over a
band point, over the hole or outside meets them. -/
theorem IsRootPicture.layer_core (h : IsRootPicture a τA rA ZA fA) (k : Fin 3) (c : ℝ)
    {z : ℝ × ℂ} (hz : z ∈ GraphClasper.tubeCores fun x => slotLayer k c ∘ τA x) :
    ∃ q, z = slotLayer k c q ∧ |q.1| ≤ 95 / 100 ∧ ((∃ t, q = stdTube (t, 0)) ∨ q.2 ∈ band) ∧
      (‖q.2 - 1‖ ≤ 21 / 10 ∨ q.2 ∈ band) ∧ q.2 ∉ ZA ∪ hole ∪ outer := by
  rw [GraphClasper.tubeCores_comp] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨ν, S, hf, hS⟩ := h.exchange
  have hqS := hS (hf.cores_subset hq)
  refine ⟨q, rfl, hqS.1.le, ?_, hqS.2, fun hm => ?_⟩
  · obtain ⟨x, t, ht⟩ := mem_iUnion.1 hq
    rcases eq_or_ne x rA with rfl | hx
    · exact .inl ⟨t, by rw [← ht, h.root]⟩
    · exact .inr ((congrArg Prod.snd ht : (τA x (t, 0)).2 = q.2) ▸ h.branch x hx t 0 (by simp))
  · exact h.notMem_tubeCores hm q.1 hq

variable (hA : IsRootPicture a τA rA ZA fA) (hB : IsRootPicture b τB rB ZB fB)
  {ψ W : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} {D : ℝ} {f₀ : ℝ × ℂ → ℝ × ℂ} {Θ : ProductChart}
  {n : ℕ} {p : Fin n → ℂ} {X Y : Canon.SlabTangle n 0}

include hA hB in
/-- **The picture moved into the layers.**  Move the picture `Y` of the edge by the motion `ψ`
into the layers and by `W`, whose support misses the lifted cores.  If at the heights of the
layers the lines so moved are seen from each slot over band points, over the hole or outside,
then the picture `X` at the node moves to the image of that tangle under the two layers. -/
theorem exists_reading (hD : 12 ≤ D) (hψs : ψ.support ⊆ Icc (-D) D ×ˢ univ)
    (hWs : W.support ⊆ Icc (-D) D ×ˢ univ)
    (hWc : ∀ q : ℝ × ℂ, ((∃ t, q = stdTube (t, 0)) ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
      ((slotRot 1 q).1 + 2, (slotRot 1 q).2) ∉ W.support ∧
        ((slotRot 2 q).1 - 2, (slotRot 2 q).2) ∉ W.support)
    (hΘ : Icc (-D) D ⊆ Θ.height '' Ioo 0 1)
    (hf₀ : ∀ x, ψ.toFun 1 (f₀ x) = extend (slotLayer 1 2) (slotLayer 1 2 ∘ fA) id
      (extend (slotLayer 2 (-2)) (slotLayer 2 (-2) ∘ fB) id (ψ.toFun 1 (claspSurgery x))))
    (hX : IsPicture Θ f₀ p X) (hY : IsPicture Θ claspSurgery p Y)
    (hbox : ∀ i h, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2.re < 33 / 20 →
      |(W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).1| ≤ 7 / 2 →
        slotCoord 1 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2 ∈ ZA ∪ hole ∪ outer ∧
          slotCoord 2 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2 ∈ ZB ∪ hole ∪ outer) :
    ∃ Γ Γ' : Canon.SlabTangle n 0, X.IsIsotopic Γ' ∧ Y.IsIsotopic Γ ∧
      (∀ i, Θ.map '' (Γ'.toFun i '' Icc 0 1) =
        extend (slotLayer 1 2) (slotLayer 1 2 ∘ fA) id ''
          (extend (slotLayer 2 (-2)) (slotLayer 2 (-2) ∘ fB) id ''
            (Θ.map '' (Γ.toFun i '' Icc 0 1)))) ∧
      ∀ i, Θ.map '' (Γ.toFun i '' Icc 0 1) =
        (fun h => W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))) '' (Θ.height '' Icc 0 1) := by
  obtain ⟨νA, SA, hfA, hSA⟩ := hA.exchange
  obtain ⟨νB, SB, hfB, hSB⟩ := hB.exchange
  have hsm : ∀ (k : Fin 3) (c : ℝ), ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (slotLayer k c) :=
    fun k c => (contDiff_iff_contDiffAt.2 fun z => (smoothPosAt_slotShift k c z).1).contMDiff
  have hB' := hfB.map (hsm 2 (-2)) (slotLayer_injective 2 (-2))
    (fun z => (smoothPosAt_slotShift 2 (-2) z).preservesAt)
  have hA' := hfA.map (hsm 1 2) (slotLayer_injective 1 2)
    (fun z => (smoothPosAt_slotShift 1 2 z).preservesAt)
  have hF := hB'.comp hA' fun x t w hw => by
    rintro ⟨q, hq, e⟩
    have e' : q.1 + -2 = (τA x (t, w)).1 + 2 := congrArg Prod.fst e
    linarith [(abs_lt.1 (hSB hq).1).2, (abs_lt.1 (hSA (hfA.tube_mem x t w hw)).1).1,
      (abs_lt.1 (hSB hq).1).1]
  set F := extend (slotLayer 1 2) (slotLayer 1 2 ∘ fA) id ∘
    extend (slotLayer 2 (-2)) (slotLayer 2 (-2) ∘ fB) id with hFdef
  have hdisj : Disjoint W.support (GraphClasper.tubeCores
      (Sum.elim (fun x => slotLayer 2 (-2) ∘ τB x) fun x => slotLayer 1 2 ∘ τA x)) := by
    rw [tubeCores_sumElim, disjoint_left]
    rintro z hzW (hz | hz)
    · obtain ⟨q, rfl, h1, h2, -, -⟩ := hB.layer_core 2 (-2) hz
      exact (hWc q (h2.imp id fun hb => ⟨h1, hb⟩)).2
        (by rwa [show ((slotRot 2 q).1 - 2, (slotRot 2 q).2) = slotLayer 2 (-2) q from
          Prod.ext (sub_eq_add_neg q.1 2) rfl])
    · obtain ⟨q, rfl, h1, h2, -, -⟩ := hA.layer_core 1 2 hz
      exact (hWc q (h2.imp id fun hb => ⟨h1, hb⟩)).1 hzW
  obtain ⟨W', hW's, hW'⟩ := hF.exists_isotopy W hdisj
  have hsup : ∀ {U : Set (ℝ × ℂ)}, U ⊆ Icc (-D) D ×ˢ univ →
      U ⊆ (Θ.height '' Ioo 0 1) ×ˢ univ := fun h => h.trans (prod_mono hΘ Subset.rfl)
  have hW's' : W'.support ⊆ Icc (-D) D ×ˢ univ := by
    rw [hW's]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hm : z ∈ slotLayer 2 (-2) '' SB ∪ slotLayer 1 2 '' SA
    · refine ⟨?_, mem_univ _⟩
      rcases apply_mem_of_mem hF (disjoint_left.1 hdisj hz) hm with ⟨q, hq, e⟩ | ⟨q, hq, e⟩ <;>
        rw [← e]
      · obtain ⟨h1, h2⟩ := abs_lt.1 (hSB hq).1
        constructor <;> simp only [slotLayer] <;> linarith
      · obtain ⟨h1, h2⟩ := abs_lt.1 (hSA hq).1
        constructor <;> simp only [slotLayer] <;> linarith
    · rw [hF.apply_of_notMem z hm]
      exact hWs hz
  obtain ⟨Γ, hΓ, hYΓ⟩ := exists_moved_map Θ (ψ.trans W)
    (union_subset (hsup hψs) (hsup hWs)) Y
  obtain ⟨Γ', hΓ', hXΓ⟩ := exists_moved_map Θ (ψ.trans W')
    (union_subset (hsup hψs) (hsup hW's')) X
  -- the lines avoid the lifted cores
  have hcore : ∀ i h, ψ.toFun 1 (claspSurgery (h, p i)) ∉ GraphClasper.tubeCores
      (Sum.elim (fun x => slotLayer 2 (-2) ∘ τB x) fun x => slotLayer 1 2 ∘ τA x) := by
    intro i h hz
    have hzW := W.fixed 1 _ fun hm => disjoint_left.1 hdisj hm hz
    rw [tubeCores_sumElim] at hz
    rcases hz with hz | hz
    · obtain ⟨q, e, h1, -, h3, h4⟩ := hB.layer_core 2 (-2) hz
      obtain ⟨h1a, h1b⟩ := abs_le.1 h1
      have hb := hbox i h (by
        rw [hzW, e]
        exact lt_of_le_of_lt (slotDir_mul_column_bounds (by decide) ⟨by norm_num, h3⟩).1
          (by norm_num)) (by
        rw [hzW, e, abs_le]
        constructor <;> simp only [slotLayer] <;> linarith)
      rw [hzW, e, slotCoord_slotLayer] at hb
      exact h4 hb.2
    · obtain ⟨q, e, h1, -, h3, h4⟩ := hA.layer_core 1 2 hz
      obtain ⟨h1a, h1b⟩ := abs_le.1 h1
      have hb := hbox i h (by
        rw [hzW, e]
        exact lt_of_le_of_lt (slotDir_mul_column_bounds (by decide) ⟨by norm_num, h3⟩).1
          (by norm_num)) (by
        rw [hzW, e, abs_le]
        constructor <;> simp only [slotLayer] <;> linarith)
      rw [hzW, e, slotCoord_slotLayer] at hb
      exact h4 hb.1
  have hseg : ∀ i, Θ.map '' ((Canon.SlabTangle.straight n 0).toFun i '' Icc 0 1) =
      (fun h => (h, p i)) '' (Θ.height '' Icc 0 1) := fun i => by
    rw [image_image, image_image]
    exact image_congr fun t _ => by simp [ProductChart.map, hX.1 i]
  have hΓimg : ∀ i, Θ.map '' (Γ.toFun i '' Icc 0 1) =
      (fun h => W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))) '' (Θ.height '' Icc 0 1) :=
    fun i => by
      have h1 : Θ.map '' (Γ.toFun i '' Icc 0 1) =
          (ψ.trans W).toFun 1 '' (Θ.map '' (Y.toFun i '' Icc 0 1)) := by
        simp only [image_image, hΓ]
      rw [h1, hY.2 i, hseg]
      simp only [image_image, SupportedIsotopy.trans_toFun]
  refine ⟨Γ, Γ', hXΓ, hYΓ, fun i => ?_, hΓimg⟩
  have h1 : Θ.map '' (Γ'.toFun i '' Icc 0 1) =
      (ψ.trans W').toFun 1 '' (Θ.map '' (X.toFun i '' Icc 0 1)) := by
    simp only [image_image, hΓ']
  rw [h1, hX.2 i, hseg, hΓimg]
  simp only [image_image, SupportedIsotopy.trans_toFun, hf₀]
  refine image_congr fun t _ => ?_
  exact hW' 1 _ (hcore i _)

include hA hB in
/-- **Where the lines go.**  The lines of the node, after the surgery of the edge, the motion
into the layers and the straightening. -/
theorem node_lines
    (hW : ∀ u : ℂ, 21 / 10 < ‖u - 1‖ → 206 / 100 < ‖21 / 5 - u‖ → ∀ h : ℝ,
      claspSurgery (h, u) = (h, u) ∧ (W.toFun 1 (ψ.toFun 1 (h, u))).2 = u)
    {num : ℂ → ℝ} (hnum : ∀ i, 26 / 5 - p i ∈ hole → num (p i) ∈ Icc (3 : ℝ) (7 / 2))
    (hH : ∀ i, 26 / 5 - p i ∈ hole → ∀ h,
      (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2.re < 33 / 20 →
        |(W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).1| ≤ 7 / 2 →
          ∃ k, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2 = rootPass k (num (p i)))
    (hp : ∀ i, (p i ∈ (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB) ∨
      26 / 5 - p i ∈ hole ∨ p i ∉ slotContent ∧ 206 / 100 < ‖21 / 5 - p i‖)
    (i : Fin n) (h : ℝ) (hre : (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2.re < 33 / 20)
    (habs : |(W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).1| ≤ 7 / 2) :
    slotCoord 1 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2 ∈ ZA ∪ interior hole ∪ outer ∧
      slotCoord 2 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i)))).2 ∈
        ZB ∪ interior hole ∪ outer := by
  by_cases hi : 26 / 5 - p i ∈ hole
  · obtain ⟨k, hk⟩ := hH i hi h hre habs
    have h1 := slotCoord_one_rootPass (hnum i hi) k
    have h2 := slotCoord_two_rootPass (hnum i hi) k
    rw [hk]
    constructor
    · split_ifs at h1
      exacts [.inr h1, .inl (.inr h1)]
    · split_ifs at h2
      exacts [.inr h2, .inl (.inr h2)]
  · obtain ⟨h1, h2, h3, h4⟩ := line_cases hA hB (hp i) hi
    obtain ⟨e1, e2⟩ := hW _ h3 h4 h
    rw [e1, e2]
    exact ⟨h1.imp .inl id, h2.imp .inl id⟩

open Canon.SlabTangle in
include hA hB in
/-- **The picture at a node.**  Let the heights `[-D, D]` lie in the slab of the chart `Θ` and the
points `p i` be band points of the pictures turned to the slots `1` and `2`, all of them
occurring, or lie over the hole at the far end of the edge, or outside.  Let `f₀` be the surgery
of the edge followed by the two pictures in the layers, and let the edge alone give a straight
picture.  Then the picture under `f₀` is congruent to the straight tangle modulo the sum of the
degrees. -/
theorem isCongruent_nodePicture (hD : 12 ≤ D)
    (hψs : ψ.support ⊆ Icc (-D) D ×ˢ univ)
    (hmotion : ∀ H : Finset ℂ, (∀ u ∈ H, 26 / 5 - u ∈ hole) →
      ∃ (W : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (num : ℂ → ℝ),
        W.support ⊆ Icc (-D) D ×ˢ univ ∧
        (∀ q : ℝ × ℂ, ((∃ t, q = stdTube (t, 0)) ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
          ((slotRot 1 q).1 + 2, (slotRot 1 q).2) ∉ W.support ∧
            ((slotRot 2 q).1 - 2, (slotRot 2 q).2) ∉ W.support) ∧
        MapsTo num H (Icc (3 : ℝ) (7 / 2)) ∧ InjOn num H ∧
        (∀ u : ℂ, 21 / 10 < ‖u - 1‖ → 206 / 100 < ‖21 / 5 - u‖ → ∀ h : ℝ,
          claspSurgery (h, u) = (h, u) ∧ (W.toFun 1 (ψ.toFun 1 (h, u))).2 = u) ∧
        ∀ u ∈ H,
          (∀ h, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2.re < 33 / 20 →
            |(W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).1| ≤ 7 / 2 →
            ∃ k, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 = rootPass k (num u)) ∧
          (∀ k r, |r| ≤ 7 / 2 → ∃ h ∈ Icc (-D) D,
            W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u))) = (r, rootPass k (num u))) ∧
          (∀ h, (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).1 < -(7 / 2) →
            slotCoord 1 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ interior hole →
            slotCoord 1 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ capDisc) ∧
          (∀ h, 7 / 2 < (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).1 →
            slotCoord 2 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ interior hole →
            slotCoord 2 (W.toFun 1 (ψ.toFun 1 (claspSurgery (h, u)))).2 ∈ capDisc))
    (hΘ : Icc (-D) D ⊆ Θ.height '' Ioo 0 1)
    (hf₀ : ∀ x, ψ.toFun 1 (f₀ x) = extend (slotLayer 1 2) (slotLayer 1 2 ∘ fA) id
      (extend (slotLayer 2 (-2)) (slotLayer 2 (-2) ∘ fB) id (ψ.toFun 1 (claspSurgery x))))
    (hp : ∀ i, (p i ∈ (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB) ∨
      26 / 5 - p i ∈ hole ∨ p i ∉ slotContent ∧ 206 / 100 < ‖21 / 5 - p i‖)
    (hZA : (fun v => slotDir 1 * v) '' ZA ⊆ range p)
    (hZB : (fun v => slotDir 2 * v) '' ZB ⊆ range p)
    (hX : IsPicture Θ f₀ p X) (hY : IsPicture Θ claspSurgery p Y)
    (hYs : Y.IsIsotopic (straight n 0)) :
    IsCongruent (2 * (a + b)) X (straight n 0) := by
  classical
  obtain ⟨W, num, hWs, hWc, hnum, -, hW, hH⟩ :=
    hmotion ((Finset.univ.image p).filter fun u => 26 / 5 - u ∈ hole) fun u hu =>
      (Finset.mem_filter.1 hu).2
  have hmemH : ∀ i, 26 / 5 - p i ∈ hole →
      p i ∈ (Finset.univ.image p).filter fun u => 26 / 5 - u ∈ hole := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem p (Finset.mem_univ i), hi⟩
  have hlines := node_lines hA hB hW (fun i hi => hnum (hmemH i hi))
    (fun i hi => (hH _ (hmemH i hi)).1) hp
  obtain ⟨Γ, Γ', hXΓ, hYΓ, hΓ', hΓ⟩ := exists_reading hA hB hD hψs hWs hWc hΘ hf₀ hX hY
    fun i h h1 h2 => (hlines i h h1 h2).imp
      (Or.imp_left (Or.imp_right fun hh => interior_subset hh))
      (Or.imp_left (Or.imp_right fun hh => interior_subset hh))
  -- the vertical lines in the box
  set Q : Set ℂ := {u | (∃ i, p i = u ∧ 26 / 5 - u ∉ hole) ∧ u.re < 33 / 20} ∪
    ⋃ i ∈ {i | 26 / 5 - p i ∈ hole}, range fun k => rootPass k (num (p i)) with hQ
  have hQfin : Q.Finite := ((finite_range p).subset fun u hu => by
    obtain ⟨⟨i, rfl, -⟩, -⟩ := hu
    exact mem_range_self i).union
    ((toFinite {i | 26 / 5 - p i ∈ hole}).biUnion fun i _ => finite_range _)
  obtain ⟨m, q, hq⟩ := hQfin.fin_embedding
  have hmemQ : ∀ x ∈ Θ.map '' Γ.image, x.1 ∈ Icc (-(7 / 2 : ℝ)) (7 / 2) → x.2.re < 33 / 20 →
      x.2 ∈ Q := by
    intro x hx h1 h2
    rw [Canon.SlabTangle.image, image_iUnion] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hΓ i] at hi
    obtain ⟨h, -, rfl⟩ := hi
    by_cases hhole : 26 / 5 - p i ∈ hole
    · obtain ⟨k, hk⟩ := (hH _ (hmemH i hhole)).1 h h2 (abs_le.2 h1)
      exact .inr (mem_iUnion₂.2 ⟨i, hhole, k, hk.symm⟩)
    · obtain ⟨-, -, h3, h4⟩ := line_cases hA hB (hp i) hhole
      obtain ⟨e1, e2⟩ := hW _ h3 h4 h
      dsimp only at h2 ⊢
      rw [e1, e2] at h2 ⊢
      exact .inl ⟨⟨i, rfl, hhole⟩, h2⟩
  have hmem : ∀ u ∈ Q, u.re < 33 / 20 ∧ ∀ r ∈ Icc (-(7 / 2 : ℝ)) (7 / 2),
      (r, u) ∈ Θ.map '' Γ.image := by
    have hin : ∀ i h, h ∈ Icc (-D) D →
        W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i))) ∈ Θ.map '' Γ.image := fun i h hh => by
      rw [Canon.SlabTangle.image, image_iUnion]
      exact mem_iUnion.2 ⟨i, by
        rw [hΓ i]
        exact mem_image_of_mem _ (image_mono Ioo_subset_Icc_self (hΘ hh))⟩
    rintro u (⟨⟨i, rfl, hhole⟩, hre⟩ | hu)
    · refine ⟨hre, fun r hr => ?_⟩
      obtain ⟨-, -, h3, h4⟩ := line_cases hA hB (hp i) hhole
      set g : ℝ → ℝ := fun h => (W.toFun 1 (ψ.toFun 1 (h, p i))).1
      have hg : Continuous g := continuous_fst.comp ((W.contMDiff 1).continuous.comp
        ((ψ.contMDiff 1).continuous.comp (continuous_id.prodMk continuous_const)))
      have hgid : ∀ h, h ∉ Icc (-D) D → g h = h := fun h hh => by
        show (W.toFun 1 (ψ.toFun 1 (h, p i))).1 = h
        rw [ψ.fixed 1 _ fun hm => hh (hψs hm).1, W.fixed 1 _ fun hm => hh (hWs hm).1]
      obtain ⟨h, hh, hgh⟩ := intermediate_value_Icc (by linarith : -(D + 1) ≤ D + 1)
        hg.continuousOn (show r ∈ Icc (g (-(D + 1))) (g (D + 1)) by
          rw [hgid _ fun hm => by linarith [hm.1], hgid _ fun hm => by linarith [hm.2]]
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have hhD : h ∈ Icc (-D) D := by
        by_contra hn
        rw [hgid h hn] at hgh
        subst hgh
        exact hn ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨e1, e2⟩ := hW _ h3 h4 h
      have h5 := hin i h hhD
      rwa [e1, show W.toFun 1 (ψ.toFun 1 (h, p i)) = (r, p i) from Prod.ext hgh e2] at h5
    · obtain ⟨i, hi, k, rfl⟩ := mem_iUnion₂.1 hu
      refine ⟨lt_of_le_of_lt (rootPass_re_le (hnum (hmemH i hi)) k) (by norm_num),
        fun r hr => ?_⟩
      obtain ⟨h, hh, e⟩ := (hH _ (hmemH i hi)).2.1 k r (abs_le.2 hr)
      exact e ▸ hin i h hh
  have hmeet : Θ.map '' Γ.image ∩ Icc (-(7 / 2 : ℝ)) (7 / 2) ×ˢ {ζ : ℂ | ζ.re < 33 / 20} =
      Icc (-(7 / 2 : ℝ)) (7 / 2) ×ˢ range q := by
    rw [hq]
    exact Subset.antisymm (fun x hx => ⟨hx.2.1, hmemQ x hx.1 hx.2.1 hx.2.2⟩)
      fun x hx => ⟨(hmem x.2 hx.2).2 x.1 hx.1, hx.1, (hmem x.2 hx.2).1⟩
  have hqcases : ∀ j, slotCoord 1 (q j) ∈ ZA ∪ interior hole ∪ outer ∧
      slotCoord 2 (q j) ∈ ZB ∪ interior hole ∪ outer := fun j => by
    obtain ⟨hre, hr⟩ := hmem (q j) (hq ▸ mem_range_self j)
    have hx := hr 0 ⟨by norm_num, by norm_num⟩
    rw [Canon.SlabTangle.image, image_iUnion] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hΓ i] at hi
    obtain ⟨h, -, e⟩ := hi
    have := hlines i h (by dsimp only at e; rw [e]; exact hre)
      (by dsimp only at e; rw [e]; norm_num)
    dsimp only at e
    rwa [e] at this
  have hZ : ∀ {k : Fin 3}, k ≠ 0 → ∀ {v : ℂ}, v ∈ band → slotDir k * v ∈ range p →
      slotDir k * v ∈ range q := by
    intro k hk v hv hvp
    obtain ⟨i, hi⟩ := hvp
    have hre := re_slotDir_mul_lt hk hv
    rw [hq]
    refine .inl ⟨⟨i, hi, fun hh => ?_⟩, by linarith⟩
    linarith [re_ge_of_flip_mem_hole hh]
  have hcap : ∀ {k : Fin 3}, k ≠ 0 → ∀ x ∈ Θ.map '' Γ.image,
      slotCoord k x.2 ∈ interior hole →
      ∃ i h, x = W.toFun 1 (ψ.toFun 1 (claspSurgery (h, p i))) ∧ 26 / 5 - p i ∈ hole ∧
        x.1 ∈ Θ.height '' Ioo 0 1 := by
    intro k hk x hx hint
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
    have hx' := mem_image_of_mem Θ.map hyi
    rw [hΓ i] at hx'
    obtain ⟨h, -, e⟩ := hx'
    have hhole : 26 / 5 - p i ∈ hole := by
      by_contra hhole
      obtain ⟨h1, h2, h3, h4⟩ := line_cases hA hB (hp i) hhole
      obtain ⟨e1, e2⟩ := hW _ h3 h4 h
      dsimp only at e
      rw [← e, e1, e2] at hint
      obtain ⟨c1, c2⟩ := interior_subset hint
      have hno : ∀ {Z : Set ℂ}, Z ⊆ band → slotCoord k (p i) ∈ Z ∪ outer → False :=
        fun hZb hm => hm.elim (fun hm => by linarith [(hZb hm).1]) fun hm => by linarith [hm.1]
      obtain rfl | rfl : k = 1 ∨ k = 2 :=
        (show ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 by decide) k hk
      exacts [hno hA.subset_band h1, hno hB.subset_band h2]
    refine ⟨i, h, e.symm, hhole, ?_⟩
    obtain ⟨t, ht, rfl⟩ := hyi
    by_cases hto : t ∈ Ioo (0 : ℝ) 1
    · exact mem_image_of_mem _ (Γ.mem_slab i t hto)
    · exfalso
      have h2 : (Θ.map (Γ.toFun i t)).2 = p i := by
        rw [Γ.toFun_of_notMem_Ioo i hto]
        simpa [ProductChart.map] using hX.1 i
      rw [h2] at hint
      have hcol : ((0 : ℝ), slotCoord k (p i)) ∈ column :=
        ⟨by norm_num, .inl ((interior_subset hint).1.trans (by norm_num))⟩
      have h8 := (slotDir_mul_column_bounds hk hcol).1
      rw [slotDir_mul_slotCoord] at h8
      linarith [re_ge_of_flip_mem_hole hhole]
  have hcomm : ∀ (m : ℕ) (U U' : Canon.SlabTangle m 0), IsCongruent (2 * a) U (straight m 0) →
      IsCongruent (2 * b) U' (straight m 0) →
      IsCongruent (2 * (a + b)) (U.stackOn U') (U'.stackOn U) := fun m U U' h h' => by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · exact IsCongruent.of_le (by omega) (.symm _ _ (h'.stackOn_comm U))
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact (h.stackOn_comm U').of_le (by omega)
    exact isCongruent_stackOn_comm ha hb h h'
  have hcong : IsCongruent (2 * (a + b)) Γ' Γ :=
    isCongruent_of_layers hA hB hcomm Θ
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hΘ) q.injective hmeet
      (fun j => (hqcases j).1) (fun j => (hqcases j).2)
      (fun v hv => hZ (by decide) (hA.subset_band hv) (hZA (mem_image_of_mem _ hv)))
      (fun v hv => hZ (by decide) (hB.subset_band hv) (hZB (mem_image_of_mem _ hv)))
      isCompact_capDisc capDisc_subset_interior_hole isCompact_capDisc
      capDisc_subset_interior_hole
      (fun x hx h1 h2 => by
        obtain ⟨i, h, rfl, hi, h3⟩ := hcap (by decide) x hx h2
        exact ⟨(hH _ (hmemH i hi)).2.2.1 h h1 h2, h3⟩)
      (fun x hx h1 h2 => by
        obtain ⟨i, h, rfl, hi, h3⟩ := hcap (by decide) x hx h2
        exact ⟨(hH _ (hmemH i hi)).2.2.2 h h1 h2, h3⟩) hΓ'
  exact .trans _ _ _ (hXΓ.isCongruent _) (.trans _ _ _ hcong
    (.trans _ _ _ (.symm _ _ (hYΓ.isCongruent _)) (hYs.isCongruent _)))

open Canon.SlabTangle in
include hA hB in
/-- **The picture at a node with the hole unused.**  If no point `p i` lies over the hole at the
far end of the edge, the picture under `f₀` is isotopic to the straight tangle; here `W` is the
straightening for no lines through that hole. -/
theorem isIsotopic_nodePicture (hD : 12 ≤ D) (hψs : ψ.support ⊆ Icc (-D) D ×ˢ univ)
    (hWs : W.support ⊆ Icc (-D) D ×ˢ univ)
    (hWc : ∀ q : ℝ × ℂ, ((∃ t, q = stdTube (t, 0)) ∨ |q.1| ≤ 95 / 100 ∧ q.2 ∈ band) →
      ((slotRot 1 q).1 + 2, (slotRot 1 q).2) ∉ W.support ∧
        ((slotRot 2 q).1 - 2, (slotRot 2 q).2) ∉ W.support)
    (hW : ∀ u : ℂ, 21 / 10 < ‖u - 1‖ → 206 / 100 < ‖21 / 5 - u‖ → ∀ h : ℝ,
      claspSurgery (h, u) = (h, u) ∧ (W.toFun 1 (ψ.toFun 1 (h, u))).2 = u)
    (hΘ : Icc (-D) D ⊆ Θ.height '' Ioo 0 1)
    (hf₀ : ∀ x, ψ.toFun 1 (f₀ x) = extend (slotLayer 1 2) (slotLayer 1 2 ∘ fA) id
      (extend (slotLayer 2 (-2)) (slotLayer 2 (-2) ∘ fB) id (ψ.toFun 1 (claspSurgery x))))
    (hp : ∀ i, (p i ∈ (fun v => slotDir 1 * v) '' ZA ∪ (fun v => slotDir 2 * v) '' ZB) ∨
      26 / 5 - p i ∈ hole ∨ p i ∉ slotContent ∧ 206 / 100 < ‖21 / 5 - p i‖)
    (hno : ∀ i, 26 / 5 - p i ∉ hole)
    (hX : IsPicture Θ f₀ p X) (hY : IsPicture Θ claspSurgery p Y)
    (hYs : Y.IsIsotopic (straight n 0)) :
    X.IsIsotopic (straight n 0) := by
  obtain ⟨Γ, Γ', hXΓ, hYΓ, hΓ', hΓ⟩ := exists_reading hA hB hD hψs hWs hWc hΘ hf₀ hX hY
    fun i h _ _ => by
      obtain ⟨h1, h2, h3, h4⟩ := line_cases hA hB (hp i) (hno i)
      obtain ⟨e1, e2⟩ := hW _ h3 h4 h
      rw [e1, e2]
      exact ⟨h1.imp .inl id, h2.imp .inl id⟩
  have hline : ∀ x ∈ Θ.map '' Γ.image, ∃ i, x.2 = p i := by
    intro x hx
    rw [Canon.SlabTangle.image, image_iUnion] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hΓ i] at hi
    obtain ⟨h, -, rfl⟩ := hi
    obtain ⟨-, -, h3, h4⟩ := line_cases hA hB (hp i) (hno i)
    obtain ⟨e1, e2⟩ := hW _ h3 h4 h
    exact ⟨i, by dsimp only; rw [e1, e2]⟩
  refine .trans _ _ _ hXΓ (.trans _ _ _ ?_ (.trans _ _ _ (.symm _ _ hYΓ) hYs))
  refine isIsotopic_of_layers hA hB Θ ((Icc_subset_Icc (by linarith) (by linarith)).trans hΘ)
    (fun x hx _ h => ?_) (fun x hx _ h => ?_) hΓ'
  · obtain ⟨i, hi⟩ := hline x hx
    rw [hi] at h ⊢
    refine (line_cases hA hB (hp i) (hno i)).1.resolve_right fun ho => ?_
    rcases h with h | h
    · linarith [ho.1, mem_closedBall_iff_norm.1 h]
    · exact ho.2 h
  · obtain ⟨i, hi⟩ := hline x hx
    rw [hi] at h ⊢
    refine (line_cases hA hB (hp i) (hno i)).2.1.resolve_right fun ho => ?_
    rcases h with h | h
    · linarith [ho.1, mem_closedBall_iff_norm.1 h]
    · exact ho.2 h

end Clasper.RootedSlab

end
