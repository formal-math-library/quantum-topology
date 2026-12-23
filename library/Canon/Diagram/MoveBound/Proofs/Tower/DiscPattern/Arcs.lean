/-
The pattern of a cut piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Points
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.VertexPotential
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeOnce

/-!
# The pattern of a cut piece

The other end of an arc is the other node on the sides joined to a point in its polygon.  The
vertices of a convex polygon have two sides of an arc: the change of side mod two is the number of
edges of the arc that are passed, so no other arc has one end on each side.

## Main definitions

* `LowDimensionalTopology.Tower.IsPlacedCut.pattern`: the pattern.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.between_arcFun`: the arcs are disjoint.
-/

open Set Module Canon NormalSurfaces.Knottedness PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : PatternedComplex}
  {pos : Fin Q.size → E}

/-- The dart of a point seen along a permutation. -/
theorem fst_reversePoint {count : Fin Q.size → ℕ} {f : Equiv.Perm (Fin Q.size)}
    (hf : ∀ d, f (f d) = d) (hc : ∀ d, count (f d) = count d) (p : Point count) :
    (reversePoint f hf hc p).1 = f p.1 := by
  show (if f p.1 = p.1 then p else _ : Point count).1 = _
  split_ifs with h
  · exact h.symm
  · rfl

/-- The gluing keeps the relation of being of one region. -/
theorem sameRegion_glue_glue {d e : Fin Q.size} (he : Q.SameRegion d e) :
    Q.SameRegion (Q.glue d) (Q.glue e) := by
  by_cases hd : Q.kind d = .glued
  · exact sameRegion_glue hd he
  · rw [Q.glue_eq_self hd, Q.glue_eq_self (by rwa [Q.kind_eq_of_sameRegion he])]
    exact he

/-- An inner point of the segment of an edge by its parameter. -/
theorem IsPlaced.mem_openFace_pair (h : IsPlaced Q pos) {d : Fin Q.size} {u v x : E}
    (hu : u ∈ segment ℝ (pos d) (pos (Q.flip d))) (hv : v ∈ segment ℝ (pos d) (pos (Q.flip d)))
    (hx : x ∈ segment ℝ (pos d) (pos (Q.flip d))) (h₁ : param Q pos d u < param Q pos d x)
    (h₂ : param Q pos d x < param Q pos d v) [DecidableEq E] :
    x ∈ openFace ({u, v} : Finset E) := by
  have huv : u ≠ v := fun e => (h₁.trans h₂).ne (by rw [e])
  obtain ⟨hue, -⟩ := h.eq_combo hu
  obtain ⟨hve, -⟩ := h.eq_combo hv
  obtain ⟨hxe, -⟩ := h.eq_combo hx
  set r := param Q pos d u
  set t := param Q pos d v
  set m := param Q pos d x
  have hs : 0 < t - r := by linarith
  refine ⟨fun y => if y = u then (t - m) / (t - r) else (m - r) / (t - r), fun y _ => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> exact div_pos (by linarith) hs
  · rw [Finset.sum_pair huv, if_pos rfl, if_neg huv.symm, ← add_div, div_eq_one_iff_eq hs.ne']
    ring
  · dsimp only
    rw [Finset.sum_pair huv, if_pos rfl, if_neg huv.symm, hxe, hue, hve, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> field_simp <;> ring

namespace IsPlacedCut

variable {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ} {D : Set E}
  (C : IsPlacedCut Q pos K h D) {d : Fin Q.size} {a b τ : Finset E} {u v : E}
include C

/-- The tail of a dart is a vertex. -/
theorem singleton_pos_mem (d : Fin Q.size) : ({pos d} : Finset E) ∈ K.faces := by
  classical
  obtain ⟨s, hs, hps⟩ := exists_face_mem_openFace K
    ((C.side d).subset (left_mem_segment ℝ (pos d) (pos (Q.flip d))))
  have hsA := (C.side d).coe_subset hs hps (left_mem_segment ℝ _ _)
  obtain ⟨w, hw, hw1, hwp⟩ := hps
  have h0 := (C.placed.param_spec d).1
  rw [← hwp, affine_sum_smul _ hw1] at h0
  simp only [smul_eq_mul] at h0
  have hall : ∀ y ∈ s, y = pos d := fun y hy => by
    refine C.placed.eq_of_param_eq (hsA hy) (left_mem_segment ℝ _ _) ?_
    rw [(C.placed.param_spec d).1]
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
      mul_nonneg (hw z hz).le (C.placed.eq_combo (hsA hz)).2.1).1 h0 y hy)).resolve_left
      (hw y hy).ne'
  obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces hs
  exact K.down_closed hs (Finset.singleton_subset_iff.2 (hall y hy ▸ hy))
    (Finset.singleton_nonempty _)

/-- The zero of a node is at no vertex. -/
theorem zeroPoint_ne (ha : a ∈ C.nodes (segment ℝ (pos d) (pos (Q.flip d))))
    (hu : ({u} : Finset E) ∈ K.faces) : zeroPoint K h a ≠ u := fun e => by
  obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 ha
  have := face_eq_of_mem_openFace (C.piece.mem_faces.1 haP).1 hu (C.zeroPoint_spec haP).1
    (by rw [e, openFace_singleton]; rfl)
  rw [this, Finset.card_singleton] at ha₂
  omega

/-- A node whose parameter is between the ends of an edge is that edge. -/
theorem node_eq_pair [DecidableEq E] (p : Point C.count) (hσ : ({u, v} : Finset E) ∈ K.faces)
    (hu : u ∈ segment ℝ (pos p.1) (pos (Q.flip p.1)))
    (hv : v ∈ segment ℝ (pos p.1) (pos (Q.flip p.1)))
    (h₁ : param Q pos p.1 u < param Q pos p.1 (zeroPoint K h (C.node p)))
    (h₂ : param Q pos p.1 (zeroPoint K h (C.node p)) < param Q pos p.1 v) :
    C.node p = {u, v} :=
  face_eq_of_mem_openFace (C.piece.mem_faces.1 (C.mem_nodes.1 (C.node_spec p).1).1).1 hσ
    (C.zeroPoint_spec (C.mem_nodes.1 (C.node_spec p).1).1).1
    (C.placed.mem_openFace_pair hu hv (C.zeroPoint_mem_segment (C.node_spec p).1) h₁ h₂)

variable [FiniteDimensional ℝ E]

open scoped Classical in
/-- **The values at the vertices of a segment count the marked points before them.** -/
theorem potential_segment {A : Set E} (hA : segment ℝ (pos d) (pos (Q.flip d)) ⊆ A)
    {χ : Finset E → ZMod 2} (hχ : ∀ c, c ∉ C.nodes A → χ c = 0) {ψ : E → ZMod 2}
    (hψ : ∀ u v : E, ({u, v} : Finset E) ∈ K.faces → u ∈ A → v ∈ A →
      ψ u + ψ v = χ {u, v}) :
    ∀ v, ({v} : Finset E) ∈ K.faces → v ∈ segment ℝ (pos d) (pos (Q.flip d)) →
      ψ v + ψ (pos d) = ∑ i : Fin (C.count d) with
        param Q pos d (zeroPoint K h (C.node ⟨d, i⟩)) < param Q pos d v, χ (C.node ⟨d, i⟩) := by
  set A' := segment ℝ (pos d) (pos (Q.flip d))
  let N : E → ℕ := fun v => (C.piece.finite.toFinset.filter fun σ : Finset E =>
    (σ : Set E) ⊆ A' ∧ ∀ y ∈ σ, param Q pos d y < param Q pos d v).card
  intro v
  induction hn : N v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  intro hv hvA
  rcases eq_or_ne v (pos d) with rfl | hvp
  · rw [CharTwo.add_self_eq_zero, Finset.sum_eq_zero]
    intro i hi
    have := (C.placed.param_mem_Ioo (C.zeroPoint_mem_openEdge (C.node_spec ⟨d, i⟩).1)).1
    rw [Finset.mem_filter, (C.placed.param_spec d).1] at hi
    linarith [hi.2]
  set t := param Q pos d v
  have ht : 0 < t := lt_of_le_of_ne (C.placed.eq_combo hvA).2.1 fun e => hvp
    (C.placed.eq_of_param_eq hvA (left_mem_segment ℝ _ _)
      (by rw [(C.placed.param_spec d).1]; exact e.symm))
  set G := param Q pos d - ContinuousAffineMap.const ℝ E t
  obtain ⟨σ, hσ, w, hw, hwneg⟩ := exists_coface C.piece.finite (C.side d) (convex_segment _ _)
    (finrank_vectorSpan_segment (C.placed.pos_flip_ne d)) hv (Finset.card_singleton v)
    (by simpa using hvA) (g := G) (by simp [G, t]) (x := v)
    (by rw [openFace_singleton]; rfl) (y := pos d) (left_mem_segment ℝ _ _)
    (by simp [G, (C.placed.param_spec d).1, ht.ne'])
  obtain ⟨hσK, hσ₂, hvσ, hσA⟩ := mem_cofacesIn.1 hσ
  have hwt : param Q pos d w < t := by
    simp [G, (C.placed.param_spec d).1] at hwneg
    nlinarith
  have hwA : w ∈ A' := hσA hw
  have hwv : w ≠ v := fun e => hwt.ne (by rw [e])
  have hσe : ({w, v} : Finset E) = σ := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hw hvσ) (by rw [hσ₂, Finset.card_pair hwv, Finset.card_singleton])
  have hwK := K.down_closed hσK (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
  have hlt : N w < n := hn ▸ Finset.card_lt_card ⟨fun s hs => by
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.1, fun y hy => (hs.2.2 y hy).trans hwt⟩,
    fun hsub => by
      have := hsub (Finset.mem_filter.2 ⟨C.piece.finite.mem_toFinset.2 hwK,
        by simpa using hwA, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hwt⟩)
      exact lt_irrefl _ ((Finset.mem_filter.1 this).2.2 w (by simp))⟩
  have h1 := ih _ hlt w rfl hwK hwA
  have h2 := hψ w v (hσe ▸ hσK) (hA hwA) (hA hvA)
  have hsplit : (Finset.univ.filter fun i : Fin (C.count d) =>
      param Q pos d (zeroPoint K h (C.node ⟨d, i⟩)) < t) =
      (Finset.univ.filter fun i : Fin (C.count d) =>
        param Q pos d (zeroPoint K h (C.node ⟨d, i⟩)) < param Q pos d w) ∪
      Finset.univ.filter fun i : Fin (C.count d) => C.node ⟨d, i⟩ = {w, v} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    obtain ⟨hi, -⟩ := C.node_spec ⟨d, i⟩
    refine ⟨fun hi' => or_iff_not_imp_left.2 fun hle => C.node_eq_pair ⟨d, i⟩ (hσe ▸ hσK) hwA hvA
      (lt_of_le_of_ne (not_lt.1 hle) fun e => C.zeroPoint_ne hi hwK
        (C.placed.eq_of_param_eq (C.zeroPoint_mem_segment hi) hwA e.symm)) hi', ?_⟩
    rintro (hi' | he)
    · exact hi'.trans hwt
    · obtain ⟨hP, -, -⟩ := C.mem_nodes.1 hi
      obtain ⟨c, hc, hc1, hcx⟩ := (C.zeroPoint_spec hP).1
      rw [he] at hc hc1 hcx
      rw [Finset.sum_pair hwv] at hc1
      rw [he, ← hcx, affine_sum_smul _ (by rw [Finset.sum_pair hwv]; exact hc1),
        Finset.sum_pair hwv, smul_eq_mul, smul_eq_mul]
      calc c w * param Q pos d w + c v * t < c w * t + c v * t := by
            nlinarith [hc w (by simp)]
        _ = t := by rw [← add_mul, hc1, one_mul]
  have hσsum : ∑ i : Fin (C.count d) with C.node ⟨d, i⟩ = ({w, v} : Finset E),
      χ (C.node ⟨d, i⟩) = χ {w, v} := by
    by_cases hnode : ({w, v} : Finset E) ∈ C.nodes A
    · obtain ⟨h3, h4, -⟩ := C.mem_nodes.1 hnode
      obtain ⟨i, hi⟩ := C.exists_node (d := d) (C.mem_nodes.2 ⟨h3, h4, hσe ▸ hσA⟩)
      rw [Finset.sum_eq_single_of_mem i (by simp [hi]) fun j hj hji => absurd
        (C.node_mk_injective d ((Finset.mem_filter.1 hj).2.trans hi.symm)) hji, hi]
    · rw [hχ _ hnode]
      exact Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.1 hi).2, hχ _ hnode]
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => ?_), ← h1, hσsum, ← h2]
  · linear_combination -(CharTwo.add_self_eq_zero (ψ w))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  obtain ⟨hP, -, -⟩ := C.mem_nodes.1 (C.node_spec ⟨d, i⟩).1
  obtain ⟨c, hc, hc1, hcx⟩ := (C.zeroPoint_spec hP).1
  rw [hi'] at hc hc1 hcx
  rw [hi', ← hcx, affine_sum_smul _ hc1, Finset.sum_pair hwv, smul_eq_mul, smul_eq_mul] at hi
  rw [Finset.sum_pair hwv] at hc1
  nlinarith [mul_pos (hc v (by simp)) (sub_pos.2 hwt)]

/-- A point has one mate in its region. -/
theorem existsUnique_arc (p : Point C.count) :
    ∃! q : Point C.count, Q.SameRegion p.1 q.1 ∧ q ≠ p ∧
      C.Joined (Tower.facet Q pos p.1) (C.node p) (C.node q) := by
  obtain ⟨b, ⟨hbp, hbr, hb⟩, huniq⟩ := C.existsUnique_end
    (C.node_mem p (Equiv.Perm.SameCycle.refl _ _))
    (C.isRimNode_node p (Equiv.Perm.SameCycle.refl _ _))
  obtain ⟨q, hq, rfl⟩ := C.exists_point hb.2.1 hbr
  refine ⟨q, ⟨hq, fun e => hbp (by rw [e]), hb⟩, fun r ⟨hr, hrp, hrj⟩ => ?_⟩
  exact C.eq_of_node_eq (hr.symm.trans hq) (huniq _
    ⟨fun e => hrp (C.eq_of_node_eq hr.symm e), C.isRimNode_node r hr, hrj⟩)

/-- The other end of an arc. -/
def arcFun (p : Point C.count) : Point C.count :=
  (C.existsUnique_arc p).exists.choose

/-- The other end of an arc is the mate. -/
theorem arcFun_spec (p : Point C.count) : Q.SameRegion p.1 (C.arcFun p).1 ∧ C.arcFun p ≠ p ∧
    C.Joined (Tower.facet Q pos p.1) (C.node p) (C.node (C.arcFun p)) :=
  (C.existsUnique_arc p).exists.choose_spec

/-- The mate is told by its properties. -/
theorem eq_arcFun {p q : Point C.count} (hq : Q.SameRegion p.1 q.1) (hne : q ≠ p)
    (hj : C.Joined (Tower.facet Q pos p.1) (C.node p) (C.node q)) : q = C.arcFun p :=
  (C.existsUnique_arc p).unique ⟨hq, hne, hj⟩ (C.arcFun_spec p)

/-- An arc goes back along itself. -/
theorem arcFun_involutive : Function.Involutive C.arcFun := fun p => by
  obtain ⟨h1, h2, h3⟩ := C.arcFun_spec p
  exact (C.eq_arcFun h1.symm h2.symm (by rw [← facet_congr h1]; exact h3.symm)).symm

/-- The arcs as a permutation. -/
def arcPerm : Equiv.Perm (Point C.count) :=
  C.arcFun_involutive.toPerm C.arcFun

omit [FiniteDimensional ℝ E] in
/-- The gluing keeps the numbers of points. -/
theorem count_glue (d : Fin Q.size) : C.count (Q.glue d) = C.count d := by
  by_cases hd : Q.kind d = .glued
  · exact C.count_reverse (C.placed.pos_glue d hd) (C.placed.pos_flip_glue hd)
  · rw [Q.glue_eq_self hd]

omit [FiniteDimensional ℝ E] in
/-- The flip keeps the numbers of points. -/
theorem count_flip (d : Fin Q.size) : C.count (Q.flip d) = C.count d :=
  C.count_reverse rfl (by rw [Q.flip_flip])

omit [FiniteDimensional ℝ E] in
/-- A point seen from the glued region has its node. -/
theorem node_glue (p : Point C.count) :
    C.node (reversePoint Q.glue Q.glue_glue C.count_glue p) = C.node p :=
  C.node_reversePoint _ _ (fun d hd =>
    ⟨C.placed.pos_glue d ((Q.glue_ne_iff d).1 hd),
      C.placed.pos_flip_glue ((Q.glue_ne_iff d).1 hd)⟩) p

omit [FiniteDimensional ℝ E] in
/-- A point seen from the other region has its node. -/
theorem node_flip (p : Point C.count) :
    C.node (reversePoint Q.flip Q.flip_flip C.count_flip p) = C.node p :=
  C.node_reversePoint _ _ (fun d _ => ⟨rfl, by rw [Q.flip_flip]⟩) p

/-- Glued regions carry the same arcs. -/
theorem arcFun_glue (p : Point C.count) :
    C.arcFun (reversePoint Q.glue Q.glue_glue C.count_glue p) =
      reversePoint Q.glue Q.glue_glue C.count_glue (C.arcFun p) := by
  obtain ⟨h1, h2, h3⟩ := C.arcFun_spec p
  refine (C.eq_arcFun ?_ (fun e => h2 (Equiv.injective _ e)) ?_).symm
  · rw [fst_reversePoint, fst_reversePoint]
    exact sameRegion_glue_glue h1
  · rw [fst_reversePoint, C.placed.facet_glue, C.node_glue, C.node_glue]
    exact h3

/-- A vertex potential of an arc: it changes along an edge exactly when the arc crosses it. -/
theorem exists_sidePotential (p : Point C.count) :
    ∃ (χ : Finset E → ZMod 2) (ψ : E → ZMod 2),
      (∀ c, χ c = 1 ↔ C.Joined (Tower.facet Q pos p.1) (C.node p) c) ∧
      ∀ σ ∈ K.faces, (σ : Set E) ⊆ Tower.facet Q pos p.1 → ∀ u ∈ σ, ∀ v ∈ σ,
        ψ u + ψ v = (open Classical in χ ({u, v} : Finset E)) := by
  classical
  set A := Tower.facet Q pos p.1
  let χ : Finset E → ZMod 2 := fun c => if C.Joined A (C.node p) c then 1 else 0
  have hχ : ∀ {c}, c ∉ C.nodes A → χ c = 0 := fun hc => if_neg fun hj => hc hj.2.1
  obtain ⟨ψ, hψ⟩ := exists_vertexPotential C.piece.finite (C.facet p.1) (convex_convexHull ℝ _)
    (fun u v => χ {u, v}) fun σ hσ hσA u hu v hv w hw => by
      have hdiag : ∀ z : E, χ ({z} : Finset E) = 0 := fun z => hχ fun hz => by
        simpa using (C.mem_nodes.1 hz).2.1
      rcases eq_or_ne u v with rfl | huv
      · simp [hdiag]
      rcases eq_or_ne v w with rfl | hvw
      · simp [hdiag]
      rcases eq_or_ne u w with rfl | huw
      · rw [Finset.pair_comm v u, CharTwo.add_self_eq_zero]
        simp [hdiag]
      set τ : Finset E := {u, v, w} with hτdef
      have hτσ : τ ⊆ σ := by simp [hτdef, Finset.insert_subset_iff, hu, hv, hw]
      have hτK := K.down_closed hσ hτσ (Finset.insert_nonempty _ _)
      have hτ3 : τ.card = 3 := by simp [hτdef, huv, hvw, huw]
      suffices χ {u, v} + χ {v, w} + χ {u, w} = 0 by
        revert this
        generalize χ {u, v} = i, χ {v, w} = j, χ {u, w} = k
        revert i j k
        decide
      have hall : ∀ c ⊆ τ, c.card = 2 → c = {u, v} ∨ c = {v, w} ∨ c = {u, w} := fun c hc hc2 => by
        obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.1 hc2
        simp only [hτdef, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton] at hc
        rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with rfl | rfl | rfl <;>
          simp [Finset.pair_comm] at hyz ⊢
      have hsum : ∑ c ∈ ({{u, v}, {v, w}, {u, w}} : Finset (Finset E)), χ c =
          χ {u, v} + χ {v, w} + χ {u, w} := by
        rw [Finset.sum_insert, Finset.sum_pair, add_assoc]
        · exact fun e => by
            have : v ∈ ({u, w} : Finset E) := e ▸ Finset.mem_insert_self v _
            simp [huv.symm, hvw] at this
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor <;> intro e
          · have : u ∈ ({v, w} : Finset E) := e ▸ Finset.mem_insert_self u _
            simp [huv, huw] at this
          · have : v ∈ ({u, w} : Finset E) := e ▸ by simp
            simp [huv.symm, hvw] at this
      rw [← hsum]
      by_cases hex : ∃ c ∈ ({{u, v}, {v, w}, {u, w}} : Finset (Finset E)), c ∈ C.nodes A
      swap
      · exact Finset.sum_eq_zero fun c hc => hχ fun hn => hex ⟨c, hc, hn⟩
      obtain ⟨c, hc, hcA⟩ := hex
      have hcτ : c ⊆ τ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> simp [hτdef, Finset.insert_subset_iff]
      obtain ⟨hcP, -, -⟩ := C.mem_nodes.1 hcA
      have hτl : τ ∈ C.links A := C.mem_links.2 ⟨(C.piece.mem_faces_iff_of_subset
        (C.piece.mem_faces.1 hcP).1 (C.piece.mem_faces.1 hcP).2.1 hτK hcτ).1 hcP, hτ3,
        (Finset.coe_subset.2 hτσ).trans hσA⟩
      obtain ⟨r, r', hrr, hr, hr', hrA, hrA', hnodes⟩ := C.exists_nodes_of_link hτl
      rw [← Finset.sum_subset (s₁ := {r, r'}) (fun e he => ?_) fun e he hne => hχ fun hn => hne ?_,
        Finset.sum_pair hrr]
      · have hj := C.joined_of_link hτl hr hr' hrA hrA'
        simp only [χ]
        by_cases hrj : C.Joined A (C.node p) r
        · rw [if_pos hrj, if_pos (hrj.trans hj), CharTwo.add_self_eq_zero]
        · rw [if_neg hrj, if_neg fun e => hrj (e.trans hj.symm), add_zero]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he with rfl | rfl
        exacts [hall _ hr (C.mem_nodes.1 hrA).2.1, hall _ hr' (C.mem_nodes.1 hrA').2.1]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he with rfl | rfl | rfl <;>
          exact hnodes _ hn (by simp [hτdef, Finset.insert_subset_iff])
  exact ⟨χ, ψ, fun c => by simp [χ], hψ⟩

/-- **The arcs are disjoint.** -/
theorem between_arcFun (p q : Point C.count)
    (hb : Between p.place (C.arcFun p).place q.place) :
    Between p.place (C.arcFun p).place (C.arcFun q).place := by
  classical
  set d₀ := p.1
  set A := Tower.facet Q pos d₀
  obtain ⟨hp', hpne, hpj⟩ := C.arcFun_spec p
  obtain ⟨hq', -, hqj⟩ := C.arcFun_spec q
  have hpr : Q.SameRegion d₀ q.1 := hb.sameRegion
  have hpr' : Q.SameRegion d₀ (C.arcFun q).1 := hpr.trans hq'
  have hrefl : Q.SameRegion d₀ p.1 := Equiv.Perm.SameCycle.refl _ _
  have hqA : Tower.facet Q pos q.1 = A := (facet_congr hpr).symm
  rw [hqA] at hqj
  obtain ⟨χ, ψ, hχ, hψ⟩ := C.exists_sidePotential p
  have hχ0 : ∀ c, ¬ C.Joined A (C.node p) c → χ c = 0 := fun c hc =>
    (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ fun e => hc ((hχ c).1 e)
  have hχmem : ∀ {z : Point C.count}, Q.SameRegion d₀ z.1 →
      χ (C.node z) = if z = p ∨ z = C.arcFun p then 1 else 0 := fun {z} hz => by
    split_ifs with he
    · refine (hχ _).2 ?_
      rcases he with rfl | rfl
      exacts [C.joined_refl (C.node_mem _ hrefl), hpj]
    · push Not at he
      exact hχ0 _ fun hj => he.2 (C.eq_arcFun hz he.1 hj)
  have hedge : ∀ u v : E, ({u, v} : Finset E) ∈ K.faces → u ∈ A → v ∈ A →
      ψ u + ψ v = χ {u, v} := fun u v huv hu hv =>
    hψ _ huv (show _ ⊆ A by simp [Set.insert_subset_iff, hu, hv]) u (by simp) v (by simp)
  have hseg : ∀ {e}, Q.SameRegion d₀ e → ∀ v, ({v} : Finset E) ∈ K.faces →
      v ∈ segment ℝ (pos e) (pos (Q.flip e)) → ψ v + ψ (pos e) = ∑ i : Fin (C.count e) with
        param Q pos e (zeroPoint K h (C.node ⟨e, i⟩)) < param Q pos e v, χ (C.node ⟨e, i⟩) :=
    fun {e} he => C.potential_segment (C.placed.segment_subset_facet he)
      (fun c hc => hχ0 c fun hj => hc hj.2.1) hedge
  -- the side at the places
  let f : Place C.count → ZMod 2 := fun x =>
    ψ (pos x.1) + ∑ i : Fin (C.count x.1) with i.1 < x.2.1, χ (C.node ⟨x.1, i⟩)
  have hstep : ∀ x : Place C.count, Q.SameRegion d₀ x.1 →
      f (succPlace C.count x) = f x + if hlt : x.2.1 < C.count x.1 then
        χ (C.node ⟨x.1, ⟨x.2.1, hlt⟩⟩) else 0 := fun x hx => by
    rcases x with ⟨e, i⟩
    by_cases hlt : i.1 < C.count e
    · rw [succPlace, dif_pos hlt, dif_pos hlt]
      show ψ (pos e) + _ = ψ (pos e) + _ + _
      rw [add_assoc]
      refine congrArg _ ?_
      rw [show (Finset.univ.filter fun k : Fin (C.count e) => k.1 < i.1 + 1) =
          insert ⟨i.1, hlt⟩ (Finset.univ.filter fun k : Fin (C.count e) => k.1 < i.1) by
        ext k; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
    · rw [succPlace, dif_neg hlt, dif_neg hlt, add_zero]
      have hall : (Finset.univ.filter fun k : Fin (C.count e) => k.1 < i.1) = Finset.univ :=
        Finset.filter_true_of_mem fun k _ => by have := k.2; omega
      have h1 := hseg hx (pos (Q.flip e)) (C.singleton_pos_mem _) (right_mem_segment ℝ _ _)
      rw [(C.placed.param_spec e).2, Finset.filter_true_of_mem fun k _ =>
        (C.placed.param_mem_Ioo (C.zeroPoint_mem_openEdge (C.node_spec ⟨e, k⟩).1)).2] at h1
      show ψ (pos (Q.next e)) + _ = ψ (pos e) + _
      rw [hall, C.placed.pos_next, ← h1]
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, Fin.val_zero]
      linear_combination -(CharTwo.add_self_eq_zero (ψ (pos e)))
  -- a point off the arc has the side of its node
  let g : Finset E → ZMod 2 → Prop := fun c s =>
    ¬ C.Joined A (C.node p) c ∧ ∀ u ∈ c, ψ u = s
  have hside : ∀ {z : Point C.count}, Q.SameRegion d₀ z.1 → z ≠ p → z ≠ C.arcFun p →
      g (C.node z) (f z.place) := fun {z} hz hzp hzp' => by
    obtain ⟨e, i⟩ := z
    have hχi : χ (C.node ⟨e, i⟩) = 0 := by rw [hχmem hz, if_neg]; tauto
    obtain ⟨hnP, hn2, hnA⟩ := C.mem_nodes.1 (C.node_spec ⟨e, i⟩).1
    have hnK := (C.piece.mem_faces.1 hnP).1
    refine ⟨fun hj => zero_ne_one (hχi.symm.trans ((hχ _).2 hj)), fun u hu => ?_⟩
    obtain ⟨w, hw, hwlt⟩ : ∃ w ∈ C.node ⟨e, i⟩, param Q pos e w <
        param Q pos e (zeroPoint K h (C.node ⟨e, i⟩)) := by
      by_contra! hall
      obtain ⟨c, hc, hc1, hcx⟩ := (C.zeroPoint_spec hnP).1
      obtain ⟨y, z, hyz, hyzn⟩ := Finset.card_eq_two.1 hn2
      have hy := hall y (by rw [hyzn]; simp)
      have hz := hall z (by rw [hyzn]; simp)
      have hval : param Q pos e (zeroPoint K h (C.node ⟨e, i⟩)) =
          c y * param Q pos e y + c z * param Q pos e z := by
        conv_lhs => rw [← hcx]
        rw [affine_sum_smul _ hc1, hyzn, Finset.sum_pair hyz]; rfl
      rw [hyzn, Finset.sum_pair hyz] at hc1
      have hcy := hc y (by rw [hyzn]; simp)
      have hcz := hc z (by rw [hyzn]; simp)
      set m := param Q pos e (zeroPoint K h (C.node ⟨e, i⟩))
      have h1 : c y * (param Q pos e y - m) + c z * (param Q pos e z - m) = 0 := by
        linear_combination -hval - m * hc1
      have h2 := mul_nonneg hcy.le (sub_nonneg.2 hy)
      have h3 := mul_nonneg hcz.le (sub_nonneg.2 hz)
      have h4 := (mul_eq_zero.1 (show c y * (param Q pos e y - m) = 0 by linarith)).resolve_left
        hcy.ne'
      have h5 := (mul_eq_zero.1 (show c z * (param Q pos e z - m) = 0 by linarith)).resolve_left
        hcz.ne'
      have : param Q pos e y = param Q pos e z := by linarith
      exact hyz (C.placed.eq_of_param_eq (hnA (by rw [hyzn]; simp)) (hnA (by rw [hyzn]; simp))
        this)
    have hpair : ∀ y ∈ C.node ⟨e, i⟩, ψ y = ψ w := fun y hy => by
      rcases eq_or_ne w y with rfl | hne
      · rfl
      have he : C.node ⟨e, i⟩ = {w, y} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hy))
        (by rw [hn2, Finset.card_pair hne])).symm
      have h2 := hedge w y (he ▸ hnK) (C.placed.segment_subset_facet hz (hnA hw))
        (C.placed.segment_subset_facet hz (hnA hy))
      rw [← he, hχi] at h2
      exact (CharTwo.add_eq_zero.1 h2).symm
    rw [hpair u hu]
    have h1 := hseg hz w (K.down_closed hnK (Finset.singleton_subset_iff.2 hw)
      (Finset.singleton_nonempty w)) (hnA hw)
    show ψ w = ψ (pos e) + ∑ k : Fin (C.count e) with k.1 < i.1 + 1, χ (C.node ⟨e, k⟩)
    rw [show (Finset.univ.filter fun k : Fin (C.count e) => k.1 < i.1 + 1) =
        insert i (Finset.univ.filter fun k : Fin (C.count e) => k < i) by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        ← Fin.val_fin_lt]
      omega, Finset.sum_insert (by simp), hχi, zero_add,
      show (Finset.univ.filter fun k : Fin (C.count e) => k < i) =
        Finset.univ.filter fun k : Fin (C.count e) =>
          param Q pos e (zeroPoint K h (C.node ⟨e, k⟩)) < param Q pos e w from ?_, ← h1]
    · linear_combination -(CharTwo.add_self_eq_zero (ψ (pos e)))
    refine Finset.filter_congr fun k _ => ⟨fun hk => ?_,
      fun hk => (C.param_node_lt e).1 (hk.trans hwlt)⟩
    by_contra! hle
    obtain ⟨hkn, -⟩ := C.node_spec ⟨e, k⟩
    have hlt := lt_of_le_of_ne hle fun e' => C.zeroPoint_ne hkn (K.down_closed hnK
      (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w))
      (C.placed.eq_of_param_eq (C.zeroPoint_mem_segment hkn) (hnA hw) e'.symm)
    obtain ⟨v, hv, hvgt⟩ : ∃ v ∈ C.node ⟨e, i⟩, param Q pos e
        (zeroPoint K h (C.node ⟨e, k⟩)) < param Q pos e v := by
      by_contra! hall
      obtain ⟨c, hc, hc1, hcx⟩ := (C.zeroPoint_spec hnP).1
      refine ((C.param_node_lt e).2 hk).not_ge ?_
      conv_lhs => rw [← hcx]
      rw [affine_sum_smul _ hc1]
      calc ∑ y ∈ C.node ⟨e, i⟩, c y • param Q pos e y
          ≤ ∑ y ∈ C.node ⟨e, i⟩, c y * param Q pos e (zeroPoint K h (C.node ⟨e, k⟩)) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hall y hy) (hc y hy).le
        _ = _ := by rw [← Finset.sum_mul, hc1, one_mul]
    have he : C.node ⟨e, i⟩ = {w, v} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv))
      (by rw [hn2, Finset.card_pair fun e' => (hlt.trans hvgt).ne (by rw [e'])])).symm
    exact hk.ne (C.node_mk_injective e
      ((C.node_eq_pair ⟨e, k⟩ (he ▸ hnK) (hnA hw) (hnA hv) hlt hvgt).trans he.symm))
  have hqp : q ≠ p := fun e => not_between_left hp' (e ▸ hb)
  have hqp' : q ≠ C.arcFun p := fun e => not_between_right hp' (e ▸ hb)
  have hq'p : C.arcFun q ≠ p := fun e => hqp' (by rw [← e, C.arcFun_involutive q])
  have hq'p' : C.arcFun q ≠ C.arcFun p := fun e => hqp (C.arcFun_involutive.injective e)
  have hsame : f q.place = f (C.arcFun q).place := by
    have hg : g (C.node q) = g (C.node (C.arcFun q)) := by
      refine C.eq_of_joined (g := g) (fun τ hτ a ha b hbA haτ hbτ => ?_) hqj
      have hiff : C.Joined A (C.node p) a ↔ C.Joined A (C.node p) b :=
        ⟨fun hj => hj.trans (C.joined_of_link hτ haτ hbτ ha hbA),
          fun hj => hj.trans (C.joined_of_link hτ hbτ haτ hbA ha)⟩
      obtain ⟨hτP, -, hτA⟩ := C.mem_links.1 hτ
      funext s
      refine propext ((and_congr_right ?_).trans (and_congr_left' (not_congr hiff)))
      intro hna
      have heq : ∀ u ∈ τ, ∀ v ∈ τ, ψ u = ψ v := fun u hu v hv => by
        refine CharTwo.add_eq_zero.1 ((hψ τ (C.piece.mem_faces.1 hτP).1 hτA u hu v hv).trans
          (hχ0 _ fun hj => hna ?_))
        exact hj.trans (C.joined_of_link hτ
          (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) haτ hj.2.1 ha)
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.1 (show 0 < a.card by rw [(C.mem_nodes.1 ha).2.1]; simp)
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (show 0 < b.card by rw [(C.mem_nodes.1 hbA).2.1]; simp)
      exact ⟨fun hs u hu => (heq u (hbτ hu) u₀ (haτ hu₀)).trans (hs u₀ hu₀),
        fun hs u hu => (heq u (haτ hu) v₀ (hbτ hv₀)).trans (hs v₀ hv₀)⟩
    have h1 := hside hpr hqp hqp'
    rw [hg] at h1
    obtain ⟨-, h2⟩ := hside hpr' hq'p hq'p'
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (C.node (C.arcFun q)).card by
      rw [(C.mem_nodes.1 (C.node_spec _).1).2.1]; simp)
    exact (h1.2 u hu).symm.trans (h2 u hu)
  -- the side in positions
  set i₁ := rimPos d₀ p
  set i₂ := rimPos d₀ (C.arcFun p)
  have hpos : ∀ n, n < rimLength C.count d₀ → f (rimPlace C.count d₀ n) =
      f (rimPlace C.count d₀ 0) + ((if i₁ ≤ n then 1 else 0) + if i₂ ≤ n then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [if_neg (by simp [i₁, rimPos]), if_neg (by simp [i₂, rimPos]), add_zero, add_zero]
    | succ n ih =>
      intro hn
      set x := rimPlace C.count d₀ n with hxdef
      have hx : Q.SameRegion d₀ x.1 := sameRegion_iterate_succPlace (⟨d₀, 0⟩ : Place C.count) n
      have hsucc : rimPlace C.count d₀ (n + 1) = succPlace C.count x :=
        Function.iterate_succ_apply' _ _ _
      have hiff : ∀ (hlt : x.2.1 < C.count x.1) {z : Point C.count}, Q.SameRegion d₀ z.1 →
          ((⟨x.1, ⟨x.2.1, hlt⟩⟩ : Point C.count) = z ↔ rimPos d₀ z = n + 1) := by
        intro hlt z hz
        have hpl : rimPlace C.count d₀ (n + 1) =
            Point.place (⟨x.1, ⟨x.2.1, hlt⟩⟩ : Point C.count) := by
          rw [hsucc, succPlace, dif_pos hlt]; rfl
        constructor
        · rintro rfl
          exact rimPlace_injOn d₀ (rimPos_lt hz) hn ((rimPlace_rimPos hz).trans hpl.symm)
        · intro e
          exact Pattern.place_injective (hpl.symm.trans (by rw [← e]; exact rimPlace_rimPos hz))
      have hcorner : ¬ x.2.1 < C.count x.1 → ∀ {z : Point C.count}, Q.SameRegion d₀ z.1 →
          rimPos d₀ z ≠ n + 1 := fun hlt z hz e => by
        have h1 := rimPlace_rimPos hz
        rw [e, hsucc, succPlace, dif_neg hlt] at h1
        have h2 := congrArg (fun y : Place C.count => y.2.1) h1
        simp [Point.place] at h2
      have hne12 : i₁ ≠ i₂ := fun e => hpne (eq_of_rimPos_eq hp' hrefl e.symm)
      rw [hsucc, hstep x hx, ih (by omega), add_assoc]
      refine congrArg _ ?_
      by_cases hlt : x.2.1 < C.count x.1
      · rw [dif_pos hlt, hχmem (z := ⟨x.1, ⟨x.2.1, hlt⟩⟩) hx]
        simp only [hiff hlt hrefl, hiff hlt hp']
        change ((if i₁ ≤ n then 1 else 0) + if i₂ ≤ n then 1 else 0) +
          (if i₁ = n + 1 ∨ i₂ = n + 1 then (1 : ZMod 2) else 0) =
          (if i₁ ≤ n + 1 then 1 else 0) + if i₂ ≤ n + 1 then 1 else 0
        split_ifs <;> first | omega | decide
      · have h1 : i₁ ≠ n + 1 := hcorner hlt hrefl
        have h2 : i₂ ≠ n + 1 := hcorner hlt hp'
        rw [dif_neg hlt, add_zero]
        split_ifs <;> first | omega | rfl
  have h1 := hpos _ (rimPos_lt hpr)
  have h2 := hpos _ (rimPos_lt hpr')
  rw [rimPlace_rimPos hpr] at h1
  rw [rimPlace_rimPos hpr'] at h2
  have hpar := add_left_cancel (h1.symm.trans (hsame.trans h2))
  have n1 : rimPos d₀ q ≠ i₁ := fun e => hqp (eq_of_rimPos_eq hpr hrefl e)
  have n2 : rimPos d₀ q ≠ i₂ := fun e => hqp' (eq_of_rimPos_eq hpr hp' e)
  have n3 : rimPos d₀ (C.arcFun q) ≠ i₁ := fun e => hq'p (eq_of_rimPos_eq hpr' hrefl e)
  have n4 : rimPos d₀ (C.arcFun q) ≠ i₂ := fun e => hq'p' (eq_of_rimPos_eq hpr' hp' e)
  have hb' := (between_place_iff hrefl hp' hpr).1 hb
  refine (between_place_iff hrefl hp' hpr').2 ?_
  split_ifs at hpar with k1 k2 k3 k4 <;> first
    | omega
    | exact absurd hpar (by decide)

/-- **The pattern of a cut piece.** -/
def pattern (hcap : ∀ d, Q.kind d = .cap → C.count d = 0) : Q.Pattern where
  count := C.count
  count_flip := C.count_flip
  count_glue := C.count_glue
  count_eq_zero_of_cap := hcap
  arc := C.arcPerm
  arc_arc := C.arcFun_involutive
  arc_ne p := (C.arcFun_spec p).2.1
  sameRegion_arc p := (C.arcFun_spec p).1
  between_arc := C.between_arcFun
  arc_glue := C.arcFun_glue

end IsPlacedCut

end LowDimensionalTopology.Tower
