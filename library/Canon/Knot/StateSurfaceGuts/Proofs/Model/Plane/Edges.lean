/-
The edges of the discs of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges.Order
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges.Rim

/-!
# The edges of the discs of a plane system

Each collar of a face puts one gap between two edges of its disc, next to which lie its two
corners.  So there are as many edges as collars, and if the far corner of each collar is joined
off the windows to the near corner of the next one, the edges are met in that cyclic order, one
way or the other.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.nearCorner`, `farCorner`: the corners of a collar.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_gapWindows`: each gap is in the window
  of a collar, from end to end.
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_slot`
-/

open Set Topology Metric Real

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n}

/-- A point of the inner end of the collar `k`. -/
def endPoint (X : BoxSystem D) (k : D.crossings × Bool) (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  X.stripPlane k.1 (p, StripFigure.sign k.2 * (3 / 2))

/-- The corner of a collar where its edge starts. -/
def nearCorner (X : BoxSystem D) (k : D.crossings × Bool) : EuclideanSpace ℝ (Fin 2) :=
  X.endPoint k (StripFigure.sign k.2)

/-- The other corner of a collar. -/
def farCorner (X : BoxSystem D) (k : D.crossings × Bool) : EuclideanSpace ℝ (Fin 2) :=
  X.endPoint k (-StripFigure.sign k.2)

variable {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))} {r R : ℝ}

/-- The inner end of a collar of a face is on its frontier. -/
theorem IsFace.endPoint_mem_frontier (hK : X.IsFace K) {k : D.crossings × Bool}
    (hk : k ∈ X.sideSet K) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    X.endPoint k p ∈ frontier K := by
  rw [hK.isOpen.frontier_eq]
  refine ⟨mem_closure_of_side hk hp ?_, fun h => hK.subset_compl h (Or.inr ?_)⟩
  · rw [← mul_assoc, StripFigure.sign_mul_sign]; norm_num
  · refine mem_iUnion.2 ⟨k.1, _, ⟨hp, ?_⟩, rfl⟩
    show StripFigure.sign k.2 * (3 / 2) ∈ Icc (-(3 / 2) : ℝ) (3 / 2)
    cases k.2 <;> norm_num [StripFigure.sign]

/-- The inner end of a collar is in the windows only in the middle. -/
theorem endPoint_notMem_window {k : D.crossings × Bool} {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hp' : crossingWidth / 4 ≤ |p|) : X.endPoint k p ∉ X.window K := fun h => by
  obtain ⟨l, -, p', hp'', e⟩ := mem_iUnion₂.1 h
  have hc := crossingWidth_mem
  obtain ⟨-, rfl⟩ := X.stripPlane_end_inj
    (show p' ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hp''.1, hc.2], by linarith [hp''.2, hc.2]⟩) hp e
  exact hp'.not_gt (abs_lt.2 hp'')

/-- The corners are fixed by the straightening. -/
theorem straighten_endPoint (s : ℝ) {k : D.crossings × Bool} (hk : k ∈ X.sideSet K) {p : ℝ}
    (hp : |p| = 1) : X.straighten K s (X.endPoint k p) = X.endPoint k p := by
  have ht : |StripFigure.sign k.2 * (3 / 2)| = 3 / 2 := by
    cases k.2 <;> norm_num [StripFigure.sign]
  unfold endPoint
  rw [straighten_of_isCollar (x := k.1) (p := p) (t := StripFigure.sign k.2 * (3 / 2))
    ⟨enters_of_side (e := k.2) hk, abs_le.1 hp.le,
      by show |StripFigure.sign k.2 * (3 / 2)| ∈ Icc (3 / 2) BoxLeaf.reach
         rw [ht]; norm_num [BoxLeaf.reach], rfl⟩, straightPos_of_abs_eq_one hp]

/-- Every collar is in one face. -/
theorem exists_face_sideSet (X : BoxSystem D) (k : D.crossings × Bool) :
    ∃ K, X.IsFace K ∧ k ∈ X.sideSet K := by
  obtain ⟨P, hP⟩ := StripFigure.region_nonempty (true, k.2)
  have hq := image_region_subset_compl k.1 (true, k.2) (mem_image_of_mem (X.stripPlane k.1) hP)
  have hK : X.IsFace (connectedComponentIn X.faceGraphᶜ (X.stripPlane k.1 P)) := ⟨_, hq, rfl⟩
  exact ⟨_, hK, hK.region_subset hP (mem_connectedComponentIn hq)⟩

/-- A collar is in one face only. -/
theorem IsFace.eq_of_mem_sideSet {K' : Set (EuclideanSpace ℝ (Fin 2))} (hK : X.IsFace K)
    (hK' : X.IsFace K') {k : D.crossings × Bool} (h : k ∈ X.sideSet K) (h' : k ∈ X.sideSet K') :
    K = K' :=
  let ⟨_, hP⟩ := StripFigure.region_nonempty (true, k.2)
  hK.eq_of_mem hK' (h (mem_image_of_mem _ hP)) (h' (mem_image_of_mem _ hP))

namespace IsPlaneSystem

variable {Y : Type*} [TopologicalSpace Y] {P : Set Y} {m : ℕ}
  {proj : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {Ds : DiscSystem P m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}

/-- **The gaps are in the windows**, one in each, from end to end: a map of the rim onto the
frontier of a face under which the edges are the points off the windows takes each gap into the
window of a collar, its ends to the two ends of it. -/
theorem exists_gapWindows {i : Fin m} {φ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2)}
    (hφc : Continuous φ) (hφ : BijOn φ {z | ‖(z : ℂ)‖ = 1} (frontier K))
    (hedge : ∀ z, z ∈ Ds.edges i ↔ ‖(z : ℂ)‖ = 1 ∧ φ z ∉ X.window K) :
    ∃ g : Fin (Ds.sides i) → X.sideSet K, Function.Injective g ∧
      (∀ j : Fin (Ds.sides i), φ '' (DiscSystem.rimPoint '' Ioo
          (π * (2 * (j : ℕ) + 1) / Ds.sides i) (π * (2 * (j : ℕ) + 2) / Ds.sides i)) ⊆
        X.endPoint (g j) '' Icc (-(crossingWidth / 4)) (crossingWidth / 4)) ∧
      ∀ j : Fin (Ds.sides i),
        (φ (DiscSystem.rimPoint (π * (2 * (j : ℕ) + 1) / Ds.sides i)) =
            X.endPoint (g j) (-(crossingWidth / 4)) ∧
          φ (DiscSystem.rimPoint (π * (2 * (j : ℕ) + 2) / Ds.sides i)) =
            X.endPoint (g j) (crossingWidth / 4)) ∨
        φ (DiscSystem.rimPoint (π * (2 * (j : ℕ) + 1) / Ds.sides i)) =
            X.endPoint (g j) (crossingWidth / 4) ∧
          φ (DiscSystem.rimPoint (π * (2 * (j : ℕ) + 2) / Ds.sides i)) =
            X.endPoint (g j) (-(crossingWidth / 4)) := by
  set rim : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  set w := crossingWidth / 4
  have hw0 : 0 < w := div_pos crossingWidth_mem.1 four_pos
  have hw1 : w ≤ 1 := by simp only [w]; linarith [crossingWidth_mem.2]
  have hI : ∀ {p : ℝ}, p ∈ Icc (-w) w → p ∈ Icc (-1 : ℝ) 1 := fun hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set Wc : X.sideSet K → Set (EuclideanSpace ℝ (Fin 2)) := fun k => X.endPoint k '' Icc (-w) w
  have hWc : ∀ k, IsCompact (Wc k) := fun k =>
    isCompact_Icc.image ((X.continuous_stripPlane _).comp (by fun_prop))
  have hWd : ∀ k l, ∀ q, q ∈ Wc k → q ∈ Wc l → k = l := by
    rintro k l _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact Subtype.ext (X.stripPlane_end_inj (hI hp') (hI hp) e).1.symm
  have hWin : ∀ {q}, q ∈ X.window K → ∃ k, q ∈ Wc k := fun {q} hq => by
    obtain ⟨k, hk, p, hp, rfl⟩ := mem_iUnion₂.1 hq
    exact ⟨⟨k, hk⟩, p, Ioo_subset_Icc_self hp, rfl⟩
  have hends : ∀ k {q}, q ∈ Wc k → q ∉ X.window K → q = X.endPoint k (-w) ∨ q = X.endPoint k w := by
    rintro k _ ⟨p, hp, rfl⟩ hnot
    rcases hp.1.eq_or_lt with h | h
    · exact Or.inl (by rw [h])
    rcases hp.2.eq_or_lt with h' | h'
    · exact Or.inr (by rw [h'])
    · exact absurd (show X.endPoint k p ∈ X.window K from
        mem_iUnion₂.2 ⟨k.1, k.2, p, ⟨h, h'⟩, rfl⟩) hnot
  -- the gaps
  set a : Fin (Ds.sides i) → ℝ := fun j => π * (2 * (j : ℕ) + 1) / Ds.sides i
  set b : Fin (Ds.sides i) → ℝ := fun j => π * (2 * (j : ℕ) + 2) / Ds.sides i
  set G : Fin (Ds.sides i) → Set (closedBall (0 : ℂ) 1) := fun j =>
    DiscSystem.rimPoint '' Ioo (a j) (b j)
  have hGr : ∀ θ, DiscSystem.rimPoint θ ∈ rim := fun θ => Circle.norm_coe _
  have hGW : ∀ j, φ '' G j ⊆ X.window K := by
    rintro j _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact not_not.1 fun h => DiscSystem.rimPoint_notMem_edges hθ ((hedge _).2 ⟨hGr θ, h⟩)
  have hgex : ∀ j, ∃ k, φ '' G j ⊆ Wc k := fun j => by
    have hne : (φ '' G j).Nonempty := by
      refine Set.Nonempty.image _ (Set.Nonempty.image _ (nonempty_Ioo.2 ?_))
      have hk0 : (0 : ℝ) < Ds.sides i := Nat.cast_pos.2 j.pos
      simp only [a, b]
      gcongr
      linarith
    obtain ⟨q, hq⟩ := hne
    obtain ⟨k, hk⟩ := hWin (hGW j hq)
    refine ⟨k, fun q' hq' => ?_⟩
    by_contra hnot
    obtain ⟨k', hk'⟩ := hWin (hGW j hq')
    obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1
      ((isPreconnected_Ioo.image _ DiscSystem.continuous_rimPoint.continuousOn).image φ
        hφc.continuousOn) (Wc k) (⋃ l ∈ {l | l ≠ k}, Wc l) (hWc k).isClosed
      ((Set.toFinite _).isClosed_biUnion fun l _ => (hWc l).isClosed)
      (fun v hv => by
        obtain ⟨l, hl⟩ := hWin (hGW j hv)
        rcases eq_or_ne l k with rfl | hlk
        · exact Or.inl hl
        · exact Or.inr (mem_biUnion (show l ∈ {l | l ≠ k} from hlk) hl))
      ⟨q, hq, hk⟩ ⟨q', hq', mem_biUnion (show k' ∈ {l | l ≠ k} from fun e => hnot (e ▸ hk')) hk'⟩
    obtain ⟨l, hl, hvl⟩ := mem_iUnion₂.1 hv'
    exact hl (hWd _ _ _ hvl hv)
  choose g hg using hgex
  have hgap : ∀ j,
      (φ (DiscSystem.rimPoint (a j)) = X.endPoint (g j) (-w) ∧
        φ (DiscSystem.rimPoint (b j)) = X.endPoint (g j) w) ∨
      (φ (DiscSystem.rimPoint (a j)) = X.endPoint (g j) w ∧
        φ (DiscSystem.rimPoint (b j)) = X.endPoint (g j) (-w)) := fun j => by
    obtain ⟨ha, hb⟩ := DiscSystem.rimPoint_mem_edgeArc j
    obtain ⟨ha', hb'⟩ := DiscSystem.mem_closure_gap j
    have key : ∀ {θ : ℝ} {j'}, DiscSystem.rimPoint θ ∈ Ds.edgeArc i j' →
        DiscSystem.rimPoint θ ∈ closure (G j) →
        φ (DiscSystem.rimPoint θ) = X.endPoint (g j) (-w) ∨
          φ (DiscSystem.rimPoint θ) = X.endPoint (g j) w := fun {θ j'} h h' =>
      hends _ (closure_minimal (hg j) (hWc _).isClosed
        (image_closure_subset_closure_image hφc (mem_image_of_mem _ h')))
        ((hedge _).1 (DiscSystem.edgeArc_subset_edges i j' h)).2
    have hne : φ (DiscSystem.rimPoint (a j)) ≠ φ (DiscSystem.rimPoint (b j)) := fun e =>
      DiscSystem.rimPoint_gap_ne j j (hφ.injOn (hGr _) (hGr _) e)
    rcases key ha ha' with h | h <;> rcases key hb hb' with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hne
  have hgi : Function.Injective g := fun j j' e => by
    have hinj : ∀ {θ θ'}, φ (DiscSystem.rimPoint θ) = φ (DiscSystem.rimPoint θ') →
        DiscSystem.rimPoint θ = DiscSystem.rimPoint θ' := fun e => hφ.injOn (hGr _) (hGr _) e
    rcases hgap j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgap j' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [e] at h1 h2
    · exact DiscSystem.eq_of_mem_edgeArc (DiscSystem.rimPoint_mem_edgeArc j).1
        (hinj (h1.trans h3.symm) ▸ (DiscSystem.rimPoint_mem_edgeArc j').1)
    · exact absurd (hinj (h1.trans h4.symm)) (DiscSystem.rimPoint_gap_ne j j')
    · exact absurd (hinj (h1.trans h4.symm)) (DiscSystem.rimPoint_gap_ne j j')
    · exact DiscSystem.eq_of_mem_edgeArc (DiscSystem.rimPoint_mem_edgeArc j).1
        (hinj (h1.trans h3.symm) ▸ (DiscSystem.rimPoint_mem_edgeArc j').1)
  exact ⟨g, hgi, hg, hgap⟩

/-- A connected part of the frontier off the windows is on one edge. -/
theorem exists_edgeArc_of_isPreconnected {i : Fin m}
    {φ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2)}
    (hφc : Continuous φ) (hφ : BijOn φ {z | ‖(z : ℂ)‖ = 1} (frontier K))
    (hedge : ∀ z, z ∈ Ds.edges i ↔ ‖(z : ℂ)‖ = 1 ∧ φ z ∉ X.window K)
    {T : Set (EuclideanSpace ℝ (Fin 2))} {q q' : EuclideanSpace ℝ (Fin 2)} {j : Fin (Ds.sides i)}
    (hT : IsPreconnected T) (hTE : T ⊆ frontier K \ X.window K) (hq : q ∈ T) (hq' : q' ∈ T)
    (h : ∃ z ∈ Ds.edgeArc i j, φ z = q) : ∃ z ∈ Ds.edgeArc i j, φ z = q' := by
  set rim : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  obtain ⟨z, hz, rfl⟩ := h
  set ψ := Function.invFunOn φ rim
  have hψ : ∀ v ∈ rim, ψ (φ v) = v := fun v hv => hφ.injOn.leftInvOn_invFunOn hv
  have hrim : IsCompact rim := by
    have : IsClosed rim := isClosed_eq (by fun_prop) continuous_const
    exact this.isCompact
  have hψc : ContinuousOn ψ (frontier K) := by
    have : CompactSpace rim := isCompact_iff_compactSpace.1 hrim
    let e : rim ≃ₜ frontier K := Continuous.homeoOfEquivCompactToT2
      (f := hφ.equiv φ) ((hφc.comp continuous_subtype_val).subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun v => ?_
    obtain ⟨u, rfl⟩ := e.surjective v
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, Set.domRestrict]
    exact (hψ u u.2).symm
  have hsub : ψ '' T ⊆ Ds.edges i := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hφ.surjOn (hTE hv).1
    rw [hψ u hu]
    exact (hedge u).2 ⟨hu, (hTE hv).2⟩
  have hzr : z ∈ rim := (DiscSystem.edgeArc_subset_edges i j hz).1
  have h := (hT.image ψ (hψc.mono fun v hv => (hTE hv).1)).subset_connectedComponentIn
    ⟨φ z, hq, hψ z hzr⟩ hsub (mem_image_of_mem ψ hq')
  have hzc : z ∈ connectedComponentIn (Ds.edges i) (Ds.edgePoint i j) := by
    rwa [DiscSystem.connectedComponentIn_edgePoint]
  rw [← connectedComponentIn_eq hzc, DiscSystem.connectedComponentIn_edgePoint] at h
  obtain ⟨u, hu, e⟩ := hφ.surjOn (hTE hq').1
  exact ⟨ψ q', h, by rw [← e, hψ u hu]⟩

variable (hsys : X.IsPlaneSystem proj r R Ds face) (hproj : Continuous proj) (S : X.StateDiscs)
  (hP : ∀ y, y ∈ P ↔ proj y ∈ Knot.stereoInv '' S.canSurface (1 / 4) one_pos)
  (hR : S.IsRoom R) (hr : r ∈ Ioo 0 outer) {C : Diagram.PD} {o : C.Orientation}
  (hC : C.Presents o D) (hc : C.IsConnected)

include hsys hproj hP hR hr hC hc in
/-- The edge of a corner does not depend on the height. -/
theorem exists_corner_point (i : Fin m) {k : D.crossings × Bool} (hk : k ∈ X.sideSet (face i))
    {p : ℝ} (hp : |p| = 1) :
    ∃ z : ℝ → closedBall (0 : ℂ) 1, Continuous z ∧ ∀ t, z t ∈ Ds.edges i ∧
      proj (Ds.slab i (z t, t)) = Knot.stereoInv
        (X.levelMap (face i) r (slabLevel t) (X.endPoint k p)) := by
  have hK := hsys.isFace i
  set q := X.endPoint k p with hq
  have hex : ∀ t, ∃ z ∈ Ds.edges i, proj (Ds.slab i (z, t)) =
      Knot.stereoInv (X.levelMap (face i) r (slabLevel t) q) := fun t => by
    obtain ⟨φ, -, hφ, hlev, hedge⟩ := hsys.exists_rim hproj S hP hR hr hC hc i t
    obtain ⟨z, hz, e⟩ := hφ.surjOn (hK.endPoint_mem_frontier hk (abs_le.1 hp.le))
    refine ⟨z, (hedge z).2 ⟨hz, e ▸ endPoint_notMem_window (abs_le.1 hp.le) ?_⟩, ?_⟩
    · rw [hp]; linarith [crossingWidth_mem.2]
    · rw [hlev z hz, e, straighten_endPoint _ hk hp]
  choose z hz hzq using hex
  refine ⟨z, ?_, fun t => ⟨hz t, hzq t⟩⟩
  set G : Set (closedBall (0 : ℂ) 1 × ℝ) := {w | proj (Ds.slab i w) =
    Knot.stereoInv (X.levelMap (face i) r (slabLevel w.2) q)}
  have hlevc : Continuous slabLevel := by
    unfold slabLevel
    exact continuous_neg.div (by fun_prop) fun t => by positivity
  have hG : IsClosed G := isClosed_eq (hproj.comp (Ds.isOpenEmbedding_slab i).continuous)
    (Knot.isOpenEmbedding_stereoInv.continuous.comp
      ((hK.continuousOn_levelMap S r).comp_continuous
        (f := fun w : closedBall (0 : ℂ) 1 × ℝ => (slabLevel w.2, q)) (by fun_prop)
        fun w => ⟨slabLevel_mem _,
          frontier_subset_closure (hK.endPoint_mem_frontier hk (abs_le.1 hp.le))⟩))
  refine continuous_iff_isClosed.2 fun A hA => ?_
  convert isClosedMap_snd_of_compactSpace _ (hG.inter (hA.preimage continuous_fst)) using 1
  ext t
  refine ⟨fun h => ⟨(z t, t), ⟨hzq t, h⟩, rfl⟩, ?_⟩
  rintro ⟨⟨w, t'⟩, ⟨hw, hwA⟩, rfl⟩
  rwa [mem_preimage, hsys.injOn_level i t' (mem_univ _) (mem_univ w) ((hzq t').trans hw.symm)]

include hsys hproj hP hR hr hC hc in
/-- The edges of one disc, in the cyclic order of its collars. -/
theorem exists_faceSlot (i : Fin m) (next : D.crossings × Bool → D.crossings × Bool)
    (hnext : ∀ k ∈ X.sideSet (face i), next k ∈ X.sideSet (face i) ∧
      X.nearCorner (next k) ∈
        connectedComponentIn (frontier (face i) \ X.window (face i)) (X.farCorner k)) :
    ∃ e : Fin (Ds.sides i) ≃ X.sideSet (face i),
      (∀ j t, ∃ z ∈ Ds.edgeArc i j, proj (Ds.slab i (z, t)) = Knot.stereoInv
        (X.levelMap (face i) r (slabLevel t) (X.nearCorner (e j)))) ∧
      ((∀ j, next (e j) = e (finRotate _ j)) ∨ ∀ j, next (e (finRotate _ j)) = e j) := by
  classical
  set K := face i
  have hK : X.IsFace K := hsys.isFace i
  obtain ⟨φ, hφc, hφ, hlev, hedge⟩ := hsys.exists_rim hproj S hP hR hr hC hc i 0
  set rim : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  set w := crossingWidth / 4
  have hw0 : 0 < w := div_pos crossingWidth_mem.1 four_pos
  have hw1 : w ≤ 1 := by simp only [w]; linarith [crossingWidth_mem.2]
  have hI : ∀ {p : ℝ}, p ∈ Icc (-w) w → p ∈ Icc (-1 : ℝ) 1 := fun hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set Wc : X.sideSet K → Set (EuclideanSpace ℝ (Fin 2)) := fun k => X.endPoint k '' Icc (-w) w
  have hWd : ∀ k l, ∀ q, q ∈ Wc k → q ∈ Wc l → k = l := by
    rintro k l _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact Subtype.ext (X.stripPlane_end_inj (hI hp') (hI hp) e).1.symm
  obtain ⟨g, hgi, hg, hgap⟩ := exists_gapWindows hφc hφ hedge
  have hgs : Function.Surjective g := fun k => by
    obtain ⟨z, hz, e⟩ := hφ.surjOn (hK.endPoint_mem_frontier k.2
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num))
    have hmem : X.endPoint k 0 ∈ X.window K :=
      mem_iUnion₂.2 ⟨k.1, k.2, 0, ⟨neg_lt_zero.2 hw0, hw0⟩, rfl⟩
    obtain ⟨j, θ, hθ, rfl⟩ := DiscSystem.exists_gap (D := Ds) (i := i) hz fun h =>
      ((hedge _).1 h).2 (e ▸ hmem)
    exact ⟨j, hWd _ _ _ (hg j ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩)
      ⟨0, ⟨neg_nonpos.2 hw0.le, hw0.le⟩, e.symm⟩⟩
  -- the edge of a point of the frontier off the windows
  set OnEdge : EuclideanSpace ℝ (Fin 2) → Fin (Ds.sides i) → Prop := fun q j =>
    ∃ z ∈ Ds.edgeArc i j, φ z = q
  have huniq : ∀ {q j j'}, OnEdge q j → OnEdge q j' → j = j' := by
    rintro q j j' ⟨z, hz, e⟩ ⟨z', hz', e'⟩
    obtain rfl := hφ.injOn ((DiscSystem.edgeArc_subset_edges i j hz).1)
      ((DiscSystem.edgeArc_subset_edges i j' hz').1) (e.trans e'.symm)
    exact DiscSystem.eq_of_mem_edgeArc hz hz'
  set E := frontier K \ X.window K with hE
  have hconn : ∀ {C q q' j}, IsPreconnected C → C ⊆ E → q ∈ C → q' ∈ C → OnEdge q j →
      OnEdge q' j := fun hC' hCE hq hq' h =>
    exists_edgeArc_of_isPreconnected hφc hφ hedge hC' hCE hq hq' h
  have hexE : ∀ q ∈ E, 0 < Ds.sides i → ∃ j, OnEdge q j := fun q hq hpos => by
    obtain ⟨z, hz, rfl⟩ := hφ.surjOn hq.1
    obtain ⟨j, hj⟩ := DiscSystem.exists_mem_edgeArc ((hedge z).2 ⟨hz, hq.2⟩) hpos.ne'
    exact ⟨j, z, hj, rfl⟩
  let ge : Fin (Ds.sides i) ≃ X.sideSet K := Equiv.ofBijective g ⟨hgi, hgs⟩
  have hcorner : ∀ (k : X.sideSet K) p, |p| = 1 → ∃ j, OnEdge (X.endPoint k p) j :=
    fun k p hp => hexE _ ⟨hK.endPoint_mem_frontier k.2 (abs_le.1 hp.le),
      endPoint_notMem_window (abs_le.1 hp.le) (hp.symm ▸ hw1)⟩ (ge.symm k).pos
  choose J hJ using hcorner
  have hhalf : ∀ (k : X.sideSet K) p (hp : |p| = 1) p', (p' = w ∨ p' = -w) → 0 < p * p' →
      OnEdge (X.endPoint k p') (J k p hp) := fun k p hp p' hp' hpp => by
    refine hconn ((isPreconnected_uIcc (a := p) (b := p')).image (X.endPoint k)
      (((X.continuous_stripPlane _).comp (by fun_prop)).continuousOn)) ?_
      (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc) (hJ k p hp)
    rintro _ ⟨v, hv, rfl⟩
    have hv' : |v| ∈ Icc w 1 := by
      rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
        simp only [mem_uIcc] at hv <;> try (exfalso; linarith)
      all_goals rcases hv with hv | hv <;> first
        | (exact ⟨le_abs.2 (.inl (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩)
        | (exact ⟨le_abs.2 (.inr (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩)
    exact ⟨hK.endPoint_mem_frontier k.2 (abs_le.1 hv'.2),
      endPoint_notMem_window (abs_le.1 hv'.2) hv'.1⟩
  have hs1 : ∀ e : Bool, |StripFigure.sign e| = 1 := fun e => by
    cases e <;> simp [StripFigure.sign]
  set N : X.sideSet K → Fin (Ds.sides i) := fun k => J k _ (hs1 k.1.2)
  set F : X.sideSet K → Fin (Ds.sides i) := fun k => J k (-StripFigure.sign k.1.2)
    (by rw [abs_neg, hs1])
  have hNF : ∀ j, N (ge j) = j ∧ F (ge j) = finRotate _ j ∨
      N (ge j) = finRotate _ j ∧ F (ge j) = j := fun j => by
    have hp0 : |(1 : ℝ)| = 1 := by norm_num
    have hm0 : |(-1 : ℝ)| = 1 := by norm_num
    have hpos := hhalf (g j) 1 hp0 w (.inl rfl) (by linarith)
    have hneg := hhalf (g j) (-1) hm0 (-w) (.inr rfl) (by linarith)
    obtain ⟨ha, hb⟩ := DiscSystem.rimPoint_mem_edgeArc j
    have key : (J (g j) 1 hp0 = j ∧ J (g j) (-1) hm0 = finRotate _ j) ∨
        J (g j) 1 hp0 = finRotate _ j ∧ J (g j) (-1) hm0 = j := by
      rcases hgap j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨huniq hpos ⟨_, hb, h2⟩, huniq hneg ⟨_, ha, h1⟩⟩
      · exact Or.inl ⟨huniq hpos ⟨_, ha, h1⟩, huniq hneg ⟨_, hb, h2⟩⟩
    show N (g j) = j ∧ F (g j) = _ ∨ N (g j) = _ ∧ F (g j) = j
    simp only [N, F]
    rcases Bool.eq_false_or_eq_true (g j).1.2 with he | he <;>
      simp only [he, StripFigure.sign, if_true, Bool.false_eq_true, if_false, neg_neg]
    · exact key
    · exact key.symm.imp And.symm And.symm
  obtain ⟨e, he, hd⟩ := exists_cyclic_order ge N F hNF
    (fun k => ⟨next k, (hnext k k.2).1⟩) fun k => by
      refine huniq (hJ _ _ _) (hconn isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) ?_ (hnext k k.2).2 (hJ k _ _))
      refine mem_connectedComponentIn ⟨hK.endPoint_mem_frontier k.2 (abs_le.1 ?_),
        endPoint_notMem_window (abs_le.1 ?_) ?_⟩ <;> rw [abs_neg, hs1]
      exact hw1
  refine ⟨e, fun j t => ?_,
    hd.imp (fun h j => congrArg Subtype.val (h j)) fun h j => congrArg Subtype.val (h j)⟩
  obtain ⟨z, hzc, hz⟩ := exists_corner_point hsys hproj S hP hR hr hC hc i (e j).2 (hs1 (e j).1.2)
  refine ⟨z t, ?_, (hz t).2⟩
  obtain ⟨u, hu, huq⟩ : OnEdge (X.nearCorner (e j)) j := by
    have := hJ (e j) _ (hs1 (e j).1.2)
    rwa [show J (e j) _ (hs1 (e j).1.2) = j from he j] at this
  have hur : u ∈ rim := (DiscSystem.edgeArc_subset_edges i j hu).1
  obtain rfl : z 0 = u := by
    refine hsys.injOn_level i 0 (mem_univ _) (mem_univ _) ((hz 0).2.trans ?_)
    show _ = proj (Ds.slab i (u, 0))
    rw [hlev u hur, huq]
    show _ = Knot.stereoInv (X.levelMap K r _ (X.straighten K _ (X.endPoint _ _)))
    rw [straighten_endPoint _ (e j).2 (hs1 _)]
  have h := (isPreconnected_range hzc).subset_connectedComponentIn (mem_range_self 0)
    (range_subset_iff.2 fun t => (hz t).1) (mem_range_self t)
  have hzc' : z 0 ∈ connectedComponentIn (Ds.edges i) (Ds.edgePoint i j) := by
    rwa [DiscSystem.connectedComponentIn_edgePoint]
  rwa [← connectedComponentIn_eq hzc', DiscSystem.connectedComponentIn_edgePoint] at h

include hsys hproj hP hR hr hC hc in
/-- **The edges of a plane system are the collars**: a disc has an edge at the near corner of each
collar of its face, and they follow each other as the collars do, one way or the other. -/
theorem exists_slot {S' : Type*} (d : S' ≃ D.crossings × Bool) (next : Equiv.Perm S')
    (hnext : ∀ K, X.IsFace K → ∀ y, d y ∈ X.sideSet K → d (next y) ∈ X.sideSet K ∧
      X.nearCorner (d (next y)) ∈ connectedComponentIn (frontier K \ X.window K)
        (X.farCorner (d y))) :
    ∃ slot : (Σ i, Fin (Ds.sides i)) ≃ S',
      (∀ p, d (slot p) ∈ X.sideSet (face p.1)) ∧
      (∀ p t, ∃ z ∈ Ds.edgeArc p.1 p.2, proj (Ds.slab p.1 (z, t)) = Knot.stereoInv
        (X.levelMap (face p.1) r (slabLevel t) (X.nearCorner (d (slot p))))) ∧
      ∀ i, (∀ j, next (slot ⟨i, j⟩) = slot ⟨i, finRotate _ j⟩) ∨
        ∀ j, next (slot ⟨i, finRotate _ j⟩) = slot ⟨i, j⟩ := by
  choose e he hd using fun i => exists_faceSlot hsys hproj S hP hR hr hC hc i
    (fun k => d (next (d.symm k))) fun k hk => by
      simpa using hnext _ (hsys.isFace i) (d.symm k) (by simpa using hk)
  let f : (Σ i, Fin (Ds.sides i)) → S' := fun p => d.symm (e p.1 p.2)
  have hf : Function.Bijective f := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have h' : (e i j : D.crossings × Bool) = e i' j' := d.symm.injective h
      obtain rfl : i = i' := hsys.injective
        ((hsys.isFace i).eq_of_mem_sideSet (hsys.isFace i') (e i j).2 (h' ▸ (e i' j').2))
      rw [(e i).injective (Subtype.ext h')]
    · obtain ⟨K, hK, hk⟩ := X.exists_face_sideSet (d y)
      obtain ⟨i, rfl⟩ := hsys.exists_eq K hK
      exact ⟨⟨i, (e i).symm ⟨d y, hk⟩⟩, by simp [f]⟩
  refine ⟨Equiv.ofBijective f hf, fun p => ?_, fun p t => ?_, fun i => ?_⟩
  · show d (d.symm _) ∈ _
    rw [d.apply_symm_apply]
    exact (e p.1 p.2).2
  · show ∃ z ∈ _, _ = Knot.stereoInv (X.levelMap _ r _ (X.nearCorner (d (d.symm _))))
    rw [d.apply_symm_apply]
    exact he p.1 p.2 t
  · refine (hd i).imp (fun h j => ?_) fun h j => ?_
    all_goals
      show next (d.symm _) = d.symm _
      rw [← h j, d.symm_apply_apply]

end IsPlaneSystem

end SkeinStructure.StateSurface.BoxSystem

end
