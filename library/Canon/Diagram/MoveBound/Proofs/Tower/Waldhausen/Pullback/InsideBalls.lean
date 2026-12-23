/-
The balls at closed classes are the insides of closed components.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.InsideSteps
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.InsideWalks
import Canon.Lemmas.LowDimensionalTopology.Tower.BallSides

/-!
# Insides from balls

When every part at a closed class bounds a ball, the nodes with places in the balls are the insides
of the closed components: the balls are off the boundary, each side of a closed class is on one
side of its ball, and a closed walk through a ball and its part contracts as a ball is simply
connected.

## Main results

* `LowDimensionalTopology.Tower.exists_ball_classPart`: the ball and the sides at its points.
* `LowDimensionalTopology.Tower.exists_isInside_of_balls`: the insides.
-/

open Set Function Relation Topology Filter NormalSurface NormalSurfaces Manifold3
open NormalSurfaces.Retriangulate NormalSurfaces.Knottedness StateCircles
open NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (far)
open NormalSurfaces.Conjugacy (faceSet faceSet_subset)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {n : ℕ} {v : Fin n → Fin 4 → Fin (d.1 + 1)} {h : IsStageData v}
  {x : Fin n × Fin 10 → ℕ} {hx : IsLabelledNumbers v x}
  {s : Point (h.numbersPattern hx).count → Bool}
  (hT : h.simplicialComplex.IsTriangular) (hinj : Injective h.vertexLabel)
  (hs : (h.numbersPattern hx).IsCoorientation s)
  (hspace : tetrahedraSpace d = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap v t z) '' univ)

include hspace in
/-- The flat surface is in the space. -/
theorem placedBand_subset : placedBand v x {0} ⊆ tetrahedraSpace d := fun z hz => by
  obtain ⟨t, y, -, hy⟩ := mem_iUnion.1 hz
  rw [hspace]
  exact mem_iUnion.2 ⟨t, y, mem_univ _, hy⟩

include hT hinj hs hspace

/-- **The ball of a closed class.**  Connected sets off the part keep to one side of it, and at
every point of the class one of the two sides is in the ball. -/
theorem exists_ball_classPart
    (hlone : ∀ z ∈ edgeSet (tetrahedraSpace d), ∃ (u : Fin n) (w : stdSimplex ℝ (Fin 4))
      (e : Fin 4), placeMap v u w = z ∧ (w : Fin 4 → ℝ) e = 0 ∧
        ∀ q, ¬ Stage.Matched v (u, e) q)
    {p : Point (h.numbersPattern hx).count}
    (hcl : ∀ q, ReflTransGen (h.numbersPattern hx).SurfaceStep p q →
      h.simplicialComplex.kind q.1 = .glued)
    (hball : BoundsBall (Subtype.val ⁻¹' h.classPart hx p : Set (tetrahedraSpace d))) :
    ∃ O : Set (Fin (d.1 + 1) → ℝ), Disjoint O (edgeSet (tetrahedraSpace d)) ∧
      SimplyConnectedSpace (Subtype.val ⁻¹' (O ∪ h.classPart hx p) : Set (tetrahedraSpace d)) ∧
      (∀ S : Set (Fin (d.1 + 1) → ℝ), IsPreconnected S → S ⊆ tetrahedraSpace d →
        Disjoint S (h.classPart hx p) → (S ∩ O).Nonempty → S ⊆ O) ∧
      ∀ q, ReflTransGen (h.numbersPattern hx).SurfaceStep p q →
        ∃ b, h.sidePlace s q b ∈ O ∧ h.sidePlace s q (!b) ∉ O := by
  obtain ⟨O, hO, hC, hOS, hcl₀, hcon, hOb, hnot⟩ := exists_inside_of_boundsBall hball
  have hside : ∀ S : Set (Fin (d.1 + 1) → ℝ), IsPreconnected S → S ⊆ tetrahedraSpace d →
      Disjoint S (h.classPart hx p) → (S ∩ Subtype.val '' O).Nonempty → S ⊆ Subtype.val '' O := by
    intro S hS hSX hSp hne z hz
    refine ⟨⟨z, hSX hz⟩, subset_of_isPreconnected hO hC (P := Subtype.val ⁻¹' S) ?_ ?_ ?_ hz, rfl⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image,
        image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
      exact hS
    · exact hSp.preimage _
    · obtain ⟨_, hwS, w, hwO, rfl⟩ := hne
      exact ⟨w, hwS, hwO⟩
  refine ⟨Subtype.val '' O, Set.disjoint_image_of_injective Subtype.val_injective hOb, ?_, hside,
    fun q hq => ?_⟩
  · rw [preimage_union, preimage_image_eq _ Subtype.val_injective]
    infer_instance
  have hzS : h.pointPlace q ∈ h.classPart hx p :=
    h.pointPiece_subset_classPart hx hq (h.pointPlace_mem_pointPiece hx q)
  set z : tetrahedraSpace d :=
    ⟨h.pointPlace q, placedBand_subset hspace (h.classPart_subset_placedBand hx p hzS)⟩
  have hzb : z ∉ TopManifold.boundary 3 (tetrahedraSpace d) := fun hb =>
    h.notMem_edgeSet_of_glued hx hT hinj hs hlone hcl hzS ⟨z, hb, rfl⟩
  obtain ⟨U, hU, hUmem⟩ := (eventually_beside hs hT hinj hspace q z rfl).exists_mem
  have hpq : h.classPart hx q ⊆ h.classPart hx p :=
    iUnion_subset fun r => h.pointPiece_subset_classPart hx (hq.trans r.2)
  -- a place near the point off the part sees a side in the same place
  have hsee : ∀ u ∈ U, (u : Fin (d.1 + 1) → ℝ) ∉ h.classPart hx p →
      ∃ b, (u ∈ O ↔ h.sidePlace s q b ∈ Subtype.val '' O) := by
    intro u hu hup
    obtain ⟨h₁, h₂⟩ := hUmem u hu
    obtain ⟨b, hsX, hsd⟩ := h₂ fun hb => hup (hpq (h₁ hb))
    have hsp : Disjoint (segment ℝ (u : Fin (d.1 + 1) → ℝ) (h.sidePlace s q b))
        (h.classPart hx p) := hsd.mono_right (h.classPart_subset_placedBand hx p)
    have hP := (convex_segment (u : Fin (d.1 + 1) → ℝ) (h.sidePlace s q b)).isPreconnected
    refine ⟨b, fun huO => hside _ hP hsX hsp ⟨u, left_mem_segment _ _ _, u, huO, rfl⟩
      (right_mem_segment _ _ _), fun hb => ?_⟩
    obtain ⟨w, hw, hwu⟩ := hside _ hP hsX hsp ⟨_, right_mem_segment _ _ _, hb⟩
      (left_mem_segment _ _ _)
    exact Subtype.ext hwu ▸ hw
  obtain ⟨u, huU, huO⟩ := mem_closure_iff_nhds.1 (hcl₀ hzS) U hU
  obtain ⟨b, hb⟩ := hsee u huU fun hup => Set.disjoint_left.1 hOS huO hup
  obtain ⟨u', hu'U, hu'⟩ := not_subset.1 fun hsub =>
    hnot z hzS hzb (Filter.mem_of_superset hU hsub)
  obtain ⟨b', hb'⟩ := hsee u' hu'U fun hup => hu' (Or.inr hup)
  refine ⟨b, hb.1 huO, fun hnb => ?_⟩
  rcases eq_or_ne b' b with rfl | hne
  · exact hu' (Or.inl (hb'.2 (hb.1 huO)))
  · rw [Bool.eq_not_of_ne hne] at hb'
    exact hu' (Or.inl (hb'.2 hnb))

/-- **The insides of the closed components.** -/
theorem exists_isInside_of_balls (hmember : ∀ t, ∃ m ∈ d.2, ∀ b, (v t b : ℕ) ∈ m)
    (hcell : ∀ m ∈ d.2, ∃ t, ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ m → i ∈ range (v t))
    (hlone : ∀ z ∈ edgeSet (tetrahedraSpace d), ∃ (u : Fin n) (w : stdSimplex ℝ (Fin 4))
      (e : Fin 4), placeMap v u w = z ∧ (w : Fin 4 → ℝ) e = 0 ∧
        ∀ q, ¬ Stage.Matched v (u, e) q)
    (hlake : ∀ e₀, h.simplicialComplex.kind e₀ ≠ .glued → ∀ w ∈ stdSimplex ℝ (Fin 4),
      (∀ c, c ≠ (h.dartCoord e₀).2.1 → c ≠ far (h.dartCoord e₀).2 → w c = 0) →
        placeMap v (h.dartCoord e₀).1 w ∈ edgeSet (tetrahedraSpace d))
    (hjoin : ∀ a, ∃ e₀, h.simplicialComplex.kind e₀ ≠ .glued ∧
      ReflTransGen (fun a b => ∃ e, h.simplicialComplex.vertexOf e = a ∧
        h.simplicialComplex.vertexOf (h.simplicialComplex.flip e) = b) a
        (h.simplicialComplex.vertexOf e₀))
    (hball : ∀ p, (∀ q, ReflTransGen (h.numbersPattern hx).SurfaceStep p q →
        h.simplicialComplex.kind q.1 = .glued) →
      BoundsBall (Subtype.val ⁻¹' h.classPart hx p : Set (tetrahedraSpace d))) :
    ∃ In, (h.numbersPattern hx).IsInside s In ∧
      ∀ p, (∀ q, ReflTransGen (h.numbersPattern hx).SurfaceStep p q →
        h.simplicialComplex.kind q.1 = .glued) → (h.numbersPattern hx).IsDropped In p := by
  classical
  let P := h.numbersPattern hx
  let closed : Point P.count → Prop := fun p =>
    ∀ q, ReflTransGen P.SurfaceStep p q → h.simplicialComplex.kind q.1 = .glued
  choose O hOb hOc hOs hOq using fun K : {p // closed p} =>
    exists_ball_classPart hT hinj hs hspace hlone K.2 (hball K.1 K.2)
  let pl : P.SplitNode → Fin (d.1 + 1) → ℝ := nodePlace x s
  let In : P.SplitNode → Prop := fun u => ∃ K, pl u ∈ O K
  have hsub : ∀ {m}, m ∈ d.2 → faceSet d.1 m ⊆ tetrahedraSpace d := fun hm =>
    faceSet_subset hm (List.Subset.refl _)
  have hin : ∀ {t : Fin n} {m : List ℕ}, (∀ b, (v t b : ℕ) ∈ m) →
      ∀ {z}, z ∈ placeMap v t '' stdSimplex ℝ (Fin 4) → z ∈ faceSet d.1 m :=
    fun hm _ ⟨_, hy, hz⟩ => hz ▸ placeMap_mem_faceSet hx.label_injective hm hy
  have hT' : ∀ t, placeMap v t '' stdSimplex ℝ (Fin 4) ⊆ tetrahedraSpace d := fun t _ hz =>
    let ⟨_, hm, hvm⟩ := hmember t
    hsub hm (hin hvm hz)
  have hband : ∀ K : {p // closed p}, h.classPart hx K.1 ⊆ placedBand v x {0} := fun K =>
    h.classPart_subset_placedBand hx K.1
  -- a step of the split graph keeps to the balls
  have hkeep : ∀ {u w} (K : {p // closed p}), P.SplitStep s u w → pl u ∈ O K → pl w ∈ O K := by
    intro u w K e hu
    obtain ⟨m, hm, -, -, h₁, h₂, h₃⟩ := exists_member_splitStep hs hmember e
    exact hOs K _ (convex_segment _ _).isPreconnected
      (((NormalSurfaces.Conjugacy.convex_faceSet _ _).segment_subset h₁ h₂).trans (hsub hm))
      (h₃.mono_right (hband K)) ⟨_, left_mem_segment _ _ _, hu⟩ (right_mem_segment _ _ _)
  have hiff : ∀ u w, P.SplitStep s u w → (In u ↔ In w) := fun u w e =>
    ⟨fun ⟨K, hK⟩ => ⟨K, hkeep K e hK⟩, fun ⟨K, hK⟩ => ⟨K, hkeep K e.symm hK⟩⟩
  have hpl : ∀ p b, pl (.inl (p, b)) = h.sidePlace s p b := nodePlace_inl s
  have hclass : ∀ {p q}, h.pointPlace p ∈ h.classPart hx q → ReflTransGen P.SurfaceStep q p := by
    intro p q hz
    obtain ⟨⟨p₁, hp₁⟩, hz₁⟩ := mem_iUnion.1 hz
    exact hp₁.trans
      (h.reflTransGen_of_mem_pointPiece hx hT hinj hz₁ (h.pointPlace_mem_pointPiece hx p) hs)
  -- from a side through a point
  have hthrough : ∀ (K : {p // closed p}) p b, pl (.inl (p, b)) ∈ O K →
      segment ℝ (h.sidePlace s p b) (h.pointPlace p) ⊆ O K ∪ h.classPart hx K.1 ∧
      (¬ ReflTransGen P.SurfaceStep K.1 p → h.pointPlace p ∈ O K ∧ pl (.inl (p, !b)) ∈ O K ∧
        segment ℝ (h.sidePlace s p b) (h.pointPlace p) ⊆ O K ∧
        segment ℝ (h.pointPlace p) (h.sidePlace s p (!b)) ⊆ O K) := by
    intro K p b hb
    rw [hpl] at hb
    have hsegX : ∀ b, segment ℝ (h.sidePlace s p b) (h.pointPlace p) ⊆ tetrahedraSpace d :=
      fun b => ((convex_placed _).segment_subset (sidePlace_mem p b) (pointPlace_mem p)).trans
        (hT' _)
    have hoff : ∀ b z, z ∈ segment ℝ (h.sidePlace s p b) (h.pointPlace p) →
        z ∈ h.classPart hx K.1 → z = h.pointPlace p := fun b z hz hzK =>
      by_contra fun hne => Set.disjoint_left.1 (disjoint_segment_sidePlace hs p b hz hne)
        (right_mem_segment _ _ _) (hband K hzK)
    refine ⟨fun z hz => ?_, fun hp => ?_⟩
    · rcases eq_or_ne z (h.pointPlace p) with rfl | hne
      · by_cases hp : ReflTransGen P.SurfaceStep K.1 p
        · exact Or.inr (h.pointPiece_subset_classPart hx hp (h.pointPlace_mem_pointPiece hx p))
        · refine Or.inl (hOs K _ (convex_segment _ _).isPreconnected (hsegX b)
            (Set.disjoint_left.2 fun z hz hzK => hp (hclass ?_))
            ⟨_, left_mem_segment _ _ _, hb⟩ (right_mem_segment _ _ _))
          rw [← hoff b z hz hzK]
          exact hzK
      · exact Or.inl (hOs K _ (convex_segment _ _).isPreconnected
          (((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hz).trans (hsegX b))
          ((disjoint_segment_sidePlace hs p b hz hne).mono_right (hband K))
          ⟨_, left_mem_segment _ _ _, hb⟩ (right_mem_segment _ _ _))
    · have hdis : ∀ b, Disjoint (segment ℝ (h.sidePlace s p b) (h.pointPlace p))
          (h.classPart hx K.1) := fun b => Set.disjoint_left.2 fun z hz hzK =>
        hp (hclass (hoff b z hz hzK ▸ hzK))
      have h₁ := hOs K _ (convex_segment _ _).isPreconnected (hsegX b) (hdis b)
        ⟨_, left_mem_segment _ _ _, hb⟩
      have h₂ := hOs K _ (convex_segment _ _).isPreconnected (hsegX (!b)) (hdis (!b))
        ⟨_, right_mem_segment _ _ _, h₁ (right_mem_segment _ _ _)⟩
      refine ⟨h₁ (right_mem_segment _ _ _), hpl p (!b) ▸ h₂ (left_mem_segment _ _ _), h₁, ?_⟩
      rw [segment_symm]
      exact h₂
  -- a point with a side in a ball is of a closed class
  have hclosed : ∀ p, P.IsDropped In p → closed p := by
    rintro p ⟨b, K, hb⟩ q hq
    by_cases hp : ReflTransGen P.SurfaceStep K.1 p
    · exact K.2 q (hp.trans hq)
    have hzO := ((hthrough K p b hb).2 hp).1
    have hdis : Disjoint (h.classPart hx p) (h.classPart hx K.1) := by
      refine Set.disjoint_left.2 fun z hz hzK => hp ?_
      obtain ⟨⟨p₁, hp₁⟩, hz₁⟩ := mem_iUnion.1 hz
      obtain ⟨⟨p₂, hp₂⟩, hz₂⟩ := mem_iUnion.1 hzK
      exact (hp₂.trans (h.reflTransGen_of_mem_pointPiece hx hT hinj hz₂ hz₁ hs)).trans
        (h.reflTransGen_surfaceStep_symm hx hp₁)
    have hpart := hOs K _ (h.isPreconnected_classPart hx hs p)
      ((h.classPart_subset_placedBand hx p).trans (placedBand_subset hspace)) hdis
      ⟨_, h.pointPiece_subset_classPart hx .refl (h.pointPlace_mem_pointPiece hx p), hzO⟩
    by_contra hk
    exact Set.disjoint_left.1 (hOb K)
      (hpart (h.pointPiece_subset_classPart hx hq (h.pointPlace_mem_pointPiece hx q)))
      (hlake q.1 hk _ (h.pointSpot_mem q).1 fun c hc hc' => by
        simp [IsStageData.pointSpot, edgePoint, hc, hc'])
  have hdrop : ∀ p, closed p → P.IsDropped In p := fun p hp => by
    obtain ⟨b, hb, -⟩ := hOq ⟨p, hp⟩ p .refl
    exact ⟨b, ⟨p, hp⟩, (hpl p b).symm ▸ hb⟩
  have hplv : ∀ e, pl (.inr (h.simplicialComplex.vertexOf e)) = placeMap v (h.dartCoord e).1
      (edgePoint (h.dartCoord e).2.1 (far (h.dartCoord e).2) 0) := fun e => by
    change (Pi.single (h.vertexLabel _) 1 : Fin (d.1 + 1) → ℝ) = _
    rw [placeMap_edgePoint, h.vertexLabel_vertexOf]
    simp
  have hvlake : ∀ e, h.simplicialComplex.kind e ≠ .glued →
      ¬ In (.inr (h.simplicialComplex.vertexOf e)) := by
    rintro e he ⟨K, hK⟩
    refine Set.disjoint_left.1 (hOb K) hK ?_
    rw [hplv]
    exact hlake e he _ (IsStageData.edgePoint_mem le_rfl zero_le_one) fun c hc _ => by
      simp [edgePoint, hc]
  -- a step through the surface or off it
  let R : P.SplitNode → P.SplitNode → Prop := fun u w =>
    P.SplitStep s u w ∨ ∃ p b, u = .inl (p, b) ∧ w = .inl (p, !b)
  have hR : ∀ u w, R u w → R w u := by
    rintro u w (e | ⟨p, b, rfl, rfl⟩)
    · exact Or.inl e.symm
    · exact Or.inr ⟨p, !b, rfl, by rw [Bool.not_not]⟩
  have hdown : ∀ (i : ℕ) (e : Fin h.simplicialComplex.size) (hi : i < P.count e) b,
      ReflTransGen R (.inl (⟨e, ⟨i, hi⟩⟩, b)) (.inr (h.simplicialComplex.vertexOf e)) := by
    intro i
    induction i with
    | zero =>
      intro e hi b
      have hseg : R (.inl (⟨e, ⟨0, hi⟩⟩, !s ⟨e, ⟨0, hi⟩⟩))
          (.inr (h.simplicialComplex.vertexOf e)) :=
        Or.inl (Or.inr ⟨⟨e, 0⟩, Or.inr ⟨by simp [segHead, hi], by simp [segTail]⟩⟩)
      by_cases hb : b = !s ⟨e, ⟨0, hi⟩⟩
      · exact hb ▸ .single hseg
      · refine .head (Or.inr ⟨_, b, rfl, ?_⟩) (.single hseg)
        rw [Bool.eq_not_of_ne hb, Bool.not_not]
    | succ i ih =>
      intro e hi b
      have hseg : R (.inl (⟨e, ⟨i + 1, hi⟩⟩, !s ⟨e, ⟨i + 1, hi⟩⟩))
          (.inl (⟨e, ⟨i, Nat.lt_of_succ_lt hi⟩⟩, s ⟨e, ⟨i, Nat.lt_of_succ_lt hi⟩⟩)) :=
        Or.inl (Or.inr ⟨⟨e, ⟨i + 1, Nat.lt_succ_of_lt hi⟩⟩,
          Or.inr ⟨by simp [segHead, hi], by simp [segTail]⟩⟩)
      by_cases hb : b = !s ⟨e, ⟨i + 1, hi⟩⟩
      · exact hb ▸ .head hseg (ih e _ _)
      · refine .head (Or.inr ⟨_, b, rfl, ?_⟩) (.head hseg (ih e _ _))
        rw [Bool.eq_not_of_ne hb, Bool.not_not]
  have hedge : ∀ e, ReflTransGen R (.inr (h.simplicialComplex.vertexOf e))
      (.inr (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))) := fun e => by
    have hlast : R (segTail s (⟨e, Fin.last _⟩ : Place P.count))
        (.inr (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))) :=
      Or.inl (Or.inr ⟨⟨e, Fin.last _⟩, Or.inl ⟨rfl, by simp [segHead]⟩⟩)
    refine ReflTransGen.tail (ReflTransGen.mono (r := swap R) (fun a b e => hR _ _ e) _ _
      (reflTransGen_swap.2 ?_)) hlast
    unfold segTail
    split_ifs
    · exact .refl
    · exact hdown _ e _ _
  have hexp : ∀ u, In u → ∃ p b, P.IsDropped In p ∧ ¬ In (.inl (p, b)) ∧
      ReflTransGen (P.InsideStep s In) u (.inl (p, b)) := by
    intro u hu
    obtain ⟨a, ha⟩ : ∃ a, ReflTransGen R u (.inr a) := by
      rcases u with ⟨⟨e, i⟩, b⟩ | a
      exacts [⟨_, hdown i.1 e i.2 b⟩, ⟨a, .refl⟩]
    obtain ⟨e₀, he₀, hpath⟩ := hjoin a
    have hwalk : ∀ {c}, ReflTransGen (fun a b => ∃ e, h.simplicialComplex.vertexOf e = a ∧
        h.simplicialComplex.vertexOf (h.simplicialComplex.flip e) = b) a c →
        ReflTransGen R u (.inr c) := by
      intro c hc
      induction hc with
      | refl => exact ha
      | tail _ e ih =>
        obtain ⟨e, rfl, rfl⟩ := e
        exact ih.trans (hedge e)
    have htarget := hwalk hpath
    clear ha hpath hwalk
    induction htarget using ReflTransGen.head_induction_on with
    | refl => exact absurd hu (hvlake e₀ he₀)
    | @head u w huw _ ih =>
      by_cases hw : In w
      · obtain ⟨p, b, h₁, h₂, h₃⟩ := ih hw
        refine ⟨p, b, h₁, h₂, .head ?_ h₃⟩
        rcases huw with e | ⟨p, b, rfl, rfl⟩
        exacts [Or.inl ⟨e, hu⟩, Or.inr (Or.inr ⟨p, b, ⟨b, hu⟩, rfl, rfl⟩)]
      · rcases huw with e | ⟨p, b, rfl, rfl⟩
        · exact absurd ((hiff _ _ e).1 hu) hw
        · exact ⟨p, !b, ⟨b, hu⟩, hw, .single (Or.inr (Or.inr ⟨p, b, ⟨b, hu⟩, rfl, rfl⟩))⟩
  -- from an exposed side everything is in its ball or at its class
  have hout : ∀ (K : {p // closed p}) b, ¬ In (.inl (K.1, b)) → ∀ q,
      ReflTransGen P.SurfaceStep K.1 q →
        ¬ In (.inl (q, b)) ∧ pl (.inl (q, !b)) ∈ O K := by
    intro K b hb q hq
    have hnot : ¬ In (.inl (q, b)) := by
      induction hq with
      | refl => exact hb
      | tail _ e ih => exact fun hi => ih ((hiff _ _ (Or.inl ⟨_, _, b, e, rfl, rfl⟩)).2 hi)
    obtain ⟨c, hc, -⟩ := hOq K q hq
    refine ⟨hnot, ?_⟩
    rcases eq_or_ne c b with rfl | hne
    · exact absurd ⟨K, (hpl q c).symm ▸ hc⟩ hnot
    · rw [Bool.eq_not_of_ne hne] at hc
      exact (hpl q _).symm ▸ hc
  have hZ : ∀ (K : {p // closed p}) b, ¬ In (.inl (K.1, b)) → ∀ u w, P.InsideStep s In u w →
      (pl u ∈ O K ∨ ∃ q, ReflTransGen P.SurfaceStep K.1 q ∧ u = .inl (q, b)) →
        pl w ∈ O K ∨ ∃ q, ReflTransGen P.SurfaceStep K.1 q ∧ w = .inl (q, b) := by
    rintro K b hb u w (⟨e, hu⟩ | ⟨p, q, c, e, -, rfl, rfl⟩ | ⟨p, c, -, rfl, rfl⟩)
      (hO | ⟨r, hr, hr'⟩)
    · exact Or.inl (hkeep K e hO)
    · exact absurd hu (hr' ▸ (hout K b hb r hr).1)
    · exact Or.inl (hkeep K (Or.inl ⟨p, q, c, e, rfl, rfl⟩) hO)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hr')
      exact Or.inr ⟨q, hr.tail e, rfl⟩
    · by_cases hp : ReflTransGen P.SurfaceStep K.1 p
      · obtain rfl : c = !b := by
          by_contra hne
          rw [Bool.eq_not_of_ne hne, Bool.not_not] at hO
          exact (hout K b hb p hp).1 ⟨K, hO⟩
        exact Or.inr ⟨p, hp, by rw [Bool.not_not]⟩
      · exact Or.inl ((hthrough K p c hO).2 hp).2.1
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hr')
      exact Or.inl (hout K c hb p hr).2
  refine ⟨In, ⟨hiff, hvlake, ?_, hexp, ?_, ?_⟩, hdrop⟩
  · rintro p hk ⟨b, K, hb⟩
    rw [hpl] at hb
    exact Set.disjoint_left.1 (hOb K) hb (hlake p.1 hk _ (h.sideSpot_mem s p b) fun c hc hc' => by
      simp [IsStageData.sideSpot, edgePoint, hc, hc'])
  · -- the frontier is connected
    intro p q b c hp hq hb hc hpath
    let K : {p // closed p} := ⟨p, hclosed p hp⟩
    have : pl (.inl (q, c)) ∈ O K ∨ ∃ r, ReflTransGen P.SurfaceStep p r ∧
        (Sum.inl (q, c) : P.SplitNode) = .inl (r, b) := by
      clear hc hq
      generalize (Sum.inl (q, c) : P.SplitNode) = w at hpath ⊢
      induction hpath with
      | refl => exact Or.inr ⟨p, .refl, rfl⟩
      | tail _ e ih => exact hZ K b hb _ _ e ih
    rcases this with hO | ⟨r, hr, e⟩
    · exact absurd ⟨K, hO⟩ hc
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl.inj e)
      exact hr
  · -- an inside is simply connected
    intro u l hl hlast
    rcases l with _ | ⟨u₁, l⟩
    · exact ⟨0, .refl _ _⟩
    obtain ⟨hstep, -⟩ := List.isChain_cons_cons.1 hl
    -- an exposed side below the walk
    have hsymm : ∀ u w, P.InsideStep s In u w → P.InsideStep s In w u := by
      rintro u w (⟨e, hi⟩ | ⟨p, q, c, e, ⟨b, hb⟩, rfl, rfl⟩ | ⟨p, c, hp, rfl, rfl⟩)
      · exact Or.inl ⟨e.symm, (hiff _ _ e).1 hi⟩
      · exact Or.inr (Or.inl ⟨q, p, c, e.symm,
          ⟨b, (hiff _ _ (Or.inl ⟨p, q, b, e, rfl, rfl⟩)).1 hb⟩, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, !c, hp, rfl, by rw [Bool.not_not]⟩)
    obtain ⟨K, b, hb, hu⟩ : ∃ (K : {p // closed p}) (b : Bool), ¬ In (.inl (K.1, b)) ∧
        (pl u ∈ O K ∨ ∃ q, ReflTransGen P.SurfaceStep K.1 q ∧ u = .inl (q, b)) := by
      by_cases hu : In u
      · obtain ⟨p, b, hp, hb, hpath⟩ := hexp u hu
        refine ⟨⟨p, hclosed p hp⟩, b, hb, ?_⟩
        clear hu hl hlast hstep
        induction hpath using ReflTransGen.head_induction_on with
        | refl => exact Or.inr ⟨p, .refl, rfl⟩
        | head e _ ih => exact hZ ⟨p, hclosed p hp⟩ b hb _ _ (hsymm _ _ e) ih
      · rcases hstep with ⟨e, hi⟩ | ⟨p, q, c, e, hp, rfl, rfl⟩ | ⟨p, c, hp, rfl, rfl⟩
        · exact absurd hi hu
        · exact ⟨⟨p, hclosed p hp⟩, c, hu, Or.inr ⟨p, .refl, rfl⟩⟩
        · exact ⟨⟨p, hclosed p hp⟩, c, hu, Or.inr ⟨p, .refl, rfl⟩⟩
    -- the places of the nodes in the ball or on its part
    let Z : P.SplitNode → Prop := fun w =>
      pl w ∈ O K ∨ ∃ q, ReflTransGen P.SurfaceStep K.1 q ∧ w = .inl (q, b)
    let ψ : P.SplitNode → Fin (d.1 + 1) → ℝ := fun w => if pl w ∈ O K then pl w
      else Sum.elim (fun q => h.pointPlace q.1) (fun a => pl (.inr a)) w
    let lab : P.SplitNode → Fin (d.1 + 1) := fun w => h.vertexLabel (P.nodeVertex w)
    have hψ : ∀ q, ReflTransGen P.SurfaceStep K.1 q →
        ψ (.inl (q, b)) = h.pointPlace q ∧ ψ (.inl (q, !b)) = h.sidePlace s q (!b) := fun q hq => by
      obtain ⟨h₁, h₂⟩ := hout K b hb q hq
      exact ⟨if_neg fun hO => h₁ ⟨K, hO⟩, (if_pos h₂).trans (hpl _ _)⟩
    have hat : ∀ w, ∃ m ∈ d.2, (lab w : ℕ) ∈ m ∧ ψ w ∈ faceSet d.1 m := by
      rintro (⟨p, c⟩ | a)
      · obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord p.1).1
        refine ⟨m, hm, hvm _, ?_⟩
        simp only [ψ]
        split_ifs
        exacts [hin hvm ((hpl p c).symm ▸ sidePlace_mem p c), hin hvm (pointPlace_mem p)]
      · obtain ⟨e, rfl⟩ := Quotient.exists_rep a
        obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord e).1
        refine ⟨m, hm, hvm _, ?_⟩
        simp only [ψ, Sum.elim_inr, ite_self]
        exact (hplv e).symm ▸ hin hvm
          (mem_image_of_mem _ (IsStageData.edgePoint_mem le_rfl zero_le_one))
    have hjoined : ∀ w w', P.InsideStep s In w w' → Z w →
        ∃ m ∈ d.2, (lab w : ℕ) ∈ m ∧ (lab w' : ℕ) ∈ m ∧
          JoinedIn (faceSet d.1 m ∩ (O K ∪ h.classPart hx K.1)) (ψ w) (ψ w') := by
      have hball : ∀ {w w'}, P.SplitStep s w w' → pl w ∈ O K →
          ∃ m ∈ d.2, (lab w : ℕ) ∈ m ∧ (lab w' : ℕ) ∈ m ∧
            JoinedIn (faceSet d.1 m ∩ (O K ∪ h.classPart hx K.1)) (ψ w) (ψ w') := by
        intro w w' e hw
        obtain ⟨m, hm, hl₁, hl₂, h₁, h₂, h₃⟩ := exists_member_splitStep hs hmember e
        refine ⟨m, hm, hl₁, hl₂, ?_⟩
        rw [show ψ w = pl w from if_pos hw, show ψ w' = pl w' from if_pos (hkeep K e hw)]
        refine JoinedIn.of_segment_subset fun z hz => ?_
        have hface := (NormalSurfaces.Conjugacy.convex_faceSet _ _).segment_subset h₁ h₂
        exact ⟨hface hz, Or.inl (hOs K _ (convex_segment _ _).isPreconnected
          (hface.trans (hsub hm)) (h₃.mono_right (hband K))
          ⟨_, left_mem_segment _ _ _, hw⟩ hz)⟩
      rintro w w' (⟨e, hi⟩ | ⟨p, q, c, e, -, rfl, rfl⟩ | ⟨p, c, -, rfl, rfl⟩) (hO | ⟨r, hr, hr'⟩)
      · exact hball e hO
      · exact absurd hi (hr' ▸ (hout K b hb r hr).1)
      · exact hball (Or.inl ⟨p, q, c, e, rfl, rfl⟩) hO
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hr')
        obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord p.1).1
        obtain ⟨h₁, -, -, h₄⟩ := surfaceStep_spec hs e c
        obtain ⟨i, hi⟩ := h₁
        refine ⟨m, hm, hvm _, (hi ▸ hvm i : (h.vertexLabel (pointVertex q) : ℕ) ∈ m), ?_⟩
        rw [(hψ p hr).1, (hψ q (hr.tail e)).1]
        refine JoinedIn.of_segment_subset fun z hz => ?_
        have hz' := (h.convex_pointPiece hx p).segment_subset
          (h.pointPlace_mem_pointPiece hx p) h₄ hz
        obtain ⟨y, -, rfl⟩ := id hz'
        exact ⟨hin hvm (mem_image_of_mem _ y.2),
          Or.inr (h.pointPiece_subset_classPart hx hr hz')⟩
      all_goals
        obtain ⟨m, hm, hvm⟩ := hmember (h.dartCoord p.1).1
        refine ⟨m, hm, hvm _, hvm _, ?_⟩
        have hface : ∀ c, segment ℝ (h.sidePlace s p c) (h.pointPlace p) ⊆ faceSet d.1 m :=
          fun c => ((convex_placed _).segment_subset (sidePlace_mem p c) (pointPlace_mem p)).trans
            fun _ => hin hvm
      · by_cases hp : ReflTransGen P.SurfaceStep K.1 p
        · obtain rfl : c = !b := by
            by_contra hne
            rw [Bool.eq_not_of_ne hne, Bool.not_not] at hO
            exact (hout K b hb p hp).1 ⟨K, hO⟩
          rw [Bool.not_not, (hψ p hp).2, (hψ p hp).1]
          exact JoinedIn.of_segment_subset (subset_inter (hface _) (hthrough K p _ hO).1)
        · obtain ⟨-, h₂, h₃, h₄⟩ := (hthrough K p c hO).2 hp
          rw [show ψ (.inl (p, c)) = h.sidePlace s p c from (if_pos hO).trans (hpl p c),
            show ψ (.inl (p, !c)) = h.sidePlace s p (!c) from (if_pos h₂).trans (hpl p _)]
          exact (JoinedIn.of_segment_subset (subset_inter (hface c)
            (h₃.trans subset_union_left))).trans (JoinedIn.of_segment_subset
              (subset_inter (segment_symm ℝ (h.pointPlace p) _ ▸ hface (!c))
                (h₄.trans subset_union_left)))
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj hr')
        rw [(hψ p hr).1, (hψ p hr).2]
        exact (JoinedIn.of_segment_subset (subset_inter (hface _)
          (hthrough K p _ (hout K c hb p hr).2).1)).symm
    have hchain : ∀ (l : List P.SplitNode) w, Z w → (w :: l).IsChain (P.InsideStep s In) →
        (w :: l).IsChain fun a b' => ∃ m ∈ d.2, (lab a : ℕ) ∈ m ∧ (lab b' : ℕ) ∈ m ∧
          JoinedIn (faceSet d.1 m ∩ (O K ∪ h.classPart hx K.1)) (ψ a) (ψ b') := by
      intro l
      induction l with
      | nil => exact fun w _ _ => List.isChain_singleton _
      | cons w' l ih =>
        intro w hw hl
        rw [List.isChain_cons_cons] at hl ⊢
        exact ⟨hjoined w w' hl.1 hw, ih w' (hZ K b hb w w' hl.1 hw) hl.2⟩
    have := hOc K
    obtain ⟨a, ha, k, hk⟩ := isNullPath_of_joinedIn lab ψ hat (hchain _ u hu hl) hlast
    obtain rfl : lab u = a := by simpa using ha
    have : Nonempty h.simplicialComplex.Vertex := ⟨P.nodeVertex u⟩
    have hg : ∀ a b c, listFace d a b c → h.simplicialComplex.CellFill
        (invFun h.vertexLabel a) (invFun h.vertexLabel b) (invFun h.vertexLabel c) := by
      rintro a b c ⟨m, hm, ha, hb, hc⟩
      obtain ⟨t, ht⟩ := hcell m hm
      have key : ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ m →
          h.vertexLabel (invFun h.vertexLabel i) ∈ range (v t) := by
        intro i hi
        obtain ⟨j, rfl⟩ := ht i hi
        obtain ⟨e, he⟩ : ∃ e, h.dartCoord e = (t, (j, 0)) :=
          ⟨(Simplicial.edgeDartEquiv _).symm (t, (j, 0)), Equiv.apply_symm_apply _ _⟩
        refine ⟨j, (invFun_eq ⟨h.simplicialComplex.vertexOf e, ?_⟩).symm⟩
        change v (h.dartCoord e).1 (h.dartCoord e).2.1 = v t j
        rw [he]
      exact cellFill_of_range hinj t (key a ha) (key b hb) (key c hc)
    refine ⟨k, ?_⟩
    have := hk.map hg
    simp only [lab, List.map_map, Function.comp_def, leftInverse_invFun hinj _, List.map_cons,
      List.map_nil] at this
    exact this

end LowDimensionalTopology.Tower
