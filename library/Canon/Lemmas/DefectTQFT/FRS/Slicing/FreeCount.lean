/-
The colourings of a planar diagram without coupons and the colours its tangle admits.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Mathlib.Data.List.Sort

/-!
# Colourings of planar diagrams without coupons

The trace of a diagram without coupons in the plane of the centres is a disjoint union of arcs
between the edge points, so it has one colouring with given values at these points when the class
of its tangle admits them, and none otherwise.

## Main results

* `DefectTQFT.FrobeniusNetwork.card_colourings_free`: the number of these colourings.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {D : Diagram X Y}

/-- The point in the plane at which the end `e` of the tangle of a diagram lies. -/
def endTrace (D : Diagram X Y) (e : Fin D.graph.numArcs × Bool) : ℝ × ℝ :=
  (D.strand (D.graph.arcEquiv e.1).1
    (level (xor e.2 (D.graph.dir (D.graph.arcEquiv e.1).1)))).2

variable (h0 : D.graph.coupons = 0) (hX : X.IsCentred) (hY : Y.IsCentred)

include h0 in
theorem planarTrace_eq_iUnion : planarTrace D = ⋃ r, (fun s => (D.strand r s).2) '' Icc 0 1 := by
  have : IsEmpty (Fin D.graph.coupons) := by
    rw [h0]
    exact Fin.isEmpty
  simp [planarTrace]

/-- The ends on one face, from left to right, lie at the edge points. -/
theorem map_endTrace_faceEnds (top : Bool) :
    ((D.tangle h0 hX hY).toTangleB.faceEnds top).map (endTrace D) =
      List.ofFn (edgePoints (if top then Y else X) top) := by
  have hB : (if top then Y else X).IsCentred := by cases top <;> assumption
  obtain ⟨B, hBdef⟩ : ∃ B, B = if top then Y else X := ⟨_, rfl⟩
  rw [← hBdef] at hB ⊢
  have hP : ∀ e, endTrace D e = (((D.tangle h0 hX hY).endPoint e).1,
      ((D.tangle h0 hX hY).endPoint e).2.2) := fun e => by
    rw [show (D.tangle h0 hX hY).endPoint e = _ from
      D.endPoint_tangleVia h0 hX hY D.graph.arcEquiv D.graph.circleEquiv e]
    rfl
  have hlist : List.ofFn (edgePoints B top) =
      B.pointList.map fun a => (a.1.2, level top) := by
    refine List.ext_getElem (by simp [Boundary.colWord]) fun n h₁ h₂ => ?_
    rw [List.getElem_ofFn, List.getElem_map]
    rfl
  rw [hlist]
  have : Std.Irrefl fun x y : ℝ × ℝ => x.1 < y.1 := ⟨fun x => lt_irrefl _⟩
  have : Std.Antisymm fun x y : ℝ × ℝ => x.1 < y.1 := ⟨fun x y h h' => absurd h (lt_asymm h')⟩
  refine List.Pairwise.eq_of_mem_iff (r := fun x y : ℝ × ℝ => x.1 < y.1) ?_ ?_ fun x => ?_
  · rw [List.pairwise_map]
    refine ((D.tangle h0 hX hY).toTangleB.pairwise_faceEnds top).imp fun {e e'} h => ?_
    rw [hP, hP]
    exact h
  · rw [List.pairwise_map]
    exact hB.pairwise_pointList
  · simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨top', a, ha, hpt, -, -, htop⟩ :=
        D.exists_point_of_end h0 hX hY D.graph.arcEquiv D.graph.circleEquiv e
      have e3 : top' = top := by
        have := htop.symm.trans (((D.tangle h0 hX hY).toTangleB.mem_faceEnds top e).1 he)
        cases top <;> cases top' <;> simp at this ⊢
      subst e3
      refine ⟨a, B.mem_pointList.2 (hBdef ▸ ha), ?_⟩
      rw [hP, show (D.tangle h0 hX hY).endPoint e = _ from hpt]
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨e, hpt, -, -, htop⟩ := D.exists_end_of_point h0 hX hY D.graph.arcEquiv
        D.graph.circleEquiv top (hBdef ▸ B.mem_pointList.1 ha)
      refine ⟨e, ((D.tangle h0 hX hY).toTangleB.mem_faceEnds top e).2 htop, ?_⟩
      rw [hP, show (D.tangle h0 hX hY).endPoint e = _ from hpt]

/-- Colours of the arcs that come from colours of the plane are read at the edge points. -/
theorem colWord_eq_ofFn (F : ℝ × ℝ → Bool) (col : Fin D.graph.numArcs → Bool)
    (h : ∀ e, col e.1 = F (endTrace D e)) (top : Bool) :
    ((D.tangle h0 hX hY).toTangleB.colWord col top).map Prod.fst =
      List.ofFn fun i => F (edgePoints (if top then Y else X) top i) := by
  rw [TangleB.colWord, List.map_map]
  refine (List.map_congr_left (g := F ∘ endTrace D) fun e _ => h e).trans ?_
  rw [← List.map_map, map_endTrace_faceEnds h0 hX hY, List.map_ofFn]
  rfl

open Classical in
/-- **The colourings of a planar diagram without coupons.** -/
theorem card_colourings_free (hplane : D.InCentrePlane)
    (hann : ∀ r, D.graph.annular r = false) (h : Fin X.colWord.length → Bool)
    (g : Fin Y.colWord.length → Bool) :
    Nat.card (colourings (planarTrace D)
      (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim h g)) =
      if (D.tangleClass h0 hX hY).Admits (List.ofFn h) (List.ofFn g) then 1 else 0 := by
  let K : Fin D.graph.ribbons → Set (ℝ × ℝ) := fun r => (fun s => (D.strand r s).2) '' Icc 0 1
  have hK : ∀ r, IsCompact (K r) := fun r => isCompact_Icc.image
    (D.strand_contDiff r).continuous.snd
  have hT : planarTrace D = ⋃ r, K r := planarTrace_eq_iUnion h0
  have hdis : ∀ r r', ∀ x ∈ K r, x ∈ K r' → r = r' := by
    rintro r r' _ ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
    exact (D.strand_injective r r' s s' hs hs'
      (Prod.ext ((hplane r s hs).1.trans (hplane r' s' hs').1.symm) e.symm)).1
  have hfree : ∀ b, D.graph.IsFree b := fun b =>
    D.isFree_of_coupons_eq_zero h0 (hann b.1) b.2
  have hend : ∀ b : Fin D.graph.ribbons × Bool, (D.strand b.1 (level b.2)).2 ∈
      Set.range (Sum.elim (edgePoints X false) (edgePoints Y true)) := by
    intro b
    obtain ⟨top, a, ha, -, -, hv, -⟩ := D.free_end b (hfree b)
    have hmem : (D.strand b.1 (level b.2)).2 ∈
        range (edgePoints (if top then Y else X) top) := by
      obtain ⟨n, hn⟩ := List.mem_iff_get.1 ((if top then Y else X).mem_pointList.2 ha)
      refine ⟨n.cast (by rw [Boundary.colWord, List.length_map]), ?_⟩
      rw [hv]
      exact congrArg (fun a => (a.1.2, level top)) hn
    obtain ⟨i, hi⟩ := hmem
    cases top
    · exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr i, hi⟩
  have hsub : Subsingleton (colourings (planarTrace D)
      (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim h g)) := by
    refine ⟨fun ⟨f, hf⟩ ⟨f', hf'⟩ => Subtype.ext (funext fun ⟨x, hx⟩ => ?_)⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hT ▸ hx)
    have h0r : (D.strand r (level false)).2 ∈ K r := ⟨0, by simp, rfl⟩
    have key : ∀ φ : planarTrace D → Bool, IsLocallyConstant φ → φ ⟨x, hx⟩ =
        φ ⟨_, hT ▸ mem_iUnion.2 ⟨r, h0r⟩⟩ := fun φ hφ => by
      refine hφ.apply_eq_of_isPreconnected (s := Subtype.val ⁻¹' K r) ?_ hr h0r
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (hT ▸ subset_iUnion K r)]
      exact isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.snd.continuousOn
    obtain ⟨i, hi⟩ := hend (r, false)
    have hm : Sum.elim (edgePoints X false) (edgePoints Y true) i ∈ planarTrace D :=
      hi ▸ hT ▸ mem_iUnion.2 ⟨r, h0r⟩
    show f _ = f' _
    rw [key f hf.1, key f' hf'.1]
    refine ((congrArg f (Subtype.ext hi.symm)).trans (hf.2 i hm)).trans ?_
    exact ((congrArg f' (Subtype.ext hi.symm)).trans (hf'.2 i hm)).symm
  have hin : ∀ e, endTrace D e ∈ K (D.graph.arcEquiv e.1).1 := fun e => by
    refine ⟨_, ?_, rfl⟩
    cases xor e.2 (D.graph.dir (D.graph.arcEquiv e.1).1) <;> simp [level]
  have hcov : ∀ top i, edgePoints (if top then Y else X) top i ∈ planarTrace D := by
    intro top i
    obtain ⟨e, -, he⟩ := List.mem_map.1 ((map_endTrace_faceEnds h0 hX hY top).symm ▸
      List.mem_ofFn.2 ⟨i, rfl⟩ : _ ∈ _)
    exact he ▸ hT ▸ mem_iUnion.2 ⟨_, hin e⟩
  have hadm : (D.tangleClass h0 hX hY).Admits (List.ofFn h) (List.ofFn g) ↔
      ∃ col : Fin D.graph.numArcs → Bool,
        ((D.tangle h0 hX hY).toTangleB.colWord col false).map Prod.fst = List.ofFn h ∧
        ((D.tangle h0 hX hY).toTangleB.colWord col true).map Prod.fst = List.ofFn g :=
    (TangleB.FramedHom.isClassOf_mk _ _).admits_iff.trans (TangleB.admits_iff_exists_colWord _)
  have hiff : Nonempty (colourings (planarTrace D)
      (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim h g)) ↔
        (D.tangleClass h0 hX hY).Admits (List.ofFn h) (List.ofFn g) := by
    rw [hadm]
    constructor
    · rintro ⟨f, hf⟩
      let F : ℝ × ℝ → Bool := fun x => if hx : x ∈ planarTrace D then f ⟨x, hx⟩ else false
      refine ⟨fun i => F (endTrace D (i, false)), ?_, ?_⟩
      all_goals
        rw [colWord_eq_ofFn h0 hX hY F _ fun e => ?_]
        swap
        · obtain ⟨i, b⟩ := e
          have hmem : ∀ b, endTrace D (i, b) ∈ planarTrace D := fun b =>
            hT ▸ mem_iUnion.2 ⟨_, hin (i, b)⟩
          simp only [F, dif_pos (hmem _)]
          refine hf.1.apply_eq_of_isPreconnected
            (s := Subtype.val ⁻¹' K (D.graph.arcEquiv i).1) ?_ (hin (i, false)) (hin (i, b))
          refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
          rw [Subtype.image_preimage_coe, inter_eq_right.2 (hT ▸ subset_iUnion K _)]
          exact isPreconnected_Icc.image _ (D.strand_contDiff _).continuous.snd.continuousOn
      · exact congrArg List.ofFn (funext fun i =>
          (dif_pos (hcov false i)).trans (hf.2 (Sum.inl i) _))
      · exact congrArg List.ofFn (funext fun i =>
          (dif_pos (hcov true i)).trans (hf.2 (Sum.inr i) _))
    · rintro ⟨col, h₁, h₂⟩
      let c : Fin D.graph.ribbons → Bool := fun r => col (D.graph.arcEquiv.symm ⟨r, hann r⟩)
      let F : ℝ × ℝ → Bool := fun x => if hx : ∃ r, x ∈ K r then c hx.choose else false
      have hF : ∀ r, ∀ x ∈ K r, F x = c r := fun r x hx => by
        have hx' : ∃ r, x ∈ K r := ⟨r, hx⟩
        simp only [F, dif_pos hx', hdis _ r x hx'.choose_spec hx]
      have hcolF : ∀ e, col e.1 = F (endTrace D e) := fun e => by
        rw [hF _ _ (hin e)]
        simp [c]
      rw [colWord_eq_ofFn h0 hX hY F col hcolF] at h₁ h₂
      refine ⟨⟨fun x => F x.1, ⟨?_, ?_⟩⟩⟩
      · refine (IsLocallyConstant.iff_continuous _).2 (continuous_discrete_rng.2 fun b => ?_)
        rw [← isClosed_compl_iff]
        have e : ((fun x : planarTrace D => F x.1) ⁻¹' {b})ᶜ =
            Subtype.val ⁻¹' ⋃ r ∈ {r | c r ≠ b}, K r := by
          ext ⟨x, hx⟩
          obtain ⟨r, hr⟩ := mem_iUnion.1 (hT ▸ hx)
          simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, hF r x hr,
            exists_prop, mem_ofPred_eq]
          exact ⟨fun hne => ⟨r, hne, hr⟩, fun ⟨r', hne, hr'⟩ => hdis r r' x hr hr' ▸ hne⟩
        rw [e]
        exact ((toFinite _).isClosed_biUnion fun r _ => (hK r).isClosed).preimage
          continuous_subtype_val
      · rintro (i | i) hi
        · exact congrFun (List.ofFn_injective h₁) i
        · exact congrFun (List.ofFn_injective h₂) i
  split
  · next hA =>
    exact Nat.card_eq_one_iff_unique.2 ⟨hsub, hiff.2 hA⟩
  · next hA =>
    have : IsEmpty (colourings (planarTrace D)
        (Sum.elim (edgePoints X false) (edgePoints Y true)) (Sum.elim h g)) :=
      not_nonempty_iff.1 fun hne => hA (hiff.1 hne)
    exact Nat.card_of_isEmpty

end DefectTQFT.FrobeniusNetwork

end
