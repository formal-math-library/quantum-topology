import Canon.Lemmas.Blob.Complement
import Canon.Lemmas.Blob.Windows
import Canon.Lemmas.Blob.FieldsEquiv
import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Blob chains on the circle with cut points

The fields allowed on a set of arcs and a set of cut points. A cut point can always be added
(`exists_cone_point`), and over a fixed set of cut points the chains are exact relative to the
fields killed by composing the labels in each gap (`exists_column_eq`).
-/

namespace BlobComplex

open CategoryTheory Set Finsupp

universe u v w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

variable (C) in
/-- The fields that avoid a set of points. -/
noncomputable def avoidFields (A : Set UnitAddCircle) : Submodule k (MarkingModule k C) :=
  LinearMap.ker (avoidMap k C A - LinearMap.id)

/-- A field avoids a set exactly when the projection fixes it. -/
theorem mem_avoidFields {A : Set UnitAddCircle} {x : MarkingModule k C} :
    x ∈ avoidFields k C A ↔ avoidMap k C A x = x := by
  rw [avoidFields, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Avoiding a larger set avoids a smaller one. -/
theorem avoidFields_antitone {A B : Set UnitAddCircle} (h : A ⊆ B) :
    avoidFields k C B ≤ avoidFields k C A := by
  intro x hx
  rw [mem_avoidFields] at hx ⊢
  calc avoidMap k C A x = avoidMap k C A (avoidMap k C B x) := by rw [hx]
    _ = avoidMap k C B x := by rw [avoidMap_avoidMap, union_eq_self_of_subset_left h]
    _ = x := hx

/-- Avoiding two sets avoids their union. -/
theorem mem_avoidFields_union {A B : Set UnitAddCircle} {x : MarkingModule k C}
    (hA : x ∈ avoidFields k C A) (hB : x ∈ avoidFields k C B) : x ∈ avoidFields k C (A ∪ B) := by
  rw [mem_avoidFields] at *
  rw [← avoidMap_avoidMap, hB, hA]

/-- Every field avoids all sets away from some finite set of points. -/
theorem exists_finset_avoidFields (x : MarkingModule k C) :
    ∃ P : Finset UnitAddCircle, ∀ A : Set UnitAddCircle, (∀ p ∈ P, p ∉ A) →
      x ∈ avoidFields k C A := by
  classical
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨∅, fun A _ ↦ zero_mem _⟩
  | add f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨P', hP'⟩ := hg
    exact ⟨P ∪ P', fun A hA ↦ add_mem (hP A fun p hp ↦ hA p (Finset.mem_union_left _ hp))
      (hP' A fun p hp ↦ hA p (Finset.mem_union_right _ hp))⟩
  | single X r =>
    refine ⟨X.pts, fun A hA ↦ ?_⟩
    have hs : (Submodule.Quotient.mk (Finsupp.single X r) : MarkingModule k C) =
        r • X.field k := by
      rw [Marking.field, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs]
    refine Submodule.smul_mem _ r ?_
    rw [mem_avoidFields, avoidMap_field, if_pos hA]

/-- Linear maps agreeing on markings avoiding a set agree on the fields avoiding it. -/
theorem eq_of_mem_avoidFields {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : MarkingModule k C →ₗ[k] M} {A : Set UnitAddCircle} {x : MarkingModule k C}
    (hx : x ∈ avoidFields k C A)
    (h : ∀ X : Marking C, (∀ p ∈ X.pts, p ∉ A) → φ (X.field k) = ψ (X.field k)) : φ x = ψ x := by
  classical
  rw [← (mem_avoidFields k).1 hx]
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext (φ := φ.comp (avoidMap k C A))
    (ψ := ψ.comp (avoidMap k C A)) fun X ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, avoidMap_field]
  split_ifs with hX
  · exact h X hX
  · rw [map_zero, map_zero]

/-- Merging a window keeps the avoidance of a set outside it. -/
theorem avoidMap_mergeMap {a b : ℝ} {A : Set UnitAddCircle}
    (hA : ∀ y ∈ Ioo a b, (y : UnitAddCircle) ∉ A) (x : MarkingModule k C) :
    avoidMap k C A (mergeMap k C a b x) = mergeMap k C a b (avoidMap k C A x) := by
  classical
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext
    (φ := (avoidMap k C A).comp (mergeMap k C a b))
    (ψ := (mergeMap k C a b).comp (avoidMap k C A)) fun X ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mergeMap_field, avoidMap_field, avoidMap_field]
  have hiff : (∀ p ∈ (X.merge a b).pts, p ∉ A) ↔ ∀ p ∈ X.pts, p ∉ A := by
    by_cases hX : X.IsWindow a b
    · constructor
      · intro h p hp
        rcases isOutside_or_exists a b p with ho | ⟨y, hy, rfl⟩
        · exact h p ((X.mem_merge_pts_of_isOutside ho).2 hp)
        · exact hA y hy
      · intro h p hp
        rcases (X.mem_merge_pts hX).1 hp with rfl | ⟨hp', -⟩
        · exact hA _ ⟨by linarith [hX.lt], by linarith [hX.lt]⟩
        · exact h p hp'
    · rw [Marking.merge, dif_neg hX]
  simp only [hiff]
  split_ifs
  · rw [mergeMap_field]
  · rw [map_zero]

/-- Merging a window keeps the fields avoiding a set outside it. -/
theorem mergeMap_mem_avoidFields {a b : ℝ} {A : Set UnitAddCircle}
    (hA : ∀ y ∈ Ioo a b, (y : UnitAddCircle) ∉ A) {x : MarkingModule k C}
    (hx : x ∈ avoidFields k C A) : mergeMap k C a b x ∈ avoidFields k C A := by
  rw [mem_avoidFields] at hx ⊢
  rw [avoidMap_mergeMap k hA, hx]

/-- The ends of an arc. -/
def arcEnds (J : Circle.Arc) : Set UnitAddCircle := {J.start, J.finish}

/-- Merging the window of an arc. -/
noncomputable def mergeArc (J : Circle.Arc) : MarkingModule k C →ₗ[k] MarkingModule k C :=
  mergeMap k C (arcStart J) (arcStart J + J.length)

/-- The points of an arc. -/
theorem arc_toSet_eq (J : Circle.Arc) :
    J.toSet = ((↑) : ℝ → UnitAddCircle) '' Icc (arcStart J) (arcStart J + J.length) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨arcStart J + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by rw [AddCircle.coe_add, coe_arcStart]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - arcStart J, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    show J.start + _ = _
    rw [← coe_arcStart J, ← AddCircle.coe_add, add_sub_cancel]

omit [Preadditive C] in
/-- An arc has unmarked ends in a marking avoiding them. -/
theorem isWindow_of_avoid {J : Circle.Arc} {X : Marking C}
    (h : ∀ p ∈ X.pts, p ∉ arcEnds J) : X.IsWindow (arcStart J) (arcStart J + J.length) :=
  ⟨by linarith [J.length_pos], by linarith [J.length_lt_one],
    fun hp ↦ h _ hp (Or.inl (coe_arcStart J)), fun hp ↦ h _ hp (Or.inr (coe_arcStart_add_length J))⟩

/-- Merging a smaller arc first does not change the merge of a larger one. -/
theorem mergeArc_mergeArc {S T : Circle.Arc} (h : S.toSet ⊆ T.toSet) {x : MarkingModule k C}
    (hx : x ∈ avoidFields k C (arcEnds S ∪ arcEnds T)) :
    mergeArc k T (mergeArc k S x) = mergeArc k T x := by
  have hle := Circle.Arc.offset_add_length_le h
  have hn0 := UnitAddCircle.offset_nonneg T.start S.start
  have hcoe : ((arcStart T + UnitAddCircle.offset T.start S.start : ℝ) : UnitAddCircle) =
      (arcStart S : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_arcStart, coe_arcStart, UnitAddCircle.add_offset]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hcoe.symm)
  rw [zsmul_one] at hn
  refine eq_of_mem_avoidFields k (φ := (mergeArc k T).comp (mergeArc k S)) hx fun X hX ↦ ?_
  have hS : X.IsWindow (arcStart S) (arcStart S + S.length) :=
    isWindow_of_avoid fun p hp hpe ↦ hX p hp (Or.inl hpe)
  have hT : X.IsWindow (arcStart T) (arcStart T + T.length) :=
    isWindow_of_avoid fun p hp hpe ↦ hX p hp (Or.inr hpe)
  have hS' : X.IsWindow (arcStart S + n) (arcStart S + S.length + n) :=
    ⟨by linarith [S.length_pos], by linarith [S.length_lt_one],
      by rw [coe_add_intCast]; exact hS.left_notMem,
      by rw [coe_add_intCast]; exact hS.right_notMem⟩
  rw [LinearMap.comp_apply, mergeArc, mergeArc, mergeMap_field, mergeMap_field, mergeMap_field,
    ← X.merge_add_int (arcStart S) (arcStart S + S.length) n,
    X.merge_merge_of_subset hS' hT (by linarith) (by linarith)]

/-- Merges of disjoint arcs commute. -/
theorem mergeArc_comm {S T : Circle.Arc} (h : Disjoint S.toSet T.toSet) {x : MarkingModule k C}
    (hx : x ∈ avoidFields k C (arcEnds S ∪ arcEnds T)) :
    mergeArc k T (mergeArc k S x) = mergeArc k S (mergeArc k T x) := by
  refine eq_of_mem_avoidFields k (φ := (mergeArc k T).comp (mergeArc k S))
    (ψ := (mergeArc k S).comp (mergeArc k T)) hx fun X hX ↦ ?_
  have hS : X.IsWindow (arcStart S) (arcStart S + S.length) :=
    isWindow_of_avoid fun p hp hpe ↦ hX p hp (Or.inl hpe)
  have hT : X.IsWindow (arcStart T) (arcStart T + T.length) :=
    isWindow_of_avoid fun p hp hpe ↦ hX p hp (Or.inr hpe)
  rw [arc_toSet_eq, arc_toSet_eq, Set.disjoint_left] at h
  simp only [LinearMap.comp_apply, mergeArc, mergeMap_field]
  rw [X.merge_comm hS hT fun y hy z hz he ↦ h ⟨y, hy, rfl⟩ ⟨z, hz, he.symm⟩]

/-- A set of arcs in which any two are disjoint or nested as closed sets, so that no two arcs side
by side share an end.  Blob configurations (`Circle.IsConfiguration`) may contain such arcs; they are
the sets with `IsTouching`, and by `exists_homologyEquiv_touchingFields` the sets considered here
carry all their homology. -/
def IsLaminar (S : Finset Circle.Arc) : Prop :=
  ∀ I ∈ S, ∀ J ∈ S, Disjoint I.toSet J.toSet ∨ I.toSet ⊆ J.toSet ∨ J.toSet ⊆ I.toSet

/-- An arc of a set containing no other arc of it. -/
def IsTwigIn (S : Finset Circle.Arc) (J : Circle.Arc) : Prop :=
  J ∈ S ∧ ∀ I ∈ S, I.toSet ⊆ J.toSet → I = J

variable (C) in
/-- The fields that avoid the ends of a set of arcs and have evaluation zero along its twigs. -/
noncomputable def arcLabels (S : Finset Circle.Arc) : Submodule k (MarkingModule k C) :=
  avoidFields k C {p | ∃ J ∈ S, p ∈ arcEnds J} ⊓
    ⨅ J, ⨅ (_ : IsTwigIn S J), LinearMap.ker (mergeArc k J)

/-- Membership in the labels of a set of arcs. -/
theorem mem_arcLabels {S : Finset Circle.Arc} {x : MarkingModule k C} :
    x ∈ arcLabels k C S ↔ x ∈ avoidFields k C {p | ∃ J ∈ S, p ∈ arcEnds J} ∧
      ∀ J, IsTwigIn S J → mergeArc k J x = 0 := by
  simp [arcLabels, Submodule.mem_iInf]

open Classical in
variable (C) in
/-- The fields allowed on a set of arcs, any two disjoint or nested; only zero on other sets of
arcs. -/
noncomputable def arcFields (S : Finset Circle.Arc) : Submodule k (MarkingModule k C) :=
  if IsLaminar S then arcLabels k C S else ⊥

/-- Membership in the fields of a set of arcs. -/
theorem mem_arcFields {S : Finset Circle.Arc} (hS : IsLaminar S) {x : MarkingModule k C} :
    x ∈ arcFields k C S ↔ x ∈ avoidFields k C {p | ∃ J ∈ S, p ∈ arcEnds J} ∧
      ∀ J, IsTwigIn S J → mergeArc k J x = 0 := by
  rw [arcFields, if_pos hS, mem_arcLabels]

/-- Forgetting an arc keeps a field allowed. -/
theorem arcFields_le_erase (S : Finset Circle.Arc) [DecidableEq Circle.Arc] {b : Circle.Arc}
    (hb : b ∈ S) : arcFields k C S ≤ arcFields k C (S.erase b) := by
  by_cases hS : IsLaminar S
  swap
  · simp [arcFields, hS]
  intro x hx
  rw [mem_arcFields k hS] at hx
  have hS' : IsLaminar (S.erase b) := fun I hI J hJ ↦
    hS I (Finset.mem_of_mem_erase hI) J (Finset.mem_of_mem_erase hJ)
  rw [mem_arcFields k hS']
  refine ⟨avoidFields_antitone k ?_ hx.1, fun T hT ↦ ?_⟩
  · rintro p ⟨J, hJ, hp⟩
    exact ⟨J, Finset.mem_of_mem_erase hJ, hp⟩
  have hTS := Finset.mem_of_mem_erase hT.1
  by_cases htw : IsTwigIn S T
  · exact hx.2 T htw
  obtain ⟨L, hL, hLT, hLne⟩ : ∃ L ∈ S, L.toSet ⊆ T.toSet ∧ L ≠ T := by
    simpa [IsTwigIn, hTS] using htw
  have key : ∀ K ∈ S, K.toSet ⊆ T.toSet → K = T ∨ K = b := fun K hK hKT ↦ by
    by_cases hKb : K = b
    · exact Or.inr hKb
    · exact Or.inl (hT.2 K (Finset.mem_erase.2 ⟨hKb, hK⟩) hKT)
  obtain rfl : L = b := (key L hL hLT).resolve_left hLne
  have htwig : IsTwigIn S L := ⟨hb, fun K hK hKL ↦ (key K hK (hKL.trans hLT)).resolve_left
    fun he ↦ hLne (Circle.Arc.eq_of_toSet_eq (hLT.antisymm (he ▸ hKL)))⟩
  rw [← mergeArc_mergeArc k hLT (avoidFields_antitone k (by
    rintro p (hp | hp)
    exacts [⟨L, hL, hp⟩, ⟨T, hTS, hp⟩]) hx.1), hx.2 L htwig, map_zero]

/-- The point of the circle of a cut. -/
def cutPoint (q : (Ico (0 : ℝ) 1)ᵒᵈ) : UnitAddCircle :=
  ((OrderDual.ofDual q).1 : UnitAddCircle)

open Classical in
variable (C) in
/-- The fields allowed on a set of arcs, any two disjoint or nested, and a set of cut points outside
them; only zero on other sets. -/
noncomputable def cutFields (S : Finset Circle.Arc) (Q : Finset (Ico (0 : ℝ) 1)ᵒᵈ) :
    Submodule k (MarkingModule k C) :=
  if ∀ J ∈ S, ∀ q ∈ Q, cutPoint q ∉ J.toSet then
    arcFields k C S ⊓ avoidFields k C {p | ∃ q ∈ Q, cutPoint q = p}
  else ⊥

/-- Forgetting an arc keeps a field allowed. -/
theorem cutFields_le_erase_arc [DecidableEq Circle.Arc] (S : Finset Circle.Arc)
    (Q : Finset (Ico (0 : ℝ) 1)ᵒᵈ) {b : Circle.Arc} (hb : b ∈ S) :
    cutFields k C S Q ≤ cutFields k C (S.erase b) Q := by
  by_cases h : ∀ J ∈ S, ∀ q ∈ Q, cutPoint q ∉ J.toSet
  · rw [cutFields, cutFields, if_pos h, if_pos fun J hJ ↦ h J (Finset.mem_of_mem_erase hJ)]
    exact inf_le_inf_right _ (arcFields_le_erase k S hb)
  · rw [cutFields, if_neg h]
    exact bot_le

/-- Forgetting a cut point keeps a field allowed. -/
theorem cutFields_le_erase_cut (S : Finset Circle.Arc) (Q : Finset (Ico (0 : ℝ) 1)ᵒᵈ)
    (q : (Ico (0 : ℝ) 1)ᵒᵈ) : cutFields k C S Q ≤ cutFields k C S (Q.erase q) := by
  by_cases h : ∀ J ∈ S, ∀ q ∈ Q, cutPoint q ∉ J.toSet
  · rw [cutFields, cutFields, if_pos h,
      if_pos fun J hJ q' hq' ↦ h J hJ q' (Finset.mem_of_mem_erase hq')]
    refine inf_le_inf_left _ (avoidFields_antitone k ?_)
    rintro p ⟨q', hq', rfl⟩
    exact ⟨q', Finset.mem_of_mem_erase hq', rfl⟩
  · rw [cutFields, if_neg h]
    exact bot_le

/-- A cut point can be added outside finitely many nested or disjoint arcs. -/
theorem exists_cone_point (S : Finset Circle.Arc)
    (c : Finset (Ico (0 : ℝ) 1)ᵒᵈ →₀ MarkingModule k C) (hc : ∀ Q, c Q ∈ cutFields k C S Q) :
    ∃ v, ∀ Q, v ∈ Q ∨ c Q ∈ cutFields k C S (insert v Q) := by
  classical
  by_cases hS : IsLaminar S
  swap
  · refine ⟨OrderDual.toDual ⟨0, by norm_num⟩, fun Q ↦ Or.inr ?_⟩
    have h0 : c Q = 0 := by
      have := hc Q
      simp only [cutFields, arcFields, hS, if_false] at this
      split_ifs at this with h
      · simpa using this
      · simpa using this
    rw [h0]
    exact zero_mem _
  choose P hP using fun x : MarkingModule k C ↦ exists_finset_avoidFields k x
  let Pall := c.support.biUnion fun Q ↦ P (c Q)
  have : Nontrivial UnitAddCircle := ⟨⟨((0 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle),
    fun h ↦ by
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by norm_num)
        (by norm_num)).1 h
      norm_num at this⟩⟩
  have hinf : (⋃ J ∈ S, J.toSet)ᶜ.Infinite := by
    refine infinite_compl_biUnion_of_laminar S Circle.Arc.toSet (fun J _ ↦ ?_) (fun J _ ↦ ?_)
      (fun J _ ↦ ?_) hS
    · rw [arc_toSet_eq]
      exact (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
    · exact ⟨J.start, Circle.Arc.mem_toSet.2 (by simp [J.length_pos.le])⟩
    · intro he
      have := Circle.Arc.mem_toSet.1
        (he.symm.subset (mem_univ (J.start + (((J.length + 1) / 2 : ℝ) : UnitAddCircle))))
      rw [UnitAddCircle.offset_add (by linarith [J.length_pos])
        (by linarith [J.length_lt_one])] at this
      linarith [J.length_lt_one]
  obtain ⟨x, hx, hxP⟩ := (hinf.sdiff Pall.finite_toSet).nonempty
  refine ⟨OrderDual.toDual ⟨AddCircle.equivIco (1 : ℝ) 0 x,
    (AddCircle.equivIco (1 : ℝ) 0 x).2.1,
    (AddCircle.equivIco (1 : ℝ) 0 x).2.2.trans_eq (zero_add 1)⟩, fun Q ↦ Or.inr ?_⟩
  set v := OrderDual.toDual (α := Ico (0 : ℝ) 1) ⟨AddCircle.equivIco (1 : ℝ) 0 x, _⟩
  have hv : cutPoint v = x := coe_equivIco_one 0 x
  by_cases hQ : c Q = 0
  · rw [hQ]
    exact zero_mem _
  have hcQ := hc Q
  simp only [cutFields] at hcQ ⊢
  split_ifs at hcQ with h
  swap
  · exact absurd (by simpa using hcQ) hQ
  rw [if_pos fun J hJ q hq ↦ ?_]
  · refine ⟨hcQ.1, ?_⟩
    have hxav : c Q ∈ avoidFields k C {x} := hP _ _ fun p hp hpx ↦ hxP
      (Finset.mem_biUnion.2 ⟨Q, Finsupp.mem_support_iff.2 hQ, by rwa [← mem_singleton_iff.1 hpx]⟩)
    refine avoidFields_antitone k ?_ (mem_avoidFields_union k hxav hcQ.2)
    rintro p ⟨q, hq, rfl⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    exacts [Or.inl hv, Or.inr ⟨q, hq, rfl⟩]
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · rw [hv]
      exact fun hxJ ↦ hx (mem_biUnion hJ hxJ)
    · exact h J hJ q hq

section Column

variable {n : ℕ} {t : Fin (n + 1) → ℝ}

/-- The points outside all windows of the gaps. -/
def windowsOutside (t : Fin (n + 1) → ℝ) (ε : ℝ) : Set UnitAddCircle :=
  {p | ∀ i, IsOutside (t i + ε) (nextCut t i - ε) p}

/-- Over fixed cut points the chains are exact relative to the fields killed by merging a window
in each gap. -/
theorem exists_column_eq [LinearOrder Circle.Arc] (ht : StrictMono t)
    (hI : ∀ i, t i ∈ Ico (0 : ℝ) 1) (Q : Finset (Ico (0 : ℝ) 1)ᵒᵈ)
    (hQ : {p | ∃ q ∈ Q, cutPoint q = p} = range fun i ↦ (t i : UnitAddCircle))
    (c : Finset Circle.Arc →₀ MarkingModule k C) (hc : ∀ S, c S ∈ cutFields k C S Q)
    (hd : boundary k Circle.Arc (MarkingModule k C) c = 0)
    (h0 : ∀ ε, 0 < ε → (∀ i, t i + ε < nextCut t i - ε) →
      c ∅ ∈ avoidFields k C (windowsOutside t ε) →
      (List.finRange (n + 1)).foldl
        (fun x i ↦ mergeMap k C (t i + ε) (nextCut t i - ε) x) (c ∅) = 0) :
    ∃ y : Finset Circle.Arc →₀ MarkingModule k C, (∀ S, y S ∈ cutFields k C S Q) ∧
      boundary k Circle.Arc (MarkingModule k C) y = c := by
  classical
  choose P hP using fun x : MarkingModule k C ↦ exists_finset_avoidFields k x
  let E : Finset UnitAddCircle := (c.support.biUnion fun S ↦ P (c S)) ∪
    (c.support.biUnion fun S ↦ S.biUnion fun J ↦ {J.start, J.finish})
  obtain ⟨ε, hε, hmargin, hwin⟩ := exists_window_margin ht hI E
  have hin : ∀ i, Icc (t i + ε) (nextCut t i - ε) ⊆ Ioo (t i) (nextCut t i) := fun i ↦
    Icc_subset_Ioo (by linarith) (by linarith)
  have hlen : ∀ i, nextCut t i - ε - (t i + ε) < 1 := fun i ↦ by
    linarith [nextCut_le hI i, ht.monotone (Fin.zero_le i)]
  let A : Fin (n + 1) → Circle.Arc := fun i ↦
    ⟨((t i + ε : ℝ) : UnitAddCircle), nextCut t i - ε - (t i + ε), by linarith [hmargin i], hlen i⟩
  let W : Fin (n + 1) → Set UnitAddCircle := fun i ↦
    ((↑) : ℝ → UnitAddCircle) '' Ioo (t i + ε) (nextCut t i - ε)
  have hAset : ∀ i, (A i).toSet =
      ((↑) : ℝ → UnitAddCircle) '' Icc (t i + ε) (nextCut t i - ε) := by
    intro i
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨t i + ε + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, AddCircle.coe_add _ _ _⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y - (t i + ε), ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      show ((t i + ε : ℝ) : UnitAddCircle) + _ = _
      rw [← AddCircle.coe_add, add_sub_cancel]
  have hWA : ∀ i, W i ⊆ (A i).toSet := fun i ↦ by
    rw [hAset]
    exact image_mono Ioo_subset_Icc_self
  have hdisj : ∀ i j, i ≠ j → Disjoint (A i).toSet (A j).toSet := by
    intro i j hij
    rw [hAset, hAset, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact hij (eq_of_mem_gap ht hI (hin i hy) (hin j hz) he.symm)
  have hAQ : ∀ i, ∀ q ∈ Q, cutPoint q ∉ (A i).toSet := by
    intro i q hq hm
    obtain ⟨j, hj⟩ : cutPoint q ∈ range fun i ↦ (t i : UnitAddCircle) := hQ ▸ ⟨q, hq, rfl⟩
    rw [hAset] at hm
    obtain ⟨y, hy, he⟩ := hm
    exact coe_ne_cut_of_mem_gap ht hI (hin i hy) (he.trans hj.symm)
  have hmerge : ∀ i, mergeArc k (C := C) (A i) =
      mergeMap k C (t i + ε) (nextCut t i - ε) := by
    intro i
    have hcoe : ((arcStart (A i) : ℝ) : UnitAddCircle) = ((t i + ε : ℝ) : UnitAddCircle) :=
      coe_arcStart (A i)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hcoe)
    rw [zsmul_one] at hm
    have hl : (A i).length = nextCut t i - ε - (t i + ε) := rfl
    rw [mergeArc, ← mergeMap_add_int (arcStart (A i)) (arcStart (A i) + (A i).length) m]
    congr 1 <;> linarith
  let O : Set UnitAddCircle := windowsOutside t ε
  have hWO : ∀ i, ∀ y ∈ Ioo (t i + ε) (nextCut t i - ε), (y : UnitAddCircle) ∉ O :=
    fun i y hy ho ↦ ho i y hy rfl
  have hendsO : ∀ i, arcEnds (A i) ⊆ O := by
    intro i p hp j y hy he
    have hpm : ∃ z, (z = t i + ε ∨ z = nextCut t i - ε) ∧ (z : UnitAddCircle) = p := by
      rcases hp with rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · refine ⟨_, Or.inr rfl, ?_⟩
        show ((nextCut t i - ε : ℝ) : UnitAddCircle) = ((t i + ε : ℝ) : UnitAddCircle) + _
        rw [← AddCircle.coe_add, add_sub_cancel]
    obtain ⟨z, hz, rfl⟩ := hpm
    have hzi : z ∈ Icc (t i + ε) (nextCut t i - ε) := by
      rcases hz with rfl | rfl <;> constructor <;> linarith [hmargin i]
    obtain rfl : j = i := eq_of_mem_gap ht hI (hin j (Ioo_subset_Icc_self hy)) (hin i hzi) he
    have hyz : y = z := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := t j + ε)
      ⟨hy.1.le, by linarith [hy.2, hlen j]⟩ ⟨hzi.1, by linarith [hzi.2, hlen j]⟩).1 he
    rcases hz with rfl | rfl <;> linarith [hy.1, hy.2]
  let U : Finset Circle.Arc → Submodule k (MarkingModule k C) := fun S ↦
    if ∀ J ∈ S, ∃ i, J.toSet ⊆ W i then cutFields k C S Q ⊓ avoidFields k C O else ⊥
  have hU : ∀ S x, x ∈ U S → x ≠ 0 → (∀ J ∈ S, ∃ i, J.toSet ⊆ W i) ∧ IsLaminar S ∧
      (∀ J ∈ S, ∀ q ∈ Q, cutPoint q ∉ J.toSet) ∧ x ∈ arcFields k C S ∧
      x ∈ avoidFields k C {p | ∃ q ∈ Q, cutPoint q = p} ∧ x ∈ avoidFields k C O := by
    intro S x hx hne
    simp only [U, cutFields] at hx
    split_ifs at hx with h1 h2
    · refine ⟨h1, ?_, h2, hx.1.1, hx.1.2, hx.2⟩
      by_contra hlam
      exact hne (by simpa [arcFields, hlam] using hx.1.1)
    · exact absurd (by simpa using hx.1) hne
    · exact absurd (by simpa using hx) hne
  have hWsub : ∀ {i j : Fin (n + 1)} {J : Circle.Arc}, J.toSet ⊆ W j → J.toSet ⊆ W i → i = j := by
    intro i j J hj hi
    by_contra hij
    have hm : J.start ∈ J.toSet := Circle.Arc.mem_toSet.2 (by simp [J.length_pos.le])
    exact Set.disjoint_left.1 (hdisj i j hij) (hWA i (hi hm)) (hWA j (hj hm))
  have hsep : ∀ {i : Fin (n + 1)} {S : Finset Circle.Arc}, (∀ J ∈ S, ∃ j, J.toSet ⊆ W j) →
      ∀ J ∈ S, ¬J.toSet ⊆ W i → Disjoint J.toSet (A i).toSet := by
    intro i S hS J hJ hn
    obtain ⟨j, hj⟩ := hS J hJ
    exact Disjoint.mono_left (hj.trans (hWA j)) (hdisj j i fun e ↦ hn (e ▸ hj))
  have hinsert : ∀ (i : Fin (n + 1)) (S : Finset Circle.Arc) (y : MarkingModule k C),
      (∀ J ∈ S, ∃ j, J.toSet ⊆ W j) → IsLaminar S →
      (∀ J ∈ S, ∀ q ∈ Q, cutPoint q ∉ J.toSet) →
      y ∈ avoidFields k C {p | ∃ J ∈ S, p ∈ arcEnds J} →
      y ∈ avoidFields k C {p | ∃ q ∈ Q, cutPoint q = p} → y ∈ avoidFields k C O →
      (∀ J, IsTwigIn (insert (A i) S) J → mergeArc k J y = 0) →
      y ∈ cutFields k C (insert (A i) S) Q := by
    intro i S y hcov hlam hSQ he hq ho htw
    have hrel : ∀ J ∈ S, J.toSet ⊆ (A i).toSet ∨ Disjoint J.toSet (A i).toSet := fun J hJ ↦ by
      by_cases hJi : J.toSet ⊆ W i
      · exact Or.inl (hJi.trans (hWA i))
      · exact Or.inr (hsep hcov J hJ hJi)
    have hlam' : IsLaminar (insert (A i) S) := by
      intro I hI' J hJ
      rcases Finset.mem_insert.1 hI' with rfl | hI' <;> rcases Finset.mem_insert.1 hJ with rfl | hJ
      · exact Or.inr (Or.inl subset_rfl)
      · rcases hrel J hJ with h | h
        exacts [Or.inr (Or.inr h), Or.inl h.symm]
      · rcases hrel I hI' with h | h
        exacts [Or.inr (Or.inl h), Or.inl h]
      · exact hlam I hI' J hJ
    have hQ' : ∀ J ∈ insert (A i) S, ∀ q ∈ Q, cutPoint q ∉ J.toSet := fun J hJ q hq' ↦ by
      rcases Finset.mem_insert.1 hJ with rfl | hJ
      exacts [hAQ i q hq', hSQ J hJ q hq']
    rw [cutFields, if_pos hQ', Submodule.mem_inf, mem_arcFields k hlam']
    refine ⟨⟨avoidFields_antitone k ?_ (mem_avoidFields_union k he ho), htw⟩, hq⟩
    rintro p ⟨J, hJ, hp⟩
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    exacts [Or.inr (hendsO i hp), Or.inl ⟨J, hJ, hp⟩]
  have hcomm : ∀ (i : Fin (n + 1)) (S : Finset Circle.Arc) (x : MarkingModule k C),
      (∀ J ∈ S, ∃ j, J.toSet ⊆ W j) → IsLaminar S → x ∈ arcFields k C S →
      x ∈ avoidFields k C O → (∀ J ∈ S, ¬J.toSet ⊆ W i) →
      ∀ J, IsTwigIn S J → mergeArc k J (mergeArc k (A i) x) = 0 := by
    intro i S x hcov hlam hx ho hnone J hJ
    rw [mem_arcFields k hlam] at hx
    rw [mergeArc_comm k (hsep hcov J hJ.1 (hnone J hJ.1)).symm (avoidFields_antitone k (by
      rintro p (hp | hp)
      exacts [Or.inr (hendsO i hp), Or.inl ⟨J, hJ.1, hp⟩]) (mem_avoidFields_union k hx.1 ho)),
      hx.2 J hJ, map_zero]
  have hcS : ∀ S, c S ≠ 0 → (∀ J ∈ S, ∀ q ∈ Q, cutPoint q ∉ J.toSet) ∧
      c S ∈ avoidFields k C {p | ∃ q ∈ Q, cutPoint q = p} := by
    intro S hne
    have := hc S
    simp only [cutFields] at this
    split_ifs at this with h
    · exact ⟨h, this.2⟩
    · exact absurd (by simpa using this) hne
  have hcO : ∀ S, c S ∈ avoidFields k C O := by
    intro S
    by_cases hS : c S = 0
    · rw [hS]
      exact zero_mem _
    refine avoidFields_antitone k ?_ (mem_avoidFields_union k
      (hP (c S) (O \ {p | ∃ q ∈ Q, cutPoint q = p}) ?_) (hcS S hS).2)
    · intro p hp
      by_cases hpQ : p ∈ {p | ∃ q ∈ Q, cutPoint q = p}
      exacts [Or.inr hpQ, Or.inl ⟨hp, hpQ⟩]
    · rintro p hp ⟨hpO, hpQ⟩
      rw [hQ] at hpQ
      obtain ⟨i, y, hy, rfl⟩ := exists_mem_gap (x := p) fun i he ↦ hpQ ⟨i, he.symm⟩
      exact hpO i y (hwin i y hy (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨S, Finsupp.mem_support_iff.2 hS, hp⟩))) rfl
  have hcover : ∀ S, c S ≠ 0 → ∀ J ∈ S, ∃ i, J.toSet ⊆ W i := by
    intro S hS J hJ
    have hconn : IsConnected J.toSet := by
      rw [arc_toSet_eq]
      exact (isConnected_Icc (by linarith [J.length_pos])).image _
        (AddCircle.continuous_mk' 1).continuousOn
    obtain ⟨i, hi⟩ := exists_subset_gap ht hI hconn fun j hm ↦ by
      obtain ⟨q, hq, hqe⟩ : (t j : UnitAddCircle) ∈ {p | ∃ q ∈ Q, cutPoint q = p} :=
        hQ ▸ mem_range_self j
      exact (hcS S hS).1 J hJ q hq (hqe ▸ hm)
    rw [arc_toSet_eq] at hi
    obtain ⟨m, hm⟩ := exists_shift_subset (by linarith [J.length_pos])
      ((nextCut_le hI i).trans (by linarith [ht.monotone (Fin.zero_le i)])) hi
    refine ⟨i, ?_⟩
    have hmem : ∀ z ∈ ({J.start, J.finish} : Finset UnitAddCircle), z ∈ E := fun z hz ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨S, Finsupp.mem_support_iff.2 hS, Finset.mem_biUnion.2 ⟨J, hJ, hz⟩⟩)
    have h1 := hwin i _ (hm ⟨le_rfl, by linarith [J.length_pos]⟩)
      (by rw [coe_add_intCast, coe_arcStart]; exact hmem _ (by simp))
    have h2 := hwin i _ (hm ⟨by linarith [J.length_pos], le_rfl⟩)
      (by rw [coe_add_intCast, coe_arcStart_add_length]; exact hmem _ (by simp))
    rw [arc_toSet_eq]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y + m, ⟨by linarith [h1.1, hy.1], by linarith [h2.2, hy.2]⟩, coe_add_intCast y m⟩
  refine exists_boundary_eq_of_windows A (fun i J ↦ J.toSet ⊆ W i)
    (fun i ↦ mergeArc k (A i)) U (fun S ↦ cutFields k C S Q) ?_ ?_ ?_ ?_
    (List.finRange (n + 1)) c (fun S ↦ ?_) hd
    (fun S hS J hJ ↦ (hcover S hS J hJ).imp fun i hi ↦ ⟨List.mem_finRange i, hi⟩) ?_
  · intro i S hA hJ x hx
    by_cases hne : x = 0
    · rw [hne]
      exact zero_mem _
    obtain ⟨hcov, hlam, hSQ, harc, hq, ho⟩ := hU S x hx hne
    have harc' := (mem_arcFields k hlam).1 harc
    refine hinsert i S x hcov hlam hSQ harc'.1 hq ho fun J hJt ↦ ?_
    obtain ⟨K, hK, hKi⟩ := hJ
    rcases Finset.mem_insert.1 hJt.1 with rfl | hJS
    · exact absurd (hJt.2 K (Finset.mem_insert_of_mem hK) (hKi.trans (hWA i)))
        fun he ↦ hA (he ▸ hK)
    · exact harc'.2 J ⟨hJS, fun L hL ↦ hJt.2 L (Finset.mem_insert_of_mem hL)⟩
  · intro i S hA hnone x hx
    by_cases hne : x = 0
    · simp [hne]
    obtain ⟨hcov, hlam, hSQ, harc, hq, ho⟩ := hU S x hx hne
    have harc' := (mem_arcFields k hlam).1 harc
    refine hinsert i S _ hcov hlam hSQ (sub_mem harc'.1 ?_) (sub_mem hq ?_) (sub_mem ho ?_)
      fun J hJt ↦ ?_
    · rw [hmerge]
      refine mergeMap_mem_avoidFields k (fun y hy ↦ ?_) harc'.1
      rintro ⟨J, hJ, hp⟩
      have hyJ : (y : UnitAddCircle) ∈ J.toSet := by
        rcases hp with hp | hp
        · rw [hp]
          exact Circle.Arc.mem_toSet.2 (by simp [J.length_pos.le])
        · rw [hp]
          exact Circle.Arc.mem_toSet.2 J.offset_finish.le
      exact Set.disjoint_left.1 (hsep hcov J hJ (hnone J hJ)) hyJ (hWA i ⟨y, hy, rfl⟩)
    · rw [hmerge]
      refine mergeMap_mem_avoidFields k (fun y hy ↦ ?_) hq
      rintro ⟨q, hq', he⟩
      exact hAQ i q hq' (he ▸ hWA i ⟨y, hy, rfl⟩)
    · rw [hmerge]
      exact mergeMap_mem_avoidFields k (hWO i) ho
    · rcases Finset.mem_insert.1 hJt.1 with rfl | hJS
      · rw [map_sub, mergeArc_mergeArc k subset_rfl
          (avoidFields_antitone k (by rintro p (hp | hp) <;> exact hendsO i hp) ho), sub_self]
      · have htw : IsTwigIn S J := ⟨hJS, fun L hL ↦ hJt.2 L (Finset.mem_insert_of_mem hL)⟩
        rw [map_sub, harc'.2 J htw, hcomm i S x hcov hlam harc ho hnone J htw, sub_zero]
  · intro i S hnone x hx
    by_cases hne : x = 0
    · simp [hne]
    obtain ⟨hcov, hlam, hSQ, harc, hq, ho⟩ := hU S x hx hne
    have harc' := (mem_arcFields k hlam).1 harc
    have hm := hmerge i
    simp only [U, cutFields, if_pos hcov, if_pos hSQ, Submodule.mem_inf, mem_arcFields k hlam]
    refine ⟨⟨⟨?_, hcomm i S x hcov hlam harc ho hnone⟩, ?_⟩, ?_⟩
    · rw [hm]
      refine mergeMap_mem_avoidFields k (fun y hy ↦ ?_) harc'.1
      rintro ⟨J, hJ, hp⟩
      have hyJ : (y : UnitAddCircle) ∈ J.toSet := by
        rcases hp with hp | hp
        · rw [hp]
          exact Circle.Arc.mem_toSet.2 (by simp [J.length_pos.le])
        · rw [hp]
          exact Circle.Arc.mem_toSet.2 J.offset_finish.le
      exact Set.disjoint_left.1 (hsep hcov J hJ (hnone J hJ)) hyJ (hWA i ⟨y, hy, rfl⟩)
    · rw [hm]
      refine mergeMap_mem_avoidFields k (fun y hy ↦ ?_) hq
      rintro ⟨q, hq', he⟩
      exact hAQ i q hq' (he ▸ hWA i ⟨y, hy, rfl⟩)
    · rw [hm]
      exact mergeMap_mem_avoidFields k (hWO i) ho
  · intro i S K hK hKi hone x hx
    by_cases hne : x = 0
    · simp [hne]
    obtain ⟨hcov, hlam, hSQ, harc, hq, ho⟩ := hU S x hx hne
    have harc' := (mem_arcFields k hlam).1 harc
    have htw : IsTwigIn S K := ⟨hK, fun L hL hLK ↦ by
      by_contra hne'
      exact hone L hL hne' (hLK.trans hKi)⟩
    rw [← mergeArc_mergeArc k (hKi.trans (hWA i)) (avoidFields_antitone k (by
      rintro p (hp | hp)
      exacts [Or.inl ⟨K, hK, hp⟩, Or.inr (hendsO i hp)]) (mem_avoidFields_union k harc'.1 ho)),
      harc'.2 K htw, map_zero]
  · by_cases hS : c S = 0
    · rw [hS]
      exact zero_mem _
    simp only [U, if_pos (hcover S hS)]
    exact ⟨hc S, hcO S⟩
  · simp only [hmerge]
    exact h0 ε hε hmargin (hcO ∅)

end Column

end BlobComplex
