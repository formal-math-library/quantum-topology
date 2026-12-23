/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Circles
import Canon.Lemmas.CircleCore.Geometry.Graphs
import Canon.Lemmas.CircleCore.Geometry.Sites

/-!
# Planar surfaces in several colours

A planar surface with levels may consist of surfaces in several colours over disjoint parts of the
plane. Together with lines between these parts it is a tuple of framed bordisms.

## Main definitions

* `AdditionalLemmas.CircleCore.Colouring Z m`: the surface `Z` in `m` colours.
* `AdditionalLemmas.CircleCore.Colouring.site`: the pits with the colours, and lines between them.
* `AdditionalLemmas.CircleCore.Colouring.family`: the tuple of framed bordisms, for any lines.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l m m' : ℕ} {Z : Stack b}

/-- **A planar surface in `m` colours**: over disjoint parts of the plane it is given by the
surfaces of the colours, and elsewhere it is above its levels. -/
structure Colouring (Z : Stack b) (m : ℕ) where
  /-- The surface of a colour. -/
  stack : Fin m → Stack b
  /-- The part of the plane where it lies. -/
  part : Fin m → Set (ℝ × ℝ)
  c_eq : ∀ β, (stack β).c = Z.c
  agree : ∀ β, Agree (part β) (stack β).M (Z.c 0) (Z.c (Fin.last b) + 1) Z.M
  isInside : ∀ β, (stack β).IsInside (part β)
  disjoint : Pairwise fun β β' => Disjoint (part β) (part β')
  isCompact : ∀ β, IsCompact (part β)
  subset : ∀ β, part β ⊆ plate
  isInside_iUnion : Z.IsInside (⋃ β, part β)

theorem Stack.c_lt (Z : Stack b) : Z.c 0 < Z.c (Fin.last b) + 1 :=
  (Z.mono (Fin.zero_le _)).trans_lt (lt_add_one _)

theorem Stack.exists_fderiv_ne_zero (Z : Stack b) {q : ℝ × ℝ}
    (hq : Z.M q = Z.c 0 ∨ Z.M q = Z.c (Fin.last b) + 1) : ∃ v, fderiv ℝ Z.M q v ≠ 0 := by
  obtain h | h := hq
  · exact Z.regular 0 q (by rw [h]; exact ⟨le_rfl, (lt_add_one _).le⟩)
  · exact Z.regular (Fin.last b) q (by rw [h]; exact ⟨(lt_add_one _).le, le_rfl⟩)

/-- Where the union of some surfaces is low, one of them is low. -/
theorem Stack.exists_le_of_graph (hZ : Z.IsInside plate) {H : Fin m → Stack b}
    (hc : ∀ β, (H β).c = Z.c) (h : ∀ q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
      (Z.M q = t ↔ ∃ β, (H β).M q = t)) {q : ℝ × ℝ} (hq : Z.M q ≤ Z.c (Fin.last b) + 1) :
    ∃ β, (H β).M q ≤ Z.c (Fin.last b) + 1 := by
  set A := Z.c 0
  set B := Z.c (Fin.last b) + 1
  have hAB : A < B := Z.c_lt
  have hM := Z.contDiff.continuous
  have hH (β) := (H β).contDiff.continuous
  have h₁ {p : ℝ × ℝ} (hp : Z.M p = A ∨ Z.M p = B ∨ Z.M p ∈ Ioo A B) :
      ∃ β, (H β).M p = Z.M p := by
    have hcl : IsClosed {p | ∃ β, (H β).M p = Z.M p} := by
      rw [ofPred_exists]
      exact isClosed_iUnion_of_finite fun β => isClosed_eq (hH β) hM
    refine closure_minimal (fun p' hp' => (h p' _ hp').1 rfl) hcl
      (?_ : p ∈ closure (Z.M ⁻¹' Ioo A B))
    obtain hp | hp | hp := hp
    · exact mem_closure_preimage_Ioo hM hAB (by rw [hp]; exact ⟨le_rfl, hAB.le⟩)
        (Z.exists_fderiv_ne_zero (.inl hp))
    · exact mem_closure_preimage_Ioo hM hAB (by rw [hp]; exact ⟨hAB.le, le_rfl⟩)
        (Z.exists_fderiv_ne_zero (.inr hp))
    · exact subset_closure hp
  have h₂ {p : ℝ × ℝ} {β} (hp : (H β).M p = B) : Z.M p = B := by
    refine (closure_minimal (fun p' hp' => (h p' _ hp').2 ⟨β, rfl⟩) (isClosed_eq hM (hH β))
      (mem_closure_preimage_Ioo (hH β) hAB (by rw [hp]; exact ⟨hAB.le, le_rfl⟩)
        ((H β).exists_fderiv_ne_zero (.inr (hp.trans ?_))))).trans hp
    rw [hc]
  by_contra! H'
  let W : Set (ℝ × ℝ) := Z.M ⁻¹' Iic A ∩ ⋂ β, (H β).M ⁻¹' Ici B
  have hW : W = Z.M ⁻¹' Iio A ∩ ⋂ β, (H β).M ⁻¹' Ioi B := by
    refine Subset.antisymm ?_ (inter_subset_inter (preimage_mono Iio_subset_Iic_self)
      (iInter_mono fun β => preimage_mono Ioi_subset_Ici_self))
    rintro p ⟨hp₁, hp₂⟩
    have hp₁ : Z.M p ≤ A := hp₁
    have hp₂ (β) : B ≤ (H β).M p := mem_iInter.1 hp₂ β
    have hp₃ : Z.M p < A := lt_of_le_of_ne hp₁ fun e => by
      obtain ⟨β, hβ⟩ := h₁ (.inl e)
      linarith [hp₂ β]
    exact ⟨hp₃, mem_iInter.2 fun β => lt_of_le_of_ne (hp₂ β) fun e => by linarith [h₂ e.symm]⟩
  have hcl : IsClopen W := ⟨(isClosed_Iic.preimage hM).inter
    (isClosed_iInter fun β => isClosed_Ici.preimage (hH β)), hW ▸ (isOpen_Iio.preimage hM).inter
      (isOpen_iInter_of_finite fun β => isOpen_Ioi.preimage (hH β))⟩
  have hqW : q ∈ W := by
    refine ⟨show Z.M q ≤ A from le_of_not_gt fun hA => ?_, mem_iInter.2 fun β => (H' β).le⟩
    obtain ⟨β, hβ⟩ := h₁ (hq.eq_or_lt.elim (fun e => .inr (.inl e)) fun hB => .inr (.inr ⟨hA, hB⟩))
    exact (H' β).not_ge (hβ.trans_le hq)
  obtain e | e := isClopen_iff.1 hcl
  · exact (e ▸ hqW : q ∈ (∅ : Set (ℝ × ℝ)))
  · refine noncompact_univ (ℝ × ℝ) ((eq_univ_of_forall fun p => interior_subset (hZ p ?_)) ▸
      isCompact_plate)
    have hp : Z.M p ≤ A := (e ▸ mem_univ p : p ∈ W).1
    exact hp.trans hAB.le

/-- **Colours of a surface from its graph**: if between the levels the graph of `Z` consists of
those of some surfaces that lie in disjoint parts of the plane, then these are its colours. -/
def Colouring.ofGraph (hZ : Z.IsInside plate) (H : Fin m → Stack b) (P : Fin m → Set (ℝ × ℝ))
    (hc : ∀ β, (H β).c = Z.c) (hH : ∀ β, (H β).IsInside (P β))
    (hd : Pairwise fun β β' => Disjoint (P β) (P β')) (hP : ∀ β, IsCompact (P β))
    (hP' : ∀ β, P β ⊆ plate) (h : ∀ q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
      (Z.M q = t ↔ ∃ β, (H β).M q = t)) : Colouring Z m :=
  have hH' (β q) (hq : (H β).M q ≤ Z.c (Fin.last b) + 1) : q ∈ interior (P β) :=
    hH β q (by rwa [hc])
  have key {q : ℝ × ℝ} {β β'} (hq : q ∈ P β) (hq' : q ∈ P β') : β = β' := by
    by_contra hβ
    exact disjoint_left.1 (hd hβ) hq hq'
  { stack := H
    part := P
    c_eq := hc
    agree := fun β => agree_of_graph (hP β) (H β).contDiff Z.contDiff Z.c_lt (fun q _ => hH' β q)
      (fun q hq hq' => by
        obtain ⟨β', h'⟩ := Z.exists_le_of_graph hZ hc h hq'
        obtain rfl := key hq (interior_subset (hH' _ _ h'))
        exact hH' _ _ h')
      (fun q hq => (H β).exists_fderiv_ne_zero (by rwa [hc]))
      (fun q hq => Z.exists_fderiv_ne_zero hq) fun q hq t ht =>
        ⟨fun e => (h q t ht).2 ⟨β, e⟩, fun e => by
        obtain ⟨β', h'⟩ := (h q t ht).1 e
        obtain rfl := key hq (interior_subset (hH' _ _ (h'.trans_le ht.2.le)))
        exact h'⟩
    isInside := hH
    disjoint := hd
    isCompact := hP
    subset := hP'
    isInside_iUnion := fun q hq => by
      obtain ⟨β, h'⟩ := Z.exists_le_of_graph hZ hc h hq
      exact interior_mono (subset_iUnion P β) (hH' _ _ h') }

/-- Cuts at the levels of a surface, along lines that do not meet the part `P` of the plane. -/
structure Stack.IsCutAt (Z : Stack b) (P : Set (ℝ × ℝ)) (J : ∀ i, IntSimplex (steps a b i) l) :
    Prop where
  levels : ∀ i : Fin 2, J i.succ = levelCuts Z.c Z.mono l i.succ
  line : ∀ (j : Fin (a + 1)) s, ∀ q ∈ P, q.2 ∉ Icc ((J 0).a j s) ((J 0).b j s)

theorem Stack.IsCutAt.level {Z : Stack b} {P : Set (ℝ × ℝ)} {J : ∀ i, IntSimplex (steps a b i) l}
    (hJ : Z.IsCutAt P J) (j : Fin (b + 1)) (s) : (J 1).a j s = Z.c j ∧ (J 1).b j s = Z.c j + 1 := by
  have h : J 1 = levelCuts Z.c Z.mono l 1 := hJ.levels 0
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The levels and lines of the bounding circle. -/
theorem Stack.isCutAt_levelCuts (Z : Stack b) {P : Set (ℝ × ℝ)} (hP : P ⊆ plate) :
    Z.IsCutAt (a := 1) P (levelCuts Z.c Z.mono l) where
  levels _ := rfl
  line j s q hq h := by
    have h' := mem_Ioo_of_mem_plate (hP hq)
    fin_cases j
    · exact h'.1.not_ge h.2
    · exact h'.2.not_ge h.1

namespace Colouring

variable (Y : Colouring Z m)

/-- Between the levels the surfaces of the colours form the whole surface. -/
theorem eq_iff {β : Fin m} {q : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (Z.c 0) (Z.c (Fin.last b) + 1)) :
    (Y.stack β).M q = t ↔ q ∈ Y.part β ∧ Z.M q = t := by
  by_cases hq : q ∈ Y.part β
  · exact ((Y.agree β).eq_iff hq ht).symm.trans (and_iff_right hq).symm
  · refine iff_of_false (fun e => hq (interior_subset (Y.isInside β q ?_))) fun e => hq e.1
    rw [Y.c_eq, e]
    exact ht.2

/-- The parts of the plane that a sheet over the surface may have to pass in its last step: they
contain the colours. -/
abbrev Ground : Type :=
  Icc (⋃ β, Y.part β) plate

/-- The whole plate. -/
abbrev wholePlate : Y.Ground :=
  ⟨plate, iUnion_subset Y.subset, subset_rfl⟩

/-- The parts of the plane with the colours as pits: the line `j` runs before the colour `β` if
`s β j = 0`, and after it if `s β j = 1`. -/
def site (s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)) (P : Y.Ground := Y.wholePlate) : Site a :=
  .ofSides Y.part (fun β => (s β).toOrderHom) Y.isCompact P

variable {Y} {J : ∀ i, IntSimplex (steps a b i) l}

theorem level_mem (hJ : Z.IsCutAt (⋃ β, Y.part β) J) {s : ExtSimplex l} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily J) : t 1 ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1) :=
  ⟨(hJ.level 0 s).1.symm.trans_lt (ht 1).1, (ht 1).2.trans_eq (hJ.level (Fin.last b) s).2⟩

variable (Y) in
/-- **The surfaces of the colours as framed bordisms**, for any lines. -/
def family (hJ : Z.IsCutAt (⋃ β, Y.part β) J) : PlanarFamily m (steps a b) l where
  I := J
  h β y := (Y.stack β).M y.2
  contDiff β := (Y.stack β).contDiff.comp contDiff_snd
  bounded := ⟨1 / 4, fun β s x t ht hx => abs_le_of_mem_plate (q := (x, t 0))
    (Y.subset β ((Y.eq_iff (Ioo_subset_Icc_self (level_mem hJ ht))).1 hx).1)⟩
  disjoint β β' s x t ht hx hx' := by
    by_contra h
    have h' := Ioo_subset_Icc_self (level_mem hJ ht)
    exact disjoint_left.1 (Y.disjoint h) ((Y.eq_iff h').1 hx).1 ((Y.eq_iff h').1 hx').1
  cut_zero β j s x t ht hx hj := by
    have h := ((Y.eq_iff (Ioo_subset_Icc_self (level_mem hJ ht))).1 hx).1
    exact absurd hj (hJ.line j s (x, t 0) (mem_iUnion.2 ⟨β, h⟩))
  cut_one β j s x t ht hx hj := by
    rw [(hJ.level j s).1, (hJ.level j s).2, ← Y.c_eq β] at hj
    exact (Y.stack β).regular j (x, t 0) (hx.symm ▸ hj)

/-- **Other colours**: the surfaces of a new colour are unions of old ones. -/
theorem toTuple_gamma {Z' : Stack b} {Y' : Colouring Z' m'} (hJ : Z.IsCutAt (⋃ β, Y.part β) J)
    (hJ' : Z'.IsCutAt (⋃ β, Y'.part β) J) (f : Fin (m + 1) → Fin (m' + 1))
    (h : ∀ j q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
      ((Y'.stack j).M q = t ↔ ∃ β, f β.succ = j.succ ∧ (Y.stack β).M q = t)) :
    (Y.family hJ).toTuple.gamma f = (Y'.family hJ').toTuple := by
  refine PlanarFamily.toTuple_gamma _ f _ rfl fun j => Set.ext fun x => ?_
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨β, hβ, e⟩ := (h j _ _ (level_mem hJ hb)).1 hx
    exact ⟨β, hβ, e, hb⟩
  · rintro ⟨β, hβ, hx, hb⟩
    exact ⟨(h j _ _ (level_mem hJ hb)).2 ⟨β, hβ, hx⟩, hb⟩

end Colouring

end AdditionalLemmas.CircleCore

end
