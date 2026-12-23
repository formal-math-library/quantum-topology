import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Node
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Twist
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Rotation
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.States

/-!
# A longest positive list of classes

Among the frames of all charts of a good function take a list of classes of largest length that is
positive on the support. Then no rotated class is positive on its face, so the other classes are
not positive there and vanish at a common exponent of it. Where they all vanish, the entries at
the children of a node outside the list and the classes of these children are zero.

## Main definitions

* `IsState`: a frame of a chart with a positive list of its classes.
* `IsMaximal`: no state has a longer list.

## Main results

* `exists_maximal_state`: a longest list.
* `exists_zero_weight`: one weight for the exponents at which the other classes vanish.
* `IsState.exists_zero`: the common zero of the other classes.
* `IsState.node_entries`: the entries at the children of the other nodes.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  (f : FractionRing (MvPolynomial E ℤ))

/-- A frame of the chart of `w` with a list of distinct classes that is positive on the
support. -/
structure IsState (w : List E) (L : List (E × E)) (T : List (Tree E)) (P : List (E → ℤ)) :
    Prop where
  /-- The frame. -/
  frame : IsFrame (flips Γ w) L T (DegConst Γ f w)
  /-- The members are classes. -/
  sub : ∀ x ∈ P, x ∈ classes L T
  /-- The members are distinct. -/
  nodup : P.Nodup
  /-- The list is positive. -/
  pos : ∀ Q : LPoly E, evalLP (aAtlas Γ w) Q = f → IsPositiveList Q.coeff.support P

/-- No state has a longer list. -/
def IsMaximal (P : List (E → ℤ)) : Prop :=
  ∀ w L T P', IsState Γ f w L T P' → P'.length ≤ P.length

variable {Γ f}

/-- **A longest positive list.** -/
theorem exists_maximal_state {w : List E} {L : List (E × E)} {T : List (Tree E)}
    (h : IsFrame (flips Γ w) L T (DegConst Γ f w)) :
    ∃ w' L' T' P, IsState Γ f w' L' T' P ∧ IsMaximal Γ f P := by
  classical
  let p : ℕ → Prop := fun n => ∃ w' L' T' P, IsState Γ f w' L' T' P ∧ P.length = n
  have hb : ∀ n, p n → n ≤ 3 * Fintype.card E := by
    rintro _ ⟨w', L', T', P, hP, rfl⟩
    exact ((hP.nodup.subperm fun x hx => hP.sub x hx).length_le).trans
      hP.frame.length_classes_le
  have h0 : p 0 := ⟨w, L, T, [], ⟨h, by simp, List.nodup_nil, fun _ _ => trivial⟩, rfl⟩
  obtain ⟨w', L', T', P, hP, hlen⟩ :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le (3 * Fintype.card E)) h0
  refine ⟨w', L', T', P, hP, fun w'' L'' T'' P' hP' => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (hb _ ⟨w'', L'', T'', P', hP', rfl⟩) ⟨w'', L'', T'', P', hP', rfl⟩

omit [DecidableEq E] in
/-- **One weight for the common zeros.** When no vector of a finite set is positive on the face of
a list and they vanish together at some exponent of it, a combination of the list with positive
coefficients and the sum of the set has this set of common zeros as its top face. -/
theorem exists_zero_weight (S : Finset (E → ℤ)) (P : List (E → ℤ)) (Z : Finset (E → ℤ))
    (hle : ∀ x ∈ Z, ∀ m ∈ face S P, pairing x m ≤ 0)
    (hne : ∃ m ∈ face S P, ∀ x ∈ Z, pairing x m = 0) :
    ∃ c : Fin P.length → ℤ, (∀ i, 0 < c i) ∧
      ∀ m, m ∈ top ((∑ i, c i • P.get i) + ∑ x ∈ Z, x) S ↔
        m ∈ face S P ∧ ∀ x ∈ Z, pairing x m = 0 := by
  classical
  obtain ⟨c, hc, -, hbound⟩ := exists_weight S P
  set z := ∑ x ∈ Z, x with hzdef
  obtain ⟨K₀, hK₀⟩ := hbound (∑ e, |z e|)
  have htop := hK₀ (max K₀ 1) (le_max_left _ _) z (fun e => Finset.single_le_sum
    (f := fun e => |z e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)) S subset_rfl
  refine ⟨fun i => max K₀ 1 * c i, fun i => mul_pos (by omega) (hc i), fun m => ?_⟩
  have hv : (∑ i, (max K₀ 1 * c i) • P.get i) = max K₀ 1 • ∑ i, c i • P.get i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  rw [hv, htop, mem_top]
  have hz : ∀ m, pairing z m = ∑ x ∈ Z, pairing x m := fun m => by
    simp only [hzdef, pairing, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  obtain ⟨m₀, hm₀, hzero⟩ := hne
  refine and_congr_right fun hm => ⟨fun h => ?_, fun h n hn => ?_⟩
  · have h1 := h m₀ hm₀
    rw [hz, hz, Finset.sum_eq_zero hzero] at h1
    exact (Finset.sum_eq_zero_iff_of_nonpos fun x hx => hle x hx m hm).1
      (le_antisymm (Finset.sum_nonpos fun x hx => hle x hx m hm) h1)
  · rw [hz, hz, Finset.sum_eq_zero h]
    exact Finset.sum_nonpos fun x hx => hle x hx n hn

/-- A combination has no shear where its vectors have none. -/
theorem shear_combination_eq_zero (Δ : TrivalentRibbonGraph E) {P : List (E → ℤ)}
    {Z : Finset (E → ℤ)} (c : Fin P.length → ℤ) {e : E} (hP : ∀ x ∈ P, shear Δ x e = 0)
    (hZ : ∀ x ∈ Z, shear Δ x e = 0) :
    shear Δ ((∑ i, c i • P.get i) + ∑ x ∈ Z, x) e = 0 := by
  have hz : ∀ m, pairing (∑ x ∈ Z, x) m = ∑ x ∈ Z, pairing x m := fun m => by
    simp only [pairing, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [← IXStates.pairing_shearVec, pairing_add_left, pairing_sum_smul, hz,
    Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun x hx => ?_, add_zero]
  · rw [IXStates.pairing_shearVec, hZ x hx]
  · rw [IXStates.pairing_shearVec, hP _ (P.get_mem i), mul_zero]

/-- The classes other than that of a band have no shear on it. -/
theorem IsFrame.shear_band_eq_zero {Δ : TrivalentRibbonGraph E} {L : List (E × E)}
    {T : List (Tree E)} {N : (E → ℤ) → Prop} (hF : IsFrame Δ L T N) {p : E × E} (hp : p ∈ L)
    {v : E → ℤ} (hv : v ∈ classes L T) (hne : v ≠ bandClass p.1 p.2) {e : E}
    (he : e = p.1 ∨ e = p.2) : shear Δ v e = 0 := by
  have hband : ∀ q ∈ L, q ≠ p → e ≠ q.1 ∧ e ≠ q.2 := fun q hq hqp => by
    constructor <;> intro h <;> apply hqp <;> refine hF.bands.eq_of_mem hq hp ?_ <;>
      rcases he with rfl | rfl <;> simp [h]
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨⟨q, s⟩, hs, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hh, hb, -⟩ := hF.part hs
    rw [shear_vec hh]
    cases s with
    | loop l => exact hb.elim
    | band a b h =>
      have hqp : ((b.1, a.1) : E × E) ≠ p := fun hqp => hne (by
        subst hqp
        exact add_comm _ _)
      obtain ⟨n0, n1⟩ := hband _ hb hqp
      simp [tie, n0, n1]
    | node x y tx ty =>
      obtain ⟨⟨hx, hy⟩, -⟩ := hb
      obtain ⟨x0, x1⟩ := hx p hp
      obtain ⟨y0, y1⟩ := hy p hp
      rcases he with rfl | rfl <;> simp [tie, Ne.symm x0, Ne.symm x1, Ne.symm y0, Ne.symm y1]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    obtain ⟨n0, n1⟩ := hband q hq fun hqp => hne (by rw [hqp])
    exact hF.shear_bandClass_eq hq n0 n1

namespace IsState

variable {w : List E} {L : List (E × E)} {T : List (Tree E)} {P : List (E → ℤ)} {Q : LPoly E}
  (hf : f ∈ goodLaurent (aAtlas Γ)) (hst : IsState Γ f w L T P) (hmax : IsMaximal Γ f P)
  (hQ : evalLP (aAtlas Γ w) Q = f)

include hst hmax hQ in
/-- A class outside a longest list is not positive on its face. -/
theorem outside_nonpos {x : E → ℤ} (hx : x ∈ classes L T) (hxP : x ∉ P) :
    ∀ m ∈ face Q.coeff.support P, pairing x m ≤ 0 := by
  intro m hm
  by_contra hpos
  have hs : IsState Γ f w L T (P ++ [x]) := by
    refine ⟨hst.frame, fun y hy => ?_, ?_, fun R hR => ?_⟩
    · rcases List.mem_append.1 hy with h | h
      exacts [hst.sub y h, (List.mem_singleton.1 h).symm ▸ hx]
    · exact List.nodup_append.2 ⟨hst.nodup, List.nodup_singleton x, fun a ha b hb e =>
        hxP (List.mem_singleton.1 hb ▸ e ▸ ha)⟩
    · obtain rfl := evalLP_injective (algebraicIndependent_aAtlas Γ w) (hR.trans hQ.symm)
      exact (isPositiveList_concat _ _ _).2 ⟨hst.pos R hR, m, hm, not_le.1 hpos⟩
  have := hmax _ _ _ _ hs
  simp at this

include hf hst hmax hQ in
/-- A rotated class is not positive on the face of a longest list. -/
theorem rotate_nonpos {d r : E → ℤ} (hd : d ∉ P) (hr : r ∉ P)
    (hrot : CanRotate (flips Γ w) L T (DegConst Γ f w) d r) :
    ∀ m ∈ face Q.coeff.support P, pairing r m ≤ 0 := by
  intro m hm
  by_contra hpos
  obtain ⟨u, L', T', hfr, hlin, hcl⟩ := hrot
  have hmem : ∀ x ∈ P ++ [r], x = r ∨ (x ∈ classes L T ∧ x ≠ d) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inr ⟨hst.sub x hx, fun e => hd (e ▸ hx)⟩
    · exact Or.inl (List.mem_singleton.1 hx)
  have hs : IsState Γ f (w ++ u) L' T' ((P ++ [r]).map fun y => tropAChart (flips Γ w) y u) := by
    refine ⟨?_, fun x hx => ?_, ?_, fun R hR => ?_⟩
    · rw [flips_append]
      exact hfr _ fun h hh => hh.chart hf
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hcl y (hmem y hy)
    · exact List.Nodup.map (tropAChart_injective u) (List.nodup_append.2 ⟨hst.nodup,
        List.nodup_singleton r, fun a ha b hb e => hr (List.mem_singleton.1 hb ▸ e ▸ ha)⟩)
    · exact ((isPositiveList_concat _ _ _).2 ⟨hst.pos Q hQ, m, hm, not_le.1 hpos⟩).chart hf hQ hR
        (hlin _ hmem)
  have := hmax _ _ _ _ hs
  simp at this

include hst hQ in
/-- A member of the list, or a vector that vanishes there, takes one value, not below zero, on a
part of the face. -/
theorem exists_value {x : E → ℤ} {G : (E → ℤ) → Prop}
    (hG : ∀ m, G m → m ∈ face Q.coeff.support P) (h : x ∈ P ∨ ∀ m, G m → pairing x m = 0) :
    ∃ c, 0 ≤ c ∧ ∀ m, G m → pairing x m = c := by
  rcases h with hP | h
  · by_cases hne : ∃ m, G m
    · obtain ⟨m₀, hm₀⟩ := hne
      exact ⟨_, (pos_of_isPositiveList (hst.pos Q hQ) _ hP m₀ (hG m₀ hm₀)).le, fun m hm =>
        pairing_eq_of_mem_face _ _ hP m (hG m hm) m₀ (hG m₀ hm₀)⟩
    · exact ⟨0, le_rfl, fun m hm => absurd ⟨m, hm⟩ hne⟩
  · exact ⟨0, le_rfl, h⟩

include hst hQ in
/-- The vector above a part takes one value, not below zero, on a part of the face where it
vanishes when it is a class outside the list. -/
theorem exists_parent_value {s : Branch E} {p : E → ℤ} (hp : IsParent T s p)
    {G : (E → ℤ) → Prop} (hG : ∀ m, G m → m ∈ face Q.coeff.support P)
    (hzero : p ∈ classes L T → p ∉ P → ∀ m, G m → pairing p m = 0) :
    ∃ c, 0 ≤ c ∧ ∀ m, G m → pairing p m = c := by
  rcases hp with ⟨q, x, y, tx, ty, hs, -, rfl⟩ | ⟨c, hc, -, rfl⟩
  · exact exists_value hst hQ hG (or_iff_not_imp_left.2
      (hzero (List.mem_append_left _ (List.mem_map.2 ⟨_, hs, rfl⟩))))
  · obtain ⟨-, t, ht, hconst⟩ := (hst.frame.tree c hc).2.2.2.2.2
    exact ⟨t, ht, fun m hm => hconst Q hQ m (face_subset _ P (hG m hm))⟩

include hf hst hmax hQ in
/-- The largest value of a band outside a longest list is not below zero on the common zeros of
other classes outside it. -/
theorem exists_band_nonneg {p : E × E} (hp : p ∈ L) (hpP : bandClass p.1 p.2 ∉ P)
    {Z : Finset (E → ℤ)} (hZ : ∀ x ∈ Z, x ∈ classes L T ∧ x ∉ P)
    (hpZ : bandClass p.1 p.2 ∉ Z)
    (hne : ∃ m ∈ face Q.coeff.support P, ∀ x ∈ Z, pairing x m = 0) :
    ∃ m ∈ face Q.coeff.support P,
      (∀ x ∈ Z, pairing x m = 0) ∧ 0 ≤ pairing (bandClass p.1 p.2) m := by
  obtain ⟨c, -, htop⟩ := exists_zero_weight _ P Z
    (fun x hx => outside_nonpos hst hmax hQ (hZ x hx).1 (hZ x hx).2) hne
  set v := (∑ i, c i • P.get i) + ∑ x ∈ Z, x
  obtain ⟨m₀, hm₀, hzero⟩ := hne
  obtain ⟨hm₀S, hm₀max⟩ := mem_top.1 ((htop m₀).2 ⟨hm₀, hzero⟩)
  have hv : ∀ e, (e = p.1 ∨ e = p.2) → shear (flips Γ w) v e = 0 := fun e he =>
    shear_combination_eq_zero _ c
      (fun x hx => hst.frame.shear_band_eq_zero hp (hst.sub x hx) (fun h => hpP (h ▸ hx)) he)
      fun x hx => hst.frame.shear_band_eq_zero hp (hZ x hx).1 (fun h => hpZ (h ▸ hx)) he
  obtain ⟨m, hm, hmt, hpos⟩ := (hst.frame.bands.2 p hp).exists_nonneg hf (hv _ (Or.inl rfl))
    (hv _ (Or.inr rfl)) hQ (⟨hm₀max, m₀, hm₀S, rfl⟩ : IsTopWeight v Q (pairing v m₀))
  obtain ⟨hmF, hm0⟩ := (htop m).1 (mem_top.2 ⟨hm, fun n hn => hmt ▸ hm₀max n hn⟩)
  exact ⟨m, hmF, hm0, hpos⟩

variable (hrot : HasRotations E)

include hf hst hmax hQ hrot in
/-- The two rotations of a node outside a longest list are not positive on its face. -/
theorem rotations_nonpos {q a b : E × Bool} {A B : Branch E}
    (hs : (q, Branch.node a b A B) ∈ parts T) (hd : (Branch.node a b A B).vec ∉ P) {p : E → ℤ}
    (hp : IsParent T (Branch.node a b A B) p) :
    ∀ m ∈ face Q.coeff.support P,
      pairing ((2 : ℤ) • Pi.single a.1 1 + A.vec + p - (Branch.node a b A B).vec) m ≤ 0 ∧
      pairing ((2 : ℤ) • Pi.single b.1 1 + B.vec + p - (Branch.node a b A B).vec) m ≤ 0 := by
  obtain ⟨hr, hs'⟩ := hrot _ _ _ _ hst.frame a b A B p hp
  obtain ⟨hA, hB⟩ := hst.frame.children_mem_parts hs
  have hshear := hst.frame.shear_node hs
  have self : ∀ k, ¬ (flips Γ w).IsLoop k → shear (flips Γ w) (Pi.single k 1) k = 0 :=
    fun k hk => by
      rw [shear_eq_pairing, pairing_comm, pairing_single, pairing_comm, pairing_single,
        afterEnds_self _ k hk, beforeEnds_self _ k hk]
      ring
  have hout : ∀ {k : E} {C : Branch E}, (k = a.1 ∨ k = b.1) → ¬ (flips Γ w).IsLoop k →
      (∃ q', (q', C) ∈ parts T) → C ≠ Branch.node a b A B →
      (2 : ℤ) • Pi.single k 1 + C.vec + p - (Branch.node a b A B).vec ∉ P := by
    rintro k C hk hloop ⟨q', hC⟩ hne hmem
    set r := (2 : ℤ) • Pi.single k 1 + C.vec + p - (Branch.node a b A B).vec with hrdef
    have h0 := hst.frame.shear_eq_zero hs hk (hst.sub r hmem) fun e => hd (e ▸ hmem)
    rw [hrdef, shear_sub, shear_add, shear_add, shear_smul] at h0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, self k hloop,
      hst.frame.shear_part_eq_zero hs hC hne hk,
      hst.frame.shear_parent hs (fun _ h => h.1) hp hk] at h0
    rcases hk with rfl | rfl
    · rw [hshear.1] at h0
      simp at h0
    · rw [hshear.2] at h0
      simp at h0
  intro m hm
  exact ⟨rotate_nonpos hf hst hmax hQ hd (hout (Or.inl rfl) (hst.frame.not_isLoop_fst hs)
      ⟨_, hA⟩ (Branch.ne_node_left _ _ _ _)) hr m hm,
    rotate_nonpos hf hst hmax hQ hd (hout (Or.inr rfl) (hst.frame.not_isLoop_snd hs)
      ⟨_, hB⟩ (Branch.ne_node_right _ _ _ _)) hs' m hm⟩

omit [Fintype E] in
/-- The two rotated vectors add up to twice the parent minus the node. -/
theorem rotations_add (a b : E × Bool) (A B : Branch E) (p : E → ℤ) :
    ((2 : ℤ) • Pi.single a.1 1 + A.vec + p - (Branch.node a b A B).vec) +
      ((2 : ℤ) • Pi.single b.1 1 + B.vec + p - (Branch.node a b A B).vec) =
      2 • p - (Branch.node a b A B).vec := by
  simp only [Branch.vec]
  module

include hf hst hmax hQ hrot in
/-- **The common zero of the classes outside a longest list.** -/
theorem exists_zero (hne : f ≠ 0) :
    ∃ m ∈ face Q.coeff.support P, ∀ x ∈ classes L T, x ∉ P → pairing x m = 0 := by
  classical
  have hS : Q.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    obtain rfl : Q = 0 := AddMonoidAlgebra.ext (by simp [h])
    exact hne (hQ ▸ evalLP_zero _)
  obtain ⟨m₁, hm₁⟩ := face_nonempty hS P
  set O := (classes L T).toFinset.filter (· ∉ P)
  have memO : ∀ {x}, x ∈ O ↔ x ∈ classes L T ∧ x ∉ P := by simp [O]
  obtain ⟨Z, hZ, hmaxZ⟩ := (O.powerset.filter fun Z =>
    ∃ m ∈ face Q.coeff.support P, ∀ x ∈ Z, pairing x m = 0).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset O, m₁, hm₁, by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hZ
  obtain ⟨hZO, m₀, hm₀, hzero⟩ := hZ
  set G : (E → ℤ) → Prop := fun m => m ∈ face Q.coeff.support P ∧ ∀ x ∈ Z, pairing x m = 0
  have hle : ∀ x ∈ O, ∀ m ∈ face Q.coeff.support P, pairing x m ≤ 0 := fun x hx =>
    outside_nonpos hst hmax hQ (memO.1 hx).1 (memO.1 hx).2
  have hneg : ∀ x ∈ O, x ∉ Z → ∀ m, G m → pairing x m < 0 := fun x hx hxZ m hm => by
    refine lt_of_le_of_ne (hle x hx m hm.1) fun h0 => ?_
    have := hmaxZ (insert x Z) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset hx hZO), m, hm.1, by simpa [h0] using hm.2⟩)
    rw [Finset.card_insert_of_notMem hxZ] at this
    omega
  have hband : ∀ p ∈ L, bandClass p.1 p.2 ∈ O → bandClass p.1 p.2 ∈ Z := by
    intro p hp hpO
    by_contra hpZ
    obtain ⟨m, hm, hm0, hpos⟩ := exists_band_nonneg hf hst hmax hQ hp (memO.1 hpO).2
      (fun x hx => memO.1 (hZO hx)) hpZ ⟨m₀, hm₀, hzero⟩
    have := hneg _ hpO hpZ m ⟨hm, hm0⟩
    omega
  have hG : ∀ m, G m → m ∈ face Q.coeff.support P := fun m hm => hm.1
  have key : ∀ (t : Branch E) (d : E × Bool) (p : E → ℤ), IsParent T t p → (d, t) ∈ parts T →
      (∃ c, 0 ≤ c ∧ ∀ m, G m → pairing p m = c) → ∀ z ∈ t.parts d, z.2.vec ∈ O → z.2.vec ∈ Z := by
    intro t
    induction t with
    | loop l => intro d p _ hd; exact ((hst.frame.part hd).2.1).elim
    | band a b h =>
      intro d p _ hd _ z hz hzO
      obtain rfl : z = (d, Branch.band a b h) := by simpa [Branch.parts] using hz
      have hvec : bandClass b.1 a.1 = (Branch.band a b h).vec := add_comm _ _
      exact hvec ▸ hband _ (hst.frame.part hd).2.1 (hvec ▸ hzO)
    | node a b A B ihA ihB =>
      intro d p hp hd ⟨c, hc0, hc⟩
      obtain ⟨hA, hB⟩ := hst.frame.children_mem_parts hd
      have hself : (Branch.node a b A B).vec ∈ O → (Branch.node a b A B).vec ∈ Z := by
        intro hO
        by_contra hZ'
        have h1 := rotations_nonpos hf hst hmax hQ hrot hd (memO.1 hO).2 hp m₀ hm₀
        have h2 := hneg _ hO hZ' m₀ ⟨hm₀, hzero⟩
        have h3 := congrArg (pairing · m₀) (rotations_add a b A B p)
        simp only [pairing_add_left, two_nsmul] at h3
        rw [pairing_comm (p + p - _) m₀, pairing_sub_right, pairing_add_right, pairing_comm m₀,
          hc m₀ ⟨hm₀, hzero⟩, pairing_comm m₀] at h3
        omega
      have hval := exists_value hst hQ hG (x := (Branch.node a b A B).vec)
        (or_iff_not_imp_left.2 fun hnP m hm => hm.2 _
          (hself (memO.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨_, hd, rfl⟩), hnP⟩)))
      intro z hz hzO
      rw [Branch.parts, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz | hz
      · exact hself hzO
      · exact ihA a _ (Or.inl ⟨d, a, b, A, B, hd, Or.inl rfl, rfl⟩) hA hval z hz hzO
      · exact ihB b _ (Or.inl ⟨d, a, b, A, B, hd, Or.inr rfl, rfl⟩) hB hval z hz hzO
  refine ⟨m₀, hm₀, fun x hx hxP => hzero x ?_⟩
  have hxO : x ∈ O := memO.2 ⟨hx, hxP⟩
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.1 hz
    obtain ⟨-, -, -, hbl, hbr, -, t, ht, hconst⟩ := hst.frame.tree c hc
    have hout : ∃ v, 0 ≤ v ∧ ∀ m, G m → pairing c.outer m = v :=
      ⟨t, ht, fun m hm => hconst Q hQ m (face_subset _ P hm.1)⟩
    rcases List.mem_append.1 hzc with hzc | hzc
    · exact key _ _ _ (Or.inr ⟨c, hc, Or.inl rfl, rfl⟩) (List.mem_flatMap.2 ⟨c, hc,
        List.mem_append_left _ (Branch.self_mem_parts hbl)⟩) hout z hzc hxO
    · exact key _ _ _ (Or.inr ⟨c, hc, Or.inr rfl, rfl⟩) (List.mem_flatMap.2 ⟨c, hc,
        List.mem_append_right _ (Branch.self_mem_parts hbr)⟩) hout z hzc hxO
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact hband p hp hxO

include hf hst hmax hQ hrot in
/-- **The entries at a node outside a longest list.** At an exponent of the face where the classes
outside the list vanish, the entries at the children of such a node and the classes of these
children are zero. -/
theorem node_entries {q a b : E × Bool} {A B : Branch E}
    (hs : (q, Branch.node a b A B) ∈ parts T) (hd : (Branch.node a b A B).vec ∉ P) {m : E → ℤ}
    (hm : m ∈ face Q.coeff.support P)
    (hzero : ∀ x ∈ classes L T, x ∉ P → pairing x m = 0) :
    m a.1 = 0 ∧ m b.1 = 0 ∧ pairing A.vec m = 0 ∧ pairing B.vec m = 0 := by
  classical
  set d := (Branch.node a b A B).vec with hddef
  have hdmem : d ∈ classes L T := List.mem_append_left _ (List.mem_map.2 ⟨_, hs, rfl⟩)
  set Z := (classes L T).toFinset.filter fun x => x ∉ P ∧ x ≠ d
  have memZ : ∀ {x}, x ∈ Z ↔ x ∈ classes L T ∧ x ∉ P ∧ x ≠ d := by simp [Z]
  obtain ⟨c, -, htop⟩ := exists_zero_weight Q.coeff.support P Z
    (fun x hx => outside_nonpos hst hmax hQ (memZ.1 hx).1 (memZ.1 hx).2.1)
    ⟨m, hm, fun x hx => hzero x (memZ.1 hx).1 (memZ.1 hx).2.1⟩
  set v := (∑ i, c i • P.get i) + ∑ x ∈ Z, x with hvdef
  set G : (E → ℤ) → Prop := fun n => n ∈ face Q.coeff.support P ∧ ∀ x ∈ Z, pairing x n = 0
  have hmG : G m := ⟨hm, fun x hx => hzero x (memZ.1 hx).1 (memZ.1 hx).2.1⟩
  obtain ⟨hmS, hmmax⟩ := mem_top.1 ((htop m).2 hmG)
  have hlayer : ∀ n ∈ Q.coeff.support, pairing v n = pairing v m → G n := fun n hn h =>
    (htop n).1 (mem_top.2 ⟨hn, fun k hk => h ▸ hmmax k hk⟩)
  have hG : ∀ n, G n → n ∈ face Q.coeff.support P := fun n hn => hn.1
  obtain ⟨p, hp⟩ := IsFrame.exists_isParent hs
  have hpne : p ∈ classes L T → p ∉ P → ∀ n, G n → pairing p n = 0 := fun h h' n hn => by
    refine hn.2 p (memZ.2 ⟨h, h', fun e => ?_⟩)
    have h0 := hst.frame.shear_parent hs (fun _ h => h.1) hp (Or.inl rfl)
    rw [e, hddef, (hst.frame.shear_node hs).1] at h0
    omega
  obtain ⟨Pv, hPv0, hPv⟩ := exists_parent_value hst hQ hp hG hpne
  have hrots := rotations_nonpos hf hst hmax hQ hrot hs hd hp
  have hflat : ∀ k, (k = a.1 ∨ k = b.1) → shear (flips Γ w) v k = 0 := fun k hk =>
    shear_combination_eq_zero _ c
      (fun x hx => hst.frame.shear_eq_zero hs hk (hst.sub x hx) fun e =>
        hd (by rw [hddef, ← e]; exact hx))
      fun x hx => hst.frame.shear_eq_zero hs hk (memZ.1 hx).1 (memZ.1 hx).2.2
  have hdle : ∀ n ∈ Q.coeff.support, pairing v n = pairing v m → pairing d n ≤ 0 := fun n hn h =>
    outside_nonpos hst hmax hQ hdmem hd n (hlayer n hn h).1
  have side : ∀ {k : E} {C : Branch E} {r s : E → ℤ}, (k = a.1 ∨ k = b.1) →
      ¬ (flips Γ w).IsLoop k → (∃ q', (q', C) ∈ parts T) → C ≠ Branch.node a b A B →
      r = 2 • Pi.single k 1 + C.vec + p - d → r + s = 2 • p - d →
      (∀ n ∈ face Q.coeff.support P, pairing r n ≤ 0 ∧ pairing s n ≤ 0) →
      Pv = 0 ∧ pairing C.vec m = 0 ∧ 0 ≤ m k := by
    rintro k C r s hk hloop ⟨q', hC⟩ hne hr hrs hle
    have hCd : C.vec ≠ d := hst.frame.vec_ne hs hC hne
    have hCmem : C.vec ∈ classes L T := List.mem_append_left _ (List.mem_map.2 ⟨_, hC, rfl⟩)
    obtain ⟨Bv, hBv0, hBv⟩ := exists_value hst hQ hG (x := C.vec)
      (or_iff_not_imp_left.2 fun h n hn => hn.2 _ (memZ.2 ⟨hCmem, h, hCd⟩))
    by_contra hcon
    obtain ⟨Q', hQ'⟩ := exists_evalLP_aAtlas Γ hf (w ++ [k])
    have hflip : evalLP (aFlip (flips Γ w) k (aAtlas Γ w)) Q' = evalLP (aAtlas Γ w) Q := by
      rw [hQ, ← hQ', show aAtlas Γ (w ++ [k]) = _ from aChart_concat Γ k coord w]
      rfl
    obtain ⟨n, hn, hnt, hpos⟩ := exists_pos_rotation (flips Γ w) (algebraicIndependent_aAtlas Γ w)
      (algebraicIndependent_aFlip_aAtlas Γ w k) hflip hloop (v := v) (d := d) (b := C.vec) (p := p)
      (r := r) (s := s) (t := pairing v m) (Bv := Bv) (Pv := Pv) (hflat k hk)
      (by rcases hk with rfl | rfl
          exacts [Or.inl (hst.frame.shear_node hs).1, Or.inr (hst.frame.shear_node hs).2])
      hr hrs ⟨m, hmS, rfl⟩ hdle (fun n hn h => hBv n (hlayer n hn h))
      (fun n hn h => hPv n (hlayer n hn h)) hBv0 hPv0 (by
        by_contra h
        simp only [not_or, not_lt, not_exists, not_and] at h
        exact hcon ⟨le_antisymm h.1 hPv0, (hBv m hmG).trans (le_antisymm h.2.1 hBv0),
          h.2.2 m hmS rfl⟩)
    obtain ⟨h1, h2⟩ := hle n (hlayer n hn hnt).1
    omega
  obtain ⟨hA, hB⟩ := hst.frame.children_mem_parts hs
  have hz : ∀ x : E → ℤ, (2 : ℤ) • x = 2 • x := fun x => two_zsmul x ▸ (two_nsmul x).symm
  have h1 := side (Or.inl rfl) (hst.frame.not_isLoop_fst hs) ⟨_, hA⟩ (Branch.ne_node_left a b A B)
    (r := (2 : ℤ) • Pi.single a.1 1 + A.vec + p - d) (by rw [hz]) (rotations_add a b A B p) hrots
  have h2 := side (Or.inr rfl) (hst.frame.not_isLoop_snd hs) ⟨_, hB⟩ (Branch.ne_node_right a b A B)
    (r := (2 : ℤ) • Pi.single b.1 1 + B.vec + p - d) (by rw [hz])
    ((add_comm _ _).trans (rotations_add a b A B p)) fun n hn => (hrots n hn).symm
  have hsum := hzero d hdmem hd
  rw [hddef, Branch.vec, pairing_add_left, pairing_add_left, h1.2.1, h2.2.1, pairing_comm,
    two_nsmul, pairing_add_right, pairing_add_right, pairing_single, pairing_single] at hsum
  refine ⟨?_, ?_, h1.2.1, h2.2.1⟩ <;> linarith [h1.2.2, h2.2.2]

end IsState

end ConjectureProofs.FGDuality.Cut
