/-
The two-ended part on one side of a face that meets a crossing twice.
-/
import Canon.Lemmas.ColoredJones.Tail.TwoEndedPart
import Canon.Lemmas.CombinatorialMap.Turning
import Canon.Lemmas.Diagram.NugatoryResolve
import Canon.Lemmas.Graph.TruncationPlanar

/-!
# The side of a nugatory crossing as a two-ended part

Let the face of the corner at the dart `(v, i)` meet `v` again at the opposite corner, let it be
the outer face of a turning `τ`, and let the arcs at `(v, i)` and `(v, i + 1)` be different.  Then
the crossings on the side of these two darts form a two-ended part with the far ends of the two
arcs as its ends, and its map is contractible: its faces are those of the split map, with the cut
in place of `v`.

## Main results

* `Diagram.PD.isTwoEnded_sideCrossings`: the side is a two-ended part;
* `Diagram.PD.contractible_sideCrossings`: its map is contractible, with the turn
  `3 + τ w - τ u` along the face at the cut, `u` and `w` being its two ends.
-/

open Equiv Finset ColoredJones.Tail CombinatorialMapB

namespace Diagram

namespace PD

variable {D : PD} {v : D.Crossing} {i : ZMod 4}

/-- **The side of a nugatory crossing is a two-ended part.** -/
theorem isTwoEnded_sideCrossings (hF : (D.rotPerm * D.edgePerm).SameCycle (v, i) (v, i + 2))
    (hk : D.edge (v, i) ≠ (v, i + 1)) :
    D.IsTwoEnded (D.sideCrossings v i) (D.edge (v, i + 1)) (D.edge (v, i)) := by
  obtain ⟨h₀, h₁⟩ := edge_mem_sideCrossings_of_ne hF hk
  have hne : ∀ {y : D.Dart} {k : ZMod 4}, y.1 ∈ D.sideCrossings v i → y ≠ D.edge (v, k) →
      D.edge y ≠ (v, k) := fun {y k} _ hy e => hy (by rw [← e, D.edge_edge])
  refine ⟨h₁, h₀, fun e => ?_, fun y hy hu hw => ?_⟩
  · exact (by decide : ∀ a : ZMod 4, a + 1 ≠ a) i (congrArg Prod.snd (D.edgePerm.injective e))
  · refine ⟨(edge_mem_sideCrossings hF ((splitRel_iff hF).2 (Or.inl hy))).resolve_right
      (not_or.2 ⟨hne hy hw, hne hy hu⟩), fun e => ?_, fun e => ?_⟩ <;>
      exact notMem_sideCrossings (congrArg Prod.fst (D.edgePerm.injective e) ▸ hy)

/-- The darts of the map of a side, as darts of the code: the two new darts are those at `v`. -/
def partDart (D : PD) (v : D.Crossing) (i : ZMod 4) : D.Dart ⊕ Bool → D.Dart :=
  Sum.elim id fun b => if b then (v, i) else (v, i + 1)

section Part

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ) (t : D.Dart → ℤ)
  (hF : (D.rotPerm * D.edgePerm).SameCycle (v, i) (v, i + 2))
  (hk : D.edge (v, i) ≠ (v, i + 1))

/-- The live darts of the map of a side. -/
theorem mem_live_side {g : D.Dart ⊕ Bool} :
    g ∈ (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live ↔
      ∀ y, g = Sum.inl y → y.1 ∈ D.sideCrossings v i := by
  have h := isTwoEnded_sideCrossings hF hk
  rw [ContractionState.mem_live]
  rcases g with y | b
  · constructor
    · intro hy z hz
      obtain rfl : y = z := Sum.inl_injective hz
      by_contra hyL
      refine hy ?_
      have e₁ : y ≠ D.edge (v, i + 1) := fun e => hyL (e ▸ h.mem_left)
      have e₂ : y ≠ D.edge (v, i) := fun e => hyL (e ▸ h.mem_right)
      show partFlipFun D _ _ _ (Sum.inl y) = Sum.inl y
      simp [partFlipFun, e₁, e₂, hyL]
    · exact fun hy => partFlip_inl_of_mem h η A φ N t (hy y rfl)
  · exact ⟨fun _ y hy => absurd hy Sum.inr_ne_inl, fun _ => by cases b <;> simp [partState,
      partFlipFun]⟩

/-- The boundary walks of the map of a side are those of the code split at `v`. -/
theorem partDart_facePerm {g : D.Dart ⊕ Bool}
    (hg : g ∈ (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live) :
    (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).facePerm g ∈
        (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live ∧
      partDart D v i ((partState (isTwoEnded_sideCrossings hF hk) η A φ N t).facePerm g) =
        (D.splitRot v i * D.edgePerm) (partDart D v i g) := by
  have h := isTwoEnded_sideCrossings hF hk
  rw [mem_live_side η A φ N t hF hk] at hg ⊢
  have hrot : ∀ d : D.Dart, d.1 ∈ D.sideCrossings v i →
      D.splitRot v i d = (d.1, d.2 + 1) := fun d hd => by
    have hd' : d.1 ≠ v := fun e => notMem_sideCrossings (e ▸ hd)
    exact splitRot_of_ne hd'
  have hu := h.mem_left
  have hw := h.mem_right
  rcases g with y | b
  · have hy := hg y rfl
    by_cases h₁ : y = D.edge (v, i + 1)
    · subst h₁
      simp [ContractionState.facePerm, partState, partFlipFun, partDart, edgePerm_apply,
        D.edge_edge, splitRot_add_one]
    by_cases h₂ : y = D.edge (v, i)
    · subst h₂
      simp [ContractionState.facePerm, partState, partFlipFun, partDart, edgePerm_apply,
        D.edge_edge, splitRot_self, h₁]
    obtain ⟨e₁, -, -⟩ := h.closed y hy h₁ h₂
    simp [ContractionState.facePerm, partState, partFlipFun, partRot, partDart, edgePerm_apply,
      h₁, h₂, hy, e₁, hrot _ e₁]
  · cases b <;>
      simp [ContractionState.facePerm, partState, partFlipFun, partRot, partDart, edgePerm_apply,
        hu, hw, hrot _ hu, hrot _ hw]

/-- The map of a side has different darts at different darts of the code. -/
theorem partDart_injOn :
    Set.InjOn (partDart D v i) (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live := by
  intro g hg g' hg' e
  rw [mem_coe, mem_live_side η A φ N t hF hk] at hg hg'
  have hv : ∀ y : D.Dart, y.1 ∈ D.sideCrossings v i → ∀ k, y ≠ (v, k) := fun y hy k q =>
    notMem_sideCrossings (congrArg Prod.fst q ▸ hy)
  rcases g with y | b <;> rcases g' with y' | b'
  · exact congrArg Sum.inl e
  · cases b' <;> exact absurd e (hv y (hg y rfl) _)
  · cases b <;> exact absurd e.symm (hv y' (hg' y' rfl) _)
  · have hi : ((v, i + 1) : D.Dart) ≠ (v, i) := fun q =>
      (by decide : ∀ a : ZMod 4, a + 1 ≠ a) i (congrArg Prod.snd q)
    cases b <;> cases b'
    exacts [rfl, absurd e hi, absurd e.symm hi, rfl]

/-- The map of a side reaches all darts on the side. -/
theorem image_partDart_live :
    (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live.image (partDart D v i) =
      pieceDarts (D.splitRot v i) D.edgePerm (v, i) := by
  ext d
  rw [mem_image, mem_pieceDarts]
  refine Iff.trans ?_ (splitRel_iff hF).symm
  constructor
  · rintro ⟨y | b, hy, rfl⟩
    · exact Or.inl ((mem_live_side η A φ N t hF hk).1 hy y rfl)
    · cases b
      exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)]
  · rintro (hd | rfl | rfl)
    · exact ⟨Sum.inl d, (mem_live_side η A φ N t hF hk).2 fun y e => Sum.inl_injective e ▸ hd, rfl⟩
    · exact ⟨Sum.inr true, (mem_live_side η A φ N t hF hk).2 fun y e => absurd e Sum.inr_ne_inl,
        rfl⟩
    · exact ⟨Sum.inr false, (mem_live_side η A φ N t hF hk).2 fun y e => absurd e Sum.inr_ne_inl,
        rfl⟩

/-- The cycles of the boundary walk of the map of a side, in the code split at `v`. -/
theorem sameCycle_partDart {g : D.Dart ⊕ Bool}
    (hg : g ∈ (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live) :
    (∀ g', (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).facePerm.SameCycle g g' →
      g' ∈ (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).live ∧
        (D.splitRot v i * D.edgePerm).SameCycle (partDart D v i g) (partDart D v i g')) ∧
    ∀ d, (D.splitRot v i * D.edgePerm).SameCycle (partDart D v i g) d →
      ∃ g', (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).facePerm.SameCycle g g' ∧
        partDart D v i g' = d := by
  set P := partState (isTwoEnded_sideCrossings hF hk) η A φ N t
  have key : ∀ n : ℕ, (P.facePerm ^ n) g ∈ P.live ∧
      ((D.splitRot v i * D.edgePerm) ^ n) (partDart D v i g) =
        partDart D v i ((P.facePerm ^ n) g) := by
    intro n
    induction n with
    | zero => exact ⟨hg, rfl⟩
    | succ n ih =>
      have hs := partDart_facePerm η A φ N t hF hk ih.1
      simp only [pow_succ', Perm.mul_apply]
      exact ⟨hs.1, by rw [hs.2, ← ih.2]; rfl⟩
  refine ⟨fun g' hg' => ?_, fun d hd => ?_⟩
  · obtain ⟨n, rfl⟩ := hg'.exists_nat_pow_eq
    refine ⟨(key n).1, ?_⟩
    rw [← (key n).2]
    exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  · obtain ⟨n, rfl⟩ := hd.exists_nat_pow_eq
    exact ⟨_, Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _), (key n).2.symm⟩

open Classical in
/-- The piece of `(v, i)` of the code split at `v` has two faces more than crossings. -/
theorem card_image_faces_side (hF : (D.rotPerm * D.edgePerm).SameCycle (v, i) (v, i + 2))
    (hk : D.edge (v, i) ≠ (v, i + 1)) :
    ((pieceDarts (D.splitRot v i) D.edgePerm (v, i)).image
        (Quotient.mk (Perm.SameCycle.setoid (D.splitRot v i * D.edgePerm)))).card =
      (D.sideCrossings v i).card + 2 ∧
    (pieceDarts (D.splitRot v i) D.edgePerm (v, i)).card = 4 * (D.sideCrossings v i).card + 2 := by
  set L := D.sideCrossings v i
  set S := pieceDarts (D.splitRot v i) D.edgePerm (v, i) with hS
  have hmem : ∀ d, d ∈ S ↔ d.1 ∈ L ∨ d = (v, i) ∨ d = (v, i + 1) := fun d => by
    rw [hS, mem_pieceDarts]
    exact splitRel_iff hF
  have hi : ((v, i) : D.Dart) ≠ (v, i + 1) := fun q =>
    (by decide : ∀ a : ZMod 4, a ≠ a + 1) i (congrArg Prod.snd q)
  have hcard : S.card = 4 * L.card + 2 := by
    rw [show S = L ×ˢ (univ : Finset (ZMod 4)) ∪ {(v, i), (v, i + 1)} by ext d; simp [hmem]; tauto,
      card_union_of_disjoint, card_product, card_univ, ZMod.card, card_pair hi, mul_comm]
    rw [disjoint_left]
    intro d hd hd'
    simp only [mem_product, mem_univ, and_true, mem_insert, mem_singleton] at hd hd'
    rcases hd' with rfl | rfl <;> exact notMem_sideCrossings hd
  have hgz : IsGenusZero (D.splitRot v i) D.edgePerm := by
    have e : D.splitRot v i = D.rotPerm * swap ((v, i + 3) : D.Dart) (v, i + 1) := by
      rw [Equiv.mul_swap_eq_swap_mul, splitRot]
      congr 2 <;> exact Prod.ext rfl
        (by first
          | exact (by decide : ∀ a : ZMod 4, a = a + 3 + 1) i
          | exact (by decide : ∀ a : ZMod 4, a + 2 = a + 1 + 1) i)
    have hF' : (D.rotPerm * D.edgePerm).SameCycle (D.edgePerm (v, i + 3))
        (D.edgePerm (v, i + 1)) := by
      refine Perm.sameCycle_apply_left.1 (Perm.sameCycle_apply_right.1 ?_)
      simp only [Perm.mul_apply, edgePerm_apply, D.edge_edge, rotPerm_apply, rot]
      rwa [(by decide : ∀ a : ZMod 4, a + 3 + 1 = a) i,
        (by decide : ∀ a : ZMod 4, a + 1 + 1 = a + 2) i]
    rw [e]
    exact (IsTurning.split_face D.edge_edge D.isGenusZero
      (fun q => (by decide : ∀ a : ZMod 4, a + 3 ≠ a + 1) i (congrArg Prod.snd q))
      (D.sameCycle_rotPerm_of_fst_eq v _ _) hF').1
  have h2 := hgz.card_piece (v, i)
  rw [← hS] at h2
  -- the vertices
  have hfst : ∀ a b, (D.splitRot v i).SameCycle a b → a.1 = b.1 := fun a b hab =>
    Perm.SameCycle.rel_of_forall_rel_apply (r := fun a b : D.Dart => a.1 = b.1)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun a => (splitRot_fst a).symm) hab
  have hV : (S.image (Quotient.mk (Perm.SameCycle.setoid (D.splitRot v i)))).card =
      L.card + 1 := by
    have hv : v ∉ L := notMem_sideCrossings
    rw [← card_insert_of_notMem hv, eq_comm]
    refine card_bij (fun x _ => Quotient.mk _ (x, if x = v then i else 0)) (fun x hx => ?_)
      (fun x _ y _ e => hfst _ _ (Quotient.exact e)) fun q hq => ?_
    · refine mem_image_of_mem _ ((hmem _).2 ?_)
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inr (Or.inl (by rw [if_pos rfl]))
      · exact Or.inl hx
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hq
      rcases (hmem d).1 hd with hd | rfl | rfl
      · refine ⟨d.1, mem_insert_of_mem hd, Quotient.sound ?_⟩
        have hdv : d.1 ≠ v := fun e => hv (e ▸ hd)
        rw [if_neg hdv]
        exact sameCycle_splitRot_of_ne hdv d.2
      · exact ⟨v, mem_insert_self _ _, by rw [if_pos rfl]⟩
      · refine ⟨v, mem_insert_self _ _, Quotient.sound ?_⟩
        rw [if_pos rfl]
        exact ⟨1, by rw [zpow_one]; exact splitRot_self⟩
  -- the arcs
  have hE := sum_eq_sum_cycleSum D.edgePerm (P := S)
    (fun y hy z hz => mem_pieceDarts_of_sameCycle hy (Or.inr (Or.inl hz))) fun _ => (1 : ℤ)
  simp only [cycleSum_edge (α := D.edgePerm) D.edge_edge D.edge_ne, sum_const, nsmul_eq_mul,
    mul_one] at hE
  omega

/-- The number of faces of the map of a side, the inert darts included. -/
theorem card_faces_side :
    Nat.card (Quotient (Perm.SameCycle.setoid
      (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).facePerm)) =
      (D.sideCrossings v i).card + 2 + 4 * (D.numCrossings - (D.sideCrossings v i).card) := by
  classical
  set P := partState (isTwoEnded_sideCrossings hF hk) η A φ N t
  obtain ⟨hfaces, hsize⟩ := card_image_faces_side hF hk
  have hinert : ∀ g, g ∉ P.live → P.facePerm g = g := by
    intro g hg
    have e : P.flip g = g := not_not.1 fun q => hg (ContractionState.mem_live.2 q)
    rcases g with y | b
    · have hy : y.1 ∉ D.sideCrossings v i := fun hy =>
        hg ((mem_live_side η A φ N t hF hk).2 fun z hz => Sum.inl_injective hz ▸ hy)
      rw [ContractionState.facePerm, Perm.mul_apply, e]
      simp [P, partState, partRot, hy]
    · exact absurd ((mem_live_side η A φ N t hF hk).2 fun z hz => absurd hz Sum.inr_ne_inl) hg
  have hclosed : ∀ g g', P.facePerm.SameCycle g g' → (g ∈ P.live ↔ g' ∈ P.live) := by
    refine fun g g' hgg => ⟨fun hg => ((sameCycle_partDart η A φ N t hF hk hg).1 g' hgg).1,
      fun hg => ((sameCycle_partDart η A φ N t hF hk hg).1 g hgg.symm).1⟩
  rw [card_quotient_eq_add_of_closed _ (· ∈ P.live) hclosed, card_quotient_comap]
  have hout : Nat.card (Quotient ((Perm.SameCycle.setoid P.facePerm).comap
      (Subtype.val : {g // ¬ g ∈ P.live} → _))) = Nat.card {g // ¬ g ∈ P.live} := by
    refine (Nat.card_eq_of_bijective (Quotient.mk _) ⟨fun a b e => Subtype.ext ?_,
      Quotient.mk_surjective⟩).symm
    exact (Quotient.exact e : P.facePerm.SameCycle a.1 b.1).eq_of_left (hinert _ a.2)
  have hlive : P.live.card = (pieceDarts (D.splitRot v i) D.edgePerm (v, i)).card := by
    rw [← image_partDart_live η A φ N t hF hk,
      card_image_of_injOn (partDart_injOn η A φ N t hF hk)]
  have hfilter : ∀ inst, @Finset.filter _ (· ∈ P.live) inst univ = P.live := fun _ => by ext; simp
  rw [hout, hfilter]
  have hin : (P.live.image (Quotient.mk (Perm.SameCycle.setoid P.facePerm))).card =
      ((pieceDarts (D.splitRot v i) D.edgePerm (v, i)).image
        (Quotient.mk (Perm.SameCycle.setoid (D.splitRot v i * D.edgePerm)))).card := by
    rw [← image_partDart_live η A φ N t hF hk, image_image]
    refine card_bij (fun q _ => Quotient.mk _ (partDart D v i q.out)) (fun q hq => ?_)
      (fun q hq q' hq' e => ?_) fun c hc => ?_
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hq
      exact mem_image_of_mem _
        ((hclosed _ _ (CombinatorialMapB.sameCycle_out P.facePerm g)).2 hg)
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hq
      obtain ⟨g', hg', rfl⟩ := mem_image.1 hq'
      set a := (Quotient.mk (Perm.SameCycle.setoid P.facePerm) g).out
      set b := (Quotient.mk (Perm.SameCycle.setoid P.facePerm) g').out
      have ha : a ∈ P.live := (hclosed _ _ (CombinatorialMapB.sameCycle_out P.facePerm g)).2 hg
      have hb : b ∈ P.live := (hclosed _ _ (CombinatorialMapB.sameCycle_out P.facePerm g')).2 hg'
      obtain ⟨c, hc, hcb⟩ := (sameCycle_partDart η A φ N t hF hk ha).2 _ (Quotient.exact e)
      obtain rfl : c = b := partDart_injOn η A φ N t hF hk
        ((sameCycle_partDart η A φ N t hF hk ha).1 c hc).1 hb hcb
      rw [← Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid P.facePerm) g),
        ← Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid P.facePerm) g')]
      exact Quotient.sound hc
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hc
      refine ⟨Quotient.mk _ g, mem_image_of_mem _ hg, Quotient.sound ?_⟩
      exact ((sameCycle_partDart η A φ N t hF hk hg).1 _
        (CombinatorialMapB.sameCycle_out P.facePerm g).symm).2.symm
  rw [hin, hfaces, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe, hlive,
    hsize]
  have hle : (D.sideCrossings v i).card ≤ D.numCrossings := by
    simpa using card_le_univ (D.sideCrossings v i)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_bool]
  omega

variable {η A} (hη : (η : R) ^ 4 = -(A : R) ^ 2)
  (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R))
include hη hq

/-- **The map of the side of a nugatory crossing is contractible**, when the face that meets the
crossing twice is the outer face of the turning and the turns at the two ends are dropped. -/
theorem contractible_sideCrossings {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (houter : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) (v, i) = 4)
    (hne : ¬ (D.rotPerm * D.edgePerm).SameCycle (v, i) (v, i + 1))
    (ht : ∀ d, d ≠ D.edge (v, i + 1) → d ≠ D.edge (v, i) → t d = τ d)
    (htu : t (D.edge (v, i + 1)) = 0) (htw : t (D.edge (v, i)) = 0) :
    (partState (isTwoEnded_sideCrossings hF hk) η A φ N t).Contractible η A N (Sum.inr false)
      (Sum.inr true) (3 + τ (D.edge (v, i)) - τ (D.edge (v, i + 1))) := by
  classical
  have h := isTwoEnded_sideCrossings hF hk
  set P := partState h η A φ N t
  set ψ := D.splitRot v i * D.edgePerm with hψ
  have hψ' : ∀ d, ψ d = swap ((v, i) : D.Dart) (v, i + 2) ((D.rotPerm * D.edgePerm) d) := by
    intro d
    simp [hψ, splitRot, mul_assoc]
  -- a face of the split map on the side that misses `(v, i)` turns by `-4`
  have hface : ∀ d, D.splitRel v i (v, i) d → ¬ ψ.SameCycle d (v, i) →
      cycleSum ψ (stepTurn D.edgePerm (fun _ => -1) τ) d = -4 := by
    intro d hd hdv
    have hside : ∀ z, ψ.SameCycle d z → D.splitRel v i (v, i) z := fun z hz =>
      Setoid.trans' _ hd (Perm.sameCycle_setoid_mul_le _ D.edgePerm hz)
    have heq : ∀ z, ψ.SameCycle d z → (D.rotPerm * D.edgePerm) z = ψ z := by
      intro z hz
      have hz' : ψ.SameCycle d (ψ z) := Perm.sameCycle_apply_right.2 hz
      rw [hψ' z, swap_apply_of_ne_of_ne]
      · intro e
        rw [hψ' z, e, swap_apply_left] at hz'
        rcases eq_or_eq_of_splitRel hF rfl (hside _ hz') with q | q
        · exact (by decide : ∀ a : ZMod 4, a + 2 ≠ a) i (congrArg Prod.snd q)
        · exact (by decide : ∀ a : ZMod 4, a + 2 ≠ a + 1) i (congrArg Prod.snd q)
      · intro e
        rw [hψ' z, e, swap_apply_right] at hz'
        exact hdv hz'
    have hcyc : cycleSum ψ (stepTurn D.edgePerm (fun _ => -1) τ) d =
        cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) d :=
      sum_congr (filter_congr fun z _ => (sameCycle_iff_of_eqOn heq).symm) fun _ _ => rfl
    rw [hcyc]
    refine (hτ.face d).resolve_left fun h4 => hdv ?_
    exact (sameCycle_iff_of_eqOn heq).1
      (hτ.sameCycle_of_eq_four (Setoid.symm' _ (splitRel_le hd)) h4 houter)
  -- turns along the boundary of a face that misses `(v, i)`
  have hsum : ∀ g, g ∈ P.live → ¬ P.facePerm.SameCycle g (Sum.inr true) →
      P.faceSum g = 4 + if P.facePerm.SameCycle g (Sum.inr false) then
        τ (D.edge (v, i)) - τ (D.edge (v, i + 1)) - 1 else 0 := by
    intro g hg hgt
    obtain ⟨hto, hfrom⟩ := sameCycle_partDart η A φ N t hF hk hg
    have htrue : Sum.inr true ∈ P.live :=
      (mem_live_side η A φ N t hF hk).2 fun y e => absurd e Sum.inr_ne_inl
    have hdv : ¬ ψ.SameCycle (partDart D v i g) (v, i) := by
      intro q
      obtain ⟨g', hgg', e⟩ := hfrom _ q
      exact hgt (partDart_injOn η A φ N t hF hk (hto _ hgg').1 htrue e ▸ hgg')
    have hd : D.splitRel v i (v, i) (partDart D v i g) := by
      have := mem_image_of_mem (partDart D v i) hg
      rwa [image_partDart_live η A φ N t hF hk, mem_pieceDarts] at this
    have hψw : ψ (D.edge (v, i)) = (v, i + 1) := by
      simp [hψ, edgePerm_apply, D.edge_edge, splitRot_self]
    have hiff : ψ.SameCycle (partDart D v i g) (v, i + 1) ↔
        P.facePerm.SameCycle g (Sum.inr false) := by
      refine ⟨fun q => ?_, fun q => (hto _ q).2⟩
      obtain ⟨g', hgg', e⟩ := hfrom _ q
      exact partDart_injOn η A φ N t hF hk (hto _ hgg').1
        ((mem_live_side η A φ N t hF hk).2 fun y e => absurd e Sum.inr_ne_inl)
        (show partDart D v i g' = partDart D v i (Sum.inr false) from e) ▸ hgg'
    set W : D.Dart → ℤ := fun d => -stepTurn D.edgePerm (fun _ => -1) τ d +
      (if d = D.edge (v, i) then τ (D.edge (v, i)) - 1 else 0) +
      (if d = (v, i + 1) then τ (v, i + 1) else 0) with hW
    have hweight : ∀ g', P.facePerm.SameCycle g g' → P.faceWeight g' = W (partDart D v i g') := by
      intro g' hgg'
      have hg' := (mem_live_side η A φ N t hF hk).1 (hto g' hgg').1
      have hnu : g' ≠ Sum.inl (D.edge (v, i + 1)) := by
        rintro rfl
        refine hgt (hgg'.trans ⟨1, ?_⟩)
        simp [P, ContractionState.facePerm, partState, partFlipFun]
      have hu1 : (v, i + 1) ≠ ((D.edge (v, i)) : D.Dart) := fun e =>
        notMem_sideCrossings ((congrArg Prod.fst e : v = (D.edge (v, i)).1) ▸ h.mem_right)
      rcases g' with y | b
      · have hy := hg' y rfl
        have hy₁ : y ≠ (D.edge (v, i + 1)) := fun e => hnu (congrArg Sum.inl e)
        have hy₂ : y ≠ (v, i + 1) := fun e =>
          notMem_sideCrossings ((congrArg Prod.fst e : y.1 = v) ▸ hy)
        by_cases hy₃ : y = D.edge (v, i)
        · subst hy₃
          simp [P, hW, ContractionState.faceWeight, partState, partFlipFun, partDart, stepTurn,
            hy₁, hy₂, htw]
          ring
        · obtain ⟨e₁, -, -⟩ := h.closed y hy hy₁ hy₃
          simp [P, hW, ContractionState.faceWeight, partState, partFlipFun, partDart, stepTurn,
            hy₁, hy₂, hy₃, hy, e₁, ht y hy₁ hy₃]
          ring
      · cases b
        · simp [P, hW, ContractionState.faceWeight, partState, partFlipFun, partDart, stepTurn,
            hu1, htw, htu, h.mem_left]
        · exact absurd hgg' hgt
    have himg : P.faceSum g = cycleSum ψ W (partDart D v i g) := by
      refine sum_nbij (partDart D v i) (fun g' hg' => ?_) (fun a ha b hb e => ?_) (fun d hd => ?_)
        fun g' hg' => hweight g' (Perm.mem_cycleFinset.1 hg')
      · simp only [mem_filter, mem_univ, true_and]
        exact (hto g' (Perm.mem_cycleFinset.1 hg')).2
      · simp only [mem_coe, Perm.mem_cycleFinset] at ha hb
        exact partDart_injOn η A φ N t hF hk (hto a ha).1 (hto b hb).1 e
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hd
        obtain ⟨g', hgg', rfl⟩ := hfrom d hd
        exact ⟨g', Perm.mem_cycleFinset.2 hgg', rfl⟩
    have hedge : τ (v, i + 1) = -τ (D.edge (v, i + 1)) := by
      have := hτ.odd (D.edge (v, i + 1))
      rw [edgePerm_apply, D.edge_edge] at this
      exact this
    have hw' : ψ.SameCycle (partDart D v i g) (D.edge (v, i)) ↔
        ψ.SameCycle (partDart D v i g) (v, i + 1) := by
      rw [← hψw, Perm.sameCycle_apply_right]
    rw [himg, hW]
    simp only [cycleSum, sum_add_distrib, sum_neg_distrib, sum_ite_eq', mem_filter, mem_univ,
      true_and, hw', hiff]
    rw [← cycleSum, hface _ hd hdv]
    split_ifs <;> omega
  refine partState_contractible h φ N t hη hq ?_ ?_ (card_faces_side η A φ N t hF hk) ?_ ?_
  · intro y hy h₁ h₂
    obtain ⟨-, e₁, e₂⟩ := h.closed y hy h₁ h₂
    rw [ht _ e₁ e₂, ht _ h₁ h₂]
    exact hτ.odd y
  · intro s hs hsL hcl
    by_contra hout
    push Not at hout
    obtain ⟨x, hx⟩ := hs
    have hedge : ∀ y : D.Dart, y.1 ∈ s → (D.edge y).1 ∈ s := fun y hy =>
      hcl y hy (fun e => hout.1 (e ▸ hy)) fun e => hout.2 (e ▸ hy)
    have hiff := iff_of_splitRel (p := fun d : D.Dart => d.1 ∈ s) (v := v) (i := i)
      (fun d => by rw [splitRot_fst])
      (fun d => ⟨fun q => D.edge_edge d ▸ hedge _ q, hedge d⟩)
      ((splitRel_iff hF).2 (Or.inl (hsL hx) : ((x, 0) : D.Dart).1 ∈ _ ∨ _))
    exact notMem_sideCrossings (hsL (hiff.2 hx))
  · intro y hy hyf hyt
    rw [hsum (Sum.inl y) ((mem_live_side η A φ N t hF hk).2 fun z e => Sum.inl_injective e ▸ hy)
      hyt, if_neg hyf, add_zero]
  · have hfalse : Sum.inr false ∈ P.live :=
      (mem_live_side η A φ N t hF hk).2 fun y e => absurd e Sum.inr_ne_inl
    have hft : ¬ P.facePerm.SameCycle (Sum.inr false) (Sum.inr true) := by
      intro q
      refine hne (Perm.SameCycle.symm ?_)
      have q' := ((sameCycle_partDart η A φ N t hF hk hfalse).1 _ q).2
      refine Perm.SameCycle.rel_of_forall_rel_apply
        (r := (D.rotPerm * D.edgePerm).SameCycle) ⟨Perm.SameCycle.refl _,
          Perm.SameCycle.symm, Perm.SameCycle.trans⟩ (fun z => ?_) q'
      rw [← hψ, hψ' z, swap_apply_def]
      have hz : (D.rotPerm * D.edgePerm).SameCycle z ((D.rotPerm * D.edgePerm) z) :=
        Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      split_ifs with h₁ h₂
      · rw [h₁] at hz; exact hz.trans hF
      · rw [h₂] at hz; exact hz.trans hF.symm
      · exact hz
    rw [hsum _ hfalse hft, if_pos (Perm.SameCycle.refl _ _)]
    ring

end Part

end PD

end Diagram
