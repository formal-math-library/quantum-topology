/-
The coloured vertex sum of a code as a multiple of the value of a circle.
-/
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.ColoredJones.Tail.TwoEndedPart

/-!
# Cutting an arc next to the outer face

Let `τ` be a turning and `v` a dart of an outer face, so that the arc at `v` lies on the outer
face of its piece.  With this arc cut the piece is a two-ended part of genus zero whose other
faces all turn once, so its state sum with `x` strands at the cut is `η ^ (8 x)` times that with
none.  Summed over `x` this is the value of a circle.

## Main results

* `Diagram.PD.partState_piece_contractible`: a piece cut next to the outer face is contractible.
* `Diagram.PD.sum_vertexWeight_fibre`: the states with a given number of strands on the arc.
* `Diagram.PD.vertexSum_eq_loopWeight_mul`: the vertex sum is the value of a circle times the sum
  over the states with no strand one way along the arc.
-/

open Equiv Finset CombinatorialMapB ColoredJones.Tail

namespace Diagram

namespace PD

variable (D : PD)

open Classical in
/-- The crossings of the piece of a dart. -/
noncomputable def pieceCrossings (v : D.Dart) : Finset D.Crossing :=
  (pieceDarts D.rotPerm D.edgePerm v).image Prod.fst

/-- A dart is in the piece of `v` exactly when its crossing is. -/
theorem fst_mem_pieceCrossings {v y : D.Dart} :
    y.1 ∈ D.pieceCrossings v ↔ y ∈ pieceDarts D.rotPerm D.edgePerm v := by
  classical
  refine ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
  obtain ⟨⟨c, i⟩, hz, e⟩ := mem_image.1 h
  obtain ⟨c', j⟩ := y
  obtain rfl : c = c' := e
  exact mem_pieceDarts_of_sameCycle hz
    (Or.inl ((D.sameCycle_rotPerm c i).symm.trans (D.sameCycle_rotPerm c j)))

/-- A piece contains the crossing of its dart. -/
theorem fst_self_mem_pieceCrossings (v : D.Dart) : v.1 ∈ D.pieceCrossings v :=
  D.fst_mem_pieceCrossings.2 (mem_pieceDarts.2 (Setoid.refl' _ v))

/-- A piece is closed under the arcs. -/
theorem edge_fst_mem_pieceCrossings {v y : D.Dart} (hy : y.1 ∈ D.pieceCrossings v) :
    (D.edge y).1 ∈ D.pieceCrossings v :=
  D.fst_mem_pieceCrossings.2 (mem_pieceDarts_of_sameCycle (D.fst_mem_pieceCrossings.1 hy)
    (Or.inr (Or.inl ⟨1, by rw [zpow_one]; rfl⟩)))

/-- An arc of a piece cuts it into a two-ended part. -/
theorem isTwoEnded_pieceCrossings (v : D.Dart) :
    D.IsTwoEnded (D.pieceCrossings v) (D.edge v) v where
  mem_left := D.edge_fst_mem_pieceCrossings (D.fst_self_mem_pieceCrossings v)
  mem_right := D.fst_self_mem_pieceCrossings v
  ne := D.edge_ne v
  closed y hy hu hv := ⟨D.edge_fst_mem_pieceCrossings hy,
    fun e => hv (by rw [← D.edge_edge y, e, D.edge_edge]),
    fun e => hu (by rw [← D.edge_edge y, e])⟩

/-- A set of crossings of a piece that is closed under its arcs, but for the cut one, meets the
cut. -/
theorem mem_of_closed_pieceCrossings {v : D.Dart} {s : Finset D.Crossing} (hne : s.Nonempty)
    (hs : s ⊆ D.pieceCrossings v)
    (hcl : ∀ y : D.Dart, y.1 ∈ s → y ≠ D.edge v → y ≠ v → (D.edge y).1 ∈ s) :
    (D.edge v).1 ∈ s ∨ v.1 ∈ s := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc⟩ := hne
  have hclosed : ∀ y : D.Dart, y.1 ∈ s → (D.edge y).1 ∈ s := fun y hy =>
    hcl y hy (fun e => hno.1 (e ▸ hy)) fun e => hno.2 (e ▸ hy)
  have hrel := mem_pieceDarts.1 (D.fst_mem_pieceCrossings.1 (hs hc : (c, (0 : ZMod 4)).1 ∈ _))
  refine hno.2 ((sup_rel_iff_of_closed (P := fun y : D.Dart => y.1 ∈ s) (fun y => Iff.rfl)
    (fun y => ⟨fun h => ?_, hclosed y⟩) hrel).2 hc)
  have := hclosed (D.edgePerm y) h
  rwa [show D.edge (D.edgePerm y) = y from D.edge_edge y] at this

/-- The faces of a piece, on all darts: the darts outside stay fixed. -/
noncomputable def pieceFacePerm (v : D.Dart) : Perm D.Dart :=
  (Function.Involutive.toPerm (fun y => if y.1 ∈ D.pieceCrossings v then D.edge y else y)
    fun y => by
      by_cases hy : y.1 ∈ D.pieceCrossings v
      · simp only [hy, D.edge_fst_mem_pieceCrossings hy, if_true, D.edge_edge]
      · simp only [hy, if_false]).trans (D.partRot (D.pieceCrossings v))

/-- A step around a face inside the piece. -/
theorem pieceFacePerm_apply (v y : D.Dart) :
    D.pieceFacePerm v y = if y.1 ∈ D.pieceCrossings v then D.rot (D.edge y) else y := by
  change D.partRot _ (if y.1 ∈ D.pieceCrossings v then D.edge y else y) = _
  by_cases hy : y.1 ∈ D.pieceCrossings v <;>
    simp [partRot, rot, hy, D.edge_fst_mem_pieceCrossings]

/-- Inside the piece these are the faces of the code. -/
theorem sameCycle_pieceFacePerm {v y z : D.Dart} (hy : y.1 ∈ D.pieceCrossings v) :
    (D.pieceFacePerm v).SameCycle y z ↔ (D.rotPerm * D.edgePerm).SameCycle y z := by
  refine sameCycle_iff_of_eqOn fun w hw => ?_
  have hw' : w.1 ∈ D.pieceCrossings v := D.fst_mem_pieceCrossings.2
    (mem_pieceDarts_of_sameCycle (D.fst_mem_pieceCrossings.1 hy) (Or.inr (Or.inr hw)))
  rw [pieceFacePerm_apply, if_pos hw']
  rfl

/-- **Euler's formula for the faces of a piece**, with the darts outside as fixed points. -/
theorem card_cycles_pieceFacePerm (v : D.Dart) :
    Nat.card (Quotient (Perm.SameCycle.setoid (D.pieceFacePerm v))) =
      (D.pieceCrossings v).card + 2 + 4 * (D.numCrossings - (D.pieceCrossings v).card) := by
  classical
  set L := D.pieceCrossings v
  have hclosed : ∀ y, (D.pieceFacePerm v y).1 ∈ L ↔ y.1 ∈ L := fun y => by
    rw [pieceFacePerm_apply]
    split_ifs with hy
    · exact iff_of_true (D.edge_fst_mem_pieceCrossings hy) hy
    · exact Iff.rfl
  rw [card_quotient_eq_add_of_closed _ (fun y : D.Dart => y.1 ∈ L)
    fun a b hab => iff_of_sameCycle (f := D.pieceFacePerm v) (P := fun y : D.Dart => y.1 ∈ L) hclosed hab]
  obtain ⟨τ₀, h₀⟩ := D.exists_isTurning
  have hP : pieceDarts D.rotPerm D.edgePerm v = univ.filter fun y : D.Dart => y.1 ∈ L := by
    ext y
    simp [L, fst_mem_pieceCrossings]
  have hcard : (univ.filter fun y : D.Dart => y.1 ∈ L).card = 4 * L.card := by
    rw [show (univ.filter fun y : D.Dart => y.1 ∈ L) = L ×ˢ univ by ext; simp, card_product,
      card_univ, ZMod.card, mul_comm]
  have hE := h₀.card_piece v
  have hV := sum_eq_sum_cycleSum D.rotPerm (P := pieceDarts D.rotPerm D.edgePerm v)
    (fun y hy z hz => mem_pieceDarts_of_sameCycle hy (Or.inl hz)) fun _ => (1 : ℤ)
  have hA := sum_eq_sum_cycleSum D.edgePerm (P := pieceDarts D.rotPerm D.edgePerm v)
    (fun y hy z hz => mem_pieceDarts_of_sameCycle hy (Or.inr (Or.inl hz))) fun _ => (1 : ℤ)
  have h4 : ∀ y : D.Dart, cycleSum D.rotPerm (fun _ => (1 : ℤ)) y = 4 := fun y => by
    obtain ⟨c, i⟩ := y
    rw [D.cycleSum_crossing (σ := D.rotPerm) fun _ => rfl]
    rfl
  simp only [h4, cycleSum_edge h₀.involutive h₀.ne, sum_const, nsmul_eq_mul, mul_one] at hV hA
  rw [hP] at hE hV hA
  rw [hcard] at hE hV hA
  have hin : Nat.card (Quotient ((Perm.SameCycle.setoid (D.pieceFacePerm v)).comap
      (Subtype.val : {y : D.Dart // y.1 ∈ L} → D.Dart))) =
      ((univ.filter fun y : D.Dart => y.1 ∈ L).image
        (Quotient.mk (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)))).card := by
    rw [show (Perm.SameCycle.setoid (D.pieceFacePerm v)).comap
        (Subtype.val : {y : D.Dart // y.1 ∈ L} → D.Dart) =
        (Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)).comap Subtype.val from
      Setoid.ext fun a b => D.sameCycle_pieceFacePerm a.2, card_quotient_comap]
    convert rfl
  have hout : Nat.card (Quotient ((Perm.SameCycle.setoid (D.pieceFacePerm v)).comap
      (Subtype.val : {y : D.Dart // ¬ y.1 ∈ L} → D.Dart))) =
      4 * (D.numCrossings - L.card) := by
    have hfix : ∀ a : {y : D.Dart // ¬ y.1 ∈ L}, D.pieceFacePerm v a.1 = a.1 := fun a => by
      rw [pieceFacePerm_apply, if_neg a.2]
    rw [Nat.card_eq_of_bijective (Quotient.lift (fun a => a) fun a b hab =>
      Subtype.ext (Perm.SameCycle.eq_of_left hab (hfix a))) ⟨?_, fun a => ⟨Quotient.mk _ a, rfl⟩⟩,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype, hcard,
      Fintype.card_prod, Fintype.card_fin, ZMod.card]
    · omega
    · intro p q
      induction p using Quotient.inductionOn with
      | h a =>
        induction q using Quotient.inductionOn with
        | h b =>
          intro e
          exact congrArg _ (show a = b from e)
  rw [hin, hout]
  omega

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ)

/-- The turns of a piece that is cut at the arc of `v`: the whole arc turns on the far side. -/
def cutTurn (τ : D.Dart → ℤ) (v y : D.Dart) : ℤ :=
  if y = v then 0 else τ y

/-- The map of the piece of `v`, cut at the arc of `v`. -/
noncomputable abbrev cutState (τ : D.Dart → ℤ) (v : D.Dart) :
    ContractionState (D.Dart ⊕ Bool) R :=
  partState (D.isTwoEnded_pieceCrossings v) η A φ N (D.cutTurn τ v)

section Faces

variable {τ : D.Dart → ℤ} {v : D.Dart}

/-- The steps around the faces of a cut piece. -/
theorem facePerm_cutState (y : D.Dart) :
    (D.cutState η A φ N τ v).facePerm (Sum.inl y) =
      (if y = D.edge v then Sum.inr true else if y = v then Sum.inr false
        else Sum.inl (D.pieceFacePerm v y)) ∧
      (D.cutState η A φ N τ v).facePerm (Sum.inr true) = Sum.inl (D.rot v) ∧
      (D.cutState η A φ N τ v).facePerm (Sum.inr false) = Sum.inl (D.rot (D.edge v)) := by
  have hv := D.fst_self_mem_pieceCrossings v
  have hu := D.edge_fst_mem_pieceCrossings hv
  refine ⟨?_, ?_, ?_⟩
  · rw [pieceFacePerm_apply]
    by_cases h₁ : y = D.edge v
    · subst h₁
      simp [ContractionState.facePerm, partState, partFlipFun]
    by_cases h₂ : y = v
    · subst h₂
      simp [ContractionState.facePerm, partState, partFlipFun, h₁]
    by_cases h₃ : y.1 ∈ D.pieceCrossings v
    · simp [ContractionState.facePerm, partState, partFlipFun, partRot, rot, h₁, h₂, h₃,
        D.edge_fst_mem_pieceCrossings h₃]
    · simp [ContractionState.facePerm, partState, partFlipFun, partRot, h₁, h₂, h₃]
  · simp [ContractionState.facePerm, partState, partFlipFun, partRot, rot, hv]
  · simp [ContractionState.facePerm, partState, partFlipFun, partRot, rot, hu]

/-- The number of steps from one dart of the code to the next around a face of a cut piece. -/
def cutLen (v y : D.Dart) : ℕ :=
  if y = D.edge v ∨ y = v then 2 else 1

/-- The faces of a cut piece first return to the darts of the code as the faces of the piece. -/
theorem cutState_firstReturn :
    (∀ y, ((D.cutState η A φ N τ v).facePerm ^ D.cutLen v y) (Sum.inl y) =
        Sum.inl (D.pieceFacePerm v y)) ∧
      ∀ y k, 0 < k → k < D.cutLen v y →
        ((D.cutState η A φ N τ v).facePerm ^ k) (Sum.inl y) ∉ Set.range Sum.inl := by
  have hv := D.fst_self_mem_pieceCrossings v
  have hu := D.edge_fst_mem_pieceCrossings hv
  refine ⟨fun y => ?_, fun y k hk hk' => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := D.facePerm_cutState η A φ N (τ := τ) (v := v) y
    rw [cutLen]
    by_cases e₁ : y = D.edge v
    · rw [if_pos (Or.inl e₁), sq, Perm.mul_apply, h₁, if_pos e₁, h₂, e₁, pieceFacePerm_apply,
        if_pos hu, D.edge_edge]
    by_cases e₂ : y = v
    · rw [if_pos (Or.inr e₂), sq, Perm.mul_apply, h₁, if_neg e₁, if_pos e₂, h₃, e₂,
        pieceFacePerm_apply, if_pos hv]
    rw [if_neg (by simp [e₁, e₂]), pow_one, h₁, if_neg e₁, if_neg e₂]
  · obtain ⟨h₁, -, -⟩ := D.facePerm_cutState η A φ N (τ := τ) (v := v) y
    rw [cutLen] at hk'
    split_ifs at hk' with e
    · obtain rfl : k = 1 := by omega
      rw [pow_one, h₁]
      by_cases e₁ : y = D.edge v
      · simp [e₁]
      · simp [e.resolve_left e₁, (D.edge_ne v).symm]
    · omega

/-- The turns of the faces of a cut piece are those of the code, with the other sign. -/
theorem faceSum_cutState (hτ : ∀ d, τ (D.edge d) = -τ d) {y : D.Dart}
    (hy : y.1 ∈ D.pieceCrossings v) :
    (D.cutState η A φ N τ v).faceSum (Sum.inl y) =
      -cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) y := by
  have hv := D.fst_self_mem_pieceCrossings v
  have hu := D.edge_fst_mem_pieceCrossings hv
  have hne := D.edge_ne v
  have hτv := hτ v
  obtain ⟨hret, hmid⟩ := D.cutState_firstReturn η A φ N (τ := τ) (v := v)
  have h := cycleSum_of_firstReturn (f := (D.cutState η A φ N τ v).facePerm)
    (g := D.pieceFacePerm v) Sum.inl_injective
    (len := D.cutLen v) (fun z => by unfold cutLen; split_ifs <;> omega)
    hret hmid (D.cutState η A φ N τ v).faceWeight y
  rw [show (D.cutState η A φ N τ v).faceSum (Sum.inl y) =
      cycleSum (D.cutState η A φ N τ v).facePerm (D.cutState η A φ N τ v).faceWeight (Sum.inl y) by
    rw [ContractionState.faceSum, Perm.cycleFinset, cycleSum], h, cycleSum, cycleSum, ← sum_neg_distrib]
  refine sum_congr (filter_congr fun z _ => D.sameCycle_pieceFacePerm hy) fun z hz => ?_
  have hz' : z.1 ∈ D.pieceCrossings v := D.fst_mem_pieceCrossings.2
    (mem_pieceDarts_of_sameCycle (D.fst_mem_pieceCrossings.1 hy)
      (Or.inr (Or.inr (mem_filter.1 hz).2)))
  obtain ⟨h₁, -, -⟩ := D.facePerm_cutState η A φ N (τ := τ) (v := v) z
  rw [cutLen]
  by_cases e₁ : z = D.edge v
  · subst e₁
    rw [if_pos (Or.inl rfl), sum_range_succ, sum_range_one, pow_zero, pow_one, Perm.one_apply, h₁,
      if_pos rfl]
    simp [ContractionState.faceWeight, partState, partFlipFun, stepTurn, cutTurn, hne, hv, hτv]
    ring
  by_cases e₂ : z = v
  · subst e₂
    rw [if_pos (Or.inr rfl), sum_range_succ, sum_range_one, pow_zero, pow_one, Perm.one_apply, h₁,
      if_neg e₁, if_pos rfl]
    simp [ContractionState.faceWeight, partState, partFlipFun, stepTurn, cutTurn, hne, e₁, hu, hτv]
    ring
  rw [if_neg (by simp [e₁, e₂]), sum_range_one, pow_zero, Perm.one_apply]
  simp [ContractionState.faceWeight, partState, partFlipFun, stepTurn, cutTurn, e₁, e₂, hz',
    D.edge_fst_mem_pieceCrossings hz']
  ring

/-- The number of faces of a cut piece. -/
theorem card_cycles_cutState :
    Nat.card (Quotient (Perm.SameCycle.setoid (D.cutState η A φ N τ v).facePerm)) =
      (D.pieceCrossings v).card + 2 + 4 * (D.numCrossings - (D.pieceCrossings v).card) := by
  rw [← D.card_cycles_pieceFacePerm v]
  set f := (D.cutState η A φ N τ v).facePerm
  obtain ⟨hret, hmid⟩ := D.cutState_firstReturn η A φ N (τ := τ) (v := v)
  have hback : ∀ a b, (D.pieceFacePerm v).SameCycle a b → f.SameCycle (Sum.inl a) (Sum.inl b) :=
    fun a b hab => Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun a b => f.SameCycle (Sum.inl a) (Sum.inl b))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun a => by
        rw [← hret]
        exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)) hab
  symm
  refine Nat.card_eq_of_bijective (Quotient.map Sum.inl hback) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        intro e
        refine Quotient.sound (Perm.sameCycle_of_first_return (D.pieceFacePerm v) f Sum.inl
          Sum.inl_injective (fun z => ⟨D.cutLen v z, ?_, hret z, fun i => hmid z i⟩) a b
          (Quotient.exact e))
        unfold cutLen
        split_ifs <;> omega
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
      match z with
      | Sum.inl a => exact ⟨Quotient.mk _ a, rfl⟩
      | Sum.inr true =>
        exact ⟨Quotient.mk _ (D.rot v), Quotient.sound
          (⟨-1, (by
            rw [zpow_neg_one, Perm.inv_eq_iff_eq]
            exact (D.facePerm_cutState η A φ N (τ := τ) v).2.1.symm)⟩ :
            f.SameCycle (Sum.inl (D.rot v)) (Sum.inr true))⟩
      | Sum.inr false =>
        exact ⟨Quotient.mk _ (D.rot (D.edge v)), Quotient.sound
          (⟨-1, (by
            rw [zpow_neg_one, Perm.inv_eq_iff_eq]
            exact (D.facePerm_cutState η A φ N (τ := τ) v).2.2.symm)⟩ :
            f.SameCycle (Sum.inl (D.rot (D.edge v))) (Sum.inr false))⟩

/-- **A piece cut next to its outer face is contractible**: every other face turns once. -/
theorem partState_piece_contractible (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R))
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (hout : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4) :
    (D.cutState η A φ N τ v).Contractible η A N (Sum.inr false) (Sum.inr true) (-4) := by
  have hv := D.fst_self_mem_pieceCrossings v
  set f := (D.cutState η A φ N τ v).facePerm
  have hvf : f.SameCycle (Sum.inl v) (Sum.inr false) := by
    refine ⟨1, ?_⟩
    rw [zpow_one, (D.facePerm_cutState η A φ N v).1, if_neg (D.edge_ne v).symm, if_pos rfl]
  have hback : ∀ a b : D.Dart, (D.pieceFacePerm v).SameCycle a b →
      f.SameCycle (Sum.inl a) (Sum.inl b) := fun a b hab => Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun a b => f.SameCycle (Sum.inl a) (Sum.inl b))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun a => by
        rw [← (D.cutState_firstReturn η A φ N).1 a]
        exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)) hab
  refine partState_contractible (D.isTwoEnded_pieceCrossings v) φ N (D.cutTurn τ v) hη hq
    (fun y hy hu hv' => ?_) (fun s hne hs hcl => D.mem_of_closed_pieceCrossings hne hs hcl)
    (D.card_cycles_cutState η A φ N) (fun y hy ha hb => ?_) ?_
  · rw [cutTurn, cutTurn, if_neg ((D.isTwoEnded_pieceCrossings v).closed y hy hu hv').2.2,
      if_neg hv', hτ.odd y |> fun h => (show τ (D.edge y) = -τ y from h)]
  · rw [D.faceSum_cutState η A φ N hτ.odd hy]
    rcases hτ.face y with h4 | h4
    · have hsame := hτ.sameCycle_of_eq_four
        (mem_pieceDarts.1 (D.fst_mem_pieceCrossings.1 hy)) hout h4
      exact absurd ((hback _ _ ((D.sameCycle_pieceFacePerm hv).2 hsame)).symm.trans hvf) ha
    · rw [h4]
      norm_num
  · rw [show (D.cutState η A φ N τ v).faceSum (Sum.inr false) =
      (D.cutState η A φ N τ v).faceSum (Sum.inl v) by
        rw [ContractionState.faceSum, ContractionState.faceSum, Perm.cycleFinset_congr hvf],
      D.faceSum_cutState η A φ N hτ.odd hv, hout]

end Faces

variable {D}

/-- The counts of strands at the crossings outside `L`. -/
def outerCounts (L : Finset D.Crossing) (N : ℕ) : Finset (D.Dart → ℕ) :=
  (Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter fun b =>
    (∀ y, y.1 ∈ L → b y = 0) ∧ (∀ y, y.1 ∉ L → b y + b (D.edge y) = N) ∧
      ∀ c ∉ L, ∑ i : ZMod 4, b (c, i) = 2 * N ∧ N ≤ D.underSum b c

/-- The weight of the counts outside `L`. -/
noncomputable def outerWeight (L : Finset D.Crossing) (τ : D.Dart → ℤ) (b : D.Dart → ℕ) : R :=
  (∏ c ∈ Lᶜ, D.localWeight η A φ N (fun y => (b y : ℤ)) c) *
    ((η ^ ∑ y with y.1 ∉ L, τ y * b y : Rˣ) : R)

/-- The counts on a cut piece that are those of states at its crossings, with `x` strands at the
cut. -/
noncomputable def cutCounts (τ : D.Dart → ℤ) (v : D.Dart) (x : ℤ) :
    Finset (D.Dart ⊕ Bool → ℤ) :=
  ((D.cutState η A φ N τ v).values N (Sum.inr false) x).filter fun a =>
    ∀ c ∈ D.pieceCrossings v, ∑ i : ZMod 4, a (Sum.inl (c, i)) = 2 * N ∧
      (N : ℤ) ≤ D.underSum (fun y => a (Sum.inl y)) c

section Fibre

variable {τ : D.Dart → ℤ} {v : D.Dart}

/-- The arcs of a cut piece. -/
theorem flip_cutState :
    (∀ y, (D.cutState η A φ N τ v).flip (Sum.inl y) =
      if y = D.edge v then Sum.inr false else if y = v then Sum.inr true
        else if y.1 ∈ D.pieceCrossings v then Sum.inl (D.edge y) else Sum.inl y) ∧
      (D.cutState η A φ N τ v).flip (Sum.inr false) = Sum.inl (D.edge v) ∧
      (D.cutState η A φ N τ v).flip (Sum.inr true) = Sum.inl v :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- The darts of a cut piece that are on arcs. -/
theorem live_cutState :
    (D.cutState η A φ N τ v).live = insert (Sum.inr false) (insert (Sum.inr true)
      ((univ.filter fun y : D.Dart => y.1 ∈ D.pieceCrossings v).image Sum.inl)) := by
  obtain ⟨h₁, h₂, h₃⟩ := D.flip_cutState η A φ N (τ := τ) (v := v)
  ext z
  rw [ContractionState.mem_live]
  match z with
  | Sum.inl y =>
    by_cases hy : y.1 ∈ D.pieceCrossings v
    · simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and, hy, reduceCtorEq,
        Sum.inl.injEq, exists_eq_right, or_true, iff_true]
      exact partFlip_inl_of_mem (D.isTwoEnded_pieceCrossings v) η A φ N _ hy
    · have e₁ : y ≠ D.edge v := fun e =>
        hy (e ▸ D.edge_fst_mem_pieceCrossings (D.fst_self_mem_pieceCrossings v))
      have e₂ : y ≠ v := fun e => hy (e ▸ D.fst_self_mem_pieceCrossings v)
      simp [h₁, e₁, e₂, hy]
  | Sum.inr false => simp [h₂]
  | Sum.inr true => simp [h₃]

/-- The counts on a cut piece, arc by arc. -/
theorem cutCounts_spec {x : ℕ} {a : D.Dart ⊕ Bool → ℤ}
    (ha : a ∈ cutCounts η A φ N τ v x) :
    (∀ z, 0 ≤ a z ∧ a z ≤ N) ∧ (∀ y, y.1 ∉ D.pieceCrossings v → a (Sum.inl y) = 0) ∧
      (∀ y, y.1 ∈ D.pieceCrossings v → a (Sum.inl y) + a (Sum.inl (D.edge y)) = N) ∧
      a (Sum.inl v) = x ∧ a (Sum.inr false) = x ∧ a (Sum.inr true) = N - x := by
  obtain ⟨hval, hcross⟩ := mem_filter.1 ha
  simp only [ContractionState.values, mem_filter, Fintype.mem_piFinset, mem_Icc] at hval
  obtain ⟨hb, hzero, hpair, hxa⟩ := hval
  obtain ⟨h₁, h₂, h₃⟩ := D.flip_cutState η A φ N (τ := τ) (v := v)
  have hv := D.fst_self_mem_pieceCrossings v
  have hu := D.edge_fst_mem_pieceCrossings hv
  set L := D.pieceCrossings v
  set u := D.edge v
  have hne : u ≠ v := D.edge_ne v
  have hout : ∀ y, y.1 ∉ L → a (Sum.inl y) = 0 := fun y hy => hzero _ (by
    have e₁ : y ≠ u := fun e => hy (e ▸ hu)
    have e₂ : y ≠ v := fun e => hy (e ▸ hv)
    rw [h₁, if_neg e₁, if_neg e₂, if_neg hy])
  have hau : a (Sum.inl u) = N - x := by
    have := hpair (Sum.inr false) (by rw [h₂]; simp)
    rw [h₂, hxa] at this
    exact this
  have hfar : a (Sum.inr true) = N - a (Sum.inl v) := by
    have := hpair (Sum.inl v) (by rw [h₁, if_neg hne.symm, if_pos rfl]; simp)
    rw [h₁, if_neg hne.symm, if_pos rfl] at this
    exact this
  have hmid : ∀ y, y.1 ∈ L → y ≠ u → y ≠ v → a (Sum.inl y) + a (Sum.inl (D.edge y)) = N := by
    intro y hy e₁ e₂
    have := hpair (Sum.inl y) (partFlip_inl_of_mem (D.isTwoEnded_pieceCrossings v) η A φ N _ hy)
    rw [h₁, if_neg e₁, if_neg e₂, if_pos hy] at this
    omega
  set S : Finset D.Dart := univ.filter fun y => y.1 ∈ L with hS
  have hSprod : S = L ×ˢ univ := by ext; simp [hS]
  have hsum : ∑ y ∈ S, a (Sum.inl y) = 2 * N * L.card := by
    rw [hSprod, sum_product, sum_congr rfl fun c hc => (hcross c hc).1, sum_const, nsmul_eq_mul]
    ring
  have hswap : ∑ y ∈ S, a (Sum.inl (D.edge y)) = ∑ y ∈ S, a (Sum.inl y) := by
    have hmem : ∀ y ∈ S, D.edge y ∈ S := fun y hy => by
      simp only [hS, mem_filter, mem_univ, true_and] at hy ⊢
      exact D.edge_fst_mem_pieceCrossings hy
    exact sum_nbij' D.edge D.edge hmem hmem (fun y _ => D.edge_edge y) (fun y _ => D.edge_edge y)
      fun _ _ => rfl
  have hends : ∑ y ∈ S, (a (Sum.inl y) + a (Sum.inl (D.edge y)) - N) =
      2 * (a (Sum.inl u) + a (Sum.inl v) - N) := by
    rw [← sum_subset (s₁ := {u, v}) (by simp [insert_subset_iff, hS, hu, hv, L, u]) fun y hy hyn => ?_,
      sum_pair hne, show D.edge u = v from D.edge_edge v]
    · ring
    · simp only [mem_insert, mem_singleton, not_or] at hyn
      rw [hmid y (by simpa [hS] using hy) hyn.1 hyn.2, sub_self]
  have hcard : (S.card : ℤ) = 4 * L.card := by
    rw [hSprod, card_product, card_univ, ZMod.card]
    push_cast
    ring
  rw [sum_sub_distrib, sum_add_distrib, hsum, hswap, hsum, sum_const, nsmul_eq_mul, hcard] at hends
  have hav : a (Sum.inl v) = x := by linarith
  refine ⟨hb, hout, fun y hy => ?_, hav, hxa, by rw [hfar, hav]⟩
  by_cases e₁ : y = u
  · subst e₁
    rw [show D.edge u = v from D.edge_edge v, hau, hav]
    ring
  by_cases e₂ : y = v
  · subst e₂
    rw [show D.edge y = u from rfl, hau, hav]
    ring
  exact hmid y hy e₁ e₂

/-- A state restricts to counts on the cut piece and counts outside. -/
theorem restrict_mem {x : ℕ} (hx : x ≤ N) {m : D.Dart → ℕ} (hm : m ∈ D.vertexStates N)
    (hmv : m v = x) :
    (Sum.elim (fun y => if y.1 ∈ D.pieceCrossings v then (m y : ℤ) else 0)
        fun e : Bool => if e then (N : ℤ) - x else x) ∈ cutCounts η A φ N τ v x ∧
      (fun y => if y.1 ∈ D.pieceCrossings v then 0 else m y) ∈
        outerCounts (D.pieceCrossings v) N := by
  obtain ⟨harc, hsum, hunder⟩ := D.mem_vertexStates.1 hm
  have hv := D.fst_self_mem_pieceCrossings v
  have hmle : ∀ y, m y ≤ N := fun y => by have := harc y; omega
  have hedge : ∀ y : D.Dart, (D.edge y).1 ∈ D.pieceCrossings v ↔ y.1 ∈ D.pieceCrossings v :=
    fun y => ⟨fun h => D.edge_edge y ▸ D.edge_fst_mem_pieceCrossings h,
      D.edge_fst_mem_pieceCrossings⟩
  obtain ⟨h₁, h₂, h₃⟩ := D.flip_cutState η A φ N (τ := τ) (v := v)
  have hne := D.edge_ne v
  have hmu : (m (D.edge v) : ℤ) = N - x := by
    have := harc v
    omega
  refine ⟨mem_filter.2 ⟨?_, fun c hc => ?_⟩, mem_filter.2 ⟨?_, fun y hy => ?_, fun y hy => ?_,
    fun c hc => ?_⟩⟩
  · simp only [ContractionState.values, mem_filter, Fintype.mem_piFinset, mem_Icc]
    refine ⟨?_, ?_, ?_, by simp⟩
    · rintro (y | _ | _)
      · by_cases hy : y.1 ∈ D.pieceCrossings v <;> simp [hy, hmle y]
      all_goals simp [hx]
    · rintro (y | _ | _) hz
      · by_cases hy : y.1 ∈ D.pieceCrossings v
        · exact absurd hz (partFlip_inl_of_mem (D.isTwoEnded_pieceCrossings v) η A φ N _ hy)
        · simp [hy]
      · simp [h₂] at hz
      · simp [h₃] at hz
    · rintro (y | _ | _) hz
      · rw [h₁] at hz ⊢
        by_cases e₁ : y = D.edge v
        · subst e₁
          simp [hmu, (hedge v).2 hv]
        by_cases e₂ : y = v
        · subst e₂
          simp [e₁, hmv, hv]
        by_cases hy : y.1 ∈ D.pieceCrossings v
        · simp only [e₁, e₂, hy, if_false, if_true, Sum.elim_inl, (hedge y).2 hy]
          have := harc y
          omega
        · simp [e₁, e₂, hy] at hz
      · simp [h₂, hmu, (hedge v).2 hv]
      · simp [h₃, hmv, hv]
  · refine ⟨?_, ?_⟩
    · simp only [Sum.elim_inl, hc, if_true]
      exact_mod_cast hsum c
    · have := hunder c
      simp only [underSum, Sum.elim_inl, hc, if_true] at this ⊢
      exact_mod_cast this
  · rw [Fintype.mem_piFinset]
    intro y
    have := hmle y
    by_cases hy : y.1 ∈ D.pieceCrossings v <;> simp [hy]
    omega
  · simp [hy]
  · simp [hy, hedge, harc y]
  · simp only [hc, if_false, underSum]
    exact ⟨hsum c, hunder c⟩

/-- Counts on the cut piece and counts outside make a state. -/
theorem join_mem {x : ℕ} {a : D.Dart ⊕ Bool → ℤ} (ha : a ∈ cutCounts η A φ N τ v x)
    {b : D.Dart → ℕ} (hb : b ∈ outerCounts (D.pieceCrossings v) N) :
    (fun y => if y.1 ∈ D.pieceCrossings v then (a (Sum.inl y)).toNat else b y) ∈
      (D.vertexStates N).filter fun m => m v = x := by
  obtain ⟨hbd, -, hpair, hav, -, -⟩ := cutCounts_spec η A φ N ha
  obtain ⟨-, hcross⟩ := mem_filter.1 ha
  obtain ⟨-, -, hbarc, hbcross⟩ := mem_filter.1 hb
  refine mem_filter.2 ⟨D.mem_vertexStates.2 ⟨fun y => ?_, fun c => ?_, fun c => ?_⟩, ?_⟩
  · by_cases hy : y.1 ∈ D.pieceCrossings v
    · simp only [hy, D.edge_fst_mem_pieceCrossings hy, if_true]
      have := hpair y hy
      have := hbd (Sum.inl y)
      have := hbd (Sum.inl (D.edge y))
      omega
    · have hy' : (D.edge y).1 ∉ D.pieceCrossings v := fun h =>
        hy (D.edge_edge y ▸ D.edge_fst_mem_pieceCrossings h)
      simp only [hy, hy', if_false]
      exact hbarc y hy
  · by_cases hc : c ∈ D.pieceCrossings v
    · simp only [hc, if_true]
      have : ((∑ i : ZMod 4, (a (Sum.inl (c, i))).toNat : ℕ) : ℤ) = 2 * N := by
        rw [Nat.cast_sum, ← (hcross c hc).1]
        exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hbd _).1
      exact_mod_cast this
    · simp only [hc, if_false]
      exact (hbcross c hc).1
  · by_cases hc : c ∈ D.pieceCrossings v
    · simp only [underSum, hc, if_true]
      have h := (hcross c hc).2
      rw [underSum] at h
      rw [← Nat.cast_le (α := ℤ), Nat.cast_sum]
      refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      split_ifs
      · exact (Int.toNat_of_nonneg (hbd _).1).symm
      · rfl
    · simp only [underSum, hc, if_false]
      exact (hbcross c hc).2
  · simp [D.fst_self_mem_pieceCrossings v, hav]

/-- The weight of a state is that of its counts on the cut piece times that outside. -/
theorem vertexWeight_eq_cut_mul_outer (hτ : τ (D.edge v) = -τ v) {x : ℕ} {m : D.Dart → ℕ}
    (hm : m ∈ D.vertexStates N) (hmv : m v = x) :
    D.vertexWeight η A φ τ N m =
      (((η ^ ∑ z ∈ (D.cutState η A φ N τ v).live, (D.cutState η A φ N τ v).turn z *
        Sum.elim (fun y => if y.1 ∈ D.pieceCrossings v then (m y : ℤ) else 0)
          (fun e : Bool => if e then (N : ℤ) - x else x) z : Rˣ) : R) *
        (D.cutState η A φ N τ v).weight
          (Sum.elim (fun y => if y.1 ∈ D.pieceCrossings v then (m y : ℤ) else 0)
            fun e : Bool => if e then (N : ℤ) - x else x)) *
      outerWeight η A φ N (D.pieceCrossings v) τ
        (fun y => if y.1 ∈ D.pieceCrossings v then 0 else m y) := by
  set L := D.pieceCrossings v
  have hv : v.1 ∈ L := D.fst_self_mem_pieceCrossings v
  have hne := D.edge_ne v
  have hexp : ∑ z ∈ (D.cutState η A φ N τ v).live, (D.cutState η A φ N τ v).turn z *
      Sum.elim (fun y => if y.1 ∈ L then (m y : ℤ) else 0)
        (fun e : Bool => if e then (N : ℤ) - x else x) z = ∑ y with y.1 ∈ L, τ y * m y := by
    rw [D.live_cutState, sum_insert (by simp), sum_insert (by simp),
      sum_image Sum.inl_injective.injOn]
    have hval : ∀ y ∈ univ.filter (fun y : D.Dart => y.1 ∈ L),
        (D.cutState η A φ N τ v).turn (Sum.inl y) *
          Sum.elim (fun y => if y.1 ∈ L then (m y : ℤ) else 0)
            (fun e : Bool => if e then (N : ℤ) - x else x) (Sum.inl y) =
          τ y * m y - if y = v then τ v * x else 0 := by
      intro y hy
      by_cases hyv : y = v
      · subst hyv
        simp [partState, cutTurn, hmv]
      · simp [partState, cutTurn, hyv, (mem_filter.1 hy).2]
    rw [sum_congr rfl hval, sum_sub_distrib, sum_ite_eq', if_pos (by simp [hv])]
    simp [partState, cutTurn, hne, hτ]
  have e1 : (D.cutState η A φ N τ v).weight
      (Sum.elim (fun y => if y.1 ∈ L then (m y : ℤ) else 0)
        fun e : Bool => if e then (N : ℤ) - x else x) =
      ∏ c ∈ L, D.localWeight η A φ N (fun y => (m y : ℤ)) c := by
    refine prod_congr rfl fun c hc => ?_
    simp only [localWeight, Sum.elim_inl, hc, if_true]
  have e2 : outerWeight η A φ N L τ (fun y => if y.1 ∈ L then 0 else m y) =
      (∏ c ∈ Lᶜ, D.localWeight η A φ N (fun y => (m y : ℤ)) c) *
        ((η ^ ∑ y with y.1 ∉ L, τ y * m y : Rˣ) : R) := by
    unfold outerWeight
    have h₁ : ∀ c ∈ Lᶜ, D.localWeight η A φ N
        (fun y => (((if y.1 ∈ L then 0 else m y : ℕ)) : ℤ)) c =
          D.localWeight η A φ N (fun y => (m y : ℤ)) c := fun c hc => by
      simp only [localWeight, mem_compl.1 hc, if_false]
    have h₂ : ∀ y ∈ univ.filter (fun y : D.Dart => y.1 ∉ L),
        τ y * ((if y.1 ∈ L then 0 else m y : ℕ) : ℤ) = τ y * m y := fun y hy => by
      rw [if_neg (mem_filter.1 hy).2]
    rw [prod_congr rfl h₁, sum_congr rfl h₂]
  rw [hexp, e1, e2, D.vertexWeight_eq_prod_localWeight η A φ τ hm, ← prod_mul_prod_compl L,
    ← sum_filter_add_sum_filter_not univ (fun y : D.Dart => y.1 ∈ L), zpow_add, Units.val_mul]
  ring

/-- The states with `x` strands on the arc of `v`, summed piece and outside separately. -/
theorem sum_fibre_eq_partSum_mul (hτ : τ (D.edge v) = -τ v) {x : ℕ} (hx : x ≤ N) :
    ∑ m ∈ (D.vertexStates N).filter (fun m => m v = x), D.vertexWeight η A φ τ N m =
      D.partSum (D.isTwoEnded_pieceCrossings v) η A φ N (D.cutTurn τ v) x *
        ∑ b ∈ outerCounts (D.pieceCrossings v) N,
          outerWeight η A φ N (D.pieceCrossings v) τ b := by
  rw [partSum, ContractionState.stateSum, ← sum_filter_of_ne (p := fun a : D.Dart ⊕ Bool → ℤ => ∀ c ∈ D.pieceCrossings v,
      ∑ i : ZMod 4, a (Sum.inl (c, i)) = 2 * N ∧
        (N : ℤ) ≤ D.underSum (fun y => a (Sum.inl y)) c) fun a _ ha c hc => ?_, sum_mul_sum,
    ← sum_product']
  swap
  · have hw : D.localWeight η A φ N (fun y => a (Sum.inl y)) c ≠ 0 := fun e =>
      ha (mul_eq_zero_of_right _ (prod_eq_zero hc e))
    exact ⟨(D.le_of_localWeight_ne_zero hw).2.1, (D.le_of_localWeight_ne_zero hw).2.2⟩
  refine sum_bij'
    (fun m _ => (Sum.elim (fun y => if y.1 ∈ D.pieceCrossings v then (m y : ℤ) else 0)
      (fun e : Bool => if e then (N : ℤ) - x else x),
      fun y => if y.1 ∈ D.pieceCrossings v then 0 else m y))
    (fun p _ y => if y.1 ∈ D.pieceCrossings v then (p.1 (Sum.inl y)).toNat else p.2 y)
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hmv⟩ := mem_filter.1 hm
    exact mem_product.2 (restrict_mem η A φ N hx hm hmv)
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    exact join_mem η A φ N ha hb
  · intro m _
    funext y
    by_cases hy : y.1 ∈ D.pieceCrossings v <;> simp [hy]
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    obtain ⟨hbd, hzero, -, -, haf, hat⟩ := cutCounts_spec η A φ N ha
    refine Prod.ext (funext ?_) (funext fun y => ?_)
    · rintro (y | _ | _)
      · by_cases hy : y.1 ∈ D.pieceCrossings v
        · simp [hy, (hbd (Sum.inl y)).1]
        · simp [hy, hzero y hy]
      · simp [haf]
      · simp [hat]
    · by_cases hy : y.1 ∈ D.pieceCrossings v
      · simp [hy, (mem_filter.1 hb).2.1 y hy]
      · simp [hy]
  · intro m hm
    obtain ⟨hm, hmv⟩ := mem_filter.1 hm
    exact vertexWeight_eq_cut_mul_outer η A φ N hτ hm hmv

end Fibre

/-- **The states with `x` strands on an arc next to an outer face** carry `η ^ (8 x)` times the
weight of those with none. -/
theorem sum_vertexWeight_fibre (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) {v : D.Dart}
    (hout : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4)
    {x : ℕ} (hx : x ≤ N) :
    ∑ m ∈ (D.vertexStates N).filter (fun m => m v = x), D.vertexWeight η A φ τ N m =
      ((η ^ (8 * (x : ℤ)) : Rˣ) : R) *
        ∑ m ∈ (D.vertexStates N).filter (fun m => m v = 0), D.vertexWeight η A φ τ N m := by
  rw [sum_fibre_eq_partSum_mul η A φ N (hτ.odd v) hx,
    sum_fibre_eq_partSum_mul η A φ N (hτ.odd v) (Nat.zero_le N),
    partSum_eq (D.isTwoEnded_pieceCrossings v) φ N (D.cutTurn τ v) hη hq
      (D.partState_piece_contractible η A φ N hη hq hτ hout) hx, mul_assoc]
  norm_num

/-- **The vertex sum is the value of a circle times an open sum**: that over the states with no
strand along an arc next to an outer face. -/
theorem vertexSum_eq_loopWeight_mul (hη : (η : R) ^ 4 = -(A : R) ^ 2)
    (hq : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) {v : D.Dart}
    (hout : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4) :
    D.vertexSum η A φ τ N = loopWeight η N * (((η ^ (4 * (N : ℤ)) : Rˣ) : R) *
      ((∑ m ∈ (D.vertexStates N).filter (fun m => m v = 0), D.vertexWeight η A φ τ N m) *
        loopWeight η N ^ D.loops)) := by
  rw [vertexSum, ← sum_fiberwise_of_maps_to (s := D.vertexStates N) (t := range (N + 1))
    (g := fun m => m v) fun m hm => mem_range.2 (by
      have := ((D.mem_vertexStates).1 hm).1 v
      omega)]
  rw [sum_congr rfl fun x hx => sum_vertexWeight_fibre η A φ N hη hq hτ hout
    (Nat.lt_succ_iff.1 (mem_range.1 hx)), ← sum_mul]
  have h : (∑ x ∈ range (N + 1), ((η ^ (8 * (x : ℤ)) : Rˣ) : R)) =
      ((η ^ (4 * (N : ℤ)) : Rˣ) : R) * loopWeight η N := by
    rw [loopWeight, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Units.val_mul, ← zpow_add]
    ring_nf
  rw [h]
  ring

/-- Every code with a crossing has an arc next to an outer face. -/
theorem exists_outer {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (hc : D.numCrossings ≠ 0) :
    ∃ v, cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4 := by
  classical
  by_contra hno
  push Not at hno
  have h8 := hτ.sum_faces ((⟨0, Nat.pos_of_ne_zero hc⟩, 0) : D.Dart)
  rw [sum_eq_zero fun q _ => ?_] at h8
  · norm_num at h8
  · rw [(hτ.face q.out).resolve_left (hno _)]
    norm_num

end PD

end Diagram
