import Canon.Lemmas.Diagram.ConnectedSum
import Canon.Lemmas.Diagram.CutCable

/-!
# The cable of a connected sum of two diagrams

If the oriented diagram `D'` is the connected sum of the oriented diagrams `D` and `K` along
one arc of each, then for every `k` the cable of `D'` with `k` copies of every component is made
of the cables of `D` and of `K`, each cut along the `k` parallel copies of its arc, the `i`-th
copy of the one being joined to the `i`-th copy of the other.

* `Diagram.PD.IsConnectedSum.exists_isCutSum`: the cable of a connected sum.
-/

namespace Diagram

namespace PD

open Sum StateCircles

section Model

variable {H H' : Type*} {α a b : H → H} {t out : H → Bool} {α' a' b' : H' → H'}
  {t' out' : H' → Bool} {m : ℕ}

/-- The arcs of the cable commute with a map of the darts of the base diagram that respects the
two smoothings and the side bits, at every dart whose arc stays inside its grid or leaves it
along an arc of the base diagram that the map respects. -/
private theorem cable_edge_map (ι : H → H') (ha : ∀ d, a' (ι d) = ι (a d))
    (hb : ∀ d, b' (ι d) = ι (b d)) (ht : ∀ d, t' (ι d) = t d) (y : H × Fin m × Fin m)
    (hα : (y.2.2 : ℕ) = 0 → α' (ι y.1) = ι (α y.1)) :
    Cable.edge α' a' b' t' m (ι y.1, y.2) =
      (ι (Cable.edge α a b t m y).1, (Cable.edge α a b t m y).2) := by
  obtain ⟨d, r, s⟩ := y
  by_cases hs : (s : ℕ) = 0
  · have e1 : Cable.edge α a b t m (d, r, s) = (α d, Cable.flip α t m d r, s) := dif_pos hs
    have e2 : Cable.edge α' a' b' t' m (ι d, r, s) =
        (α' (ι d), Cable.flip α' t' m (ι d) r, s) := dif_pos hs
    have e3 : Cable.flip α' t' m (ι d) r = Cable.flip α t m d r := by
      unfold Cable.flip
      rw [hα hs, ht, ht]
    rw [e1, e2, e3, hα hs]
  · have e1 : Cable.edge α a b t m (d, r, s) =
        (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    have e2 : Cable.edge α' a' b' t' m (ι d, r, s) =
        (a' (b' (ι d)), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1, e2, hb, ha]

/-- A dart on the side of a grid of the cable is the end of a parallel copy of an arc. -/
private theorem eq_strandDart (t out : H → Bool) (d : H) (r s : Fin m) (hs : (s : ℕ) = 0) :
    (d, r, s) = Cable.strandDart t out m (d, Cable.strandIdx t out m d r) := by
  unfold Cable.strandDart
  rw [Cable.strandIdx_strandIdx]
  exact Prod.ext rfl (Prod.ext rfl (Fin.ext hs))

/-- A map of the darts of the base diagram that respects the side bits and the directions
carries the end of the `i`-th parallel copy of an arc to the end of the `i`-th parallel copy of
the image arc. -/
private theorem strandDart_map (ι : H → H') (ht : ∀ d, t' (ι d) = t d)
    (ho : ∀ d, out' (ι d) = out d) (d : H) (i : Fin m) :
    (ι (Cable.strandDart t out m (d, i)).1, (Cable.strandDart t out m (d, i)).2) =
      Cable.strandDart t' out' m (ι d, i) := by
  unfold Cable.strandDart Cable.strandIdx
  rw [ht, ho]

end Model

variable {D K D' : PD}

/-- A matching of the darts of two diagrams with the darts of a third gives a matching of the
darts of their cables, which keeps the two grid coordinates. -/
private theorem exists_cableSumEquiv (ψ : D.Dart ⊕ K.Dart ≃ D'.Dart) (k : ℕ) :
    ∃ Φ : (D.cable fun _ => k).Dart ⊕ (K.cable fun _ => k).Dart ≃ (D'.cable fun _ => k).Dart,
      (∀ x, D'.cableEquiv k (Φ (inl x)) =
        (ψ (inl (D.cableEquiv k x).1), (D.cableEquiv k x).2)) ∧
      ∀ x, D'.cableEquiv k (Φ (inr x)) =
        (ψ (inr (K.cableEquiv k x).1), (K.cableEquiv k x).2) := by
  refine ⟨((Equiv.sumCongr (D.cableEquiv k) (K.cableEquiv k)).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr ψ (Equiv.refl _)))).trans
      (D'.cableEquiv k).symm, fun x => ?_, fun x => ?_⟩
  · simp
  · simp

/-- **The cable of a connected sum.**  If `D'` is the connected sum of `D` and `K` along the
arcs at the darts `d₁` and `d₂`, the cable of `D'` with `k` copies of every component is made of
the cables of `D` and of `K`, cut along the `k` parallel copies of these arcs and glued copy by
copy. -/
theorem IsConnectedSum.exists_isCutSum {o : D.Orientation} {oK : K.Orientation}
    {o' : D'.Orientation} {d₁ : D.Dart} {d₂ : K.Dart} {ψ : D.Dart ⊕ K.Dart ≃ D'.Dart}
    (h : IsConnectedSum D K D' o oK o' d₁ d₂ ψ) (k : ℕ) :
    ∃ Φ, IsCutSum (D.cable fun _ => k) (K.cable fun _ => k) (D'.cable fun _ => k)
      ((D.cable fun _ => k).modelCutDart (D.cableEquiv k) (fun d => !D.isOver d) o.out d₁)
      ((K.cable fun _ => k).modelCutDart (K.cableEquiv k) (fun d => !K.isOver d) oK.out d₂) Φ := by
  obtain ⟨Φ, hl, hr⟩ := exists_cableSumEquiv ψ k
  -- the map of the darts respects the smoothings, the side bits and the directions
  have hal : ∀ d, D'.smooth (fun _ => false) (ψ (inl d)) = ψ (inl (D.smooth (fun _ => false) d)) :=
    fun d => h.smooth_false (inl d)
  have har : ∀ d, D'.smooth (fun _ => false) (ψ (inr d)) = ψ (inr (K.smooth (fun _ => false) d)) :=
    fun d => h.smooth_false (inr d)
  have hbl : ∀ d, D'.smooth (fun _ => true) (ψ (inl d)) = ψ (inl (D.smooth (fun _ => true) d)) :=
    fun d => h.smooth_true (inl d)
  have hbr : ∀ d, D'.smooth (fun _ => true) (ψ (inr d)) = ψ (inr (K.smooth (fun _ => true) d)) :=
    fun d => h.smooth_true (inr d)
  have htl : ∀ d, (!D'.isOver (ψ (inl d))) = !D.isOver d := fun d => by rw [h.isOver (inl d)]; rfl
  have htr : ∀ d, (!D'.isOver (ψ (inr d))) = !K.isOver d := fun d => by rw [h.isOver (inr d)]; rfl
  have hol : ∀ d, o'.out (ψ (inl d)) = o.out d := fun d => h.out (inl d)
  have hor : ∀ d, o'.out (ψ (inr d)) = oK.out d := fun d => h.out (inr d)
  -- the ends of the copies of the cut arcs, in the three models
  have hx₁ : ∀ i, D.cableEquiv k ((D.cable fun _ => k).modelCutDart (D.cableEquiv k)
      (fun d => !D.isOver d) o.out d₁ i) =
      Cable.strandDart (fun d => !D.isOver d) o.out k (d₁, i) :=
    fun i => (D.cableEquiv k).apply_symm_apply _
  have hx₂ : ∀ i, K.cableEquiv k ((K.cable fun _ => k).modelCutDart (K.cableEquiv k)
      (fun d => !K.isOver d) oK.out d₂ i) =
      Cable.strandDart (fun d => !K.isOver d) oK.out k (d₂, i) :=
    fun i => (K.cableEquiv k).apply_symm_apply _
  have hex₁ : ∀ i, D.cableEquiv k ((D.cable fun _ => k).edge
      ((D.cable fun _ => k).modelCutDart (D.cableEquiv k) (fun d => !D.isOver d) o.out d₁ i)) =
      Cable.strandDart (fun d => !D.isOver d) o.out k (D.edge d₁, i) := fun i => by
    rw [D.cableEquiv_edge, hx₁]
    exact Cable.edge_strandDart D.isBase k o.out_edge (D.out_smooth_false_smooth_true o) d₁ i
  have hex₂ : ∀ i, K.cableEquiv k ((K.cable fun _ => k).edge
      ((K.cable fun _ => k).modelCutDart (K.cableEquiv k) (fun d => !K.isOver d) oK.out d₂ i)) =
      Cable.strandDart (fun d => !K.isOver d) oK.out k (K.edge d₂, i) := fun i => by
    rw [K.cableEquiv_edge, hx₂]
    exact Cable.edge_strandDart K.isBase k oK.out_edge (K.out_smooth_false_smooth_true oK) d₂ i
  have hedge' : ∀ (d : D'.Dart) (i : Fin k),
      Cable.edge D'.edge (D'.smooth fun _ => false) (D'.smooth fun _ => true)
        (fun d => !D'.isOver d) k (Cable.strandDart (fun d => !D'.isOver d) o'.out k (d, i)) =
      Cable.strandDart (fun d => !D'.isOver d) o'.out k (D'.edge d, i) :=
    Cable.edge_strandDart D'.isBase k o'.out_edge (D'.out_smooth_false_smooth_true o')
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loops_cable_const, loops_cable_const, loops_cable_const, h.loops, Nat.mul_add]
  · rintro (x | x)
    · apply (D'.cableEquiv k).injective
      rw [D'.cableEquiv_smooth_false, hl, Sum.map_inl, hl, D.cableEquiv_smooth_false]
      simp only [Cable.pairA, hal]
    · apply (D'.cableEquiv k).injective
      rw [D'.cableEquiv_smooth_false, hr, Sum.map_inr, hr, K.cableEquiv_smooth_false]
      simp only [Cable.pairA, har]
  · rintro (x | x)
    · apply (D'.cableEquiv k).injective
      rw [D'.cableEquiv_smooth_true, hl, Sum.map_inl, hl, D.cableEquiv_smooth_true]
      simp only [Cable.pairB, hbl]
    · apply (D'.cableEquiv k).injective
      rw [D'.cableEquiv_smooth_true, hr, Sum.map_inr, hr, K.cableEquiv_smooth_true]
      simp only [Cable.pairB, hbr]
  · intro x hx hxe
    apply (D'.cableEquiv k).injective
    rw [D'.cableEquiv_edge, hl, hl, D.cableEquiv_edge]
    refine cable_edge_map (fun d => ψ (inl d)) hal hbl htl (D.cableEquiv k x) fun hs => ?_
    refine h.edge_inl _ (fun hd => ?_) (fun hd => ?_)
    · refine hx (Cable.strandIdx (fun d => !D.isOver d) o.out k d₁ (D.cableEquiv k x).2.1) ?_
      apply (D.cableEquiv k).injective
      rw [hx₁, ← eq_strandDart _ _ d₁ _ _ hs, ← hd]
    · refine hxe (Cable.strandIdx (fun d => !D.isOver d) o.out k (D.edge d₁)
        (D.cableEquiv k x).2.1) ?_
      apply (D.cableEquiv k).injective
      rw [hex₁, ← eq_strandDart _ _ (D.edge d₁) _ _ hs, ← hd]
  · intro x hx hxe
    apply (D'.cableEquiv k).injective
    rw [D'.cableEquiv_edge, hr, hr, K.cableEquiv_edge]
    refine cable_edge_map (fun d => ψ (inr d)) har hbr htr (K.cableEquiv k x) fun hs => ?_
    refine h.edge_inr _ (fun hd => ?_) (fun hd => ?_)
    · refine hx (Cable.strandIdx (fun d => !K.isOver d) oK.out k d₂ (K.cableEquiv k x).2.1) ?_
      apply (K.cableEquiv k).injective
      rw [hx₂, ← eq_strandDart _ _ d₂ _ _ hs, ← hd]
    · refine hxe (Cable.strandIdx (fun d => !K.isOver d) oK.out k (K.edge d₂)
        (K.cableEquiv k x).2.1) ?_
      apply (K.cableEquiv k).injective
      rw [hex₂, ← eq_strandDart _ _ (K.edge d₂) _ _ hs, ← hd]
  · intro i
    apply (D'.cableEquiv k).injective
    rw [D'.cableEquiv_edge, hl, hr, hx₁, hex₂,
      strandDart_map (t' := fun d => !D'.isOver d) (fun d => ψ (inl d)) htl hol,
      strandDart_map (t' := fun d => !D'.isOver d) (fun d => ψ (inr d)) htr hor,
      hedge', h.edge_left]
  · intro i
    apply (D'.cableEquiv k).injective
    rw [D'.cableEquiv_edge, hl, hr, hx₂, hex₁,
      strandDart_map (t' := fun d => !D'.isOver d) (fun d => ψ (inl d)) htl hol,
      strandDart_map (t' := fun d => !D'.isOver d) (fun d => ψ (inr d)) htr hor,
      hedge', h.edge_right]

end PD

end Diagram
