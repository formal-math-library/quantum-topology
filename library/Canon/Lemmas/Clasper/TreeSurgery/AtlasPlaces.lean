/-
The places of a strict tree clasper as a tree of places.
-/
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem
import Canon.Lemmas.Clasper.LeafPartner

/-!
# The places of a strict tree clasper

A strict tree clasper with `n` nodes gives a system of places in which all places together form
a tree set for the number `n + 1`.

## Main results

* `Clasper.GraphClasper.exists_placeSystem`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A disk-leaf domain rotated to the slot of a place at a disk-leaf or a node lies in the chart
domain of its constituent. -/
theorem slotRot_mem_chartDomain {nl nd nn : ℕ} (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (hl : nl = 0) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotRot (endSlot x) p ∈ chartDomain (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩
  · subst hl; exact l.elim0
  · show slotRot 0 p ∈ diskLeafDomain
    rwa [slotRot_zero]
  · show slotRot k p ∈ nodeDomain
    rcases hp with ⟨h1, h2⟩ | hp
    · refine Or.inl ⟨h1, ?_⟩
      have hk : ‖slotDir k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      show ‖slotDir k * p.2‖ < 3
      rwa [norm_mul, hk, one_mul]
    · exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hp⟩)

/-- The chart domain of a disk-leaf or node is covered by the rotated disk-leaf domains of its
places. -/
theorem exists_slotRot_eq_of_mem_chartDomain {nl nd nn : ℕ} (hl : nl = 0)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    ∃ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, endConstituent x = c ∧
      ∃ q ∈ diskLeafDomain, slotRot (endSlot x) q = p := by
  rcases c with l | d | v
  · subst hl; exact l.elim0
  · exact ⟨Sum.inr (Sum.inl d), rfl, p, hp, slotRot_zero p⟩
  · rcases hp with hp | hp
    · exact ⟨Sum.inr (Sum.inr (v, 0)), rfl, p, Or.inl hp, slotRot_zero p⟩
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inr (Sum.inr (v, k)), rfl, q, Or.inr hq, rfl⟩

open TreeSurgery in
/-- **The places of a strict tree clasper.**  For a system of solid tori of a strict tree clasper
with `n` nodes in a Hausdorff manifold there is a system of places, numbered like the ends of the
edges, which forms a tree set for the number `n + 1`, through whose charts the solid tori are
standard tubes, whose charts cover the neighbourhood and meet the link only in vertical segments
over points of the disc of radius `1/2`. -/
theorem GraphClasper.exists_placeSystem [T2Space M] {T : GraphClasper o γ} (hT : T.IsTree)
    (hS : T.IsStrict) {N : Set M} {κ : Fin T.numEdges × Bool → ℝ × ℂ → M}
    (hκ : T.IsSurgeryTube N κ) :
    ∃ (ι V : Type) (_ : Finite ι) (S : PlaceSystem o ι V) (ends : ι ≃ Fin T.numEdges × Bool),
      S.IsTreeSet univ (T.numNodes + 1) ∧
      (∀ x t w, ‖w‖ ≤ 1 → κ (ends x) (t, w) = S.chart x (stdTube (t, w))) ∧
      (N = ⋃ x, S.chart x '' diskLeafDomain) ∧
      ∀ x, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ (S.IsFree univ x ∨ F = ∅) ∧
        ∀ p ∈ diskLeafDomain, S.chart x p ∈ γ ↔ p.2 ∈ F := by
  classical
  obtain ⟨ends, twist, χ, h, hN, hκ'⟩ := hκ
  have hl : T.numLeaves = 0 := hS.2
  have hsc : SimplyConnectedSpace ↥((⋃ v, T.node v) ∪ ⋃ e, T.edge e) := hT.2
  let par : Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes × Fin 3 →
      Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes × Fin 3 :=
    fun x => ends.symm ((ends x).1, !(ends x).2)
  have hpar : ∀ x, (ends (par x)).1 = (ends x).1 ∧ par x ≠ x := fun x => by
    refine ⟨by simp [par], fun e => ?_⟩
    have := congrArg (fun y => (ends y).2) e
    simp [par] at this
  have hparuniq : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → y = par x := fun x y hne he =>
    (eq_or_eq_of_ends_fst_eq (hpar x).2.symm (hpar x).1 he.symm).resolve_left fun e => hne e.symm
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  let S : PlaceSystem o (Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes × Fin 3)
      (Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes) :=
    { con := endConstituent
      slot := endSlot
      partner := par
      twist := fun x => twist (ends x).1
      chart := fun x p => χ (endConstituent x) (slotRot (endSlot x) p)
      partner_partner := fun x => by simp [par]
      twist_partner := fun x => by simp [par]
      eq_of_slot := fun x y h1 h2 => eq_of_endConstituent_eq_of_endSlot_eq h1 h2
      bridge := fun x => by
        refine ⟨fun c => if Relation.EqvGen
          (fun i j => (cutPiece χ T.node ends (ends x).1 i ∩
            cutPiece χ T.node ends (ends x).1 j).Nonempty)
          (cutPieceIndex c) (Sum.inl (ends.symm ((ends x).1, false))) then (0 : ℝ) else 1, ?_, ?_⟩
        · intro heq
          have htf : ∀ b, (ends x).2 = b → ends.symm ((ends x).1, b) = x ∧
              ends.symm ((ends x).1, !b) = par x := fun b hb => by
            refine ⟨by rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply], ?_⟩
            simp [par, hb]
          have hne : ¬ Relation.EqvGen
              (fun i j => (cutPiece χ T.node ends (ends x).1 i ∩
                cutPiece χ T.node ends (ends x).1 j).Nonempty)
              (cutPieceIndex (endConstituent (ends.symm ((ends x).1, true))))
              (Sum.inl (ends.symm ((ends x).1, false))) := fun h' =>
            h.not_eqvGen_cutPiece (ends x).1
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.symm _ _ (h.eqvGen_cutPieceIndex _ _)) h'))
          have hpos := h.eqvGen_cutPieceIndex (ends x).1 (ends.symm ((ends x).1, false))
          rcases hb : (ends x).2 with _ | _
          · obtain ⟨e1, e2⟩ := htf false hb
            simp only [Bool.not_false] at e2
            rw [e2] at hne
            rw [e1] at hpos hne heq
            simp [hpos, hne] at heq
          · obtain ⟨e1, e2⟩ := htf true hb
            simp only [Bool.not_true] at e2
            rw [e1, e2] at hne
            rw [e2] at hpos heq
            simp [hpos, hne] at heq
        · intro y hy hy'
          have hne : (ends y).1 ≠ (ends x).1 := fun e => hy' (hparuniq x y hy.symm e.symm)
          have hlink : Relation.EqvGen
              (fun i j => (cutPiece χ T.node ends (ends x).1 i ∩
                cutPiece χ T.node ends (ends x).1 j).Nonempty)
              (cutPieceIndex (endConstituent y)) (cutPieceIndex (endConstituent (par y))) := by
            have h0 := h.eqvGen_cutPiece_of_ne hne
            refine Relation.EqvGen.trans _ _ _ (h.eqvGen_cutPieceIndex _ _)
              (Relation.EqvGen.trans _ _ _ ?_
                (Relation.EqvGen.symm _ _ (h.eqvGen_cutPieceIndex _ _)))
            rcases hb : (ends y).2 with _ | _
            · have e1 : ends.symm ((ends y).1, false) = y := by
                rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
              have e2 : ends.symm ((ends y).1, true) = par y := by simp [par, hb]
              rwa [e1, e2] at h0
            · have e1 : ends.symm ((ends y).1, true) = y := by
                rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
              have e2 : ends.symm ((ends y).1, false) = par y := by simp [par, hb]
              rw [e1, e2] at h0
              exact Relation.EqvGen.symm _ _ h0
          refine if_congr ⟨fun h'' => ?_, fun h'' => ?_⟩ rfl rfl
          · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hlink) h''
          · exact Relation.EqvGen.trans _ _ _ hlink h''
      contMDiffOn_chart := fun x =>
        (h.1 _).comp (contDiff_slotRot _).contMDiff.contMDiffOn
          fun p hp => slotRot_mem_chartDomain x hl hp
      preservesAt_chart := fun x p hp =>
        Manifold.Orientation.PreservesAt.comp (h.2.1 _ _ (slotRot_mem_chartDomain x hl hp)).2
          (preservesAt_slotRot _ p)
          (((h.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds
            (slotRot_mem_chartDomain x hl hp))).mdifferentiableAt (by simp))
          ((contDiff_slotRot _).contMDiff.mdifferentiableAt (by simp))
      chart_mem_interior := fun x p hp => (h.2.1 _ _ (slotRot_mem_chartDomain x hl hp)).1
      chart_eq_iff := fun x y p p' hp hp' => by
        refine (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_chartDomain x hl hp)
          (slotRot_mem_chartDomain y hl hp')).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨a, b, hab, he, ha, hb, q, hq, e1, e2⟩
          obtain rfl := hparuniq a b hab he
          exact ⟨a, ha, hb, q, hq, e1, e2⟩
        · rintro ⟨z, ha, hb, q, hq, e1, e2⟩
          exact ⟨z, par z, (hpar z).2.symm, (hpar z).1.symm, ha, hb, q, hq, e1, e2⟩ }
  -- all the places form a tree set
  have hdl : ∀ d y, S.con y = Sum.inr (Sum.inl d) → y = Sum.inr (Sum.inl d) := by
    intro d y hy
    rcases y with l | d' | ⟨v, k⟩ <;> simp_all [S, endConstituent]
  obtain ⟨m, hm, hcard⟩ := S.exists_isTreeSet (C := univ) (Set.toFinite _) (by
      obtain ⟨y, hy⟩ := hT.1.nonempty
      have h1 := hT.numDiskLeaves_eq hS
      exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), mem_univ _⟩)
    (fun _ _ => mem_univ _) (fun _ _ _ _ _ => mem_univ _)
    (fun x _ y _ hyx hne => by
      rcases x with l | d | ⟨v, k⟩
      · exact (hl ▸ l).elim0
      · exact absurd (hdl d y hyx) hne
      · rcases y with l | d | ⟨v', k'⟩
        · exact (hl ▸ l).elim0
        · simp [S, endConstituent] at hyx
        · obtain rfl : v' = v := by simpa [S, endConstituent] using hyx
          obtain ⟨k'', h1, h2⟩ : ∃ k'' : Fin 3, k'' ≠ k ∧ k'' ≠ k' :=
            (show ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b by decide) k k'
          exact ⟨Sum.inr (Sum.inr (v', k'')), mem_univ _, rfl, by simpa using h1,
            by simpa using h2⟩)
    (fun U hU hne => by
      obtain ⟨-, hUp, hUc⟩ := hU
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨x, hx⟩ := hne
      have hall : ∀ c, (incidenceGraph ends).Reachable (endConstituent x) c →
          ∀ z, endConstituent z = c → z ∈ U := by
        intro c hc
        rw [SimpleGraph.reachable_iff_reflTransGen] at hc
        induction hc with
        | refl => exact fun z hz => hUc x hx z (mem_univ _) hz
        | tail _ hadj ih =>
          obtain ⟨hne', a, b, ha, hb, hab⟩ := hadj
          intro z hz
          have hbU : b ∈ U := by
            have hab' : a ≠ b := fun e => hne' (by rw [← ha, ← hb, e])
            rw [hparuniq a b hab' hab]
            exact hUp a (ih a ha)
          exact hUc b hbU z (mem_univ _) (hz.trans hb.symm)
      exact hall _ ((h.connected_incidenceGraph hT.1).preconnected _ _) y rfl)
  have hfree : {x | S.IsFree univ x} =
      range fun d : Fin T.numDiskLeaves => (Sum.inr (Sum.inl d) :
        Fin T.numLeaves ⊕ Fin T.numDiskLeaves ⊕ Fin T.numNodes × Fin 3) := by
    ext x
    constructor
    · intro hx
      rcases x with l | d | ⟨v, k⟩
      · exact (hl ▸ l).elim0
      · exact ⟨d, rfl⟩
      · exfalso
        obtain ⟨k', hk⟩ : ∃ k' : Fin 3, k' ≠ k := exists_ne k
        exact hk (by simpa using hx.2 (Sum.inr (Sum.inr (v, k'))) (mem_univ _) rfl)
    · rintro ⟨d, rfl⟩
      exact ⟨mem_univ _, fun y _ hy => hdl d y hy⟩
  rw [hfree, Set.ncard_range_of_injective (fun a b e => by simpa using e), Nat.card_fin,
    hT.numDiskLeaves_eq hS] at hcard
  obtain rfl : m = T.numNodes + 1 := by omega
  refine ⟨_, _, inferInstance, S, ends, hm, fun x t w hw => hκ' x t w hw, ?_, ?_⟩
  · rw [hN]
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c, p, hp, rfl⟩
      obtain ⟨x, rfl, q, hq, rfl⟩ := exists_slotRot_eq_of_mem_chartDomain hl hp
      exact ⟨x, q, hq, rfl⟩
    · rintro ⟨x, q, hq, rfl⟩
      exact ⟨_, _, slotRot_mem_chartDomain x hl hq, rfl⟩
  · intro x
    rcases x with l | d | ⟨v, k⟩
    · exact (hl ▸ l).elim0
    · obtain ⟨F, hF1, hF2⟩ := h.2.2.2.2.2.2.2.2.2 d
      refine ⟨F, hF1, Or.inl ⟨mem_univ _, fun y _ hy => hdl d y hy⟩, fun p hp => ?_⟩
      show χ (Sum.inr (Sum.inl d)) (slotRot 0 p) ∈ γ ↔ p.2 ∈ F
      rw [slotRot_zero]
      exact hF2 p hp
    · refine ⟨∅, fun ζ hζ => absurd hζ (Finset.notMem_empty _), Or.inr rfl, fun p hp =>
        iff_of_false (h.2.2.2.2.2.2.2.2.1 v _ ?_) (Finset.notMem_empty _)⟩
      exact slotRot_mem_chartDomain (Sum.inr (Sum.inr (v, k))) hl hp

end Clasper
