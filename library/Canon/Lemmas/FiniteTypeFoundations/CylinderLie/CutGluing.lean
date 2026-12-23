/-
Trees of cuts glued into the linking of their frames.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutValues
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormTrees
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FrameLinking
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TripodGluing

/-!
# Trees of cuts glued into the linking of their frames

A tree with one leg at each leaf, glued into the struts of the linking numbers of the leaves,
gives a graph whose edges are those of the tree and those of the linking.  So a cut of a coloured
graph, with each leg at a leaf round the arc of its colour or clasped with the other half of its
edge, gives back the graph.

## Main results

* `FiniteTypeFoundations.JacobiSeries.pairing_graph_struts`: a graph glued into struts.
* `FiniteTypeFoundations.CylinderLie.pairing_cut`: the tree of a cut in its frame.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

variable {C D : Type} [Fintype C] [Fintype D]

/-- Struts pushed along an injection of colours. -/
theorem recolour_strutsOfMatrix_of_injective {f : C → D} (hf : Function.Injective f)
    (A : Matrix C C ℚ) (B : Matrix D D ℚ) (hin : ∀ i j, B (f i) (f j) = A i j)
    (hout : ∀ x y, (x ∉ Set.range f ∨ y ∉ Set.range f) → B x y = 0) :
    recolour ℚ f (strutsOfMatrix ℚ A) = strutsOfMatrix ℚ B := by
  simp only [strutsOfMatrix, map_sum, map_smul, recolour_strut]
  refine Fintype.sum_of_injective f hf _ _ (fun x hx => Finset.sum_eq_zero fun y _ => by
    rw [hout x y (Or.inl hx), zero_smul]) fun i => ?_
  refine Fintype.sum_of_injective f hf _ _ (fun y hy => by
    rw [hout (f i) y (Or.inr hy), zero_smul]) fun j => ?_
  rw [hin]

/-- The struts of a sum of matrices. -/
theorem strutsOfMatrix_add (A B : Matrix C C ℚ) :
    strutsOfMatrix ℚ (A + B) = strutsOfMatrix ℚ A + strutsOfMatrix ℚ B := by
  simp only [strutsOfMatrix, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

end DiagramSpace

namespace JacobiSeries

variable {C H L : Type} [Fintype C] [DecidableEq C] [Fintype H] [DecidableEq H] [Fintype L]
  [DecidableEq L]

/-- **A graph with one leg at each of the glued colours, glued into struts**, gives the graph
wired by the struts and by the edges of the graph. -/
theorem pairing_graph_struts {p r r' : ℕ} (D : Diagram (Fin p) H) (G : Diagram (Fin p) L)
    (col : L → C) (sl : H → Fin p × Fin 3) (hsl : ∀ l, D.pair (Sum.inr l) = Sum.inl (sl l))
    (hG : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s) (A : Matrix C C ℚ)
    (X : Matrix (C ⊕ H) (C ⊕ H) ℚ)
    (hin : ∀ x y, wiringStruts A G col (Sum.map id sl x) (Sum.map id sl y) =
      X x y + Matrix.fromBlocks 0 0 0 (halfWeight (DiagramSpace.edgeWeight D))
        (Sum.map id sl x) (Sum.map id sl y))
    (hout : ∀ x y, (x ∉ Set.range (Sum.map id sl) ∨ y ∉ Set.range (Sum.map id sl)) →
      wiringStruts A G col x y =
        Matrix.fromBlocks 0 0 0 (halfWeight (DiagramSpace.edgeWeight D)) x y)
    (hD : DiagramSpace.of ℚ D (Sum.inr : H → Empty ⊕ H) ∈ DiagramSpace.degreePart ℚ _ r)
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ C r') :
    pairing ℚ C Empty H (expStruts ℚ X) (GradedCompletion.ofHomogeneous _ r ⟨_, hD⟩) =
      recolour ℚ Sum.inl (expStruts ℚ A * GradedCompletion.ofHomogeneous _ r' ⟨_, hr⟩) := by
  classical
  have hP : DiagramSpace.of ℚ (Diagram.tripods (Fin p))
      (Sum.inr : Fin p × Fin 3 → Empty ⊕ Fin p × Fin 3) ∈ DiagramSpace.degreePart ℚ _ (2 * p) :=
    DiagramSpace.of_mem_degreePart _ _ (by simp; omega)
  have hinj : Function.Injective sl := fun l l' e => Sum.inr_injective
    (D.pair_injective ((hsl l).trans ((congrArg Sum.inl e).trans (hsl l').symm)))
  set E : Matrix (C ⊕ Fin p × Fin 3) (C ⊕ Fin p × Fin 3) ℚ :=
    Matrix.fromBlocks 0 0 0 (halfWeight (DiagramSpace.edgeWeight D)) with hE
  have h0 : ∀ {T : Type} (a : DiagramSpace.degreePart ℚ T 1), GradedCompletion.component _ 0
      (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ T) 1 a) = 0 := fun a => by
    rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one]
  have hW : recolour ℚ Sum.inr (expStruts ℚ (halfWeight (DiagramSpace.edgeWeight D))) *
      recolour ℚ (Sum.map id sl) (expStruts ℚ X) = expStruts ℚ (wiringStruts A G col) := by
    simp only [expStruts, recolour_exp_ofHomogeneous]
    rw [← GradedCompletion.exp_add (h0 _) (h0 _) (Commute.all _ _), ← map_add]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    show DiagramSpace.recolour ℚ Sum.inr _ + DiagramSpace.recolour ℚ (Sum.map id sl) _ = _
    have h1 : DiagramSpace.recolour ℚ (Sum.inr : Fin p × Fin 3 → C ⊕ Fin p × Fin 3)
        (DiagramSpace.strutsOfMatrix ℚ (halfWeight (DiagramSpace.edgeWeight D))) =
          DiagramSpace.strutsOfMatrix ℚ E := by
      refine DiagramSpace.recolour_strutsOfMatrix_of_injective Sum.inr_injective _ E
        (fun i j => rfl) fun x y h => ?_
      rcases x with x | x <;> rcases y with y | y
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨x, rfl⟩ (h.resolve_right fun hy => hy ⟨y, rfl⟩)
    rw [h1, DiagramSpace.recolour_strutsOfMatrix_of_injective
        (Function.injective_id.sumMap hinj) X (wiringStruts A G col - E)
        (fun x y => by rw [Matrix.sub_apply, hin]; ring)
        (fun x y h => by rw [Matrix.sub_apply, hout x y h, sub_self]),
      ← DiagramSpace.strutsOfMatrix_add, add_sub_cancel]
  rw [← pairing_tripods_mul D sl hsl (expStruts ℚ X) hP hD, hW, pairing_tripods A G col hG hr hP]

end JacobiSeries

namespace CylinderLie

open Jacobi.Diagram CutTree

variable {g k : ℕ} {L C : Type} [Fintype L] [DecidableEq L]

/-- **The tree of a cut in its frame gives the graph back.** -/
theorem pairing_cut {n : ℕ} [NeZero k] {G : Diagram (Fin k) L} (col : L → Fin g ⊕ Fin g)
    (hG : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s) {D : Diagram (Fin k) (L ⊕ C × Bool)}
    (hc : D.Connected) (hcut : IsCut G D) (e : L ⊕ C × Bool ≃ Fin n) {r r' : ℕ}
    (hD : DiagramSpace.of ℚ (D.map (Equiv.sumCongr (Equiv.refl (Fin k × Fin 3)) e))
      (Sum.inr : Fin n → Empty ⊕ Fin n) ∈ DiagramSpace.degreePart ℚ _ r)
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g) r') :
    JacobiSeries.pairing ℚ (Fin g ⊕ Fin g) Empty (Fin n)
        (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • (siteMatrix
          (cutPlaces LeafSite.colour (fun a => .pair a true) col e)).map (Int.cast : ℤ → ℚ)))
        (GradedCompletion.ofHomogeneous _ r ⟨_, hD⟩) =
      JacobiSeries.recolour ℚ Sum.inl
        (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) •
            (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
              (Int.cast : ℤ → ℚ)) *
          GradedCompletion.ofHomogeneous _ r' ⟨_, hr⟩) := by
  classical
  set D' := D.map (Equiv.sumCongr (Equiv.refl (Fin k × Fin 3)) e) with hD'
  choose q hq using exists_pair_leg_eq_inl hc
  have hsl : ∀ i, D'.pair (Sum.inr i) = Sum.inl (q (e.symm i)) := fun i => by
    obtain ⟨m, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply, hD', show (Sum.inr (e m) : HalfEdge (Fin k) (Fin n)) =
      Equiv.sumCongr (Equiv.refl (Fin k × Fin 3)) e (Sum.inr m) from rfl, map_pair_apply, hq]
    rfl
  -- the partner in the graph of a slot
  have hslot : ∀ s, (∀ m, q m ≠ s) → ∀ t, G.pair (Sum.inl s) = Sum.inl t ↔
      D.pair (Sum.inl s) = Sum.inl t := fun s hs => by
    obtain ⟨u, hu⟩ : ∃ u, D.pair (Sum.inl s) = Sum.inl u := by
      rcases h : D.pair (Sum.inl s) with u | m
      · exact ⟨u, rfl⟩
      · exact absurd (Sum.inl_injective (β := L ⊕ C × Bool)
          ((hq m).symm.trans (by rw [← h, D.pair_pair]))) (hs m)
    have hGs : G.pair (Sum.inl s) = Sum.inl u := by
      have h := hcut (Sum.inl s)
      rw [show keep (C × Bool) (Sum.inl s : HalfEdge (Fin k) L) = Sum.inl s from rfl, hu] at h
      rcases hg : G.pair (Sum.inl s) with v | l <;> rw [hg] at h <;>
        simp [keep, glued] at h ⊢
      exact h
    exact fun t => by simp [hGs, hu]
  have hleg : ∀ l, G.pair (Sum.inl (q (Sum.inl l))) = Sum.inr l := fun l => by
    have h := hcut (Sum.inl (q (Sum.inl l)))
    rw [show keep (C × Bool) (Sum.inl (q (Sum.inl l)) : HalfEdge (Fin k) L) =
      Sum.inl (q (Sum.inl l)) from rfl, show D.pair (Sum.inl (q (Sum.inl l))) =
        Sum.inr (Sum.inl l) by rw [← hq, D.pair_pair]] at h
    rcases hg : G.pair (Sum.inl (q (Sum.inl l))) with v | l' <;> rw [hg] at h <;>
      simp [keep, glued] at h ⊢
    exact h
  have hend : ∀ c b, G.pair (Sum.inl (q (Sum.inr (c, b)))) =
      Sum.inl (q (Sum.inr (c, !b))) := fun c b => by
    have h := hcut (Sum.inl (q (Sum.inr (c, b))))
    rw [show keep (C × Bool) (Sum.inl (q (Sum.inr (c, b))) : HalfEdge (Fin k) L) =
      Sum.inl (q (Sum.inr (c, b))) from rfl, show D.pair (Sum.inl (q (Sum.inr (c, b)))) =
        Sum.inr (Sum.inr (c, b)) by rw [← hq, D.pair_pair],
      show glued D (Sum.inr (Sum.inr (c, b))) = D.pair (Sum.inr (Sum.inr (c, !b))) from rfl,
      hq] at h
    rcases hg : G.pair (Sum.inl (q (Sum.inr (c, b)))) with v | l <;> rw [hg] at h <;>
      simp [keep] at h ⊢
    exact h
  have hqinj : Function.Injective q := fun m m' h => Sum.inr_injective
    (D.pair_injective ((hq m).trans ((congrArg Sum.inl h).trans (hq m').symm)))
  have hDq : ∀ m t, D.pair (Sum.inl (q m)) ≠ Sum.inl t := fun m t h => by
    rw [show D.pair (Sum.inl (q m)) = Sum.inr m by rw [← hq, D.pair_pair]] at h
    exact Sum.inr_ne_inl h
  have hw : ∀ s t, DiagramSpace.edgeWeight D' s(s, t) =
      if D.pair (Sum.inl s) = Sum.inl t then 1 else 0 := fun s t => by
    simp only [DiagramSpace.edgeWeight, Sym2.lift_mk, hD',
      show (Sum.inl s : HalfEdge (Fin k) (Fin n)) =
        Equiv.sumCongr (Equiv.refl (Fin k × Fin 3)) e (Sum.inl s) from rfl, map_pair_apply]
    refine if_congr ?_ rfl rfl
    rcases D.pair (Sum.inl s) with u | u <;> simp
  have hwG : ∀ s t, DiagramSpace.edgeWeight G s(s, t) =
      if G.pair (Sum.inl s) = Sum.inl t then 1 else 0 := fun _ _ => rfl
  have hleafC : ∀ (m : L ⊕ C × Bool) (x : Fin g ⊕ Fin g),
      siteLinking (e m) (cutPlaces LeafSite.colour (fun a => .pair a true) col e (e m))
          (.inl x) = if (G.pair (Sum.inl (q m))).map id col = Sum.inr x then 1 else 0 := by
    rintro (l | ⟨c, b⟩) x
    · simp only [cutPlaces, e.symm_apply_apply, hleg, Sum.map_inr, Sum.inr.injEq]
      rcases col l with i | i <;>
        simp [LeafSite.colour, siteLinking, Pi.single_apply, eq_comm]
    · simp [cutPlaces, siteLinking, hend]
  have hleafH : ∀ m m' : L ⊕ C × Bool,
      siteLinking (e m) (cutPlaces LeafSite.colour (fun a => .pair a true) col e (e m))
          (.inr (e m')) = if G.pair (Sum.inl (q m)) = Sum.inl (q m') then 1 else 0 := by
    rintro (l | ⟨c, b⟩) m'
    · simp only [cutPlaces, e.symm_apply_apply, hleg]
      rcases col l with i | i <;> simp [LeafSite.colour, siteLinking]
    · simp [cutPlaces, siteLinking, hend, Pi.single_apply, hqinj.eq_iff, eq_comm]
  refine JacobiSeries.pairing_graph_struts D' G col (fun i => q (e.symm i)) hsl hG _ _
    (fun x y => ?_) (fun x y h => ?_) hD hr
  · rcases x with x | i <;> rcases y with y | j
    · simp [JacobiSeries.wiringStruts, siteMatrix]
    · obtain ⟨m, rfl⟩ := e.surjective j
      simp [JacobiSeries.wiringStruts, siteMatrix, hleafC, apply_ite]
    · obtain ⟨m, rfl⟩ := e.surjective i
      simp [JacobiSeries.wiringStruts, siteMatrix, hleafC, apply_ite]
    · obtain ⟨m, rfl⟩ := e.surjective i
      obtain ⟨m', rfl⟩ := e.surjective j
      simp [JacobiSeries.wiringStruts, siteMatrix, hleafH, JacobiSeries.halfWeight, hw, hwG,
        hDq, apply_ite]
  · have hnot : ∀ s, (Sum.inr s : (Fin g ⊕ Fin g) ⊕ Fin k × Fin 3) ∉
        Set.range (Sum.map id fun i => q (e.symm i)) → ∀ m, q m ≠ s := fun s hs m h =>
      hs ⟨Sum.inr (e m), by simp [h]⟩
    have hsym : ∀ s t, DiagramSpace.edgeWeight G s(s, t) = DiagramSpace.edgeWeight D' s(s, t) →
        (1 / 2 : ℚ) * DiagramSpace.edgeWeight G s(s, t) =
          1 / 2 * DiagramSpace.edgeWeight D' s(s, t) := fun _ _ h => congrArg _ h
    rcases x with x | s <;> rcases y with y | t
    · simp at h
    · have ht := hnot t (h.resolve_left (by simp))
      obtain ⟨u, hu⟩ : ∃ u, G.pair (Sum.inl t) = Sum.inl u := by
        rcases hd : D.pair (Sum.inl t) with u | m
        · exact ⟨u, (hslot t ht u).mpr hd⟩
        · exact absurd (Sum.inl_injective (β := L ⊕ C × Bool)
            ((hq m).symm.trans (by rw [← hd, D.pair_pair]))) (ht m)
      simp [JacobiSeries.wiringStruts, hu]
    · have hs := hnot s (h.resolve_right (by simp))
      obtain ⟨u, hu⟩ : ∃ u, G.pair (Sum.inl s) = Sum.inl u := by
        rcases hd : D.pair (Sum.inl s) with u | m
        · exact ⟨u, (hslot s hs u).mpr hd⟩
        · exact absurd (Sum.inl_injective (β := L ⊕ C × Bool)
            ((hq m).symm.trans (by rw [← hd, D.pair_pair]))) (hs m)
      simp [JacobiSeries.wiringStruts, hu]
    · have key : DiagramSpace.edgeWeight G s(s, t) = DiagramSpace.edgeWeight D' s(s, t) := by
        rcases h with hs | ht
        · rw [hw, hwG]
          exact if_congr (hslot s (hnot s hs) t) rfl rfl
        · rw [Sym2.eq_swap, hw, hwG]
          exact if_congr (hslot t (hnot t ht) s) rfl rfl
      simp [JacobiSeries.wiringStruts, JacobiSeries.halfWeight, key]

end CylinderLie

end FiniteTypeFoundations

end
