/-
The standard arc tables are those of diagrams in the plane.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.ExampleCodes

/-!
# Planarity of the standard arc tables

The arc tables of `Canon/Lemmas/Diagram/ExampleCodes.lean` that belong to diagrams in the plane
satisfy Euler's formula.  The instances recorded here let a code with these arcs be written as a
`Diagram.PD` with its seven other components.  The two tables of virtual links are not planar.
For three and more crossings the faces are listed, so that the check is short
(`Diagram.isPlanarPairing_of_table`).
-/

namespace Diagram

/-- A connected table of arcs has one piece: every crossing reaches all of them in some number of
steps that is at most the number of crossings. -/
theorem pieceCount_eq_one_of_reach_eq_univ {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (c₀ : Fin n) {k : ℕ} (hk : k ≤ n) (h : ∀ c, reach edge c k = Finset.univ) :
    pieceCount edge = 1 := by
  have key : ∀ (c : Fin n) (m : ℕ), reach edge c k ⊆ reach edge c (k + m) := fun c m => by
    induction m with
    | zero => exact Finset.Subset.refl _
    | succ m ih => exact ih.trans (fun x hx => Finset.mem_union_left _ hx)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine Finset.card_eq_one.2 ⟨Finset.univ, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.2 ⟨c₀, Finset.mem_univ _, Finset.univ_subset_iff.1 (h c₀ ▸ key c₀ m)⟩
  · intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.univ_subset_iff.1 (h c ▸ key c m)

/-- A permutation has `m` cycles if its points can be labelled by `Fin m` so that the label is kept
by the permutation and each label has a point `r j` from which the others with this label are
reached: `depth` grows at each step until the return to `r j`. -/
theorem numCycles_eq_of_label {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} {m : ℕ}
    (f : α → Fin m) (r : Fin m → α) (depth : α → ℕ) (hr : ∀ j, f (r j) = j)
    (h : ∀ a, f (σ a) = f a ∧ (σ a = r (f a) ∨ depth a < depth (σ a))) : numCycles σ = m := by
  have key : ∀ (k : ℕ) (a : α), depth a = k → σ.SameCycle (r (f a)) a := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a ha
      obtain ⟨b, rfl⟩ := σ.surjective a
      obtain ⟨h1, h2 | h2⟩ := h b
      · rw [h1, ← h2]
      · rw [h1]
        exact (ih _ (ha ▸ h2) b rfl).trans (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))
  have hf : ∀ (i : ℤ) (a : α), f ((σ ^ i) a) = f a := fun i => by
    induction i using Int.induction_on with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun a => by rw [zpow_add_one, Equiv.Perm.mul_apply, ih, (h a).1]
    | pred i ih =>
      intro a
      obtain ⟨b, rfl⟩ := σ.surjective a
      rw [zpow_sub_one, Equiv.Perm.mul_apply, show σ⁻¹ (σ b) = b from σ.symm_apply_apply b, ih,
        (h b).1]
  let : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := fun a b =>
    inferInstanceAs (Decidable (σ.SameCycle a b))
  refine (Fintype.card_congr (Equiv.ofBijective (Quotient.lift f fun a b hab => ?_)
    ⟨?_, fun j => ⟨⟦r j⟧, hr j⟩⟩)).trans (Fintype.card_fin m)
  · obtain ⟨i, rfl⟩ := hab
    exact (hf i a).symm
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact Quotient.sound ((key _ a rfl).symm.trans
      ((congrArg r hab : r (f a) = r (f b)) ▸ key _ b rfl))

/-- Arcs that join all crossings to the crossing `c₀`, by ways of at most half as many steps as
there are crossings, make one piece: `step c` is the end at which the way from `c` to `c₀` starts.
-/
theorem pieceCount_eq_one_of_step {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (he : ∀ d, edge (edge d) = d) (c₀ : Fin n) (step : Fin n → ZMod 4) (depth : Fin n → ℕ)
    (h : ∀ c, 2 * depth c ≤ n ∧ (c = c₀ ∨ depth (edge (c, step c)).1 < depth c)) :
    pieceCount edge = 1 := by
  have mono : ∀ (c : Fin n) {k l : ℕ}, k ≤ l → reach edge c k ⊆ reach edge c l := fun c k l hkl => by
    induction hkl with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (fun x hx => Finset.mem_union_left _ hx)
  have one : ∀ (c : Fin n) (k : ℕ) (d : Fin n × ZMod 4), d.1 ∈ reach edge c k →
      (edge d).1 ∈ reach edge c (k + 1) := fun c k d hd =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d.1, hd, Finset.mem_image.2
      ⟨d.2, Finset.mem_univ _, rfl⟩⟩)
  have forth : ∀ (m : ℕ) (c : Fin n), depth c = m → ∀ (b : Fin n) (k : ℕ), c ∈ reach edge b k →
      c₀ ∈ reach edge b (k + m) := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hc b k hk
      obtain rfl | h1 := (h c).2
      · exact mono b (Nat.le_add_right k m) hk
      · refine mono b ?_ (ih _ (hc ▸ h1) _ rfl b (k + 1) (one b k _ hk))
        omega
  have back : ∀ (m : ℕ) (c : Fin n), depth c = m → ∀ (b : Fin n) (k : ℕ), c₀ ∈ reach edge b k →
      c ∈ reach edge b (k + m) := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hc b k hk
      obtain rfl | h1 := (h c).2
      · exact mono b (Nat.le_add_right k m) hk
      · have h2 := one b _ (edge (c, step c)) (ih _ (hc ▸ h1) _ rfl b k hk)
        rw [he] at h2
        refine mono b ?_ h2
        omega
  have all : ∀ c, reach edge c n = Finset.univ := fun c => Finset.eq_univ_iff_forall.2 fun b => by
    have h1 := back _ b rfl c _ (forth _ c rfl c 0 (Finset.mem_singleton_self c))
    exact mono c (by have := (h b).1; have := (h c).1; omega) h1
  refine Finset.card_eq_one.2 ⟨Finset.univ, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_image.2 ⟨c₀, Finset.mem_univ _, all c₀⟩, fun x hx => ?_⟩⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
  exact all c

/-- **A table of faces shows that arcs are planar.**  For the end number `4 * c + i`, the end `i` of
the crossing `c`, the list `face` holds the number of the face that the end begins, and `place` its
place on the boundary of this face, which starts at the end in the list `start`.  From every
crossing the end in the list `way` leads nearer to the first crossing, whose distance is in the list
`far`. -/
theorem isPlanarPairing_of_table {n : ℕ} [NeZero n] {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (he : ∀ d, edge (edge d) = d) (face place : List ℕ) (start : List (Fin n × ZMod 4))
    (way : List (ZMod 4)) (far : List ℕ)
    (h : (∀ c : Fin n, 2 * far.getD c 0 ≤ n ∧ (c = 0 ∨
        far.getD (edge (c, way.getD c 0)).1 0 < far.getD c 0)) ∧
      (∀ j : Fin (n + 2), face.getD (4 * ((start.getD j 0).1 : ℕ) + (start.getD j 0).2.val) 0 = j) ∧
      ∀ (c : Fin n) (i : ZMod 4), face.getD (4 * (c : ℕ) + i.val) 0 < n + 2 ∧
        face.getD (4 * ((edge (c, i)).1 : ℕ) + ((edge (c, i)).2 + 1).val) 0 =
          face.getD (4 * (c : ℕ) + i.val) 0 ∧
        (((edge (c, i)).1, (edge (c, i)).2 + 1) = start.getD (face.getD (4 * (c : ℕ) + i.val) 0) 0 ∨
          place.getD (4 * (c : ℕ) + i.val) 0 <
            place.getD (4 * ((edge (c, i)).1 : ℕ) + ((edge (c, i)).2 + 1).val) 0)) :
    IsPlanarPairing edge := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨he, ?_⟩
  rw [pieceCount_eq_one_of_step he 0 (fun c => way.getD c 0) (fun c => far.getD c 0) h1]
  exact numCycles_eq_of_label (m := n + 2)
    (fun d => ⟨face.getD (4 * (d.1 : ℕ) + d.2.val) 0, (h3 d.1 d.2).1⟩) (fun j => start.getD j 0)
    (fun d => place.getD (4 * (d.1 : ℕ) + d.2.val) 0) (fun j => Fin.ext (h2 j))
    fun d => ⟨Fin.ext (h3 d.1 d.2).2.1, (h3 d.1 d.2).2.2⟩

/-- The arcs of the standard diagram of the unknot with one crossing are planar. -/
instance isPlanarPairing_kinkEdge : Fact (IsPlanarPairing Example.kinkEdge) :=
  ⟨by decide⟩

/-- The arcs of the standard diagram of the Hopf link are planar. -/
instance isPlanarPairing_hopfEdge : Fact (IsPlanarPairing Example.hopfEdge) :=
  ⟨by decide⟩

/-- The arcs of the standard diagram of the unknot with two crossings are planar. -/
instance isPlanarPairing_twoCrossingUnknotEdge :
    Fact (IsPlanarPairing Example.twoCrossingUnknotEdge) :=
  ⟨by decide⟩

/-- The arcs of the standard diagram of the trefoil are planar. -/
instance isPlanarPairing_trefoilEdge : Fact (IsPlanarPairing Example.trefoilEdge) :=
  ⟨isPlanarPairing_of_table Example.trefoilEdge_edge
     [0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4]
     [0, 0, 0, 0, 1, 0, 2, 1, 2, 1, 1, 1]
     [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)]
     [0, 3, 1] [0, 1, 1] (by decide +kernel)⟩

/-- The arcs of the standard diagram of the figure-eight knot are planar. -/
instance isPlanarPairing_figureEightEdge : Fact (IsPlanarPairing Example.figureEightEdge) :=
  ⟨isPlanarPairing_of_table Example.figureEightEdge_edge
     [0, 1, 2, 3, 2, 4, 0, 3, 0, 4, 5, 1, 2, 1, 5, 4]
     [0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 2]
     [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 2)]
     [0, 3, 3, 0] [0, 1, 1, 1] (by decide +kernel)⟩

/-- The arcs of the standard diagram of the Whitehead link are planar. -/
instance isPlanarPairing_whiteheadEdge : Fact (IsPlanarPairing Example.whiteheadEdge) :=
  ⟨isPlanarPairing_of_table Example.whiteheadEdge_edge
     [0, 1, 2, 3, 4, 3, 2, 5, 0, 5, 2, 1, 0, 3, 4, 6, 4, 5, 0, 6]
     [0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 2, 1, 3, 1, 1, 0, 2, 1, 2, 1]
     [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (3, 3)]
     [0, 1, 3, 0, 1] [0, 1, 1, 1, 2] (by decide +kernel)⟩

/-- The arcs of the standard diagram of the knot `8_19` are planar. -/
instance isPlanarPairing_knot819Edge : Fact (IsPlanarPairing Example.knot819Edge) :=
  ⟨isPlanarPairing_of_table Example.knot819Edge_edge
     [0, 1, 2, 3, 4, 1, 0, 5, 5, 0, 6, 7, 3, 2, 8, 7, 8, 2, 5, 7, 9, 0, 3, 7, 6, 0, 9, 7, 2, 1, 4,
      5]
     [0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 0, 0, 2, 1, 0, 2, 1, 2, 2, 1, 0, 4, 1, 3, 1, 3, 1, 4, 3, 1, 1,
      1]
     [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (2, 2), (2, 3), (3, 2), (5, 0)]
     [0, 1, 0, 0, 1, 1, 1, 0] [0, 1, 2, 1, 2, 1, 2, 1] (by decide +kernel)⟩

/-- The arcs of the virtual Hopf link are not planar: they draw it on a torus. -/
theorem not_isPlanarPairing_virtualHopfEdge : ¬ IsPlanarPairing Example.virtualHopfEdge := by
  decide

/-- The arcs of the virtual trefoil are not planar: they draw it on a torus. -/
theorem not_isPlanarPairing_virtualTrefoilEdge : ¬ IsPlanarPairing Example.virtualTrefoilEdge := by
  decide

end Diagram
