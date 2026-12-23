/-
Pictures of all branches of a tree of places, from pictures of edges and of nodes.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchNode
import Canon.Lemmas.Clasper.RootedSlab.NodePicture

/-!
# Pictures of branches by recursion over the tree

A branch with a node at the far end of the edge of its root is made of the root, the place at the
node opposite to it and the branches at the other two places of the node.  So pictures of branches
over free ends and a way to join two pictures at a node give pictures of all branches of a tree,
of the degree of the number of free places beyond the root.

## Main results

* `Clasper.RootedSlab.IsRootPicture.reindex`: pictures do not depend on the indexing.
* `Clasper.TreeSurgery.PlaceSystem.HasBranchPicture.node`: joining two branches at a node.
* `Clasper.TreeSurgery.PlaceSystem.hasBranchPicture_of_isFree`: the recursion.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper

namespace RootedSlab

/-- A rooted picture does not depend on the indexing of its tubes. -/
theorem IsRootPicture.reindex {ι ι' : Type*} {k : ℕ} {τ : ι → ℝ × ℂ → ℝ × ℂ} {r : ι} {Z : Set ℂ}
    {f : ℝ × ℂ → ℝ × ℂ} (h : IsRootPicture k τ r Z f) (e : ι' ≃ ι) :
    IsRootPicture k (fun x => τ (e x)) (e.symm r) Z f where
  exchange := by
    obtain ⟨ν, T, hT, hc⟩ := h.exchange
    exact ⟨_, T, hT.reindex e, hc⟩
  root := by rw [e.apply_symm_apply]; exact h.root
  branch x hx := h.branch (e x) fun he => hx (by rw [← he, e.symm_apply_apply])
  finite := h.finite
  subset_band := h.subset_band
  avoid x := h.avoid (e x)
  congruent := h.congruent
  isotopic := h.isotopic

end RootedSlab

namespace TreeSurgery.PlaceSystem

open RootedSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
  {ι V : Type*} [Finite ι] {S : PlaceSystem o ι V} {L : Set M} {F : ι → Finset ℂ}

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] [Finite ι] in
/-- The places of a node at the far end of an edge which is not free. -/
theorem IsTreeSet.exists_nodePlaces {k : ℕ} (hC : S.IsTreeSet univ k) {x : ι}
    (hx : ¬ S.IsFree univ (S.partner x)) :
    ∃ pl, S.IsNodePlaces pl ∧ pl 0 = S.partner x := by
  choose w _ hw hs using fun j : Fin 3 =>
    hC.exists_slot _ (mem_univ _) hx (S.slot (S.partner x) + j)
  have h0 : w 0 = S.partner x := S.eq_of_slot _ _ (hw 0) (by rw [hs 0, add_zero])
  exact ⟨w, fun j => ⟨by rw [hw j, h0], by rw [hs j, h0]⟩, h0⟩

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] [Finite ι] in
/-- The places at the node, with the slots, are all of its places. -/
theorem IsNodePlaces.exists_eq {pl : Fin 3 → ι} (h : S.IsNodePlaces pl) {w : ι}
    (hw : S.con w = S.con (pl 0)) : ∃ j, w = pl j :=
  ⟨S.slot w - S.slot (pl 0), S.eq_of_slot _ _ (hw.trans (h _).1.symm)
    (by rw [(h _).2, add_sub_cancel])⟩

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] [Finite ι] in
/-- Different slots of a node carry different places. -/
theorem IsNodePlaces.injective {pl : Fin 3 → ι} (h : S.IsNodePlaces pl) : Injective pl :=
  fun j k e => by
    have := congrArg S.slot e
    rw [(h j).2, (h k).2] at this
    exact add_left_cancel this

/-- The places of a branch with a node at the far end of the edge of its root. -/
def nodePlace {x : ι} {pl : Fin 3 → ι} (h : S.IsNodePlaces pl) (h0 : pl 0 = S.partner x) :
    Option (Option (S.branch (pl 1) ⊕ S.branch (pl 2))) → S.branch x
  | none => ⟨x, S.self_mem_branch x⟩
  | some none => ⟨pl 0, Or.inr (h0 ▸ Relation.ReflTransGen.refl)⟩
  | some (some (.inl y)) => ⟨y, Or.inr (by
      rcases y.2 with hy | hy
      · rw [show (y : ι) = pl 1 from hy, (h 1).1, h0]
        exact Relation.ReflTransGen.refl
      · exact (S.side_subset (by rw [(h 1).1, h0])
          fun e => absurd (h.injective (e.trans h0.symm)) (by decide)).subset hy)⟩
  | some (some (.inr y)) => ⟨y, Or.inr (by
      rcases y.2 with hy | hy
      · rw [show (y : ι) = pl 2 from hy, (h 2).1, h0]
        exact Relation.ReflTransGen.refl
      · exact (S.side_subset (by rw [(h 2).1, h0])
          fun e => absurd (h.injective (e.trans h0.symm)) (by decide)).subset hy)⟩

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] [Finite ι] in
/-- A branch with a node at the far end of the edge of its root consists of the root, the place
opposite and the branches at the other two places of the node. -/
theorem bijective_nodePlace {x : ι} {pl : Fin 3 → ι} (h : S.IsNodePlaces pl)
    (h0 : pl 0 = S.partner x) : Bijective (nodePlace h h0) := by
  have hcon : ∀ j, S.con (pl j) = S.con (S.partner x) := fun j => by rw [(h j).1, h0]
  have hne : ∀ j : Fin 3, j ≠ 0 → pl j ≠ S.partner x := fun j hj e =>
    hj (h.injective (e.trans h0.symm))
  have hsub : ∀ j : Fin 3, j ≠ 0 → ∀ y, y ∈ S.branch (pl j) → S.con y ∈ S.side x ∧ y ≠ pl 0 ∧
      (y = pl j ∨ S.con y ∈ S.side (pl j)) := by
    intro j hj y hy
    refine ⟨?_, fun e => ?_, hy⟩
    · rcases hy with rfl | hy
      · exact (hcon j).symm ▸ Relation.ReflTransGen.refl
      · exact (S.side_subset (hcon j) (hne j hj)).subset hy
    · subst e
      rcases hy with e | hy
      · exact hj (h.injective e.symm)
      · exact S.con_notMem_side (pl j) ((h j).1.symm ▸ hy)
  have hd : ∀ {y}, y ∈ S.branch (pl 1) → y ∈ S.branch (pl 2) → False := by
    intro y h1 h2
    rcases h1 with rfl | h1
    · rcases h2 with e | h2
      · exact absurd (h.injective e) (by decide)
      · exact S.con_notMem_side (pl 2) ((hcon 2).trans (hcon 1).symm ▸ h2)
    · rcases h2 with rfl | h2
      · exact S.con_notMem_side (pl 1) ((hcon 1).trans (hcon 2).symm ▸ h1)
      · exact disjoint_left.1 (disjoint_side ((hcon 1).trans (hcon 2).symm)
          (h.injective.ne (by decide))) h1 h2
  have hx : ∀ j : Fin 3, j ≠ 0 → x ∉ S.branch (pl j) := fun j hj hm =>
    S.con_notMem_side x (hsub j hj x hm).1
  have hx0 : x ≠ pl 0 := fun e => S.partner_ne x (h0.symm.trans e.symm)
  constructor
  · have n1 : ∀ (j : Fin 3), j ≠ 0 → ∀ (y : S.branch (pl j)), (y : ι) ≠ x ∧ (y : ι) ≠ pl 0 :=
      fun j hj y => ⟨fun e => hx j hj (by rw [← e]; exact y.2), (hsub j hj _ y.2).2.1⟩
    have n2 : ∀ (y : S.branch (pl 1)) (z : S.branch (pl 2)), (y : ι) ≠ z :=
      fun y z e => hd y.2 (by rw [e]; exact z.2)
    have m1 := n1 1 (by decide)
    have m2 := n1 2 (by decide)
    rintro (_ | _ | y | y) (_ | _ | z | z) e
    · rfl
    · exact absurd (congrArg Subtype.val e) hx0
    · exact absurd (congrArg Subtype.val e).symm (m1 z).1
    · exact absurd (congrArg Subtype.val e).symm (m2 z).1
    · exact absurd (congrArg Subtype.val e).symm hx0
    · rfl
    · exact absurd (congrArg Subtype.val e).symm (m1 z).2
    · exact absurd (congrArg Subtype.val e).symm (m2 z).2
    · exact absurd (congrArg Subtype.val e) (m1 y).1
    · exact absurd (congrArg Subtype.val e) (m1 y).2
    · have e' : (y : ι) = z := congrArg (fun w : S.branch x => (w : ι)) e
      rw [Subtype.ext e']
    · exact absurd (congrArg Subtype.val e) (n2 y z)
    · exact absurd (congrArg Subtype.val e) (m2 y).1
    · exact absurd (congrArg Subtype.val e) (m2 y).2
    · exact absurd (congrArg Subtype.val e).symm (n2 z y)
    · have e' : (y : ι) = z := congrArg (fun w : S.branch x => (w : ι)) e
      rw [Subtype.ext e']
  · rintro ⟨y, rfl | hy⟩
    · exact ⟨none, rfl⟩
    · rcases mem_side_node hy with hc | ⟨w, hw, hw', hcw⟩
      · obtain ⟨j, rfl⟩ := h.exists_eq (hc.trans (by rw [h0]))
        fin_cases j
        · exact ⟨some none, rfl⟩
        · exact ⟨some (some (.inl ⟨pl 1, S.self_mem_branch _⟩)), rfl⟩
        · exact ⟨some (some (.inr ⟨pl 2, S.self_mem_branch _⟩)), rfl⟩
      · obtain ⟨j, rfl⟩ := h.exists_eq (hw.trans (by rw [h0]))
        fin_cases j
        · exact absurd h0 hw'
        · exact ⟨some (some (.inl ⟨y, Or.inr hcw⟩)), rfl⟩
        · exact ⟨some (some (.inr ⟨y, Or.inr hcw⟩)), rfl⟩

/-- **Joining two branches at a node.**  Pictures of the branches at two places of a node and a
rooted picture of their join, with the squeeze of a node, give a picture of the branch into the
node. -/
theorem HasBranchPicture.node {x : ι} (hF : ∀ ζ ∈ F x, ‖ζ‖ < 1 / 2)
    (hfree : ∀ y, S.IsFree univ y ∨ F y = ∅)
    (hL : ∀ y, ∀ q ∈ diskLeafDomain, S.chart y q ∈ L ↔ q.2 ∈ F y)
    {pl : Fin 3 → ι} (h : S.IsNodePlaces pl) (h0 : pl 0 = S.partner x) {a b : ℕ}
    (ha : S.HasBranchPicture L F (pl 1) a) (hb : S.HasBranchPicture L F (pl 2) b)
    {σ : ℂ → ℂ} (hσband : MapsTo σ nodeContent band)
    (hσiso : ∀ C : Set ℂ, IsCompact C → C ⊆ nodeContent →
      ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ nodePlane ∧
        (∀ z : ℂ, z.re ≤ 306 / 100 → ψ.toFun 1 z = z) ∧ EqOn (ψ.toFun 1) σ C)
    (hjoin : ∀ (τA : S.branch (pl 1) → ℝ × ℂ → ℝ × ℂ) (rA : S.branch (pl 1)) (ZA : Set ℂ)
      (fA : ℝ × ℂ → ℝ × ℂ) (τB : S.branch (pl 2) → ℝ × ℂ → ℝ × ℂ) (rB : S.branch (pl 2))
      (ZB : Set ℂ) (fB : ℝ × ℂ → ℝ × ℂ), IsRootPicture a τA rA ZA fA →
      IsRootPicture b τB rB ZB fB → ∃ f,
        IsRootPicture (a + b) (nodeTubes σ (S.twist x) τA τB) none
          (nodeLines σ (S.twist x) ZA ZB) f) :
    S.HasBranchPicture L F x (a + b) := by
  obtain ⟨τa, Za, fa, Ψa, hRa, hsa, hta, hca⟩ := ha
  obtain ⟨τb, Zb, fb, Ψb, hRb, hsb, htb, hcb⟩ := hb
  obtain ⟨f, hf⟩ := hjoin τa _ Za fa τb _ Zb fb hRa hRb
  have hlow : ∀ {A : Type _} {n : ℕ} {τ : A → ℝ × ℂ → ℝ × ℂ} {r : A} {Z : Set ℂ}
      {g : ℝ × ℂ → ℝ × ℂ}, IsRootPicture n τ r Z g →
      ∀ y t (w : ℂ), ‖w‖ < 1 → |(τ y (t, w)).1| ≤ 95 / 100 :=
    fun hR y t w hw => by
      obtain ⟨ν, T, hT, hc⟩ := hR.exchange
      exact (hc (hT.tube_mem y t w hw)).1.le
  obtain ⟨Ψ, hs, h1, h2, h3, h4, h5⟩ := exists_nodeIsotopy hF hfree hL h h0 hσband hσiso
    hRa.root hRa.branch (hlow hRa) hRa.finite hRa.subset_band hsa hta hca
    hRb.root hRb.branch (hlow hRb) hRb.finite hRb.subset_band hsb htb hcb
  set e := (Equiv.ofBijective _ (bijective_nodePlace h h0)).symm with he
  refine ⟨fun y => nodeTubes σ (S.twist x) τa τb (e y), nodeLines σ (S.twist x) Za Zb, f, Ψ,
    ?_, hs, fun y t w hw => ?_, h5⟩
  · convert hf.reindex e using 1
    rw [he, Equiv.symm_symm]
    rfl
  · obtain ⟨z, rfl⟩ := (bijective_nodePlace h h0).2 y
    have hez : e (nodePlace h h0 z) = z := by
      rw [he]
      exact (Equiv.ofBijective _ (bijective_nodePlace h h0)).symm_apply_apply z
    simp only [hez]
    rcases z with _ | _ | z | z
    · exact h1 t w hw
    · exact h2 t w hw
    · exact h3 z t w hw
    · exact h4 z t w hw

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
/-- **Pictures of the branches of a tree of places.**  If branches over free ends have pictures
of degree one and two pictures of positive degree join at a node, then the branch at a free place
of a tree of degree `k` has a picture of degree `k`. -/
theorem hasBranchPicture_of_isFree {k : ℕ} (hC : S.IsTreeSet univ k)
    (hedge : ∀ x, S.IsFree univ (S.partner x) → S.HasBranchPicture L F x 1)
    (hnode : ∀ (x : ι) (pl : Fin 3 → ι) (a b : ℕ), S.IsNodePlaces pl → pl 0 = S.partner x →
      1 ≤ a → 1 ≤ b → S.HasBranchPicture L F (pl 1) a → S.HasBranchPicture L F (pl 2) b →
      S.HasBranchPicture L F x (a + b))
    {p : ι} (hp : S.IsFree univ p) : S.HasBranchPicture L F p k := by
  suffices key : ∀ n x, {y | S.con y ∈ S.side x}.ncard = n →
      1 ≤ {y | S.IsFree univ y ∧ S.con y ∈ S.side x}.ncard ∧
        S.HasBranchPicture L F x {y | S.IsFree univ y ∧ S.con y ∈ S.side x}.ncard by
    have := (key _ p rfl).2
    rwa [hC.ncard_free_side hp] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn
  by_cases hx : S.IsFree univ (S.partner x)
  · have hset : {y | S.IsFree univ y ∧ S.con y ∈ S.side x} = {S.partner x} := by
      rw [side_eq_of_isFree hx]
      ext y
      exact ⟨fun hy => hx.2 y (mem_univ y) hy.2, fun e => ⟨e ▸ hx, congrArg S.con e⟩⟩
    rw [hset, ncard_singleton]
    exact ⟨le_rfl, hedge x hx⟩
  obtain ⟨pl, hpl, h0⟩ := hC.exists_nodePlaces hx
  have hcon : ∀ j, S.con (pl j) = S.con (S.partner x) := fun j => by rw [(hpl j).1, h0]
  have hne : ∀ j : Fin 3, j ≠ 0 → pl j ≠ S.partner x := fun j hj e =>
    hj (hpl.injective (e.trans h0.symm))
  have hlt : ∀ j : Fin 3, j ≠ 0 →
      {y | S.con y ∈ S.side (pl j)}.ncard < n := fun j hj => by
    rw [← hn]
    refine ncard_lt_ncard ⟨fun y hy => (S.side_subset (hcon j) (hne j hj)).subset hy, fun hsub =>
      S.con_notMem_side (pl j) ?_⟩ (Set.toFinite _)
    rw [hcon j]
    exact hsub (a := S.partner x) Relation.ReflTransGen.refl
  rw [ncard_free_side_add (hcon 1) (hcon 2) (hne 1 (by decide)) (hne 2 (by decide))
    (hpl.injective.ne (by decide)) fun w hw => by
      obtain ⟨j, rfl⟩ := hpl.exists_eq (hw.trans (by rw [h0]))
      fin_cases j
      · exact Or.inl h0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)]
  obtain ⟨ha1, ha⟩ := ih _ (hlt 1 (by decide)) (pl 1) rfl
  obtain ⟨hb1, hb⟩ := ih _ (hlt 2 (by decide)) (pl 2) rfl
  exact ⟨ha1.trans (Nat.le_add_right _ _), hnode x pl _ _ hpl h0 ha1 hb1 ha hb⟩

end TreeSurgery.PlaceSystem

end Clasper
