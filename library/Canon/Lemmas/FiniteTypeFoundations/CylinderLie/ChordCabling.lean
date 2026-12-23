/-
Cabling and deleting strands of tree elements.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordTrees

/-!
# Cabling and deleting strands of tree elements

A map `π` from the new strands to the old ones gives a homomorphism of Drinfeld–Kohno Lie algebras
that replaces a generator by the sum of the generators over it: strands over which several new
ones lie are cabled, those over which none lies are deleted. It sends the element of a tree to
an integral combination of elements of the same tree on the new strands, each leg on one strand
over its own; in particular to zero if a leg is deleted.

## Main results

* `ChordRoot.exists_cable`: the homomorphism.
* `ChordRoot.cable_word_mem_closure`: the image of the element of a tree.
* `ChordRoot.cable_word_eq_zero`: deletion of a leg.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

section General

variable {R : Type*} [CommRing R] {X : Type*} [DecidableEq X] {Y : Type*} {𝔤 : Type*}
  [LieRing 𝔤] [LieAlgebra R 𝔤]

/-- The image of a bracketing depends on the values at its letters only. -/
theorem lift_congr {S : Finset X} {K : FreeLieAlgebra R X} (hK : Bracketing S K) {f f' : X → 𝔤}
    (h : ∀ p ∈ S, f p = f' p) : FreeLieAlgebra.lift R f K = FreeLieAlgebra.lift R f' K := by
  induction hK with
  | of p =>
    rw [FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact h p (Finset.mem_singleton_self p)
  | lie _ _ _ ihJ ihK =>
    rw [LieHom.map_lie, LieHom.map_lie, ihJ fun p hp => h p (Finset.mem_union_left _ hp),
      ihK fun p hp => h p (Finset.mem_union_right _ hp)]

/-- The choices of one element for each letter of a set. -/
def choices (fib : X → Finset Y) (g : X → Y → 𝔤) (S : Finset X) (K : FreeLieAlgebra R X) :
    Set 𝔤 :=
  {y | ∃ s : X → Y, (∀ p ∈ S, s p ∈ fib p) ∧ y = FreeLieAlgebra.lift R (fun p => g p (s p)) K}

/-- A bracketing of sums is an integral combination of its values on the choices of summands. -/
theorem lift_sum_mem_closure {S : Finset X} {K : FreeLieAlgebra R X}
    (hK : Bracketing S K) (fib : X → Finset Y) (g : X → Y → 𝔤) :
    FreeLieAlgebra.lift R (fun p => ∑ a ∈ fib p, g p a) K ∈
      AddSubgroup.closure (choices fib g S K) := by
  induction hK with
  | of p =>
    rw [FreeLieAlgebra.lift_of_apply]
    refine AddSubgroup.sum_mem _ fun a ha => AddSubgroup.subset_closure
      ⟨fun _ => a, fun q hq => by rwa [Finset.mem_singleton.mp hq], ?_⟩
    rw [FreeLieAlgebra.lift_of_apply]
  | @lie S T J K hST hJ hK ihJ ihK =>
    rw [LieHom.map_lie]
    generalize FreeLieAlgebra.lift R (fun p => ∑ a ∈ fib p, g p a) J = x₀ at ihJ ⊢
    generalize FreeLieAlgebra.lift R (fun p => ∑ a ∈ fib p, g p a) K = y₀ at ihK ⊢
    induction ihJ using AddSubgroup.closure_induction with
    | zero => rw [zero_lie]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
    | neg x _ hx => rw [neg_lie]; exact neg_mem hx
    | mem x hx =>
      induction ihK using AddSubgroup.closure_induction with
      | zero => rw [lie_zero]; exact zero_mem _
      | add x' y' _ _ hx' hy' => rw [lie_add]; exact add_mem hx' hy'
      | neg x' _ hx' => rw [lie_neg]; exact neg_mem hx'
      | mem x' hx' =>
        obtain ⟨s, hs, rfl⟩ := hx
        obtain ⟨s', hs', rfl⟩ := hx'
        refine AddSubgroup.subset_closure ⟨S.piecewise s s', fun p hp => ?_, ?_⟩
        · rcases Finset.mem_union.mp hp with hp | hp
          · rw [Finset.piecewise_eq_of_mem _ _ _ hp]
            exact hs p hp
          · rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.mp hST hp)]
            exact hs' p hp
        · rw [LieHom.map_lie]
          refine congrArg₂ (fun u v => ⁅u, v⁆) (lift_congr hJ fun p hp => ?_)
            (lift_congr hK fun p hp => ?_)
          · rw [Finset.piecewise_eq_of_mem _ _ _ hp]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.mp hST hp)]

/-- A bracketing of sums whose terms at different indices commute at different letters is the
sum of the bracketings. -/
theorem lift_sum_of_commute {T : Finset Y} (g : Y → X → 𝔤) {S : Finset X}
    {K : FreeLieAlgebra R X} (hK : Bracketing S K)
    (h : ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⁅g r p, g r' q⁆ = 0) :
    FreeLieAlgebra.lift R (fun p => ∑ r ∈ T, g r p) K =
      ∑ r ∈ T, FreeLieAlgebra.lift R (g r) K := by
  induction hK with
  | of p => simp only [FreeLieAlgebra.lift_of_apply]
  | @lie S S' J K hST hJ hK ihJ ihK =>
    rw [LieHom.map_lie, ihJ fun r hr r' hr' hne p hp q hq =>
        h r hr r' hr' hne p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq),
      ihK fun r hr r' hr' hne p hp q hq =>
        h r hr r' hr' hne p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq),
      sum_lie]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [lie_sum, Finset.sum_eq_single_of_mem r hr, LieHom.map_lie]
    intro r' hr' hne
    refine derivation_lift_eq_zero (LieAlgebra.ad R 𝔤 (FreeLieAlgebra.lift R (g r) J))
      (fun x y => leibniz_lie _ x y) hK fun q hq => ?_
    rw [LieAlgebra.ad_apply]
    have h0 := derivation_lift_eq_zero (f := g r) (LieAlgebra.ad R 𝔤 (g r' q))
      (fun x y => leibniz_lie _ x y) hJ fun p hp => h r' hr' r hr hne q
        (Finset.mem_union_right _ hq) p (Finset.mem_union_left _ hp)
        (fun e => Finset.disjoint_left.mp hST hp (e ▸ hq))
    rw [LieAlgebra.ad_apply] at h0
    rw [← lie_skew, h0, neg_zero]

end General

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The strands over a strand. -/
abbrev strandsOver (π : Fin m → Fin n) (p : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun a => π a = p

/-- **Cabling and deleting strands.** -/
theorem exists_cable (π : Fin m → Fin n) :
    ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R m,
      ∀ p q, p ≠ q →
        φ (genFamily R p q) =
          ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily R a b := by
  obtain ⟨φ, hφ⟩ := exists_lieHom R
    (fun p q => ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily R a b)
    (fun p q _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => genFamily_comm R _ _)
    (fun p q r s hpq hrs hpr hps hqr hqs => by
      simp only [sum_lie]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      simp only [lie_sum]
      refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd => ?_
      simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc hd
      exact lie_genFamily_of_disjoint R _ _ _ _ (fun e => hpq (by subst e; exact ha.symm.trans hb))
        (fun e => hrs (by subst e; exact hc.symm.trans hd))
        (fun e => hpr (by subst e; exact ha.symm.trans hc))
        (fun e => hps (by subst e; exact ha.symm.trans hd))
        (fun e => hqr (by subst e; exact hb.symm.trans hc))
        (fun e => hqs (by subst e; exact hb.symm.trans hd)))
    (fun p q r hpq hpr hqr => by
      simp only [sum_lie]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      simp only [lie_add, lie_sum]
      simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hab : a ≠ b := fun e => hpq (by subst e; exact ha.symm.trans hb)
      have h1 : ∀ a' ∈ strandsOver π p, a' ≠ a →
          ∑ c ∈ strandsOver π r, ⁅genFamily R a b, genFamily R a' c⁆ = 0 := fun a' ha' hne =>
        Finset.sum_eq_zero fun c hc => by
          simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hc
          exact lie_genFamily_of_disjoint R _ _ _ _ hab
            (fun e => hpr (by subst e; exact ha'.symm.trans hc)) hne.symm
            (fun e => hpr (by subst e; exact ha.symm.trans hc))
            (fun e => hpq (by subst e; exact ha'.symm.trans hb))
            (fun e => hqr (by subst e; exact hb.symm.trans hc))
      have h2 : ∀ b' ∈ strandsOver π q, b' ≠ b →
          ∑ c ∈ strandsOver π r, ⁅genFamily R a b, genFamily R b' c⁆ = 0 := fun b' hb' hne =>
        Finset.sum_eq_zero fun c hc => by
          simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at hb' hc
          exact lie_genFamily_of_disjoint R _ _ _ _ hab
            (fun e => hqr (by subst e; exact hb'.symm.trans hc))
            (fun e => hpq (by subst e; exact ha.symm.trans hb'))
            (fun e => hpr (by subst e; exact ha.symm.trans hc))
            hne.symm (fun e => hqr (by subst e; exact hb.symm.trans hc))
      rw [Finset.sum_eq_single_of_mem a (by simp [strandsOver, ha]) h1,
        Finset.sum_eq_single_of_mem b (by simp [strandsOver, hb]) h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c hc => ?_
      simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [← lie_add]
      exact lie_genFamily_add R _ _ _ hab (fun e => hpr (by subst e; exact ha.symm.trans hc))
        (fun e => hqr (by subst e; exact hb.symm.trans hc)))
  exact ⟨φ, fun p q h => by rw [genFamily_of_ne R h, hφ p q h]⟩

variable {V L : Type*} [Fintype V] [Fintype L] {D : Jacobi.Diagram V L} {c : L → Fin n}
  {π : Fin m → Fin n} {φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R m}

/-- The word with letters `s ∘ c` is the word with letters `c` and the letters renamed by `s`. -/
theorem word_comp_eq_lift (D : Jacobi.Diagram V L) (c : L → Fin n) (s : Fin n → Fin m)
    (x : Jacobi.HalfEdge V L) :
    D.word R (s ∘ c) x =
      FreeLieAlgebra.lift R (fun p => FreeLieAlgebra.of R (s p)) (D.word R c x) :=
  Jacobi.Diagram.lieWord_eq_lieHom_lieWord D c (s ∘ c) _
    (fun l => FreeLieAlgebra.lift_of_apply _ (c l)) _ x

/-- **The image of the element of a tree** under cabling and deletion: an integral combination of
the elements of the tree with each leg on one strand over its own. -/
theorem cable_word_mem_closure
    (hφ : ∀ p q, p ≠ q →
      φ (genFamily R p q) = ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily R a b)
    (hc : D.Connected) (hD : ¬ D.HasCycle) (hinj : Function.Injective c) (l : L) :
    φ (fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l))) ∈
      AddSubgroup.closure {y | ∃ s : L → Fin m, Function.Injective s ∧ (∀ x, π (s x) = c x) ∧
        y = fromRoot (genFamily R) (s l) (D.word R s (Sum.inr l))} := by
  classical
  have hr := Jacobi.Diagram.reads_card hD (Sum.inr l : Jacobi.HalfEdge V L)
  obtain ⟨-, hb⟩ := bracketing_word (R := R) hc hD hinj _ _ hr
  have hl := Jacobi.Diagram.notMem_leaves_inr hD (Fintype.card (Jacobi.HalfEdge V L)) l
  set S := ((D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (Sum.inr l)).map c).toFinset with hS
  have hlS : c l ∉ S := by
    rintro hmem
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)
    exact hl (hinj e ▸ ha)
  have hcover : ∀ x, c x = c l ∨ c x ∈ S := fun x => by
    rcases eq_or_ne x l with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem c ?_))
      have h := Jacobi.Diagram.edgeLeaves_eq_univ hc hD (Sum.inr l : Jacobi.HalfEdge V L)
      have hmem : x ∈ D.edgeLeaves (Sum.inr l) := h ▸ Finset.mem_univ x
      rw [Jacobi.Diagram.edgeLeaves, Multiset.mem_add,
        Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L),
        Jacobi.Diagram.leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)),
        Multiset.mem_singleton, or_iff_left hne] at hmem
      rwa [Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L)]
  -- the image is the bracketing in the sums over the strands over each letter
  have hcomp : φ (fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l))) =
      FreeLieAlgebra.lift R (fun p => φ (genFamily R (c l) p)) (D.word R c (Sum.inr l)) := by
    refine LieHom.congr_fun (FreeLieAlgebra.hom_ext (F₁ := φ.comp (fromRoot (genFamily R) (c l)))
      fun p => ?_) _
    rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
  rw [hcomp]
  have hrw : FreeLieAlgebra.lift R (fun p => φ (genFamily R (c l) p)) (D.word R c (Sum.inr l)) =
      FreeLieAlgebra.lift R
        (fun p => ∑ a ∈ strandsOver π p, ∑ r ∈ strandsOver π (c l), genFamily R r a)
        (D.word R c (Sum.inr l)) :=
    lift_congr hb fun p hp => by
      rw [hφ (c l) p (ne_of_mem_of_not_mem hp hlS).symm, Finset.sum_comm]
  rw [hrw]
  refine (AddSubgroup.closure_le _).mpr ?_ (lift_sum_mem_closure hb (strandsOver π)
    fun p a => ∑ r ∈ strandsOver π (c l), genFamily R r a)
  rintro _ ⟨s, hs, rfl⟩
  -- with every other letter fixed, the roots that give distinct strands commute
  simp only [SetLike.mem_coe]
  have hs' : ∀ p ∈ S, π (s p) = p := fun p hp => (Finset.mem_filter.mp (hs p hp)).2
  rw [lift_sum_of_commute (fun r p => genFamily R r (s p)) hb fun r hr r' hr' hne p hp q hq hpq =>
    lie_genFamily_of_disjoint R _ _ _ _
      (fun e => hlS (by rw [← (Finset.mem_filter.mp hr).2, e, hs' p hp]; exact hp))
      (fun e => hlS (by rw [← (Finset.mem_filter.mp hr').2, e, hs' q hq]; exact hq)) hne
      (fun e => hlS (by rw [← (Finset.mem_filter.mp hr).2, e, hs' q hq]; exact hq))
      (fun e => hlS (by rw [← (Finset.mem_filter.mp hr').2, ← e, hs' p hp]; exact hp))
      (fun e => hpq (by rw [← hs' p hp, e, hs' q hq]))]
  refine AddSubgroup.sum_mem _ fun r hr => AddSubgroup.subset_closure ?_
  have hπr : π r = c l := (Finset.mem_filter.mp hr).2
  let u : Fin n → Fin m := fun p => if p = c l then r else s p
  refine ⟨u ∘ c, ?_, fun x => ?_, ?_⟩
  · have hπu : ∀ x, π (u (c x)) = c x := fun x => by
      rcases hcover x with h | h
      · simp [u, h, hπr]
      · simp [u, ne_of_mem_of_not_mem h hlS, hs' _ h]
    exact fun x y h => hinj (by rw [← hπu x, ← hπu y]; exact congrArg π h)
  · rcases hcover x with h | h
    · simp [u, h, hπr]
    · simp [u, ne_of_mem_of_not_mem h hlS, hs' _ h]
  · rw [word_comp_eq_lift D c u, show (u ∘ c) l = r by simp [u]]
    have hh : (fromRoot (genFamily R) r).comp
        (FreeLieAlgebra.lift R fun p => FreeLieAlgebra.of R (u p)) =
        FreeLieAlgebra.lift R fun p => genFamily R r (u p) := by
      refine FreeLieAlgebra.hom_ext fun p => ?_
      rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply,
        FreeLieAlgebra.lift_of_apply]
    rw [← LieHom.comp_apply, hh]
    exact lift_congr hb fun p hp => by simp [u, ne_of_mem_of_not_mem hp hlS]

/-- The image of the element of a tree is in the span of the elements of the tree with each leg on
one strand over its own. -/
theorem cable_word_mem_span
    (hφ : ∀ p q, p ≠ q →
      φ (genFamily R p q) = ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily R a b)
    (hc : D.Connected) (hD : ¬ D.HasCycle) (hinj : Function.Injective c) (l : L) :
    φ (fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l))) ∈
      Submodule.span R {y | ∃ s : L → Fin m, Function.Injective s ∧ (∀ x, π (s x) = c x) ∧
        y = fromRoot (genFamily R) (s l) (D.word R s (Sum.inr l))} :=
  (AddSubgroup.closure_le (Submodule.span R _).toAddSubgroup).2 Submodule.subset_span
    (cable_word_mem_closure hφ hc hD hinj l)

/-- Deleting the strand of a leg kills the element of a tree. -/
theorem cable_word_eq_zero
    (hφ : ∀ p q, p ≠ q →
      φ (genFamily R p q) = ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily R a b)
    (hc : D.Connected) (hD : ¬ D.HasCycle) (hinj : Function.Injective c) (l : L) {x : L}
    (hx : ∀ a, π a ≠ c x) :
    φ (fromRoot (genFamily R) (c l) (D.word R c (Sum.inr l))) = 0 := by
  have h := cable_word_mem_span hφ hc hD hinj l
  rwa [show {y | ∃ s : L → Fin m, Function.Injective s ∧ (∀ x, π (s x) = c x) ∧
      y = fromRoot (genFamily R) (s l) (D.word R s (Sum.inr l))} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun y ⟨s, _, hs, _⟩ => hx _ (hs x),
    Submodule.span_empty, Submodule.mem_bot] at h

end FiniteTypeFoundations.ChordRoot
