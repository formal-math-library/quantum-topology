import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.Wheeling.CircleInjective
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct

/-!
# The kernel of symmetrization followed by the closing of strands

Closing some strands to circles identifies two diagrams exactly when they differ by rotations of
the legs on these strands, that is, by STU, by link relators at the closed strands. Link relators
of diagrams on strands are symmetrizations of link relators of diagrams with free legs, as two
orderings of the legs differ by diagrams with fewer legs. So the kernel of the symmetrization onto
strands followed by the closing of some of them is spanned by link relators of open diagrams at
the colours of these strands, when the symmetrization is injective.

## Main definitions

* `FiniteTypeFoundations.allLinkRelators κ s`: the span of the link relators at `s` of all legs
  of all diagrams.

## Main results

* `FiniteTypeFoundations.ker_closeStrands_le`: the kernel of closing strands is spanned by link
  relators at the closed strands.
* `FiniteTypeFoundations.allLinkRelators_le_map_symmetrization`: link relators on strands are
  symmetrizations of link relators of free legs.
* `FiniteTypeFoundations.ker_closeStrands_comp_symmetrization_le`: the kernel of the composite.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace

section ring

variable {k : Type*} [CommRing k] {S : Type}

/-- The span of the link relators at the site `s` of all legs of all diagrams, whether these legs
are free or lie on the skeleton. -/
def allLinkRelators (κ : S → SiteKind) (s : S) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ (D : TangleDiagram S) (ℓ : D.L), x = linkRelator κ s D ℓ}

theorem linkRelator_mem_allLinkRelators (κ : S → SiteKind) (s : S) (D : TangleDiagram S)
    (ℓ : D.L) : linkRelator (k := k) κ s D ℓ ∈ allLinkRelators κ s :=
  Submodule.subset_span ⟨D, ℓ, rfl⟩

variable [DecidableEq S]

variable {κ : S → SiteKind} {s : S}

/-- Moving a leg from the start of a component of the skeleton to its end: by STU the change is
the link relator of this leg at the component, the sum of the diagrams in which it is merged into
the other legs there. -/
theorem linkRelator_setLegs_append_singleton
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (F : TangleDiagram S) {a : F.L}
    {r : List F.L} (hperm : (a :: r).Perm (F.legs s)) :
    linkRelator (k := k) κ s (F.setLegs s (r ++ [a])) a
      = of k κ (F.setLegs s (r ++ [a])) - of k κ (F.setLegs s (a :: r)) := by
  classical
  have hperm' : (r ++ [a]).Perm (F.legs s) := (List.perm_append_singleton a r).trans hperm
  have hnd : (a :: r).Nodup := hperm.nodup_iff.mpr (F.legs_nodup s)
  have har : a ∉ r := (List.nodup_cons.mp hnd).1
  have hslide := of_setLegs_slide (k := k) (κ := κ) F hs a r [] [] (by simpa using hperm)
  simp only [List.nil_append, List.append_nil] at hslide
  have hsub : ∑ v ∈ Finset.univ.filter (· ≠ a),
      (if v ∈ r then slideTerm k κ F s a (r.filterMap (F.keepLeg a)) v else 0)
      = ∑ v ∈ r.toFinset, slideTerm k κ F s a (r.filterMap (F.keepLeg a)) v := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun e => har (e ▸ h), h⟩⟩
  rw [← neg_sub (of k κ (F.setLegs s (a :: r))), hslide, neg_neg,
    ← List.sum_toFinset _ (List.nodup_cons.mp hnd).2, ← hsub,
    Finset.sum_subtype (Finset.univ.filter (· ≠ a)) (p := (· ≠ a)) (by simp)]
  unfold linkRelator
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmem : v.1 ∈ (F.setLegs s (r ++ [a])).legs s ↔ v.1 ∈ r := by
    rw [setLegs_legs_self F hperm']
    exact ⟨fun h => (List.mem_append.mp h).elim id fun h => absurd (List.mem_singleton.mp h) v.2,
      fun h => List.mem_append_left _ h⟩
  by_cases hv : v.1 ∈ r
  · refine (if_pos (hmem.mpr hv)).trans (Eq.trans ?_ (if_pos hv).symm)
    refine (congrArg (of k κ) (setLegs_fuse F s hperm' v.1 a v.2)).trans ?_
    unfold slideTerm
    split_ifs with h
    · rw [List.filterMap_append]
      simp only [List.filterMap_cons, keepLeg_self, List.filterMap_nil, List.append_nil]
    · exact absurd v.2 h
  · exact (if_neg (mt hmem.mp hv)).trans (if_neg hv).symm

/-- Rotating the legs on a component of the skeleton changes a diagram by link relators at this
component. -/
theorem of_setLegs_rotate_sub_mem_allLinkRelators
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (F : TangleDiagram S) {l : List F.L}
    (hl : l.Perm (F.legs s)) (n : ℕ) :
    of k κ (F.setLegs s l) - of k κ (F.setLegs s (l.rotate n)) ∈ allLinkRelators κ s := by
  induction n with
  | zero =>
    rw [List.rotate_zero, sub_self]
    exact zero_mem _
  | succ n ih =>
    have hrot : l.rotate (n + 1) = (l.rotate n).rotate 1 := (List.rotate_rotate l n 1).symm
    rw [hrot]
    have hln : (l.rotate n).Perm (F.legs s) := (List.rotate_perm l n).trans hl
    rcases hl' : l.rotate n with _ | ⟨a, r⟩
    · rw [hl'] at ih
      exact ih
    · rw [hl'] at ih hln
      have h1 := neg_mem (linkRelator_mem_allLinkRelators (k := k) κ s (F.setLegs s (r ++ [a])) a)
      rw [linkRelator_setLegs_append_singleton hs F hln, neg_sub] at h1
      have h2 := add_mem ih h1
      rw [sub_add_sub_cancel] at h2
      rw [List.rotate_cons_succ, List.rotate_zero]
      exact h2

/-- The kernel of the map that closes strands is spanned by the link relators at these strands:
modulo these relators the legs on them can be rotated. -/
theorem ker_closeStrands_le (κ κ' : S → SiteKind)
    (h : ∀ s, κ' s = κ s ∨ (κ s = SiteKind.interval ∧ κ' s = SiteKind.circle))
    (C : Finset S) (hC : ∀ s, κ' s ≠ κ s → s ∈ C) (hC' : ∀ s ∈ C, κ s = SiteKind.interval) :
    LinearMap.ker (closeStrands k κ κ' h) ≤
      ⨆ s ∈ C, allLinkRelators (k := k) κ s := by
  set N := ⨆ s ∈ C, allLinkRelators (k := k) κ s with hN
  -- rotations of the legs on the strands to be closed do not matter modulo these relators
  have hiso : ∀ T : Finset S, T ⊆ C → ∀ (D E : TangleDiagram S) (f : D.V ≃ E.V) (g : D.L ≃ E.L),
      E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) →
      (∀ t ∈ T, (E.legs t).IsRotated ((D.legs t).map g)) →
      (∀ t, t ∉ T → (κ t).SameLegs (E.legs t) ((D.legs t).map g)) →
      N.mkQ (of k κ E) = N.mkQ (of k κ D) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ D E f g hg _ hlegs
      rw [of_iso ⟨f, g, hg, fun t => hlegs t (Finset.notMem_empty t)⟩]
    | insert a T ha ih =>
      intro hT D E f g hg hrot hlegs
      have haC : a ∈ C := hT (Finset.mem_insert_self a T)
      obtain ⟨n, hn⟩ := hrot a (Finset.mem_insert_self a T)
      have hL : ((D.legs a).map g).Perm (E.legs a) := hn ▸ List.rotate_perm _ _
      have h1 : of k κ (E.setLegs a (E.legs a)) - of k κ (E.setLegs a ((E.legs a).rotate n)) ∈ N :=
        Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem haC
          (of_setLegs_rotate_sub_mem_allLinkRelators (Or.inl (hC' a haC)) E (List.Perm.refl _) n))
      rw [setLegs_self, hn] at h1
      have h2 := ih ((Finset.subset_insert a T).trans hT) D (E.setLegs a ((D.legs a).map g)) f g hg
        (fun t ht => by
          rw [setLegs_legs_of_ne E _ (fun e => ha (e ▸ ht) : t ≠ a)]
          exact hrot t (Finset.mem_insert_of_mem ht))
        (fun t ht => by
          by_cases hta : t = a
          · subst hta
            rw [hC' t haC, setLegs_legs_self E hL]
            rfl
          · rw [setLegs_legs_of_ne E _ hta]
            exact hlegs t fun e => (Finset.mem_insert.mp e).elim hta ht)
      exact ((Submodule.Quotient.eq N).mpr h1).trans h2
  let L : TangleSpace k κ' →ₗ[k] TangleSpace k κ ⧸ N :=
    lift (fun D => N.mkQ (of k κ D))
      (fun D E hDE => by
        obtain ⟨f, g, hg, hlegs⟩ := hDE
        refine hiso (C.filter fun t => κ' t = SiteKind.circle) (Finset.filter_subset _ _) D E f g
          hg (fun t ht => ?_) (fun t ht => ?_)
        · have h1 := hlegs t
          rw [(Finset.mem_filter.mp ht).2] at h1
          exact h1
        · rcases h t with e | ⟨e, e'⟩
          · exact e ▸ hlegs t
          · exact absurd (Finset.mem_filter.mpr ⟨hC t (by rw [e, e']; simp), e'⟩) ht)
      (fun D v i j hij => by rw [of_swapSlots D v hij, map_neg])
      (fun D v w hD hvw => by rw [of_ihx D hD hvw, map_add])
      (fun D t l₁ l₂ p q hpq ht hl => by
        have ht' : κ t = SiteKind.interval ∨ κ t = SiteKind.circle := by
          rcases h t with e | ⟨e, -⟩
          · rw [← e]
            exact ht
          · exact Or.inl e
        rw [of_stu D hpq ht' hl, map_sub])
      (fun D t ℓ ht hℓ => by
        have ht' : κ t = SiteKind.circledAsterisk := by
          rcases h t with e | ⟨-, e'⟩
          · rw [← e]
            exact ht
          · rw [e'] at ht
            cases ht
        have h1 := congrArg N.mkQ (of_link (k := k) (κ := κ) D ht' hℓ)
        rw [map_sum, map_zero] at h1
        refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h1
        split_ifs
        · rfl
        · exact (map_zero _).symm)
  have hL : L.comp (closeStrands k κ κ' h) = N.mkQ := hom_ext fun D => by
    rw [LinearMap.comp_apply, closeStrands_of]
    exact lift_of _ _ _ _ _ _ D
  intro x hx
  rw [← Submodule.ker_mkQ N, LinearMap.mem_ker, ← hL, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hx, map_zero]

end ring

section field

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]

omit [CharZero k] in
/-- Reordering the legs of equal diagrams gives equal diagrams. -/
theorem setLegs_congr {X Y : TangleDiagram S} (h : X = Y) {s : S}
    {l : List X.L} {l' : List Y.L} (hl : HEq l l') : X.setLegs s l = Y.setLegs s l' := by
  subst h
  cases hl
  rfl

/-- If exchanging neighbours changes `f` by elements of `N`, and the average of `f` over all
orderings lies in `N`, then so does every value of `f`. -/
theorem mem_of_swap_sub_mem_of_sum_mem {α M : Type*} [AddCommGroup M] [Module k M]
    (N : Submodule k M) (f : List α → M) (l : List α)
    (hswap : ∀ (u w : List α) (p q : α), (u ++ p :: q :: w).Perm l →
      f (u ++ p :: q :: w) - f (u ++ q :: p :: w) ∈ N)
    (hsum : (l.permutations.map f).sum ∈ N) : f l ∈ N := by
  have hperm : ∀ a b : List α, a.Perm b → ∀ u : List α, (u ++ a).Perm l →
      f (u ++ a) - f (u ++ b) ∈ N := by
    intro a b h
    induction h with
    | nil =>
      intro u _
      rw [sub_self]
      exact N.zero_mem
    | @cons x l₁ l₂ _ ih =>
      intro u hu
      have h1 := ih (u ++ [x]) (by rw [List.append_assoc]; exact hu)
      rw [List.append_assoc, List.append_assoc] at h1
      exact h1
    | swap x y l₁ => exact fun u hu => hswap u l₁ y x hu
    | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
      intro u hu
      have h3 := N.add_mem (ih₁ u hu) (ih₂ u ((h₁.symm.append_left u).trans hu))
      rwa [sub_add_sub_cancel] at h3
  have hdiff : (l.permutations.map fun b => f l - f b).sum ∈ N := by
    refine list_sum_mem fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hperm l b (List.mem_permutations.mp hb).symm [] (List.Perm.refl _)
  have h := N.add_mem hdiff hsum
  rw [list_sum_map_sub, sub_add_cancel, List.map_const', List.sum_replicate,
    List.length_permutations, ← Nat.cast_smul_eq_nsmul k] at h
  rwa [Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at h

variable {κ κ' : S → SiteKind} {s : S}

/-- The link relator at the new strand, of the last leg there: its average over the orderings of
the other legs is the symmetrization of the link relator of this leg among the free legs, and
exchanging two of the others gives the link relator of a diagram with fewer legs. -/
theorem linkRelator_setLegs_append_singleton_mem_map (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t) (n : ℕ) :
    ∀ (D : TangleDiagram S) (a : D.L) (r : List D.L), r.length = n →
      (a :: r).Perm (D.legs s) → linkRelator (k := k) κ' s (D.setLegs s (r ++ [a])) a ∈
        (allLinkRelators κ s).map (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D a r hn hperm
    set N := (allLinkRelators κ s).map (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ)
    refine mem_of_swap_sub_mem_of_sum_mem N
      (fun l => linkRelator (k := k) κ' s (D.setLegs s (l ++ [a])) a) r ?_ ?_
    · -- exchanging two of the other legs
      intro u w p q hl
      have hlt : (u.length + (w.length + 1)) < n := by
        have := hl.length_eq
        simp only [List.length_append, List.length_cons] at this
        omega
      have h1 : (a :: (u ++ p :: q :: w)).Perm (D.legs s) := (hl.cons a).trans hperm
      have h2 : (a :: (u ++ q :: p :: w)).Perm (D.legs s) :=
        (((List.Perm.swap p q w).append_left u).cons a).trans h1
      have hnd : (a :: (u ++ p :: q :: w)).Nodup := h1.nodup_iff.mpr (D.legs_nodup s)
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      have hap : p ≠ a := fun e => ha (e ▸ by simp)
      have haq : a ≠ q := fun e => ha (e ▸ by simp)
      have hpq : p ≠ q := by
        have h3 := (List.nodup_append.mp hnd').2.1
        rw [List.nodup_cons] at h3
        exact fun e => h3.1 (e ▸ List.mem_cons_self)
      have hqu : q ∉ u := fun e => (List.nodup_append.mp hnd').2.2 q e q (by simp) rfl
      have hqw : q ∉ w := by
        have h3 := (List.nodup_append.mp hnd').2.1
        rw [List.nodup_cons, List.nodup_cons] at h3
        exact h3.2.1
      set m := u.filterMap (D.keepLeg q) ++ ⟨p, hpq⟩ :: w.filterMap (D.keepLeg q) with hm
      have hfirst : of k κ' (D.setLegs s (a :: (u ++ p :: q :: w)))
            - of k κ' (D.setLegs s (a :: (u ++ q :: p :: w)))
          = of k κ' ((D.fuse p q hpq).setLegs s (⟨a, haq⟩ :: m)) := by
        refine (of_setLegs_swap_sub (u := a :: u) (w := w) (Or.inl hs') D h1 hpq).trans
          (congrArg (of k κ') ((setLegs_fuse D s h1 p q hpq).trans ?_))
        simp [fuseSetLegs, hm, List.filterMap_append, keepLeg, haq, hpq]
        rfl
      have hlast : of k κ' (D.setLegs s (u ++ p :: q :: w ++ [a]))
            - of k κ' (D.setLegs s (u ++ q :: p :: w ++ [a]))
          = of k κ' ((D.fuse p q hpq).setLegs s (m ++ [⟨a, haq⟩])) := by
        have h1' : (u ++ p :: q :: (w ++ [a])).Perm (D.legs s) := by
          refine List.Perm.trans ?_ h1
          simpa using List.perm_append_singleton a (u ++ p :: q :: w)
        simp only [List.append_assoc, List.cons_append]
        refine (of_setLegs_swap_sub (Or.inl hs') D h1' hpq).trans
          (congrArg (of k κ') ((setLegs_fuse D s h1' p q hpq).trans ?_))
        simp [fuseSetLegs, hm, List.filterMap_append, keepLeg, haq, hpq]
        exact congrArg _ (List.append_assoc _ (_ :: _) _).symm
      have hperm' : ((⟨a, haq⟩ : {l : D.L // l ≠ q}) :: m).Perm ((D.fuse p q hpq).legs s) := by
        refine List.Perm.trans (List.Perm.of_eq ?_) (h1.filterMap (D.keepLeg q))
        simp [hm, List.filterMap_append, keepLeg, haq, hpq]
      have hlen : m.length < n := by
        refine lt_of_le_of_lt ?_ hlt
        simp only [hm, List.length_append, List.length_cons]
        gcongr <;> exact List.length_filterMap_le _ _
      have key := ih _ hlen (D.fuse p q hpq) ⟨a, haq⟩ m rfl hperm'
      rw [linkRelator_setLegs_append_singleton (Or.inl hs') (D.fuse p q hpq) hperm'] at key
      simp only [linkRelator_setLegs_append_singleton (Or.inl hs') D h1,
        linkRelator_setLegs_append_singleton (Or.inl hs') D h2]
      rw [sub_sub_sub_comm, hlast, hfirst]
      exact key
    · -- the average is a symmetrization
      have hperm' : (r ++ [a]).Perm (D.legs s) := (List.perm_append_singleton a r).trans hperm
      have har : a ∉ r := (List.nodup_cons.mp (hperm.nodup_iff.mpr (D.legs_nodup s))).1
      set D₀ := D.setLegs s (r ++ [a]) with hD₀
      have hleg : D₀.legs s = r ++ [a] := setLegs_legs_self D hperm'
      have hterm : ∀ v : {v : D.L // v ≠ a},
          symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ (of k κ (D₀.fuse v.1 a v.2)) =
          ((r.length.factorial : k))⁻¹ • (r.permutations.map fun l =>
            of k κ' ((D.setLegs s (l ++ [a])).fuse v.1 a v.2)).sum := by
        intro v
        set f : D.L → {x : D.L // x ≠ a} :=
          fun x => if h : x ≠ a then ⟨x, h⟩ else ⟨v.1, v.2⟩ with hf
        have hfilter : ∀ {l : List D.L}, a ∉ l → (l ++ [a]).filterMap (D.keepLeg a) = l.map f := by
          intro l hl
          rw [List.filterMap_append, filterMap_keepLeg_eq_map D v.2 hl]
          simp [hf, keepLeg_self]
        have hlegs : (D₀.fuse v.1 a v.2).legs s = r.map f := by
          change (D₀.legs s).filterMap (D.keepLeg a) = _
          rw [hleg]
          exact hfilter har
        have hlen : (D₀.fuse v.1 a v.2).numLegs s = r.length := by
          unfold numLegs
          rw [hlegs]
          exact List.length_map f
        refine (lift_of _ _ _ _ _ _ _).trans ?_
        rw [hlen, hlegs]
        refine congrArg (fun y => ((r.length.factorial : k))⁻¹ • y) (congrArg List.sum
          ((congrArg (List.map _) (List.map_permutations f r).symm).trans
            (List.map_map.trans (List.map_congr_left fun l hl => congrArg (of k κ') ?_))))
        have hl' : l.Perm r := List.mem_permutations.mp hl
        have hal : a ∉ l := fun h => har (hl'.mem_iff.mp h)
        have hl'' : (l ++ [a]).Perm (D.legs s) := (hl'.append_right [a]).trans hperm'
        have hfuse : ((D.legs s).filterMap (D.keepLeg a)).Perm (r.map f) :=
          (hfilter har) ▸ (hperm'.filterMap _).symm
        rw [setLegs_fuse D s hl'' v.1 a v.2, hfilter hal]
        have hD₀' : D₀.fuse v.1 a v.2 = (D.fuse v.1 a v.2).setLegs s (r.map f) := by
          exact (setLegs_fuse D s hperm' v.1 a v.2).trans (congrArg _ (hfilter har))
        exact (setLegs_congr hD₀' (l := l.map f) (l' := l.map f) HEq.rfl).trans
          (setLegs_setLegs (D.fuse v.1 a v.2) hfuse.symm ((hl'.map f).trans hfuse.symm))
      have havg : symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ (linkRelator κ s D₀ a) =
          ((r.length.factorial : k))⁻¹ • (r.permutations.map fun l =>
            linkRelator (k := k) κ' s (D.setLegs s (l ++ [a])) a).sum := by
        have h1 : ∀ l ∈ r.permutations, linkRelator (k := k) κ' s (D.setLegs s (l ++ [a])) a =
            ∑ v : {v : D.L // v ≠ a}, if v.1 ∈ r ++ [a] then
              of k κ' ((D.setLegs s (l ++ [a])).fuse v.1 a v.2) else 0 := by
          intro l hl
          have hl' : (l ++ [a]).Perm (r ++ [a]) := (List.mem_permutations.mp hl).append_right [a]
          unfold linkRelator
          rw [setLegs_legs_self D (hl'.trans hperm')]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.1 ∈ r ++ [a]
          · exact (if_pos (hl'.mem_iff.mpr hv)).trans (if_pos hv).symm
          · exact (if_neg fun h => hv (hl'.mem_iff.mp h)).trans (if_neg hv).symm
        rw [List.map_congr_left h1, ← finset_sum_list_sum, Finset.smul_sum]
        unfold linkRelator
        rw [map_sum, hleg]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v.1 ∈ r ++ [a]
        · exact (congrArg _ (if_pos hv)).trans ((hterm v).trans (congrArg _ (congrArg List.sum
            (List.map_congr_left fun l _ => (if_pos hv).symm))))
        · refine (congrArg _ (if_neg hv)).trans ((map_zero _).trans ?_)
          exact ((congrArg _ ((congrArg List.sum (List.map_congr_left fun l _ => if_neg hv)).trans
            List.sum_map_zero)).trans (smul_zero _)).symm
      refine (Submodule.smul_mem_iff N
        (inv_ne_zero (a := ((r.length.factorial : ℕ) : k))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.length)))).mp ?_
      rw [← havg]
      exact Submodule.mem_map_of_mem (linkRelator_mem_allLinkRelators κ s D₀ a)

/-- Link relators of diagrams with a new strand are symmetrizations of link relators. -/
theorem allLinkRelators_le_map_symmetrizationAt (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t) (p : S) :
    allLinkRelators (k := k) κ' p ≤
      (allLinkRelators κ p).map (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, ℓ, rfl⟩
  rw [SetLike.mem_coe]
  by_cases hp : p = s
  · subst hp
    obtain ⟨D', a, ha, e⟩ := exists_linkRelator_eq (k := k) κ' p D ℓ
    rw [← e]
    set r := (D'.legs p).erase a with hr
    have hperm : (a :: r).Perm (D'.legs p) := (List.perm_cons_erase ha).symm
    have h1 := linkRelator_setLegs_append_singleton_mem_map (k := k) hs hs' hκ r.length D' a r rfl hperm
    have hperm' : (r ++ [a]).Perm (D'.legs p) := (List.perm_append_singleton a r).trans hperm
    have hf : (r ++ [a]).filterMap (D'.keepLeg a) = (D'.legs p).filterMap (D'.keepLeg a) := by
      refine (List.map_injective_iff.mpr Subtype.val_injective) ?_
      rw [map_val_filterMap_keepLeg D' (hperm'.nodup_iff.mpr (D'.legs_nodup p)),
        map_val_filterMap_keepLeg D' (D'.legs_nodup p), List.erase_append_right _
          (List.Nodup.not_mem_erase (D'.legs_nodup p)), List.erase_cons_head, List.append_nil]
    have e2 : linkRelator (k := k) κ' p (D'.setLegs p (r ++ [a])) a = linkRelator κ' p D' a := by
      unfold linkRelator
      refine Finset.sum_congr rfl fun v _ => ?_
      refine if_congr ?_ (congrArg (of k κ') ?_) rfl
      · rw [setLegs_legs_self D' hperm']
        exact hperm'.mem_iff
      · have h2 := setLegs_fuse D' p (List.Perm.refl (D'.legs p)) v.1 a v.2
        rw [fuse_congr (setLegs_self D' p) (p' := v.1) (q' := a) HEq.rfl HEq.rfl v.2 v.2] at h2
        rw [h2, setLegs_fuse D' p hperm' v.1 a v.2, hf]
    rwa [e2] at h1
  · obtain ⟨D', ℓ', hℓ', e⟩ := exists_linkRelator_eq (k := k) κ' p D ℓ
    rw [← e]
    suffices H : ∀ (n : ℕ) (D : TangleDiagram S) (ℓ : D.L), D.numLegs s = n → ℓ ∈ D.legs p →
        linkRelator (k := k) κ' p D ℓ ∈
          (allLinkRelators κ p).map (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ) from
      H _ D' ℓ' rfl hℓ'
    clear e hℓ' ℓ' D' ℓ D
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro D ℓ hn hℓ
    have hq : ℓ ∉ D.legs s := fun h => D.legs_disjoint p s hp hℓ h
    set N := (allLinkRelators (k := k) κ p).map
      (symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ)
    rw [linkRelator_congr κ' p (setLegs_self D s).symm (ℓ' := ℓ) HEq.rfl]
    refine mem_of_swap_sub_mem_of_sum_mem N
      (fun l => linkRelator (k := k) κ' p (D.setLegs s l) ℓ) (D.legs s) ?_ ?_
    · intro u w x y hl
      have hxy : x ≠ y := ne_of_perm_legs D hl
      have hyℓ : y ≠ ℓ := fun h => hq (h ▸ hl.mem_iff.mp (by simp))
      rw [linkRelator_setLegs_sub (Or.inl hs') D hp hℓ hl hxy hyℓ]
      refine ih _ ?_ _ _ rfl ?_
      · rw [← hn]
        exact numLegs_setLegs_fuse_lt D hl hxy le_rfl
      · have h := mem_fuse_legs (D.setLegs s (u ++ x :: y :: w)) hxy p ⟨ℓ, hyℓ.symm⟩
        rw [setLegs_legs_of_ne D _ hp] at h
        exact h.mpr hℓ
    · have key : symmetrizationAt k s κ κ' (Or.inl ⟨hs, hs'⟩) hκ (linkRelator κ p D ℓ) =
          ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map
            fun l => linkRelator (k := k) κ' p (D.setLegs s l) ℓ).sum := by
        rw [List.map_congr_left fun l _ => linkRelator_setLegs κ' D hp l ℓ, ← finset_sum_list_sum,
          Finset.smul_sum, linkRelator, map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact (lift_of _ _ _ _ _ _ _).trans
            (orderingSum_fuse (κ' := κ') (fun n => ((n.factorial : k))⁻¹) D v.1 ℓ v.2 hq)
        · rw [map_zero, List.sum_map_zero, smul_zero]
      refine (Submodule.smul_mem_iff N (inv_ne_zero (a := (((D.numLegs s).factorial : ℕ) : k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (D.numLegs s))))).mp ?_
      rw [← key]
      exact Submodule.mem_map_of_mem (linkRelator_mem_allLinkRelators κ p D ℓ)

/-- Link relators of diagrams on strands are symmetrizations of link relators of free legs. -/
theorem allLinkRelators_le_map_symmetrization (p : S) :
    ∀ (l : List S) (κ κ' : S → SiteKind) (hl : l.Nodup)
      (h : ∀ t ∈ l, κ t = SiteKind.asterisk ∧ κ' t = SiteKind.interval)
      (hκ : ∀ t, t ∉ l → κ' t = κ t),
      allLinkRelators (k := k) κ' p ≤
        (allLinkRelators κ p).map (symmetrization k l κ κ' hl h hκ) := by
  intro l
  induction l with
  | nil =>
    intro κ κ' hl h hκ
    obtain rfl : κ' = κ := funext fun t => hκ t List.not_mem_nil
    have e : symmetrization k [] κ' κ' hl h hκ = LinearMap.id := hom_ext fun D => by
      rw [LinearMap.id_apply]
      exact (lift_of _ _ _ _ _ _ D).trans (by simp)
    rw [e, Submodule.map_id]
  | cons a l ih =>
    intro κ κ' hl h hκ
    obtain ⟨hal, hl'⟩ := List.nodup_cons.mp hl
    set κm := Function.update κ a SiteKind.interval with hκm
    have hm : ∀ t, t ≠ a → κm t = κ t := fun t ht => Function.update_of_ne ht _ _
    have h' : ∀ t ∈ l, κm t = SiteKind.asterisk ∧ κ' t = SiteKind.interval := fun t ht =>
      ⟨(hm t fun e => hal (e ▸ ht)).trans (h t (List.mem_cons_of_mem _ ht)).1,
        (h t (List.mem_cons_of_mem _ ht)).2⟩
    have hκ' : ∀ t, t ∉ l → κ' t = κm t := by
      intro t ht
      by_cases hta : t = a
      · subst hta
        rw [(h t List.mem_cons_self).2, hκm, Function.update_self]
      · rw [hm t hta]
        exact hκ t fun e => (List.mem_cons.mp e).elim hta ht
    have e : symmetrization k (a :: l) κ κ' hl h hκ =
        (symmetrization k l κm κ' hl' h' hκ').comp (symmetrizationAt k a κ κm
          (Or.inl ⟨(h a List.mem_cons_self).1, Function.update_self _ _ _⟩) hm) :=
      LinearMap.ext fun x => symmetrization_eq_comp_symmetrizationAt
        (List.perm_append_singleton a l).symm hl h hκ hl' (h a List.mem_cons_self).1
        (Function.update_self _ _ _) hm h' hκ' x
    rw [e, Submodule.map_comp]
    exact (ih κm κ' hl' h' hκ').trans (Submodule.map_mono
      (allLinkRelators_le_map_symmetrizationAt (h a List.mem_cons_self).1
        (Function.update_self _ _ _) hm p))

/-- The kernel of the symmetrization onto strands followed by the closing of some of them consists
of link relators at these colours, when the symmetrization is injective. -/
theorem ker_closeStrands_comp_symmetrization_le (l : List S) (κ κm κ' : S → SiteKind) (hl : l.Nodup)
    (h : ∀ t ∈ l, κ t = SiteKind.asterisk ∧ κm t = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κm t = κ t)
    (hinj : Function.Injective (symmetrization k l κ κm hl h hκ))
    (h' : ∀ s, κ' s = κm s ∨ (κm s = SiteKind.interval ∧ κ' s = SiteKind.circle))
    (C : Finset S) (hC : ∀ s, κ' s ≠ κm s → s ∈ C) (hC' : ∀ s ∈ C, κm s = SiteKind.interval) :
    LinearMap.ker ((closeStrands k κm κ' h').comp (symmetrization k l κ κm hl h hκ)) ≤
      ⨆ s ∈ C, allLinkRelators κ s := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx
  have h1 := ker_closeStrands_le κm κ' h' C hC hC' (LinearMap.mem_ker.mpr hx)
  have h2 : (⨆ s ∈ C, allLinkRelators (k := k) κm s) ≤
      (⨆ s ∈ C, allLinkRelators κ s).map (symmetrization k l κ κm hl h hκ) := by
    simp only [Submodule.map_iSup]
    exact iSup₂_mono fun s _ => allLinkRelators_le_map_symmetrization s l κ κm hl h hκ
  obtain ⟨y, hy, e⟩ := Submodule.mem_map.mp (h2 h1)
  exact hinj e ▸ hy

end field

end FiniteTypeFoundations

end
