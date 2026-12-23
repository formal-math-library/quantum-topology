/-
Placing the free legs of one colour on a circle is an isomorphism, whatever the other components.
-/
import Canon.Lemmas.Jacobi.Wheeling.Bijective

/-!
# Symmetrization at one colour, beside any other components

Let `s` be a colour with link relations, and let the other sites be arbitrary: strands, circles
and further colours. Averaging over all ways to place the legs of the colour `s` on a circle is
then a bijection, from the diagrams with free legs at `s` to the diagrams with a circle at `s`.

The left inverse is the one for a strand at `s`, followed by the map that imposes the link
relations. Carrying a leg from one end of the strand to the other changes nothing in the target:
on average over the orders of the other legs the change is a link relation at `s`, and two orders
give changes that differ by the change for a diagram with fewer legs.

## Main results

* `Checks.MixedSymmetrization.symmetrizationAt_bijective`: the symmetrization map at a colour with
  link relations is bijective.
* `Checks.MixedSymmetrization.nonempty_equiv_circles`: so any set of such colours can be exchanged
  for circles.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

namespace Checks.MixedSymmetrization

section average

variable {k M α : Type*} [Field k] [CharZero k] [AddCommGroup M] [Module k M]

/-- A function of the orders of a list whose sum lies in a subspace, and whose changes under an
exchange of two neighbours lie there, takes its values there. -/
theorem mem_of_sum_permutations_mem (N : Submodule k M) (f : List α → M) (L : List α)
    (hadj : ∀ (u w : List α) (p q : α), (u ++ p :: q :: w).Perm L →
      f (u ++ p :: q :: w) - f (u ++ q :: p :: w) ∈ N)
    (hsum : (L.permutations.map f).sum ∈ N) : f L ∈ N := by
  have hperm : ∀ l l' : List α, l.Perm l' → ∀ u : List α, (u ++ l).Perm L →
      f (u ++ l) - f (u ++ l') ∈ N := by
    intro l l' h
    induction h with
    | nil => exact fun u _ => by simp
    | @cons x l₁ l₂ _ ih => exact fun u hu => by simpa using ih (u ++ [x]) (by simpa using hu)
    | swap x y l₁ => exact fun u hu => hadj u l₁ y x hu
    | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
      exact fun u hu => by
        simpa using N.add_mem (ih₁ u hu) (ih₂ u ((h₁.symm.append_left u).trans hu))
  have hdiff : (L.permutations.map fun l => f L - f l).sum ∈ N := by
    refine list_sum_mem fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact hperm L l (List.mem_permutations.1 hl).symm [] (List.Perm.refl _)
  have h := N.add_mem hdiff hsum
  rw [list_sum_map_sub, sub_add_cancel, List.map_const', List.sum_replicate,
    List.length_permutations, ← Nat.cast_smul_eq_nsmul k] at h
  exact (N.smul_mem_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).1 h

end average

/-- The kind of a site without its link relations. -/
def plainKind : SiteKind → SiteKind
  | SiteKind.circledAsterisk => SiteKind.asterisk
  | c => c

/-- A kind without its link relations is not the kind with link relations. -/
theorem plainKind_ne (c : SiteKind) : plainKind c ≠ SiteKind.circledAsterisk := by
  cases c <;> exact fun h => by cases h

/-- A kind is the same without its link relations, or it is that of a colour with link relations. -/
theorem eq_or_plainKind (c : SiteKind) :
    c = plainKind c ∨ (plainKind c = SiteKind.asterisk ∧ c = SiteKind.circledAsterisk) := by
  cases c <;> simp [plainKind]

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}
  {κ κ' : S → SiteKind}

/-- The kinds with a strand at `s` and no link relations elsewhere. -/
def cutKinds (s : S) (κ : S → SiteKind) : S → SiteKind :=
  Function.update (plainKind ∘ κ) s SiteKind.interval

/-- At `s` there is a strand. -/
theorem cutKinds_self : cutKinds s κ s = SiteKind.interval :=
  Function.update_self _ _ _

/-- Away from `s` the kinds are the given ones without their link relations. -/
theorem cutKinds_of_ne {t : S} (h : t ≠ s) : cutKinds s κ t = plainKind (κ t) :=
  Function.update_of_ne h _ _

/-- None of these kinds has link relations. -/
theorem cutKinds_ne (t : S) : cutKinds s κ t ≠ SiteKind.circledAsterisk := by
  by_cases h : t = s
  · subst h
    rw [cutKinds_self]
    exact fun h => by cases h
  · rw [cutKinds_of_ne h]
    exact plainKind_ne _

variable (k) in
/-- The left inverse of the symmetrization map onto a strand at `s`, followed by the map that
imposes the link relations. -/
def lower (hs : κ s = SiteKind.circledAsterisk) :
    TangleSpace k (cutKinds s κ) →ₗ[k] TangleSpace k κ :=
  (toLinked (plainKind ∘ κ) κ fun t => eq_or_plainKind (κ t)).comp
    (pbwLift k s (plainKind ∘ κ) (cutKinds s κ) (by simp [hs, plainKind]) cutKinds_self
      (fun _ h => cutKinds_of_ne h) cutKinds_ne)

/-- The average over all ways to place the legs at `s` on the strand goes to the diagram with free
legs. -/
theorem lower_orderingSum (hs : κ s = SiteKind.circledAsterisk) (D : TangleDiagram S) :
    lower k hs (orderingSum (cutKinds s κ) s (fun n => ((n.factorial : k))⁻¹) D) = of k κ D := by
  have h0 : (plainKind ∘ κ) s = SiteKind.asterisk := by simp [hs, plainKind]
  have h1 := pbwLift_symmetrizationAt_of (k := k) h0 (cutKinds_self (κ := κ))
    (fun _ h => cutKinds_of_ne h) cutKinds_ne D
  have h2 : symmetrizationAt k s (plainKind ∘ κ) (cutKinds s κ)
      (Or.inl ⟨h0, cutKinds_self⟩) (fun _ h => cutKinds_of_ne h) (of k _ D) =
        orderingSum (cutKinds s κ) s (fun n => ((n.factorial : k))⁻¹) D :=
    lift_of _ _ _ _ _ _ D
  rw [h2] at h1
  rw [lower, LinearMap.comp_apply, h1, toLinked_of]

/-- Carrying a leg from one end of the strand to the other changes nothing. -/
theorem lower_carry (hs : κ s = SiteKind.circledAsterisk) (D : TangleDiagram S) {a : D.L}
    {r : List D.L} (h : (a :: r).Perm (D.legs s)) :
    of k (cutKinds s κ) (D.setLegs s (a :: r)) - of k (cutKinds s κ) (D.setLegs s (r ++ [a]))
      ∈ LinearMap.ker (lower k hs) := by
  suffices H : ∀ (n : ℕ) (D : TangleDiagram S) (a : D.L) (r : List D.L), D.numLegs s = n →
      (a :: r).Perm (D.legs s) →
      of k (cutKinds s κ) (D.setLegs s (a :: r)) - of k (cutKinds s κ) (D.setLegs s (r ++ [a]))
        ∈ LinearMap.ker (lower k hs) from H _ D a r rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D a r hn h
    have hcut : cutKinds s κ s = SiteKind.interval ∨ cutKinds s κ s = SiteKind.circle :=
      Or.inl cutKinds_self
    refine mem_of_sum_permutations_mem _ (fun l => of k (cutKinds s κ) (D.setLegs s (a :: l))
      - of k (cutKinds s κ) (D.setLegs s (l ++ [a]))) r (fun u w p q hr => ?_) ?_
    · have h1 : ((a :: u) ++ p :: q :: w).Perm (D.legs s) := (hr.cons a).trans h
      have h2 : (u ++ p :: q :: (w ++ [a])).Perm (D.legs s) := by
        refine List.Perm.trans ?_ h1
        simpa using List.perm_append_singleton a (u ++ p :: q :: w)
      have hpq : p ≠ q := ne_of_perm_legs D h1
      have haq : a ≠ q := by
        have h3 := h1.nodup_iff.2 (D.legs_nodup s)
        rintro rfl
        simp at h3
      have e1 := of_setLegs_swap_sub (k := k) hcut D h1 hpq
      have e2 := of_setLegs_swap_sub (k := k) hcut D h2 hpq
      have f1 : ((a :: u) ++ p :: q :: w).filterMap (D.keepLeg q)
          = ⟨a, haq⟩ :: (u ++ p :: q :: w).filterMap (D.keepLeg q) := by
        simp [keepLeg, haq]
      have f2 : (u ++ p :: q :: (w ++ [a])).filterMap (D.keepLeg q)
          = (u ++ p :: q :: w).filterMap (D.keepLeg q) ++ [⟨a, haq⟩] := by
        simp [keepLeg, haq, hpq, List.filterMap_append]
      rw [setLegs_fuse D s h1 p q hpq, f1] at e1
      rw [setLegs_fuse D s h2 p q hpq, f2] at e2
      have hlt : (D.fuse p q hpq).numLegs s < n :=
        numLegs_fuse_lt D p q hpq (h1.mem_iff.1 (by simp)) hn.le
      have h3 := ih _ hlt (D.fuse p q hpq) ⟨a, haq⟩
        ((u ++ p :: q :: w).filterMap (D.keepLeg q)) rfl (f1 ▸ h1.filterMap _)
      have h4 := congrArg₂ (· - ·) e1 e2
      simp only [List.cons_append, List.append_assoc] at h4 ⊢
      rw [sub_sub_sub_comm, h4]
      exact h3
    · have ha : a ∈ D.legs s := h.mem_iff.1 List.mem_cons_self
      have h1 := congrArg (lower k hs) (sum_orderingSum_fuse_erase (k := k)
        (fun n => ((n.factorial : k))⁻¹) hcut D a ha)
      have h2 : lower k hs (∑ v : {v : D.L // v ≠ a}, if v.1 ∈ D.legs s then
          orderingSum (cutKinds s κ) s (fun n => ((n.factorial : k))⁻¹) (D.fuse v.1 a v.2)
            else 0) = 0 := by
        rw [map_sum, ← of_link (k := k) D hs ha]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact lower_orderingSum hs _
        · exact map_zero _
      rw [h2, map_smul, eq_comm, smul_eq_zero_iff_right
        (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))] at h1
      have h3 : r.Perm ((D.legs s).erase a) := by
        simpa using h.erase a
      rw [(h3.permutations.map _).sum_eq, LinearMap.mem_ker, ← neg_eq_zero, ← map_neg,
        ← list_sum_map_neg]
      simpa only [neg_sub] using h1

/-- The link relators at the other colours with link relations go to zero. -/
theorem lower_linkRelator (hs : κ s = SiteKind.circledAsterisk) {t : S} (hts : t ≠ s)
    (ht : κ t = SiteKind.circledAsterisk) (D : TangleDiagram S) {ℓ : D.L} (hℓ : ℓ ∈ D.legs t) :
    linkRelator (cutKinds s κ) t D ℓ ∈ LinearMap.ker (lower k hs) := by
  suffices H : ∀ (n : ℕ) (D : TangleDiagram S) (ℓ : D.L), D.numLegs s = n → ℓ ∈ D.legs t →
      linkRelator (cutKinds s κ) t D ℓ ∈ LinearMap.ker (lower k hs) from H _ D ℓ rfl hℓ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D ℓ hn hℓ
    have hcut : cutKinds s κ s = SiteKind.interval ∨ cutKinds s κ s = SiteKind.circle :=
      Or.inl cutKinds_self
    have hℓs : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
    rw [← linkRelator_congr (cutKinds s κ) t (setLegs_self D s) (ℓ := ℓ) (ℓ' := ℓ) HEq.rfl]
    refine mem_of_sum_permutations_mem _
      (fun l => linkRelator (k := k) (cutKinds s κ) t (D.setLegs s l) ℓ) (D.legs s)
      (fun u w p q hl => ?_) ?_
    · have hpq : p ≠ q := ne_of_perm_legs D hl
      have hqℓ : q ≠ ℓ := fun h => hℓs (h ▸ hl.mem_iff.1 (by simp))
      rw [linkRelator_setLegs_sub hcut D hts hℓ hl hpq hqℓ]
      refine ih _ (hn ▸ numLegs_setLegs_fuse_lt D hl hpq le_rfl) _ _ rfl ?_
      have h := mem_fuse_legs (D.setLegs s (u ++ p :: q :: w)) hpq t ⟨ℓ, hqℓ.symm⟩
      rw [setLegs_legs_of_ne D _ hts] at h
      exact h.2 hℓ
    · have h1 : ∀ v : {v : D.L // v ≠ ℓ}, (if v.1 ∈ D.legs t then
          orderingSum (cutKinds s κ) s (fun n => ((n.factorial : k))⁻¹) (D.fuse v.1 ℓ v.2)
            else 0) = ((D.numLegs s).factorial : k)⁻¹ • ((D.legs s).permutations.map fun l =>
              if v.1 ∈ D.legs t then of k (cutKinds s κ) ((D.setLegs s l).fuse v.1 ℓ v.2)
                else 0).sum := by
        intro v
        split_ifs
        · exact orderingSum_fuse _ D v.1 ℓ v.2 hℓs
        · rw [List.sum_map_zero, smul_zero]
      have h2 : lower k hs (∑ v : {v : D.L // v ≠ ℓ}, if v.1 ∈ D.legs t then
          orderingSum (cutKinds s κ) s (fun n => ((n.factorial : k))⁻¹) (D.fuse v.1 ℓ v.2)
            else 0) = 0 := by
        rw [map_sum, ← of_link (k := k) D ht hℓ]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact lower_orderingSum hs _
        · exact map_zero _
      rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.smul_sum, finset_sum_list_sum, map_smul,
        smul_eq_zero_iff_right
          (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))] at h2
      rw [LinearMap.mem_ker, ← h2]
      exact congrArg _ (congrArg _ (List.map_congr_left fun l _ =>
        linkRelator_setLegs (cutKinds s κ) D hts l ℓ))

/-- Rotating the legs on the strand changes nothing. -/
theorem lower_rotate (hs : κ s = SiteKind.circledAsterisk) (D : TangleDiagram S) {l : List D.L}
    (hl : l.Perm (D.legs s)) (n : ℕ) :
    lower k hs (of k (cutKinds s κ) (D.setLegs s (l.rotate n)))
      = lower k hs (of k (cutKinds s κ) (D.setLegs s l)) := by
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    have hln : (l.rotate n).Perm (D.legs s) := (List.rotate_perm l n).trans hl
    rw [← ih, ← List.rotate_rotate l n 1]
    generalize l.rotate n = l' at hln
    rcases l' with _ | ⟨a, r⟩
    · rfl
    · have h := lower_carry (k := k) hs D hln
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
      rw [h, List.rotate_cons_succ, List.rotate_zero]

/-- Diagrams that are identified when the strand at `s` is closed to a circle have the same
image. -/
theorem lower_of_iso (hs : κ s = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) {D E : TangleDiagram S} (h : Iso κ' D E) :
    lower k hs (of k (cutKinds s κ) E) = lower k hs (of k (cutKinds s κ) D) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  obtain ⟨n, hn⟩ : (E.legs s).IsRotated ((D.legs s).map g) := by
    have := hlegs s
    rw [hs'] at this
    exact this
  have hL : ((D.legs s).map g).Perm (E.legs s) := hn ▸ List.rotate_perm _ _
  have hiso : Iso (cutKinds s κ) D (E.setLegs s ((D.legs s).map g)) := by
    refine ⟨f, g, hgraph, fun t => ?_⟩
    by_cases ht : t = s
    · subst ht
      rw [cutKinds_self, setLegs_legs_self E hL]
      rfl
    · rw [cutKinds_of_ne ht, setLegs_legs_of_ne E _ ht]
      have := hlegs t
      rw [hκ t ht] at this
      cases hc : κ t <;> rw [hc] at this <;> exact this
  have h1 := lower_rotate (k := k) hs E (List.Perm.refl _) n
  rw [setLegs_self, hn] at h1
  rw [← h1, of_iso hiso]

variable (k) in
/-- The left inverse of the symmetrization map onto the circle at `s`. -/
def uncircle (hs : κ s = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) : TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  lift (fun D => lower k hs (of k (cutKinds s κ) D)) (fun _ _ h => lower_of_iso hs hs' hκ h)
    (fun D v i j hij => by rw [of_swapSlots D v hij, map_neg])
    (fun D v w hD hvw => by rw [of_ihx D hD hvw, map_add])
    (fun D t l₁ l₂ p q hpq ht hl => by
      have ht' : cutKinds s κ t = SiteKind.interval ∨ cutKinds s κ t = SiteKind.circle := by
        by_cases hts : t = s
        · subst hts
          exact Or.inl cutKinds_self
        · rw [hκ t hts] at ht
          rw [cutKinds_of_ne hts]
          exact ht.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
      rw [of_stu D hpq ht' hl, map_sub])
    (fun D t ℓ ht hℓ => by
      have hts : t ≠ s := by
        rintro rfl
        rw [hs'] at ht
        cases ht
      have h := lower_linkRelator (k := k) hs hts (hκ t hts ▸ ht) D hℓ
      rw [LinearMap.mem_ker, linkRelator, map_sum] at h
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
      split_ifs
      · rfl
      · exact (map_zero _).symm)

/-- **Symmetrization at one colour is an isomorphism.**  Let `s` be a colour with link relations
and let the other sites be strands, circles and colours of any kind. Averaging over the ways to
place the legs of the colour `s` on a circle is a linear bijection onto the diagrams with a circle
at `s`. -/
theorem symmetrizationAt_bijective (hs : κ s = SiteKind.circledAsterisk)
    (hs' : κ' s = SiteKind.circle) (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    Function.Bijective (symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr hs, hs'⟩) hκ) := by
  refine ⟨Function.LeftInverse.injective (g := uncircle k hs hs' hκ) fun x => ?_,
    symmetrizationAt_surjective (Or.inr ⟨Or.inr hs, hs'⟩) hκ⟩
  refine LinearMap.congr_fun (hom_ext (f := (uncircle k hs hs' hκ).comp
    (symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr hs, hs'⟩) hκ)) (g := LinearMap.id) fun D => ?_) x
  have h1 : symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr hs, hs'⟩) hκ (of k κ D) =
      orderingSum κ' s (fun n => ((n.factorial : k))⁻¹) D :=
    lift_of _ _ _ _ _ _ D
  rw [LinearMap.comp_apply, h1, LinearMap.id_apply, ← lower_orderingSum hs D]
  unfold orderingSum
  rw [map_smul, map_list_sum, List.map_map, map_smul, map_list_sum, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => lift_of _ _ _ _ _ _ _

variable (k) in
/-- **All colours on circles.**  One colour after the other, the free legs of any finite set `T` of
colours with link relations are placed on circles: the diagrams with free legs at `T` and those
with a circle at each site of `T` form isomorphic spaces. -/
theorem nonempty_equiv_circles (T : Finset S) (hT : ∀ t ∈ T, κ t = SiteKind.circledAsterisk) :
    Nonempty (TangleSpace k κ ≃ₗ[k]
      TangleSpace k fun t => if t ∈ T then SiteKind.circle else κ t) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨LinearEquiv.refl k _⟩
  | insert a T ha ih =>
    obtain ⟨e⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    refine ⟨e.trans (LinearEquiv.ofBijective _ (symmetrizationAt_bijective (s := a) ?_ ?_ ?_))⟩
    · rw [if_neg ha, hT a (Finset.mem_insert_self a T)]
    · rw [if_pos (Finset.mem_insert_self a T)]
    · intro t ht
      simp only [Finset.mem_insert, ht, false_or]

end Checks.MixedSymmetrization

end
