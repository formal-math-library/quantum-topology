import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.CodeDiagram.FourTerm
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Jacobi.SkeletonSpace

/-!
# The four-term relation among chord diagrams on a skeleton

The Jacobi diagrams of the four chord diagrams of a four-term relation satisfy it: two STU
relations turn it into an antisymmetry relation.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord StrandChord.Diagram Jacobi

variable {X : Type} [DecidableEq X]

theorem of_chordTangle_fourTerm (k : Type*) [CommRing k] (κ : X → SiteKind)
    (hκ : ∀ x, κ x = SiteKind.interval ∨ κ x = SiteKind.circle) {T : Fin 4 → Diagram X}
    (hT : IsFourTermQuad T) :
    TangleSpace.of k κ (chordTangle (T 0)) + TangleSpace.of k κ (chordTangle (T 2)) =
      TangleSpace.of k κ (chordTangle (T 1)) + TangleSpace.of k κ (chordTangle (T 3)) := by
  obtain ⟨S, P, Q, W, hS, hmod, hPQ, hW, rfl⟩ := hT
  have hPm : P.2 % 4 = 2 := hmod P (Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩)
  have hQm : Q.2 % 4 = 2 := hmod Q (Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩)
  let p : {z // z ∈ Raw.points S} := ⟨P, Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩⟩
  let q : {z // z ∈ Raw.points S} := ⟨Q, Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩⟩
  -- the legs: the points of `S`, the fixed end `some none`, the moving end `none`
  let τ : Option (Option {z // z ∈ Raw.points S}) → Option (Option {z // z ∈ Raw.points S}) := fun
    | none => some none
    | some none => none
    | some (some z) => some (some (partner z))
  have hτ : Function.Involutive τ := by
    rintro (_ | _ | z)
    · rfl
    · rfl
    · exact congrArg (fun w => some (some w)) (partner_involutive hS z)
  have hτ' : ∀ l, τ l ≠ l := by
    rintro (_ | _ | z) h
    · cases h
    · cases h
    · exact partner_ne hS z (Option.some.inj (Option.some.inj h))
  let key : X × ℕ → Option (Option {z // z ∈ Raw.points S}) → X × ℕ := fun Y l =>
    l.elim Y fun o => o.elim W Subtype.val
  have hinj : ∀ Y : X × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) → Function.Injective (key Y) := by
    intro Y hY a b h
    have h2 : (key Y a).2 = (key Y b).2 := congrArg Prod.snd h
    rcases a with _ | _ | z <;> rcases b with _ | _ | w <;> simp only [key, Option.elim] at h h2
    all_goals first
      | rfl
      | exact congrArg (fun w => some (some w)) (Subtype.ext h)
      | (have := hmod z.1 z.2; omega)
      | (have := hmod w.1 w.2; omega)
      | omega
  have hiso : ∀ (Y : X × ℕ) (hY : Y.2 % 4 = 1 ∨ Y.2 % 4 = 3),
      TangleSpace.of k κ (chordTangle (ofRaw (insert s(W, Y) S))) =
        TangleSpace.of k κ (placedTangle (key Y) τ hτ hτ') := by
    intro Y hY
    refine TangleSpace.of_iso
      (chordTangle_ofRaw_iso hτ hτ' (hinj Y hY) (isValid_insert_of_mod hS hmod hW hY) ?_ ?_ κ)
    · rintro (_ | _ | z)
      · exact Finset.mem_insert.mpr (Or.inl Sym2.eq_swap)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mk_partner_mem z)
    · intro z hz
      rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with (rfl | rfl) | hz
      · exact ⟨some none, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (some ⟨z, hz⟩), rfl⟩
  -- the two diagrams with the moving end next to an end of the fixed chord differ by STU
  have hstu : ∀ r : {z // z ∈ Raw.points S},
      ∃ h : (none : Option (Option {z // z ∈ Raw.points S})) ≠ some (some r),
        TangleSpace.of k κ (placedTangle (key (r.1.1, r.1.2 - 1)) τ hτ hτ') -
          TangleSpace.of k κ (placedTangle (key (r.1.1, r.1.2 + 1)) τ hτ hτ') =
        TangleSpace.of k κ
          ((placedTangle (key (r.1.1, r.1.2 - 1)) τ hτ hτ').fuse none (some (some r)) h) := by
    intro r
    have hr := hmod r.1 r.2
    have hY0 : (r.1.2 - 1) % 4 = 1 ∨ (r.1.2 - 1) % 4 = 3 := by omega
    have hY1 : (r.1.2 + 1) % 4 = 1 ∨ (r.1.2 + 1) % 4 = 3 := by omega
    have h0 := hinj (r.1.1, r.1.2 - 1) hY0
    obtain ⟨l₁, l₂, hsplit⟩ := exists_sortByHeight_eq_append h0 (p := none) (q := some (some r))
      rfl (show r.1.2 - 1 < r.1.2 by omega) (by
        intro a _
        show (key _ a).2 ≤ r.1.2 - 1 ∨ r.1.2 ≤ (key _ a).2
        rcases a with _ | _ | z <;> simp only [key, Option.elim] <;> omega)
    have hne : (none : Option (Option {z // z ∈ Raw.points S})) ≠ some (some r) := nofun
    refine ⟨hne, of_pairingFamily_sub (S := X) hτ hτ' k κ (hκ _) l₁ l₂ hne
      (ls := sortByHeight (key (r.1.1, r.1.2 - 1))) (ls' := sortByHeight (key (r.1.1, r.1.2 + 1)))
      hsplit ?_ _ _ _ _ _ _⟩
    refine sortByHeight_map h0 (hinj _ hY1) (Equiv.swap none (some (some r))) ?_ ?_
    · rintro (_ | _ | z)
      · rw [Equiv.swap_apply_left]
        rfl
      · rw [Equiv.swap_apply_of_ne_of_ne (a := none) (b := some (some r)) (by simp) (by simp)]
        rfl
      · by_cases hz : z = r
        · subst hz
          rw [Equiv.swap_apply_right]
          rfl
        · rw [Equiv.swap_apply_of_ne_of_ne (a := none) (b := some (some r)) (by simp)
            (by simpa using hz)]
          rfl
    · intro a b hab hlt
      have hval : ∀ c : Option (Option {z // z ∈ Raw.points S}),
          (key (r.1.1, r.1.2 + 1) (Equiv.swap none (some (some r)) c)).2 =
          if c = none then r.1.2 else if c = some (some r) then r.1.2 + 1
          else (key (r.1.1, r.1.2 - 1) c).2 := by
        intro c
        by_cases hc : c = none
        · subst hc
          rw [Equiv.swap_apply_left, if_pos rfl]
          rfl
        · rw [if_neg hc]
          by_cases hc' : c = some (some r)
          · subst hc'
            rw [Equiv.swap_apply_right, if_pos rfl]
            rfl
          · rw [Equiv.swap_apply_of_ne_of_ne hc hc', if_neg hc']
            rcases c with _ | _ | z
            · exact absurd rfl hc
            · rfl
            · rfl
      have hne : ∀ c : {z // z ∈ Raw.points S}, c ≠ r → c.1.1 = r.1.1 → c.1.2 ≠ r.1.2 :=
        fun c hc h1 h2 => hc (Subtype.ext (Prod.ext h1 h2))
      rw [hval a, hval b]
      rcases a with _ | _ | z <;> rcases b with _ | _ | w <;>
        simp only [key, Option.elim, Option.some.injEq, reduceCtorEq, if_true, if_false]
          at hab hlt ⊢
      all_goals try split_ifs
      all_goals subst_vars
      all_goals first
        | omega
        | (have := hmod z.1 z.2; omega)
        | (have := hmod w.1 w.2; omega)
        | (have := hne w ‹_› hab.symm; have := hmod w.1 w.2; omega)
  obtain ⟨hp, h01⟩ := hstu p
  obtain ⟨hq, h23⟩ := hstu q
  have hpq : partner p = q := partner_eq hS hPQ
  have hne : p ≠ q := fun h => hS.1 _ hPQ (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val h))
  -- and the two diagrams with a trivalent vertex differ by antisymmetry
  have hP1 : ((P.1, P.2 - 1) : X × ℕ).2 % 4 = 1 ∨ ((P.1, P.2 - 1) : X × ℕ).2 % 4 = 3 := by
    simp only; omega
  have hQ1 : ((Q.1, Q.2 - 1) : X × ℕ).2 % 4 = 1 ∨ ((Q.1, Q.2 - 1) : X × ℕ).2 % 4 = 3 := by
    simp only; omega
  have hfuse : TangleSpace.of k κ
        ((placedTangle (key (Q.1, Q.2 - 1)) τ hτ hτ').fuse none (some (some q)) hq) =
      - TangleSpace.of k κ
        ((placedTangle (key (P.1, P.2 - 1)) τ hτ hτ').fuse none (some (some p)) hp) := by
    rw [← TangleSpace.of_swapSlots (k := k) (κ := κ)
      ((placedTangle (key (P.1, P.2 - 1)) τ hτ hτ').fuse none (some (some p)) hp)
      (none : Option (Fin 0)) (i := 0) (j := 1) (by decide)]
    refine (TangleSpace.of_iso (pairingFamily_fuse_iso hτ hτ' κ _ _ none (some (some p))
      (some (some q)) (congrArg (fun w => some (some w)) hpq) hp hq _ _ _ _ _ _ ?_)).symm
    intro x
    set σ : Equiv.Perm (Option (Option {z // z ∈ Raw.points S})) :=
      Equiv.swap (some (some p)) none * Equiv.swap none (some (some q))
    have hpq' : (some (some p) : Option (Option {z // z ∈ Raw.points S})) ≠ some (some q) :=
      fun h =>
      hne (Option.some.inj (Option.some.inj h))
    have hσm : σ none = some (some q) := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hpq') hq.symm]
    have hσp : σ (some (some p)) = none := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp.symm hpq', Equiv.swap_apply_left]
    have hσq : σ (some (some q)) = some (some p) := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    have hσo : ∀ c, c ≠ none → c ≠ some (some p) → c ≠ some (some q) → σ c = c := by
      intro c h1 h2 h3
      simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h1]
    have key1 : ∀ c, c ≠ some (some q) →
        (key (P.1, P.2 - 1) (σ c)).1 = (key (Q.1, Q.2 - 1) c).1 := by
      intro c hc
      by_cases h1 : c = none
      · subst h1; rw [hσm]; rfl
      · by_cases h2 : c = some (some p)
        · subst h2; rw [hσp]; rfl
        · rw [hσo c h1 h2 hc]
          rcases c with _ | _ | z
          · exact absurd rfl h1
          · rfl
          · rfl
    refine eq_of_increasing (key := key (P.1, P.2 - 1))
      ((pairwise_sortByHeight (hinj _ hP1) x).filter _) ?_ ?_
    · rw [List.pairwise_map]
      refine ((pairwise_sortByHeight (hinj _ hQ1) x).filter _).imp_of_mem ?_
      intro a b ha hb hlt
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      have hs : (key (Q.1, Q.2 - 1) a).1 = (key (Q.1, Q.2 - 1) b).1 :=
        ((mem_sortByHeight _).mp ha.1).trans ((mem_sortByHeight _).mp hb.1).symm
      have hval : ∀ c, c ≠ some (some q) → (key (P.1, P.2 - 1) (σ c)).2 =
          if c = none then Q.2 else if c = some (some p) then P.2 - 1
          else (key (Q.1, Q.2 - 1) c).2 := by
        intro c hc
        by_cases h1 : c = none
        · subst h1; rw [hσm, if_pos rfl]; rfl
        · rw [if_neg h1]
          by_cases h2 : c = some (some p)
          · subst h2; rw [hσp, if_pos rfl]; rfl
          · rw [hσo c h1 h2 hc, if_neg h2]
            rcases c with _ | _ | z
            · exact absurd rfl h1
            · rfl
            · rfl
      have hneq : ∀ c : {z // z ∈ Raw.points S}, c ≠ q → c.1.1 = Q.1 → c.1.2 ≠ Q.2 :=
        fun c hc h1 h2 => hc (Subtype.ext (Prod.ext h1 h2))
      have hnep : ∀ c : {z // z ∈ Raw.points S}, c ≠ p → c.1.1 = P.1 → c.1.2 ≠ P.2 :=
        fun c hc h1 h2 => hc (Subtype.ext (Prod.ext h1 h2))
      rw [hval a ha.2, hval b hb.2]
      have hpv : p.1 = P := rfl
      have hqv : q.1 = Q := rfl
      have ha2 := ha.2
      have hb2 := hb.2
      rcases a with _ | _ | z <;> rcases b with _ | _ | w <;>
        simp only [key, Option.elim, Option.some.injEq, reduceCtorEq, ne_eq,
          not_false_eq_true, if_true, if_false] at hs hlt ha2 hb2 ⊢
      all_goals try split_ifs
      all_goals subst_vars
      all_goals try simp only [hpv] at hs hlt ⊢
      all_goals first
        | omega
        | (have := hmod z.1 z.2; omega)
        | (have := hmod w.1 w.2; omega)
        | (have h : P.2 ≠ Q.2 := hneq p hne hs.symm; omega)
        | (have := hneq w hb2 hs.symm; have := hmod w.1 w.2; omega)
    · intro c
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, mem_sortByHeight]
      constructor
      · rintro ⟨hc, hcp⟩
        refine ⟨σ.symm c, ⟨?_, ?_⟩, σ.apply_symm_apply c⟩
        · rw [← hc, ← key1 (σ.symm c) ?_, σ.apply_symm_apply]
          intro h
          exact hcp (by rw [← σ.apply_symm_apply c, h, hσq])
        · intro h
          exact hcp (by rw [← σ.apply_symm_apply c, h, hσq])
      · rintro ⟨d, ⟨hd, hdq⟩, rfl⟩
        refine ⟨(key1 d hdq).trans hd, ?_⟩
        rw [← hσq]
        exact σ.injective.ne hdq
  simp only [rawFourTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hiso _ hP1, hiso (P.1, P.2 + 1) (by simp only; omega), hiso _ hQ1,
    hiso (Q.1, Q.2 + 1) (by simp only; omega)]
  rw [← sub_eq_zero]
  rw [add_sub_add_comm]
  exact (congrArg₂ (· + ·) h01 (h23.trans hfuse)).trans (add_neg_cancel _)

end FiniteTypeFoundations

end
