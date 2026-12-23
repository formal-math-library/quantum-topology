/-
Operations of diagrams with numbered holes: one diagram in one hole.
-/
import Canon.Lemmas.BarNatan.OperationLaws

/-!
# Diagrams with numbered holes and their operations

In an operad it is the same to place one operation into one input and to place operations into all
the inputs at once.  This file proves it for operations of diagrams whose holes are numbered and
coloured, the result of placing diagrams into holes being given by a relation, and compares the
numberings of the holes that occur.

## Main results

* `BarNatan.FilledDiagram.op_join`: operations that are compatible with placing one diagram into
  one hole are compatible with placing diagrams into all the holes.
* `BarNatan.FilledDiagram.eq_of_numbering`: two numberings that list the holes in one order give
  one diagram.
* `BarNatan.strictMono_sigmaAssoc`: the holes of diagrams that are placed in two stages are numbered
  in one order.
-/

namespace BarNatan

variable {K : Type*}

/-- A diagram of the kind `𝒟` with numbered holes, together with an element for every hole. -/
abbrev FilledDiagram (𝒟 : ∀ d : ℕ, (Fin d → K) → K → Type*) (P : K → Type*) (k : K) : Type _ :=
  (d : ℕ) × (ks : Fin d → K) × 𝒟 d ks k × ∀ i, P (ks i)

variable {𝒟 : ∀ d : ℕ, (Fin d → K) → K → Type*} {P : K → Type*}

namespace FilledDiagram

/-- The diagrams whose holes are those of the filled diagrams `Φ i`, one after the other. -/
abbrev Joint {d : ℕ} {ks : Fin d → K} (Φ : ∀ i, FilledDiagram 𝒟 P (ks i)) (k : K) : Type _ :=
  𝒟 (∑ i, (Φ i).1) (fun c => (Φ (finSigmaFinEquiv.symm c).1).2.1 (finSigmaFinEquiv.symm c).2) k

/-- A diagram whose holes are those of the filled diagrams `Φ i`, with their elements. -/
abbrev join {d : ℕ} {ks : Fin d → K} {k : K} (Φ : ∀ i, FilledDiagram 𝒟 P (ks i))
    (F : Joint Φ k) : FilledDiagram 𝒟 P k :=
  ⟨_, _, F, fun c => (Φ (finSigmaFinEquiv.symm c).1).2.2.2 (finSigmaFinEquiv.symm c).2⟩

/-- A family indexed by the holes of the filled diagrams `Φ i`, indexed by these holes one after
the other. -/
abbrev flat {d : ℕ} {ks : Fin d → K} {Φ : ∀ i, FilledDiagram 𝒟 P (ks i)}
    (Ψ : ∀ i j, FilledDiagram 𝒟 P ((Φ i).2.1 j)) (c : Fin (∑ i, (Φ i).1)) :
    FilledDiagram 𝒟 P
      ((Φ (finSigmaFinEquiv.symm c).1).2.1 (finSigmaFinEquiv.symm c).2) :=
  Ψ (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2

end FilledDiagram

open FilledDiagram in
/-- **Placing one diagram into one hole is enough.**  Let `op` be operations of diagrams with
numbered holes, and let `Sub D Φ F` say that `F` is the result of placing the diagrams `Φ i` into
the holes of `D`.  If the radial diagrams `R k` are units for this and act as identities, if the
result does not depend on the order in which diagrams are placed into holes in two stages, and if
placing one diagram into one hole, with radial diagrams in the other holes, composes the
operations, then placing diagrams into all the holes at once composes the operations. -/
theorem FilledDiagram.op_join
    (op : ∀ {d : ℕ} {ks : Fin d → K} {k : K}, 𝒟 d ks k → (∀ i, P (ks i)) → P k)
    (Sub : ∀ {d : ℕ} {ks : Fin d → K} {k : K}, 𝒟 d ks k → ∀ Φ : ∀ i, FilledDiagram 𝒟 P (ks i),
      Joint Φ k → Prop)
    (hex : ∀ {d : ℕ} {ks : Fin d → K} {k : K} (D : 𝒟 d ks k) (Φ : ∀ i, FilledDiagram 𝒟 P (ks i)),
      ∃ F, Sub D Φ F)
    (R : ∀ k, 𝒟 1 (fun _ => k) k)
    (hR : ∀ (k : K) (z : P k), op (R k) (fun _ => z) = z)
    (hright : ∀ {d : ℕ} {ks : Fin d → K} {k : K} (D : 𝒟 d ks k) (x : ∀ i, P (ks i))
      (F : Joint (fun i => ⟨1, fun _ => ks i, R (ks i), fun _ => x i⟩) k),
      Sub D (fun i => ⟨1, fun _ => ks i, R (ks i), fun _ => x i⟩) F → join _ F = ⟨d, ks, D, x⟩)
    (hleft : ∀ {k : K} (φ : FilledDiagram 𝒟 P k)
      (F : Joint (ks := fun _ : Fin 1 => k) (fun _ => φ) k), Sub (R k) (fun _ => φ) F →
      join (ks := fun _ => k) (fun _ => φ) F = φ)
    (hassoc : ∀ {d : ℕ} {ks : Fin d → K} {k : K} {D : 𝒟 d ks k}
      {Φ : ∀ i, FilledDiagram 𝒟 P (ks i)} {F : Joint Φ k}
      {Ψ : ∀ i j, FilledDiagram 𝒟 P ((Φ i).2.1 j)} {H : ∀ i, Joint (Ψ i) (ks i)}
      {T : Joint (fun i => join (Ψ i) (H i)) k}
      {W : Joint (flat Ψ) k}, Sub D Φ F → (∀ i, Sub (Φ i).2.2.1 (Ψ i) (H i)) →
      Sub D (fun i => join (Ψ i) (H i)) T → Sub F (flat Ψ) W →
      join (fun i => join (Ψ i) (H i)) T = join (flat Ψ) W)
    (hone : ∀ {d : ℕ} {ks : Fin d → K} {k : K} (D : 𝒟 d ks k) (i : Fin d)
      (Φ : ∀ i, FilledDiagram 𝒟 P (ks i)) (F : Joint Φ k), Sub D Φ F →
      (∀ j ≠ i, ∃ z, Φ j = ⟨1, fun _ => ks j, R (ks j), fun _ => z⟩) →
      op F (join Φ F).2.2.2 = op D fun i => op (Φ i).2.2.1 (Φ i).2.2.2)
    {d : ℕ} {ks : Fin d → K} {k : K} (D : 𝒟 d ks k) (Φ : ∀ i, FilledDiagram 𝒟 P (ks i))
    (F : Joint Φ k) (h : Sub D Φ F) :
    op F (join Φ F).2.2.2 = op D fun i => op (Φ i).2.2.1 (Φ i).2.2.2 := by
  classical
  -- fill the holes in `S` and leave the others as they are
  have key : ∀ (S : Finset (Fin d)) (Φ' : ∀ i, FilledDiagram 𝒟 P (ks i)) (F : Joint Φ' k),
      (∀ i ∈ S, Φ' i = Φ i) → (∀ i ∉ S, Φ' i = ⟨1, fun _ => ks i, R (ks i),
        fun _ => op (Φ i).2.2.1 (Φ i).2.2.2⟩) → Sub D Φ' F →
      op F (join Φ' F).2.2.2 = op D fun i => op (Φ i).2.2.1 (Φ i).2.2.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro Φ' F _ h' hF
      obtain rfl : Φ' = fun i => ⟨1, fun _ => ks i, R (ks i),
        fun _ => op (Φ i).2.2.1 (Φ i).2.2.2⟩ := funext fun i => h' i (Finset.notMem_empty i)
      exact congrArg (fun φ : FilledDiagram 𝒟 P k => op φ.2.2.1 φ.2.2.2) (hright D _ F hF)
    | insert i S hi ih =>
      intro Φ'' F'' hS hS' hF''
      obtain ⟨Φ', hi', hj⟩ : ∃ Φ' : ∀ i, FilledDiagram 𝒟 P (ks i),
          Φ' i = ⟨1, fun _ => ks i, R (ks i), fun _ => op (Φ i).2.2.1 (Φ i).2.2.2⟩ ∧
          ∀ j ≠ i, Φ' j = Φ'' j :=
        ⟨Function.update Φ'' i _, Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩
      obtain ⟨F', hF'⟩ := hex D Φ'
      have h1 := ih Φ' F' (fun j hjS => (hj j fun e => hi (e ▸ hjS)).trans
        (hS j (Finset.mem_insert_of_mem hjS))) (fun j hjS => by
          obtain rfl | hji := eq_or_ne j i
          · exact hi'
          · exact (hj j hji).trans (hS' j (by simp [hji, hjS]))) hF'
      have hψ : ∀ j, ∃ ψ : ∀ l, FilledDiagram 𝒟 P ((Φ' j).2.1 l),
          (∀ l, op (ψ l).2.2.1 (ψ l).2.2.2 = (Φ' j).2.2.2 l) ∧
          (∀ l l', (j = i → l = l') ∧
            (j ≠ i → ∃ z, ψ l = ⟨1, fun _ => (Φ' j).2.1 l, R _, fun _ => z⟩)) ∧
          ∀ H : Joint ψ (ks j), Sub (Φ' j).2.2.1 ψ H → join ψ H = Φ'' j := by
        intro j
        obtain rfl | hji := eq_or_ne j i
        · rw [hi', hS j (Finset.mem_insert_self _ _)]
          exact ⟨fun _ => Φ j, fun _ => rfl, fun l l' => ⟨fun _ => Subsingleton.elim _ _,
            fun h => absurd rfl h⟩, fun H hH => hleft _ H hH⟩
        · rw [← hj j hji]
          exact ⟨fun l => ⟨1, fun _ => (Φ' j).2.1 l, R _, fun _ => (Φ' j).2.2.2 l⟩,
            fun l => hR _ _, fun l l' => ⟨fun h => absurd h hji, fun _ => ⟨_, rfl⟩⟩,
            fun H hH => hright _ _ H hH⟩
      choose ψ hψ1 hψ2 hψ3 using hψ
      choose H hH using fun j => hex (Φ' j).2.2.1 (ψ j)
      obtain rfl : (fun j => join (ψ j) (H j)) = Φ'' := funext fun j => hψ3 j (H j) (hH j)
      obtain ⟨W, hW⟩ := hex F' (flat ψ)
      have h2 := congrArg (fun φ : FilledDiagram 𝒟 P k => op φ.2.2.1 φ.2.2.2)
        (hassoc hF' hH hF'' hW)
      refine h2.trans (Eq.trans ?_ h1)
      have hl : 0 < (Φ' i).1 := by rw [hi']; exact Nat.one_pos
      refine (hone F' (finSigmaFinEquiv ⟨i, ⟨0, hl⟩⟩) _ W hW fun c hc => ?_).trans
        (congrArg (op F') (funext fun c => hψ1 _ _))
      refine (hψ2 _ _ (finSigmaFinEquiv.symm c).2).2 fun hci => hc ?_
      obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      rw [Equiv.symm_apply_apply] at hci
      obtain rfl : j = i := hci
      rw [(hψ2 j l ⟨0, hl⟩).1 rfl]
  exact key Finset.univ Φ F (fun _ _ => rfl) (fun i hi => absurd (Finset.mem_univ i) hi) h

/-- Two numberings of one set of holes that list the holes in the same order give the same filled
diagram. -/
theorem FilledDiagram.eq_of_numbering {ι : Type*} {ls : ι → K} {k : K} (x : ∀ i, P (ls i))
    {n n' : ℕ} (τ : ι ≃ Fin n) (τ' : ι ≃ Fin n') (h : StrictMono (τ.symm.trans τ'))
    (S : ∀ {n : ℕ} (τ : ι ≃ Fin n), 𝒟 n (fun c => ls (τ.symm c)) k → Prop)
    (hS : ∀ {n : ℕ} {τ : ι ≃ Fin n} {F F'}, S τ F → S τ F' → F = F')
    {F : 𝒟 n (fun c => ls (τ.symm c)) k} {F' : 𝒟 n' (fun c => ls (τ'.symm c)) k}
    (hF : S τ F) (hF' : S τ' F') :
    (⟨n, _, F, fun c => x (τ.symm c)⟩ : FilledDiagram 𝒟 P k) =
      ⟨n', _, F', fun c => x (τ'.symm c)⟩ := by
  obtain rfl : n = n' := by simpa using Fintype.card_congr (τ.symm.trans τ')
  obtain rfl : τ = τ' := by
    have := Subsingleton.elim (h.orderIsoOfSurjective _ (τ.symm.trans τ').surjective)
      (OrderIso.refl _)
    ext a
    have h2 := congrArg (fun e : Fin n ≃o Fin n => e (τ a)) this
    simpa using congrArg Fin.val h2.symm
  rw [hS hF hF']

section Numbering

variable {m : ℕ} {e : Fin m → ℕ}

/-- The numbering `finSigmaFinEquiv` is lexicographic. -/
theorem lex_of_finSigmaFinEquiv_lt {x y : Σ i, Fin (e i)}
    (h : finSigmaFinEquiv x < finSigmaFinEquiv y) :
    x.1 < y.1 ∨ ∃ (i : Fin m) (a b : Fin (e i)), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ a < b := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain hij | rfl | hij := lt_trichotomy i j
  · exact Or.inl hij
  · obtain hab | rfl | hab := lt_trichotomy a b
    · exact Or.inr ⟨i, a, b, rfl, rfl, hab⟩
    · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_asymm (finSigmaFinEquiv_lt_of_snd_lt i b a hab))
  · exact absurd h (lt_asymm (finSigmaFinEquiv_lt_of_fst_lt j i b a hij))

/-- The holes of diagrams that are placed into holes in two stages are numbered in one order,
whichever stage comes first. -/
theorem strictMono_sigmaAssoc (l : ∀ i, Fin (e i) → ℕ) :
    StrictMono (((Equiv.sigmaCongrLeft' (β := fun p : Σ i, Fin (e i) => Fin (l p.1 p.2))
      finSigmaFinEquiv).trans finSigmaFinEquiv).symm.trans
        ((Equiv.sigmaAssoc fun i j => Fin (l i j)).trans
          ((Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv).trans finSigmaFinEquiv))) := by
  have key : ∀ (p p' : Σ i, Fin (e i)) (a : Fin (l p.1 p.2)) (a' : Fin (l p'.1 p'.2)),
      finSigmaFinEquiv p < finSigmaFinEquiv p' →
      finSigmaFinEquiv (n := fun i => ∑ j, l i j) ⟨p.1, finSigmaFinEquiv ⟨p.2, a⟩⟩ <
        finSigmaFinEquiv (n := fun i => ∑ j, l i j) ⟨p'.1, finSigmaFinEquiv ⟨p'.2, a'⟩⟩ := by
    intro p p' a a' h
    obtain hp | ⟨i, b, b', rfl, rfl, hb⟩ := lex_of_finSigmaFinEquiv_lt h
    · exact finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ hp
    · exact finSigmaFinEquiv_lt_of_snd_lt _ _ _ (finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ hb)
  intro c c' h
  rw [← finSigmaFinEquiv.apply_symm_apply c, ← finSigmaFinEquiv.apply_symm_apply c'] at h
  change finSigmaFinEquiv (n := fun i => ∑ j, l i j)
      ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).1,
        finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).2,
          (finSigmaFinEquiv.symm c).2⟩⟩ <
    finSigmaFinEquiv (n := fun i => ∑ j, l i j)
      ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c').1).1,
        finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c').1).2,
          (finSigmaFinEquiv.symm c').2⟩⟩
  generalize finSigmaFinEquiv.symm c = w at h ⊢
  generalize finSigmaFinEquiv.symm c' = w' at h ⊢
  obtain hw | ⟨i, b, b', rfl, rfl, hb⟩ := lex_of_finSigmaFinEquiv_lt h
  · exact key _ _ _ _ (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  · exact finSigmaFinEquiv_lt_of_snd_lt _ _ _ (finSigmaFinEquiv_lt_of_snd_lt _ _ _ hb)

end Numbering

end BarNatan
