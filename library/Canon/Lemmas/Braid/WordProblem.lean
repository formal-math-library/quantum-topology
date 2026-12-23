import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Relation
import Canon.Lemmas.Braid.PositiveEmbedding
import Canon.Lemmas.Braid.Garside
import Canon.Braid.Band

/-!
# The word problem of the braid group is decidable

## Monoids presented by length-preserving relations

Let `R` be a finite list of rules `(l, r)` between words over an alphabet `α`. A rewriting step
replaces one occurrence of a left-hand side by the corresponding right-hand side
(`ListRewrite.Step`). When the rules preserve the length and `α` is finite, the words reachable
from a word `u` all have the length of `u`, so there are finitely many of them, and they are
found by saturation: starting from `[u]`, add in each round all one-step rewritings of the words
found so far (`ListRewrite.saturate`). After `(card α) ^ u.length` rounds nothing new can
appear (`ListRewrite.reflTransGen_iff_mem_saturate`).

The saturation is a primitive recursive function, so reachability is a primitive recursive
predicate (`ListRewrite.primrecPred_reflTransGen`). For a monoid presented by the relations
listed in `R`, two words represent the same element exactly when one is reachable from the other
by the rules of `R` and their converses (`ListRewrite.conGen_iff_reflTransGen`), hence equality
in the presented monoid is a primitive recursive predicate on pairs of words
(`ListRewrite.primrecPred_mk_eq`).

## Braid words

A word `W : List (Fin (n - 1) × Bool)` in the Artin generators and their inverses represents
the braid `BraidGroup.mk n (FreeGroup.mk W)`. Equality of the braids of two words is a primitive
recursive, in particular computable, predicate (`Braid.primrecPred_mk_mk_eq`), and the same
holds for words in any finite family of braids and their inverses
(`Braid.primrecPred_lift_mk_eq`), such as the band generators
(`Braid.primrecPred_bandWord_eq`).

The method is Garside's. Equality in the positive braid monoid is decidable, because Artin's
relations preserve the length of a word and the class of a positive word is therefore finite
(`ListRewrite.primrecPred_mk_eq`). The inverse of a generator is a positive braid times the
inverse of the central element `Δ ^ 2`, so a word `W` with `k` inverse letters represents
`P * (Δ ^ 2) ^ (-k)` for a positive word `P` computed letter by letter
(`Braid.mk_mk_eq_positivePart`). Two words then represent the same braid exactly when two
positive words do (`Braid.mk_mk_eq_iff`), which is a question in the positive braid monoid by
Garside's embedding theorem (`Braid.positiveWordBraid_eq_iff`).
-/

namespace ListRewrite

variable {α : Type*}

/-- One rewriting step for a list `R` of rules: `v` arises from `w` by replacing one occurrence
of the left-hand side of a rule by its right-hand side. -/
def Step (R : List (List α × List α)) (w v : List α) : Prop :=
  ∃ p ∈ R, ∃ x y : List α, w = x ++ p.1 ++ y ∧ v = x ++ p.2 ++ y

/-- A rewriting step with length-preserving rules preserves the length. -/
theorem Step.length_eq {R : List (List α × List α)} (hR : ∀ p ∈ R, p.1.length = p.2.length)
    {w v : List α} (h : Step R w v) : v.length = w.length := by
  obtain ⟨p, hp, x, y, rfl, rfl⟩ := h
  simp [hR p hp]

/-- Rewriting steps are compatible with concatenation on the left. -/
theorem Step.append_left {R : List (List α × List α)} {w v : List α} (h : Step R w v)
    (z : List α) : Step R (z ++ w) (z ++ v) := by
  obtain ⟨p, hp, x, y, rfl, rfl⟩ := h
  exact ⟨p, hp, z ++ x, y, by simp, by simp⟩

/-- Rewriting steps are compatible with concatenation on the right. -/
theorem Step.append_right {R : List (List α × List α)} {w v : List α} (h : Step R w v)
    (z : List α) : Step R (w ++ z) (v ++ z) := by
  obtain ⟨p, hp, x, y, rfl, rfl⟩ := h
  exact ⟨p, hp, x, y ++ z, by simp, by simp⟩

/-- A rewriting step for the rules `R` and their converses can be reversed. -/
theorem Step.symm {R : List (List α × List α)} {w v : List α}
    (h : Step (R ++ R.map Prod.swap) w v) : Step (R ++ R.map Prod.swap) v w := by
  obtain ⟨p, hp, x, y, rfl, rfl⟩ := h
  refine ⟨p.swap, ?_, x, y, rfl, rfl⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact List.mem_append_right _ (List.mem_map_of_mem hp)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact List.mem_append_left _ (by simpa using hq)

/-- Rewriting with length-preserving rules preserves the length. -/
theorem length_eq_of_reflTransGen {R : List (List α × List α)}
    (hR : ∀ p ∈ R, p.1.length = p.2.length) {u v : List α}
    (h : Relation.ReflTransGen (Step R) u v) : v.length = u.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.length_eq hR, ih]

section Decidable

variable [DecidableEq α]

/-- The list of all words obtained from `w` by one rewriting step. -/
def rewrites (R : List (List α × List α)) (w : List α) : List (List α) :=
  R.flatMap fun p => (List.range (w.length + 1)).filterMap fun i =>
    if (w.drop i).take p.1.length = p.1 then
      some (w.take i ++ p.2 ++ w.drop (i + p.1.length))
    else none

/-- The members of `rewrites R w` are the results of one rewriting step from `w`. -/
theorem mem_rewrites {R : List (List α × List α)} {w v : List α} :
    v ∈ rewrites R w ↔ Step R w v := by
  constructor
  · intro h
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.1 h
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hv
    split_ifs at hi with hc
    · refine ⟨p, hp, w.take i, w.drop (i + p.1.length), ?_, (Option.some.inj hi).symm⟩
      have h₁ : w.drop i = p.1 ++ w.drop (i + p.1.length) := by
        conv_lhs => rw [← List.take_append_drop p.1.length (w.drop i), hc]
        rw [List.drop_drop]
      conv_lhs => rw [← List.take_append_drop i w, h₁]
      exact (List.append_assoc _ _ _).symm
  · rintro ⟨p, hp, x, y, rfl, rfl⟩
    refine List.mem_flatMap.2 ⟨p, hp, List.mem_filterMap.2 ⟨x.length, ?_, ?_⟩⟩
    · simp
      omega
    · simp

/-- The words reached from `u` by at most `k` rounds of rewriting. -/
def saturate (R : List (List α × List α)) (k : ℕ) (u : List α) : List (List α) :=
  (fun L => L ++ L.flatMap (rewrites R))^[k] [u]

/-- No round of rewriting leaves the start word alone. -/
theorem saturate_zero (R : List (List α × List α)) (u : List α) : saturate R 0 u = [u] :=
  rfl

/-- One more round adds the one-step rewritings of all words found so far. -/
theorem saturate_succ (R : List (List α × List α)) (k : ℕ) (u : List α) :
    saturate R (k + 1) u = saturate R k u ++ (saturate R k u).flatMap (rewrites R) := by
  rw [saturate, Function.iterate_succ_apply']
  rfl

/-- A word is found after `k + 1` rounds when it was found after `k` rounds or is a one-step
rewriting of such a word. -/
theorem mem_saturate_succ {R : List (List α × List α)} {k : ℕ} {u v : List α} :
    v ∈ saturate R (k + 1) u ↔ v ∈ saturate R k u ∨ ∃ w ∈ saturate R k u, Step R w v := by
  rw [saturate_succ, List.mem_append, List.mem_flatMap]
  simp only [mem_rewrites]

/-- The saturation grows with the number of rounds. -/
theorem saturate_subset {R : List (List α × List α)} {j k : ℕ} (hjk : j ≤ k) (u : List α) :
    saturate R j u ⊆ saturate R k u := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact fun _ h => h
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact fun v hv => mem_saturate_succ.2 (Or.inl (ih (by omega) hv))
    · obtain rfl : j = k + 1 := by omega
      exact fun _ h => h

/-- The start word belongs to every saturation. -/
theorem self_mem_saturate (R : List (List α × List α)) (k : ℕ) (u : List α) :
    u ∈ saturate R k u :=
  saturate_subset (Nat.zero_le k) u (by simp [saturate_zero])

/-- Every word in the saturation is reachable by rewriting. -/
theorem reflTransGen_of_mem_saturate {R : List (List α × List α)} {k : ℕ} {u v : List α}
    (h : v ∈ saturate R k u) : Relation.ReflTransGen (Step R) u v := by
  induction k generalizing v with
  | zero =>
    rw [saturate_zero, List.mem_singleton] at h
    rw [h]
  | succ k ih =>
    rcases mem_saturate_succ.1 h with h | ⟨w, hw, hwv⟩
    · exact ih h
    · exact (ih hw).tail hwv

/-- With length-preserving rules, the words of the saturation have the length of the start. -/
theorem length_of_mem_saturate {R : List (List α × List α)}
    (hR : ∀ p ∈ R, p.1.length = p.2.length) {k : ℕ} {u v : List α}
    (h : v ∈ saturate R k u) : v.length = u.length :=
  length_eq_of_reflTransGen hR (reflTransGen_of_mem_saturate h)

/-- If a round of rewriting adds no new word, the saturation contains every reachable word. -/
theorem mem_saturate_of_stable {R : List (List α × List α)} {k : ℕ} {u : List α}
    (hstab : saturate R (k + 1) u ⊆ saturate R k u) {v : List α}
    (h : Relation.ReflTransGen (Step R) u v) : v ∈ saturate R k u := by
  induction h with
  | refl => exact self_mem_saturate R k u
  | tail _ hs ih => exact hstab (mem_saturate_succ.2 (Or.inr ⟨_, ih, hs⟩))

/-- With length-preserving rules over a finite alphabet, the saturation is complete after
`(card α) ^ u.length` rounds. -/
theorem mem_saturate_of_reflTransGen [Fintype α] {R : List (List α × List α)}
    (hR : ∀ p ∈ R, p.1.length = p.2.length) {u v : List α}
    (h : Relation.ReflTransGen (Step R) u v) :
    v ∈ saturate R (Fintype.card α ^ u.length) u := by
  classical
  set N := Fintype.card α ^ u.length with hN
  let T : ℕ → Finset (List α) := fun k => (saturate R k u).toFinset
  let F : Finset (List α) :=
    (Finset.univ : Finset (List.Vector α u.length)).image List.Vector.toList
  have hTF : ∀ k, T k ⊆ F := by
    intro k v hv
    have hlen := length_of_mem_saturate hR (List.mem_toFinset.1 hv)
    exact Finset.mem_image.2 ⟨⟨v, hlen⟩, Finset.mem_univ _, rfl⟩
  have hF : F.card ≤ N := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, card_vector]
  have hmono : ∀ k, T k ⊆ T (k + 1) := fun k v hv =>
    List.mem_toFinset.2 (saturate_subset (Nat.le_succ k) u (List.mem_toFinset.1 hv))
  have hgrow : ∀ k, (∀ j < k, T j ≠ T (j + 1)) → k + 1 ≤ (T k).card := by
    intro k
    induction k with
    | zero => intro _; simp [T, saturate_zero]
    | succ k ih =>
      intro hk
      have h₁ := ih fun j hj => hk j (by omega)
      have h₂ : (T k).card < (T (k + 1)).card :=
        Finset.card_lt_card ((hmono k).ssubset_of_ne (hk k (by omega)))
      omega
  have hex : ∃ j < N, T j = T (j + 1) := by
    by_contra hne
    have h₁ := hgrow N fun j hj hj' => hne ⟨j, hj, hj'⟩
    have h₂ := (Finset.card_le_card (hTF N)).trans hF
    omega
  obtain ⟨j, hj, hjT⟩ := hex
  have hstab : saturate R (j + 1) u ⊆ saturate R j u := by
    intro w hw
    have : w ∈ T (j + 1) := List.mem_toFinset.2 hw
    rw [← hjT] at this
    exact List.mem_toFinset.1 this
  exact saturate_subset hj.le u (mem_saturate_of_stable hstab h)

/-- With length-preserving rules over a finite alphabet, reachability by rewriting is decided
by the saturation. -/
theorem reflTransGen_iff_mem_saturate [Fintype α] {R : List (List α × List α)}
    (hR : ∀ p ∈ R, p.1.length = p.2.length) {u v : List α} :
    Relation.ReflTransGen (Step R) u v ↔ v ∈ saturate R (Fintype.card α ^ u.length) u :=
  ⟨mem_saturate_of_reflTransGen hR, reflTransGen_of_mem_saturate⟩

end Decidable

section Primrec

variable [Primcodable α] [DecidableEq α]

/-- The list of one-step rewritings is a primitive recursive function of the word. -/
theorem primrec_rewrites (R : List (List α × List α)) : Primrec (rewrites R) := by
  have hcond : PrimrecPred fun a : (List α × (List α × List α)) × ℕ =>
      (a.1.1.drop a.2).take a.1.2.1.length = a.1.2.1 :=
    Primrec.eq.comp
      (Primrec.list_take.comp (Primrec.list_length.comp (Primrec.fst.comp
        (Primrec.snd.comp Primrec.fst)))
        (Primrec.list_drop.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hval : Primrec fun a : (List α × (List α × List α)) × ℕ =>
      a.1.1.take a.2 ++ a.1.2.2 ++ a.1.1.drop (a.2 + a.1.2.1.length) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_drop.comp
        (Primrec.nat_add.comp Primrec.snd (Primrec.list_length.comp (Primrec.fst.comp
          (Primrec.snd.comp Primrec.fst))))
        (Primrec.fst.comp Primrec.fst))
  have hinner : Primrec₂ fun (w : List α) (p : List α × List α) =>
      (List.range (w.length + 1)).filterMap fun i =>
        if (w.drop i).take p.1.length = p.1 then
          some (w.take i ++ p.2 ++ w.drop (i + p.1.length))
        else none :=
    Primrec.listFilterMap
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
      (Primrec.ite hcond (Primrec.option_some.comp hval) (Primrec.const none))
  exact Primrec.list_flatMap (Primrec.const R) hinner

/-- The saturation is a primitive recursive function of the number of rounds and the word. -/
theorem primrec_saturate (R : List (List α × List α)) : Primrec₂ (saturate R) := by
  have hstep : Primrec fun L : List (List α) => L ++ L.flatMap (rewrites R) :=
    Primrec.list_append.comp Primrec.id
      (Primrec.list_flatMap Primrec.id ((primrec_rewrites R).comp₂ Primrec₂.right))
  exact Primrec.nat_iterate (f := fun a : ℕ × List α => a.1) (g := fun a => [a.2])
    (h := fun _ L => L ++ L.flatMap (rewrites R)) Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (hstep.comp₂ Primrec₂.right)

/-- With length-preserving rules over a finite alphabet, reachability by rewriting is a
primitive recursive predicate on pairs of words. -/
theorem primrecPred_reflTransGen [Fintype α] {R : List (List α × List α)}
    (hR : ∀ p ∈ R, p.1.length = p.2.length) :
    PrimrecPred fun p : List α × List α => Relation.ReflTransGen (Step R) p.1 p.2 := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hsat : Primrec fun p : List α × List α =>
      saturate R (Fintype.card α ^ p.1.length) p.1 :=
    (primrec_saturate R).comp
      (hpow.comp (Primrec.const _) (Primrec.list_length.comp Primrec.fst)) Primrec.fst
  have hmem : PrimrecPred fun p : List α × List α =>
      ∃ a ∈ saturate R (Fintype.card α ^ p.1.length) p.1, a = p.2 :=
    (Primrec.eq.exists_mem_list).comp hsat Primrec.snd
  exact hmem.of_eq fun p => by
    rw [reflTransGen_iff_mem_saturate hR]
    simp

end Primrec

section Presented

/-- Rewriting with the rules `R` and their converses is symmetric. -/
theorem reflTransGen_symm {R : List (List α × List α)} {u v : List α}
    (h : Relation.ReflTransGen (Step (R ++ R.map Prod.swap)) u v) :
    Relation.ReflTransGen (Step (R ++ R.map Prod.swap)) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single hs.symm).trans ih

/-- Rewriting with the rules `R` and their converses, as a congruence on the free monoid. -/
def con (R : List (List α × List α)) : Con (FreeMonoid α) where
  r x y := Relation.ReflTransGen (Step (R ++ R.map Prod.swap)) (FreeMonoid.toList x)
    (FreeMonoid.toList y)
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, fun h => reflTransGen_symm h,
    fun h h' => h.trans h'⟩
  mul' := fun {w x y z} h h' => by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    exact (Relation.ReflTransGen.lift (fun v => v ++ FreeMonoid.toList y)
      (fun _ _ hs => Step.append_right hs _) _ _ h).trans
      (Relation.ReflTransGen.lift (fun v => FreeMonoid.toList x ++ v)
        (fun _ _ hs => Step.append_left hs _) _ _ h')

/-- If the relations `rels` are the pairs of the list `R`, then the congruence they generate is
rewriting with `R` and the converse rules. -/
theorem conGen_iff_reflTransGen {rels : FreeMonoid α → FreeMonoid α → Prop}
    (R : List (List α × List α))
    (hR : ∀ u v, rels u v ↔ (FreeMonoid.toList u, FreeMonoid.toList v) ∈ R)
    (x y : FreeMonoid α) :
    conGen rels x y ↔ Relation.ReflTransGen (Step (R ++ R.map Prod.swap))
      (FreeMonoid.toList x) (FreeMonoid.toList y) := by
  constructor
  · intro h
    have hle : conGen rels ≤ con R := Con.conGen_le.2 fun u v huv =>
      Relation.ReflTransGen.single ⟨(FreeMonoid.toList u, FreeMonoid.toList v),
        List.mem_append_left _ ((hR u v).1 huv), [], [], by simp, by simp⟩
    exact hle h
  · intro h
    have key : ∀ u v : List α, Relation.ReflTransGen (Step (R ++ R.map Prod.swap)) u v →
        conGen rels (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
      intro u v huv
      induction huv with
      | refl => exact (conGen rels).refl _
      | tail _ hs ih =>
        refine (conGen rels).trans ih ?_
        obtain ⟨p, hp, a, b, rfl, rfl⟩ := hs
        have hrel : conGen rels (FreeMonoid.ofList p.1) (FreeMonoid.ofList p.2) := by
          rcases List.mem_append.1 hp with hp | hp
          · exact ConGen.Rel.of _ _ ((hR _ _).2 (by simpa using hp))
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            exact (conGen rels).symm (ConGen.Rel.of _ _ ((hR _ _).2 (by simpa using hq)))
        have h₃ := (conGen rels).mul ((conGen rels).mul ((conGen rels).refl (FreeMonoid.ofList a))
          hrel) ((conGen rels).refl (FreeMonoid.ofList b))
        simpa [FreeMonoid.ofList_append, mul_assoc] using h₃
    simpa using key _ _ h

/-- Equality in a monoid presented by finitely many length-preserving relations over a finite
alphabet is a primitive recursive predicate on pairs of words. -/
theorem primrecPred_mk_eq [Fintype α] [Primcodable α] [DecidableEq α]
    {rels : FreeMonoid α → FreeMonoid α → Prop} (R : List (List α × List α))
    (hR : ∀ u v, rels u v ↔ (FreeMonoid.toList u, FreeMonoid.toList v) ∈ R)
    (hlen : ∀ p ∈ R, p.1.length = p.2.length) :
    PrimrecPred fun p : List α × List α =>
      PresentedMonoid.mk rels (FreeMonoid.ofList p.1) =
        PresentedMonoid.mk rels (FreeMonoid.ofList p.2) := by
  have hlen' : ∀ p ∈ R ++ R.map Prod.swap, p.1.length = p.2.length := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hlen p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hlen q hq).symm
  exact (primrecPred_reflTransGen hlen').of_eq fun p => by
    rw [PresentedMonoid.mk_eq_mk_iff, conGen_iff_reflTransGen R hR]
    simp

end Presented

end ListRewrite

/-- The list `v` repeated `k` times. -/
def List.repeatList {α : Type*} (v : List α) (k : ℕ) : List α :=
  (List.range k).flatMap fun _ => v

/-- No repetition gives the empty list. -/
theorem List.repeatList_zero {α : Type*} (v : List α) : v.repeatList 0 = [] :=
  rfl

/-- One more repetition appends the list once more. -/
theorem List.repeatList_succ {α : Type*} (v : List α) (k : ℕ) :
    v.repeatList (k + 1) = v.repeatList k ++ v := by
  simp [List.repeatList, List.range_succ]

/-- Repeating a list is a primitive recursive function of the number of repetitions. -/
theorem Primrec.list_repeatList {α : Type*} [Primcodable α] (v : List α) :
    Primrec v.repeatList :=
  Primrec.list_flatMap Primrec.list_range ((Primrec.const v).comp₂ Primrec₂.right)

namespace Braid

variable {n : ℕ}

/-- The braid of a positive word: the product of the Artin generators of its letters. -/
def positiveWordBraid (u : List (Fin (n - 1))) : BraidGroup n :=
  (u.map BraidGroup.σ).prod

/-- The braid of a positive word with a first letter. -/
theorem positiveWordBraid_cons (i : Fin (n - 1)) (u : List (Fin (n - 1))) :
    positiveWordBraid (i :: u) = BraidGroup.σ i * positiveWordBraid u := by
  simp [positiveWordBraid]

/-- The braid of a concatenation of positive words is the product of the braids. -/
theorem positiveWordBraid_append (u v : List (Fin (n - 1))) :
    positiveWordBraid (u ++ v) = positiveWordBraid u * positiveWordBraid v := by
  simp [positiveWordBraid]

/-- Artin's relations between positive words form a finite list of length-preserving rules. -/
theorem exists_artinMonoidRel_list (n : ℕ) :
    ∃ R : List (List (Fin (n - 1)) × List (Fin (n - 1))),
      (∀ u v, artinMonoidRel n u v ↔ (FreeMonoid.toList u, FreeMonoid.toList v) ∈ R) ∧
        ∀ p ∈ R, p.1.length = p.2.length := by
  refine ⟨(List.finRange (n - 1)).flatMap fun i => (List.finRange (n - 1)).flatMap fun j =>
    (if i.val + 2 ≤ j.val then [([i, j], [j, i])] else []) ++
      (if i.val + 1 = j.val then [([i, j, i], [j, i, j])] else []), ?_, ?_⟩
  · intro u v
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
    constructor
    · rintro (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
      · exact ⟨i, j, Or.inl (by simp [h])⟩
      · exact ⟨i, j, Or.inr (by simp [h])⟩
    · rintro ⟨i, j, h | h⟩
      · split_ifs at h with hc
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          exact Or.inl ⟨i, j, hc, FreeMonoid.toList.injective h.1,
            FreeMonoid.toList.injective h.2⟩
        · simp at h
      · split_ifs at h with hc
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          exact Or.inr ⟨i, j, hc, FreeMonoid.toList.injective h.1,
            FreeMonoid.toList.injective h.2⟩
        · simp at h
  · intro p hp
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append] at hp
    obtain ⟨i, j, h | h⟩ := hp
    · split_ifs at h with hc
      · simp only [List.mem_singleton] at h
        rw [h]
        rfl
      · simp at h
    · split_ifs at h with hc
      · simp only [List.mem_singleton] at h
        rw [h]
        rfl
      · simp at h

/-- Equality in the positive braid monoid is a primitive recursive predicate on pairs of
positive words. -/
theorem primrecPred_positiveBraidMonoid_mk_eq (n : ℕ) :
    PrimrecPred fun p : List (Fin (n - 1)) × List (Fin (n - 1)) =>
      PositiveBraidMonoid.mk n (FreeMonoid.ofList p.1) =
        PositiveBraidMonoid.mk n (FreeMonoid.ofList p.2) := by
  obtain ⟨R, hR, hlen⟩ := exists_artinMonoidRel_list n
  exact ListRewrite.primrecPred_mk_eq R hR hlen

/-- Two positive words represent the same braid exactly when they represent the same element
of the positive braid monoid. -/
theorem positiveWordBraid_eq_iff (u v : List (Fin (n - 1))) :
    positiveWordBraid u = positiveWordBraid v ↔
      PositiveBraidMonoid.mk n (FreeMonoid.ofList u) =
        PositiveBraidMonoid.mk n (FreeMonoid.ofList v) := by
  have h := PositiveBraidMonoid.lift_σ_eq_lift_σ_iff (n := n) (FreeMonoid.ofList u)
    (FreeMonoid.ofList v)
  rw [PositiveBraidMonoid.lift_σ_eq_mk, PositiveBraidMonoid.lift_σ_eq_mk,
    FreeMonoid.lift_ofList, FreeMonoid.lift_ofList] at h
  exact h

/-- Equality of the braids of two positive words is a primitive recursive predicate. -/
theorem primrecPred_positiveWordBraid_eq (n : ℕ) :
    PrimrecPred fun p : List (Fin (n - 1)) × List (Fin (n - 1)) =>
      (positiveWordBraid p.1 : BraidGroup n) = positiveWordBraid p.2 :=
  (primrecPred_positiveBraidMonoid_mk_eq n).of_eq fun p =>
    (positiveWordBraid_eq_iff p.1 p.2).symm

/-- Every positive braid is the braid of a positive word. -/
theorem exists_positiveWordBraid_eq {b : BraidGroup n} (hb : b ∈ positiveSubmonoid n) :
    ∃ u : List (Fin (n - 1)), positiveWordBraid u = b := by
  obtain ⟨w, rfl⟩ := mem_positiveSubmonoid_iff.1 hb
  refine ⟨FreeMonoid.toList w, ?_⟩
  rw [positiveWordBraid, FreeMonoid.lift_apply, map_list_prod, List.map_map]
  rfl

/-- The braid of a word in the Artin generators and their inverses is the product of its
letters. -/
theorem mk_mk (W : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk W) =
      (W.map fun x => cond x.2 (BraidGroup.σ x.1) (BraidGroup.σ x.1)⁻¹).prod := by
  have h : FreeGroup.mk W =
      (W.map fun x => cond x.2 (FreeGroup.of x.1) (FreeGroup.of x.1)⁻¹).prod :=
    (FreeGroup.lift_of_apply (FreeGroup.mk W)).symm.trans FreeGroup.lift_mk
  rw [h, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rcases x with ⟨i, _ | _⟩
  · exact map_inv (BraidGroup.mk n) (FreeGroup.of i)
  · rfl

/-- The braid of a concatenation of words is the product of the braids. -/
theorem mk_mk_append (W V : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (W ++ V)) =
      BraidGroup.mk n (FreeGroup.mk W) * BraidGroup.mk n (FreeGroup.mk V) := by
  rw [← FreeGroup.mul_mk, map_mul]

/-- The positive part of a word for a table `e` of positive words replacing the inverse
letters. -/
def positivePart (e : Fin (n - 1) → List (Fin (n - 1))) (W : List (Fin (n - 1) × Bool)) :
    List (Fin (n - 1)) :=
  W.flatMap fun x => if x.2 then [x.1] else e x.1

/-- The number of inverse letters of a word. -/
def negCount (W : List (Fin (n - 1) × Bool)) : ℕ :=
  (W.filter fun x => x.2 = false).length

/-- The braid of a repeated positive word is a power. -/
theorem positiveWordBraid_repeatList (d : List (Fin (n - 1))) (k : ℕ) :
    positiveWordBraid (d.repeatList k) = positiveWordBraid d ^ k := by
  induction k with
  | zero => simp [List.repeatList_zero, positiveWordBraid]
  | succ k ih => rw [List.repeatList_succ, positiveWordBraid_append, ih, pow_succ]

/-- There are a positive word for the square of the Garside element and, for every generator,
a positive word for the product of its inverse with that square. -/
theorem exists_positive_tables (n : ℕ) :
    ∃ (d : List (Fin (n - 1))) (e : Fin (n - 1) → List (Fin (n - 1))),
      positiveWordBraid d = garside n ^ 2 ∧
        ∀ i, (BraidGroup.σ i)⁻¹ = positiveWordBraid (e i) * (garside n ^ 2)⁻¹ := by
  obtain ⟨d, hd⟩ := exists_positiveWordBraid_eq (garside_mem_positiveSubmonoid n)
  have he : ∀ i : Fin (n - 1), ∃ c : List (Fin (n - 1)),
      (BraidGroup.σ i)⁻¹ = positiveWordBraid c * (garside n ^ 2)⁻¹ := by
    intro i
    obtain ⟨r, hr, h⟩ := exists_garside_eq_σ_mul i
    obtain ⟨c, hc⟩ := exists_positiveWordBraid_eq hr
    have h' : (BraidGroup.σ i)⁻¹ = r * (garside n)⁻¹ := by
      rw [h]
      group
    refine ⟨c ++ d, ?_⟩
    rw [positiveWordBraid_append, hc, hd, h', pow_two]
    group
  choose e he using he
  exact ⟨d ++ d, e, by rw [positiveWordBraid_append, hd, pow_two], he⟩

/-- A word in the generators and their inverses represents the braid of its positive part
times a negative power of the square of the Garside element. -/
theorem mk_mk_eq_positivePart {d : List (Fin (n - 1))} {e : Fin (n - 1) → List (Fin (n - 1))}
    (hd : positiveWordBraid d = garside n ^ 2)
    (he : ∀ i, (BraidGroup.σ i)⁻¹ = positiveWordBraid (e i) * (garside n ^ 2)⁻¹)
    (W : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk W) * positiveWordBraid d ^ negCount W =
      positiveWordBraid (positivePart e W) := by
  have hc : ∀ g : BraidGroup n, garside n ^ 2 * g = g * garside n ^ 2 := fun g =>
    (Subgroup.mem_center_iff.1 (garside_sq_mem_center n) g).symm
  induction W with
  | nil => simp [negCount, positivePart, positiveWordBraid, mk_mk]
  | cons x W ih =>
    have hcons : BraidGroup.mk n (FreeGroup.mk (x :: W)) =
        cond x.2 (BraidGroup.σ x.1) (BraidGroup.σ x.1)⁻¹ * BraidGroup.mk n (FreeGroup.mk W) := by
      rw [mk_mk, mk_mk, List.map_cons, List.prod_cons]
    rcases x with ⟨i, _ | _⟩
    · have h₁ : negCount ((i, false) :: W) = negCount W + 1 := by simp [negCount]
      have h₂ : positivePart e ((i, false) :: W) = e i ++ positivePart e W := by
        simp [positivePart]
      rw [hcons, h₁, h₂, positiveWordBraid_append, ← ih, pow_succ, hd]
      simp only [cond_false]
      rw [he i]
      have := hc (BraidGroup.mk n (FreeGroup.mk W) * (garside n ^ 2) ^ negCount W)
      calc positiveWordBraid (e i) * (garside n ^ 2)⁻¹ * BraidGroup.mk n (FreeGroup.mk W) *
            ((garside n ^ 2) ^ negCount W * garside n ^ 2)
          = positiveWordBraid (e i) * (garside n ^ 2)⁻¹ *
            ((BraidGroup.mk n (FreeGroup.mk W) * (garside n ^ 2) ^ negCount W) *
              garside n ^ 2) := by group
        _ = positiveWordBraid (e i) * (garside n ^ 2)⁻¹ *
            (garside n ^ 2 *
              (BraidGroup.mk n (FreeGroup.mk W) * (garside n ^ 2) ^ negCount W)) := by rw [this]
        _ = positiveWordBraid (e i) *
            (BraidGroup.mk n (FreeGroup.mk W) * (garside n ^ 2) ^ negCount W) := by group
    · have h₁ : negCount ((i, true) :: W) = negCount W := by simp [negCount]
      have h₂ : positivePart e ((i, true) :: W) = i :: positivePart e W := by
        simp [positivePart]
      rw [hcons, h₁, h₂, positiveWordBraid_cons, ← ih]
      simp only [cond_true, mul_assoc]

/-- Two words in the generators and their inverses represent the same braid exactly when two
positive words computed from them do. -/
theorem mk_mk_eq_iff {d : List (Fin (n - 1))} {e : Fin (n - 1) → List (Fin (n - 1))}
    (hd : positiveWordBraid d = garside n ^ 2)
    (he : ∀ i, (BraidGroup.σ i)⁻¹ = positiveWordBraid (e i) * (garside n ^ 2)⁻¹)
    (W V : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk W) = BraidGroup.mk n (FreeGroup.mk V) ↔
      positiveWordBraid (positivePart e W ++ d.repeatList (negCount V)) =
        positiveWordBraid (positivePart e V ++ d.repeatList (negCount W)) := by
  rw [positiveWordBraid_append, positiveWordBraid_append, positiveWordBraid_repeatList,
    positiveWordBraid_repeatList, ← mk_mk_eq_positivePart hd he W,
    ← mk_mk_eq_positivePart hd he V, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
    Nat.add_comm (negCount V)]
  exact ⟨fun h => by rw [h], fun h => mul_right_cancel h⟩

/-- **The word problem of the braid group is decidable**: equality of the braids represented
by two words in the Artin generators and their inverses is a primitive recursive predicate. -/
theorem primrecPred_mk_mk_eq (n : ℕ) :
    PrimrecPred fun p : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
      BraidGroup.mk n (FreeGroup.mk p.1) = BraidGroup.mk n (FreeGroup.mk p.2) := by
  obtain ⟨d, e, hd, he⟩ := exists_positive_tables n
  have hpos : Primrec (positivePart e) :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.dom_finite fun x : Fin (n - 1) × Bool => if x.2 then [x.1] else e x.1).comp₂
        Primrec₂.right)
  have hneg : Primrec (negCount : List (Fin (n - 1) × Bool) → ℕ) :=
    Primrec.list_length.comp
      (Primrec.listFilter (p := fun x : Fin (n - 1) × Bool => x.2 = false)
        ⟨inferInstance, Primrec.dom_finite _⟩)
  have hrep : Primrec d.repeatList := Primrec.list_repeatList d
  have hword : Primrec fun p : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
      (positivePart e p.1 ++ d.repeatList (negCount p.2),
        positivePart e p.2 ++ d.repeatList (negCount p.1)) :=
    Primrec.pair
      (Primrec.list_append.comp (hpos.comp Primrec.fst)
        (hrep.comp (hneg.comp Primrec.snd)))
      (Primrec.list_append.comp (hpos.comp Primrec.snd)
        (hrep.comp (hneg.comp Primrec.fst)))
  exact ((primrecPred_positiveWordBraid_eq n).comp hword).of_eq fun p =>
    (mk_mk_eq_iff hd he p.1 p.2).symm

/-- Every braid is represented by a word in the Artin generators and their inverses. -/
theorem exists_mk_mk_eq (b : BraidGroup n) :
    ∃ W : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk W) = b := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n b
  obtain ⟨W, rfl⟩ := Quot.exists_rep x
  exact ⟨W, rfl⟩

/-- The word in the Artin generators obtained from a word in the letters `ι` by substituting
the word `b x` for every letter `x` and its formal inverse for the inverse letter. -/
def expandWord {ι : Type*} (b : ι → List (Fin (n - 1) × Bool)) (W : List (ι × Bool)) :
    List (Fin (n - 1) × Bool) :=
  W.flatMap fun x => if x.2 then b x.1 else FreeGroup.invRev (b x.1)

/-- Substituting words for letters computes the value of a word in a family of braids. -/
theorem lift_mk_eq_mk_expandWord {ι : Type*} (f : ι → BraidGroup n)
    (b : ι → List (Fin (n - 1) × Bool)) (hb : ∀ x, BraidGroup.mk n (FreeGroup.mk (b x)) = f x)
    (W : List (ι × Bool)) :
    FreeGroup.lift f (FreeGroup.mk W) = BraidGroup.mk n (FreeGroup.mk (expandWord b W)) := by
  induction W with
  | nil => simp [expandWord, ← FreeGroup.one_eq_mk]
  | cons x W ih =>
    have h₁ : FreeGroup.mk (x :: W) = FreeGroup.mk [x] * FreeGroup.mk W := by
      rw [FreeGroup.mul_mk]
      rfl
    have h₂ : expandWord b (x :: W) =
        (if x.2 then b x.1 else FreeGroup.invRev (b x.1)) ++ expandWord b W := by
      simp [expandWord]
    rw [h₁, map_mul, ih, h₂, mk_mk_append]
    congr 1
    rcases x with ⟨i, _ | _⟩
    · simp [FreeGroup.lift_mk, ← hb i, ← FreeGroup.inv_mk]
    · simp [FreeGroup.lift_mk, ← hb i]

/-- For a finite family of braids, equality of the braids represented by two words in the
members of the family and their inverses is a primitive recursive predicate. -/
theorem primrecPred_lift_mk_eq {ι : Type*} [Primcodable ι] [Finite ι] (f : ι → BraidGroup n) :
    PrimrecPred fun p : List (ι × Bool) × List (ι × Bool) =>
      FreeGroup.lift f (FreeGroup.mk p.1) = FreeGroup.lift f (FreeGroup.mk p.2) := by
  choose b hb using fun x => exists_mk_mk_eq (f x)
  have hexp : Primrec (expandWord b) :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.dom_finite fun x : ι × Bool =>
        if x.2 then b x.1 else FreeGroup.invRev (b x.1)).comp₂ Primrec₂.right)
  exact ((primrecPred_mk_mk_eq n).comp
    (Primrec.pair (hexp.comp Primrec.fst) (hexp.comp Primrec.snd))).of_eq fun p => by
    rw [lift_mk_eq_mk_expandWord f b hb, lift_mk_eq_mk_expandWord f b hb]

/-- **The word problem for band words is decidable**: equality of the braids represented by
two words in the band generators and their inverses is a primitive recursive predicate. -/
theorem primrecPred_bandWord_eq (n : ℕ) :
    PrimrecPred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.1) =
        FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.2) :=
  primrecPred_lift_mk_eq _

end Braid
