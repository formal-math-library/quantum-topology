import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.TitsConjecture.Criterion
import Canon.Lemmas.Coxeter.TitsConjecture.FreeRepresentation
import Canon.Lemmas.Coxeter.TitsConjecture.Squares

/-!
# Faithfulness on products of powers of twists

The twists of `CoxeterMatrix.Tits.twist` satisfy the hypotheses of the word combinatorics of
`CrispParis.IsTwistLike`, so a power of a twist of exponent at least two in absolute value
creates squares only of its own loop. This passes to products over sets of pairwise non-adjacent
vertices and gives, by the faithfulness criterion, the injectivity of the squaring homomorphism
of any Coxeter matrix which is folded onto such a graph.
-/

namespace CoxeterMatrix

namespace Tits

open CrispParis

section Step

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The generators whose images under a twist at `t` lie in their own span: the loop at `t` and
all paths. -/
def IsSpanned (t : V) (y : V ⊕ V × V) : Prop := ∀ s, y = Sum.inl s → s = t

/-- A generator in a set stays in it: the word of a letter. -/
theorem forall_mem_toWord_of {P : V ⊕ V × V → Prop} {y : V ⊕ V × V} (hy : P y) :
    ∀ l ∈ (FreeGroup.of y).toWord, P l.1 := by
  simpa [FreeGroup.toWord_of] using hy

/-- The word of a power of a generator contains only that generator. -/
theorem forall_mem_toWord_zpow {P : V ⊕ V × V → Prop} {y : V ⊕ V × V} (hy : P y) (m : ℤ) :
    ∀ l ∈ (FreeGroup.of y ^ m).toWord, P l.1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one]; exact forall_mem_toWord_mul ih (forall_mem_toWord_of hy)
  | pred i ih =>
    rw [zpow_sub_one]
    exact forall_mem_toWord_mul ih (forall_mem_toWord_inv (forall_mem_toWord_of hy))

/-- The left factor of a twist at `t` only uses the loop at `t` and paths. -/
theorem leftFactor_spanned (t r : V) (m : ℤ) :
    ∀ l ∈ (leftFactor G t r m).toWord, IsSpanned t l.1 := by
  unfold leftFactor
  split_ifs
  · exact forall_mem_toWord_mul (forall_mem_toWord_mul (forall_mem_toWord_of (by simp [IsSpanned]))
      (forall_mem_toWord_zpow (by simp [IsSpanned]) m))
      (forall_mem_toWord_inv (forall_mem_toWord_of (by simp [IsSpanned])))
  · simp

/-- The right factor of a twist at `t` only uses the loop at `t` and paths. -/
theorem rightFactor_spanned (t r : V) (m : ℤ) :
    ∀ l ∈ (rightFactor G t r m).toWord, IsSpanned t l.1 := by
  unfold rightFactor
  split_ifs
  · exact forall_mem_toWord_mul (forall_mem_toWord_mul
      (forall_mem_toWord_inv (forall_mem_toWord_of (by simp [IsSpanned])))
      (forall_mem_toWord_zpow (by simp [IsSpanned]) (-m)))
      (forall_mem_toWord_of (by simp [IsSpanned]))
  · simp

/-- The two factors of a loop at a neighbour of `t` have a square of the loop at `t`. -/
theorem hasSquare_factors {t s : V} {m : ℤ} (hm : 2 ≤ m.natAbs) (h : G.Adj s t) :
    HasSquare (Sum.inl t) (leftFactor G t s m * rightFactor G t s m) := by
  rcases lt_or_gt_of_ne h.ne with hst | hts
  · simp only [leftFactor, rightFactor, hst, h, hst.not_gt, and_self, if_true, false_and,
      if_false, mul_one]
    exact hasSquare_conj_zpow (by simp [FreeGroup.toWord_of]) hm
  · simp only [leftFactor, rightFactor, hts, h, hts.not_gt, and_self, if_true, false_and,
      if_false, one_mul]
    simpa using hasSquare_conj_zpow (g := (β t s)⁻¹) (t := Sum.inl t)
      (by simp [FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.invRev]) (n := -m)
      (by simpa using hm)

/-- A power of a twist is twist-like in the sense of the word combinatorics. -/
theorem isTwistLike_twist (t : V) {m : ℤ} (hm : 2 ≤ m.natAbs) :
    IsTwistLike (twist G t m) (IsSpanned t)
      (Sum.elim (leftFactor G t · m) fun _ => 1) (Sum.elim (rightFactor G t · m) fun _ => 1)
      (Sum.inl t) where
  image_mem := by
    rintro (s | ⟨r, s⟩) hy
    · obtain rfl : s = t := hy s rfl
      rw [twist_apply, show FreeGroup.of (Sum.inl s) = α s from rfl, twistHom_α_self]
      exact forall_mem_toWord_of (by simp [IsSpanned])
    · rw [twist_apply, show FreeGroup.of (Sum.inr (r, s)) = β r s from rfl, twistHom_β]
      split_ifs
      · exact forall_mem_toWord_mul (forall_mem_toWord_mul (leftFactor_spanned G t r m)
          (forall_mem_toWord_of (by simp [IsSpanned]))) (rightFactor_spanned G t s m)
      · exact forall_mem_toWord_of (by simp [IsSpanned])
  apply_of := by
    rintro (s | p) hy
    · exact twistHom_α G t m s
    · exact absurd (fun _ h => by simp at h) hy
  left_mem := by
    rintro (s | p) _
    · exact leftFactor_spanned G t s m
    · simp
  right_mem := by
    rintro (s | p) _
    · exact rightFactor_spanned G t s m
    · simp
  apply_left := by
    rintro (s | p) _
    · exact twistHom_leftFactor G t s m m
    · exact map_one _
  apply_right := by
    rintro (s | p) _
    · exact twistHom_rightFactor G t s m m
    · exact map_one _
  hasSquare := by
    rintro (s | p) _ hne
    · by_cases h : G.Adj s t
      · exact hasSquare_factors G hm h
      · simp [leftFactor, rightFactor, h] at hne
    · simp at hne

/-- A power (exponent at least two in absolute value) of the twist at `t`, applied to a point
without squares of `t`, has a square of `s` only if `s = t`, or `s` is not joined to `t` and the
point had a square of `s`. -/
theorem twist_step {t s : V} {m : ℤ} (hm : 2 ≤ m.natAbs) {x : FreeGroup (V ⊕ V × V)}
    (hx : ¬HasSquare (Sum.inl t) x) (h : HasSquare (Sum.inl s) (twist G t m x)) :
    s = t ∨ ¬G.Adj s t ∧ HasSquare (Sum.inl s) x := by
  refine or_iff_not_imp_left.2 fun hst => ?_
  obtain ⟨hab, hsq⟩ := hasSquare_of_hasSquare_apply (isTwistLike_twist G t hm)
    (fun hP => hst (hP s rfl)) hx h
  refine ⟨fun hadj => not_hasSquare_one (X := V ⊕ V × V) (Sum.inl t) ?_, hsq⟩
  rw [← hab]
  exact hasSquare_factors G hm hadj

/-- A generator put in front of a word without it keeps the squares of the word. -/
theorem hasSquare_of_mul {X : Type*} [DecidableEq X] {s x : X} {k : FreeGroup X}
    (hk : ∀ l ∈ k.toWord, l.1 ≠ x) (h : HasSquare s k) : HasSquare s (FreeGroup.of x * k) := by
  have hred : FreeGroup.IsReduced ((x, true) :: k.toWord) :=
    List.isChain_cons.2 ⟨fun y hy e => absurd e.symm (hk y (List.mem_of_mem_head? hy)),
      FreeGroup.isReduced_toWord⟩
  have e : (FreeGroup.of x * k).toWord = (x, true) :: k.toWord := by
    rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append, hred.reduce_eq]
  intro hc
  rw [e] at hc
  exact h (List.isChain_cons.1 hc).2

/-- A power of a twist gives the loop at a neighbour a square of its own loop. -/
theorem hasSquare_twist_α {t s : V} {m : ℤ} (hm : 2 ≤ m.natAbs) (h : G.Adj s t) :
    HasSquare (Sum.inl t) (twist G t m (α s)) := by
  have hne : ∀ y : V ⊕ V × V, IsSpanned t y → y ≠ Sum.inl s := fun y hy e =>
    h.ne (hy s e)
  have hl := hasSquare_factors G hm h
  rw [twist_apply, twistHom_α]
  rcases lt_or_gt_of_ne h.ne with hst | hts
  · have e : rightFactor G t s m = 1 := by simp [rightFactor, hst.not_gt]
    rw [e, mul_one] at hl ⊢
    exact hasSquare_mul_of (fun l hl' => hne _ (leftFactor_spanned G t s m l hl')) hl
  · have e : leftFactor G t s m = 1 := by simp [leftFactor, hts.not_gt]
    rw [e, one_mul] at hl ⊢
    exact hasSquare_of_mul (fun l hl' => hne _ (rightFactor_spanned G t s m l hl')) hl

/-- A product of powers of twists at non-neighbours fixes a loop. -/
theorem twistProd_α_of_not_adj (m : ℤ) {s : V} :
    ∀ L : List V, (∀ u ∈ L, ¬G.Adj s u) → (L.map (twist G · m)).prod (α s) = α s := by
  intro L
  induction L with
  | nil => exact fun _ => rfl
  | cons a L ih =>
    intro h
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply,
      ih fun u hu => h u (List.mem_cons_of_mem _ hu), twist_apply,
      twistHom_α_of_not_adj G m (h a List.mem_cons_self)]

/-- The step of `twist_step` for a product of powers of twists at different vertices. -/
theorem twistProd_step {m : ℤ} (hm : 2 ≤ m.natAbs) {x : FreeGroup (V ⊕ V × V)} :
    ∀ L : List V, L.Nodup → (∀ u ∈ L, ¬HasSquare (Sum.inl u) x) →
      ∀ s, HasSquare (Sum.inl s) ((L.map (twist G · m)).prod x) →
        s ∈ L ∨ (∀ u ∈ L, ¬G.Adj s u) ∧ HasSquare (Sum.inl s) x := by
  intro L
  induction L with
  | nil => exact fun _ _ s h => Or.inr ⟨by simp, h⟩
  | cons a L ih =>
    intro hnd hx s h
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
    have ih' := ih hnd' fun u hu => hx u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply] at h
    have hna : ¬HasSquare (Sum.inl a) ((L.map (twist G · m)).prod x) := fun h' =>
      (ih' a h').elim ha fun h'' => hx a List.mem_cons_self h''.2
    rcases twist_step G hm hna h with rfl | ⟨hadj, h'⟩
    · exact Or.inl List.mem_cons_self
    · rcases ih' s h' with hs | ⟨hs, hsq⟩
      · exact Or.inl (List.mem_cons_of_mem _ hs)
      · exact Or.inr ⟨List.forall_mem_cons.2 ⟨hadj, hs⟩, hsq⟩

/-- Powers of a product of commuting twists are products of powers. -/
theorem twistProd_zpow (m : ℤ) : ∀ L : List V, L.Pairwise (fun u v => ¬G.Adj u v) →
    (L.map (twist G · 1)).prod ^ m = (L.map (twist G · m)).prod := by
  intro L
  induction L with
  | nil => exact fun _ => one_zpow m
  | cons a L ih =>
    intro h
    obtain ⟨ha, hL⟩ := List.pairwise_cons.1 h
    have hc : Commute (twist G a 1) (L.map (twist G · 1)).prod :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        exact twist_commute G (ha u hu)
    rw [List.map_cons, List.prod_cons, hc.mul_zpow, ih hL, twist_zpow, List.map_cons,
      List.prod_cons]

end Step

section Folded

variable {S W H : Type*} [LinearOrder W] [Group H] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Injectivity through a folding: if each index `s` of a Coxeter matrix stands for a list of
pairwise non-adjacent vertices, with different lists disjoint, with every vertex of `s` having a
neighbour among those of `t` when the entry of `s, t` is not `2`, and with a vertex that meets
exactly the first one of the list, then every homomorphism from a group generated by elements
commuting at the entries `2` which sends them to the squares of the products of twists is
injective. -/
theorem injective_of_folding (M : CoxeterMatrix S) (L : S → List W) (g : S → H)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hcomm : ∀ s t, M s t = 2 → Commute (g s) (g t))
    (hnd : ∀ s, (L s).Nodup) (hpw : ∀ s, (L s).Pairwise fun u v => ¬G.Adj u v)
    (hdisj : ∀ s t v, v ∈ L s → v ∈ L t → s = t)
    (hnb : ∀ s t, s ≠ t → M s t ≠ 2 → ∀ v ∈ L s, ∃ u ∈ L t, G.Adj v u)
    (hbase : ∀ s, ∃ v rest ω, L s = v :: rest ∧ G.Adj ω v ∧ ∀ u ∈ rest, ¬G.Adj ω u)
    (φ : H →* MulAut (FreeGroup (W ⊕ W × W)))
    (hφ : ∀ s, φ (g s) = ((L s).map (twist G · 1)).prod ^ (2 : ℤ)) :
    Function.Injective φ := by
  let toPerm : MulAut (FreeGroup (W ⊕ W × W)) →* Equiv.Perm (FreeGroup (W ⊕ W × W)) :=
    MulAut.toPerm _
  have hpow : ∀ t x, ∀ n : ℤ,
      toPerm.comp φ (g t ^ n) x = ((L t).map (twist G · (2 * n))).prod x := fun t x n => by
    rw [MonoidHom.comp_apply, map_zpow φ, hφ, ← zpow_mul, twistProd_zpow G _ _ (hpw t)]
    rfl
  have hm : ∀ n : ℤ, n ≠ 0 → 2 ≤ (2 * n).natAbs := fun n hn => by omega
  refine Function.Injective.of_comp (f := toPerm) ?_
  rw [← MonoidHom.coe_comp]
  refine TitsConjecture.injective_of_squares (C := fun s t => M s t = 2)
    (Sq := fun s x => ∃ v ∈ L s, HasSquare (Sum.inl v) x) hgen hcomm ?_ ?_
  · intro s t x n hn hx ⟨v, hv, hsq⟩
    rw [hpow] at hsq
    rcases twistProd_step G (hm n hn) (L t) (hnd t) (fun u hu h => hx ⟨u, hu, h⟩) v hsq with
      hvt | ⟨hadj, hsq'⟩
    · exact Or.inl (hdisj s t v hv hvt)
    · refine or_iff_not_imp_left.2 fun hst => ⟨by_contra fun h2 => ?_, v, hv, hsq'⟩
      obtain ⟨u, hu, hvu⟩ := hnb s t hst h2 v hv
      exact hadj u hu hvu
  · intro t
    obtain ⟨v, rest, ω, hL, hωv, hrest⟩ := hbase t
    refine ⟨α ω, fun s ⟨u, _, h⟩ => not_hasSquare_of _ _ h, fun n hn => ⟨v, ?_, ?_⟩⟩
    · rw [hL]; exact List.mem_cons_self
    · rw [hpow, hL, List.map_cons, List.prod_cons, MulAut.mul_apply,
        twistProd_α_of_not_adj G _ rest hrest]
      exact hasSquare_twist_α G (hm n hn) hωv

end Folded

end Tits

end CoxeterMatrix
