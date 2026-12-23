/-
The generators after a handleslide along a band that misses the lower circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Mathlib.Logic.Equiv.Sum

/-!
# Generators of a thin slide

The circles `C` of a slide meet each lower circle `A j` in translates `T` of its crossings with
the circles `B`, and the slid circle `C s` also in copies `T'` of its crossings with the kept
circle `B k`.  A generator of `(A, C)` is then a translated generator of `(A, B)`, or it has a
copy on `C s` and a translate on `C k` of two points of `B k`; exchanging which of the two is the
copy pairs the generators of the second kind.

## Main results

* `FarFloer.Signs.IsSlideCrossing`: the hypotheses on the crossings.
* `FarFloer.Signs.exists_slideGeneratorEquiv`: the generators with their positions.
-/

open Set Function HeegaardFloer FloerAnalysis.HS

namespace FarFloer.Signs

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The crossings of the circles `C` with the circles `A` are the images under `T` of those of
`B`, and on `C s` also the images under `T'` of those of `B k`. -/
structure IsSlideCrossing (A B C : Fin d → Set S) (k s : Fin d) (T T' : S → S) : Prop where
  /-- The lower circles are disjoint. -/
  disjoint_lower : Pairwise (Disjoint on A)
  /-- The old circles are disjoint. -/
  disjoint_old : Pairwise (Disjoint on B)
  /-- The new circles are disjoint. -/
  disjoint_new : Pairwise (Disjoint on C)
  /-- The kept circle is not the slid one. -/
  ne : k ≠ s
  /-- The translates off the slid circle. -/
  bijOn : ∀ i, i ≠ s → ∀ j, BijOn T (A j ∩ B i) (A j ∩ C i)
  /-- The crossings of the slid circle come from the old slid and from the kept circle. -/
  slid_eq : ∀ j, A j ∩ C s = T '' (A j ∩ B s) ∪ T' '' (A j ∩ B k)
  /-- The translates on the slid circle are distinct. -/
  injOn : ∀ j, InjOn T (A j ∩ B s)
  /-- The copies are distinct. -/
  injOn_copy : ∀ j, InjOn T' (A j ∩ B k)
  /-- A translate is no copy. -/
  disjoint_copy : ∀ j, Disjoint (T '' (A j ∩ B s)) (T' '' (A j ∩ B k))

namespace IsSlideCrossing

variable {A B C : Fin d → Set S} {k s : Fin d} {T T' : S → S}
  (h : IsSlideCrossing A B C k s T T')
include h

omit [TopologicalSpace S] in
/-- A point lies on one of the old circles at most. -/
theorem eq_of_mem_old {p : S} {i i' : Fin d} (hi : p ∈ B i) (hi' : p ∈ B i') : i = i' :=
  by_contra fun hne => disjoint_left.1 (h.disjoint_old hne) hi hi'

omit [TopologicalSpace S] in
/-- A point lies on one of the new circles at most. -/
theorem eq_of_mem_new {p : S} {i i' : Fin d} (hi : p ∈ C i) (hi' : p ∈ C i') : i = i' :=
  by_contra fun hne => disjoint_left.1 (h.disjoint_new hne) hi hi'

omit [TopologicalSpace S] in
/-- A translate lies on the circles with the numbers of the point. -/
theorem mem_translate {p : S} {i j : Fin d} (hp : p ∈ A j ∩ B i) : T p ∈ A j ∩ C i := by
  rcases eq_or_ne i s with rfl | hi
  · exact (h.slid_eq j).symm ▸ Or.inl (mem_image_of_mem T hp)
  · exact (h.bijOn i hi j).mapsTo hp

omit [TopologicalSpace S] in
/-- A copy lies on the slid circle. -/
theorem mem_copy {p : S} {j : Fin d} (hp : p ∈ A j ∩ B k) : T' p ∈ A j ∩ C s :=
  (h.slid_eq j).symm ▸ Or.inr (mem_image_of_mem T' hp)

omit [TopologicalSpace S] in
/-- The translates are distinct. -/
theorem translate_injOn (j : Fin d) : InjOn T (A j ∩ ⋃ i, B i) := by
  rintro p ⟨hpA, hpB⟩ q ⟨hqA, hqB⟩ he
  obtain ⟨i, hi⟩ := mem_iUnion.1 hpB
  obtain ⟨i', hi'⟩ := mem_iUnion.1 hqB
  obtain rfl : i = i' := h.eq_of_mem_new (h.mem_translate ⟨hpA, hi⟩).2
    (he ▸ (h.mem_translate ⟨hqA, hi'⟩).2)
  rcases eq_or_ne i s with rfl | hne
  · exact h.injOn j ⟨hpA, hi⟩ ⟨hqA, hi'⟩ he
  · exact (h.bijOn i hne j).injOn ⟨hpA, hi⟩ ⟨hqA, hi'⟩ he

omit [TopologicalSpace S] in
/-- No translate is a copy. -/
theorem translate_ne_copy {j : Fin d} {p q : S} (hp : p ∈ A j ∩ ⋃ i, B i)
    (hq : q ∈ A j ∩ B k) : T p ≠ T' q := by
  intro he
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
  obtain rfl : i = s := h.eq_of_mem_new (h.mem_translate ⟨hp.1, hi⟩).2 (he ▸ (h.mem_copy hq).2)
  exact disjoint_left.1 (h.disjoint_copy j) (mem_image_of_mem T ⟨hp.1, hi⟩)
    ⟨q, hq, he.symm⟩

end IsSlideCrossing

open scoped Classical in
/-- **The generators after a slide.**  They are the translated generators of `(A, B)` and pairs,
each with a position `pos`: on two lower circles `j₀`, `j₁` it lies on the kept circle, first in
the given order at `j₀`; the source of the pair takes the copy at `j₀`, the target at `j₁`. -/
theorem exists_slideGeneratorEquiv {A B C : Fin d → Set S} {k s : Fin d} {T T' : S → S}
    (h : IsSlideCrossing A B C k s T T') (hfin : ((⋃ j, A j) ∩ ⋃ i, B i).Finite)
    (before : S → S → Prop)
    (htri : ∀ u ∈ (⋃ j, A j) ∩ B k, ∀ v ∈ (⋃ j, A j) ∩ B k, u ≠ v →
      (before u v ↔ ¬ before v u)) :
    ∃ (E : Type u) (_ : Finite E) (pos : ↥(torus A ∩ torus B) ⊕ E → Fin d → S)
      (j₀ j₁ : E → Fin d) (e : ↥(torus A ∩ torus B) ⊕ (E ⊕ E) ≃ ↥(torus A ∩ torus C)),
      Finite ↥(torus A ∩ torus B) ∧ Injective pos ∧
      (∀ i j, pos i j ∈ A j ∩ ⋃ l, B l) ∧
      (∀ x, SymmetricProductSpace.mk (pos (.inl x)) = x.1) ∧
      (∀ m, j₀ m ≠ j₁ m ∧ pos (.inr m) (j₀ m) ∈ B k ∧ pos (.inr m) (j₁ m) ∈ B k ∧
        before (pos (.inr m) (j₀ m)) (pos (.inr m) (j₁ m)) ∧
        ∀ j, pos (.inr m) j ∉ B s ∧ (pos (.inr m) j ∈ B k → j = j₀ m ∨ j = j₁ m)) ∧
      (∀ x, (e (.inl x)).1 = SymmetricProductSpace.mk (T ∘ pos (.inl x))) ∧
      (∀ m, (e (.inr (.inl m))).1 = SymmetricProductSpace.mk
        (update (T ∘ pos (.inr m)) (j₀ m) (T' (pos (.inr m) (j₀ m))))) ∧
      ∀ m, (e (.inr (.inr m))).1 = SymmetricProductSpace.mk
        (update (T ∘ pos (.inr m)) (j₁ m) (T' (pos (.inr m) (j₁ m)))) := by
  -- positions of generators and of pairs
  have tuple : ∀ x : ↥(torus A ∩ torus B), ∃ p : Fin d → S, (∀ j, p j ∈ A j) ∧
      SymmetricProductSpace.mk p = x.1 ∧ ∃ σ : Equiv.Perm (Fin d), ∀ j, p j ∈ B (σ j) := by
    rintro ⟨x, ⟨p, hp, rfl⟩, q, hq, he⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
    exact ⟨q ∘ σ, hp, rfl, σ, fun j => hq (σ j)⟩
  choose P hPA hPx hPσ using tuple
  let E := {p : Fin d → S // (∀ j, p j ∈ A j) ∧ ∃ σ : Equiv.Perm (Fin d),
    p (σ.symm s) ∈ B k ∧ ∀ j, σ j ≠ s → p j ∈ B (σ j)}
  let pos : ↥(torus A ∩ torus B) ⊕ E → Fin d → S := Sum.elim P Subtype.val
  have hpos : ∀ i j, pos i j ∈ A j ∩ ⋃ l, B l := by
    rintro (x | ⟨p, hp, σ, hσs, hσ⟩) j
    · obtain ⟨σ, hσ⟩ := hPσ x
      exact ⟨hPA x j, mem_iUnion.2 ⟨_, hσ j⟩⟩
    · refine ⟨hp j, mem_iUnion.2 ?_⟩
      rcases eq_or_ne (σ j) s with hj | hj
      · rw [← hj, σ.symm_apply_apply] at hσs
        exact ⟨k, hσs⟩
      · exact ⟨_, hσ j hj⟩
  have hperm : ∀ (m : E) a, m.1 a ∈ B k →
      ∃ σ : Equiv.Perm (Fin d), σ a = s ∧ ∀ j, j ≠ a → m.1 j ∈ B (σ j) := by
    rintro ⟨p, hp, σ, hσs, hσ⟩ a ha
    refine ⟨(Equiv.swap a (σ.symm s)).trans σ, by simp, fun j hja => ?_⟩
    rcases eq_or_ne j (σ.symm s) with rfl | hjs
    · have hak : σ a = k := h.eq_of_mem_old (hσ a fun e => hja (by simp [← e])) ha
      simpa [hak] using hσs
    · simpa [Equiv.swap_apply_of_ne_of_ne hja hjs] using
        hσ j fun e => hjs (by simp [← e])
  have hpair : ∀ m : E, ∃ a b, a ≠ b ∧ m.1 a ∈ B k ∧ m.1 b ∈ B k ∧ before (m.1 a) (m.1 b) ∧
      ∀ j, m.1 j ∉ B s ∧ (m.1 j ∈ B k → j = a ∨ j = b) := by
    rintro ⟨p, hp, σ, hσs, hσ⟩
    have hk : p (σ.symm k) ∈ B k := by
      have := hσ (σ.symm k) (by simpa using h.ne)
      rwa [σ.apply_symm_apply] at this
    have hne : σ.symm s ≠ σ.symm k := σ.symm.injective.ne h.ne.symm
    have honly : ∀ j, p j ∉ B s ∧ (p j ∈ B k → j = σ.symm s ∨ j = σ.symm k) := fun j => by
      rcases eq_or_ne (σ j) s with hj | hj
      · have hj' : j = σ.symm s := by simp [← hj]
        exact ⟨fun hs => h.ne (h.eq_of_mem_old (hj' ▸ hσs) hs), fun _ => Or.inl hj'⟩
      · refine ⟨fun hs => hj (h.eq_of_mem_old (hσ j hj) hs), fun hjk => Or.inr ?_⟩
        simp [← h.eq_of_mem_old (hσ j hj) hjk]
    by_cases hb : before (p (σ.symm s)) (p (σ.symm k))
    · exact ⟨_, _, hne, hσs, hk, hb, honly⟩
    · have hpne : p (σ.symm s) ≠ p (σ.symm k) := fun he =>
        disjoint_left.1 (h.disjoint_lower hne) (hp _) (he ▸ hp _)
      refine ⟨_, _, hne.symm, hk, hσs, ?_, fun j => ⟨(honly j).1, fun hj => ((honly j).2 hj).symm⟩⟩
      exact not_not.1 fun hn => hb ((htri _ ⟨mem_iUnion.2 ⟨_, hp _⟩, hσs⟩ _
        ⟨mem_iUnion.2 ⟨_, hp _⟩, hk⟩ hpne).2 hn)
  choose j₀ j₁ hj hj₀ hj₁ hbef honly using hpair
  -- each tuple is read from its position and from the circle on which it takes the copy
  let code : ↥(torus A ∩ torus B) ⊕ (E ⊕ E) → Fin d → S × Bool := Sum.elim
    (fun x j => (P x j, false))
    (Sum.elim (fun m j => (m.1 j, decide (j = j₀ m))) fun m j => (m.1 j, decide (j = j₁ m)))
  let val : S × Bool → S := fun c => if c.2 then T' c.1 else T c.1
  have hvalid : ∀ i j, (code i j).1 ∈ A j ∩ ⋃ l, B l ∧
      ((code i j).2 = true → (code i j).1 ∈ B k) := by
    rintro (x | m | m) j
    · exact ⟨hpos (.inl x) j, by simp [code]⟩
    · refine ⟨hpos (.inr m) j, fun hc => ?_⟩
      obtain rfl : j = j₀ m := by simpa [code] using hc
      exact hj₀ m
    · refine ⟨hpos (.inr m) j, fun hc => ?_⟩
      obtain rfl : j = j₁ m := by simpa [code] using hc
      exact hj₁ m
  let f : ↥(torus A ∩ torus B) ⊕ (E ⊕ E) → Fin d → S := fun i => val ∘ code i
  have hfA : ∀ i j, f i j ∈ A j := fun i j => by
    obtain ⟨⟨hA, hB⟩, hk⟩ := hvalid i j
    obtain ⟨l, hl⟩ := mem_iUnion.1 hB
    rcases hc : (code i j).2 with _ | _
    · simpa [f, val, hc] using (h.mem_translate ⟨hA, hl⟩).1
    · simpa [f, val, hc] using (h.mem_copy ⟨hA, hk hc⟩).1
  have hfinj : Injective f := by
    intro i i' he
    have hcode : code i = code i' := funext fun j => by
      obtain ⟨hm, hk⟩ := hvalid i j
      obtain ⟨hm', hk'⟩ := hvalid i' j
      have hej : val (code i j) = val (code i' j) := congrFun he j
      rcases hc : code i j with ⟨p, _ | _⟩ <;> rcases hc' : code i' j with ⟨p', _ | _⟩ <;>
        simp only [hc, hc', val, Bool.false_eq_true, if_false, if_true] at hm hm' hk hk' hej
      · exact Prod.ext (h.translate_injOn j hm hm' hej) rfl
      · exact absurd hej (h.translate_ne_copy hm ⟨hm'.1, hk' trivial⟩)
      · exact absurd hej.symm (h.translate_ne_copy hm' ⟨hm.1, hk trivial⟩)
      · exact Prod.ext (h.injOn_copy j ⟨hm.1, hk trivial⟩ ⟨hm'.1, hk' trivial⟩ hej) rfl
    rcases i with x | m | m <;> rcases i' with x' | m' | m'
    · exact congrArg Sum.inl (Subtype.ext (((hPx x).symm.trans (congrArg SymmetricProductSpace.mk
        (funext fun j => congrArg Prod.fst (congrFun hcode j)))).trans (hPx x')))
    · simpa [code] using congrArg Prod.snd (congrFun hcode (j₀ m'))
    · simpa [code] using congrArg Prod.snd (congrFun hcode (j₁ m'))
    · simpa [code] using congrArg Prod.snd (congrFun hcode (j₀ m))
    · rw [show m = m' from Subtype.ext (funext fun j => congrArg Prod.fst (congrFun hcode j))]
    · obtain rfl : m = m' := Subtype.ext (funext fun j => congrArg Prod.fst (congrFun hcode j))
      exact absurd (congrArg Prod.snd (congrFun hcode (j₀ m))) (by simp [code, hj m])
    · simpa [code] using congrArg Prod.snd (congrFun hcode (j₁ m))
    · obtain rfl : m = m' := Subtype.ext (funext fun j => congrArg Prod.fst (congrFun hcode j))
      exact absurd (congrArg Prod.snd (congrFun hcode (j₀ m))) (by simp [code, hj m])
    · rw [show m = m' from Subtype.ext (funext fun j => congrArg Prod.fst (congrFun hcode j))]
  -- each is a generator
  have hfC : ∀ i, SymmetricProductSpace.mk (f i) ∈ torus C := by
    intro i
    suffices hσ : ∃ σ : Equiv.Perm (Fin d), ∀ j, f i j ∈ C (σ j) by
      obtain ⟨σ, hσ⟩ := hσ
      refine ⟨f i ∘ σ.symm, fun j => by simpa using hσ (σ.symm j), ?_⟩
      exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, rfl⟩).symm
    have key : ∀ (m : E) a, m.1 a ∈ B k → ∃ σ : Equiv.Perm (Fin d),
        ∀ j, val (m.1 j, decide (j = a)) ∈ C (σ j) := fun m a ha => by
      obtain ⟨σ, hσa, hσ⟩ := hperm m a ha
      refine ⟨σ, fun j => ?_⟩
      rcases eq_or_ne j a with rfl | hne
      · simpa [val, hσa] using (h.mem_copy ⟨m.2.1 j, ha⟩).2
      · simpa [val, hne] using (h.mem_translate ⟨m.2.1 j, hσ j hne⟩).2
    rcases i with x | m | m
    · obtain ⟨σ, hσ⟩ := hPσ x
      exact ⟨σ, fun j => by simpa [f, val, code] using (h.mem_translate ⟨hPA x j, hσ j⟩).2⟩
    · exact key m _ (hj₀ m)
    · exact key m _ (hj₁ m)
  have hsurj : ∀ v : ↥(torus A ∩ torus C), ∃ i, SymmetricProductSpace.mk (f i) = v.1 := by
    rintro ⟨v, ⟨q, hq, rfl⟩, r, hr, he⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 he
    have hpre : ∀ j, ∃ c : S × Bool, c.1 ∈ A j ∧ val c = r (σ j) ∧
        ((c.2 = false ∧ c.1 ∈ B (σ j)) ∨ (c.2 = true ∧ σ j = s ∧ c.1 ∈ B k)) := fun j => by
      have hm : r (σ j) ∈ A j ∩ C (σ j) := ⟨hq j, hr (σ j)⟩
      rcases eq_or_ne (σ j) s with hj' | hj'
      · rw [hj', h.slid_eq j] at hm
        rcases hm with ⟨u, hu, hu'⟩ | ⟨u, hu, hu'⟩
        · exact ⟨(u, false), hu.1, by simpa [val, hj'] using hu', Or.inl ⟨rfl, hj' ▸ hu.2⟩⟩
        · exact ⟨(u, true), hu.1, by simpa [val, hj'] using hu', Or.inr ⟨rfl, hj', hu.2⟩⟩
      · obtain ⟨u, hu, hu'⟩ := (h.bijOn _ hj' j).surjOn hm
        exact ⟨(u, false), hu.1, by simpa [val] using hu', Or.inl ⟨rfl, hu.2⟩⟩
    choose c hcA hcv hc using hpre
    by_cases hex : ∃ a, (c a).2 = true
    · obtain ⟨a, ha⟩ := hex
      have haB : σ a = s ∧ (c a).1 ∈ B k := (hc a).elim (fun h' => by simp [h'.1] at ha) And.right
      have hcj : ∀ j, (c j).2 = decide (j = a) := fun j => by
        rcases hc j with ⟨h1, -⟩ | ⟨h1, h2, -⟩
        · simp [h1, show j ≠ a from fun e => by simp [← e, h1] at ha]
        · obtain rfl := σ.injective (h2.trans haB.1.symm)
          simp [h1]
      let m : E := ⟨fun j => (c j).1, hcA, σ, by
        show (c (σ.symm s)).1 ∈ B k
        rw [← haB.1, σ.symm_apply_apply]
        exact haB.2,
        fun j hj' => (hc j).elim And.right fun h' => absurd h'.2.1 hj'⟩
      rcases (honly m a).2 haB.2 with hja | hja
      · refine ⟨.inr (.inl m), congrArg SymmetricProductSpace.mk (funext fun j => ?_)⟩
        show val ((c j).1, decide (j = j₀ m)) = r (σ j)
        rw [← hja, ← hcj j]
        exact hcv j
      · refine ⟨.inr (.inr m), congrArg SymmetricProductSpace.mk (funext fun j => ?_)⟩
        show val ((c j).1, decide (j = j₁ m)) = r (σ j)
        rw [← hja, ← hcj j]
        exact hcv j
    · have hB : ∀ j, (c j).1 ∈ B (σ j) := fun j =>
        (hc j).elim And.right fun h' => absurd ⟨j, h'.1⟩ hex
      let x : ↥(torus A ∩ torus B) := ⟨SymmetricProductSpace.mk fun j => (c j).1,
        ⟨fun j => (c j).1, hcA, rfl⟩, fun j => (c (σ.symm j)).1,
        fun j => by simpa using hB (σ.symm j),
        ((SymmetricProductSpace.mk_eq_mk_iff (fun j => (c j).1) _).2 ⟨σ.symm, rfl⟩).symm⟩
      have hP : P x = fun j => (c j).1 :=
        eq_of_mk_eq_of_subordinate h.disjoint_lower (hPA x) hcA (hPx x)
      refine ⟨.inl x, congrArg SymmetricProductSpace.mk (funext fun j => Eq.trans ?_ (hcv j))⟩
      show val (P x j, false) = val (c j)
      rw [hP, ← Bool.eq_false_of_not_eq_true fun h' => hex ⟨j, h'⟩]
  let g : ↥(torus A ∩ torus B) ⊕ (E ⊕ E) → ↥(torus A ∩ torus C) := fun i =>
    ⟨SymmetricProductSpace.mk (f i), ⟨f i, hfA i, rfl⟩, hfC i⟩
  have hg : Bijective g := ⟨fun i i' he => hfinj (eq_of_mk_eq_of_subordinate h.disjoint_lower
    (hfA i) (hfA i') (congrArg Subtype.val he)), fun v => (hsurj v).imp fun i hi => Subtype.ext hi⟩
  have : Finite ↥((⋃ j, A j) ∩ ⋃ i, B i) := hfin.to_subtype
  have hinj : Injective pos := by
    rintro (x | m) (x' | m') he
    · exact congrArg Sum.inl (Subtype.ext (((hPx x).symm.trans
        (congrArg SymmetricProductSpace.mk he)).trans (hPx x')))
    · obtain ⟨σ, hσ⟩ := hPσ x
      refine absurd ?_ (honly m' (σ.symm s)).1
      rw [← show P x = m'.1 from he]
      simpa using hσ (σ.symm s)
    · obtain ⟨σ, hσ⟩ := hPσ x'
      refine absurd ?_ (honly m (σ.symm s)).1
      rw [show m.1 = P x' from he]
      simpa using hσ (σ.symm s)
    · exact congrArg Sum.inr (Subtype.ext he)
  have hfinite : Finite (↥(torus A ∩ torus B) ⊕ E) :=
    Finite.of_injective (fun i j => (⟨pos i j, mem_iUnion.2 ⟨j, (hpos i j).1⟩, (hpos i j).2⟩ :
      ↥((⋃ j, A j) ∩ ⋃ i, B i))) fun i i' he => hinj (funext fun j =>
        congrArg Subtype.val (congrFun he j))
  have hup : ∀ (p : Fin d → S) a, (fun j => val (p j, decide (j = a))) =
      update (T ∘ p) a (T' (p a)) := fun p a => funext fun j => by
    rcases eq_or_ne j a with rfl | hne <;> simp [val, *]
  refine ⟨E, Finite.of_injective (Sum.inr : E → ↥(torus A ∩ torus B) ⊕ E) Sum.inr_injective, pos,
    j₀, j₁, Equiv.ofBijective g hg, Finite.of_injective
      (Sum.inl : _ → ↥(torus A ∩ torus B) ⊕ E) Sum.inl_injective, hinj, hpos, hPx,
    fun m => ⟨hj m, hj₀ m, hj₁ m, hbef m, honly m⟩, fun x => rfl,
    fun m => congrArg SymmetricProductSpace.mk (hup m.1 (j₀ m)),
    fun m => congrArg SymmetricProductSpace.mk (hup m.1 (j₁ m))⟩

end FarFloer.Signs
