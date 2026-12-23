import Canon.Jacobi.DiagramIsomorphism
import Canon.Jacobi.Diagram.Sanity
import Canon.Jacobi.Operations
import Canon.Jacobi.Space
import Mathlib.Algebra.BigOperators.Pi

/-!
# Tests for isomorphisms of vertex-oriented graphs

The relation is the one of carrying a graph along a bijection of the vertices and rotations at
them; it holds between the theta graph and the theta graph with a rotated vertex and fails when
one vertex has its cyclic order reversed; isomorphic graphs have one class modulo AS and IHX.

Once the cyclic orders may be reversed it is strict isomorphism, which only fixes the legs.  Up to
this there are three graphs with two joined vertices and four legs at them: **I**, **H** and **X**.
-/

namespace Jacobi.DiagramIsomorphismSanity

open DiagramSanity

noncomputable section

variable {V W L : Type*}

/-- The relation is transport along a bijection of the vertices and rotations at them. -/
theorem isIsomorphicTo_iff (D : Diagram V L) (D' : Diagram W L) :
    D.IsIsomorphicTo D' ↔ Isomorphic D D' := by
  have he : ∀ (f : V ≃ W) (r : V → Fin 3) (x : HalfEdge V L),
      rotateEquiv L f r x = Sum.map (fun p : V × Fin 3 => (f p.1, p.2 + r p.1)) id x := by
    intro f r x
    rcases x with ⟨v, i⟩ | l <;> rfl
  refine exists_congr fun f => exists_congr fun r => ⟨fun h => ?_, fun h x => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := (rotateEquiv L f r).surjective y
    rw [Diagram.map_pair_apply, he, he, h x]
  · rw [← h, ← he, ← he, Diagram.map_pair_apply]

/-- A graph is isomorphic to itself with its vertices renamed. -/
theorem isIsomorphicTo_relabel (f : V ≃ W) (D : Diagram V L) :
    D.IsIsomorphicTo (D.relabel f) :=
  (isIsomorphicTo_iff _ _).2 (isomorphic_relabel f D)

/-- Rotating one vertex of the theta graph gives an isomorphic graph, reversing one does not. -/
theorem isIsomorphicTo_theta :
    Diagram.theta.IsIsomorphicTo
        (Diagram.theta.conj (Equiv.swap (Sum.inl (1, 0)) (Sum.inl (1, 1)) *
          Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2)))) ∧
      ¬ Diagram.theta.IsIsomorphicTo
        (Diagram.theta.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))) := by
  refine ⟨⟨Equiv.refl _, ![0, 1], by decide⟩, ?_⟩
  rintro ⟨f, r, h⟩
  have key : ∀ (a b : Fin 2) (s t : Fin 3), a ≠ b →
      ¬ ∀ i : Fin 3, (Diagram.theta.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))).pair
        (Sum.inl (a, i + s)) = Sum.inl (b, -i + t) := by
    decide
  exact key (f 0) (f 1) (r 0) (r 1) (fun h01 => absurd (f.injective h01) (by decide)) fun i =>
    h (Sum.inl (0, i))

/-- A vertex with three legs. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 1)
    * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2)
  pair_pair := by decide
  pair_ne := by decide

/-- Legs are fixed: exchanging two legs at one vertex gives another graph. -/
theorem not_isIsomorphicTo_tripod :
    ¬ tripod.IsIsomorphicTo (tripod.conj (Equiv.swap (Sum.inr 1) (Sum.inr 2))) := by
  rintro ⟨f, r, h⟩
  have key : ∀ t : Fin 3, ¬ ∀ i : Fin 3,
      (tripod.conj (Equiv.swap (Sum.inr 1) (Sum.inr 2))).pair (Sum.inl (0, i + t)) =
        Sum.inr i := by decide
  refine key (r 0) fun i => ?_
  have h' := h (Sum.inl (0, i))
  rw [(by decide : ∀ j, tripod.pair (Sum.inl (0, j)) = Sum.inr j) i] at h'
  simpa [Subsingleton.elim (f 0) 0] using h'

/-- The half-edges of `V` and `L` go to those of `W` and `L`: the slots at a vertex `v` are permuted
by `τ v` and then belong to `f v`, and the legs stay. -/
def slotsEquiv (f : V ≃ W) (τ : V → Equiv.Perm (Fin 3)) : HalfEdge V L ≃ HalfEdge W L :=
  Equiv.sumCongr ((Equiv.prodCongrRight τ).trans (f.prodCongr (Equiv.refl _))) (Equiv.refl L)

/-- The graph with the cyclic orders reversed at the vertices in `s`. -/
def reversed (s : V → Bool) (D : Diagram V L) : Diagram V L :=
  D.map (slotsEquiv (Equiv.refl V) fun v => if s v then Equiv.swap 1 2 else 1)

/-- Strict isomorphisms fix the legs and need not keep the cyclic orders: a bijection of the
vertices, with bijections of the three half-edges at each, carries edges to edges.  Two graphs are
strictly isomorphic exactly if they are isomorphic once the cyclic orders of the first are reversed
at some of its vertices. -/
theorem exists_isIsomorphicTo_reversed_iff (D : Diagram V L) (D' : Diagram W L) :
    (∃ s : V → Bool, (reversed s D).IsIsomorphicTo D') ↔
      ∃ (f : V ≃ W) (τ : V → Equiv.Perm (Fin 3)), ∀ x,
        D'.pair (slotsEquiv f τ x) = slotsEquiv f τ (D.pair x) := by
  have hiff : ∀ (f : V ≃ W) (τ : V → Equiv.Perm (Fin 3)),
      (∀ x, D'.pair (slotsEquiv f τ x) = slotsEquiv f τ (D.pair x)) ↔
        D.map (slotsEquiv f τ) = D' := fun f τ => by
    refine ⟨fun h => Diagram.ext fun y => ?_, fun h x => h ▸ Diagram.map_pair_apply _ _ _⟩
    obtain ⟨x, rfl⟩ := (slotsEquiv f τ).surjective y
    rw [Diagram.map_pair_apply, h]
  have hcomp : ∀ (f : V ≃ W) (r : V → Fin 3) (s : V → Bool) (τ : V → Equiv.Perm (Fin 3)),
      (∀ v i, τ v i = (if s v then Equiv.swap 1 2 else 1 : Equiv.Perm (Fin 3)) i + r v) →
        (slotsEquiv (Equiv.refl V) fun v => if s v then Equiv.swap 1 2 else 1).trans
          (rotateEquiv L f r) = slotsEquiv f τ := fun f r s τ h => by
    ext x
    rcases x with ⟨v, i⟩ | l
    · simp [slotsEquiv, rotateEquiv, h]
    · rfl
  simp only [hiff, isIsomorphicTo_iff]
  constructor
  · rintro ⟨s, f, r, h⟩
    rw [reversed, Diagram.map_map] at h
    exact ⟨f, fun v => (if s v then Equiv.swap 1 2 else 1 : Equiv.Perm (Fin 3)).trans
      (Equiv.addRight (r v)), by rw [← hcomp f r s _ fun _ _ => rfl, h]⟩
  · rintro ⟨f, τ, h⟩
    have key : ∀ σ : Equiv.Perm (Fin 3), ∃ (b : Bool) (t : Fin 3), ∀ i,
        σ i = (if b then Equiv.swap 1 2 else 1 : Equiv.Perm (Fin 3)) i + t := by decide
    choose s r hsr using fun v => key (τ v)
    exact ⟨s, f, r, by rw [reversed, Diagram.map_map, hcomp f r s τ hsr, h]⟩

/-- The graphs **I**, **H** and **X**: two vertices joined by an edge and four legs, of which the
legs `0` and `k + 1` are at the first vertex and the two others at the second. -/
def channel (k : Fin 3) : Diagram (Fin 2) (Fin 4) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr k.succ) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 0)) *
    Equiv.swap (Sum.inl (1, 1)) (Sum.inr (![2, 1, 1] k)) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr (![3, 3, 2] k))
  pair_pair := by decide +revert
  pair_ne := by decide +revert

/-- A graph with two vertices, an edge between them and four named legs at them is strictly
isomorphic to exactly one of the graphs **I**, **H** and **X**. -/
theorem existsUnique_channel (D : Diagram (Fin 2) (Fin 4))
    (hl : ∀ l, ∃ p, D.pair (Sum.inr l) = Sum.inl p)
    (he : ∃ i j, D.pair (Sum.inl (0, i)) = Sum.inl (1, j)) :
    ∃! k : Fin 3, ∃ s, (reversed s (channel k)).IsIsomorphicTo D := by
  simp only [exists_isIsomorphicTo_reversed_iff]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨i, j, hij⟩ := he
    choose p hp using hl
    have hps : ∀ l, D.pair (Sum.inl (p l)) = Sum.inr l := fun l => by rw [← hp, D.pair_pair]
    have hinj : Function.Injective p := fun l l' h => Sum.inr_injective
      (by rw [← hps, h, hps])
    have hE : ∀ v, D.pair (Sum.inl (v, ![i, j] v)) = Sum.inl (1 - v, ![i, j] (1 - v)) := by
      rw [Fin.forall_fin_two]
      exact ⟨hij, (D.pair_eq_iff.2 hij.symm :)⟩
    have hne : ∀ l v, p l ≠ (v, ![i, j] v) := fun l v h =>
      Sum.inr_ne_inl ((hps l).symm.trans (h ▸ hE v))
    have hslot : ∀ q, (∃ l, p l = q) ∨ q = (q.1, ![i, j] q.1) := by
      have h1 : Finset.univ.image p ∪ Finset.univ.image (fun v => (v, ![i, j] v)) =
          Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ hinj,
          Finset.card_image_of_injective _ fun v v' h => congrArg Prod.fst h]
        · rfl
        · rw [Finset.disjoint_left]
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rintro _ ⟨l, rfl⟩ ⟨v, h⟩
          exact hne l v h.symm
      intro q
      have h2 := h1 ▸ Finset.mem_univ q
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h2
      exact h2.imp_right fun ⟨v, h⟩ => h ▸ rfl
    set v := (p 0).1 with hv
    obtain ⟨σ, hσ0, hσ2⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = (p 0).2 ∧ σ 2 = ![i, j] v :=
      (by decide : ∀ a b : Fin 3, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 2 = b) _ _
        fun h => hne 0 v (Prod.ext rfl h)
    obtain ⟨l, hl⟩ := (hslot (v, σ 1)).resolve_right fun h =>
      absurd (σ.injective ((congrArg Prod.snd h).trans hσ2.symm)) (by decide)
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k.succ = l := Fin.exists_succ_eq.2 fun h0 =>
      absurd (σ.injective (hσ0.trans (congrArg Prod.snd (h0 ▸ hl)))) (by decide)
    -- the two other legs are at the other vertex
    have hother : ∀ l, l ≠ 0 → l ≠ k.succ → (p l).1 = 1 - v := by
      intro l h0 hk
      by_contra hw
      have hlv : (p l).1 = v := by omega
      obtain ⟨m, hm⟩ := σ.surjective (p l).2
      have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm' with rfl | rfl | rfl
      · exact h0 (hinj (Prod.ext hlv (hm.symm.trans hσ0)))
      · exact hk (hinj (Prod.ext (hlv.trans (congrArg Prod.fst hl).symm)
          (hm.symm.trans (congrArg Prod.snd hl).symm)))
      · exact hne l v (Prod.ext hlv (hm.symm.trans hσ2))
    obtain ⟨a, b, ha0, hak, hb0, hbk, hab, hc⟩ : ∃ a b : Fin 4, a ≠ 0 ∧ a ≠ k.succ ∧ b ≠ 0 ∧
        b ≠ k.succ ∧ a ≠ b ∧ (channel k).pair (Sum.inl (0, 0)) = Sum.inr 0 ∧
          (channel k).pair (Sum.inl (0, 1)) = Sum.inr k.succ ∧
          (channel k).pair (Sum.inl (0, 2)) = Sum.inl (1, 0) ∧
          (channel k).pair (Sum.inl (1, 0)) = Sum.inl (0, 2) ∧
          (channel k).pair (Sum.inl (1, 1)) = Sum.inr a ∧
          (channel k).pair (Sum.inl (1, 2)) = Sum.inr b := by
      clear * -
      decide +revert
    have ha := hother a ha0 hak
    have hb := hother b hb0 hbk
    obtain ⟨ρ, hρ0, hρ1, hρ2⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = ![i, j] (1 - v) ∧
        ρ 1 = (p a).2 ∧ ρ 2 = (p b).2 :=
      (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = a ∧ ρ 1 = b ∧ ρ 2 = c) _ _ _
        (fun h => hne _ _ (Prod.ext ha h.symm)) (fun h => hne _ _ (Prod.ext hb h.symm))
        fun h => hab (hinj (Prod.ext (ha.trans hb.symm) h))
    refine ⟨k, Equiv.swap 0 v, ![σ, ρ], ?_⟩
    set φ := slotsEquiv (L := Fin 4) (Equiv.swap 0 v) ![σ, ρ]
    have hf : Equiv.swap 0 v 1 = 1 - v := by
      obtain h | h : v = 0 ∨ v = 1 := by omega
      all_goals rw [h]; rfl
    have hφ0 : ∀ t, φ (Sum.inl (0, t)) = Sum.inl (v, σ t) := fun t =>
      congrArg (fun u => Sum.inl (u, σ t)) (Equiv.swap_apply_left 0 v)
    have hφ1 : ∀ t, φ (Sum.inl (1, t)) = Sum.inl (1 - v, ρ t) := fun t =>
      congrArg (fun u => Sum.inl (u, ρ t)) hf
    have hφl : ∀ l, φ (Sum.inr l) = Sum.inr l := fun _ => rfl
    have hp0 : p 0 = (v, σ 0) := Prod.ext rfl hσ0.symm
    have hpa : p a = (1 - v, ρ 1) := Prod.ext ha hρ1.symm
    have hpb : p b = (1 - v, ρ 2) := Prod.ext hb hρ2.symm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    have hs : ∀ q : Fin 2 × Fin 3,
        D.pair (φ (Sum.inl q)) = φ ((channel k).pair (Sum.inl q)) := by
      rintro ⟨u, t⟩
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        · rw [h1, hφ0, hφl, ← hp0, hps]
        · rw [h2, hφ0, hφl, ← hl, hps]
        · rw [h3, hφ0, hφ1, hσ2, hρ0, hE]
      · obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        · rw [h4, hφ0, hφ1, hσ2, hρ0, hE, sub_sub_cancel]
        · rw [h5, hφ1, hφl, ← hpa, hps]
        · rw [h6, hφ1, hφl, ← hpb, hps]
    rintro (q | l)
    · exact hs q
    · obtain ⟨q, hq⟩ : ∃ q, (channel k).pair (Sum.inl q) = Sum.inr l := by
        clear * -
        decide +kernel +revert
      rw [← hq, ← hs, D.pair_pair, Diagram.pair_pair]
  · intro k k' ⟨f, τ, h⟩ ⟨f', τ', h'⟩
    have key : ∀ (k : Fin 3) (f : Fin 2 ≃ Fin 2) (τ : Fin 2 → Equiv.Perm (Fin 3)),
        (∀ x, D.pair (slotsEquiv f τ x) = slotsEquiv f τ ((channel k).pair x)) → ∀ l : Fin 4,
        Diagram.vertexOf (D.pair (Sum.inr l)) = Diagram.vertexOf (D.pair (Sum.inr 0)) ↔
          l = 0 ∨ l = k.succ := by
      intro k f τ h l
      have h1 : ∀ l, D.pair (Sum.inr l) = slotsEquiv f τ ((channel k).pair (Sum.inr l)) :=
        fun l => h (Sum.inr l)
      have h2 : ∀ x, Diagram.vertexOf (slotsEquiv (L := Fin 4) f τ x) =
          Sum.map f id (Diagram.vertexOf x) := by
        rintro (⟨v, i⟩ | l) <;> rfl
      rw [h1, h1, h2, h2, (Sum.map_injective.2 ⟨f.injective, Function.injective_id⟩).eq_iff]
      clear h h1
      decide +revert
    have := (key k' f' τ' h' k.succ).1 ((key k f τ h k.succ).2 (Or.inr rfl))
    simpa using this

/-- Two rotations compose to the rotation by the sum. -/
theorem rotateEquiv_trans (r s : V → Fin 3) :
    (rotateEquiv L (Equiv.refl V) r).trans (rotateEquiv L (Equiv.refl V) s) =
      rotateEquiv L (Equiv.refl V) (r + s) := by
  ext x
  rcases x with ⟨v, i⟩ | l
  · simp [rotateEquiv, add_assoc]
  · rfl

variable (R : Type*) [CommRing R]

/-- Isomorphic graphs have one class modulo AS and IHX. -/
theorem of_eq_of_isIsomorphicTo {L : Type*} [DecidableEq L] {n : ℕ} (D D' : Diagram (Fin n) L)
    (h : D.IsIsomorphicTo D') : Space.of R n D' = Space.of R n D := by
  obtain ⟨f, r, hr⟩ := (isIsomorphicTo_iff _ _).1 h
  have h1 : ∀ (E : Diagram (Fin n) L) (v : Fin n),
      Space.of R n (E.map (rotateEquiv L (Equiv.refl _) (Pi.single v 1))) = Space.of R n E := by
    intro E v
    have hp : rotateEquiv L (Equiv.refl _) (Pi.single v (1 : Fin 3)) =
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) *
          Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) := by
      ext x
      rcases x with ⟨w, i⟩ | l
      · rcases eq_or_ne w v with rfl | hw
        · fin_cases i <;> simp [rotateEquiv, Equiv.swap_apply_def]
        · simp [rotateEquiv, Equiv.swap_apply_def, hw]
      · simp [rotateEquiv, Equiv.swap_apply_def]
    rw [hp, show E.map _ = (E.conj _).conj _ from Diagram.conj_mul _ _ E,
      Space.of_swap_slots _ _ _ (by decide), Space.of_swap_slots _ _ _ (by decide), neg_neg]
  have h0 : rotateEquiv L (Equiv.refl (Fin n)) (0 : Fin n → Fin 3) = Equiv.refl _ := by
    ext x; rcases x with ⟨w, i⟩ | l <;> simp [rotateEquiv]
  have h2 : ∀ (E : Diagram (Fin n) L) (v : Fin n) (t : Fin 3),
      Space.of R n (E.map (rotateEquiv L (Equiv.refl _) (Pi.single v t))) = Space.of R n E := by
    intro E v t
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · rw [Pi.single_zero, h0, Diagram.map_refl]
    · exact h1 E v
    · rw [show Pi.single v (2 : Fin 3) = (Pi.single v 1 + Pi.single v 1 : Fin n → Fin 3) by
        rw [← Pi.single_add]; rfl, ← rotateEquiv_trans, ← Diagram.map_map, h1, h1]
  have h3 : ∀ s : Finset (Fin n), ∀ E : Diagram (Fin n) L,
      Space.of R n (E.map (rotateEquiv L (Equiv.refl _) (∑ v ∈ s, Pi.single v (r v)))) =
        Space.of R n E := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro E
      rw [Finset.sum_empty, h0, Diagram.map_refl]
    | insert v s hv ih =>
      intro E
      rw [Finset.sum_insert hv, ← rotateEquiv_trans, ← Diagram.map_map, ih, h2]
  have h4 : rotateEquiv L f r =
      (rotateEquiv L (Equiv.refl _) (∑ v, Pi.single v (r v))).trans (Diagram.vertexEquiv L f) := by
    ext x
    rcases x with ⟨w, i⟩ | l <;> simp [rotateEquiv]
  rw [← hr, h4, ← Diagram.map_map]
  exact (Space.of_relabel n _ f).trans (h3 _ D)

end

end Jacobi.DiagramIsomorphismSanity
