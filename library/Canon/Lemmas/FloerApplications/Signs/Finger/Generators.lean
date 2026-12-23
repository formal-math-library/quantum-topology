/-
The generators after the birth of two crossings on one pair of circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Mathlib.Logic.Equiv.Sum

/-!
# Generators across a finger

Let the crossings of the circles `A` with the circles `C` be translates `T` of those of `A` with
`B`, with the same numbers of the circles, and two more points `p` and `p'` on one circle of each
family.  A generator of `(A, C)` is then a translated generator of `(A, B)`, or it has one of the
two points, and exchanging the two pairs the generators of the second kind.

## Main results

* `FarFloer.Signs.IsBirthCrossing`: the hypotheses on the crossings.
* `FarFloer.Signs.IsBirthCrossing.exists_birthGeneratorEquiv`: the generators with their tuples.
-/

open Set Function HeegaardFloer FloerAnalysis.HS

namespace FarFloer.Signs

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The crossings of `A` with `C` are the images under `T` of those with `B`, circle by circle,
and two points `p` and `p'` of `A j₀` and `C i₀`. -/
structure IsBirthCrossing (A B C : Fin d → Set S) (j₀ i₀ : Fin d) (T : S → S) (p p' : S) :
    Prop where
  /-- The lower circles are disjoint. -/
  disjoint_lower : Pairwise (Disjoint on A)
  /-- The new circles are disjoint. -/
  disjoint_new : Pairwise (Disjoint on C)
  /-- The translates are the other crossings. -/
  bijOn : BijOn T ((⋃ k, A k) ∩ ⋃ k, B k) (((⋃ k, A k) ∩ ⋃ k, C k) \ {p, p'})
  /-- The translates keep the numbers of the circles. -/
  index : ∀ q ∈ (⋃ k, A k) ∩ ⋃ k, B k, ∀ k,
    (q ∈ A k → T q ∈ A k) ∧ (q ∈ B k → T q ∈ C k)
  /-- The first new point. -/
  mem_left : p ∈ A j₀ ∩ C i₀
  /-- The second new point. -/
  mem_right : p' ∈ A j₀ ∩ C i₀
  /-- They are two. -/
  ne : p ≠ p'

namespace IsBirthCrossing

variable {A B C : Fin d → Set S} {j₀ i₀ : Fin d} {T : S → S} {p p' : S}
  (h : IsBirthCrossing A B C j₀ i₀ T p p')
include h

omit [TopologicalSpace S] in
/-- A tuple has a new point at the number of its lower circle only. -/
theorem notMem_pair {r : Fin d → S} (hr : ∀ k, r k ∈ A k) {k : Fin d} (hk : k ≠ j₀) :
    r k ∉ ({p, p'} : Set S) := by
  rintro (e | e)
  · exact disjoint_left.1 (h.disjoint_lower hk) (hr k) (e ▸ h.mem_left.1)
  · exact disjoint_left.1 (h.disjoint_lower hk) (hr k) (e ▸ h.mem_right.1)

/-- One new point may be exchanged for the other. -/
theorem mk_update_mem {r : Fin d → S} (hr : ∀ k, r k ∈ A k)
    (hC : SymmetricProductSpace.mk r ∈ torus C) {a b : S} (ha : r j₀ = a)
    (haC : a ∈ C i₀) (hb : b ∈ A j₀ ∩ C i₀) :
    SymmetricProductSpace.mk (update r j₀ b) ∈ torus A ∩ torus C := by
  refine ⟨⟨_, fun k => ?_, rfl⟩, ?_⟩
  · rcases eq_or_ne k j₀ with rfl | hk
    · rw [update_self]; exact hb.1
    · rw [update_of_ne hk]; exact hr k
  · obtain ⟨q, hq, he⟩ := hC
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q r).1 he
    have hi : σ j₀ = i₀ := by
      by_contra hne
      have hj : q (σ j₀) = a := ha
      exact disjoint_left.1 (h.disjoint_new hne) (hj ▸ hq (σ j₀)) haC
    refine ⟨update (q ∘ σ) j₀ b ∘ σ.symm, fun i => ?_,
      ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, rfl⟩).symm⟩
    rw [comp_apply]
    rcases eq_or_ne (σ.symm i) j₀ with hi' | hi'
    · rw [hi', update_self, show i = i₀ by rw [← hi, ← hi', σ.apply_symm_apply]]
      exact hb.2
    · rw [update_of_ne hi', comp_apply, σ.apply_symm_apply]
      exact hq i

/-- **The generators after a birth.**  They are the translated generators of `(A, B)` and pairs
that differ only at the number of the two new points. -/
theorem exists_birthGeneratorEquiv :
    ∃ (E : Type u) (rest : E → Fin d → S)
      (e : ↥(torus A ∩ torus B) ⊕ (E ⊕ E) ≃ ↥(torus A ∩ torus C)),
      (∀ x r, (∀ k, r k ∈ A k) → SymmetricProductSpace.mk r = x.1 →
        (e (.inl x)).1 = SymmetricProductSpace.mk (T ∘ r)) ∧
      (∀ m, (∀ k, rest m k ∈ A k) ∧ rest m j₀ = p ∧
        ∀ k, k ≠ j₀ → rest m k ∈ T '' ((⋃ k, A k) ∩ ⋃ k, B k)) ∧
      (∀ m, (e (.inr (.inl m))).1 = SymmetricProductSpace.mk (rest m)) ∧
      (∀ m, (e (.inr (.inr m))).1 = SymmetricProductSpace.mk (update (rest m) j₀ p')) ∧
      Injective rest := by
  classical
  have tuple : ∀ y : ↥(torus A ∩ torus C), ∃ r : Fin d → S, (∀ k, r k ∈ A k) ∧
      SymmetricProductSpace.mk r = y.1 := by
    rintro ⟨y, ⟨r, hr, rfl⟩, -⟩
    exact ⟨r, hr, rfl⟩
  choose P hPA hPy using tuple
  have hPC : ∀ y, SymmetricProductSpace.mk (P y) ∈ torus C := fun y => (hPy y).symm ▸ y.2.2
  have huniq : ∀ y r, (∀ k, r k ∈ A k) → SymmetricProductSpace.mk r = y.1 → P y = r :=
    fun y r hr e => eq_of_mk_eq_of_subordinate h.disjoint_lower (hPA y) hr ((hPy y).trans e.symm)
  -- the old generators
  set C' : Fin d → Set S := fun k => C k \ {p, p'}
  have hU : (⋃ k, C' k) = (⋃ k, C k) \ {p, p'} := (iUnion_sdiff _ _).symm
  have hC' : Pairwise (Disjoint on C') :=
    fun i j hij => (h.disjoint_new hij).mono sdiff_subset sdiff_subset
  obtain ⟨e₀, he₀⟩ := exists_generatorEquiv (B := B) h.disjoint_lower hC'
    (T := T) (by rw [hU, ← inter_sdiff_assoc]; exact h.bijOn)
    fun q hq k => ⟨(h.index q hq k).1, fun hk =>
      ⟨(h.index q hq k).2 hk, (h.bijOn.mapsTo hq).2⟩⟩
  have hold : ∀ y : ↥(torus A ∩ torus C), y.1 ∈ torus A ∩ torus C' ↔
      P y j₀ ≠ p ∧ P y j₀ ≠ p' := fun y => by
    constructor
    · rintro ⟨-, hy⟩
      have := mem_iUnion_of_mk_mem ((hPy y).symm ▸ hy) j₀
      rw [hU] at this
      exact ⟨fun e => this.2 (Or.inl e), fun e => this.2 (Or.inr e)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨y.2.1, ?_⟩
      obtain ⟨q, hq, he⟩ := y.2.2
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q (P y)).1 (he.trans (hPy y).symm)
      refine ⟨_, fun i => ⟨hq i, ?_⟩, he⟩
      have hqi : q i = P y (σ.symm i) := by rw [hσ, comp_apply, σ.apply_symm_apply]
      rw [hqi]
      rcases eq_or_ne (σ.symm i) j₀ with hi | hi
      · rw [hi]
        exact not_or.2 ⟨h1, h2⟩
      · exact h.notMem_pair (hPA y) hi
  -- the pairs
  let E := {y : ↥(torus A ∩ torus C) // P y j₀ = p}
  let swap : E → ↥(torus A ∩ torus C) := fun m =>
    ⟨SymmetricProductSpace.mk (update (P m.1) j₀ p'),
      h.mk_update_mem (hPA m.1) (hPC m.1) m.2 h.mem_left.2 h.mem_right⟩
  have hswapA : ∀ m : E, ∀ k, update (P m.1) j₀ p' k ∈ A k := fun m k => by
    rcases eq_or_ne k j₀ with rfl | hk
    · rw [update_self]; exact h.mem_right.1
    · rw [update_of_ne hk]; exact hPA _ k
  have hswap : ∀ m, P (swap m) = update (P m.1) j₀ p' := fun m =>
    huniq _ _ (hswapA m) rfl
  let old : ↥(torus A ∩ torus B) → ↥(torus A ∩ torus C) := fun x =>
    ⟨(e₀ x).1, (e₀ x).2.1,
      let ⟨q, hq, he⟩ := (e₀ x).2.2
      ⟨q, fun i => (hq i).1, he⟩⟩
  let F : ↥(torus A ∩ torus B) ⊕ (E ⊕ E) → ↥(torus A ∩ torus C) :=
    Sum.elim old (Sum.elim Subtype.val swap)
  have hFold : ∀ x, P (old x) j₀ ≠ p ∧ P (old x) j₀ ≠ p' := fun x => (hold (old x)).1 (e₀ x).2
  have hbij : Bijective F := by
    constructor
    · rintro (x | m | m) (x' | m' | m') hxy <;> simp only [F, Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg _ (e₀.injective (Subtype.ext (congrArg Subtype.val hxy :)))
      · exact absurd (hxy ▸ m'.2) (hFold x).1
      · exact absurd (by rw [hxy, hswap, update_self]) (hFold x).2
      · exact absurd (hxy ▸ m.2) (hFold x').1
      · rw [Subtype.ext hxy]
      · exact absurd (show p = p' by rw [← m.2, hxy, hswap, update_self]) h.ne
      · exact absurd (by rw [← hxy, hswap, update_self]) (hFold x').2
      · exact absurd (show p = p' by rw [← m'.2, ← hxy, hswap, update_self]) h.ne
      · refine congrArg _ (congrArg _ (Subtype.ext (Subtype.ext ?_)))
        have hP : update (P m.1) j₀ p' = update (P m'.1) j₀ p' := by
          rw [← hswap, ← hswap, hxy]
        rw [← hPy m.1, ← hPy m'.1]
        refine congrArg _ (funext fun k => ?_)
        rcases eq_or_ne k j₀ with rfl | hk
        · rw [m.2, m'.2]
        · simpa [update_of_ne hk] using congrFun hP k
    · intro y
      by_cases hp : P y j₀ = p
      · exact ⟨.inr (.inl ⟨y, hp⟩), rfl⟩
      by_cases hp' : P y j₀ = p'
      · have hm : SymmetricProductSpace.mk (update (P y) j₀ p) ∈ torus A ∩ torus C :=
          h.mk_update_mem (hPA y) (hPC y) hp' h.mem_right.2 h.mem_left
        have hmA : ∀ k, update (P y) j₀ p k ∈ A k := fun k => by
          rcases eq_or_ne k j₀ with rfl | hk
          · rw [update_self]; exact h.mem_left.1
          · rw [update_of_ne hk]; exact hPA _ k
        have hP : P ⟨_, hm⟩ = update (P y) j₀ p := huniq _ _ hmA rfl
        refine ⟨.inr (.inr ⟨⟨_, hm⟩, by rw [hP, update_self]⟩), Subtype.ext ?_⟩
        show SymmetricProductSpace.mk (update (P ⟨_, hm⟩) j₀ p') = y.1
        rw [hP, update_idem, ← hp', update_eq_self, hPy]
      · refine ⟨.inl (e₀.symm ⟨y.1, (hold y).2 ⟨hp, hp'⟩⟩), Subtype.ext ?_⟩
        show (e₀ (e₀.symm _)).1 = y.1
        rw [e₀.apply_symm_apply]
  refine ⟨E, fun m => P m.1, Equiv.ofBijective F hbij, fun x r hr hx => he₀ x r hr hx,
    fun m => ⟨hPA _, m.2, fun k hk => ?_⟩, fun m => (hPy m.1).symm, fun m => rfl,
    fun m m' he => Subtype.ext (Subtype.ext ?_)⟩
  · rw [h.bijOn.image_eq]
    exact ⟨⟨mem_iUnion.2 ⟨k, hPA _ k⟩, mem_iUnion_of_mk_mem (hPC m.1) k⟩,
      h.notMem_pair (hPA _) hk⟩
  · exact ((hPy m.1).symm.trans (congrArg _ he)).trans (hPy m'.1)

end IsBirthCrossing

end FarFloer.Signs
