/-
Finitely many surgeries realised inside a manifold, one after the other.
-/
import Canon.Lemmas.Clasper.ExchangeCompose
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Finitely many surgeries, one after the other

* `Clasper.IsSupportedExchange.exists_of_fin`: a finite sequence of surgeries, each realised
  within a compact set, such that the solid tori of each lie outside the sets of the earlier
  ones, is realised as one surgery within the union of the sets.
* `Clasper.IsSupportedExchange.exists_of_rank`: the same for a finite family with an injective
  rank, the surgeries being performed in the order of increasing rank.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The places of a sequence of `n + 1` families: those of the first `n` families, and those of
the last one. -/
def finSuccProdEquiv (n : ℕ) (β : Type*) : Fin (n + 1) × β ≃ (Fin n × β) ⊕ β where
  toFun x := Fin.lastCases (motive := fun _ => (Fin n × β) ⊕ β) (Sum.inr x.2)
    (fun i => Sum.inl (i, x.2)) x.1
  invFun := Sum.elim (fun y => (y.1.castSucc, y.2)) (fun b => (Fin.last n, b))
  left_inv := by
    rintro ⟨i, b⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv := by
    rintro (⟨i, b⟩ | b) <;> simp

/-- **Finitely many surgeries, one after the other.**  If for each `i < n + 1` a surgery along
solid tori `κ i b` is realised within a compact set `S i` by a map `f i` which is the identity
outside a set `K i`, and the open solid tori of the `j`-th surgery do not meet `S i` for
`i < j`, then the surgery along all the solid tori is realised within the union of the sets
`S i` by a map which is the identity outside the union of the sets `K i`. -/
theorem IsSupportedExchange.exists_of_fin {β : Type*} :
    ∀ {n : ℕ} {κ ν : Fin (n + 1) → β → ℝ × ℂ → M} {f : Fin (n + 1) → M → M}
      {S K : Fin (n + 1) → Set M},
      (∀ i, IsSupportedExchange o (κ i) (ν i) (f i) (S i)) →
      (∀ i p, p ∉ K i → f i p = p) →
      (∀ i j, i < j → ∀ b (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ j b (t, w) ∉ S i) →
      ∃ (ν' : Fin (n + 1) × β → ℝ × ℂ → M) (f' : M → M),
        IsSupportedExchange o (fun x : Fin (n + 1) × β => κ x.1 x.2) ν' f' (⋃ i, S i) ∧
          ∀ p, p ∉ ⋃ i, K i → f' p = p := by
  intro n
  induction n with
  | zero =>
    intro κ ν f S K h hK _
    refine ⟨fun x => ν x.1 x.2, f 0, ?_, fun p hp => hK 0 p fun hp0 => hp (mem_iUnion.2 ⟨0, hp0⟩)⟩
    have hi0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.eq_zero i
    have hS : (⋃ i, S i) = S 0 := by
      ext p
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => hi0 i ▸ hi, fun hp => ⟨0, hp⟩⟩
    have hκ : (fun x : Fin (0 + 1) × β => κ x.1 x.2) = fun x => κ 0 x.2 := by
      funext ⟨i, b⟩
      rw [hi0 i]
    have hν : (fun x : Fin (0 + 1) × β => ν x.1 x.2) = fun x => ν 0 x.2 := by
      funext ⟨i, b⟩
      rw [hi0 i]
    rw [hS, hκ, hν]
    exact (h 0).reindex
      { toFun := fun x : Fin (0 + 1) × β => x.2
        invFun := fun b => (0, b)
        left_inv := fun ⟨i, b⟩ => by rw [hi0 i]
        right_inv := fun _ => rfl }
  | succ n ih =>
    intro κ ν f S K h hK hd
    obtain ⟨ν₁, f₁, h₁, hK₁⟩ := ih (κ := fun i => κ i.castSucc) (ν := fun i => ν i.castSucc)
      (f := fun i => f i.castSucc) (S := fun i => S i.castSucc) (K := fun i => K i.castSucc)
      (fun i => h i.castSucc) (fun i => hK i.castSucc)
      (fun i j hij => hd i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij))
    have h₂ := h (Fin.last (n + 1))
    have hc := h₁.comp h₂ (fun b t w hw hmem => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact hd i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i) b t w hw hi)
    have hr := hc.reindex (finSuccProdEquiv (n + 1) β)
    have hS : (⋃ i : Fin (n + 1), S i.castSucc) ∪ S (Fin.last (n + 1)) = ⋃ i, S i := by
      ext p
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | hp)
        · exact ⟨_, hi⟩
        · exact ⟨_, hp⟩
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
    have hκ : (fun x => Sum.elim (fun x : Fin (n + 1) × β => κ x.1.castSucc x.2)
        (κ (Fin.last (n + 1))) (finSuccProdEquiv (n + 1) β x)) =
        fun x : Fin (n + 1 + 1) × β => κ x.1 x.2 := by
      funext ⟨i, b⟩
      induction i using Fin.lastCases with
      | last => simp [finSuccProdEquiv]
      | cast i => simp [finSuccProdEquiv]
    rw [hS, hκ] at hr
    refine ⟨_, _, hr, fun p hp => ?_⟩
    have hp1 : p ∉ ⋃ i : Fin (n + 1), K i.castSucc := fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hp (mem_iUnion.2 ⟨_, hi⟩)
    have hp2 : p ∉ K (Fin.last (n + 1)) := fun hm => hp (mem_iUnion.2 ⟨_, hm⟩)
    show f (Fin.last (n + 1)) (f₁ p) = p
    rw [hK₁ p hp1, hK _ p hp2]

/-- **Finitely many surgeries in the order of a rank.**  If for each `i < n + 1` a surgery along
solid tori `κ i b` is realised within a compact set `S i` by a map `f i` which is the identity
outside a set `K i`, and for an injective rank `r` the open solid tori of the `j`-th surgery do
not meet `S i` whenever `r i < r j`, then the surgery along all the solid tori is realised
within the union of the sets `S i` by a map which is the identity outside the union of the sets
`K i`: the surgeries are performed in the order of increasing rank. -/
theorem IsSupportedExchange.exists_of_rank {β : Type*} {n : ℕ}
    {κ ν : Fin (n + 1) → β → ℝ × ℂ → M} {f : Fin (n + 1) → M → M} {S K : Fin (n + 1) → Set M}
    (r : Fin (n + 1) → ℕ) (hr : Injective r)
    (h : ∀ i, IsSupportedExchange o (κ i) (ν i) (f i) (S i))
    (hK : ∀ i p, p ∉ K i → f i p = p)
    (hd : ∀ i j, r i < r j → ∀ b (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ j b (t, w) ∉ S i) :
    ∃ (ν' : Fin (n + 1) × β → ℝ × ℂ → M) (f' : M → M),
      IsSupportedExchange o (fun x : Fin (n + 1) × β => κ x.1 x.2) ν' f' (⋃ i, S i) ∧
        ∀ p, p ∉ ⋃ i, K i → f' p = p := by
  set σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort r with hσ
  have hmono : StrictMono (r ∘ σ) :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp σ.injective)
  obtain ⟨ν₁, f₁, h₁, hK₁⟩ := IsSupportedExchange.exists_of_fin (κ := fun i => κ (σ i))
    (ν := fun i => ν (σ i)) (f := fun i => f (σ i)) (S := fun i => S (σ i))
    (K := fun i => K (σ i)) (fun i => h (σ i)) (fun i => hK (σ i))
    (fun i j hij => hd (σ i) (σ j) (hmono hij))
  have hU : ∀ T : Fin (n + 1) → Set M, (⋃ i, T (σ i)) = ⋃ i, T i := fun T => by
    ext p
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  have hr' := h₁.reindex (Equiv.prodCongr σ.symm (Equiv.refl β))
  have hκ : (fun x : Fin (n + 1) × β =>
      κ (σ ((Equiv.prodCongr σ.symm (Equiv.refl β)) x).1)
        ((Equiv.prodCongr σ.symm (Equiv.refl β)) x).2) = fun x => κ x.1 x.2 := by
    funext ⟨i, b⟩
    simp
  rw [hU S, hκ] at hr'
  refine ⟨_, _, hr', fun p hp => hK₁ p ?_⟩
  rwa [hU K]

end Clasper
