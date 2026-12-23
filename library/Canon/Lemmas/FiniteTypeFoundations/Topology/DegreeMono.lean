/-
An invariant of degree at most `n` has degree at most `n + 1`.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries

/-!
# The degree filtration increases

The alternating sum over `n + 2` disjoint Y-graphs is the difference of two alternating sums over
the first `n + 1`: one at the cobordism itself, the other at the result of surgery along the last
Y-graph, in which the others live on.

## Main results

* `FiniteTypeFoundations.IsDegreeLE.succ`: degree `≤ n` implies degree `≤ n + 1`.
* `FiniteTypeFoundations.IsDegreeLE.mono`: monotonicity.
-/

open Set Metric Topology TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A sum over the sets of indices is split by the last index. -/
theorem sum_finset_fin_succ {A : Type*} [AddCommMonoid A] {m : ℕ}
    (F : Finset (Fin (m + 1)) → A) :
    ∑ p, F p = ∑ q : Finset (Fin m),
      (F (q.map Fin.castSuccEmb) + F (insert (Fin.last m) (q.map Fin.castSuccEmb))) := by
  classical
  have hu : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
      (insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb)).powerset := by
    have h : insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) =
        (Finset.univ : Finset (Fin (m + 1))) := by
      ext i
      rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl <;> simp
    rw [h, Finset.powerset_univ]
  rw [hu, Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.sum_add_distrib]
  · have hp : (Finset.univ.map (Fin.castSuccEmb (n := m))).powerset =
        (Finset.univ : Finset (Finset (Fin m))).map
          ⟨Finset.map Fin.castSuccEmb, Finset.map_injective _⟩ := by
      ext s
      simp only [Finset.mem_powerset, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact Finset.subset_map_iff.trans ⟨fun ⟨t, _, e⟩ => ⟨t, e.symm⟩, fun ⟨t, e⟩ =>
        ⟨t, Finset.subset_univ _, e.symm⟩⟩
    rw [hp, Finset.sum_map, Finset.sum_map]
    rfl
  · intro s hs t ht e
    have hl : ∀ u ∈ (Finset.univ.map (Fin.castSuccEmb (n := m))).powerset, Fin.last m ∉ u :=
      fun u hu hm => by simpa using Finset.mem_powerset.1 hu hm
    rw [← Finset.erase_insert (hl s hs), ← Finset.erase_insert (hl t ht)]
    exact congrArg (fun u => u.erase (Fin.last m)) e
  · rw [Finset.disjoint_right]
    intro s hs hs'
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
    simpa using Finset.mem_powerset.1 hs' (Finset.mem_insert_self _ t)

/-- Surgery along renumbered solid tori, the renumbering being a bijection. -/
theorem Cobordism.IsSurgeryAlong.of_bijective {M R : Cobordism g f} {P : M.InteriorPiece}
    {ι ι' : Type} {e : ι' → ι} (he : Function.Bijective e) {κ : ι → ℝ × ℂ → P.space.carrier}
    (h : M.IsSurgeryAlong P (fun i => κ (e i)) R) : M.IsSurgeryAlong P κ R := by
  have hu : ∀ i, e ((Equiv.ofBijective e he).symm i) = i :=
    (Equiv.ofBijective e he).apply_symm_apply
  have h' := IsSurgeryRelBoundary.reindex (Equiv.ofBijective e he).symm h
  exact (by simpa only [hu] using h' : IsSurgeryRelBoundary (fun i => P.map ∘ κ i) M.param R.param)

/-- **An invariant of degree at most `n` has degree at most `n + 1`.** -/
theorem IsDegreeLE.succ {V : Type*} [AddCommGroup V] {S : Set (LagrangianClass g f)} {n : ℕ}
    {v : S → V} (hv : IsDegreeLE S n v) : IsDegreeLE S (n + 1) v := by
  classical
  intro c M hc P G U κ R W hG hd hR
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hball : ∀ {q : ℝ × ℂ}, q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 → ‖q.2‖ ≤ 1 := fun hq =>
    (mem_ball_zero_iff.1 hq.2).le
  let l : Fin (n + 2) := Fin.last (n + 1)
  let cs : Fin (n + 1) → Fin (n + 2) := Fin.castSucc
  let up : Finset (Fin (n + 1)) → Finset (Fin (n + 2)) := fun q => q.map Fin.castSuccEmb
  have hup : ∀ {q i}, i ∈ up q ↔ ∃ j ∈ q, cs j = i := fun {q i} => by simp [up, cs]
  have hd₀ : Pairwise fun i j : Fin (n + 1) => Disjoint (U (cs i)) (U (cs j)) :=
    fun i j hij => hd fun e => hij (Fin.castSucc_injective _ e)
  -- the first sum
  have h₀ : ∑ q : Finset (Fin (n + 1)), (-1 : ℤ) ^ q.card • v (W (up q)) = 0 := by
    refine hv c M hc P (fun i => G (cs i)) (fun i => U (cs i)) (fun i => κ (cs i))
      (fun q => R (up q)) (fun q => W (up q)) (fun i => hG (cs i)) hd₀ fun q => ⟨(hR _).1, ?_⟩
    let e : (Σ i : q, Fin (G (cs i)).numEdges × Bool) →
        Σ i : up q, Fin (G i).numEdges × Bool := fun x => ⟨⟨cs x.1, hup.2 ⟨_, x.1.2, rfl⟩⟩, x.2⟩
    have he : Function.Bijective e := by
      refine ⟨?_, fun ⟨⟨i, hi⟩, x⟩ => ?_⟩
      · rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩ h
        simp only [e, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
        obtain rfl := Fin.castSucc_injective _ h.1
        rw [eq_of_heq h.2]
      · obtain ⟨j, hj, rfl⟩ := hup.1 hi
        exact ⟨⟨⟨j, hj⟩, x⟩, rfl⟩
    exact IsSurgeryRelBoundary.reindex (Equiv.ofBijective e he) (hR (up q)).2
  -- the result of surgery along the last Y-graph
  let κl : (Σ i : ({l} : Finset (Fin (n + 2))), Fin (G i).numEdges × Bool) → ℝ × ℂ →
      P.space.carrier := fun x => κ x.1 x.2
  have hκl : IsFramedTubes P.space.orientation κl :=
    isFramedTubes_sigma (G := fun i : ({l} : Finset (Fin (n + 2))) => G i) (fun i => (hG i).2)
      fun i j hij => absurd (Subtype.ext ((Finset.mem_singleton.1 i.2).trans
        (Finset.mem_singleton.1 j.2).symm)) hij
  obtain ⟨-, -, φ, ν, hφ, hm⟩ := (hR {l}).2
  let O := Cobordism.coresFree hκl
  have hUO : ∀ i, U (cs i) ⊆ (O : Set P.space.carrier) := fun i =>
    Cobordism.subset_coresFree hκl fun x q hq hU => disjoint_left.1
      (hd (show ((x.1 : Fin (n + 2))) ≠ cs i from
        (Finset.mem_singleton.1 x.1.2).symm ▸ (Fin.castSucc_ne_last i).symm))
      ((hG _).2.apply_mem x.2 q.1 (hball hq)) hU
  have : Nonempty O := Cobordism.nonempty_of_isYGraph (hG (cs 0)).1 (hG (cs 0)).2 (hUO 0)
  let Q : (R {l}).InteriorPiece := P.reglue hκl hφ hm
  let G₁ : Fin (n + 1) → GraphClasper Q.space.orientation (∅ : Set Q.space.carrier) := fun i =>
    (G (cs i)).restrictOpens O ((hG (cs i)).2.exists_isAtlas_of_subset (hUO i))
  let U₁ : Fin (n + 1) → Set Q.space.carrier := fun i => Subtype.val ⁻¹' U (cs i)
  let κ₁ : ∀ i, Fin (G₁ i).numEdges × Bool → ℝ × ℂ → Q.space.carrier :=
    fun i y => opensLift O (κ (cs i) y)
  have hG₁ : ∀ i, (G₁ i).IsYGraph ∧ (G₁ i).IsSurgeryTube (U₁ i) (κ₁ i) := fun i =>
    ⟨Cobordism.isYGraph_restrictOpens (hG (cs i)).1 (hG (cs i)).2 (hUO i),
      (hG (cs i)).2.restrictOpens (hUO i)⟩
  have hd₁ : Pairwise fun i j => Disjoint (U₁ i) (U₁ j) := fun i j hij =>
    (hd₀ hij).preimage _
  have h₁ : ∑ q : Finset (Fin (n + 1)), (-1 : ℤ) ^ q.card • v (W (insert l (up q))) = 0 := by
    have key : ∀ q : Finset (Fin (n + 1)), ∃ R' : Cobordism g f,
        Quot.mk _ R' = (W (insert l (up q))).1.1 ∧
        (R {l}).IsSurgeryAlong Q
          (fun x : (Σ i : q, Fin (G₁ i).numEdges × Bool) => κ₁ x.1 x.2) R' := by
      intro q
      obtain ⟨R', hR'⟩ := (R {l}).exists_isSurgeryAlong Q
        (isFramedTubes_sigma (G := fun i : q => G₁ i) (fun i => (hG₁ i).2)
          fun i j hij => hd₁ fun e => hij (Subtype.ext e))
      refine ⟨R', ?_, hR'⟩
      let κq : (Σ i : q, Fin (G (cs i)).numEdges × Bool) → ℝ × ℂ → P.space.carrier :=
        fun x => κ (cs x.1) x.2
      have hκq : IsFramedTubes P.space.orientation κq :=
        isFramedTubes_sigma (G := fun i : q => G (cs i)) (fun i => (hG (cs i)).2)
          fun i j hij => hd₀ fun e => hij (Subtype.ext e)
      have hsum : M.IsSurgeryAlong P (Sum.elim κl κq) R' :=
        Cobordism.IsSurgeryAlong.sum_reglue hκl hφ hm hκq
          (fun x y p hp p' hp' e => disjoint_left.1
            (hd (show ((x.1 : Fin (n + 2))) ≠ cs y.1 from
              (Finset.mem_singleton.1 x.1.2).symm ▸ (Fin.castSucc_ne_last _).symm))
            ((hG _).2.apply_mem x.2 p.1 (hball hp))
            (show κ x.1 x.2 p ∈ U (cs y.1) by
              rw [show κ x.1 x.2 p = κ (cs y.1) y.2 p' from e]
              exact (hG _).2.apply_mem y.2 p'.1 (hball hp'))) hR'
      let e : (Σ i : ({l} : Finset (Fin (n + 2))), Fin (G i).numEdges × Bool) ⊕
          (Σ i : q, Fin (G (cs i)).numEdges × Bool) →
          Σ i : (insert l (up q) : Finset (Fin (n + 2))), Fin (G i).numEdges × Bool :=
        Sum.elim (fun x => ⟨⟨x.1, Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 x.1.2))⟩,
          x.2⟩) fun x => ⟨⟨cs x.1, Finset.mem_insert_of_mem (hup.2 ⟨_, x.1.2, rfl⟩)⟩, x.2⟩
      have he : Function.Bijective e := by
        refine ⟨?_, fun ⟨⟨i, hi⟩, x⟩ => ?_⟩
        · rintro (⟨⟨i, hi⟩, x⟩ | ⟨⟨i, hi⟩, x⟩) (⟨⟨j, hj⟩, y⟩ | ⟨⟨j, hj⟩, y⟩) h <;>
            simp only [e, Sum.elim_inl, Sum.elim_inr, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
          · obtain rfl := h.1
            rw [eq_of_heq h.2]
          · exact absurd (h.1.symm.trans (Finset.mem_singleton.1 hi)) (Fin.castSucc_ne_last j)
          · exact absurd (h.1.trans (Finset.mem_singleton.1 hj)) (Fin.castSucc_ne_last i)
          · obtain rfl := Fin.castSucc_injective _ h.1
            rw [eq_of_heq h.2]
        · rcases Finset.mem_insert.1 hi with rfl | hi'
          · exact ⟨Sum.inl ⟨⟨l, Finset.mem_singleton_self _⟩, x⟩, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := hup.1 hi'
            exact ⟨Sum.inr ⟨⟨j, hj⟩, x⟩, rfl⟩
      have hall : M.IsSurgeryAlong P (fun x : (Σ i : (insert l (up q) : Finset (Fin (n + 2))),
          Fin (G i).numEdges × Bool) => κ x.1 x.2) R' := by
        refine Cobordism.IsSurgeryAlong.of_bijective he ?_
        convert hsum using 1
        funext z
        cases z <;> rfl
      rw [← (hR (insert l (up q))).1]
      exact Quot.sound (hall.equivalent_of_isFramedTubes
        (isFramedTubes_sigma (G := fun i : (insert l (up q) : Finset (Fin (n + 2))) => G i)
          (fun i => (hG i).2) fun i j hij => hd fun e => hij (Subtype.ext e)) (hR _).2)
    choose R' hR'W hR' using key
    exact hv (W {l}) (R {l}) (hR {l}).1 Q G₁ U₁ κ₁ R' (fun q => W (insert l (up q))) hG₁ hd₁
      fun q => ⟨hR'W q, hR' q⟩
  have hl : ∀ q, l ∉ up q := fun q hm => by
    obtain ⟨j, -, e⟩ := hup.1 hm
    exact Fin.castSucc_ne_last j e
  rw [sum_finset_fin_succ, Finset.sum_add_distrib]
  have h₁' : ∑ q : Finset (Fin (n + 1)),
      (-1 : ℤ) ^ (insert l (up q)).card • v (W (insert l (up q))) = 0 := by
    simp only [Finset.card_insert_of_notMem (hl _), up, Finset.card_map, pow_succ, mul_neg,
      mul_one, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
    exact h₁
  have h₀' : ∑ q : Finset (Fin (n + 1)), (-1 : ℤ) ^ (up q).card • v (W (up q)) = 0 := by
    simpa only [up, Finset.card_map] using h₀
  exact (congrArg₂ (· + ·) h₀' h₁').trans (add_zero 0)

/-- **The degree filtration increases.** -/
theorem IsDegreeLE.mono {V : Type*} [AddCommGroup V] {S : Set (LagrangianClass g f)} {n m : ℕ}
    (hnm : n ≤ m) {v : S → V} (hv : IsDegreeLE S n v) : IsDegreeLE S m v := by
  induction m, hnm using Nat.le_induction with
  | base => exact hv
  | succ m _ ih => exact ih.succ

end FiniteTypeFoundations

end
