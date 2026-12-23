import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Lift
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Generators of the symbols

Let the graded module, modulo the values of the operators, be finite over the ring that some
partners generate. Then a property of elements of a filtered module holds for all of them if it
holds for finitely many elements, for elements of lower degree and for values of operators, and
passes to sums, multiples by constants and values of these partners.

## Main results

* `Koszul.IsSymbol.exists_finset_induction`
-/

namespace Koszul.IsSymbol

variable {n : ℕ} {A P M S G : Type*} [CommRing A] [CommRing P] [CommRing S] [Algebra A S]
  [AddCommGroup M] [Module A M] [Module P M] [AddCommGroup G] [Module S G] {x : Fin n → P}
  {v : Fin n → M →+ M} {κ : Fin n → ℕ} {η θ : Fin n → S} {K : ℤ → AddSubgroup M}
  {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- **Induction over a filtered module** from finitely many elements, up to elements of lower degree
and values of operators. -/
theorem exists_finset_induction (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
    (hp : IsPartner A v κ θ K σ) {H : Finset (Fin n)}
    (hθ : Module.Finite (Algebra.adjoin A (θ '' H))
      (G ⧸ Ideal.span (Set.range η) • (⊤ : Submodule S G))) :
    ∃ Y : Finset (M × ℤ), (∀ e ∈ Y, e.1 ∈ K e.2) ∧ ∀ N : ℤ → AddSubgroup M,
      (∀ e ∈ Y, e.1 ∈ N e.2) → (∀ j, K (j - 1) ≤ N j) →
      (∀ j i, ∀ y ∈ K (j + κ i), x i • y ∈ N j) →
      (∀ j, ∀ i ∈ H, ∀ y ∈ K j, y ∈ N j → v i y ∈ N (j + κ i + 1)) →
      (∀ j (a : A), ∀ y ∈ K j, y ∈ N j → a • y ∈ N j) → ∀ j, K j ≤ N j := by
  classical
  set J := Ideal.span (Set.range η)
  let _ := h.isInternal.chooseDecomposition
  let f (e : M × ℤ) : G := σ e.2 e.1
  have h₁ (g : G) : ∃ Y : Finset (M × ℤ), (∀ e ∈ Y, e.1 ∈ K e.2) ∧
      g ∈ AddSubgroup.closure (f '' Y) := by
    induction g using DirectSum.Decomposition.inductionOn 𝒢 with
    | zero => exact ⟨∅, by simp, zero_mem _⟩
    | homogeneous g =>
      obtain ⟨a, ha, hg⟩ := h.exists_symbol_eq g.2
      exact ⟨{(a, _)}, by simpa using ha, AddSubgroup.subset_closure ⟨(a, _), by simp, hg⟩⟩
    | add g g' hg hg' =>
      obtain ⟨Y, hY, hgY⟩ := hg
      obtain ⟨Y', hY', hgY'⟩ := hg'
      refine ⟨Y ∪ Y', fun e he => (Finset.mem_union.1 he).elim (hY e) (hY' e), add_mem ?_ ?_⟩
      · exact AddSubgroup.closure_mono (Set.image_mono (by simp)) hgY
      · exact AddSubgroup.closure_mono (Set.image_mono (by simp)) hgY'
  choose Y hY hgY using h₁
  obtain ⟨T, hT⟩ := hθ.fg_top
  have hs := Submodule.mkQ_surjective (J • (⊤ : Submodule S G))
  refine ⟨T.biUnion fun t => Y (Function.surjInv hs t), fun e he => ?_, fun N h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · obtain ⟨t, -, he⟩ := Finset.mem_biUnion.1 he
    exact hY _ e he
  let Q : AddSubgroup G := AddSubgroup.closure {g | ∃ j, ∃ y ∈ K j ⊓ N j, σ j y = g}
  have hQ {j : ℤ} {y : M} (hy : y ∈ K j) (hy' : y ∈ N j) : σ j y ∈ Q :=
    AddSubgroup.subset_closure ⟨j, y, ⟨hy, hy'⟩, rfl⟩
  have hQs (s : S) (hs : ∀ j, ∀ y ∈ K j, y ∈ N j → s • σ j y ∈ Q) (g : G) (hg : g ∈ Q) :
      s • g ∈ Q := by
    refine (AddSubgroup.closure_le (Q.comap (DistribSMul.toAddMonoidHom G s))).2 ?_ hg
    rintro _ ⟨j, y, hy, rfl⟩
    exact hs j y hy.1 hy.2
  have hQR (s : S) (hs : s ∈ Algebra.adjoin A (θ '' H)) : ∀ g ∈ Q, s • g ∈ Q := by
    induction hs using Algebra.adjoin_induction with
    | mem s hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      exact hQs _ fun j y hy hy' => hp.symbol_apply hy ▸ hQ (hp.apply_mem hy) (h₄ j i hi y hy hy')
    | algebraMap a =>
      exact hQs _ fun j y hy hy' => hp.symbol_smul a hy ▸ hQ (hp.smul_mem a hy) (h₅ j a y hy hy')
    | add s t _ _ hs ht => exact fun g hg => add_smul s t g ▸ add_mem (hs g hg) (ht g hg)
    | mul s t _ _ hs ht => exact fun g hg => mul_smul s t g ▸ hs _ (ht g hg)
  have hQJ (g : G) (hg : g ∈ J • (⊤ : Submodule S G)) : g ∈ Q := by
    refine Submodule.smul_induction_on hg (fun s hs g _ => ?_) fun g g' => add_mem
    induction hs using Submodule.span_induction generalizing g with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      induction g using DirectSum.Decomposition.inductionOn 𝒢 with
      | zero => rw [smul_zero]; exact zero_mem _
      | @homogeneous l g =>
        obtain ⟨a, ha, hg⟩ := h.exists_symbol_eq g.2
        obtain ⟨j, rfl⟩ : ∃ j, l = j + κ i := ⟨l - κ i, by ring⟩
        rw [← hg, ← h.symbol_apply ha]
        exact hQ (h.apply_mem ha) (h₃ j i a ha)
      | add g g' hg hg' => rw [smul_add]; exact add_mem (hg trivial) (hg' trivial)
    | zero => rw [zero_smul]; exact zero_mem _
    | add s t _ _ hs ht => rw [add_smul]; exact add_mem (hs g trivial) (ht g trivial)
    | smul a s _ hs => rw [smul_eq_mul, mul_comm, mul_smul]; exact hs _ trivial
  have hsub {g g' : G} (hg' : g' ∈ Q) (hgg : (J • (⊤ : Submodule S G)).mkQ g =
      (J • (⊤ : Submodule S G)).mkQ g') : g ∈ Q := by
    simpa using add_mem (hQJ _ ((Submodule.Quotient.eq _).1 hgg)) hg'
  have hQG (t : G ⧸ J • (⊤ : Submodule S G)) :
      ∀ g, (J • (⊤ : Submodule S G)).mkQ g = t → g ∈ Q := by
    have ht : t ∈ Submodule.span (Algebra.adjoin A (θ '' H)) (T : Set _) := hT ▸ trivial
    have hs' := Function.surjInv_eq hs
    induction ht using Submodule.span_induction with
    | mem t ht =>
      refine fun g hg => hsub ((AddSubgroup.closure_le _).2 ?_ (hgY (Function.surjInv hs t)))
        (hg.trans (hs' t).symm)
      rintro _ ⟨e, he, rfl⟩
      exact hQ (hY _ e he) (h₁ e (Finset.mem_biUnion.2 ⟨t, ht, he⟩))
    | zero => exact fun g hg => hQJ g ((Submodule.Quotient.mk_eq_zero _).1 hg)
    | add t t' _ _ ht ht' =>
      exact fun g hg => hsub (add_mem (ht _ (hs' t)) (ht' _ (hs' t')))
        (by rw [hg, map_add, hs', hs'])
    | smul r t _ ht =>
      exact fun g hg => hsub (hQR r r.2 _ (ht _ (hs' t))) (by rw [hg, map_smul, hs']; rfl)
  have hQN (g : G) (hg : g ∈ Q) (j : ℤ) :
      ∃ y ∈ K j ⊓ N j, σ j y = DirectSum.decompose 𝒢 g j := by
    obtain ⟨F, hF⟩ := h.exists_hom j
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨l, y, hy, rfl⟩ := hg
      obtain rfl | hl := eq_or_ne l j
      · exact ⟨y, hy, (DirectSum.decompose_of_mem_same 𝒢 (h.symbol_mem hy.1)).symm⟩
      · refine ⟨0, zero_mem _, ?_⟩
        rw [DirectSum.decompose_of_mem_ne 𝒢 (h.symbol_mem hy.1) hl]
        exact (h.symbol_eq_zero_iff (zero_mem _)).2 (zero_mem _)
    | zero => exact ⟨0, zero_mem _, by simpa using (hF 0).symm⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨y, hy, hyg⟩ := hg
      obtain ⟨y', hy', hyg'⟩ := hg'
      exact ⟨y + y', add_mem hy hy', by rw [h.symbol_add hy.1 hy'.1, hyg, hyg']; simp⟩
    | neg g _ hg =>
      obtain ⟨y, hy, hyg⟩ := hg
      refine ⟨-y, neg_mem hy, ?_⟩
      have := hF (-⟨y, hy.1⟩)
      rw [map_neg, hF, hyg] at this
      rw [DirectSum.decompose_neg]
      exact this.symm
  intro j y hy
  obtain ⟨y', hy', hyy⟩ := hQN (σ j y) (hQG _ _ rfl) j
  rw [DirectSum.decompose_of_mem_same 𝒢 (h.symbol_mem hy)] at hyy
  simpa using add_mem (h₂ j ((h.symbol_eq_iff hy hy'.1).1 hyy.symm)) hy'.2

end Koszul.IsSymbol
