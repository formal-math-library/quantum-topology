/-
The idempotents of the rows with legs kill turns inside a bundle of legs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Slots
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra

/-!
# Turns inside a bundle of legs

A morphism into a row of petals and legs that the idempotent of the row fixes is killed by a cap
over two neighbouring strands of one bundle of legs.

## Main results

* `Canon.BHMVPlanar.comp_e_eq_zero_of_legs`, `Canon.BHMVPlanar.comp_capAt_eq_zero_of_legs`
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (bundleSize bundleSize_eq_sum)

namespace Canon.TL

variable {K : Type*} [Field K] {δ : K} {k : ℕ}

/-- The idempotent of a row of bundles kills a generator inside a bundle. -/
theorem bundleIdem_comp_e
    (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0) :
    ∀ {n : ℕ} (c : Fin n → ℕ), (∀ i, c i ≤ k) → ∀ (i : Fin n) (l : ℕ), l + 1 < c i →
      ∀ (q : Fin (bundleSize c - 1)),
        (q : ℕ) = ∑ t : Fin (i : ℕ), c (Fin.castLE i.isLt.le t) + l →
        bundleIdem δ c ≫ (e δ q : TLCat.of δ (bundleSize c) ⟶ TLCat.of δ (bundleSize c)) = 0
  | 0, _, _, i => i.elim0
  | n + 1, c, hc, i => fun l hl q hq => by
    have hlast := isJonesWenzl_jonesWenzl_of_le hu (show c (Fin.last n) ≤ k + 1 by
      have := hc (Fin.last n); omega)
    induction i using Fin.lastCases with
    | last =>
      have hs : (q : ℕ) = bundleSize (fun j => c j.castSucc) + l := by
        rw [hq, bundleSize_eq_sum]
        rfl
      have he : (e δ q : TLCat.of δ (bundleSize c) ⟶ TLCat.of δ (bundleSize c)) =
          tensorHom δ (𝟙 (TLCat.of δ (bundleSize fun j => c j.castSucc)))
            (e δ (⟨l, by omega⟩ : Fin (c (Fin.last n) - 1)) :
              TLCat.of δ (c (Fin.last n)) ⟶ TLCat.of δ (c (Fin.last n))) := by
        rw [← diagram_id]
        simp only [e, tensorHom_diagram, PlanarMatching.id_tensor_capCup]
        exact congrArg (fun i => diagram δ (PlanarMatching.capCup i)) (Fin.ext hs)
      rw [he]
      exact (tensorHom_comp _ _ _ _).trans ((congrArg (tensorHom δ _)
        (show (jonesWenzl δ (c (Fin.last n))).asHom ≫ (e δ (⟨l, by omega⟩ :
            Fin (c (Fin.last n) - 1)) :
              TLCat.of δ (c (Fin.last n)) ⟶ TLCat.of δ (c (Fin.last n))) = 0 from
          hlast.e_mul _)).trans (tensorHom_zero _))
    | cast i =>
      have hle : ∑ t : Fin (i : ℕ), c (Fin.castLE i.castSucc.isLt.le t) + c i.castSucc ≤
          bundleSize fun j => c j.castSucc := by
        rw [bundleSize_eq_sum]
        calc _ = ∑ t : Fin ((i : ℕ) + 1),
              c (Fin.castSucc (Fin.castLE (Nat.succ_le_of_lt i.isLt) t)) := by
              rw [Fin.sum_univ_castSucc]; rfl
          _ ≤ _ := by
              refine (Finset.sum_map Finset.univ (Fin.castLEEmb (Nat.succ_le_of_lt i.isLt))
                fun j => c j.castSucc).symm.trans_le ?_
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hq' : (q : ℕ) < bundleSize (fun j => c j.castSucc) - 1 := by
        have : (q : ℕ) + 2 ≤ ∑ t : Fin (i : ℕ), c (Fin.castLE i.castSucc.isLt.le t) +
            c i.castSucc := by
          rw [hq]; simp only [Fin.val_castSucc]; omega
        omega
      have he : (e δ q : TLCat.of δ (bundleSize c) ⟶ TLCat.of δ (bundleSize c)) =
          tensorHom δ (e δ (⟨q, hq'⟩ : Fin (bundleSize (fun j => c j.castSucc) - 1)) :
              TLCat.of δ (bundleSize fun j => c j.castSucc) ⟶
                TLCat.of δ (bundleSize fun j => c j.castSucc))
            (𝟙 (TLCat.of δ (c (Fin.last n)))) := by
        rw [← diagram_id]
        simp only [e, tensorHom_diagram, PlanarMatching.capCup_tensor_id]
        rfl
      rw [he]
      exact (tensorHom_comp _ _ _ _).trans ((congrArg (fun f => tensorHom δ f _)
        (bundleIdem_comp_e hu (fun j => c j.castSucc) (fun j => hc j.castSucc) i l hl ⟨q, hq'⟩
          hq)).trans (zero_tensorHom _))

end Canon.TL

namespace Canon.BHMVPlanar

variable {K : Type*} [Field K] {δ : K} {k n N : ℕ} {c : Fin n → ℕ}
  (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
  (hc : ∀ i, c i ≤ k)
include hu hc

/-- **Turns inside a bundle of legs kill.**  A morphism into a row fixed by the idempotent of its
legs is killed by a generator between neighbouring legs of one banded point. -/
theorem comp_e_eq_zero_of_legs {p : TLCat.of δ N ⟶ TLCat.of δ N}
    {f : TLCat.of δ 0 ⟶ TLCat.of δ (N + bundleSize c)}
    (hf : f ≫ TL.tensorHom δ p (TL.bundleIdem δ c) = f) {i : Fin n} {r r' : Fin (c i)}
    (hr : (r : ℕ) + 1 = r') (q : Fin (N + bundleSize c - 1))
    (hq : (q : ℕ) = N + legPlace c i r') :
    f ≫ (TL.e δ q : TLCat.of δ (N + bundleSize c) ⟶ TLCat.of δ (N + bundleSize c)) = 0 := by
  have hr' := r'.isLt
  have hpos : (legPlace c i r' : ℕ) < bundleSize c - 1 := by
    have := q.isLt
    omega
  have he : (TL.e δ q : TLCat.of δ (N + bundleSize c) ⟶ TLCat.of δ (N + bundleSize c)) =
      TL.tensorHom δ (𝟙 (TLCat.of δ N)) (TL.e δ (⟨legPlace c i r', hpos⟩ :
        Fin (bundleSize c - 1)) : TLCat.of δ (bundleSize c) ⟶ TLCat.of δ (bundleSize c)) := by
    rw [← TL.diagram_id]
    simp only [TL.e, TL.tensorHom_diagram, PlanarMatching.id_tensor_capCup]
    exact congrArg (fun i => TL.diagram δ (PlanarMatching.capCup i)) (Fin.ext hq)
  rw [← hf, Category.assoc, he, TL.tensorHom_comp, Category.comp_id,
    TL.bundleIdem_comp_e hu c hc i r'.rev (by rw [Fin.val_rev]; omega) _
      (by simp [legPlace, finSigmaFinEquiv_apply]), TL.tensorHom_zero, Limits.comp_zero]

/-- So is it by a cap there. -/
theorem comp_capAt_eq_zero_of_legs (hδ : δ ≠ 0) {p : TLCat.of δ N ⟶ TLCat.of δ N}
    {f : TLCat.of δ 0 ⟶ TLCat.of δ (N + bundleSize c)}
    (hf : f ≫ TL.tensorHom δ p (TL.bundleIdem δ c) = f) {i : Fin n} {r r' : Fin (c i)}
    (hr : (r : ℕ) + 1 = r') {M : ℕ} (hM : N + bundleSize c = M + 2) (q : Fin (M + 1))
    (hq : (q : ℕ) = N + legPlace c i r') :
    (f ≫ eqToHom (congrArg (TLCat.of δ) hM)) ≫ TL.diagram δ (PlanarMatching.capAt q) = 0 := by
  have hlt : (q : ℕ) < N + bundleSize c - 1 := by clear hq; have := q.isLt; omega
  have h := comp_e_eq_zero_of_legs hu hc hf hr ⟨q, hlt⟩ hq
  suffices H : ∀ (M' : ℕ) (g : TLCat.of δ 0 ⟶ TLCat.of δ M') (hq' : (q : ℕ) < M' - 1)
      (e : M' = M + 2), g ≫ (TL.e δ ⟨q, hq'⟩ : TLCat.of δ M' ⟶ TLCat.of δ M') = 0 →
      (g ≫ eqToHom (congrArg (TLCat.of δ) e)) ≫ TL.diagram δ (PlanarMatching.capAt q) = 0 from
    H _ f hlt hM h
  rintro M' f hlt' rfl h
  rw [eqToHom_refl, Category.comp_id]
  have h2 := congrArg (fun g => g ≫ TL.diagram δ (PlanarMatching.capAt q)) h
  rw [show (TL.e δ (⟨q, _⟩ : Fin (M + 2 - 1)) : TLCat.of δ (M + 2) ⟶ TLCat.of δ (M + 2)) =
      TL.e δ (n := M + 2) q from rfl, ← TL.capAt_cupAt] at h2
  simp only [Category.assoc, TL.cupAt_capAt_self, Linear.comp_smul, Category.comp_id,
    Limits.zero_comp, smul_eq_zero, hδ, false_or] at h2
  exact h2

end Canon.BHMVPlanar

end
