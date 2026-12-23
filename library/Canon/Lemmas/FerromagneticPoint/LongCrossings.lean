/-
Long paths on which the truth and a sample of its posterior agree.
-/
import Canon.Lemmas.FerromagneticPoint.RareWalls
import Canon.Lemmas.FerromagneticPoint.TellRate

/-!
# Long crossings

All bonds of a torus are seen through the noise.  If one rectangle twice as long as high tells its
left side from its right side well enough, then the truth and a sample of its posterior agree up to
a sign along a path through every long rectangle, but for a small probability.

## Main results

* `AdditionalLemmas.RandomBond.pairProb_symmetry`: symmetries of the network.
* `AdditionalLemmas.RandomBond.exists_pairProb_row_le`,
  `AdditionalLemmas.RandomBond.exists_pairProb_column_le`: paths through long rectangles.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond
open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

/-- The truth and the sample have the same law after a symmetry of the network. -/
theorem pairProb_symmetry {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → V × V} {p : E → ℝ} (φ : V ≃ V) (ψ : E ≃ E)
    (hends : ∀ e, ends (ψ e) = Prod.map φ φ (ends e)) (hp : ∀ e, p (ψ e) = p e)
    (r : (V → ZMod 2) → (V → ZMod 2) → Prop) :
    pairProb (noise p) (cut ends) (fun x s => r (x ∘ φ) (s ∘ φ)) =
      pairProb (noise p) (cut ends) r := by
  have key : ∀ (c : E → ZMod 2) (x : V → ZMod 2),
      noise p (c + cut ends x) = noise p (c ∘ ψ + cut ends (x ∘ φ)) := fun c x =>
    (Fintype.prod_equiv ψ _ _ fun e => by
      rw [hp]
      exact congrArg (fun a : ZMod 2 => if a = 0 then 1 - p e else p e) (by
        simp only [Pi.add_apply, cut_apply, hends, Function.comp_apply, Prod.map_fst,
          Prod.map_snd])).symm
  refine congrArg (· / _) (Fintype.sum_equiv (ψ.symm.arrowCongr (Equiv.refl _)) _ _ fun c => ?_)
  refine congrArg₂ (· / ·) (Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun x =>
    Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun s => ?_)
    (Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun x => key c x)
  rw [key c x, key c s]
  rfl

/-- A symmetry of the network maps paths to paths. -/
theorem linked_map {V E : Type*} {ends : E → V × V} {W W' : Set V} {P P' : V → Prop} (φ : V → V)
    (ψ : E → E) (hends : ∀ e, ends (ψ e) = Prod.map φ φ (ends e)) (hW : Set.MapsTo φ W W')
    (hP : ∀ v, P v → P' (φ v)) {u v : V} (h : Linked ends W P u v) :
    Linked ends W' P' (φ u) (φ v) := by
  refine h.lift φ ?_
  rintro a b ⟨⟨ha, hb⟩, e, he, hab⟩
  refine ⟨⟨hP a ha, hP b hb⟩, ψ e, ?_, ?_⟩
  · rw [inside, Set.mem_ofPred_eq, hends]
    exact ⟨hW he.1, hW he.2⟩
  · rw [hends]
    exact hab.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl

variable {q : ℝ} {b : ℕ}

/-- **Long crossings.** If the bonds in one rectangle twice as long as high tell its left side from
its right side well enough, then the truth and a sample of its posterior, given all bonds of the
torus, agree up to a sign along a path through a long rectangle with a probability close to one. -/
theorem exists_pairProb_row_le (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N, ∀ n ≥ N, ∀ (L : ℕ) [NeZero L] (x₁ x₂ y₁ y₂ : ℕ), x₁ < x₂ →
      x₂ ≤ x₁ + 16 * n → y₁ + n ≤ y₂ → 2 * n + 2 ≤ L → x₂ + 2 ≤ L → y₂ + 2 ≤ L →
      pairProb (noise fun _ => q) (cut (edgeFaces L)) (fun x s => ¬∃ a, ∃ u ∈ box L x₁ x₁ y₁ y₂,
        ∃ v ∈ box L x₂ x₂ y₁ y₂, Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂)
          (fun w => (x + s) w = a) u v) ≤ δ := by
  obtain ⟨K, hK, hK'⟩ : ∃ K > 0, 256 / K ≤ δ / 2 := ⟨512 / δ, by positivity, by
    rw [div_div_eq_mul_div]; linarith⟩
  obtain ⟨N, hN⟩ := exists_rectTells_sq hq hb h (δ := δ / (2 * (1 + K))) (by positivity)
  refine ⟨N + 1, fun n hn L _ x₁ x₂ y₁ y₂ hx hx' hy hL hx₂ hy₂ => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 := ((hN n (by omega) L (x₂ - x₁) (by omega) (by omega) hL).higher
    (b' := y₂ - y₁) (by omega)).row (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (by omega)
    (by omega) (by omega) (by omega)
  refine (pairProb_not_linked_le hq hx (by omega) hx₂ hy₂ h1
    (M := K * n ^ 2) (by positivity)).trans ?_
  have h2 : ((x₂ : ℝ) - x₁) ^ 2 / (K * n ^ 2) ≤ 256 / K := by
    have h3 : (x₂ : ℝ) - x₁ ≤ 16 * n := by
      rw [sub_le_iff_le_add']
      exact_mod_cast hx'
    have h4 : (0 : ℝ) ≤ x₂ - x₁ := sub_nonneg.2 (by exact_mod_cast hx.le)
    rw [div_le_div_iff₀ (by positivity) hK]
    nlinarith [mul_le_mul h3 h3 h4 (by positivity)]
  have h3 : (1 + K * n ^ 2) * (δ / (2 * (1 + K)) / n ^ 2) ≤ δ / 2 := by
    have h4 : (1 : ℝ) + K * n ^ 2 ≤ (1 + K) * n ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
    field_simp
  linarith

/-- **Long crossings** of a rectangle that stands upright. -/
theorem exists_pairProb_column_le (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N, ∀ n ≥ N, ∀ (L : ℕ) [NeZero L] (x₁ x₂ y₁ y₂ : ℕ), y₁ < y₂ →
      y₂ ≤ y₁ + 16 * n → x₁ + n ≤ x₂ → 2 * n + 2 ≤ L → x₂ + 2 ≤ L → y₂ + 2 ≤ L →
      pairProb (noise fun _ => q) (cut (edgeFaces L)) (fun x s => ¬∃ a, ∃ u ∈ box L x₁ x₂ y₁ y₁,
        ∃ v ∈ box L x₁ x₂ y₂ y₂, Linked (edgeFaces L) (box L x₁ x₂ y₁ y₂)
          (fun w => (x + s) w = a) u v) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_pairProb_row_le hq hb h hδ
  refine ⟨N, fun n hn L _ x₁ x₂ y₁ y₂ hy hy' hx hL hx₂ hy₂ => ?_⟩
  have key := hN n hn L y₁ y₂ x₁ x₂ hy hy' hx hL hy₂ hx₂
  have hswap : ∀ e, edgeFaces L (swapBonds L e) = Prod.map Prod.swap Prod.swap (edgeFaces L e) :=
    fun ⟨x, y, i⟩ => by fin_cases i <;> rfl
  have hbox : ∀ c d c' d', Set.MapsTo Prod.swap (box L c d c' d') (box L c' d' c d) :=
    fun _ _ _ _ _ hv => hv.symm
  rw [← pairProb_symmetry (Equiv.prodComm _ _) (swapBonds L) hswap fun _ => rfl] at key
  refine (pairMean_mono (fun c => (noise_pos (fun _ => hq) c).le) fun x s => ?_).trans key
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨a, u, hu, v, hv, h3⟩ := not_not.1 h2
    exact absurd ⟨a, u.swap, hbox _ _ _ _ hu, v.swap, hbox _ _ _ _ hv,
      linked_map Prod.swap (swapBonds L) hswap (hbox _ _ _ _) (fun _ h => h) h3⟩ h1
  · exact zero_le_one
  · exact le_rfl

end AdditionalLemmas.RandomBond
