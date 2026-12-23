import Canon.Lemmas.ClassicalLanglands.DeRham.Coordinates
import Mathlib.Data.Fin.Tuple.Sort

/-!
# De Rham complexes of coregular frames are exact

Let `b` be a basis of commuting elements of a Lie–Rinehart ring and `N` a module with a flat
connection in which each covariant derivative maps the joint kernel of the earlier ones onto
itself. Then every closed form of positive degree is exact.

## Main results

* `ClassicalLanglands.DeRhamForm.exists_diff_eq_of_coregular`
-/

universe u v w

noncomputable section

open Set.powersetCard

namespace ClassicalLanglands.DeRhamForm

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] {n : ℕ} (b : Module.Basis (Fin n) A L)

/-- Each covariant derivative maps the joint kernel of the earlier ones onto itself. -/
def IsCoregular : Prop :=
  ∀ (l : Fin n) (x : N), (∀ i < l, ⁅b i, x⁆ = 0) →
    ∃ y, (∀ i < l, ⁅b i, y⁆ = 0) ∧ ⁅b l, y⁆ = x

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
/-- A property of values that holds on increasing tuples and is stable under signs holds on all
tuples of the basis. -/
theorem apply_comp_mem {p : ℕ} (θ : L [⋀^Fin p]→ₗ[A] N) (S : AddSubgroup N) (t : Fin p → Fin n)
    (h : ∀ σ : Equiv.Perm (Fin p), StrictMono (t ∘ σ) → θ (b ∘ t ∘ σ) ∈ S) :
    θ (b ∘ t) ∈ S := by
  by_cases ht : Function.Injective t
  · have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have e := θ.map_perm (b ∘ t ∘ Tuple.sort t) (Tuple.sort t).symm
    rw [show (b ∘ t ∘ Tuple.sort t) ∘ (Tuple.sort t).symm = b ∘ t from
      funext fun i => by simp] at e
    rw [e, Units.smul_def]
    exact S.zsmul_mem (h _ hs) _
  · rw [θ.map_eq_zero_of_not_injective _ fun h' => ht fun i j hij => h' (by simp [hij])]
    exact S.zero_mem

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
/-- An increasing tuple is the enumeration of its range. -/
theorem exists_ofFinEmbEquiv_symm {p : ℕ} {t : Fin p → Fin n} (ht : StrictMono t) :
    ∃ s : Set.powersetCard (Fin n) p, ⇑(ofFinEmbEquiv.symm s) = t :=
  ⟨ofFinEmbEquiv (OrderEmbedding.ofStrictMono t ht), by simp⟩

variable (hb : ∀ i j, ⁅b i, b j⁆ = 0)

omit [LieRingModule L A] [LieRinehartRing A L] [Module A N] [IsFlatConnection A L N] in
include hb in
/-- Covariant derivatives along commuting basis vectors commute. -/
theorem lie_basis_comm (i j : Fin n) (x : N) : ⁅b i, ⁅b j, x⁆⁆ = ⁅b j, ⁅b i, x⁆⁆ := by
  rw [← sub_eq_zero, ← lie_lie, hb, zero_lie]

include hb in
/-- If the values of a closed form vanish on the tuples meeting the first `l` indices and are killed
by the first `l` derivatives, then it is exact. -/
theorem exists_diff_eq_of_vanishing (hN : IsCoregular b (N := N)) {p : ℕ} :
    ∀ (k l : ℕ), k + l = n → ∀ θ : L [⋀^Fin (p + 1)]→ₗ[A] N, diff (p + 1) θ = 0 →
      (∀ t : Fin (p + 1) → Fin n, (∃ j, (t j).val < l) → θ (b ∘ t) = 0) →
      (∀ i : Fin n, i.val < l → ∀ t : Fin (p + 1) → Fin n, ⁅b i, θ (b ∘ t)⁆ = 0) →
      ∃ η, diff p η = θ
  | 0, l, hl, θ, _, h₀, _ => by
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine ((formCoords b (p + 1)).injective (funext fun s => ?_)).symm
    rw [map_zero, Pi.zero_apply, formCoords_apply]
    exact h₀ _ ⟨0, by omega⟩
  | k + 1, l, hl, θ, hθ, h₀, hk => by
    classical
    let a : Fin n := ⟨l, by omega⟩
    choose g hg₁ hg₂ using fun s : Set.powersetCard (Fin n) p =>
      hN a (θ (b ∘ Fin.cons a ⇑(ofFinEmbEquiv.symm s))) fun i hi => hk i hi _
    let η : L [⋀^Fin p]→ₗ[A] N :=
      (formCoords b p).symm fun s => if ∀ j, a < ofFinEmbEquiv.symm s j then g s else 0
    have hη : ∀ s, η (b ∘ ⇑(ofFinEmbEquiv.symm s)) =
        if ∀ j, a < ofFinEmbEquiv.symm s j then g s else 0 := fun s => by
      rw [← formCoords_apply]
      exact congrFun ((formCoords b p).apply_symm_apply _) s
    -- The values of `η` vanish on tuples meeting `[0, a]` and are killed by the earlier derivatives.
    have hη₀ : ∀ t : Fin p → Fin n, (∃ j, t j ≤ a) → η (b ∘ t) = 0 := fun t ⟨j, hj⟩ => by
      refine AddSubgroup.mem_bot.1 (apply_comp_mem b η ⊥ t fun σ hσ => ?_)
      obtain ⟨s, hs⟩ := exists_ofFinEmbEquiv_symm hσ
      rw [← hs, hη, if_neg fun h => (h (σ.symm j)).not_ge (by simpa [hs] using hj)]
      exact AddSubgroup.zero_mem _
    have hη₁ : ∀ i < a, ∀ t : Fin p → Fin n, ⁅b i, η (b ∘ t)⁆ = 0 := fun i hi t => by
      let f : N →+ N := AddMonoidHom.mk' (fun x => ⁅b i, x⁆) (lie_add _)
      refine f.mem_ker.1 (apply_comp_mem b η f.ker t fun σ hσ => ?_)
      obtain ⟨s, hs⟩ := exists_ofFinEmbEquiv_symm hσ
      rw [← hs, hη, AddMonoidHom.mem_ker]
      split_ifs
      · exact hg₁ s i hi
      · exact map_zero f
    -- The differential of `η` agrees with `θ` on tuples meeting `[0, a]`.
    have hd : ∀ t : Fin (p + 1) → Fin n, (∃ j, t j ≤ a) → θ (b ∘ t) = diff p η (b ∘ t) := by
      intro t ⟨j, hj⟩
      rw [← sub_eq_zero, ← AlternatingMap.sub_apply]
      refine AddSubgroup.mem_bot.1 (apply_comp_mem b (θ - diff p η) ⊥ t fun σ hσ => ?_)
      rw [AddSubgroup.mem_bot, AlternatingMap.sub_apply, sub_eq_zero,
        diff_apply_comp b hb, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
      set u := t ∘ σ
      have hu : u 0 ≤ a := le_trans (hσ.monotone (Fin.zero_le (σ.symm j))) (by simpa [u] using hj)
      rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
      · rcases hu.lt_or_eq with hlt | heq
        · rw [hη₁ _ hlt, h₀ u ⟨0, hlt⟩]
        · obtain ⟨s, hs⟩ := exists_ofFinEmbEquiv_symm (hσ.comp (Fin.strictMono_succAbove 0))
          have hlt : ∀ i, a < ofFinEmbEquiv.symm s i := fun i => by
            rw [hs, ← heq]
            exact hσ (by simp)
          rw [← hs, hη, if_pos hlt, heq, hg₂]
          congr 2
          rw [hs, Fin.succAbove_zero, ← heq]
          exact (Fin.cons_self_tail u).symm
      · have : NeZero p := NeZero.of_pos i.pos
        rw [hη₀ _ ⟨0, le_of_eq_of_le ?_ hu⟩, lie_zero, smul_zero]
        simp [u]
    obtain ⟨ζ, hζ⟩ := exists_diff_eq_of_vanishing hN k (l + 1) (by omega) (θ - diff p η)
      (by rw [map_sub, hθ, diff_diff, sub_zero])
      (fun t ⟨j, hj⟩ => by
        rw [AlternatingMap.sub_apply, hd t ⟨j, Nat.lt_succ_iff.1 hj⟩, sub_self])
      fun i hi t => by
        have hlow : ∀ i < a, ⁅b i, (θ - diff p η) (b ∘ t)⁆ = 0 := fun i hi => by
          let f : N →+ N := AddMonoidHom.mk' (fun x => ⁅b i, x⁆) (lie_add _)
          change f _ = 0
          rw [AlternatingMap.sub_apply, map_sub, show f (θ (b ∘ t)) = 0 from hk i hi t, zero_sub,
            neg_eq_zero, diff_apply_comp b hb, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_zsmul]
          change _ • ⁅b i, ⁅b (t j), _⁆⁆ = 0
          rw [lie_basis_comm b hb, hη₁ i hi, lie_zero, smul_zero]
        rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with hlt | heq
        · exact hlow i hlt
        · -- Closedness on the tuple with `a` put in front.
          have e := congrArg (fun ω : L [⋀^Fin (p + 1 + 1)]→ₗ[A] N => ω (b ∘ Fin.cons i t))
            (show diff (p + 1) (θ - diff p η) = 0 by rw [map_sub, hθ, diff_diff, sub_zero])
          simp only [diff_apply_comp b hb, AlternatingMap.zero_apply] at e
          rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_] at e
          · simpa [Fin.succAbove_zero] using e
          · have h : ∃ q, (Fin.cons i t ∘ j.succ.succAbove : Fin (p + 1) → Fin n) q ≤ a :=
              ⟨0, by simp [Fin.le_def, heq, a]⟩
            rw [AlternatingMap.sub_apply, hd _ h, sub_self, lie_zero, smul_zero]
    exact ⟨η + ζ, by rw [map_add, hζ, add_sub_cancel]⟩

include hb in
/-- In a coregular frame every closed form of positive degree is exact. -/
theorem exists_diff_eq_of_coregular (hN : IsCoregular b (N := N)) {p : ℕ}
    (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (hθ : diff (p + 1) θ = 0) : ∃ η, diff p η = θ :=
  exists_diff_eq_of_vanishing b hb hN n 0 (add_zero n) θ hθ
    (fun _ ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)) fun _ h => absurd h (Nat.not_lt_zero _)

end ClassicalLanglands.DeRhamForm

end
