/-
Scalar cocycles of the braid group on the colourings of the strands.
-/
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Coxeter.SymmetricGroup

/-!
# Scalar cocycles of the braid group on colourings

The braid group on `n` strands permutes the colourings `s : Fin n → G` of the strands through the
permutation of a braid.  A cocycle for this action with values in a commutative monoid assigns a
scalar `c b s` to a braid and a colouring, with
`c (b * b') s = c b' s * c b (s ∘ (toPerm n b')⁻¹)`.

If such a cocycle is `1` on every generator at a colouring that gives equal colours to the two
strands of the crossing, and the values of every generator at the two colourings exchanged by it
are inverse to each other, then the cocycle only depends on the permutation of the braid, and it
is `1` at every braid and every colouring that the braid fixes.

## Main results

* `Braid.colourCocycle_eq_one`: the vanishing of such a cocycle on stabilisers.
-/

namespace Braid

open BraidGroup

variable {n : ℕ} {G M : Type*} [CommMonoid M]

/-- A map `c` on braids and colourings that satisfies the cocycle rule gives an action of the
braid group on colourings with a scalar. -/
private theorem exists_cocycleHom (c : BraidGroup n → (Fin n → G) → M) (h1 : ∀ s, c 1 s = 1)
    (hmul : ∀ b b' s, c (b * b') s = c b' s * c b (s ∘ ⇑(toPerm n b')⁻¹)) :
    ∃ T : BraidGroup n →* Equiv.Perm ((Fin n → G) × M),
      ∀ b s z, T b (s, z) = (s ∘ ⇑(toPerm n b)⁻¹, z * c b s) := by
  let F : BraidGroup n → (Fin n → G) × M → (Fin n → G) × M := fun b x =>
    (x.1 ∘ ⇑(toPerm n b)⁻¹, x.2 * c b x.1)
  have F1 : ∀ x, F 1 x = x := fun x => by
    simp only [F, map_one, inv_one, Equiv.Perm.coe_one, Function.comp_id, h1, mul_one]
  have Fmul : ∀ b b' x, F (b * b') x = F b (F b' x) := fun b b' x => by
    simp only [F, hmul, map_mul, mul_inv_rev, mul_assoc]
    rfl
  refine ⟨{ toFun := fun b => ⟨F b, F b⁻¹,
              fun x => by rw [← Fmul, inv_mul_cancel, F1],
              fun x => by rw [← Fmul, mul_inv_cancel, F1]⟩
            map_one' := Equiv.ext F1
            map_mul' := fun b b' => Equiv.ext (Fmul b b') }, fun b s z => rfl⟩

/-- The action on colourings with a scalar factors through the permutation of a braid when every
generator acts as an involution. -/
private theorem eq_of_toPerm_eq {H : Type*} [Group H] (T : BraidGroup n →* H)
    (hT : ∀ i, T (σ i) * T (σ i) = 1) {b b' : BraidGroup n}
    (h : toPerm n b = toPerm n b') : T b = T b' := by
  rcases n with _ | m
  · have hT1 : T = 1 := BraidGroup.hom_ext fun i => i.elim0
    rw [hT1, MonoidHom.one_apply, MonoidHom.one_apply]
  obtain ⟨ψ, hψ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations
    (fun i : Fin m => T (σ (n := m + 1) i)) (fun i => hT i)
    (fun i j hij => by
      rw [← map_mul, ← map_mul, σ_comm (n := m + 1) (i := i) (j := j) hij])
    (fun i j hij => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, σ_braid (n := m + 1) (i := i) (j := j) hij])
  have hfac : T = ψ.comp (toPerm (m + 1)) := BraidGroup.hom_ext fun i => by
    rw [MonoidHom.comp_apply, toPerm_σ_eq_swap]
    exact (hψ i).symm
  rw [hfac, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

/-- **A cocycle on colourings that is trivial at the crossings of equal colours and inverse at
exchanged colourings is trivial on stabilisers.** -/
theorem colourCocycle_eq_one (c : BraidGroup n → (Fin n → G) → M) (h1 : ∀ s, c 1 s = 1)
    (hmul : ∀ b b' s, c (b * b') s = c b' s * c b (s ∘ ⇑(toPerm n b')⁻¹))
    (hdiag : ∀ (i : Fin (n - 1)) (s : Fin n → G),
      s ⟨i.val, by omega⟩ = s ⟨i.val + 1, by omega⟩ → c (σ i) s = 1)
    (hinv : ∀ (i : Fin (n - 1)) (s : Fin n → G), c (σ i) s * c (σ i) (s ∘ ⇑(adjSwap n i)) = 1)
    (b : BraidGroup n) (s : Fin n → G) (hs : ∀ a, s (toPerm n b a) = s a) : c b s = 1 := by
  classical
  obtain ⟨T, hT⟩ := exists_cocycleHom c h1 hmul
  have hsq : ∀ i, T (σ i) * T (σ i) = 1 := fun i => by
    refine Equiv.ext fun x => ?_
    obtain ⟨t, z⟩ := x
    rw [Equiv.Perm.mul_apply, hT, hT, Equiv.Perm.one_apply, toPerm_σ]
    refine Prod.ext (funext fun a => ?_) ?_
    · simp [adjSwap]
    · simp only [mul_assoc, adjSwap, Equiv.swap_inv]
      rw [show c (σ i) t * c (σ i) (t ∘ ⇑(Equiv.swap _ _)) = 1 from hinv i t, mul_one]
  suffices key : ∀ (p : Finset (Fin n)) (b : BraidGroup n),
      Finset.univ.filter (fun a => toPerm n b a ≠ a) = p →
      (∀ a, s (toPerm n b a) = s a) → ∀ z, T b (s, z) = (s, z) by
    have h := key _ b rfl hs 1
    rw [hT, one_mul] at h
    exact congrArg Prod.snd h
  intro p
  induction p using Finset.strongInduction with
  | H p ih =>
    intro b hp hb z
    by_cases hne : ∃ a, toPerm n b a ≠ a
    swap
    · have hb1 : toPerm n b = toPerm n 1 := by
        rw [map_one]
        exact Equiv.ext fun a => not_not.1 fun h => hne ⟨a, h⟩
      rw [eq_of_toPerm_eq T hsq hb1, map_one]
      rfl
    obtain ⟨a, ha⟩ := hne
    have hn : 1 < n := by
      by_contra hlt
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact ha (Subsingleton.elim _ _)
    set a' := toPerm n b a with ha'
    let i : Fin (n - 1) := ⟨0, by omega⟩
    let p₀ : Fin n := ⟨0, by omega⟩
    let p₁ : Fin n := ⟨0 + 1, by omega⟩
    let π : Equiv.Perm (Fin n) := Equiv.swap (Equiv.swap p₀ a p₁) a' * Equiv.swap p₀ a
    have hp01 : p₀ ≠ p₁ := fun h => by simp [p₀, p₁] at h
    have hπ0 : π p₀ = a := by
      simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (Ne.symm ha)
      exact hp01 ((Equiv.swap p₀ a).injective ((Equiv.swap_apply_left p₀ a).trans h))
    have hπ1 : π p₁ = a' := by
      simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    obtain ⟨g, hg⟩ := toPerm_surjective n π
    set b₀ := g * σ i * g⁻¹ with hb₀
    have hperm : toPerm n b₀ = Equiv.swap a a' := by
      rw [hb₀, map_mul, map_mul, map_inv, hg, toPerm_σ, adjSwap]
      rw [← hπ0, ← hπ1, Equiv.swap_apply_apply]
    have hsa : s a' = s a := hb a
    have hfix : T b₀ (s, z) = (s, z) := by
      obtain ⟨u, hu⟩ : ∃ u, T g⁻¹ (s, z) = u := ⟨_, rfl⟩
      have hu1 : u.1 = s ∘ ⇑π := by
        rw [← hu, hT, map_inv, inv_inv, hg]
      have hσ : T (σ i) u = u := by
        obtain ⟨t, y⟩ := u
        simp only at hu1
        subst hu1
        have heq : (s ∘ ⇑π) p₀ = (s ∘ ⇑π) p₁ := by
          simp only [Function.comp_apply, hπ0, hπ1, hsa]
        rw [hT, hdiag i (s ∘ ⇑π) heq, mul_one, toPerm_σ, adjSwap, Equiv.swap_inv]
        refine Prod.ext (funext fun x => ?_) rfl
        change (s ∘ ⇑π) (Equiv.swap p₀ p₁ x) = (s ∘ ⇑π) x
        by_cases hx0 : x = p₀
        · subst hx0
          rw [Equiv.swap_apply_left]
          exact heq.symm
        by_cases hx1 : x = p₁
        · subst hx1
          rw [Equiv.swap_apply_right]
          exact heq
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      rw [hb₀, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hσ, ← hu,
        ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have hb' : ∀ x, s (toPerm n (b₀ * b) x) = s x := fun x => by
      rw [map_mul, Equiv.Perm.mul_apply, hperm]
      have hx := hb x
      rcases eq_or_ne (toPerm n b x) a with h | h
      · rw [h, Equiv.swap_apply_left, hsa, ← h, hx]
      rcases eq_or_ne (toPerm n b x) a' with h' | h'
      · rw [h', Equiv.swap_apply_right, ← hsa, ← h', hx]
      · rw [Equiv.swap_apply_of_ne_of_ne h h', hx]
    have hlt : Finset.univ.filter (fun x => toPerm n (b₀ * b) x ≠ x) ⊂ p := by
      subst hp
      refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, Equiv.Perm.mul_apply,
          hperm] at hx ⊢
        intro hbx
        rw [hbx] at hx
        rcases eq_or_ne x a with h | h
        · subst h; exact ha hbx
        rcases eq_or_ne x a' with h' | h'
        · subst h'; exact h ((toPerm n b).injective hbx)
        · exact hx (Equiv.swap_apply_of_ne_of_ne h h')
      · simpa using ha
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, map_mul,
          Equiv.Perm.mul_apply, hperm, ← ha', Equiv.swap_apply_right]
    have h := ih _ hlt (b₀ * b) rfl hb' z
    rw [map_mul, Equiv.Perm.mul_apply] at h
    exact (T b₀).injective (h.trans hfix.symm)

end Braid
