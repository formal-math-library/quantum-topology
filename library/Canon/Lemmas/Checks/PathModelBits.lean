import Canon.Lemmas.JonesRep.PathModel

/-!
# Walks of the path model as bit strings

Aharonov, Jones and Landau encode a path on the line graph with `r - 1` sites by the bits of its
steps: a path of `n` steps that starts at the leftmost site is a string of `n` bits, `0` for a step
to the left and `1` for a step to the right, that keeps the path inside the graph.  The library
records a path by the sites that it visits.  The two forms are in bijection, and corresponding paths
are at the same site after each step.

* `Checks.PathModelBits.exists_equiv_path`: the bijection.
-/

namespace Checks.PathModelBits

open JonesRep

variable {r n ℓ : ℕ}

/-- The site reached from the leftmost site, the site `1`, after the first `j` of the steps that the
bits give: `false` is a step to the left, `true` a step to the right. -/
def site (b : Fin n → Bool) (j : ℕ) : ℤ :=
  1 + ∑ i ∈ Finset.univ.filter fun i : Fin n => i.1 < j, if b i then 1 else -1

/-- The string describes a path inside the line graph with the sites `1, …, r - 1` that ends at the
site `ℓ`. -/
def IsBitPath (r ℓ : ℕ) (b : Fin n → Bool) : Prop :=
  (∀ j ≤ n, 1 ≤ site b j ∧ site b j ≤ r - 1) ∧ site b n = ℓ

/-- No step leaves the leftmost site. -/
theorem site_zero (b : Fin n → Bool) : site b 0 = 1 := by
  simp [site]

/-- Each bit moves the path by one site. -/
theorem site_succ (b : Fin n → Bool) {j : ℕ} (hj : j < n) :
    site b (j + 1) = site b j + if b ⟨j, hj⟩ then 1 else -1 := by
  have h : (Finset.univ.filter fun i : Fin n => i.1 < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin n => i.1 < j) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [site, site, h, Finset.sum_insert (by simp)]
  ring

/-- The bits of the steps of a walk. -/
def bits (p : Path r n ℓ) (i : Fin n) : Bool :=
  decide (p.1 i.castSucc < p.1 i.succ)

/-- The bits of a walk lead to the sites that it visits. -/
theorem site_bits (p : Path r n ℓ) {j : ℕ} (hj : j < n + 1) :
    site (bits p) j = (p.1 ⟨j, hj⟩ : ℕ) := by
  induction j with
  | zero => rw [site_zero, show (⟨0, hj⟩ : Fin (n + 1)) = 0 from rfl, p.2.1, Nat.cast_one]
  | succ j ih =>
    have hj' : j < n := by omega
    rw [site_succ _ hj', ih (by omega)]
    have hs := p.step hj'
    have hb : bits p ⟨j, hj'⟩ = decide ((p.1 ⟨j, by omega⟩ : ℕ) < p.1 ⟨j + 1, hj⟩) := rfl
    rw [hb]
    rcases hs with h | h
    · rw [decide_eq_true (by omega), if_pos rfl]
      omega
    · rw [decide_eq_false (by omega), if_neg Bool.false_ne_true]
      omega

/-- The bits of a walk describe a path inside the graph. -/
theorem isBitPath_bits (p : Path r n ℓ) : IsBitPath r ℓ (bits p) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [site_bits p (Nat.lt_succ_of_le hj)]
    have h1 := p.val_ne_zero ⟨j, Nat.lt_succ_of_le hj⟩
    have h2 := p.val_lt ⟨j, Nat.lt_succ_of_le hj⟩
    omega
  · rw [site_bits p (Nat.lt_succ_self n)]
    exact_mod_cast p.2.2.1

/-- **The two forms of a path agree.**  The walks of `n` steps from `1` to `ℓ` correspond to the
strings of `n` bits that describe a path from the leftmost site to the site `ℓ` inside the line
graph with `r - 1` sites, and after `j` steps corresponding paths are at the same site. -/
theorem exists_equiv_path (r n ℓ : ℕ) :
    ∃ e : Path r n ℓ ≃ {b : Fin n → Bool // IsBitPath r ℓ b},
      ∀ p, ∀ j ≤ n, site (e p).1 j = p.vertex j := by
  have hv : ∀ (p : Path r n ℓ), ∀ j ≤ n, site (bits p) j = p.vertex j := fun p j hj => by
    rw [p.vertex_eq (Nat.lt_succ_of_le hj), site_bits p (Nat.lt_succ_of_le hj)]
  refine ⟨Equiv.ofBijective (fun p => ⟨bits p, isBitPath_bits p⟩)
    ⟨fun p q h => ?_, fun b => ?_⟩, hv⟩
  · have h' : bits p = bits q := congrArg Subtype.val h
    refine Subtype.ext (funext fun j => Fin.ext ?_)
    have := site_bits p j.2
    rw [h', site_bits q j.2] at this
    exact_mod_cast this.symm
  · obtain ⟨b, hb, hl⟩ := b
    have hlt : ∀ j : Fin (n + 1), (site b j).toNat < r := fun j => by
      have := hb j (Nat.le_of_lt_succ j.2)
      omega
    have hcast : ∀ j : Fin (n + 1), ((site b j).toNat : ℤ) = site b j := fun j =>
      Int.toNat_of_nonneg (by have := hb j (Nat.le_of_lt_succ j.2); omega)
    let p : Path r n ℓ := ⟨fun j => ⟨(site b j).toNat, hlt j⟩, by
      refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
      · simp [site_zero]
      · simp [hl]
      · have := hb j (Nat.le_of_lt_succ j.2)
        have := hcast j
        simp only
        omega
      · have h1 := hcast j.castSucc
        have h2 := hcast j.succ
        have h3 := site_succ b j.2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢
        split_ifs at h3 <;> omega⟩
    refine ⟨p, Subtype.ext (funext fun i => ?_)⟩
    have h1 := hcast i.castSucc
    have h2 := hcast i.succ
    have h3 := site_succ b i.2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    change decide ((site b i).toNat < (site b (i + 1)).toNat) = b i
    split_ifs at h3 with h
    · rw [h]
      exact decide_eq_true (by omega)
    · rw [Bool.not_eq_true] at h
      rw [h]
      exact decide_eq_false (by omega)

end Checks.PathModelBits
