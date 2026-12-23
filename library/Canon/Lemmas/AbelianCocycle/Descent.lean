/-
Trivial abelian 3-cocycles on the integers and on cyclic groups.
-/
import Canon.Lemmas.AbelianCocycle.Gauge
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.Archimedean

/-!
# Abelian 3-cocycles with trivial self-braidings on cyclic groups are coboundaries

* `exists_coboundary_int`: on the integers, by a recursion in the first argument.
* `exists_coboundary_of_surjective`: a trivialisation descends along a surjection when it
  vanishes on the kernel.
* `exists_coboundary_cyclic`: on every cyclic group, by descent from the integers.
-/

namespace groupCohomology

namespace AddAbelianCocycle

variable {X Y M : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup M]

/-- Every function on the integers has a sum function that vanishes at zero. -/
theorem exists_sum_int (g : ℤ → M) : ∃ F : ℤ → M, F 0 = 0 ∧ ∀ n, F (n + 1) = F n + g n := by
  refine ⟨fun n => (∑ i ∈ Finset.range n.toNat, g i) -
    ∑ i ∈ Finset.range (-n).toNat, g (-(i + 1 : ℕ)), by simp, fun n => ?_⟩
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = m ∨ n = -(m + 1 : ℕ) := by
    rcases le_or_gt 0 n with h | h
    · exact ⟨n.toNat, Or.inl (by omega)⟩
    · exact ⟨(-n).toNat - 1, Or.inr (by omega)⟩
  · have h₁ : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have h₂ : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have h₃ : (-(m : ℤ)).toNat = 0 := by omega
    simp only [h₁, h₂, h₃, Int.toNat_natCast, Finset.range_zero, Finset.sum_empty,
      Finset.sum_range_succ, sub_zero]
  · have h₁ : (-((m + 1 : ℕ) : ℤ) + 1).toNat = 0 := by omega
    have h₂ : (-(-((m + 1 : ℕ) : ℤ) + 1)).toNat = m := by omega
    have h₃ : (-(-((m + 1 : ℕ) : ℤ))).toNat = m + 1 := by omega
    have h₄ : (-((m + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    simp only [h₁, h₂, h₃, h₄, Finset.range_zero, Finset.sum_empty, Finset.sum_range_succ]
    abel

/-- On the integers an abelian 3-cocycle with trivial self-braidings is the coboundary of a
2-cochain that vanishes at zero. -/
theorem exists_coboundary_int {ω : ℤ → ℤ → ℤ → M} {c : ℤ → ℤ → M} (h : Eqns ω c)
    (hn : Normalized ω) (hd : DiagZero c) :
    ∃ κ : ℤ → ℤ → M, (∀ y, κ 0 y = 0) ∧ (∀ x, κ x 0 = 0) ∧
      (∀ a b d, ω a b d = dAssoc κ a b d) ∧ ∀ a b, c a b = dBraid κ a b := by
  choose F hF₀ hF₁ using fun y => exists_sum_int fun n => -ω 1 n y
  let κ : ℤ → ℤ → M := fun x y => F y x
  have hl : ∀ y, κ 0 y = 0 := hF₀
  have hstep : ∀ x y, κ (x + 1) y = κ x y - ω 1 x y := fun x y => by
    simp [κ, hF₁, sub_eq_add_neg]
  have hr : ∀ x, κ x 0 = 0 := fun x => by
    induction x using Int.induction_on with
    | zero => exact hl 0
    | succ n ih => rw [hstep, ih, hn.lst, sub_zero]
    | pred n ih =>
      have h₁ := hstep (-(n : ℤ) - 1) 0
      rw [sub_add_cancel, ih, hn.lst, sub_zero] at h₁
      exact h₁.symm
  have hone : ∀ y, κ 1 y = 0 := fun y => by simpa [hl, hn.mid] using hstep 0 y
  have h' := h.sub κ
  have hn' := hn.sub hl hr
  have hd' := hd.sub κ
  have h1 : ∀ x y, ω 1 x y - dAssoc κ 1 x y = 0 := fun x y => by
    simp only [dAssoc, add_comm (1 : ℤ) x, hstep, hone]; abel
  have hω : ∀ a b d, ω a b d - dAssoc κ a b d = 0 := by
    intro a
    induction a using Int.induction_on with
    | zero => exact hn'.fst
    | succ n ih =>
      intro b d
      have h₁ := h'.pentagon 1 n b d
      simp only [h1, add_zero, ih] at h₁
      rwa [add_comm]
    | pred n ih =>
      intro b d
      have h₁ := h'.pentagon 1 (-(n : ℤ) - 1) b d
      simp only [h1, add_zero, zero_add] at h₁
      rw [add_sub_cancel, ih] at h₁
      exact h₁.symm
  have hc : ∀ a b, c a b - dBraid κ a b = 0 := by
    have hr' : ∀ a b d, c a (b + d) - dBraid κ a (b + d) =
        (c a b - dBraid κ a b) + (c a d - dBraid κ a d) := fun a b d => by
      have h₁ := h'.hexagon₁ a b d
      simp only [hω, add_zero, zero_add] at h₁
      rw [h₁, add_comm]
    have hl' : ∀ a b d, c (a + b) d - dBraid κ (a + b) d =
        (c a d - dBraid κ a d) + (c b d - dBraid κ b d) := fun a b d => by
      have h₁ := h'.hexagon₂ a b d
      simpa only [hω, add_zero, zero_add, neg_zero] using h₁
    intro a b
    let f : ℤ →+ M := AddMonoidHom.mk' (fun x => c 1 x - dBraid κ 1 x) (hr' 1)
    let g : ℤ →+ M := AddMonoidHom.mk' (fun x => c x b - dBraid κ x b) fun x y => hl' x y b
    have hf : f = 0 := AddMonoidHom.ext_int (hd' 1)
    have hg : g = 0 := AddMonoidHom.ext_int (DFunLike.congr_fun hf b)
    exact DFunLike.congr_fun hg a
  exact ⟨κ, hl, hr, fun a b d => sub_eq_zero.1 (hω a b d), fun a b => sub_eq_zero.1 (hc a b)⟩

/-- A 2-cocycle on the integers is the coboundary of a function. -/
theorem exists_primitive_int {κ : ℤ → ℤ → M} (hl : ∀ y, κ 0 y = 0)
    (h : ∀ a b d, dAssoc κ a b d = 0) :
    ∃ θ : ℤ → M, θ 0 = 0 ∧ ∀ x y, κ x y + (θ x + θ y - θ (x + y)) = 0 := by
  obtain ⟨θ, hθ₀, hθ⟩ := exists_sum_int (κ 1)
  have hθ₁ : θ 1 = κ 1 0 := by simpa [hθ₀] using hθ 0
  have h00 : ∀ x, κ x 0 = 0 := fun x => by simpa [dAssoc, hl] using h x 0 0
  have h₁ : ∀ y, κ 1 y + (θ 1 + θ y - θ (1 + y)) = 0 := fun y => by
    rw [add_comm (1 : ℤ) y, hθ, hθ₁, h00]; abel
  refine ⟨θ, hθ₀, fun x => ?_⟩
  induction x using Int.induction_on with
  | zero => intro y; simp [hl, hθ₀]
  | succ n ih =>
    intro y
    have h₂ := h 1 n y
    have h₃ := dAssoc_symmetric θ 1 (n : ℤ) y
    simp only [dAssoc] at h₂ h₃
    rw [add_comm (n : ℤ) 1]
    linear_combination (norm := abel) -h₂ - h₃ + ih y + h₁ (n + y) - h₁ (n : ℤ)
  | pred n ih =>
    intro y
    have h₂ := h 1 (-(n : ℤ) - 1) y
    have h₃ := dAssoc_symmetric θ 1 (-(n : ℤ) - 1) y
    simp only [dAssoc, add_sub_cancel] at h₂ h₃
    linear_combination (norm := abel_nf)
      h₂ + h₃ + ih y - h₁ (-(n : ℤ) - 1 + y) + h₁ (-(n : ℤ) - 1)

/-- A trivialisation descends along a surjection when it vanishes on the kernel. -/
theorem exists_coboundary_of_surjective {ω : Y → Y → Y → M} {c : Y → Y → M} (h : Eqns ω c)
    (hn : Normalized ω) (f : X →+ Y) (hf : Function.Surjective f) {κ : X → X → M}
    (hl : ∀ y, κ 0 y = 0) (hr : ∀ x, κ x 0 = 0)
    (hker : ∀ a b, f a = 0 → f b = 0 → κ a b = 0)
    (hω : ∀ a b d, ω (f a) (f b) (f d) = dAssoc κ a b d)
    (hc : ∀ a b, c (f a) (f b) = dBraid κ a b) :
    ∃ ν : Y → Y → M, (∀ y, ν 0 y = 0) ∧ (∀ x, ν x 0 = 0) ∧
      (∀ a b d, ω a b d = dAssoc ν a b d) ∧ ∀ a b, c a b = dBraid ν a b := by
  classical
  choose s₀ hs₀ using hf
  let s : Y → X := fun a => if a = 0 then 0 else s₀ a
  have hs : ∀ a, f (s a) = a := fun a => by
    by_cases ha : a = 0 <;> simp [s, ha, hs₀]
  have hs0 : s 0 = 0 := if_pos rfl
  let θ : X → M := fun x => κ (s (f x)) (x - s (f x))
  let μ : X → X → M := fun x y => κ x y + (θ x + θ y - θ (x + y))
  have hθs : ∀ a, θ (s a) = 0 := fun a => by simp [θ, hs, hr]
  have hθr : ∀ r, f r = 0 → θ r = 0 := fun r hr' => by simp [θ, hr', hs0, hl]
  have hω' : ∀ a b d, dAssoc μ a b d = ω (f a) (f b) (f d) := fun a b d => by
    rw [show μ = κ + fun x y => θ x + θ y - θ (x + y) from rfl, dAssoc_add, dAssoc_symmetric,
      add_zero, hω]
  have hc' : ∀ a b, dBraid μ a b = c (f a) (f b) := fun a b => by
    rw [show μ = κ + fun x y => θ x + θ y - θ (x + y) from rfl, dBraid_add, dBraid_symmetric,
      add_zero, hc]
  have hμs : ∀ a r, f r = 0 → μ (s a) r = 0 := fun a r hr' => by
    simp [μ, θ, hr', hs, hs0, hl, hr]
  have hμ0 : ∀ r r', f r = 0 → f r' = 0 → μ r r' = 0 := fun r r' h₁ h₂ => by
    simp [μ, hker r r' h₁ h₂, hθr r h₁, hθr r' h₂, hθr (r + r') (by simp [h₁, h₂])]
  have hμr : ∀ x r, f r = 0 → μ x r = 0 := fun x r hr' => by
    have hx : f (x - s (f x)) = 0 := by simp [hs]
    have h₁ := hω' (s (f x)) (x - s (f x)) r
    simp only [dAssoc, add_sub_cancel, hμ0 _ _ hx hr', hμs _ _ hx,
      hμs (f x) (x - s (f x) + r) (by simp [hs, hr']), hx, hr', hn.lst] at h₁
    linear_combination (norm := abel) -h₁
  have hμl : ∀ x r, f r = 0 → μ r x = 0 := fun x r hr' => by
    have h₁ := hc' x r
    simpa [dBraid, hμr x r hr', hr', h.braid_zero_right hn] using h₁
  have hadd : ∀ x y r, f r = 0 → μ x (y + r) = μ x y := fun x y r hr' => by
    have h₁ := hω' x y r
    simp only [dAssoc, hμr _ r hr', hr', hn.lst] at h₁
    linear_combination (norm := abel) h₁
  have hadd' : ∀ x y r, f r = 0 → μ (r + x) y = μ x y := fun x y r hr' => by
    have h₁ := hω' r x y
    simp only [dAssoc, hμl _ r hr', hr', hn.fst] at h₁
    linear_combination (norm := abel) -h₁
  have hinv : ∀ x x' y y', f x = f x' → f y = f y' → μ x y = μ x' y' := fun x x' y y' hx hy => by
    have e₁ := hadd' x' y (x - x') (by simp [hx])
    have e₂ := hadd x' y' (y - y') (by simp [hy])
    simp only [sub_add_cancel, add_sub_cancel] at e₁ e₂
    rw [e₁, e₂]
  have hμf : ∀ a b, μ a b = μ (s (f a)) (s (f b)) := fun a b =>
    hinv _ _ _ _ (hs _).symm (hs _).symm
  refine ⟨fun a b => μ (s a) (s b),
    fun y => by simpa [hs0] using hμl (s y) 0 (map_zero f),
    fun x => by simpa [hs0] using hμr (s x) 0 (map_zero f), fun a b d => ?_, fun a b => ?_⟩
  · have h₁ := hω' (s a) (s b) (s d)
    simp only [hs] at h₁
    rw [← h₁]
    simp only [dAssoc]
    rw [hμf (s a + s b), hμf (s a) (s b + s d)]
    simp only [map_add, hs]
  · have h₁ := hc' (s a) (s b)
    simpa only [hs, dBraid] using h₁.symm

/-- On a cyclic group an abelian 3-cocycle with trivial self-braidings is the coboundary of a
2-cochain that vanishes at zero. -/
theorem exists_coboundary_cyclic {ω : Y → Y → Y → M} {c : Y → Y → M} (h : Eqns ω c)
    (hn : Normalized ω) (hd : DiagZero c) (g : Y) (hg : ∀ y, ∃ n : ℤ, n • g = y) :
    ∃ ν : Y → Y → M, (∀ y, ν 0 y = 0) ∧ (∀ x, ν x 0 = 0) ∧
      (∀ a b d, ω a b d = dAssoc ν a b d) ∧ ∀ a b, c a b = dBraid ν a b := by
  let f : ℤ →+ Y := zmultiplesHom Y g
  have hn' : Normalized fun a b d => ω (f a) (f b) (f d) :=
    ⟨fun y z => by simp [hn.fst], fun x z => by simp [hn.mid], fun x y => by simp [hn.lst]⟩
  obtain ⟨κ, hl, hr, hω, hc⟩ := exists_coboundary_int (h.comp f) hn' (fun x => hd (f x))
  obtain ⟨n, hker⟩ := Int.subgroup_cyclic f.ker
  let ι : ℤ →+ ℤ := zmultiplesHom ℤ n
  have hι : ∀ m, f (ι m) = 0 := fun m => by
    have hmem : ι m ∈ f.ker := hker ▸ AddSubgroup.mem_closure_singleton.2 ⟨m, rfl⟩
    exact hmem
  obtain ⟨θ, hθ₀, hθ⟩ := exists_primitive_int (κ := fun a b => κ (ι a) (ι b))
    (fun y => by simp [hl]) (fun a b d => by
      have h₁ := hω (ι a) (ι b) (ι d)
      simp only [hι, hn.fst] at h₁
      simpa only [dAssoc, map_add] using h₁.symm)
  let θ' : ℤ → M := fun x => θ (x / n)
  let κ' : ℤ → ℤ → M := κ + fun x y => θ' x + θ' y - θ' (x + y)
  have hκ' : ∀ p q, κ' (ι p) (ι q) = 0 := fun p q => by
    rcases eq_or_ne n 0 with hn0 | hn0
    · simp [κ', θ', ι, hn0, hl, hθ₀]
    · have h₁ := hθ p q
      simpa [κ', θ', ι, hn0, ← add_mul] using h₁
  refine exists_coboundary_of_surjective h hn f hg (κ := κ') (fun y => by simp [κ', θ', hl, hθ₀])
    (fun x => by simp [κ', θ', hr, hθ₀]) (fun a b ha hb => ?_)
    (fun a b d => by rw [dAssoc_add, dAssoc_symmetric, add_zero]; exact hω a b d)
    fun a b => by rw [dBraid_add, dBraid_symmetric, add_zero]; exact hc a b
  have ha' : a ∈ f.ker := ha
  have hb' : b ∈ f.ker := hb
  rw [hker] at ha' hb'
  obtain ⟨p, rfl⟩ := AddSubgroup.mem_closure_singleton.1 ha'
  obtain ⟨q, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hb'
  exact hκ' p q

end AddAbelianCocycle

end groupCohomology
