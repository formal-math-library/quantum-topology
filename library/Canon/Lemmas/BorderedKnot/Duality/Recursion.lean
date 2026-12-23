/-
Lifting through a retraction of words by recursion on their depth.
-/
import Canon.Lemmas.BorderedKnot.Duality.Convolution
import Canon.Lemmas.BorderedKnot.Duality.Words

/-!
# The recursion of a lift

A retraction of words is a map `π` of words to a dual basis `Ξ`, a map `κ` back and a homotopy
`s` that raises the rank of words by one at the same size.  For a closed family `c` and values `g` on the
dual basis, the lift is defined on words by `F w = g (π w) + (c + TF + FT) (s w)`, recursively on
the depth.  It restricts to `g`, and its defect `∂F + TF + FT + c` vanishes on words as soon as
it does on the dual basis.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.lift_kappa`: the lift restricts to `g`.
* `BorderedKnot.Duality.defect_lift_eq_zero`: the defect of the lift vanishes on words.
-/

namespace BorderedKnot.Duality

open Coefficients SliceAlgebra Finsupp

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {G Ξ : Type*}

/-- A retraction of the words of a slice algebra onto a dual basis. -/
structure Retraction (m k : ℕ) (S : Finset ℕ) (Ξ : Type*) where
  /-- The state at which the words of a dual basis element start. -/
  start : Ξ → IdemState m k
  /-- The state at which they end. -/
  stop : Ξ → IdemState m k
  /-- The differential of the dual basis. -/
  dual : Ξ → Ξ →₀ ZMod 2
  /-- The projection of words between two states. -/
  proj : IdemState m k → IdemState m k → List (PureElement m k S) → Ξ →₀ ZMod 2
  /-- The words of a dual basis element. -/
  incl : Ξ → List (PureElement m k S) →₀ ZMod 2
  /-- The homotopy. -/
  homotopy : IdemState m k → IdemState m k → List (PureElement m k S) →
    List (PureElement m k S) →₀ ZMod 2
  isWord_incl : ∀ ξ, ∀ w ∈ (incl ξ).support, IsWord (start ξ) w (stop ξ)
  proj_ends : ∀ e e' w, ∀ ξ ∈ (proj e e' w).support, start ξ = e ∧ stop ξ = e'
  homotopy_mem : ∀ e e' w, IsWord e w e' → ∀ w' ∈ (homotopy e e' w).support,
    IsWord e w' e' ∧ rank w' = rank w + 1 ∧ listSize w' = listSize w
  proj_barD : ∀ e e' w, IsWord e w e' →
    spread (proj e e') (barD mulCoef diffCoef w) = spread dual (proj e e' w)
  homotopy_barD : ∀ e e' w, IsWord e w e' →
    spread (barD mulCoef diffCoef) (homotopy e e' w) +
      spread (homotopy e e') (barD mulCoef diffCoef w) =
      single w 1 + spread incl (proj e e' w)
  proj_incl : ∀ ξ, spread (proj (start ξ) (stop ξ)) (incl ξ) = single ξ 1
  homotopy_incl : ∀ ξ, spread (homotopy (start ξ) (stop ξ)) (incl ξ) = 0

variable (R : Retraction m₁ k₁ S₁ Ξ) (st : G → IdemState m₁ k₁)
  (T c : Family G m₂ k₂ S₂ m₁ k₁ S₁) (g : G → Ξ → G → SliceAlgebra m₂ k₂ S₂)

/-- A cutting sum sees only the cuts of its list. -/
theorem splitSum_congr_of_append {α M : Type*} [AddCommMonoid M] {f f' : List α → List α → M}
    (as : List α) (h : ∀ u v, u ++ v = as → f u v = f' u v) : splitSum f as = splitSum f' as := by
  induction as generalizing f f' with
  | nil => exact h [] [] rfl
  | cons a r ih =>
    simp only [splitSum]
    rw [h [] (a :: r) rfl, ih fun u v huv => h (a :: u) v (by simp [huv])]

/-- A family at a combination of lists, through linear extension. -/
theorem evalAt_spread {Y : Type*} (φ : Family G m₂ k₂ S₂ m₁ k₁ S₁) (x y : G)
    (f : Y → List (PureElement m₁ k₁ S₁) →₀ ZMod 2) (v : Y →₀ ZMod 2) :
    evalAt φ x y (spread f v) =
      Finsupp.linearCombination (ZMod 2) (fun a => evalAt φ x y (f a)) v := by
  induction v using Finsupp.induction_linear <;> simp_all [spread, map_smul]

/-- A linear combination of linear combinations. -/
theorem linearCombination_spread {X Y V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (h : Y → V) (f : X → Y →₀ ZMod 2) (v : X →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) h (spread f v) =
      Finsupp.linearCombination (ZMod 2)
        (fun a => Finsupp.linearCombination (ZMod 2) h (f a)) v := by
  induction v using Finsupp.induction_linear <;> simp_all [spread, map_smul]

/-- Linear combinations agree when the functions do on the support. -/
theorem linearCombination_congr {X V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {f f' : X → V}
    {v : X →₀ ZMod 2} (h : ∀ a ∈ v.support, f a = f' a) :
    Finsupp.linearCombination (ZMod 2) f v = Finsupp.linearCombination (ZMod 2) f' v := by
  simp only [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun a ha => by rw [h a ha]

/-- Families at a combination of lists agree when they do on its support. -/
theorem evalAt_congr {φ φ' : Family G m₂ k₂ S₂ m₁ k₁ S₁} {x y : G}
    {v : List (PureElement m₁ k₁ S₁) →₀ ZMod 2} (h : ∀ w ∈ v.support, φ x w y = φ' x w y) :
    evalAt φ x y v = evalAt φ' x y v :=
  linearCombination_congr h

variable [Fintype G]

/-- The commutator with the operations. -/
noncomputable def twist (φ : Family G m₂ k₂ S₂ m₁ k₁ S₁) : Family G m₂ k₂ S₂ m₁ k₁ S₁ :=
  compose T φ + compose φ T

/-- The end of a composable list determines its start. -/
theorem composable_start_unique {e e' z : IdemState m₁ k₁} {u : List (PureElement m₁ k₁ S₁)}
    (h : DAOperations.Composable e u z) (h' : DAOperations.Composable e' u z) : e = e' := by
  cases u with
  | nil => exact h.trans h'.symm
  | cons a u => exact h.1.symm.trans h'.1

/-- The approximations to the lift. -/
noncomputable def approxLift : ℕ → Family G m₂ k₂ S₂ m₁ k₁ S₁
  | 0 => 0
  | n + 1 => fun x w y =>
    if IsWord (st x) w (st y) then
      Finsupp.linearCombination (ZMod 2) (fun ξ => g x ξ y) (R.proj (st x) (st y) w) +
        evalAt (c + twist T (approxLift n)) x y (R.homotopy (st x) (st y) w)
    else 0

/-- The lift. -/
noncomputable def lift : Family G m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x w y => approxLift R st T c g (depth w + 1) x w y

variable {R st T c g}

/-- The commutator sees only the parts of a list. -/
theorem twist_congr {φ φ' : Family G m₂ k₂ S₂ m₁ k₁ S₁} {as : List (PureElement m₁ k₁ S₁)}
    (h : ∀ u v, u ++ v = as → ∀ a b, φ a u b = φ' a u b ∧ φ a v b = φ' a v b) (x y : G) :
    twist T φ x as y = twist T φ' x as y := by
  simp only [twist, Pi.add_apply, compose]
  refine congr_arg₂ (· + ·) (splitSum_congr_of_append as fun u v huv => ?_)
    (splitSum_congr_of_append as fun u v huv => ?_)
  · exact Finset.sum_congr rfl fun z _ => by rw [(h u v huv z y).2]
  · exact Finset.sum_congr rfl fun z _ => by rw [(h u v huv x z).1]

/-- The parts of the lists in the homotopy of a word are not as deep as the word. -/
theorem depth_part_lt {e e' : IdemState m₁ k₁} {w w' u v : List (PureElement m₁ k₁ S₁)}
    (hw : IsWord e w e') (hw' : w' ∈ (R.homotopy e e' w).support) (huv : u ++ v = w') :
    depth u < depth w ∧ depth v < depth w := by
  obtain ⟨hword, hlen, hsize⟩ := R.homotopy_mem e e' w hw w' hw'
  subst huv
  obtain ⟨z, hu, hv⟩ := hword.split
  exact depth_lt hu.2 hv.2 hsize hlen

/-- The approximations settle. -/
theorem approxLift_eq (n : ℕ) : ∀ (x : G) w y, depth w < n →
    approxLift R st T c g n x w y = lift R st T c g x w y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x w y hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    by_cases hn : depth w = n
    · rw [lift, hn]
    simp only [lift, approxLift]
    split_ifs with hword
    · refine congrArg _ (evalAt_congr fun w' hw' => congrArg (c x w' y + ·) ?_)
      refine twist_congr (fun u v huv a b => ?_) x y
      obtain ⟨h1, h2⟩ := depth_part_lt hword hw' huv
      exact ⟨(ih n (by omega) a u b (by omega)).trans (ih (depth w) (by omega) a u b h1).symm,
        (ih n (by omega) a v b (by omega)).trans (ih (depth w) (by omega) a v b h2).symm⟩
    · rfl

/-- The equation of the lift. -/
theorem lift_apply {x y : G} {w : List (PureElement m₁ k₁ S₁)} (hw : IsWord (st x) w (st y)) :
    lift R st T c g x w y =
      Finsupp.linearCombination (ZMod 2) (fun ξ => g x ξ y) (R.proj (st x) (st y) w) +
        evalAt (c + twist T (lift R st T c g)) x y (R.homotopy (st x) (st y) w) := by
  simp only [lift, approxLift, if_pos hw]
  refine congrArg _ (evalAt_congr fun w' hw' => congrArg (c x w' y + ·) ?_)
  refine twist_congr (fun u v huv a b => ?_) x y
  obtain ⟨h1, h2⟩ := depth_part_lt hw hw' huv
  exact ⟨approxLift_eq _ a u b h1, approxLift_eq _ a v b h2⟩

/-- The lift vanishes outside the words. -/
theorem lift_eq_zero {x y : G} {w : List (PureElement m₁ k₁ S₁)}
    (hw : ¬ IsWord (st x) w (st y)) : lift R st T c g x w y = 0 :=
  if_neg hw

/-- The lift restricts to `g`. -/
theorem lift_kappa (hg : ∀ x ξ y, g x ξ y ≠ 0 → R.start ξ = st x ∧ R.stop ξ = st y) (x : G)
    (ξ : Ξ) (y : G) (hx : R.start ξ = st x) :
    evalAt (lift R st T c g) x y (R.incl ξ) = g x ξ y := by
  by_cases hy : R.stop ξ = st y
  · have h1 := R.proj_incl ξ
    have h2 := R.homotopy_incl ξ
    rw [hx, hy] at h1 h2
    set F := lift R st T c g
    calc evalAt F x y (R.incl ξ)
        = Finsupp.linearCombination (ZMod 2) (fun w =>
            Finsupp.linearCombination (ZMod 2) (fun ξ => g x ξ y) (R.proj (st x) (st y) w) +
              evalAt (c + twist T F) x y (R.homotopy (st x) (st y) w)) (R.incl ξ) :=
          linearCombination_congr fun w hw => lift_apply (hx ▸ hy ▸ R.isWord_incl ξ w hw)
      _ = Finsupp.linearCombination (ZMod 2) (fun ξ => g x ξ y)
            (spread (R.proj (st x) (st y)) (R.incl ξ)) +
          evalAt (c + twist T F) x y (spread (R.homotopy (st x) (st y)) (R.incl ξ)) := by
          rw [linearCombination_spread, evalAt_spread, Finsupp.linearCombination_apply,
            Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← Finsupp.sum_add]
          simp only [smul_add]
      _ = g x ξ y := by rw [h1, h2]; simp
  · rw [show g x ξ y = 0 from by_contra fun h => hy (hg x ξ y h).2]
    refine (linearCombination_congr (f' := fun _ => (0 : SliceAlgebra m₂ k₂ S₂))
      fun w hw => lift_eq_zero fun h => hy ?_).trans (by simp [Finsupp.linearCombination_apply])
    have hw' := R.isWord_incl ξ w hw
    rw [hx] at hw'
    exact composable_unique hw'.1 h.1

/-- The defect of the lift vanishes on words. -/
theorem defect_lift_eq_zero (hT : boundary T + compose T T = 0)
    (hc : boundary c + twist T c = 0)
    (hTst : ∀ x u y, T x u y ≠ 0 → DAOperations.Composable (st x) u (st y))
    (hroot : ∀ x ξ y, R.start ξ = st x → R.stop ξ = st y →
      differential (g x ξ y) + Finsupp.linearCombination (ZMod 2) (fun η => g x η y) (R.dual ξ) +
        evalAt (c + twist T (lift R st T c g)) x y (R.incl ξ) = 0) :
    ∀ (x : G) w y, IsWord (st x) w (st y) →
      (c + boundary (lift R st T c g) + twist T (lift R st T c g)) x w y = 0 := by
  set F := lift R st T c g with hF
  set D := c + boundary F + twist T F with hD
  suffices ∀ n x w y, depth w = n → IsWord (st x) w (st y) → D x w y = 0 from
    fun x w y => this _ x w y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x w y hn hw
    set π := R.proj (st x) (st y)
    set s := R.homotopy (st x) (st y)
    set φ := c + twist T F with hφ
    let gl : (Ξ →₀ ZMod 2) →ₗ[ZMod 2] SliceAlgebra m₂ k₂ S₂ :=
      Finsupp.linearCombination (ZMod 2) fun ξ => g x ξ y
    have hd : differential (F x w y) =
        Finsupp.linearCombination (ZMod 2) (fun ξ => differential (g x ξ y)) (π w) +
          Finsupp.linearCombination (ZMod 2) (fun v => differential (φ x v y)) (s w) := by
      rw [hF, lift_apply hw, map_add]
      exact congr_arg₂ (· + ·) (Finsupp.apply_linearCombination _ _ _ _)
        (Finsupp.apply_linearCombination _ _ _ _)
    have he : evalAt F x y (barD mulCoef diffCoef w) =
        gl (spread R.dual (π w)) + evalAt φ x y (spread s (barD mulCoef diffCoef w)) := by
      rw [← R.proj_barD _ _ w hw, linearCombination_spread, evalAt_spread]
      refine (linearCombination_congr fun v hv =>
        lift_apply (hw.of_mem_barD hv)).trans ?_
      simp only [Finsupp.linearCombination_apply, ← Finsupp.sum_add, smul_add]
      rfl
    have hhom : spread s (barD mulCoef diffCoef w) =
        spread (barD mulCoef diffCoef) (s w) + (single w 1 + spread R.incl (π w)) := by
      rw [← R.homotopy_barD _ _ w hw, ← add_assoc, ZModModule.add_self, zero_add]
    have hbd : ∀ v ∈ (s w).support, differential (φ x v y) +
        evalAt φ x y (barD mulCoef diffCoef v) = 0 := by
      intro v hv
      obtain ⟨hv', hlen, hsize⟩ := R.homotopy_mem _ _ w hw v hv
      change boundary φ x v y = 0
      rw [hφ, twist, boundary_defect T hT F c hc]
      change splitSum (fun p q => ∑ z, T x p z * D z q y) v +
        splitSum (fun p q => ∑ z, D x p z * T z q y) v = 0
      have hsplit : ∀ p q, p ++ q = v → ∀ z,
          T x p z * D z q y = 0 ∧ D x p z * T z q y = 0 := by
        intro p q hpq z
        obtain ⟨hp, hq⟩ := depth_part_lt hw hv hpq
        subst hpq
        obtain ⟨z', hp', hq'⟩ := hv'.split
        constructor
        · by_cases h : T x p z = 0
          · rw [h, zero_mul]
          · rw [ih (depth q) (by omega) z q y rfl
              (composable_unique (hTst x p z h) hp'.1 ▸ hq'), mul_zero]
        · by_cases h : T z q y = 0
          · rw [h, mul_zero]
          · rw [ih (depth p) (by omega) x p z rfl
              (composable_start_unique (hTst z q y h) hq'.1 ▸ hp'), zero_mul]
      rw [splitSum_congr_of_append v fun p q h => Finset.sum_eq_zero fun z _ =>
          (hsplit p q h z).1,
        splitSum_congr_of_append v fun p q h => Finset.sum_eq_zero fun z _ => (hsplit p q h z).2,
        splitSum_zero, add_zero]
    have hsum : ∀ f f' : List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂,
        Finsupp.linearCombination (ZMod 2) f (s w) + Finsupp.linearCombination (ZMod 2) f' (s w) =
          Finsupp.linearCombination (ZMod 2) (fun v => f v + f' v) (s w) := fun f f' => by
      simp only [Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]
    have hsum' : ∀ f f' : Ξ → SliceAlgebra m₂ k₂ S₂,
        Finsupp.linearCombination (ZMod 2) f (π w) + Finsupp.linearCombination (ZMod 2) f' (π w) =
          Finsupp.linearCombination (ZMod 2) (fun v => f v + f' v) (π w) := fun f f' => by
      simp only [Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]
    have hzero : Finsupp.linearCombination (ZMod 2) (fun ξ => differential (g x ξ y) +
        gl (R.dual ξ) + evalAt φ x y (R.incl ξ)) (π w) = 0 := by
      refine (linearCombination_congr (f' := fun _ => 0) fun ξ hξ => ?_).trans
        (by simp [Finsupp.linearCombination_apply])
      obtain ⟨h1, h2⟩ := R.proj_ends _ _ w ξ hξ
      exact hroot x ξ y h1 h2
    have hzero' : Finsupp.linearCombination (ZMod 2) (fun v => differential (φ x v y) +
        evalAt φ x y (barD mulCoef diffCoef v)) (s w) = 0 :=
      (linearCombination_congr (f' := fun _ => 0) hbd).trans
        (by simp [Finsupp.linearCombination_apply])
    rw [← hsum', ← hsum'] at hzero
    rw [← hsum] at hzero'
    have hD : D x w y = φ x w y + (differential (F x w y) +
        evalAt F x y (barD mulCoef diffCoef w)) := by
      simp only [hD, hφ, Pi.add_apply, boundary]
      abel
    rw [hD, he, hd, hhom, map_add, map_add, evalAt_spread, evalAt_spread,
      linearCombination_spread]
    have h1 : evalAt φ x y (single w 1) = φ x w y := by simp [evalAt]
    rw [h1]
    calc _ = (φ x w y + φ x w y) + (Finsupp.linearCombination (ZMod 2)
            (fun ξ => differential (g x ξ y)) (π w) +
          Finsupp.linearCombination (ZMod 2) (fun ξ => gl (R.dual ξ)) (π w) +
          Finsupp.linearCombination (ZMod 2) (fun ξ => evalAt φ x y (R.incl ξ)) (π w)) +
          (Finsupp.linearCombination (ZMod 2) (fun v => differential (φ x v y)) (s w) +
            Finsupp.linearCombination (ZMod 2)
              (fun v => evalAt φ x y (barD mulCoef diffCoef v)) (s w)) := by abel
      _ = 0 := by rw [ZModModule.add_self, hzero, hzero', add_zero, add_zero]

end BorderedKnot.Duality
