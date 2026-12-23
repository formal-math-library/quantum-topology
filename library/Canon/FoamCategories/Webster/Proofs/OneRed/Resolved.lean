/-
Resolved sets of columns over an algebra with idempotents.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Sets of columns resolved in finitely many steps

A set of columns over a graded algebra with idempotents `e s` is resolved in `n + 1` steps if it
is the image of a homogeneous matrix on columns cut by idempotents and the kernel of the matrix
there is resolved in `n` steps; in no step only zero is. A predicate bounds the idempotents and
shifts of the summands of each step.

## Main definitions

* `FloerLinks.Webster.OneRed.IsResolved`: resolved in a number of steps, within a bound.

## Main statements

* `FloerLinks.Webster.OneRed.IsResolved.mono`: more steps.
* `FloerLinks.Webster.OneRed.IsResolved.imp`: weaker bounds.
* `FloerLinks.Webster.OneRed.isResolved_cut`: the ideal of one idempotent.
* `FloerLinks.Webster.OneRed.IsResolved.pi`: finite products.
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

open Matrix

universe u v w

variable {k : Type u} {T : Type v} [CommRing k] [Ring T] [Algebra k T] {σ : Type w}

/-- Columns whose entries are cut by the idempotents of their rows. -/
def cutColumns {ι : Type} (e : σ → T) (s : ι → σ) : Set (ι → T) := {v | ∀ b, e (s b) * v b = v b}

/-- `K` is the image of a homogeneous matrix on cut columns, whose kernel on cut columns is such
an image again, and so on until zero after `n` steps; `S p s c` bounds the summand `e s T`
shifted by `c` at step `p`. -/
def IsResolved (e : σ → T) (deg : ℤ → Submodule k T) :
    ℕ → (ℕ → σ → ℤ → Prop) → ∀ {ι : Type}, (ι → ℤ) → Set (ι → T) → Prop
  | 0, _, _, _, K => K = {0}
  | n + 1, S, ι, c, K => ∃ (κ : Type) (_ : Fintype κ) (t : κ → σ) (c' : κ → ℤ) (d : Matrix ι κ T),
      (∀ b, S 0 (t b) (c' b)) ∧ (∀ a b, d a b ∈ deg (c' b - c a)) ∧
      (∀ a b, d a b * e (t b) = d a b) ∧ K = (d *ᵥ ·) '' cutColumns e t ∧
      IsResolved e deg n (fun p => S (p + 1)) c' {v | v ∈ cutColumns e t ∧ d *ᵥ v = 0}

/-- A set of elements of `e z T` as a set of columns of one row. -/
def asColumn (K : Set T) : Set (Unit → T) := {v | v () ∈ K}

variable {e : σ → T} {deg : ℤ → Submodule k T}

/-- Sums of cut columns are cut. -/
theorem cutColumns_add {ι : Type} {t : ι → σ} {v w : ι → T} (hv : v ∈ cutColumns e t)
    (hw : w ∈ cutColumns e t) : v + w ∈ cutColumns e t := fun b => by
  rw [Pi.add_apply, mul_add, hv b, hw b]

/-- Negatives of cut columns are cut. -/
theorem cutColumns_neg {ι : Type} {t : ι → σ} {v : ι → T} (hv : v ∈ cutColumns e t) :
    -v ∈ cutColumns e t := fun b => by rw [Pi.neg_apply, mul_neg, hv b]

/-- The zero column is cut. -/
theorem zero_mem_cutColumns {ι : Type} {t : ι → σ} : (0 : ι → T) ∈ cutColumns e t :=
  fun _ => mul_zero _

/-- A matrix with cut rows gives cut columns. -/
theorem mulVec_mem_cutColumns {ι κ : Type} [Fintype κ] {r : ι → σ} {d : Matrix ι κ T}
    (hd : ∀ a b, e (r a) * d a b = d a b) (v : κ → T) : d *ᵥ v ∈ cutColumns e r := fun a => by
  simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, hd]

/-- The unit column of a summand. -/
theorem single_mem_cutColumns {ι : Type} [DecidableEq ι] (he : ∀ s, e s * e s = e s) {t : ι → σ}
    (b : ι) : Pi.single b (e (t b)) ∈ cutColumns e t := fun a => by
  rcases eq_or_ne a b with rfl | h
  · rw [Pi.single_eq_same, he]
  · rw [Pi.single_eq_of_ne h, mul_zero]

/-- A matrix sends a unit column to its column there. -/
theorem mulVec_single_idem {ι κ : Type} [Fintype κ] [DecidableEq κ] {d : Matrix ι κ T} {t : κ → σ}
    (hd : ∀ a b, d a b * e (t b) = d a b) (b : κ) :
    d *ᵥ Pi.single b (e (t b)) = fun a => d a b := funext fun a => by
  rw [mulVec, dotProduct, Finset.sum_eq_single b (fun x _ hx => by
    rw [Pi.single_eq_of_ne hx, mul_zero]) (by simp), Pi.single_eq_same, hd]

/-- The bound on the summands can be weakened. -/
theorem IsResolved.imp {n : ℕ} : ∀ {S S' : ℕ → σ → ℤ → Prop} {ι : Type} {c : ι → ℤ}
    {K : Set (ι → T)}, IsResolved e deg n S c K → (∀ p, p < n → ∀ s a, S p s a → S' p s a) →
      IsResolved e deg n S' c K := by
  induction n with
  | zero => exact fun h _ => h
  | succ n ih =>
    intro S S' ι c K h hS
    obtain ⟨κ, hκ, t, c', d, hb, hdeg, hr, hK, hker⟩ := h
    exact ⟨κ, hκ, t, c', d, fun b => hS 0 n.succ_pos _ _ (hb b), hdeg, hr, hK,
      ih hker fun p hp => hS (p + 1) (Nat.succ_lt_succ hp)⟩

/-- The zero column is resolved in any number of steps. -/
theorem isResolved_zero (n : ℕ) : ∀ (S : ℕ → σ → ℤ → Prop) {ι : Type} (c : ι → ℤ),
    IsResolved e deg n S c ({0} : Set (ι → T)) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro S ι c
    let d : Matrix ι PEmpty.{1} T := fun _ b => b.elim
    have hd : ∀ w, d *ᵥ w = 0 := fun w =>
      funext fun a => Fintype.sum_empty fun b : PEmpty.{1} => d a b * w b
    refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, d, fun b => b.elim, fun _ b => b.elim,
      fun _ b => b.elim, ?_, ?_⟩
    · refine Set.ext fun v => ⟨?_, ?_⟩
      · rintro rfl
        exact ⟨0, zero_mem_cutColumns, hd 0⟩
      · rintro ⟨w, -, rfl⟩
        exact hd w
    · have : {v : PEmpty → T | v ∈ cutColumns e PEmpty.elim ∧ d *ᵥ v = 0} = {0} :=
        Set.ext fun v => ⟨fun _ => funext fun b => b.elim, fun _ => ⟨fun b => b.elim, hd v⟩⟩
      exact this.symm ▸ ih _ _

/-- The number of steps can be raised. -/
theorem IsResolved.mono {n : ℕ} : ∀ {m : ℕ}, n ≤ m → ∀ {S : ℕ → σ → ℤ → Prop} {ι : Type}
    {c : ι → ℤ} {K : Set (ι → T)}, IsResolved e deg n S c K → IsResolved e deg m S c K := by
  induction n with
  | zero => exact fun _ _ _ _ _ hK => hK ▸ isResolved_zero _ _ _
  | succ n ih =>
    intro m hnm S ι c K h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨κ, hκ, t, c', d, hb, hdeg, hr, hK, hker⟩ := h
    exact ⟨κ, hκ, t, c', d, hb, hdeg, hr, hK, ih (by omega) hker⟩

/-- A cut ideal is resolved by itself in one step. -/
theorem isResolved_cut (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0) {z : σ}
    {S : ℕ → σ → ℤ → Prop} (hS : S 0 z 0) :
    IsResolved e deg 1 S (fun _ : Unit => 0) (asColumn {r | e z * r = r}) := by
  let d : Matrix Unit Unit T := fun _ _ => e z
  have hd : ∀ w : Unit → T, d *ᵥ w = fun _ => e z * w () := fun w =>
    funext fun a => by simp [d, mulVec, dotProduct]
  refine ⟨Unit, inferInstance, fun _ => z, fun _ => 0, d, fun _ => hS,
    fun _ _ => by simpa [d] using he0 z, fun _ _ => he z, Set.ext fun v => ⟨fun hv => ?_, ?_⟩, ?_⟩
  · exact ⟨v, fun _ => hv, (hd v).trans (funext fun _ => hv)⟩
  · rintro ⟨w, -, rfl⟩
    show e z * (d *ᵥ w) () = (d *ᵥ w) ()
    rw [hd, ← mul_assoc, he]
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨zero_mem_cutColumns, mulVec_zero _⟩, fun v hv => ?_⟩
    exact funext fun a => (hv.1 a).symm.trans ((congrFun (hd v) a).symm.trans (congrFun hv.2 a))

/-- Adding a constant to all shifts. -/
theorem IsResolved.shift {n : ℕ} : ∀ {S : ℕ → σ → ℤ → Prop} {ι : Type} {c : ι → ℤ}
    {K : Set (ι → T)} (δ : ℤ), IsResolved e deg n S c K →
      IsResolved e deg n (fun p s a => S p s (a - δ)) (fun a => c a + δ) K := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro S ι c K δ h
    obtain ⟨κ, inst, t, c', d, hS, hd, hr, hK, hker⟩ := h
    exact ⟨κ, inst, t, fun b => c' b + δ, d, fun b => by simpa using hS b,
      fun a b => by simpa using hd a b, hr, hK, ih δ hker⟩

/-- **Products.** Finitely many resolved sets of columns, side by side. -/
theorem IsResolved.pi {n : ℕ} : ∀ {S : ℕ → σ → ℤ → Prop} {β : Type} [Fintype β] {ι : β → Type}
    {c : ∀ b, ι b → ℤ} {K : ∀ b, Set (ι b → T)},
    (∀ b, IsResolved e deg n S (c b) (K b)) →
      IsResolved e deg n S (fun x : Σ b, ι b => c x.1 x.2)
        {v | ∀ b, (fun a => v ⟨b, a⟩) ∈ K b} := by
  induction n with
  | zero =>
    intro S β _ ι c K h
    refine Set.ext fun v => ⟨fun hv => funext fun x => ?_, ?_⟩
    · have := hv x.1
      rw [h x.1] at this
      exact congrFun this x.2
    · rintro rfl b
      exact (h b).ge rfl
  | succ n ih =>
    intro S β _ ι c K h
    classical
    choose κ inst t c' d hS hd hr hK hker using h
    let D : Matrix (Σ b, ι b) (Σ b, κ b) T := fun x y =>
      if hxy : x.1 = y.1 then d y.1 (hxy ▸ x.2) y.2 else 0
    have hD : ∀ (v : (Σ b, κ b) → T) b a, (D *ᵥ v) ⟨b, a⟩ = (d b *ᵥ fun z => v ⟨b, z⟩) a := by
      intro v b a
      simp only [mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun z _ => by
        simp only [D, dif_neg (Ne.symm hb'), zero_mul]) (by simp)]
      exact Finset.sum_congr rfl fun z _ => by simp [D]
    refine ⟨Σ b, κ b, inferInstance, fun y => t y.1 y.2, fun y => c' y.1 y.2, D,
      fun y => hS y.1 y.2, ?_, ?_, ?_, ?_⟩
    · rintro ⟨b, a⟩ ⟨b', z⟩
      by_cases hb : b = b'
      · subst hb
        simpa [D] using hd b a z
      · simp [D, hb]
    · rintro ⟨b, a⟩ ⟨b', z⟩
      by_cases hb : b = b'
      · subst hb
        simpa [D] using hr b a z
      · simp [D, hb]
    · refine Set.ext fun v => ⟨fun hv => ?_, ?_⟩
      · choose w hw hwv using fun b => (hK b).le (hv b)
        exact ⟨fun y => w y.1 y.2, fun y => hw y.1 y.2, funext fun x =>
          (hD _ x.1 x.2).trans (congrFun (hwv x.1) x.2)⟩
      · rintro ⟨w, hw, rfl⟩ b
        exact (hK b).ge ⟨fun z => w ⟨b, z⟩, fun z => hw ⟨b, z⟩, funext fun a => (hD w b a).symm⟩
    · convert ih hker using 1
      refine Set.ext fun v => ⟨fun hv b => ⟨fun z => hv.1 ⟨b, z⟩, funext fun a =>
        (hD v b a).symm.trans (congrFun hv.2 _)⟩, fun hv => ⟨fun y => (hv y.1).1 y.2,
          funext fun x => (hD v x.1 x.2).trans (congrFun (hv x.1).2 x.2)⟩⟩

end FloerLinks.Webster.OneRed

end
