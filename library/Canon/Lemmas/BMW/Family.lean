import Canon.Lemmas.BMW.Extend

/-!
# Families of Birman–Murakami–Wenzl braiding data

The one-step extension of `Canon.Lemmas.BMW.Extend` is again a braiding datum,
`BMW.Datum.extend`. Starting from the trivial datum on a one-element index type, or from one
of the two data on the empty index type, and iterating, we obtain for every `m` a datum whose
twist parameter is `q ^ (2 * m)`, `q ^ (2 * m - 1)` or `- q ^ (2 * m + 1)`; these are the
braidings of the vector representations of the quantum groups of the odd orthogonal, even
orthogonal and symplectic Lie algebras.
-/

open Finset

namespace BMW

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Ext3

/-- The Yang–Baxter equation for the extended braiding. -/
theorem ext_ybe (d : Datum k R ι) (x y w u v t : Ext3 ι) :
    ∑ p, ∑ r, ∑ s, extX d x y p r * extX d r w s t * extX d p s u v =
      ∑ p, ∑ r, ∑ s, extX d y w r s * extX d x r u p * extX d p s v t := by
  rcases x with _ | x | _
  · exact ext_ybe_lo d y w u v t
  · exact ext_ybe_mid d x y w u v t
  · exact ext_ybe_hi d y w u v t

namespace Datum

/-- The one-step extension of a braiding datum: a datum on `Ext3 ι` with the same `q` and
with twist parameter `a q ^ 2`. -/
def extend (d : Datum k R ι) : Datum k R (Ext3 ι) where
  q := d.q
  a := d.a * d.q ^ 2
  hq := d.hq
  ha := mul_ne_zero d.ha (pow_ne_zero 2 d.hq)
  hz := d.hz
  X := extX d
  C := extC d
  D := extD d
  quad := ext_quad d
  twist_cup := ext_twist_cup d
  twist_cap := ext_twist_cap d
  snake_DC := ext_snake_DC d
  snake_CD := ext_snake_CD d
  loop := ext_loop d
  slide_cap := ext_slide_cap d
  slide_cup := ext_slide_cup d
  ybe := ext_ybe d
  capXX := ext_capXX d
  capXX' := ext_capXX' d
  XXcup := ext_XXcup d
  XXcup' := ext_XXcup' d
  capXcup := ext_capXcup d
  capXcup' := ext_capXcup' d
  μ := extμ d
  hμ := extμ_ne_zero d
  charge := ext_charge d
  charge_X := ext_charge_X d
  charge_C := ext_charge_C d
  charge_D := ext_charge_D d

variable (k R)

/-- The trivial datum on a one-element index type: braiding, cup and cap are `1` and the
twist parameter is `1`. -/
def unit (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) : Datum k R Unit where
  q := q
  a := 1
  hq := hq
  ha := one_ne_zero
  hz := hz
  X := fun _ _ _ _ => 1
  C := fun _ _ => 1
  D := fun _ _ => 1
  quad := by simp
  twist_cup := by simp
  twist_cap := by simp
  snake_DC := by simp
  snake_CD := by simp
  loop := by simp
  slide_cap := by simp
  slide_cup := by simp
  ybe := by simp
  capXX := by simp
  capXX' := by simp
  XXcup := by simp
  XXcup' := by simp
  capXcup := by simp
  capXcup' := by simp
  μ := fun _ => 1
  hμ := fun _ => one_ne_zero
  charge := by simp
  charge_X := by simp
  charge_C := by simp
  charge_D := by simp

/-- The datum on the empty index type with twist parameter `q⁻¹`, the starting point of the
even orthogonal family. -/
def emptyOrth (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) : Datum k R Empty where
  q := q
  a := q⁻¹
  hq := hq
  ha := inv_ne_zero hq
  hz := hz
  X := fun _ _ _ _ => 0
  C := fun _ _ => 0
  D := fun _ _ => 0
  quad := fun x => x.elim
  twist_cup := fun x => x.elim
  twist_cap := fun x => x.elim
  snake_DC := fun x => x.elim
  snake_CD := fun x => x.elim
  loop := by
    have h : q - q⁻¹ ≠ 0 := by
      intro h0
      apply hz
      field_simp at h0
      linear_combination h0
    have h2 : (1 : k) + (q⁻¹ - q⁻¹⁻¹) / (q - q⁻¹) = 0 := by
      rw [inv_inv]
      field_simp
      ring
    rw [h2, zero_smul]
    simp
  slide_cap := fun x => x.elim
  slide_cup := fun x => x.elim
  ybe := fun x => x.elim
  capXX := fun x => x.elim
  capXX' := fun x => x.elim
  XXcup := fun x => x.elim
  XXcup' := fun x => x.elim
  capXcup := fun x => x.elim
  capXcup' := fun x => x.elim
  μ := fun _ => 1
  hμ := fun x => x.elim
  charge := fun x => x.elim
  charge_X := fun x => x.elim
  charge_C := fun x => x.elim
  charge_D := fun x => x.elim

/-- The datum on the empty index type with twist parameter `-q`, the starting point of the
symplectic family. -/
def emptySymp (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) : Datum k R Empty where
  q := q
  a := -q
  hq := hq
  ha := neg_ne_zero.mpr hq
  hz := hz
  X := fun _ _ _ _ => 0
  C := fun _ _ => 0
  D := fun _ _ => 0
  quad := fun x => x.elim
  twist_cup := fun x => x.elim
  twist_cap := fun x => x.elim
  snake_DC := fun x => x.elim
  snake_CD := fun x => x.elim
  loop := by
    have h : q - q⁻¹ ≠ 0 := by
      intro h0
      apply hz
      field_simp at h0
      linear_combination h0
    have h2 : (1 : k) + (-q - (-q)⁻¹) / (q - q⁻¹) = 0 := by
      rw [inv_neg]
      field_simp
      ring
    rw [h2, zero_smul]
    simp
  slide_cap := fun x => x.elim
  slide_cup := fun x => x.elim
  ybe := fun x => x.elim
  capXX := fun x => x.elim
  capXX' := fun x => x.elim
  XXcup := fun x => x.elim
  XXcup' := fun x => x.elim
  capXcup := fun x => x.elim
  capXcup' := fun x => x.elim
  μ := fun _ => 1
  hμ := fun x => x.elim
  charge := fun x => x.elim
  charge_X := fun x => x.elim
  charge_C := fun x => x.elim
  charge_D := fun x => x.elim

end Datum

/-- The index type of the `m`-fold extension of a datum on `ι`. -/
def Idx (ι : Type) : ℕ → Type
  | 0 => ι
  | m + 1 => Ext3 (Idx ι m)

/-- The index type of an iterated extension is finite. -/
instance Idx.instFintype (ι : Type) [Fintype ι] : ∀ m, Fintype (Idx ι m)
  | 0 => inferInstanceAs (Fintype ι)
  | m + 1 =>
    letI := Idx.instFintype ι m
    inferInstanceAs (Fintype (Ext3 (Idx ι m)))

/-- The index type of an iterated extension has decidable equality. -/
instance Idx.instDecidableEq (ι : Type) [DecidableEq ι] : ∀ m, DecidableEq (Idx ι m)
  | 0 => inferInstanceAs (DecidableEq ι)
  | m + 1 =>
    letI := Idx.instDecidableEq ι m
    inferInstanceAs (DecidableEq (Ext3 (Idx ι m)))

namespace Datum

/-- The `m`-fold extension of a braiding datum. -/
def iter (d : Datum k R ι) : ∀ m, Datum k R (Idx ι m)
  | 0 => d
  | m + 1 => (iter d m).extend

/-- Iterated extension does not change the quantum parameter. -/
theorem iter_q (d : Datum k R ι) (m : ℕ) : (d.iter m).q = d.q := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- The twist parameter of the `m`-fold extension is `a q ^ (2 * m)`. -/
theorem iter_a (d : Datum k R ι) (m : ℕ) : (d.iter m).a = d.a * d.q ^ (2 * m) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    change (d.iter m).a * (d.iter m).q ^ 2 = _
    rw [ih, iter_q]
    ring

end Datum

end BMW
