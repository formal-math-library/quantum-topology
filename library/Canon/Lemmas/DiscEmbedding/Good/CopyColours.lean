/-
The colours of the small punctures in the layouts of copies.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Canon.Lemmas.DiscEmbedding.GoodGroup

/-!
# The colours of the small punctures

In the layout of depth `k` a small puncture is a meridian of a translate by a product of at most
`2 k + 1` elements of the plumbings.  In a commutative deck group these are polynomially many, so
for large `k` there are fewer colours than `2 ^ k`.

## Main results

* `DiscEmbedding.PlumbingList.colours`: the elements of the plumbings, with `1`.
* `DiscEmbedding.CopyRoutes.small_colour_mem`, `small_colour_ne_one`.
* `DiscEmbedding.PlumbingList.exists_card_colours_lt`: fewer colours than `2 ^ k`.
-/

open scoped Pointwise
open Filter

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] [DecidableEq G]
  {A : CopyInput G E}

/-- The elements of the plumbings, with `1`. -/
def PlumbingList.colours (P : PlumbingList A) : Finset G := insert 1 (Finset.univ.image P.colour)

/-- The elements of the plumbings are closed under inverses. -/
theorem PlumbingList.inv_colours (P : PlumbingList A) : P.colours⁻¹ = P.colours := by
  have h : ∀ e, P.colour (P.rev e) = (P.colour e)⁻¹ := fun e => by
    rw [colour, P.site_rev]; rfl
  ext x
  simp only [colours, Finset.mem_inv', Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and, inv_eq_one]
  refine or_congr_right ⟨?_, ?_⟩ <;> rintro ⟨e, he⟩
  · exact ⟨P.rev e, by rw [h, he, inv_inv]⟩
  · exact ⟨P.rev e, by rw [h, he]⟩

/-- In a commutative group the colours of depth `k` are fewer than `2 ^ k` for large `k`. -/
theorem PlumbingList.exists_card_colours_lt {G : Type*} [CommGroup G] [DecidableEq G]
    [MulAction G E] {A : CopyInput G E} (P : PlumbingList A) :
    ∃ k, 1 ≤ k ∧ (P.colours ^ (2 * k + 1)).card < 2 ^ k := by
  have h := Nat.eventually_mul_pow_lt_two_pow (4 ^ P.colours.card) P.colours.card
  obtain ⟨k, hk, hk1⟩ := (h.and (eventually_ge_atTop 1)).exists
  refine ⟨k, hk1, ((card_finset_pow_le P.colours _).trans ?_).trans_lt hk⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

namespace CopyRoutes

variable {P : PlumbingList A} (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The colour of a small puncture is a short word. -/
theorem small_colour_mem {i j : (R.layout k).CapCopy} {s} (h : (R.layout k).Small i s j) :
    (R.layout k).capPos i * s.2.2.2.2.1 * ((R.layout k).capPos j)⁻¹ ∈ P.colours ^ (2 * k + 1) := by
  obtain ⟨-, e, rfl, -⟩ := h
  have h1 : (1 : G) ∈ P.colours := Finset.mem_insert_self _ _
  have hS : ∀ e, P.colour e ∈ P.colours := fun e =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hi := CapLabel.pos_mem h1 hS i.1 i.2.2
  have hj := Finset.inv_mem_inv (CapLabel.pos_mem h1 hS j.1 j.2.2)
  rw [← inv_pow, P.inv_colours] at hj
  rw [show 2 * k + 1 = k + 1 + k by ring, pow_add, pow_succ]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul hi (hS e)) hj

omit [DecidableEq G] in
/-- The colour of a small puncture is not `1`. -/
theorem small_colour_ne_one {i j : (R.layout k).CapCopy} {s} (h : (R.layout k).Small i s j) :
    (R.layout k).capPos i * s.2.2.2.2.1 * ((R.layout k).capPos j)⁻¹ ≠ 1 := by
  obtain ⟨-, e, rfl, -, -, -, hne⟩ := h
  exact fun h => hne (mul_inv_eq_one.1 h).symm

end CopyRoutes

end DiscEmbedding
