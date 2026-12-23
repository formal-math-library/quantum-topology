import Canon.Skein.Spider.Basic
import Mathlib.Algebra.Star.Free
import Mathlib.Tactic.Ring

/-!
# The spider of tensors

The tensors over a plane with an orthonormal basis, the same plane for every strand type: a web is
the function of its components, the join is the tensor product, a rotation moves factors from the
front to the back, and a stitch contracts neighbouring factors.

## Main definitions

* `ComplementaryLemmas.sumOverWords`: the sum over the words of a given length in two letters.
* `ComplementaryLemmas.tensorSpider`: the operations on tensors.
-/

namespace ComplementaryLemmas

/-- The sum of `f` over the words of length `n` in two letters. -/
def sumOverWords : ℕ → (List Bool → ℤ) → ℤ
  | 0, f => f []
  | n + 1, f => sumOverWords n (fun m => f (false :: m)) + sumOverWords n (fun m => f (true :: m))

theorem sumOverWords_add (n : ℕ) (f g : List Bool → ℤ) :
    sumOverWords n (fun m => f m + g m) = sumOverWords n f + sumOverWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sumOverWords, ih]; ring

theorem sumOverWords_mul (n : ℕ) (r : ℤ) (f : List Bool → ℤ) :
    sumOverWords n (fun m => r * f m) = r * sumOverWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumOverWords, ih]; ring

/-- The spider operations on tensors over a plane with an orthonormal basis. The components of a web
of `W(s)` are its values at the words as long as `s`. -/
abbrev tensorSpider : LinearSpiderData.{0, 0, 0} (FreeMonoid ℕ) ℤ where
  W _ := ModuleCat.of ℤ (List Bool → ℤ)
  bare a := fun l : List Bool =>
    if l.take a.length = (l.drop a.length).reverse then (1 : ℤ) else 0
  join a _ := LinearMap.mk₂ ℤ (fun f g l => f (l.take a.length) * g (l.drop a.length))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)
  rotate _ b :=
    { toFun f l := f (l.drop b.length ++ l.take b.length)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  stitch a _ :=
    { toFun f l := sumOverWords a.length fun m => f (m ++ (m.reverse ++ l))
      map_add' _ _ := funext fun _ => sumOverWords_add _ _ _
      map_smul' _ _ := funext fun _ => sumOverWords_mul _ _ _ }

end ComplementaryLemmas
