/-
Values of mixed bordisms as products over their classes.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.ProductTensor

/-!
# Products of values with one weight factor

The value of a bordism with several classes is the product of the values of its parts times a
power of one factor, whose exponent is the weight at the split Lagrangian subspaces.  When the
factor is common to the classes and the values of the parts compose up to the corrections of
their gluings, these values compose.

## Main definitions

* `FieldTheoryResults.RTDefect.classValue`: the product of values times a power of the factor.

## Main results

* `FieldTheoryResults.RTDefect.classValue_comp`: functoriality.
-/

open Function

noncomputable section

universe w v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w}
  {V W U : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)] [∀ r, AddCommGroup (U r)] [∀ r, Module k (U r)]
  {J Jₛ Jₜ Jᵤ : Finset K}

/-- The product of the maps of all classes times the power `n` of the factor `κ`. -/
def classValue (κ : k) (n : ℤ) (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (u : ClassUnits k Jₛ V)
    (u' : ClassUnits k Jₜ W) (f : ∀ r, V r →ₗ[k] W r) :
    classProduct k Jₛ V →ₗ[k] classProduct k Jₜ W :=
  κ ^ n • classTransfer hs ht u u' f

/-- Values with one exponent and the same maps in the common set agree. -/
theorem classValue_congr (κ : k) {n n' : ℤ} (hn : n = n') (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J)
    (u : ClassUnits k Jₛ V) (u' : ClassUnits k Jₜ W) {f g : ∀ r, V r →ₗ[k] W r}
    (h : ∀ r ∈ J, f r = g r) :
    classValue κ n hs ht u u' f = classValue κ n' hs ht u u' g := by
  rw [classValue, classTransfer_congr hs ht u u' h, hn, classValue]

/-- A value does not change when classes whose maps keep the coordinates are added. -/
theorem classValue_enlarge {J' : Finset K} (κ : k) (n : ℤ) (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J)
    (h : J ⊆ J') (u : ClassUnits k Jₛ V) (u' : ClassUnits k Jₜ W) (f : ∀ r, V r →ₗ[k] W r)
    (hf : ∀ r ∈ J', ∀ hr : r ∉ J, ∀ a,
      u' r (fun h' => hr (ht h')) (f r a) = u r (fun h' => hr (hs h')) a) :
    classValue κ n (hs.trans h) (ht.trans h) u u' f = classValue κ n hs ht u u' f :=
  congrArg (κ ^ n • ·) (classTransfer_enlarge hs ht h u u' f hf)

/-- **Functoriality.**  When the maps of the classes compose up to the powers `-μ r` of the
factor and the exponents up to the sum of these `μ r`, the values compose. -/
theorem classValue_comp {κ : k} (hκ : κ ≠ 0) (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (hu : Jᵤ ⊆ J)
    (u : ClassUnits k Jₛ V) (u' : ClassUnits k Jₜ W) (u'' : ClassUnits k Jᵤ U) (μ : K → ℤ)
    {n n' n'' : ℤ} (hn : n'' = n + n' - ∑ r ∈ J, μ r) {f : ∀ r, V r →ₗ[k] W r}
    {g : ∀ r, W r →ₗ[k] U r} {h : ∀ r, V r →ₗ[k] U r}
    (hfg : ∀ r ∈ J, (g r).comp (f r) = κ ^ (-μ r) • h r) :
    (classValue κ n' ht hu u' u'' g).comp (classValue κ n hs ht u u' f) =
      classValue κ n'' hs hu u u'' h := by
  classical
  have hprod : ∀ s : Finset K, ∏ r ∈ s, κ ^ (-μ r) = κ ^ (-∑ r ∈ s, μ r) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, neg_add, zpow_add₀ hκ]
  rw [classValue, classValue, classValue, LinearMap.comp_smul, LinearMap.smul_comp,
    classTransfer_comp, classTransfer_congr hs hu u u'' hfg, classTransfer_smul, hprod, smul_smul,
    smul_smul, hn, ← zpow_add₀ hκ, ← zpow_add₀ hκ]
  congr 2

end FieldTheoryResults.RTDefect

end
