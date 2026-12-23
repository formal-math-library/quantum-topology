import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxSubmodule
import Canon.FoamCategories.Webster.Proofs.CupFirst.Killed

/-!
# The box in rows with the same ends

What is killed in the box of a cup depends only on the labels of its two ends. So two maps of the
algebras of the box that agree on generators put what is killed in two rows with the same ends on
the same diagrams.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_mem_boxKilledColours_of_rows`: the transport.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (RedAlgebra redContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} [Fact (IsParameterPolynomials C Q)]
  {g : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- The transport for two ends given by their labels. -/
theorem exists_mem_killed_of_labels {a b a' b' : I → ℕ} (ha : a = a') (hb : b = b')
    (hg : Finsupp.toMultiset g = content C w a) (hg' : Finsupp.toMultiset g = content C w a')
    {A : Type*} [Ring A] [Algebra k A] (ψ : RedAlgebra hQ.toOther ![a, b] g →ₐ[k] A)
    (ψ' : RedAlgebra hQ.toOther ![a', b'] g →ₐ[k] A)
    (he : ∀ s, ψ (Canon.KLR.e _ s) = ψ' (Canon.KLR.e _ s))
    (hx : ∀ p, ψ (Canon.KLR.x _ _ p) = ψ' (Canon.KLR.x _ _ p))
    (ht : ∀ p, ψ (Canon.KLR.tau _ _ p) = ψ' (Canon.KLR.tau _ _ p))
    {x : RedAlgebra hQ.toOther ![a, b] g}
    (h : ∀ y, TensorProductAlgebra.flip Q ![a, b]
        ((TensorProductAlgebra.otherEquiv hQ ![a, b] hg).symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther ![a, b] g (x * y))))
      ∈ Submodule.span (Block C Q w a b)
          (killed C Q D w a b : Set (Block C Q w a b))) :
    ∃ x' : RedAlgebra hQ.toOther ![a', b'] g, ψ x = ψ' x' ∧
      ∀ y, TensorProductAlgebra.flip Q ![a', b']
          ((TensorProductAlgebra.otherEquiv hQ ![a', b'] hg').symm
            (Canon.TensorProductAlgebra.ofStendhal _ _ _
              (cornerValue hQ.toOther ![a', b'] g (x' * y))))
        ∈ Submodule.span (Block C Q w a' b')
            (killed C Q D w a' b' : Set (Block C Q w a' b')) := by
  subst ha hb
  exact ⟨x, DFunLike.congr_fun (Canon.KLR.algHom_ext he hx ht) x, h⟩

omit [Fintype I] in
/-- **Maps that agree on generators put what is killed in two rows with the same ends on the same
diagrams.** -/
theorem exists_mem_boxKilledColours_of_rows {l l' : ℕ} {lam : Fin (l + 2) → I → ℕ}
    {lam' : Fin (l' + 2) → I → ℕ} {j : Fin (l + 1)} {j' : Fin (l' + 1)}
    (h₀ : lam j.castSucc = lam' j'.castSucc) (h₁ : lam j.succ = lam' j'.succ)
    (hg : Finsupp.toMultiset g = capContent C w lam j)
    (hg' : Finsupp.toMultiset g = capContent C w lam' j') {A : Type*} [Ring A] [Algebra k A]
    (ψ : RedAlgebra hQ.toOther (boxLabels lam j) g →ₐ[k] A)
    (ψ' : RedAlgebra hQ.toOther (boxLabels lam' j') g →ₐ[k] A)
    (he : ∀ s, ψ (Canon.KLR.e _ s) = ψ' (Canon.KLR.e _ s))
    (hx : ∀ p, ψ (Canon.KLR.x _ _ p) = ψ' (Canon.KLR.x _ _ p))
    (ht : ∀ p, ψ (Canon.KLR.tau _ _ p) = ψ' (Canon.KLR.tau _ _ p))
    {x : RedAlgebra hQ.toOther (boxLabels lam j) g}
    (hmem : x ∈ boxKilledColours hQ.toOther lam j g (boxSubmodule C Q D w lam hg hQ)) :
    ∃ x' ∈ boxKilledColours hQ.toOther lam' j' g (boxSubmodule C Q D w lam' hg' hQ),
      ψ x = ψ' x' := by
  obtain ⟨x', h, hx'⟩ := exists_mem_killed_of_labels hQ h₀ h₁ hg hg' ψ ψ' he hx ht
    (mem_boxKilledColours.1 hmem)
  exact ⟨x', mem_boxKilledColours.2 hx', h⟩

end FloerLinks.Webster.CupFirst

end
