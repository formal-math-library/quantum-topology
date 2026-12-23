/-
The Habegger–Lin splitting of the link-homotopy group of string links: statement.
-/
import Canon.Knot.DiscStringLink.Splitting
import Canon.Knot.DiscStringLink.Insertion
import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# The Habegger–Lin splitting

* `DiscStringLink.habeggerLin_splitting`: the kernel of deleting the last string is the reduced
  free group, and the extension splits.
-/

open unitInterval

namespace DiscStringLink

/-- **Habegger–Lin splitting.**  Let `n ≥ 1`, let `p` be `n + 1` points of the open disc, let `a`
be arcs from the last point to the others, giving the meridian basis `e` of the fundamental
group of the punctured disc, let `δ` delete the last string, and let `α` be an escape arc of the
last point.  Then `H(m)` has inverses for all `m`; `e` exists and every such `e` is bijective;
(1) every element of the kernel of `δ` has a representative with the first strings vertical, each
such string link lies in the kernel, and the class of its last string in the reduced free group
gives a well-defined isomorphism of the kernel with `RF(n)`, multiplicative on stacks;
(2) adjoining a straight string along `α` is a homomorphism `s` with `δ ∘ s = id`, the sequence
`1 → RF(n) → H(n+1) → H(n) → 1` is a group extension split by `s`, so `H(n+1) ≅ RF(n) ⋊ H(n)`;
`H(1)` is trivial, `H(n+1)` is the iterated semidirect product, and `RF(1) ≅ ℤ`.

Catalogue: qt-thm-w-habeggerlin-splitting-of-the-string-link-homotop
Convention: the vertical string is adjoined to representatives that avoid an arc from its point to the circle, without which the map is not well defined; the points of the deleted link keep their numbers.
First proved or stated (we believe): Habegger, Lin (1990), The classification of links up to link-homotopy; Goldsmith (1974), Homotopy of braids: in answer to a question of E. Artin. -/
theorem habeggerLin_splitting {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) ↪ openDisc)
    (b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ))
    (hb : (b : ℂ) = p (Fin.last n)) (a : Fin n → C(I, ℂ))
    (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a)
    (α : C(I, ℂ)) (hα : IsEscapeArc p (Fin.last n) α) :
    (∀ {m : ℕ} (q : Fin m ↪ openDisc) (x : HomotopyClass q), IsUnit x) ∧
    (∃ e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ, IsMeridianHom a e) ∧
    (∃ s : HomotopyClass ((Fin.last n).succAboveEmb.trans p) →* HomotopyClass p,
      (∀ τ u, HomotopyClass.IsStraightInsertion (Fin.last n) α τ u ↔ s τ = u) ∧
      (∀ τ, HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (s τ) = τ) ∧
      ∀ e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ, IsMeridianHom a e →
        Function.Bijective e ∧
        (∀ x : HomotopyClass p, HomotopyClass.sublinkHom (Fin.last n).succAboveEmb x = 1 →
          ∃ L : DiscStringLink p,
            (∀ j : Fin n, L.IsStraight j.castSucc) ∧ .mk L = x) ∧
        (∀ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) →
          HomotopyClass.sublinkHom (Fin.last n).succAboveEmb (.mk L) = 1 ∧
          ∃ w, IsLastStringClass L (e w)) ∧
        (∀ (L L' : DiscStringLink p) (w w' w'' : FreeGroup (Fin n)),
          (∀ j : Fin n, L.IsStraight j.castSucc) →
          (∀ j : Fin n, L'.IsStraight j.castSucc) →
          IsLastStringClass L (e w) → IsLastStringClass L' (e w') →
          IsLastStringClass (L.stack L') (e w'') →
          ReducedFreeGroup.mk _ w'' = ReducedFreeGroup.mk _ w * ReducedFreeGroup.mk _ w') ∧
        ∃ Φ : MonoidHom.mker (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) ≃*
            ReducedFreeGroup (Fin n),
          (∀ (L : DiscStringLink p) (w : FreeGroup (Fin n)) h,
            (∀ j : Fin n, L.IsStraight j.castSucc) →
            IsLastStringClass L (e w) → Φ ⟨.mk L, h⟩ = ReducedFreeGroup.mk _ w) ∧
          (∃ (S : GroupExtension (ReducedFreeGroup (Fin n)) (HomotopyClass p)ˣ
              (HomotopyClass ((Fin.last n).succAboveEmb.trans p))ˣ) (T : S.Splitting),
            (∀ w, (S.inl w : HomotopyClass p) = (Φ.symm w).1) ∧
            S.rightHom =
              Units.map (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) ∧
            ∀ τ, (T τ : HomotopyClass p) = s τ) ∧
          ∃ (φ : (HomotopyClass ((Fin.last n).succAboveEmb.trans p))ˣ →*
              MulAut (ReducedFreeGroup (Fin n)))
            (Ψ : SemidirectProduct (ReducedFreeGroup (Fin n))
              (HomotopyClass ((Fin.last n).succAboveEmb.trans p))ˣ φ ≃* HomotopyClass p),
            (∀ w, Ψ (.inl w) = (Φ.symm w).1) ∧ ∀ τ, Ψ (.inr τ) = s τ) ∧
    (∀ q : Fin 1 ↪ openDisc, Subsingleton (HomotopyClass q)) ∧
    IsIteratedReducedFreeSemidirect (n + 1) (HomotopyClass p) ∧
    Nonempty (ReducedFreeGroup (Fin 1) ≃* Multiplicative ℤ) :=
  sorry

end DiscStringLink
