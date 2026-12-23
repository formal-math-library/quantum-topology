/-
Lists of contacts with the same Gauss word are joined by moves.
-/
import Canon.Lemmas.Braid.MarkedWord.Split
import Canon.Lemmas.Braid.MarkedWord.SplitForm

/-!
# The Gauss word determines the contacts up to moves

`Braid.MarkedWord.Data.IsMoveClosed.rel_of_gauss`: an equivalence relation on the pairs "list of
contacts, permutation" that is closed under the six moves relates any two valid pairs whose
Gauss words differ by a rotation and a renumbering of the marks.
-/

namespace Braid

namespace MarkedWord

namespace Data

variable {n n' k : ℕ}

/-- Valid lists of contacts whose Gauss words differ by a rotation and a renumbering of the
marks are related by every equivalence relation that is closed under the six moves. -/
theorem IsMoveClosed.rel_of_gauss {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (d : Data n k) (d' : Data n' k) (k₀ : Fin n) (k₀' : Fin n')
    (hd : d.Valid k₀) (hd' : d'.Valid k₀')
    (hg : ∃ σ : Equiv.Perm (Fin k), d'.gauss k₀' ~r (d.gauss k₀).map σ) :
    R ⟨n, d⟩ ⟨n', d'⟩ := by
  obtain ⟨m, e, x₀, he, hs, hge, hde⟩ := hR.exists_isSplit d k₀ hd
  obtain ⟨m', e', x₀', he', hs', hge', hde'⟩ := hR.exists_isSplit d' k₀' hd'
  obtain ⟨σ, hσ⟩ := hg
  have h := hR.rel_of_isSplit e e' x₀ x₀' he he' hs hs'
    ⟨σ, hge'.trans (hσ.trans (hge.symm.map σ))⟩
  exact hR.equiv.trans hde (hR.equiv.trans h (hR.equiv.symm hde'))

end Data

end MarkedWord

end Braid
