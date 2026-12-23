/-
Link-homotopy classes of string links form a group: statement.
-/
import Canon.Knot.DiscStringLink.HomotopyClass

/-!
# Link-homotopy classes of string links form a group

* `DiscStringLink.exists_group_homotopyClass`: stacking makes the link-homotopy classes of string
  links with `n` components a group.
-/

namespace DiscStringLink

/-- **Link-homotopy classes of string links form a group** (Habegger and Lin).  Let `n ≥ 1` and
let `p` be distinct points of the open unit disc.  Link homotopy is an equivalence relation on
the string links over `p`, the class of a stack depends only on the classes of its two factors,
and the induced product makes the classes a group whose identity is the class of the trivial
string link.  So every class has a two-sided inverse.

Catalogue: qt-thm-w-link-homotopy-classes-of-string-links-form-a-gro
First proved or stated (we believe): Habegger, Lin (1990), The classification of links up to link-homotopy. -/
theorem exists_group_homotopyClass {n : ℕ} (hn : 1 ≤ n) (p : Fin n ↪ openDisc) :
    Equivalence
      (fun γ γ' : DiscStringLink p => LinkHomotopic (fun i => (p i : ℂ)) γ.curve γ'.curve) ∧
    (∀ γ₁ γ₂ δ₁ δ₂ : DiscStringLink p, LinkHomotopic (fun i => (p i : ℂ)) γ₁.curve γ₂.curve →
      LinkHomotopic (fun i => (p i : ℂ)) δ₁.curve δ₂.curve →
      LinkHomotopic (fun i => (p i : ℂ)) (γ₁.stack δ₁).curve (γ₂.stack δ₂).curve) ∧
    ∃ G : Group (HomotopyClass p),
      (∀ γ δ : DiscStringLink p, G.mul (.mk γ) (.mk δ) = .mk (γ.stack δ)) ∧
      G.one = .mk (trivial p) :=
  sorry

end DiscStringLink
