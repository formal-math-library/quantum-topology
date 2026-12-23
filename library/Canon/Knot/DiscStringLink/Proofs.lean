/-
Link-homotopy classes of string links form a group: proof.
-/
import Canon.Knot.DiscStringLink.Statements
import Canon.Lemmas.LinkHomotopy.Inverse

/-!
# Link-homotopy classes of string links form a group: proof

Proof of `DiscStringLink.exists_group_homotopyClass`.
-/

namespace DiscStringLink

/-- The link-homotopy classes form a group, the inverse of a class being the class of the string
link turned upside down.

Route: the source refers to Habegger and Lin, who show that every string link is link-homotopic to a
pure braid.  A link homotopy of all strands but one that ends in vertical strands extends to the
last one, `LinkHomotopy.OtherHomotopy.exists_extension`; hence, by induction on the number of
strands, every configuration of paths is link-homotopic to a monotone one, a continuous pure braid,
`LinkHomotopy.Config.exists_isMonotone_homotopic`, and such a braid is inverted by its reflection.
Departure: their split exact sequence, whose kernel is a reduced free group, is not needed for the
group property. -/
theorem exists_group_homotopyClass_proved {n : ℕ} (_hn : 1 ≤ n) (p : Fin n ↪ openDisc) :
    Equivalence
      (fun γ γ' : DiscStringLink p => LinkHomotopic (fun i => (p i : ℂ)) γ.curve γ'.curve) ∧
    (∀ γ₁ γ₂ δ₁ δ₂ : DiscStringLink p, LinkHomotopic (fun i => (p i : ℂ)) γ₁.curve γ₂.curve →
      LinkHomotopic (fun i => (p i : ℂ)) δ₁.curve δ₂.curve →
      LinkHomotopic (fun i => (p i : ℂ)) (γ₁.stack δ₁).curve (γ₂.stack δ₂).curve) ∧
    ∃ G : Group (HomotopyClass p),
      (∀ γ δ : DiscStringLink p, G.mul (.mk γ) (.mk δ) = .mk (γ.stack δ)) ∧
      G.one = .mk (trivial p) :=
  ⟨(setoid p).iseqv, fun _ _ _ _ h h' => linkHomotopic_stack h h',
    groupOfIsUnit LinkHomotopy.isUnit_homotopyClass, fun _ _ => rfl, rfl⟩

end DiscStringLink
