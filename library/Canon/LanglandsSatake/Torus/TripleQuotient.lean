import Canon.LanglandsSatake.Torus.TwistedQuotient

/-!
# The points of the threefold convolution Grassmannian of a torus

The rational points of `LT ×^{L⁺T} LT ×^{L⁺T} Gr_T` are the triples of two loops and a point of
`Gr_T`, an arc passing from each loop to what stands to its right.

## Main definitions

* `LanglandsSatake.Torus.TriplePoints`: the points of `LT ×^{L⁺T} LT ×^{L⁺T} Gr_T`.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

variable (k M) in
/-- The relation `(g₁, g₂, z) ~ (g₁ h₁, h₁⁻¹ g₂ h₂, h₂⁻¹ z)`, `h₁` and `h₂` arcs, on triples of
two loops and a point. -/
def tripleSetoid : Setoid (Loop k M × Loop k M × TorusGrassmannianPoints k M) where
  r p q := ∃ h₁ ∈ arcs k M, ∃ h₂ ∈ arcs k M,
    q.1 = p.1 * h₁ ∧ q.2.1 = h₁⁻¹ * p.2.1 * h₂ ∧ q.2.2 = translate h₂⁻¹ p.2.2
  iseqv :=
    { refl := fun p => ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm,
        by rw [inv_one, one_mul, mul_one],
        (translate_of_mem (by rw [inv_one]; exact one_mem _) _).symm⟩
      symm := fun ⟨h₁, hh₁, h₂, hh₂, e₁, e₂, e₃⟩ => ⟨h₁⁻¹, inv_mem hh₁, h₂⁻¹, inv_mem hh₂,
        by rw [e₁, mul_inv_cancel_right],
        by rw [e₂, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
          mul_inv_cancel_right],
        by rw [e₃, inv_inv, translate_translate, mul_inv_cancel,
          translate_of_mem (one_mem _)]⟩
      trans := fun ⟨h₁, hh₁, h₂, hh₂, e₁, e₂, e₃⟩ ⟨h₁', hh₁', h₂', hh₂', e₁', e₂', e₃'⟩ =>
        ⟨h₁ * h₁', mul_mem hh₁ hh₁', h₂ * h₂', mul_mem hh₂ hh₂', by rw [e₁', e₁, mul_assoc],
          by simp only [e₂', e₂, mul_inv_rev, mul_assoc],
          by rw [e₃', e₃, translate_translate, mul_inv_rev]⟩ }

variable (k M) in
/-- The rational points of the threefold convolution Grassmannian
`LT ×^{L⁺T} LT ×^{L⁺T} Gr_T`.

See more: zhu-intro-affine-grassmannians p.13
Convention: only the rational points are formed, which make up the reduced ind-scheme; its points in other algebras are not. -/
def TriplePoints : Type u :=
  Quotient (tripleSetoid k M)

namespace TriplePoints

/-- The class of two loops and a point. -/
def mk (g₁ g₂ : Loop k M) (z : TorusGrassmannianPoints k M) : TriplePoints k M :=
  Quotient.mk _ (g₁, g₂, z)

theorem induction {motive : TriplePoints k M → Prop} (h : ∀ g₁ g₂ z, motive (mk g₁ g₂ z))
    (q : TriplePoints k M) : motive q :=
  Quotient.ind (fun p => h p.1 p.2.1 p.2.2) q

end TriplePoints

end LanglandsSatake.Torus

end
