import Canon.Jacobi.Wheeling
import Canon.Jacobi.SymmetrizationAt
import Canon.Jacobi.Product

/-!
# The Wheeling theorem: statements

The composite of the wheeling map of the algebra of open Jacobi diagrams with the symmetrization
map to the algebra of closed diagrams is an isomorphism of algebras. For the diagrams of links
with two components, the same composite at one component is an isomorphism of modules over these
algebras.
-/

namespace Jacobi

/-- The Wheeling theorem. Let `k` be a field of characteristic zero, `B` the algebra of open
Jacobi diagrams over `k` with the disjoint union as product, and `C` the algebra of Jacobi
diagrams on an oriented circle with the connected sum as product. Let `∂_Ω : B → B` be the
wheeling map and `χ : B → C` the symmetrization map. Then `χ ∘ ∂_Ω : B → C` is a linear
bijection that carries the disjoint union of any two elements to the connected sum of their
images.

Catalogue: qt-thm-wheeling-theorem
First proved or stated (we believe): Kontsevich (1997), Deformation quantization of Poisson manifolds [expanded by Andler, Dvorsky, Sahi, Mochizuki]; Hinich, Vaintrob (2000), Cyclic operads and algebra of chord diagrams; Bar-Natan, Le, Thurston (2003), Two applications of elementary knot theory to Lie algebras and Vassiliev invariants [Theorem 2, also Thurston's 2000 thesis]. -/
theorem wheeling_theorem (k : Type*) [Field k] [CharZero k] :
    Function.Bijective
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) ∘ₗ
          wheelingMap k () (Or.inl rfl)) ∧
      ∀ x y : OpenSpace k,
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl)
              (TangleSpace.union k _ () (Or.inl rfl) x y))
          = TangleSpace.connSum k _ () (Or.inr rfl)
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) x))
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) y)) :=
  sorry

/-- The Wheeling theorem for the diagrams of links with two components `x = 0` and `y = 1`. Let
`k` be a field of characteristic zero, `B(x, y)` the space of open Jacobi diagrams over `k` with
legs coloured by `x` and `y`, subject to the link relations, and `C(x | y)` the space of
diagrams in which the legs of colour `x` lie on an oriented circle and the legs of colour `y`
stay free. Let `(∂_Ω)_x` be the wheeling map of `B(x, y)` acting through the legs of colour `x`,
`χ_x : B(x, y) → C(x | y)` the symmetrization map that places the legs of colour `x` on the
circle, and `Φ = χ ∘ ∂_Ω : B → C` the map of the Wheeling theorem, from open diagrams to diagrams
on a circle. Then `Φ_x = χ_x ∘ (∂_Ω)_x` is a linear bijection that carries the action of `B` on
`B(x, y)` by disjoint union at the colour `x` to the action of `C` on `C(x | y)` by connected sum
along the circle `x`: `Φ_x (b ⊔ u) = Φ b # Φ_x u`.

Catalogue: qt-thm-wheeling-theorem-2
First proved or stated (we believe): Chmutov, Duzhin, Mostovoy (2012), Introduction to Vassiliev Knot Invariants [statement, proof left to the reader]; Thurston (2000), Wheeling: A Diagrammatic Analogue of the Duflo Isomorphism [method]; Bar-Natan, Le, Thurston (2003), Two applications of elementary knot theory to Lie algebras and Vassiliev invariants [method]. -/
theorem wheeling_theorem_module (k : Type*) [Field k] [CharZero k] :
    Function.Bijective
        (symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
          ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
          (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) ∘ₗ
          wheelingMap k (0 : Fin 2) (Or.inr rfl)) ∧
      ∀ (b : OpenSpace k)
        (u : TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]),
        symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
            ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
            (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
            (wheelingMap k (0 : Fin 2) (Or.inr rfl)
              (TangleSpace.union k _ (0 : Fin 2) (Or.inr rfl) b u))
          = TangleSpace.connSum k _ (0 : Fin 2) (Or.inr rfl)
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) b))
              (symmetrizationAt k (0 : Fin 2)
                ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
                ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
                (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
                (wheelingMap k (0 : Fin 2) (Or.inr rfl) u)) :=
  sorry

end Jacobi
