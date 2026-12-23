import Canon.AlgebraicTopology.Theta.EndSpace

/-!
# E_k-monoidal structures on presheaves of spaces on `Θ_n`, recorded by deloopings

An E_k-monoidal structure on a presheaf of spaces `A` on `Θ_n` is recorded by a `k`-fold
delooping: a pointed univalent Segal sheaf on `Θ_{n+k}` whose spaces of `j`-endomorphisms of
the base point are path-connected for `j < k`, with `A` equivalent to its `k`-fold looping.
-/

universe u

open CategoryTheory Opposite

namespace CategoryTheory.Theta

variable {n : ℕ}

/-- An E_k-monoidal structure on `A`, recorded by its k-fold delooping `B^k A`: a pointed
(∞,n+k)-category `(B, x)` that is (k-1)-connected, that is, whose spaces `jEnd_B(x)` of
j-endomorphisms of the base point, `j < k`, are path-connected (for `j = 0`, the space of objects
`B(c_0)`), with `A ≃ Ω^k B^k A` in the homotopy category. For `k = 0`, a pointing of `A`.
Departure: Ayala and Francis define an E_k-monoidal (∞,n)-category as an algebra over the little
`k`-cubes in (∞,n)-categories, and `B^k` as the left adjoint of `Ω^k` on these algebras. Here no
such algebra occurs. The delooping is a datum in its place, and it is not proved that an algebra
has one or is determined by it. Nor is `A` itself asked to be an (∞,n)-category.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
structure EkMonoidalStructure (k : ℕ) (A : (Theta n)ᵒᵖ ⥤ TopCat.{u}) where
  /-- The delooping `B^k A`. -/
  deloop : (Theta (n + k))ᵒᵖ ⥤ TopCat.{u}
  /-- The base point of `B^k A`. -/
  basepoint : objects deloop
  /-- `B^k A` is an (∞,n+k)-category. -/
  isUnivalent : IsUnivalentSegalSheaf deloop
  /-- `B^k A` is (k-1)-connected: `jEnd(x)` is path-connected for the base point `x`, `j < k`. -/
  connected : ∀ (j : ℕ) (hj : j < k),
    PathConnectedSpace (endSpace deloop j (by omega) basepoint)
  /-- `A ≃ Ω^k B^k A`. -/
  iso : (levelwiseWeakEquivalences n).Q.obj A ≅
    (levelwiseWeakEquivalences n).Q.obj (iteratedLooping k deloop basepoint)

end CategoryTheory.Theta
