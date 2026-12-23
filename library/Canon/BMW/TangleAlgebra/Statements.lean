import Canon.BMW.GenericRing
import Canon.BMW.MinusForm
import Canon.FurtherNotions.FramedTangleAlgebra

/-!
# The theorem of Morton and Wassermann

Over the generic ring the algebra of generators and relations is the algebra of framed tangles.
-/

open FurtherNotions

namespace BWMAlgebra

/-- Catalogue: qt-thm-w-mortonwassermann-bmw-algebra-over-the-generic-ri

The theorem of Morton and Wassermann.  Let `Λ` be the generic ring `ℤ[λ^±1, δ^±1, z]` modulo
`λ⁻¹ - λ = z (δ - 1)` and let `n ≥ 1`.  There is exactly one homomorphism of `Λ`-algebras from
the Birman–Wenzl–Murakami algebra `W_{n,Λ}` to the Kauffman tangle algebra `KT_{n,Λ}`, the algebra
of framed tangles in a box up to isotopy and Kauffman's local relations, that sends each `g i` to
`G i` and each `e i` to `E i`, and it is an isomorphism.
First proved or stated (we believe): Morton, Wassermann (1989), A basis for the Birman-Wenzl algebra. -/
theorem mortonWassermann_bijective (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : BWMAlgebra GenericRing GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n
        →ₐ[GenericRing]
          FramedTangleAlgebra GenericRing GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z n,
      (∀ i, f (g GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.G GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i ∧
        f (e GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.E GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i) ∧
      Function.Bijective f ∧
      ∀ f', (∀ i, f' (g GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.G GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i ∧
        f' (e GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z i) =
          FramedTangleAlgebra.E GenericRing.lam (GenericRing.delta : GenericRing)
            GenericRing.z i) → f' = f := sorry

end BWMAlgebra
