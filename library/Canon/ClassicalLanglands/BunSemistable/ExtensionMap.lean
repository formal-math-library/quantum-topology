/-
Torsors over an extension of the base field.
-/
import Canon.ClassicalLanglands.Torsor
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Torsors over an extension of the base field

Let `G = Spec H` be a group over a field `k` and `K` a field over `k`. A torsor under `G_K` on a
scheme over `K` is the inverse image of a torsor under `G` on a scheme over `k` if it has an
equivariant map to it.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsInverseImage P Q f`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (K : Type u) [Field K]
  [Algebra k K]

/-- The projection `G_K ⟶ G` to `G = Spec H` from its change of base to the field `K`. -/
def extensionProj :
    (Over.map (Spec (.of K) ↘ Spec (.of k))).obj
        ((Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K))) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      simp)

variable {k H K}

/-- The torsor `P` under `G_K` over the field `K` is the **inverse image** of the torsor `Q` under
`G` over `k` along a map `f` of schemes: there is a map `P ⟶ Q` over `f` that is equivariant along
`G_K ⟶ G`. -/
def IsInverseImage {Y' : Over (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K))) Y')
    (Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
    (f : Y'.left ⟶ Y.left) : Prop :=
  ∃ q : (Over.map (Spec (.of K) ↘ Spec (.of k))).obj P.tot ⟶ Q.tot,
    q.left ≫ Q.proj.left = P.proj.left ≫ f ∧
      (Over.map _).map P.act ≫ q = lift ((Over.map _).map (fst _ _) ≫ q)
        ((Over.map _).map (snd _ _) ≫ extensionProj k H K) ≫ Q.act

end AlgebraicGeometry.SchemeTorsor

end
