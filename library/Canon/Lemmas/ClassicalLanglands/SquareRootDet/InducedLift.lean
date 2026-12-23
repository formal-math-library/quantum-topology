import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedLift

/-!
# Arrows of the fibre of `Bun_B → Bun_T` lift to the induced bundles

Forgetting the induced torsors is fully faithful on `Bun_{N,F}`.

## Main statements

* `HopfAlgebra.BorelTorus.existsUnique_bunFibreInduced_lift`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands
open scoped MonObj TensorProduct

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} {C : Over (Spec (CommRingCat.of k))}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hinj hr

/-- Forgetting the induced bundles is fully faithful on `Bun_{N,F}`: its arrows are those of
`B`-bundles over `F`. -/
theorem existsUnique_bunFibreInduced_lift {F : SchemeTorsor P.torusGroup C}
    {x y : P.BunFibreInduced F} (ψ : x.snd ⟶ y.snd) : ∃! f : x ⟶ y, f.snd = ψ := by
  obtain ⟨a, b, i⟩ := x
  obtain ⟨a', b', i'⟩ := y
  let j : a.bundle ≅ b.bundle := i
  let j' : a'.bundle ≅ b'.bundle := i'
  obtain ⟨f, hf, huniq⟩ := existsUnique_bunInduced_lift hinj hr
    (j.hom ≫ ψ.bundle ≫ j'.inv : a.bundle ⟶ a'.bundle)
  have hw : f.bundle ≫ j'.hom = j.hom ≫ ψ.bundle := by simp [hf]
  refine ⟨⟨f, ψ, hw⟩, rfl, ?_⟩
  rintro ⟨g, ψ', hg⟩ rfl
  have hg' : g.bundle ≫ j'.hom = j.hom ≫ ψ'.bundle := hg
  obtain rfl := huniq g (by
    show g.bundle = j.hom ≫ ψ'.bundle ≫ j'.inv
    rw [← reassoc_of% hg', j'.hom_inv_id, Category.comp_id])
  rfl

end HopfAlgebra.BorelTorus
