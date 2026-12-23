import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Endomorphisms
import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.SelfProduct
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The additive and the Karoubian envelope of the diagrammatic category

The additive envelope of the diagrammatic Bott–Samelson category consists of the formal finite
direct sums of its objects, and the Karoubian envelope of this contains their direct summands. In
both `B_s ⊗ B_s` is a direct sum of `B_s(1)` and `B_s(-1)`, and the endomorphisms of the unit object
are the scalars whenever they are in the category itself.
-/

noncomputable section

open Module CategoryTheory Limits Idempotents CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

/-- The image of `B_s ⊗ B_s` under an additive functor is a direct sum of those of `B_s(1)` and
`B_s(-1)`. -/
theorem exists_isBilimit_square_map {C : Type*} [Category* C] [Preadditive C]
    (F : DiagrammaticBottSamelsonCategory P cs hb hd ⥤ C) [F.Additive] (s : B) :
    ∃ b : BinaryBicone (F.obj (DiagrammaticBottSamelsonCategory.mk [s] 1))
        (F.obj (DiagrammaticBottSamelsonCategory.mk [s] (-1))),
      b.pt = F.obj (DiagrammaticBottSamelsonCategory.mk [s, s] 0) ∧ Nonempty b.IsBilimit := by
  obtain ⟨b, hb, ⟨h1⟩⟩ := exists_isBilimit_square (cs := cs) (hb := hb) (hd := hd) s
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  exact ⟨F.mapBinaryBicone b, congrArg F.obj hb, ⟨isBinaryBilimitOfPreserves F h1⟩⟩

/-- In the Karoubian envelope of the additive envelope `B_s ⊗ B_s` is a direct sum of `B_s(1)` and
`B_s(-1)`. -/
theorem exists_isBilimit_square_karoubi (s : B) :
    ∃ b : BinaryBicone
        ((Mat_.embedding (DiagrammaticBottSamelsonCategory P cs hb hd) ⋙ toKaroubi _).obj
          (DiagrammaticBottSamelsonCategory.mk [s] 1))
        ((Mat_.embedding (DiagrammaticBottSamelsonCategory P cs hb hd) ⋙ toKaroubi _).obj
          (DiagrammaticBottSamelsonCategory.mk [s] (-1))),
      b.pt = (Mat_.embedding (DiagrammaticBottSamelsonCategory P cs hb hd) ⋙ toKaroubi _).obj
        (DiagrammaticBottSamelsonCategory.mk [s, s] 0) ∧ Nonempty b.IsBilimit :=
  exists_isBilimit_square_map _ s

/-- In the Karoubian envelope of the additive envelope every endomorphism of the unit object is a
scalar multiple of the identity, under the conditions under which this holds in the category. -/
theorem exists_eq_map_smul_id [Finite W] (hB : Nat.card B = 2 ∨ Nat.card B = 3)
    (h3 : ∀ s t : B, M s t ≤ 3)
    (hϖ : ∀ s t : B, s ≠ t → ∃ ϖ : Dual k h, ϖ (P.coroot s) = 0 ∧ ϖ (P.coroot t) = 1)
    (φ : End ((Mat_.embedding (DiagrammaticBottSamelsonCategory P cs hb hd) ⋙ toKaroubi _).obj
      (DiagrammaticBottSamelsonCategory.mk [] 0))) :
    ∃ t : k, φ = (Mat_.embedding (DiagrammaticBottSamelsonCategory P cs hb hd) ⋙
      toKaroubi _).map (t • 𝟙 _) := by
  obtain ⟨ψ, rfl⟩ := (Mat_.embedding (DiagrammaticBottSamelsonCategory P cs hb hd) ⋙
    toKaroubi _).map_surjective φ
  obtain ⟨t, rfl⟩ := exists_eq_smul_id_of_le_three hB h3 hϖ ψ
  exact ⟨t, rfl⟩

end ComplementaryLemmas.DiagrammaticUnit
