/-
Natural endomorphisms of twisted group categories in a reading are identities.
-/
import Canon.Lemmas.FusionFieldTheory.Pivotal.CoverDetection
import Canon.FusionFieldTheory.Proofs.Pivotal.ReadingRegular

/-!
# Natural endomorphisms of twisted group categories

In a reading of finite tensor categories in a bicategory, let endomorphisms of all `Vec_H`
commute with the graphs of the changes of group and with the two regular module categories. An
endomorphism of `Vec_G^ω` that commutes with them along the graphs of the tensor functors from
the `Vec_H` is then isomorphic to the identity.

* `FusionFieldTheory.Dualizable.TCReading.nonempty_iso_id_of_natural_twisted`: the statement.
-/

namespace FusionFieldTheory.Dualizable.TCReading

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat

universe w₁ v₁ u₁

variable {k : Type} [Field k] [IsAlgClosed k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : TCReading k B)

/-- An endomorphism of `Vec_G^ω` that commutes, along every graph of a tensor functor from a
`Vec_H`, with natural endomorphisms of these, is isomorphic to the identity. -/
theorem nonempty_iso_id_of_natural_twisted
    (hsurj : ∀ (H : Type) [Group H] [Finite H]
      (T : R.pt (gradedVect k H) ⟶ R.pt (gradedVect k H)), ∃ Z, Nonempty (R.one Z ≅ T))
    (S : ∀ (H : Type) [Group H] [Finite H], R.pt (gradedVect k H) ⟶ R.pt (gradedVect k H))
    (hgraph : ∀ {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K),
      Nonempty (S H ≫ R.one (homGraph f) ≅ R.one (homGraph f) ≫ S K))
    (hright : ∀ (H : Type) [Group H] [Finite H],
      Nonempty (𝟙 (R.pt (FinTensorCat.vect k)) ≫ R.one (vectRegular (gradedVect k H)) ≅
        R.one (vectRegular (gradedVect k H)) ≫ S H))
    (hleft : ∀ (H : Type) [Group H] [Finite H],
      Nonempty (S H ≫ R.one (regularVect (gradedVect k H)) ≅
        R.one (regularVect (gradedVect k H)) ≫ 𝟙 (R.pt (FinTensorCat.vect k))))
    {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ)
    (hsurjω : ∀ T : R.pt (VecG.finTensorCat k ω) ⟶ R.pt (VecG.finTensorCat k ω),
      ∃ Z, Nonempty (R.one Z ≅ T))
    (Sω : R.pt (VecG.finTensorCat k ω) ⟶ R.pt (VecG.finTensorCat k ω))
    (hcover : ∀ (H : Type) [Group H] [Finite H]
      (F : (gradedVect k H).carrier ⥤ (VecG.finTensorCat k ω).carrier) [F.Monoidal]
      (hF : IsRightExactLinear k F), IsTensorFunctor k F →
        Nonempty (S H ≫ R.one (graphBimod F hF) ≅ R.one (graphBimod F hF) ≫ Sω)) :
    Nonempty (Sω ≅ 𝟙 (R.pt (VecG.finTensorCat k ω))) := by
  obtain ⟨E, _, _, p, F, _, hF, -, hT, -, -, hdet⟩ := exists_cover_detects_regular ω
  exact R.nonempty_iso_id_of_detects (graphBimod F hF) hdet hsurjω
    (R.nonempty_iso_id_of_natural hsurj S hgraph hright hleft E) (hcover E F hF hT)

end FusionFieldTheory.Dualizable.TCReading
