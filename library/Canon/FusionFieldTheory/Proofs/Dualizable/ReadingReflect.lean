/-
Readings reflect equivalences of bimodule categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading

/-!
# Readings of equivalences

Bimodule categories are equivalent exactly when their readings are isomorphic, since a reading is
full and faithful on bimodule functors up to isomorphism. Hence a composite of two bimodule
categories is equivalent to every bimodule category whose reading is the composite of theirs.

* `FusionFieldTheory.Dualizable.TCReading.nonempty_iso_iff`: isomorphic readings.
* `FusionFieldTheory.Dualizable.TCReading.exists_composite_equivalence`: composites.
-/

namespace FusionFieldTheory.Dualizable.TCReading

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat

universe w w₁ v₁ u₁

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)
  {A C D : FinTensorCat.{w, w, w + 1} k}

/-- Two bimodule categories have isomorphic readings exactly when they are equivalent. -/
theorem nonempty_iso_iff {M N : FinBimodCat k C D} :
    Nonempty (R.one M ≅ R.one N) ↔ Nonempty (Bicategory.Equivalence M N) := by
  refine ⟨fun ⟨i⟩ => ?_, fun ⟨e⟩ => ⟨{
    hom := R.two e.hom
    inv := R.two e.inv
    hom_inv_id := by rw [← R.two_comp, ← R.two_id, R.two_eq_iff.2 ⟨e.unit.symm⟩]
    inv_hom_id := by rw [← R.two_comp, ← R.two_id, R.two_eq_iff.2 ⟨e.counit⟩] }⟩⟩
  obtain ⟨f, hf⟩ := R.exists_two i.hom
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (R.isIso_two_iff f).1 (hf ▸ inferInstance)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

/-- A bimodule category whose reading is the composite of the readings of two others is
equivalent to a composite of them. -/
theorem exists_composite_equivalence {M : FinBimodCat k A C} {N : FinBimodCat k C D}
    {Q : FinBimodCat k A D} (i : R.one M ≫ R.one N ≅ R.one Q) :
    ∃ Q' : FinBimodCat k A D, Nonempty (Composite M N Q') ∧
      Nonempty (Bicategory.Equivalence Q' Q) := by
  obtain ⟨Q', ⟨c⟩⟩ := exists_composite M N
  exact ⟨Q', ⟨c⟩, R.nonempty_iso_iff.1 ⟨(R.comp c).symm ≪≫ i⟩⟩

end FusionFieldTheory.Dualizable.TCReading
