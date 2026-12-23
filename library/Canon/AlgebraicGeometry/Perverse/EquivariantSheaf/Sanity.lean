import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.ModuleFamilies

noncomputable section

open CategoryTheory ComplementaryLemmas ComplementaryLemmas.ModuleFamilies

namespace ComplementaryLemmas.EquivariantSheafSanity

/-- The sign `−1` on the stalks of a family of modules. -/
def signIso (X : Type) : 𝟭 (X → LargeModule ℚ) ≅ 𝟭 (X → LargeModule ℚ) :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun _ =>
    { hom := LargeModule.ofHom (-LinearMap.id)
      inv := LargeModule.ofHom (-LinearMap.id)
      hom_inv_id := LargeModule.hom_ext (LinearMap.ext fun v => neg_neg v)
      inv_hom_id := LargeModule.hom_ext (LinearMap.ext fun v => neg_neg v) })
    fun φ => funext fun x => LargeModule.hom_ext (LinearMap.ext fun v =>
      (map_neg (LargeModule.hom (φ x)) v).symm)

/-- Families of vector spaces with the sign `−1` in the identification of the inverse image along
the identity. -/
def signedFormalism : ShriekSheafFormalism.{1} Type :=
  { formalism ℚ with pullId := fun X => signIso X }

/-- Non-instance: with a sign in `𝟙^* ≅ 𝟭` the inverse images are not coherent. -/
theorem not_isCoherent_signedFormalism : ¬ ShriekSheafFormalism.IsCoherent signedFormalism := by
  intro h
  have h₁ : (-1 : ℚ) = 1 := LinearMap.congr_fun (congrArg LargeModule.hom (congrFun
    (h.coherentPullback.pullComp_id_left (𝟙 PUnit.{1}) (fun _ => LargeModule.of ℚ ℚ)) PUnit.unit)) (1 : ℚ)
  norm_num at h₁

end ComplementaryLemmas.EquivariantSheafSanity

end
