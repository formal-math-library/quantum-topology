/-
The number that an orbifold of a Reshetikhin–Turaev theory gives to the 3-sphere.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs

/-!
# The 3-sphere in an orbifold of a Reshetikhin–Turaev theory

The orbifold of a theory of a modular category by a simple datum gives the 3-sphere the number
`φ⁴ tr ψ⁴ / r`, the inverse of the root of the dimension of the category of bimodules with
crossings, where the theory itself gives it `1 / r`.

## Main results

* `DefectTQFT.OrbifoldRTTheory.unit_map_sphere`: the number of the 3-sphere.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB

noncomputable section

universe v u

namespace DefectTQFT.OrbifoldRTTheory

/-- **The number of the 3-sphere** in the orbifold by a simple datum is `φ⁴ tr ψ⁴ / r`. -/
theorem unit_map_sphere {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : TensorCat.IsModular k θ) {r : k} (hr : r ^ 2 = TensorCat.premodularDim k θ)
    {D : SpecialOrbifoldDatum k θ} (hD : D.IsSimple) {Z : RTTheory k θ r}
    (O : OrbifoldRTTheory D Z) :
    O.unit.hom ≫ O.map (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ≫ O.unit.inv =
      (D.sqrtDim r)⁻¹ • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨_, _, _, θ', -, -, hM, -, hsq, -, ⟨Z'⟩, h⟩ :=
    orbifold_reshetikhinTuraev_isReshetikhinTuraev_proved θ hC r hr D hD
  obtain ⟨e, hn, -, hu⟩ := ((h Z Z').2 O).2
  let f : O.obj ExtendedSurface.empty ≅ Z'.obj DecoratedSurface.empty := e ExtendedSurface.empty
  have hu' : O.unit.hom ≫ f.hom = Z'.unit.hom := hu
  have hi : O.unit.inv = f.hom ≫ Z'.unit.inv := by
    rw [← cancel_epi O.unit.hom, Iso.hom_inv_id, ← Category.assoc, hu', Iso.hom_inv_id]
  have hn' : O.map (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ≫ f.hom =
      f.hom ≫ Z'.map (DecoratedCobordism.plain (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) := hn _
  rw [← FurtherProofs.Orbifold.map_plain_sphere hM hsq Z', hi, ← Category.assoc (O.map _), hn',
    Category.assoc, ← Category.assoc O.unit.hom, hu']

end DefectTQFT.OrbifoldRTTheory

end
