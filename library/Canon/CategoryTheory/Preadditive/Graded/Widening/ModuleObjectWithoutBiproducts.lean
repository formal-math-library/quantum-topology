import Canon.CategoryTheory.Preadditive.Graded

open CategoryTheory Limits

namespace CategoryTheory.PreadditiveGradedWidening.ModuleObjectPreadditive

/-- The object of `SingleObj ℚ` with `ℤ` acting through the unique ring map `ℤ → End ⋆ = ℚ`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.1, unnumbered (the notion probed; the instance is
not printed).
Catalogue: qt-def-module-object-in-a-category. -/
def intModule : ModuleObject ℤ (SingleObj ℚ) :=
  ⟨SingleObj.star ℚ, Int.castRingHom _⟩

/-- The action of the instance is not zero: `2` acts as `2 ∈ ℚ`, not as `0`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.1, unnumbered.
Catalogue: qt-def-module-object-in-a-category. -/
theorem intModule_act_two : intModule.act 2 = (2 : ℚ) ∧ intModule.act 2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · change ((2 : ℤ) : End (SingleObj.star ℚ)) = (2 : ℚ)
    rw [show ((2 : ℤ) : End (SingleObj.star ℚ)) = 𝟙 _ + 𝟙 _ by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, Int.cast_add, Int.cast_one]; rfl]
    change (1 : ℚ) + 1 = 2
    norm_num
  · intro h
    change ((2 : ℤ) : End (SingleObj.star ℚ)) = 0 at h
    rw [show ((2 : ℤ) : End (SingleObj.star ℚ)) = 𝟙 _ + 𝟙 _ by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, Int.cast_add, Int.cast_one]; rfl] at h
    change (1 : ℚ) + 1 = 0 at h
    norm_num at h

/-- The source's standing assumption fails of the instance: `SingleObj ℚ` is not additive, having
no finite biproducts (they would give a zero object, and `𝟙 ⋆ = 1 ≠ 0` in `ℚ`).
See more: Rouquier, 2-Kac–Moody algebras, §2.2.1, unnumbered.
Catalogue: qt-def-module-object-in-a-category. -/
theorem not_hasFiniteBiproducts : ¬ HasFiniteBiproducts (SingleObj ℚ) := fun _ => by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := SingleObj ℚ)
  exact (zero_ne_one : (0 : ℚ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))

/-- Both facts together: a module object in `SingleObj ℚ`, which is not additive.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.1, unnumbered.
Catalogue: qt-def-module-object-in-a-category. -/
theorem moduleObject_without_biproducts :
    Nonempty (ModuleObject ℤ (SingleObj ℚ)) ∧ ¬ HasFiniteBiproducts (SingleObj ℚ) :=
  ⟨⟨intModule⟩, not_hasFiniteBiproducts⟩

end CategoryTheory.PreadditiveGradedWidening.ModuleObjectPreadditive
