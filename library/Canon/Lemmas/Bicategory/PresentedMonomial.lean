import Canon.Lemmas.Bicategory.PresentedCharacter

/-!
# Coefficients of monomials of layers

Values of `PresentedBicategory.monomialCoeff` on the unit, on a layer, on a power of a layer
and on a product of two layers.  They tell apart combinations of layered diagrams.
-/

universe u₂ u₃ u₄

namespace PresentedBicategory

variable {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]

open Classical in
/-- The coefficient of a monomial in the unit. -/
theorem monomialCoeff_one (w : List (Layer L G)) :
    monomialCoeff k w (1 : PreCell k L G) = if w = [] then 1 else 0 := by
  have h := monomialCoeff_prod (k := k) w ([] : List (Layer L G))
  simp only [List.map_nil, List.prod_nil] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

open Classical in
/-- The coefficient of a monomial in a power of a layer. -/
theorem monomialCoeff_ι_pow (w : List (Layer L G)) (l : Layer L G) (n : ℕ) :
    monomialCoeff k w (FreeAlgebra.ι k l ^ n) = if w = List.replicate n l then 1 else 0 := by
  have h := monomialCoeff_prod (k := k) w (List.replicate n l)
  rw [List.map_replicate, List.prod_replicate] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

open Classical in
/-- The coefficient of a monomial in a layer. -/
theorem monomialCoeff_ι (w : List (Layer L G)) (l : Layer L G) :
    monomialCoeff k w (FreeAlgebra.ι k l) = if w = [l] then 1 else 0 := by
  have h := monomialCoeff_ι_pow (k := k) w l 1
  simpa using h

open Classical in
/-- The coefficient of a monomial in a product of two layers. -/
theorem monomialCoeff_ι_mul_ι (w : List (Layer L G)) (l l' : Layer L G) :
    monomialCoeff k w (FreeAlgebra.ι k l * FreeAlgebra.ι k l') =
      if w = [l, l'] then 1 else 0 := by
  have h := monomialCoeff_prod (k := k) w [l, l']
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

end PresentedBicategory
