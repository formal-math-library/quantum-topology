/-
Splittings of maps in a triangulated category, seen by a functor.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Splittings seen by a functor

The first map of a triangle is a split epimorphism if the second map vanishes and a split
monomorphism if the third does.  Let moreover the source of `f : A ⟶ B` be the middle term of a
triangle `L ⟶ A ⟶ R` such that every non-zero map `L ⟶ B` is invertible.  If a functor kills `R`,
does not kill `B` and makes `f` an epimorphism, then `f` is a split epimorphism; dually for split
monomorphisms.

## Main results

* `CategoryTheory.Pretriangulated.isSplitEpi_mor₁`, `isSplitMono_mor₁`
* `CategoryTheory.Pretriangulated.isSplitEpi_of_epi_map`, `isSplitMono_of_mono_map`
-/

open CategoryTheory Category Limits

namespace CategoryTheory.Pretriangulated

variable {D : Type*} [Category D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The first map of a triangle whose second map is zero is a split epimorphism. -/
theorem isSplitEpi_mor₁ {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) (hg : g = 0) : IsSplitEpi f := by
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 Y)
    ((id_comp g).trans hg)
  exact IsSplitEpi.mk' ⟨s, hs.symm⟩

/-- The first map of a triangle whose third map is zero is a split monomorphism. -/
theorem isSplitMono_mor₁ {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) (hh : h = 0) : IsSplitMono f := by
  obtain ⟨e, he, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hh
  exact IsSplitMono.mk' ⟨e.hom ≫ biprod.fst, (assoc f e.hom _).symm.trans
    ((congrArg (· ≫ biprod.fst) he).trans biprod.inl_fst)⟩

variable {A : Type*} [Category A] [HasZeroMorphisms A] (H : D ⥤ A)

include H in
/-- A map is a split epimorphism if a non-zero functor value makes it one on a part of the
source. -/
theorem isSplitEpi_of_epi_map {L M R B : D} {i : L ⟶ M} {p : M ⟶ R} {δ : R ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang D) (f : M ⟶ B) (hL : ∀ a : L ⟶ B, a ≠ 0 → IsIso a)
    (hf : Epi (H.map f)) (hR : IsZero (H.obj R)) (hB : ¬IsZero (H.obj B)) : IsSplitEpi f := by
  have h : i ≫ f ≠ 0 := fun h => hB <| by
    obtain ⟨g, hg⟩ : ∃ g : R ⟶ B, f = p ≫ g := Triangle.yoneda_exact₂ _ hT f h
    have h0 : H.map f = 0 := by
      rw [hg, H.map_comp, hR.eq_of_src (H.map g) 0, comp_zero]
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (H.map f), h0, zero_comp, zero_comp]
  have := hL _ h
  exact IsSplitEpi.mk' ⟨inv (i ≫ f) ≫ i, by rw [assoc, IsIso.inv_hom_id]⟩

include H in
/-- A map is a split monomorphism if a non-zero functor value makes it one onto a part of the
target. -/
theorem isSplitMono_of_mono_map {L M R B : D} {i : L ⟶ M} {p : M ⟶ R} {δ : R ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang D) (f : B ⟶ M) (hR : ∀ a : B ⟶ R, a ≠ 0 → IsIso a)
    (hf : Mono (H.map f)) (hL : IsZero (H.obj L)) (hB : ¬IsZero (H.obj B)) : IsSplitMono f := by
  have h : f ≫ p ≠ 0 := fun h => hB <| by
    obtain ⟨g, hg⟩ : ∃ g : B ⟶ L, f = g ≫ i := Triangle.coyoneda_exact₂ _ hT f h
    have h0 : H.map f = 0 := by
      rw [hg, H.map_comp, hL.eq_of_tgt (H.map g) 0, zero_comp]
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (H.map f), h0, comp_zero, comp_zero]
  have := hR _ h
  exact IsSplitMono.mk' ⟨p ≫ inv (f ≫ p), by rw [← assoc, IsIso.hom_inv_id]⟩

end CategoryTheory.Pretriangulated
