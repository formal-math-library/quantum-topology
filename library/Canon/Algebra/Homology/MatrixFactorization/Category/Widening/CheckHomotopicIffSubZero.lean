import Canon.Algebra.Homology.MatrixFactorization.Category

universe v u

open CategoryTheory

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

/-- Two homomorphisms of factorizations `f g : M → N` are homotopic exactly when `f - g` is
homotopic to `0`: a homotopy `h` with `f - g = h d_M + d_N h` is a homotopy from `f - g` to `0`,
and conversely.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-homotopy-category-of-matrix-factorizations. -/
theorem homotopic_iff_homotopic_sub_zero {M N : MatrixFactorization.{v} R w} (f g : M ⟶ N) :
    homotopic f g ↔ homotopic (f - g) 0 := by
  have e₀ : (f - g).hom.f₀ - (0 : M ⟶ N).hom.f₀ = f.hom.f₀ - g.hom.f₀ := by
    change (f - g).hom.f₀ - 0 = _
    rw [sub_zero]
    exact (sub_eq_add_neg _ _).symm
  have e₁ : (f - g).hom.f₁ - (0 : M ⟶ N).hom.f₁ = f.hom.f₁ - g.hom.f₁ := by
    change (f - g).hom.f₁ - 0 = _
    rw [sub_zero]
    exact (sub_eq_add_neg _ _).symm
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨h.h₀, h.h₁, e₀.trans h.eq₀, e₁.trans h.eq₁⟩⟩
  · rintro ⟨h⟩
    exact ⟨⟨h.h₀, h.h₁, e₀.symm.trans h.eq₀, e₁.symm.trans h.eq₁⟩⟩

/-- Two homomorphisms of factorizations `f g : M → N` have the same image in HMF^all_w exactly when
`f - g` is homotopic to `0`, i.e. lies in the ideal of null-homotopic homomorphisms.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-homotopy-category-of-matrix-factorizations. -/
theorem functor_map_eq_iff_homotopic_sub_zero {M N : MatrixFactorization.{v} R w}
    (f g : M ⟶ N) :
    (Quotient.functor homotopic).map f = (Quotient.functor homotopic).map g ↔
      homotopic (f - g) 0 :=
  (Quotient.functor_map_eq_iff _ f g).trans (homotopic_iff_homotopic_sub_zero f g)

end MatrixFactorization
