import Canon.CategoryTheory.Monoidal.Fusion.MoritaContext.Hopf

universe w v u u₁ v₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MoritaContext.Sanity

variable {B : Type u} [Bicategory.{w, v} B] (E : MoritaContext B)

/-- `F` is the source's diagram: `ε_J` on the right, `a` on `J̄J`, `d_J` on the left.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
theorem fourier_apply (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.fourier a = 𝟙 _ ⊗≫ E.J ◁ E.Jbar ◁ E.adj.unit ⊗≫ E.J ◁ a ▷ E.Jbar ⊗≫
      E.adj'.counit ▷ E.J ▷ E.Jbar ⊗≫ 𝟙 _ := by
  rw [MoritaContext.fourier, mateEquiv_apply']

/-- `F̂` is the mirror diagram: `e_J` on the right, `x` on `JJ̄`, `η_J` on the left.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
theorem fourierHat_apply (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.fourierHat x = 𝟙 _ ⊗≫ E.Jbar ◁ E.J ◁ E.adj'.unit ⊗≫ E.Jbar ◁ x ▷ E.J ⊗≫
      E.adj.counit ▷ E.Jbar ▷ E.J ⊗≫ 𝟙 _ := by
  rw [MoritaContext.fourierHat, mateEquiv_apply']

/-- `F(1_A) = ε_J ∘ d_J`, the cap-cup element of `B`.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
theorem fourier_id : E.fourier (𝟙 _) = E.adj'.counit ≫ E.adj.unit := by
  rw [MoritaContext.fourier, mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫
          ((E.J ≫ E.Jbar) ◁ E.adj.unit ≫ E.adj'.counit ▷ (E.J ≫ E.Jbar)) ⊗≫
            𝟙 _ := by
          bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- `F⁻¹(1_B) = e_J ∘ η_J`, the cap-cup element of `A`.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
theorem fourier_symm_id : E.fourier.symm (𝟙 _) = E.adj.counit ≫ E.adj'.unit := by
  rw [MoritaContext.fourier, mateEquiv_symm_apply']
  calc _ = 𝟙 _ ⊗≫
          (E.adj'.unit ▷ (E.Jbar ≫ E.J) ≫ (E.Jbar ≫ E.J) ◁ E.adj.counit) ⊗≫
            𝟙 _ := by
          bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- `F̂(1_B) = e_J ∘ η_J`.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
theorem fourierHat_id : E.fourierHat (𝟙 _) = E.adj.counit ≫ E.adj'.unit := by
  rw [MoritaContext.fourierHat, mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫
          ((E.Jbar ≫ E.J) ◁ E.adj'.unit ≫ E.adj.counit ▷ (E.Jbar ≫ E.J)) ⊗≫
            𝟙 _ := by
          bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- `F̂⁻¹(1_A) = ε_J ∘ d_J`.
Catalogue: qt-con-fourier-transform-between-the-endomorphism-algebras-a-end-jj. -/
theorem fourierHat_symm_id : E.fourierHat.symm (𝟙 _) = E.adj'.counit ≫ E.adj.unit := by
  rw [MoritaContext.fourierHat, mateEquiv_symm_apply']
  calc _ = 𝟙 _ ⊗≫
          (E.adj.unit ▷ (E.J ≫ E.Jbar) ≫ (E.J ≫ E.Jbar) ◁ E.adj'.counit) ⊗≫
            𝟙 _ := by
          bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- `S(1_A) = 1_A`: rotating the identity by two clicks returns it.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
theorem antipode_id : E.antipode (𝟙 _) = 𝟙 _ := by
  rw [MoritaContext.antipode, fourier_id, ← fourierHat_symm_id, Equiv.apply_symm_apply]

/-- `Ŝ(1_B) = 1_B`.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
theorem antipodeHat_id : E.antipodeHat (𝟙 _) = 𝟙 _ := by
  rw [MoritaContext.antipodeHat, fourierHat_id, ← fourier_symm_id, Equiv.apply_symm_apply]

/-- `F ∘ S = Ŝ ∘ F`: the Fourier transform intertwines the two antipodes.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
theorem fourier_antipode (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.fourier (E.antipode a) = E.antipodeHat (E.fourier a) :=
  rfl

/-- `S(a)` is the conjugate of `a` through the composite adjunction `J̄J ⊣ J̄J` (units
`e_J`, `ε_J`, counits `d_J`, `η_J`), i.e. `a` rotated by 180 degrees. -/
theorem antipode_eq_conjugateEquiv (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.antipode a = conjugateEquiv (E.adj'.comp E.adj) (E.adj'.comp E.adj) a := by
  rw [MoritaContext.antipode, MoritaContext.fourierHat, MoritaContext.fourier,
    mateEquiv_apply', mateEquiv_apply', conjugateEquiv_apply']
  dsimp only [Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit]
  bicategory

/-- `Ŝ(x)` is the conjugate of `x` through the composite adjunction `JJ̄ ⊣ JJ̄`. -/
theorem antipodeHat_eq_conjugateEquiv (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.antipodeHat x = conjugateEquiv (E.adj.comp E.adj') (E.adj.comp E.adj') x := by
  rw [MoritaContext.antipodeHat, MoritaContext.fourierHat, MoritaContext.fourier,
    mateEquiv_apply', mateEquiv_apply', conjugateEquiv_apply']
  dsimp only [Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit]
  bicategory

/-- `S` is antimultiplicative: `S(ab) = S(b) S(a)`, with `ab = b ≫ a`.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
theorem antipode_comp (a b : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.antipode (b ≫ a) = E.antipode a ≫ E.antipode b := by
  rw [antipode_eq_conjugateEquiv, antipode_eq_conjugateEquiv, antipode_eq_conjugateEquiv,
    conjugateEquiv_comp]

/-- `Ŝ` is antimultiplicative: `Ŝ(xy) = Ŝ(y) Ŝ(x)`, with `xy = y ≫ x`.
Catalogue: qt-con-antipodes-s-a-a-b-b-of-a-morita-context. -/
theorem antipodeHat_comp (x y : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.antipodeHat (y ≫ x) = E.antipodeHat x ≫ E.antipodeHat y := by
  rw [antipodeHat_eq_conjugateEquiv, antipodeHat_eq_conjugateEquiv,
    antipodeHat_eq_conjugateEquiv, conjugateEquiv_comp]

/-- `F(a ⋆ a') = F(a) ∘ F(a')`.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
theorem fourier_convMul (a a' : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.fourier (E.convMul a a') = E.fourier a' ≫ E.fourier a := by
  rw [MoritaContext.convMul, Equiv.apply_symm_apply]

/-- The cap-cup `e_J ∘ η_J` is a two-sided unit for `⋆` on `A`.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
theorem convMul_unit (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.convMul (E.adj.counit ≫ E.adj'.unit) a = a ∧
      E.convMul a (E.adj.counit ≫ E.adj'.unit) = a := by
  refine ⟨?_, ?_⟩ <;>
  · rw [MoritaContext.convMul, ← fourier_symm_id, Equiv.apply_symm_apply]
    simp only [Category.id_comp, Category.comp_id, Equiv.symm_apply_apply]

/-- `F̂(x ⋆ x') = F̂(x) ∘ F̂(x')`.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
theorem fourierHat_convMulHat (x x' : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.fourierHat (E.convMulHat x x') = E.fourierHat x' ≫ E.fourierHat x := by
  rw [MoritaContext.convMulHat, Equiv.apply_symm_apply]

/-- The cap-cup `ε_J ∘ d_J` is a two-sided unit for `⋆` on `B`.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
theorem convMulHat_unit (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.convMulHat (E.adj'.counit ≫ E.adj.unit) x = x ∧
      E.convMulHat x (E.adj'.counit ≫ E.adj.unit) = x := by
  refine ⟨?_, ?_⟩ <;>
  · rw [MoritaContext.convMulHat, ← fourierHat_symm_id, Equiv.apply_symm_apply]
    simp only [Category.id_comp, Category.comp_id, Equiv.symm_apply_apply]

/-- Müger's diagram for `a ⋆ b` (p. 44): the cup `ε_J` splits `J̄J` into two copies, `b` acts
on the first and `a` on the second (Müger's left, last in Mathlib's order), and the cap `d_J`
joins them again; `J̄ ◁ ε_J ▷ J` and `J̄ ◁ d_J ▷ J` are the Frobenius maps `w`, `w′` of
`J̄J`.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
theorem convMul_eq_diagram (a b : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.convMul a b = 𝟙 _ ⊗≫ E.Jbar ◁ E.adj.unit ▷ E.J ⊗≫ b ▷ (E.Jbar ≫ E.J) ⊗≫
      (E.Jbar ≫ E.J) ◁ a ⊗≫ E.Jbar ◁ E.adj'.counit ▷ E.J ⊗≫ 𝟙 _ := by
  rw [MoritaContext.convMul, Equiv.symm_apply_eq, MoritaContext.fourier, mateEquiv_apply',
    mateEquiv_apply', mateEquiv_apply']
  symm
  calc _ = 𝟙 _ ⊗≫ (E.J ≫ E.Jbar) ◁ E.adj.unit ⊗≫
        E.J ◁ (E.Jbar ◁ E.adj.unit ⊗≫ b ▷ E.Jbar :
          E.Jbar ≫ 𝟙 _ ⟶ (E.Jbar ≫ E.J) ≫ E.Jbar) ▷ (E.J ≫ E.Jbar) ⊗≫
        (E.J ≫ E.Jbar ≫ E.J) ◁ a ▷ E.Jbar ⊗≫
        ((E.J ≫ E.Jbar) ◁ (E.adj'.counit ▷ (E.J ≫ E.Jbar)) ≫
          E.adj'.counit ▷ (𝟙 _ ≫ E.J ≫ E.Jbar)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((E.J ≫ E.Jbar ≫ 𝟙 _) ◁ E.adj.unit ≫
        (E.J ◁ (E.Jbar ◁ E.adj.unit ⊗≫ b ▷ E.Jbar :
          E.Jbar ≫ 𝟙 _ ⟶ (E.Jbar ≫ E.J) ≫ E.Jbar)) ▷ (E.J ≫ E.Jbar)) ⊗≫
        (E.J ≫ E.Jbar ≫ E.J) ◁ a ▷ E.Jbar ⊗≫
        E.adj'.counit ▷ ((E.J ≫ E.Jbar) ≫ E.J ≫ E.Jbar) ⊗≫
        E.adj'.counit ▷ (E.J ≫ E.Jbar) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ E.J ◁ (E.Jbar ◁ E.adj.unit ⊗≫ b ▷ E.Jbar :
          E.Jbar ≫ 𝟙 _ ⟶ (E.Jbar ≫ E.J) ≫ E.Jbar) ⊗≫
        ((E.J ≫ E.Jbar) ◁ E.J ◁ (E.Jbar ◁ E.adj.unit ⊗≫ a ▷ E.Jbar :
          E.Jbar ≫ 𝟙 _ ⟶ (E.Jbar ≫ E.J) ≫ E.Jbar) ≫
          E.adj'.counit ▷ (E.J ≫ (E.Jbar ≫ E.J) ≫ E.Jbar)) ⊗≫
        E.adj'.counit ▷ (E.J ≫ E.Jbar) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [whisker_exchange]; bicategory

/-- The mirror diagram for `x ⋆ y` on `B`: the cup `e_J` splits `JJ̄`, `y` acts on the first
copy and `x` on the second, and the cap `η_J` joins them again.
Catalogue: qt-con-convolution-product-on-a-and-b-of-a-morita-context. -/
theorem convMulHat_eq_diagram (x y : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.convMulHat x y = 𝟙 _ ⊗≫ E.J ◁ E.adj'.unit ▷ E.Jbar ⊗≫
      y ▷ (E.J ≫ E.Jbar) ⊗≫ (E.J ≫ E.Jbar) ◁ x ⊗≫
      E.J ◁ E.adj.counit ▷ E.Jbar ⊗≫ 𝟙 _ := by
  rw [MoritaContext.convMulHat, Equiv.symm_apply_eq, MoritaContext.fourierHat,
    mateEquiv_apply', mateEquiv_apply', mateEquiv_apply']
  symm
  calc _ = 𝟙 _ ⊗≫ (E.Jbar ≫ E.J) ◁ E.adj'.unit ⊗≫
        E.Jbar ◁ (E.J ◁ E.adj'.unit ⊗≫ y ▷ E.J :
          E.J ≫ 𝟙 _ ⟶ (E.J ≫ E.Jbar) ≫ E.J) ▷ (E.Jbar ≫ E.J) ⊗≫
        (E.Jbar ≫ E.J ≫ E.Jbar) ◁ x ▷ E.J ⊗≫
        ((E.Jbar ≫ E.J) ◁ (E.adj.counit ▷ (E.Jbar ≫ E.J)) ≫
          E.adj.counit ▷ (𝟙 _ ≫ E.Jbar ≫ E.J)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((E.Jbar ≫ E.J ≫ 𝟙 _) ◁ E.adj'.unit ≫
        (E.Jbar ◁ (E.J ◁ E.adj'.unit ⊗≫ y ▷ E.J :
          E.J ≫ 𝟙 _ ⟶ (E.J ≫ E.Jbar) ≫ E.J)) ▷ (E.Jbar ≫ E.J)) ⊗≫
        (E.Jbar ≫ E.J ≫ E.Jbar) ◁ x ▷ E.J ⊗≫
        E.adj.counit ▷ ((E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J) ⊗≫
        E.adj.counit ▷ (E.Jbar ≫ E.J) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ E.Jbar ◁ (E.J ◁ E.adj'.unit ⊗≫ y ▷ E.J :
          E.J ≫ 𝟙 _ ⟶ (E.J ≫ E.Jbar) ≫ E.J) ⊗≫
        ((E.Jbar ≫ E.J) ◁ E.Jbar ◁ (E.J ◁ E.adj'.unit ⊗≫ x ▷ E.J :
          E.J ≫ 𝟙 _ ⟶ (E.J ≫ E.Jbar) ≫ E.J) ≫
          E.adj.counit ▷ (E.Jbar ≫ (E.J ≫ E.Jbar) ≫ E.J)) ⊗≫
        E.adj.counit ▷ (E.Jbar ≫ E.J) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [whisker_exchange]; bicategory

/-- `Tr_A(e_J ∘ η_J) = d(J)`: closing the cap-cup of `A` leaves one bubble.
Catalogue: qt-con-duality-pairing-a-b-f-of-a-morita-context. -/
theorem trace_counit_comp_unit :
    E.trace (E.adj.counit ≫ E.adj'.unit) = E.adj'.unit ≫ E.adj.counit := by
  dsimp only [MoritaContext.trace, Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit]
  calc _ = 𝟙 _ ⊗≫ E.adj'.unit ⊗≫ rightZigzag E.adj.unit E.adj.counit ▷ E.J ⊗≫
          leftZigzag E.adj'.unit E.adj'.counit ▷ E.J ⊗≫ E.adj.counit := by
          bicategory
    _ = _ := by rw [E.adj.right_triangle, E.adj'.left_triangle]; bicategory

/-- `Tr_A(1_A)` is the nested bubble: `e_J`, then the inner bubble `d_J ∘ ε_J` on the `J̄J`
strands, then `η_J` (`d(J)` around `d_b`, two closed loops).
Catalogue: qt-con-duality-pairing-a-b-f-of-a-morita-context. -/
theorem trace_id :
    E.trace (𝟙 _) =
      E.adj'.unit ⊗≫ E.Jbar ◁ (E.adj.unit ≫ E.adj'.counit) ▷ E.J ⊗≫ E.adj.counit := by
  dsimp only [MoritaContext.trace, Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit]
  bicategory

/-- `⟨1_A, 1_B⟩ = 1`, Müger's normalisation `d(J)⁻¹ Tr_J(id_J) = 1`.
Catalogue: qt-con-duality-pairing-a-b-f-of-a-morita-context. -/
theorem pairing_id_id : E.pairing (𝟙 _) (𝟙 _) = 𝟙 _ := by
  rw [MoritaContext.pairing, Category.comp_id, fourier_symm_id, trace_counit_comp_unit,
    IsIso.inv_hom_id]

/-- `⟨a, F(a')⟩ = d(J)⁻¹ Tr_A(a ∘ a')`.
Catalogue: qt-con-duality-pairing-a-b-f-of-a-morita-context. -/
theorem pairing_fourier (a a' : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.pairing a (E.fourier a') =
      inv (I := E.isIso_bubble_a) (E.adj'.unit ≫ E.adj.counit) ≫ E.trace (a' ≫ a) := by
  rw [MoritaContext.pairing, Equiv.symm_apply_apply]

/-- `ε(1_A) = 1`.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem counit_id : E.counit (𝟙 _) = 𝟙 _ :=
  pairing_id_id E

/-- `ε̂(1_B) = 1`.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem counitHat_id : E.counitHat (𝟙 _) = 𝟙 _ :=
  pairing_id_id E

/-- `ε(a) = Δ(a)(1_B, 1_B)`: the counit is the coproduct evaluated on the unit of `B`.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem counit_eq_comul (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.counit a = E.comul a (𝟙 _) (𝟙 _) := by
  simp only [MoritaContext.counit, MoritaContext.comul, Category.id_comp]

/-- `ε̂(x) = Δ̂(x)(1_A, 1_A)`.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem counitHat_eq_comulHat (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.counitHat x = E.comulHat x (𝟙 _) (𝟙 _) := by
  simp only [MoritaContext.counitHat, MoritaContext.comulHat, Category.id_comp]

/-- `ε̂ ∘ F = d(J)⁻¹ Tr_A`: the counit of `B` is the normalised trace of `A`, transported.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem counitHat_fourier (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.counitHat (E.fourier a) =
      inv (I := E.isIso_bubble_a) (E.adj'.unit ≫ E.adj.counit) ≫ E.trace a := by
  rw [MoritaContext.counitHat, pairing_fourier, Category.comp_id]

/-- Counitality of `Δ` in transposed form: `Δ(a)(1_B, y) = ⟨a, y⟩ = Δ(a)(y, 1_B)`.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem comul_id (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) (y : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.comul a (𝟙 _) y = E.pairing a y ∧ E.comul a y (𝟙 _) = E.pairing a y := by
  simp only [MoritaContext.comul, Category.id_comp, Category.comp_id, and_self]

/-- Counitality of `Δ̂` in transposed form: `Δ̂(x)(1_A, a) = ⟨a, x⟩ = Δ̂(x)(a, 1_A)`.
Catalogue: qt-con-coproducts-and-counits-on-a-b-of-a-morita-context-via-the-du. -/
theorem comulHat_id (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar)
    (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.comulHat x (𝟙 _) a = E.pairing a x ∧ E.comulHat x a (𝟙 _) = E.pairing a x := by
  simp only [MoritaContext.comulHat, Category.id_comp, Category.comp_id, and_self]

/-- `Φ₁(a ⊗ 1_B) = a ⊗ id_J`.
Catalogue: qt-con-comparison-maps-1-2-a-b-c-of-a-depth-two-irreducible-morita. -/
theorem comparisonOne_id (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.comparisonOne a (𝟙 _) = E.J ◁ a := by
  simp only [MoritaContext.comparisonOne, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id]

/-- `Φ₁(a ⊗ x) = Φ₁(1 ⊗ x) ∘ Φ₁(a ⊗ 1)`: `a` acts first.
Catalogue: qt-con-comparison-maps-1-2-a-b-c-of-a-depth-two-irreducible-morita. -/
theorem comparisonOne_eq (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J)
    (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.comparisonOne a x = E.comparisonOne a (𝟙 _) ≫ E.comparisonOne (𝟙 _) x := by
  simp only [MoritaContext.comparisonOne, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id, whiskerLeft_id]

/-- `Φ₂(a ⊗ x) = Φ₂(a ⊗ 1) ∘ Φ₂(1 ⊗ x)`: `x` acts first.
Catalogue: qt-con-comparison-maps-1-2-a-b-c-of-a-depth-two-irreducible-morita. -/
theorem comparisonTwo_eq (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J)
    (x : E.J ≫ E.Jbar ⟶ E.J ≫ E.Jbar) :
    E.comparisonTwo a x = E.comparisonTwo (𝟙 _) x ≫ E.comparisonTwo a (𝟙 _) := by
  simp only [MoritaContext.comparisonTwo, whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, Category.assoc]

/-- `Φ₂(a ⊗ 1_B) = a ⊗ id_J`.
Catalogue: qt-con-comparison-maps-1-2-a-b-c-of-a-depth-two-irreducible-morita. -/
theorem comparisonTwo_id (a : E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J) :
    E.comparisonTwo a (𝟙 _) = E.J ◁ a := by
  simp only [MoritaContext.comparisonTwo, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc]

end CategoryTheory.Bicategory.MoritaContext.Sanity

namespace HopfAlgebra.Sanity

open HopfAlgebra TensorProduct

variable {k : Type u₁} [Field k] {H : Type v₁} [Ring H] [HopfAlgebra k H]

/-- `(id ⊗ f)(a ⊗ b) = f(b) a`. -/
theorem firstLegs_tmul' (a b : H) (f : Module.Dual k H) :
    firstLegs (a ⊗ₜ[k] b) f = f b • a := rfl

/-- Every conventional Fourier transform sends `1` to the integral: `F_{σ,σ'}(1) = λ`.
Catalogue: qt-def-conventional-fourier-transforms-between-a-hopf-algebra-and-i. -/
theorem conventionalFourier_one (l : leftIntegrals k H) (σ σ' : Bool) :
    conventionalFourier l σ σ' 1 = l := by
  cases σ <;> cases σ' <;> ext x <;>
    simp only [conventionalFourier, LinearMap.coe_comp, Function.comp_apply, antipode_one,
      LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.mul_apply_apply, mul_one, one_mul]

/-- `F₊₊(g h) = g ⇀ F₊₊(h)`, `(g ⇀ f)(x) = f(x g)`: left multiplication becomes
translation.
Catalogue: qt-def-conventional-fourier-transforms-between-a-hopf-algebra-and-i. -/
theorem conventionalFourier_mul_left (l : leftIntegrals k H) (g h x : H) :
    conventionalFourier l true true (g * h) x = conventionalFourier l true true h (x * g) := by
  simp only [conventionalFourier, LinearMap.compr₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply_apply, mul_assoc]

/-- `F₋₋(h g)(x) = F₋₋(h)(x S(g))`: right multiplication becomes translation by the
antipode.
Catalogue: qt-def-conventional-fourier-transforms-between-a-hopf-algebra-and-i. -/
theorem conventionalFourier_mul_right (l : leftIntegrals k H) (g h x : H) :
    conventionalFourier l false false (h * g) x =
      conventionalFourier l false false h (x * antipode k g) := by
  simp only [conventionalFourier, LinearMap.coe_comp, Function.comp_apply,
    antipode_mul_antidistrib, LinearMap.compr₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply_apply, mul_assoc]

/-- For `R = x ⊗ y`, `S₊(b) = μ(x b y) · y x`.
Catalogue: qt-def-selfdual-fourier-transform. -/
theorem selfdualFourierPlus_tmul (x y b : H) (μ : leftIntegrals k H) :
    selfdualFourierPlus (x ⊗ₜ[k] y) μ b = (μ : Module.Dual k H) (x * b * y) • (y * x) := by
  simp only [selfdualFourierPlus, Algebra.TensorProduct.comm_tmul, LinearMap.coe_comp,
    Function.comp_apply, mk_apply, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, LinearMap.mulRight_apply, LinearMap.flip_apply, firstLegs_tmul']

/-- For `R⁻¹ = x ⊗ y`, `S₋(b) = μ(y b x) · x y`.
Catalogue: qt-def-selfdual-fourier-transform. -/
theorem selfdualFourierMinus_of_inv_eq (R : (H ⊗[k] H)ˣ) (x y b : H)
    (hR : ((R⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) = x ⊗ₜ[k] y) (μ : leftIntegrals k H) :
    selfdualFourierMinus R μ b = (μ : Module.Dual k H) (y * b * x) • (x * y) := by
  simp only [selfdualFourierMinus, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hR, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, LinearMap.flip_apply, firstLegs_tmul', mul_one]

/-- Trivial R-matrix `R = 1 ⊗ 1`: `S₊(b) = μ(b) · 1`.
Catalogue: qt-def-selfdual-fourier-transform. -/
theorem selfdualFourierPlus_one (b : H) (μ : leftIntegrals k H) :
    selfdualFourierPlus (1 : H ⊗[k] H) μ b = (μ : Module.Dual k H) b • 1 := by
  rw [Algebra.TensorProduct.one_def, selfdualFourierPlus_tmul]
  simp only [one_mul, mul_one]

/-- Trivial R-matrix `R = 1 ⊗ 1`: `S₋(b) = μ(b) · 1`.
Catalogue: qt-def-selfdual-fourier-transform. -/
theorem selfdualFourierMinus_one (b : H) (μ : leftIntegrals k H) :
    selfdualFourierMinus (1 : (H ⊗[k] H)ˣ) μ b = (μ : Module.Dual k H) b • 1 := by
  rw [selfdualFourierMinus_of_inv_eq 1 1 1 b
    (by rw [inv_one, Units.val_one, Algebra.TensorProduct.one_def]) μ]
  simp only [one_mul, mul_one]

end HopfAlgebra.Sanity
