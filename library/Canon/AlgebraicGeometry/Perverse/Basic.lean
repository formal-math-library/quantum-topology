import Canon.CategoryTheory.Triangulated.Recollement
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.RingTheory.Nilpotent.Defs

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory

variable {PU : Type u₁} [Category.{v₁} PU] {PY : Type u₂} [Category.{v₂} PY] [Preadditive PY]

/-- An object of Beilinson's gluing category `Gl(X, Y)`: a quadruple `(K_U, V, u, v)` with
`K_U` on `U`, `V` on `Y`, `u : Ψ(K_U) ⟶ V` and `v : V ⟶ Ψ(K_U)` such that `v ∘ u = T − I`, for
`Ψ` the unipotent nearby cycles `Ψ^u_f` and `T` its monodromy.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 5.7.6.
Catalogue: rt-def-beilinson-s-gluing-category-gl. -/
structure BeilinsonGluing (Ψ : PU ⥤ PY) (T : Ψ ≅ Ψ) where
  /-- The perverse sheaf `K_U` on `U = X ∖ X₀`. -/
  objU : PU
  /-- The perverse sheaf `V` on `Y = X₀`. -/
  objY : PY
  /-- `u : Ψ(K_U) ⟶ V`. -/
  u : Ψ.obj objU ⟶ objY
  /-- `v : V ⟶ Ψ(K_U)`. -/
  v : objY ⟶ Ψ.obj objU
  /-- `v ∘ u = T − I`. -/
  u_comp_v : u ≫ v = T.hom.app objU - 𝟙 _

namespace BeilinsonGluing

variable {Ψ : PU ⥤ PY} {T : Ψ ≅ Ψ}

/-- A morphism `(K_U, V, u, v) ⟶ (K'_U, V', u', v')` of `Gl(X, Y)`: morphisms `α : K_U ⟶ K'_U`
and `β : V ⟶ V'` with `β ∘ u = u' ∘ Ψ(α)` and `Ψ(α) ∘ v = v' ∘ β`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 5.7.6.
Catalogue: rt-def-beilinson-s-gluing-category-gl. -/
@[ext]
structure Hom (G G' : BeilinsonGluing Ψ T) where
  /-- `α : K_U ⟶ K'_U`. -/
  homU : G.objU ⟶ G'.objU
  /-- `β : V ⟶ V'`. -/
  homY : G.objY ⟶ G'.objY
  /-- `β ∘ u = u' ∘ Ψ(α)`. -/
  u_comm : G.u ≫ homY = Ψ.map homU ≫ G'.u
  /-- `Ψ(α) ∘ v = v' ∘ β`. -/
  v_comm : G.v ≫ Ψ.map homU = homY ≫ G'.v

/-- The category `Gl(X, Y)`: composition and identities componentwise.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 5.7.6.
Catalogue: rt-def-beilinson-s-gluing-category-gl. -/
instance : Category (BeilinsonGluing Ψ T) where
  Hom := Hom
  id G := ⟨𝟙 _, 𝟙 _, by simp only [Functor.map_id, Category.comp_id, Category.id_comp],
    by simp only [Functor.map_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.homU ≫ g.homU, f.homY ≫ g.homY,
    by rw [Ψ.map_comp, Category.assoc, ← g.u_comm, ← Category.assoc, f.u_comm, Category.assoc],
    by rw [Ψ.map_comp, ← Category.assoc, f.v_comm, Category.assoc, g.v_comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end BeilinsonGluing

namespace Triangulated

variable (DY : Type u₃) [Category.{v₃} DY] [Preadditive DY] [HasZeroObject DY] [HasShift DY ℤ]
  [∀ n : ℤ, (shiftFunctor DY n).Additive] [Pretriangulated DY]
  (DX : Type u₄) [Category.{v₄} DX] [Preadditive DX] [HasZeroObject DX] [HasShift DX ℤ]
  [∀ n : ℤ, (shiftFunctor DX n).Additive] [Pretriangulated DX]
  (DU : Type u₅) [Category.{v₅} DU] [Preadditive DU] [HasZeroObject DU] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- The nearby-cycle data of `f : X → ℂ` that Beilinson's maximal extension is built from, on
triangulated categories `D_Y`, `D_X`, `D_U` (`Y = f⁻¹(0)`, `U = X ∖ Y`): a recollement of `D_X`
by `D_U` and `D_Y` (`i^* ⊣ i_* ⊣ i^!`, `j_! ⊣ j^* ⊣ j_*`, `j^*i_* = 0`), the unipotent nearby
cycles `Ψ^u_f : D_U ⥤ D_Y` with monodromy `T` (`T − I` nilpotent on each `Ψ^u_f(K)`), and the
natural map `i^*j_*K ⟶ Ψ^u_f(K)[1]`, the first map of a distinguished triangle
`i^*j_*K ⟶ Ψ^u_f(K)[1] ⟶ Ψ^u_f(K)[1] ⟶ i^*j_*K[1]` whose second map is `(T − I)[1]`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.7.2, unnumbered (p. 99).
Catalogue: rt-con-beilinson-s-maximal-extension. -/
structure NearbyCycleDatum extends Recollement DY DX DU where
  /-- The unipotent nearby cycles `Ψ^u_f`. -/
  nearbyCycles : DU ⥤ DY
  /-- The monodromy automorphism `T` of `Ψ^u_f`. -/
  monodromy : nearbyCycles ≅ nearbyCycles
  /-- Unipotency: `T − I` is nilpotent on every `Ψ^u_f(K)`. -/
  isNilpotent_monodromy_sub_one (K : DU) :
    @IsNilpotent (End (nearbyCycles.obj K)) _ _ (monodromy.hom.app K - 𝟙 _)
  /-- The natural map `i^*j_*K ⟶ Ψ^u_f(K)[1]`. -/
  toNearbyCycles : jLowerStar ⋙ iUpperStar ⟶ nearbyCycles ⋙ shiftFunctor DY (1 : ℤ)
  /-- `i^*j_*K ⟶ Ψ^u_f(K)[1] ⟶ Ψ^u_f(K)[1] ⟶ i^*j_*K[1]`, with `(T − I)[1]`, is distinguished. -/
  exists_triangle (K : DU) : ∃ h : (nearbyCycles.obj K)⟦(1 : ℤ)⟧ ⟶
      (iUpperStar.obj (jLowerStar.obj K))⟦(1 : ℤ)⟧,
    Triangle.mk (toNearbyCycles.app K)
      ((shiftFunctor DY (1 : ℤ)).map (monodromy.hom.app K - 𝟙 _)) h ∈ distTriang DY

namespace NearbyCycleDatum

variable {DY DX DU} (N : NearbyCycleDatum DY DX DU)

/-- The extension class `j_*K ⟶ i_*Ψ^u_f(K)[1]` of Beilinson's maximal extension: the adjoint,
under `i^* ⊣ i_*`, of the natural map `i^*j_*K ⟶ Ψ^u_f(K)[1]`, followed by
`i_*(Ψ^u_f(K)[1]) ≅ (i_*Ψ^u_f(K))[1]`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.7.2, unnumbered (p. 99).
Catalogue: rt-con-beilinson-s-maximal-extension. -/
noncomputable def extensionClass (K : DU) :
    N.jLowerStar.obj K ⟶ (N.iLowerStar.obj (N.nearbyCycles.obj K))⟦(1 : ℤ)⟧ :=
  N.adjI.homEquiv _ _ (N.toNearbyCycles.app K) ≫
    (N.iLowerStar.commShiftIso (1 : ℤ)).hom.app (N.nearbyCycles.obj K)

/-- A distinguished triangle `i_*Ψ^u_f(K) ⟶ Ξ(K) ⟶ j_*K ⟶ i_*Ψ^u_f(K)[1]` whose third map is
`extensionClass K` (formula (42)); it exists by the axioms of a triangulated category and is
chosen, being unique only up to non-unique isomorphism.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.7.2, unnumbered (p. 99).
Catalogue: rt-con-beilinson-s-maximal-extension. -/
noncomputable def maximalExtensionTriangle (K : DU) : Triangle DX :=
  Triangle.mk (distinguished_cocone_triangle₂ (N.extensionClass K)).choose_spec.choose
    (distinguished_cocone_triangle₂ (N.extensionClass K)).choose_spec.choose_spec.choose
    (N.extensionClass K)

/-- Beilinson's maximal extension `Ξ(K)`, the middle object of `maximalExtensionTriangle K`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.7.2, unnumbered (p. 99).
Catalogue: rt-con-beilinson-s-maximal-extension. -/
noncomputable def maximalExtension (K : DU) : DX :=
  (N.maximalExtensionTriangle K).obj₂

end NearbyCycleDatum

end Triangulated

end CategoryTheory
