import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace CategoryTheory.Triangulated

namespace FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] [HasTerminal C] {D : C → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)]
  [∀ X, HasShift (D X) ℤ] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] [∀ X, MonoidalCategory (D X)] [∀ X, MonoidalClosed (D X)]
  (F : FourFunctorFormalism C D)

/-- The derived Hom functor `RHom : D_Yᵒᵖ × D_Y → D_pt`, `RHom(K, L) = Rγ_* ℛHom(K, L)` for
`γ : Y → pt`: the derived global sections of the derived sheaf Hom `ℛHom(K, L)`, which is the
internal Hom (`MonoidalClosed.internalHom`) of `D_Y`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-derived-hom-functor. -/
noncomputable def derivedHom (X : C) : (D X)ᵒᵖ ⥤ D X ⥤ D (⊤_ C) :=
  internalHom ⋙ (Functor.whiskeringRight _ _ _).obj (F.pushforward (terminal.from X))

/-- The groups `Ext^i(K, L) = H^i RHom(K, L)`, read on `D_pt` as `Hom(ℚ_pt, RHom(K, L)[i])`
with `ℚ_pt` the tensor unit of `D_pt`; an additive-group-valued functor of `(K, L)`,
contravariant in `K`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-derived-hom-functor. -/
noncomputable def extFunctor (X : C) (i : ℤ) : (D X)ᵒᵖ ⥤ D X ⥤ AddCommGrpCat.{v₂} :=
  F.derivedHom X ⋙ (Functor.whiskeringRight _ _ _).obj
    (shiftFunctor (D (⊤_ C)) i ⋙ preadditiveCoyoneda.obj (op (𝟙_ (D (⊤_ C)))))

/-- The dualizing complex `ω_Y = γ^! ℚ_pt` of `Y`, `γ : Y → pt` the structure map and `ℚ_pt`
the constant sheaf (tensor unit) on the point (Deligne: `K_X = Ra^! ℚ_ℓ`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
See more: Deligne, *La conjecture de Weil. II*, §6.2.1.
Catalogue: rt-con-dualizing-complex. -/
noncomputable def dualizingComplex (X : C) : D X :=
  (F.pullbackShriek (terminal.from X)).obj (𝟙_ (D (⊤_ C)))

/-- The Verdier duality functor `D : D_Yᵒᵖ → D_Y`, `D(K) = K^∨ = ℛHom(K, ω_Y)`: the derived sheaf
Hom into the dualizing complex, contravariant in `K`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
See more: Deligne, *La conjecture de Weil. II*, §6.2.1, unnumbered.
Catalogue: rt-con-verdier-duality-functor. -/
noncomputable def verdierDual (X : C) : (D X)ᵒᵖ ⥤ D X :=
  internalHom.flip.obj (F.dualizingComplex X)

end FourFunctorFormalism

namespace TStructure

variable {E : Type u₂} [Category.{v₂} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [IsTriangulated E]
  [MonoidalCategory E] [MonoidalClosed E]

/-- The sheaves `ℰxt^i(K, L) = H^i ℛHom(K, L)`: the `i`-th cohomology object, in the heart of
the t-structure `t` on `D_Y` (the standard one in the source), of the derived sheaf Hom
`ℛHom(K, L)`, the internal Hom of `D_Y`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose).
Catalogue: rt-con-derived-hom-functor. -/
noncomputable def internalExt (t : TStructure E) (i : ℤ) : Eᵒᵖ ⥤ E ⥤ t.heart.FullSubcategory :=
  internalHom ⋙ (Functor.whiskeringRight _ _ _).obj (t.homology i)

end TStructure

end CategoryTheory.Triangulated
