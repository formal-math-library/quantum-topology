import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Base change at the unit

In a square of monoidal left adjoints commuting up to a monoidal isomorphism the exchange map at
the unit object needs less than base change everywhere: no projection formula of the second
side, and that of the first only at the value at the unit of the right adjoint of the base. That
value being a coproduct of objects with duals, it is enough that the unit be compact against
those coproducts. For pullbacks this computes the sections of the structure sheaf of a product
with an affine from those of the factor.

## Main results

* `CategoryTheory.Adjunction.isIso_exchangeMap_unit`: base change at the unit.
* `CategoryTheory.Adjunction.isIso_projectionMapRight_of_isColimit`: the projection map at a
  coproduct of objects with duals.
* `CategoryTheory.Adjunction.isIso_sigmaComparison_of_finite_support`: when a right adjoint keeps a
  coproduct.
-/

universe w

namespace CategoryTheory.Adjunction

open Category Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Unit

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'}
  {R : B ⥤ A} {S : A' ⥤ A} {R' : B' ⥤ A'} {S' : B' ⥤ B}
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal]
  (adjP : P ⊣ R) (adjP' : P' ⊣ R') (adjQ : Q ⊣ S) (adjQ' : Q' ⊣ S')

/-- **Base change at the unit**: the exchange map of a square of monoidal left adjoints is
invertible at the unit if the right adjoint of `Q` detects isomorphisms, the projection maps of
`Q` at the value of `R` at the unit and of `P` at that of `S` are invertible, and so is the
exchange map of the transposed square at the unit. -/
theorem isIso_exchangeMap_unit (e : Q ⋙ P' ≅ P ⋙ Q') [NatTrans.IsMonoidal e.hom]
    [S.ReflectsIsomorphisms] [IsIso (adjQ.projectionMap (R.obj (𝟙_ B)) (𝟙_ A'))]
    [IsIso (adjP.projectionMapRight (𝟙_ B) (S.obj (𝟙_ A')))]
    [IsIso (exchangeMap adjQ adjQ' e.inv (𝟙_ A'))] :
    IsIso (exchangeMap adjP adjP' e.hom (𝟙_ B)) :=
  have := adjQ'.isIso_projectionMap (𝟙_ B) (𝟙_ B) (𝟙_ B')
  isIso_exchangeMap adjP adjP' adjQ adjQ' e (𝟙_ B)

end Unit

section Sigma

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
  [Preadditive C] [Preadditive D] [G.Additive] {J : Type w} (Y : J → D) [HasCoproduct Y]
  [HasCoproduct fun j => G.obj (Y j)]

include adj in
open scoped Classical in
/-- A right adjoint keeps a coproduct when objects detecting isomorphisms are compact for the
coproduct of the values and their images are compact for the coproduct. -/
theorem isIso_sigmaComparison_of_finite_support {ι : Type*} (S : ι → C)
    (hS : ∀ (i : ι) (f : S i ⟶ ∐ fun j => G.obj (Y j)),
      ∃ s : Finset J, f = ∑ j ∈ s, (f ≫ Sigma.π _ j) ≫ Sigma.ι (fun j => G.obj (Y j)) j)
    (hFS : ∀ (i : ι) (f : F.obj (S i) ⟶ ∐ Y),
      ∃ (s : Finset J) (g : ∀ j, F.obj (S i) ⟶ Y j), f = ∑ j ∈ s, g j ≫ Sigma.ι Y j)
    (hdet : ∀ {a b : C} (m : a ⟶ b),
      (∀ i, Function.Bijective fun f : S i ⟶ a => f ≫ m) → IsIso m) :
    IsIso (sigmaComparison G Y) := by
  refine hdet _ fun i => ⟨fun f f' hff => sub_eq_zero.1 ?_, fun g => ?_⟩
  · obtain ⟨s, hs⟩ := hS i (f - f')
    refine hs.trans (Finset.sum_eq_zero fun j _ => ?_)
    have hπ : sigmaComparison G Y ≫ G.map (Sigma.π Y j) = Sigma.π _ j := by
      refine Sigma.hom_ext _ _ fun l => ?_
      rw [ι_comp_sigmaComparison_assoc, ← G.map_comp]
      rcases eq_or_ne l j with rfl | h
      · rw [Sigma.ι_π_eq_id, G.map_id, Sigma.ι_π_eq_id]
      · rw [Sigma.ι_π_of_ne (f := Y) h, G.map_zero,
          Sigma.ι_π_of_ne (f := fun j => G.obj (Y j)) h]
    rw [← hπ, ← assoc, Preadditive.sub_comp, show f ≫ sigmaComparison G Y =
      f' ≫ sigmaComparison G Y from hff, sub_self, zero_comp, zero_comp]
  · have : F.Additive := adj.left_adjoint_additive
    obtain ⟨s, h, hs⟩ := hFS i ((adj.homEquiv _ _).symm g)
    refine ⟨∑ j ∈ s, adj.homEquiv _ _ (h j) ≫ Sigma.ι (fun j => G.obj (Y j)) j, ?_⟩
    show _ ≫ sigmaComparison G Y = g
    rw [← Equiv.apply_symm_apply (adj.homEquiv _ _) g, hs, adj.homEquiv_unit, G.map_sum,
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [assoc, ι_comp_sigmaComparison, ← homEquiv_naturality_right, adj.homEquiv_unit]

end Sigma

section Coproduct

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (adj : F ⊣ G)

/-- The right projection map is natural in its second variable. -/
theorem projectionMapRight_naturality (Y : D) {X X' : C} (f : X ⟶ X') :
    G.obj Y ◁ f ≫ adj.projectionMapRight Y X' =
      adj.projectionMapRight Y X ≫ G.map (Y ◁ F.map f) := by
  rw [projectionMapRight, projectionMapRight, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, Category.assoc, ← δ_natural_right_assoc,
    whisker_exchange]
  rfl

/-- The right projection map at the unit of the target is invertible at a coproduct of objects at
which it is invertible, if both of its sides keep the coproduct. -/
theorem isIso_projectionMapRight_of_isColimit {J : Type w} {T : J → C} (c : Cofan T)
    (hl : IsColimit ((tensorLeft (G.obj (𝟙_ D))).mapCocone c))
    (hr : IsColimit ((F ⋙ tensorLeft (𝟙_ D) ⋙ G).mapCocone c))
    (hT : ∀ j, IsIso (adj.projectionMapRight (𝟙_ D) (T j))) :
    IsIso (adj.projectionMapRight (𝟙_ D) c.pt) := by
  let τ : tensorLeft (G.obj (𝟙_ D)) ⟶ F ⋙ tensorLeft (𝟙_ D) ⋙ G :=
    { app := fun X => adj.projectionMapRight (𝟙_ D) X
      naturality := fun _ _ f => adj.projectionMapRight_naturality _ f }
  have : ∀ j, IsIso ((Functor.whiskerLeft (Discrete.functor T) τ).app j) := fun j => hT j.as
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (Discrete.functor T) τ)
  have h : adj.projectionMapRight (𝟙_ D) c.pt = (IsColimit.coconePointsIsoOfNatIso hl hr
      (asIso (Functor.whiskerLeft (Discrete.functor T) τ))).hom := by
    refine hl.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact τ.naturality (c.ι.app j)
  rw [h]
  infer_instance

end Coproduct

end CategoryTheory.Adjunction
