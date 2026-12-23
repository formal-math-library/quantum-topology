import Canon.Topology.Sheaves.Constructible
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# Sections with compact support and the linear dual

The functors that the Borel–Moore dual of a complex of sheaves is made of: the sections of a sheaf
over the open sets, those with compact support, and the linear dual.
-/

universe u

open CategoryTheory MonoidalCategory TopologicalSpace Opposite

namespace ComplementaryLemmas.BorelMoore

variable (Z : TopCat.{u}) (k : Type u) [Field k]

/-- The functor that sends a sheaf `F` to its sections `U ↦ Γ(U, F)`, with the restrictions. -/
def sections : TopCat.Sheaf (ModuleCat.{u} k) Z ⥤ (Opens Z)ᵒᵖ ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget _ _

instance : (sections Z k).Additive where
  map_add := by intros; rfl

variable {Z k} in
/-- The sections over the whole space that vanish outside a compact subset of `U`. On a Hausdorff
space they are the sections over `U` with compact support, extended by zero. -/
def compactSupport (F : (Opens Z)ᵒᵖ ⥤ ModuleCat.{u} k) (U : Opens Z) :
    Submodule k (F.obj (op ⊤)) where
  carrier := {s | ∃ C ⊆ (U : Set Z), IsCompact C ∧
    ∀ x ∉ C, ∃ W : Opens Z, x ∈ W ∧ (F.map (homOfLE (le_top : W ≤ ⊤)).op).hom s = 0}
  zero_mem' := ⟨∅, Set.empty_subset _, isCompact_empty, fun _ _ => ⟨⊤, trivial, map_zero _⟩⟩
  add_mem' := by
    rintro s t ⟨C, hCU, hC, hs⟩ ⟨D, hDU, hD, ht⟩
    refine ⟨C ∪ D, Set.union_subset hCU hDU, hC.union hD, fun x hx => ?_⟩
    obtain ⟨V, hxV, hV⟩ := hs x fun h => hx (.inl h)
    obtain ⟨W, hxW, hW⟩ := ht x fun h => hx (.inr h)
    have hres {A B : Opens Z} (h : A ≤ B) {r : F.obj (op ⊤)}
        (hr : (F.map (homOfLE (le_top : B ≤ ⊤)).op).hom r = 0) :
        (F.map (homOfLE (le_top : A ≤ ⊤)).op).hom r = 0 := by
      rw [show (homOfLE (le_top : A ≤ ⊤)).op =
        (homOfLE (le_top : B ≤ ⊤)).op ≫ (homOfLE h).op from rfl, F.map_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply, hr, map_zero]
    exact ⟨V ⊓ W, ⟨hxV, hxW⟩, by
      rw [map_add, hres inf_le_left hV, hres inf_le_right hW, add_zero]⟩
  smul_mem' := by
    rintro a s ⟨C, hCU, hC, hs⟩
    refine ⟨C, hCU, hC, fun x hx => ?_⟩
    obtain ⟨W, hxW, hW⟩ := hs x hx
    exact ⟨W, hxW, by rw [map_smul, hW, smul_zero]⟩

/-- The functor that sends a sheaf `F` to its sections with compact support `U ↦ Γ_c(U, F)`, with
the extensions by zero. -/
noncomputable def compactSections : TopCat.Sheaf (ModuleCat.{u} k) Z ⥤ Opens Z ⥤ ModuleCat.{u} k :=
  sections Z k ⋙
    { obj F :=
        { obj U := ModuleCat.of k (compactSupport F U)
          map i := ModuleCat.ofHom
            (Submodule.inclusion fun _ ⟨C, hC, h⟩ => ⟨C, hC.trans i.le, h⟩) }
      map {F G} φ :=
        { app U := ModuleCat.ofHom ((φ.app (op ⊤)).hom.restrict fun s ⟨C, hCU, hC, hs⟩ =>
            ⟨C, hCU, hC, fun x hx => by
              obtain ⟨W, hxW, hW⟩ := hs x hx
              refine ⟨W, hxW, ?_⟩
              rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← φ.naturality, ModuleCat.hom_comp,
                LinearMap.comp_apply, hW, map_zero]⟩) } }

instance : (compactSections Z k).Additive where
  map_add := by intros; rfl

variable (J : Type u) [Category.{u} J]

/-- The linear dual of a functor `F` with values in vector spaces: `U ↦ Hom(F(U), k)`. -/
noncomputable def linearDual : (J ⥤ ModuleCat.{u} k)ᵒᵖ ⥤ Jᵒᵖ ⥤ ModuleCat.{u} k :=
  Functor.opHom J (ModuleCat.{u} k) ⋙ (Functor.whiskeringRight _ _ _).obj
    (MonoidalClosed.internalHom.flip.obj (𝟙_ (ModuleCat.{u} k)))

instance : (linearDual k J).PreservesZeroMorphisms where
  map_zero F G := by
    ext U : 2
    change (MonoidalClosed.pre (0 : G.unop.obj U.unop ⟶ F.unop.obj U.unop)).app
      (𝟙_ (ModuleCat.{u} k)) = 0
    rw [ModuleCat.monoidalClosed_pre_app]
    exact ModuleCat.hom_ext (LinearMap.ext fun (f : F.unop.obj U.unop ⟶ 𝟙_ (ModuleCat.{u} k)) =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => map_zero f.hom))

variable {k J} in
/-- The linear dual of a complex `K`: in degree `i` the linear dual of `K` in degree `-i`. -/
noncomputable def dualComplex (K : CochainComplex (J ⥤ ModuleCat.{u} k) ℤ) :
    CochainComplex (Jᵒᵖ ⥤ ModuleCat.{u} k) ℤ :=
  ((linearDual k J).mapHomologicalComplex (.up ℤ)).obj
    ((CochainComplex.opEquivalence _).functor.obj (op K))

end ComplementaryLemmas.BorelMoore
