/-
Coherent transformations carried along a coreflection of indices and read back.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Iso
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Raising coherent transformations and reading them back

Let `L` be left adjoint to `R` with identities as units. A coherent transformation into a diagram
restricted along `L` is raised to the indices of the target by restricting along `R` and composing
with the counit. Read back through the adjunction and the cobar construction of the restricted
diagram, it is the transformation one started with.

* `FusionFieldTheory.Extension.coherentFamily_comp_eqToHom`: families at strings moved by an
  identity of functors.
* `FusionFieldTheory.Extension.raise_coherentNatIso`: raising followed by reading.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory.Extension

variable {D E : Type} [SmallCategory D] [SmallCategory E]

/-- The map of a family at the image of a string under a functor equal to the identity is its map
at the string. -/
theorem coherentFamily_comp_eqToHom {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (φ : CoherentFamily F G K)
    {Φ : D ⥤ D} (h : 𝟭 D = Φ) (n : ℕ) (σ : ComposableArrows D n) :
    F.map ((eqToHom h).app σ.left) ▷ _ ≫ φ n (σ ⋙ Φ) = φ n σ ≫ G.map ((eqToHom h).app σ.right) := by
  subst h
  change F.map (𝟙 σ.left) ▷ _ ≫ φ n σ = φ n σ ≫ G.map (𝟙 σ.right)
  rw [F.map_id, G.map_id, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- **Raising and reading back is the identity.** -/
theorem raise_coherentNatIso {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    (hu : ∀ d, ∃ e : d = R.obj (L.obj d), adj.unit.app d = eqToHom e)
    (F : D ⥤ SSet.{u}) (G : E ⥤ SSet.{u}) :
    coherentNat.reindex R F (L ⋙ G) ≫
        coherentNat.postcomp _ (Functor.whiskerRight adj.counit G) ≫
        (Bridge.coherentNatIso (R ⋙ F) G).hom ≫
        (Canon.mapSpace.adjointIso (adj.whiskerLeft SSet.{u}) F
          (Canon.InjectiveReplacement.obj G)).inv ≫
        Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.reindex L G) =
      (Bridge.coherentNatIso F (L ⋙ G)).hom := by
  have hobj : ∀ d, d = R.obj (L.obj d) := fun d ↦ (hu d).choose
  have hΦ : 𝟭 D = L ⋙ R := CategoryTheory.Functor.ext hobj fun d d' f ↦ by
    have h := adj.unit.naturality f
    rw [(hu d).choose_spec, (hu d').choose_spec] at h
    rw [← Category.assoc, ← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hunit : ∀ d, adj.unit.app d = (eqToHom hΦ).app d := fun d ↦ by
    rw [(hu d).choose_spec, eqToHom_app]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext (funext fun j ↦
    Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_)
  change (F.map (adj.unit.app j) ▷ _) ▷ _ ≫
      Canon.InjectiveReplacement.prism (Canon.InjectiveReplacement.Family.homEquiv
        (Bridge.prismFamily ((φ.2.reindex R).postcomp (Functor.whiskerRight adj.counit G))
          (L.obj j))) (σ ⋙ L) (L.map a) =
    Canon.InjectiveReplacement.prism (Canon.InjectiveReplacement.Family.homEquiv
      (Bridge.prismFamily φ.2 j)) σ a
  rw [Canon.InjectiveReplacement.prism_homEquiv, Canon.InjectiveReplacement.prism_homEquiv]
  change (F.map (adj.unit.app j) ▷ _) ▷ _ ≫ (Bridge.exchange _ _ _).hom ≫
      F.map (R.map (L.map a)) ▷ _ ≫ φ.1 m ((σ ⋙ L) ⋙ R) ≫
      G.map (adj.counit.app (L.obj σ.right)) =
    (Bridge.exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ.1 m σ
  have hn : F.map (adj.unit.app j) ≫ F.map (R.map (L.map a)) =
      F.map a ≫ F.map (adj.unit.app σ.left) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (adj.unit.naturality a).symm
  rw [← Category.assoc, Bridge.whiskerRight_exchange, Category.assoc, ← comp_whiskerRight_assoc,
    hn, comp_whiskerRight, Category.assoc]
  refine congrArg (fun t ↦ (Bridge.exchange _ _ _).hom ≫ F.map a ▷ _ ≫ t) ?_
  rw [hunit σ.left, ← Category.assoc]
  refine (congrArg (· ≫ _) (coherentFamily_comp_eqToHom φ.1 hΦ m σ)).trans ?_
  rw [Category.assoc, ← hunit σ.right]
  change φ.1 m σ ≫ G.map (L.map (adj.unit.app σ.right)) ≫
    G.map (adj.counit.app (L.obj σ.right)) = φ.1 m σ
  rw [← G.map_comp, adj.left_triangle_components, G.map_id]
  exact Category.comp_id _

end FusionFieldTheory.Extension
