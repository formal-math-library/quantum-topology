/-
The theories of ribbon equivalent categories on graphs with identified colours.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.PlainIso

/-!
# Recolouring the graphs of bordisms between unmarked surfaces

Let `F : C ⥤ C'` be a braided linear equivalence that preserves the twists.  One family of
isomorphisms between the spaces of the two Reshetikhin–Turaev theories on unmarked surfaces
intertwines the maps of all pairs of graphs whose colours are identified by `F`: pairs that are
the two images of one graph coloured by triples `(X, Y, F X ≅ Y)`.

With `F` the identity this changes the colours of a graph along isomorphisms, for example an
algebra to an isomorphic one; along a ribbon equivalence it carries the graphs of a wall from
one region to the other.

## Main results

* `FieldTheoryResults.RTDefect.exists_graphIso`: the isomorphisms along an equivalence.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set BordismB
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapFigure)
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {C' : Type (v + 1)} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [RigidCategory C'] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'} {D : k}

/-- **Graphs with identified colours have one map.**  The isomorphisms are natural for every
pair of graphs in a bordism between unmarked surfaces that are the images of one graph of triples,
in particular for bordisms without ribbons, and respect disjoint unions and the empty surface. -/
theorem exists_graphIso {F : C ⥤ C'} [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]
    (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (h : TensorCat.PreservesTwist F θ θ') (Z : RTTheory k θ D) (Z' : RTTheory k θ' D) :
    ∃ Φ : ∀ S : BordismB.ExtendedSurface,
        Z.obj (DecoratedSurface.ofExtended S) ≅ Z'.obj (DecoratedSurface.ofExtended S),
      (∀ (S T : BordismB.ExtendedSurface) (W : BordismB S.surface T.surface) (n : ℤ)
        (N : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (IsoGraph F)))
          (S' := DecoratedSurface.ofExtended T) W)
        (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
          (S' := DecoratedSurface.ofExtended T) W)
        (G' : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C'))
          (S' := DecoratedSurface.ofExtended T) W),
        G.figure = mapFigure IsoGraph.fst N.figure →
        G'.figure = mapFigure IsoGraph.snd N.figure →
          Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
              ⟨W, G, n⟩ ≫ (Φ T).hom =
            (Φ S).hom ≫ Z'.map (S := DecoratedSurface.ofExtended S)
              (T := DecoratedSurface.ofExtended T) ⟨W, G', n⟩) ∧
      (∀ (S T : BordismB.ExtendedSurface)
        (e : (DecoratedSurface.ofExtended S : DecoratedSurface C).sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T))
        (e' : (DecoratedSurface.ofExtended S : DecoratedSurface C').sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T)),
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫ (Φ (S.sum T)).hom =
          ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj e')) ∧
      Z.unit.hom ≫ (Φ BordismB.ExtendedSurface.empty).hom = Z'.unit.hom := by
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hσ₁ : Function.Surjective (IsoGraph.fst (F := F)).obj := fun c => ⟨IsoGraph.of F c, rfl⟩
  have hσ₂ : Function.Surjective (IsoGraph.snd (F := F)).obj := IsoGraph.surjective_snd
  have hZ₁ := Z.isGraphTQFT.1
  have hZ₂ := Z'.isGraphTQFT.1
  have hU₁ := Z.isGraphTQFT.2.1
  have hU₂ := Z'.isGraphTQFT.2.1
  have hsum : ∀ S T : DecoratedSurface (IsoGraph F),
      S.marks = ∅ → T.marks = ∅ → (S.sum T).marks = ∅ := fun S T hS hT =>
    eq_empty_of_forall_notMem fun _ hp => by
      rcases hp with ⟨p, hp, -⟩ | ⟨p, hp, -⟩
      · exact notMem_empty p (hS ▸ hp)
      · exact notMem_empty p (hT ▸ hp)
  obtain ⟨Ψ, hnat, hμ, hε⟩ := exists_monoidalIso_on (Recolour.isGraphFunctor R₁ hZ₁)
    (Recolour.isGraphFunctor R₂ hZ₂) (closedValue_fst_snd hθ hD h Z Z')
    (P := fun S => S.marks = ∅)
    hsum rfl
    (fun S hS => span_pullMap_eq_top R₁ hZ₁ hU₁ (Function.surjInv_eq hσ₁)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
    (fun S hS => span_pullMap_eq_top R₂ hZ₂ hU₂ (Function.surjInv_eq hσ₂)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
    (fun S hS => eq_zero_of_forall_pullMap R₁ hZ₁ hU₁ (Function.surjInv_eq hσ₁)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
    (fun S hS => eq_zero_of_forall_pullMap R₂ hZ₂ hU₂ (Function.surjInv_eq hσ₂)
      fun p hp => absurd (hS ▸ hp) (notMem_empty p))
  let T₀ : BordismB.ExtendedSurface → DecoratedSurface (IsoGraph F) := DecoratedSurface.ofExtended
  have a₁ : ∀ S, (∅ : Set (MarkedPoint C S.surface)) =
      mark (IsoGraph.fst (F := F)) '' (T₀ S).marks := fun S => (image_empty _).symm
  have a₂ : ∀ S, (∅ : Set (MarkedPoint C' S.surface)) =
      mark (IsoGraph.snd (F := F)) '' (T₀ S).marks := fun S => (image_empty _).symm
  refine ⟨fun S => eqToIso (obj_surfaceWith (T₀ S) (a₁ S)) ≪≫ Ψ (T₀ S) rfl ≪≫
    eqToIso (obj_surfaceWith (T₀ S) (a₂ S)).symm, fun S T W n N G G' hG hG' => ?_,
    fun S T e e' => ?_, ?_⟩
  · let M : DecoratedCobordism (T₀ S) (T₀ T) := ⟨W, N, n⟩
    have f₁ : (graph R₁ N (hA := a₁ S) (hB := a₁ T)).figure = G.figure :=
      (figure_graph R₁ N).trans hG.symm
    have f₂ : (graph R₂ N (hA := a₂ S) (hB := a₂ T)).figure = G'.figure :=
      (figure_graph R₂ N).trans hG'.symm
    have d₁ : (cobordism R₁ M (a₁ S) (a₁ T)).IsDiffeomorphic ⟨W, G, n⟩ :=
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
        (BordismFigure.map_id_eq _).trans f₁, rfl⟩
    have d₂ : (cobordism R₂ M (a₂ S) (a₂ T)).IsDiffeomorphic ⟨W, G', n⟩ :=
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
        (BordismFigure.map_id_eq _).trans f₂, rfl⟩
    have m₁ := (hZ₁.map_congr _ _ d₁).symm.trans (map_cobordism R₁ Z.map M (a₁ S) (a₁ T))
    have m₂ := (hZ₂.map_congr _ _ d₂).symm.trans (map_cobordism R₂ Z'.map M (a₂ S) (a₂ T))
    exact conj_natural (obj_surfaceWith (T₀ S) (a₁ S)) (obj_surfaceWith (T₀ T) (a₁ T))
      (obj_surfaceWith (T₀ S) (a₂ S)) (obj_surfaceWith (T₀ T) (a₂ T)) m₁ m₂
      (hnat (S := T₀ S) (T := T₀ T) rfl rfl M)
  · have main : ∀ {A A' U : DecoratedSurface C} {B B' V : DecoratedSurface C'}
        {R : DecoratedSurface (IsoGraph F)} (hR : R.marks = ∅), R = (T₀ S).sum (T₀ T) →
        ∀ (pA : A = surface IsoGraph.fst (T₀ S)) (pA' : A' = surface IsoGraph.fst (T₀ T))
          (pU : U = surface IsoGraph.fst R) (pB : B = surface IsoGraph.snd (T₀ S))
          (pB' : B' = surface IsoGraph.snd (T₀ T)) (pV : V = surface IsoGraph.snd R)
          (q : A.sum A' = U) (q' : B.sum B' = V),
        (Z.μ A A').hom ≫ eqToHom (congrArg Z.obj q) ≫
            (eqToHom (congrArg Z.obj pU) ≫ (Ψ R hR).hom ≫ eqToHom (congrArg Z'.obj pV).symm) =
          ((eqToHom (congrArg Z.obj pA) ≫ (Ψ (T₀ S) rfl).hom ≫
                eqToHom (congrArg Z'.obj pB).symm) ⊗ₘ
              (eqToHom (congrArg Z.obj pA') ≫ (Ψ (T₀ T) rfl).hom ≫
                eqToHom (congrArg Z'.obj pB').symm)) ≫
            (Z'.μ B B').hom ≫ eqToHom (congrArg Z'.obj q') := by
      intro A A' U B B' V R hR hR' pA pA' pU pB pB' pV q q'
      subst hR'
      subst pA
      subst pA'
      subst pU
      subst pB
      subst pB'
      subst pV
      have key := hμ (T₀ S) (T₀ T) rfl rfl
      simp only [pullμ, Iso.trans_hom, eqToIso.hom, Category.assoc] at key
      simpa using key
    simp only [Iso.trans_hom]
    exact main rfl (ofExtended_sum S T).symm (surfaceWith_eq _ _ (a₁ S))
      (surfaceWith_eq _ _ (a₁ T)) (surfaceWith_eq _ _ (a₁ (S.sum T)))
      (surfaceWith_eq _ _ (a₂ S)) (surfaceWith_eq _ _ (a₂ T))
      (surfaceWith_eq _ _ (a₂ (S.sum T))) e e'
  · exact conj_unit (obj_surfaceWith (T₀ _) (a₁ _)) (obj_surfaceWith (T₀ _) (a₂ _)) Z.unit
      Z'.unit hε

end FieldTheoryResults.RTDefect

end
