import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal
import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Adjoints
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Support
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.WalkingCells

/-!
# The coherent Yoneda lemma for the walking cells in every universe

Evaluation at the generic cell is a weak equivalence from the coherent maps out of a walking cell
to the level of its multi-index, for an n-fold Segal space with Kan levels in any universe. The
walking cells are small, so this is decided on small subdiagrams of the target, and those are lifts
of diagrams in the smallest universe.

## Main definitions and results

* `CobordismLurie.FunctorCategory.evalCell`
* `CobordismLurie.FunctorCategory.isWeakEquivalence_evalCell`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLurie.FunctorCategory

open HigherCat CobordismLurie.AnyUniverse

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{u} n}

/-- The n-fold Segal condition descends to a subdiagram onto which countable ones retract. -/
theorem isNFoldSegal_diagram {Y : SubDiagram X} (hY : RetractsCountable Y)
    (hK : ∀ k, SSet.KanComplex (X.obj k)) (hX : IsNFoldSegal X) : IsNFoldSegal Y.diagram :=
  ⟨fun i k => ⟨fun _ => hY.kanComplex hK _, fun a b => hY.isHomotopyPullback_map hK
      (congrArg Prod.snd (sliceIndex_map_square (1 : ℕ) i k a b)) ((hX.1 i k).2 a b)⟩,
    fun i k l => hY.isWeakEquivalence_map hK _ (hX.2 i k l)⟩

variable (X) in
/-- Evaluation at the generic cell of a walking cell. -/
def evalCell (k : Fin n → SimplexCategory) :
    coherentNat ((NUpleSimplicialSpace.cell.{u} n).obj k) X ⟶ X.obj (op k) :=
  coherentNat.evalAt (op k) (ULift.up (Quot.mk _ (𝟙 k)))

variable (k : Fin n → SimplexCategory)

/-- Evaluation at the generic cell is natural in the target. -/
theorem postcomp_evalCell (g : X ⟶ X') :
    coherentNat.postcomp _ g ≫ evalCell X' k = evalCell X k ≫ g.app (op k) :=
  coherentNat.postcomp_evalAt g _ _

/-- Into a small n-fold Segal space with Kan levels evaluation at the generic cell is a weak
equivalence. -/
theorem isWeakEquivalence_evalCell_of_small (hX : IsSmallDiagram X)
    (hK : ∀ k, SSet.KanComplex (X.obj k)) (hS : IsNFoldSegal X) :
    IsWeakEquivalence (evalCell X k) := by
  obtain ⟨Z, ⟨e⟩⟩ := exists_iso_comp_uliftFunctor.{u} X hX
  have hL : ∀ k, SSet.KanComplex ((Z ⋙ SSet.uliftFunctor.{u}).obj k) := fun k =>
    have := hK k
    kanComplex_of_isIso (e.hom.app k)
  have hZ : ∀ k, SSet.KanComplex (Z.obj k) := fun k =>
    have : SSet.KanComplex (SSet.uliftFunctor.{u}.obj (Z.obj k)) := hL k
    kanComplex_of_uliftFunctor.{u} _
  let i : (NUpleSimplicialSpace.cell.{u} n).obj k ≅
      (NUpleSimplicialSpace.cell.{0} n).obj k ⋙ SSet.uliftFunctor.{u} :=
    NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.toIso
      { toFun := fun z => ULift.up.{u} (ULift.up.{0} z.down)
        invFun := fun z => ULift.up.{u} z.down.down
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h₁ : IsWeakEquivalence ((coherentNatLiftIso _ Z).hom ≫ coherentNat.precomp i.hom _) :=
    (isWeakEquivalence_of_isIso _).comp
      (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hL)
  have h₂ := Bridge.isWeakEquivalence_postcomp ((NUpleSimplicialSpace.cell.{u} n).obj k)
    (fun d => isWeakEquivalence_of_isIso (e.hom.app d)) hL hK
  have h : ((coherentNatLiftIso _ Z).hom ≫ coherentNat.precomp i.hom _) ≫ evalCell _ k =
      SSet.uliftFunctor.{u}.map (coherentNat.evalAt (G := Z) (op k)
        (NUpleSimplicialSpace.genericCell k)) :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  refine IsWeakEquivalence.of_comp_left h₂ ?_
  rw [postcomp_evalCell]
  refine (IsWeakEquivalence.of_comp_left h₁ ?_).comp (isWeakEquivalence_of_isIso _)
  rw [h]
  exact CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map.{u}
    (isWeakEquivalence_evalAt_genericCell k hZ (isNFoldSegal_of_uliftFunctor (hS.of_iso e.symm)))

/-- **The coherent Yoneda lemma for the walking cells**: into an n-fold Segal space with Kan levels
evaluation at the generic cell is a weak equivalence. -/
theorem isWeakEquivalence_evalCell (hK : ∀ k, SSet.KanComplex (X.obj k)) (hX : IsNFoldSegal X) :
    IsWeakEquivalence (evalCell X k) := by
  have hcell : IsSmallDiagram ((NUpleSimplicialSpace.cell.{u} n).obj k) := fun l _ =>
    inferInstanceAs (Small.{0} (ULift.{u}
      (Quot (NUpleSimplicialSpace.CellRel (l := l.unop) (k := k)))))
  have := Bridge.kanComplex_coherentNat ((NUpleSimplicialSpace.cell.{u} n).obj k) hK
  have := hK (op k)
  refine isWeakEquivalence_of_subDiagrams (X := X) _
    (fun Y => (∀ k, SSet.KanComplex (Y.diagram.obj k)) ∧ IsWeakEquivalence (evalCell Y.diagram k))
    (fun Y _ => coherentNat ((NUpleSimplicialSpace.cell.{u} n).obj k) Y.diagram)
    (fun Y _ => Y.diagram.obj (op k)) (fun Y _ => evalCell Y.diagram k)
    (fun Y _ => coherentNat.postcomp _ Y.incl) (fun Y _ => Y.incl.app (op k))
    (fun Y _ => postcomp_evalCell k Y.incl) (fun Y _ => Y.incl_injective _)
    (fun K hs s => ?_) (fun K hs s => ?_) fun T hT => ?_
  · obtain ⟨T, hT, hY⟩ := exists_coherentNat_support hcell hs s
    exact ⟨T, hT, fun Y _ => hY Y⟩
  · have := hs
    obtain ⟨T, hT, hmem⟩ := exists_small_subDiagram_mem (X := X) (ι := Σ j, K.obj j)
      (fun p => (op k, p.1)) fun p => s.app p.1 p.2
    exact ⟨T, hT, fun Y _ hY => Y.exists_app_lift (op k) s fun j a => hY _ (hmem ⟨j, a⟩)⟩
  · obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable T hT
    have hKY := hret.kanComplex hK
    have hw := isWeakEquivalence_evalCell_of_small k hY.isSmallDiagram hKY
      (isNFoldSegal_diagram hret hK hX)
    exact ⟨Y, ⟨hKY, hw⟩, hTY, Bridge.kanComplex_coherentNat _ hKY, hKY _, hw⟩

end CobordismLurie.FunctorCategory
