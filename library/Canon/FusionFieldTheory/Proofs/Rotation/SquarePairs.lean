/-
Pairs of a map and a cell, along changes of the cell and of the smaller diagram.
-/
import Canon.CobordismGeneral.Values.Proofs.Pairs.SquarePairs
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath
import Canon.FusionFieldTheory.Proofs.FixedPoints.ComponentFibres
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial

/-!
# Maps out of a diagram as pairs, along families of cells

Let restriction to a subdiagram `N` and to a cell with boundary in `N` send the maps out of `T`
to the pairs by a map whose homotopy fibres are empty or contractible. Then so it does for a cell
joined to this one by a family over a contractible space whose boundaries stay in `N`, and for a
diagram whose maps into the target are those of `N`.

* `FusionFieldTheory.liftsFrom_pairsMap_iff_of_precomp`: along changes of the shape.
* `FusionFieldTheory.liftsFrom_pairsMap_iff_of_base`: along changes of the smaller diagram.
* `FusionFieldTheory.liftsFrom_pairsMap_of_family`: along a family of cells.
* `FusionFieldTheory.liftsFrom_pairsMap_of_pairsForm`: from a pairs form.
* `FusionFieldTheory.liftsFrom_pairsMap_cell`: from a cap to the cell attached in it.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite HigherCat
  HomotopicalAlgebra CobordismLow

open CobordismGeneral.Values (pairsMap)
open Canon (mapSpace)

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {Z : Local.Diagram n} {O B O' B' N N' T : Local.Diagram n} {v : O ⟶ N}
  {i : O ⟶ B} {a : N ⟶ T} {c : B ⟶ T}

/-- The product with a contractible space projects by a weak equivalence. -/
theorem isWeakEquivalence_fst_of_contractible {S : SSet.{0}} (hS : Canon.IsContractibleSSet S)
    (X : SSet.{0}) : Canon.IsWeakEquivalence (fst X S) := by
  have : IsIso (snd (Δ[0] : SSet.{0}) X) :=
    ⟨lift (SSet.stdSimplex.isTerminalObj₀.from X) (𝟙 X),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp), lift_snd _ _⟩
  rw [show fst X S = (β_ X S).hom ≫ SSet.stdSimplex.isTerminalObj₀.from S ▷ X ≫ snd _ X by simp]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp ((hS.whiskerRight X).comp (.of_isIso _))

/-- A parameter in a contractible space is local. -/
theorem isLocal_insertParam_of_contractible {S : SSet.{0}} (hS : Canon.IsContractibleSSet S)
    (X : Local.Diagram n) (s : S _⦋0⦌) : Local.IsLocal (Local.insertParam X s) :=
  Local.isLocal_of_levelwise fun d ↦ (Bridge.isWeakEquivalence_iff _).1 <|
    (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_fst_of_contractible hS (X.obj d))).1
      (by
        rw [show (Local.insertParam X s).app d ≫ fst _ _ = 𝟙 _ from lift_fst _ _]
        exact Canon.IsWeakEquivalence.id _)

variable (hZ : Canon.IsInjectivelyFibrant Z)

include hZ

/-- Pairs with a cell are a Kan complex. -/
theorem kanComplex_pairs [Mono i] (v : O ⟶ N) :
    SSet.KanComplex (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)) := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp v Z) (mapSpace.precomp i Z)
  exact isFibrant_of_fibration (pullback.fst (mapSpace.precomp v Z) (mapSpace.precomp i Z))

/-- **Along changes of the shape** which are weak equivalences on maps into the target. -/
theorem liftsFrom_pairsMap_iff_of_precomp [Mono i] {i' : O' ⟶ B'} [Mono i'] {v' : O' ⟶ N}
    {c' : B' ⟶ T} (w : v ≫ a = i ≫ c) (w' : v' ≫ a = i' ≫ c') {ψO : O' ⟶ O} {ψB : B' ⟶ B}
    (hi : i' ≫ ψB = ψO ≫ i) (hv : ψO ≫ v = v') (hc : ψB ≫ c = c')
    (hO : Canon.IsWeakEquivalence (mapSpace.precomp ψO Z))
    (hB : Canon.IsWeakEquivalence (mapSpace.precomp ψB Z)) {k : ℕ} :
    LiftsFrom (hoPullback.snd (pairsMap w Z) (𝟙 _)) k ↔
      LiftsFrom (hoPullback.snd (pairsMap w' Z) (𝟙 _)) k := by
  subst hv hc
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have : Fibration (mapSpace.precomp i' Z) := Canon.mapSpace.fibration_precomp i' hZ
  have := kanComplex_pairs hZ (i := i) v
  have := kanComplex_pairs hZ (i := i') (ψO ≫ v)
  refine liftsFrom_hoPullback_snd_iff (α := 𝟙 _) (k := pullback.map _ _ _ _ (𝟙 _)
    (mapSpace.precomp ψB Z) (mapSpace.precomp ψO Z)
    (by rw [Category.id_comp, Canon.mapSpace.precomp_comp])
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hi])) ?_
    (isWeakEquivalence_of_isIso _) ((Bridge.isWeakEquivalence_iff _).1
      (Slices.isWeakEquivalence_pullback_map_flip _ _ (.of_isIso _) hB hO))
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
      ← Canon.mapSpace.precomp_comp]

/-- **Along changes of the smaller diagram** which are weak equivalences on maps into the
target. -/
theorem liftsFrom_pairsMap_iff_of_base [Mono i] {φ : N' ⟶ N} {v' : O ⟶ N'} {a' : N' ⟶ T}
    (w : v ≫ a = i ≫ c) (w' : v' ≫ a' = i ≫ c) (hv : v' ≫ φ = v) (ha : φ ≫ a = a')
    (hφ : Canon.IsWeakEquivalence (mapSpace.precomp φ Z)) {k : ℕ} :
    LiftsFrom (hoPullback.snd (pairsMap w Z) (𝟙 _)) k ↔
      LiftsFrom (hoPullback.snd (pairsMap w' Z) (𝟙 _)) k := by
  subst hv ha
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have := kanComplex_pairs hZ (i := i) (v' ≫ φ)
  have := kanComplex_pairs hZ (i := i) v'
  refine liftsFrom_hoPullback_snd_iff (α := 𝟙 _) (k := pullback.map _ _ _ _
    (mapSpace.precomp φ Z) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, Canon.mapSpace.precomp_comp]) (by simp)) ?_
    (isWeakEquivalence_of_isIso _) ((Bridge.isWeakEquivalence_iff _).1
      (Slices.isWeakEquivalence_pullback_map_flip _ _ hφ (.of_isIso _) (.of_isIso _)))
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← Canon.mapSpace.precomp_comp]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id,
      pullback.lift_snd]

/-- **From a pairs form.** -/
theorem liftsFrom_pairsMap_of_pairsForm [Mono i] {w : v ≫ a = i ≫ c}
    {U : Set (SSet.π₀ (mapSpace B Z))} (hP : CobordismGeneral.Values.IsPairsForm w U) :
    LiftsFrom (hoPullback.snd (pairsMap w Z) (𝟙 _)) 1 := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have := kanComplex_pairs hZ (i := i) v
  obtain ⟨h, hwe⟩ := hP
  exact liftsFrom_one_of_componentsLift _ hwe

/-- **From a cap to the cell attached in it.** -/
theorem liftsFrom_pairsMap_cell [Mono i] {Q E : Local.Diagram n} {u : E ⟶ O} {i' : E ⟶ Q}
    [Mono i'] {e : Q ⟶ B} (sq : IsPushout u i' i e) {w : v ≫ a = i ≫ c}
    (w' : (u ≫ v) ≫ a = i' ≫ e ≫ c) {k : ℕ}
    (h : LiftsFrom (hoPullback.snd (pairsMap w Z) (𝟙 _)) k) :
    LiftsFrom (hoPullback.snd (pairsMap w' Z) (𝟙 _)) k := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have := kanComplex_pairs hZ (i := i) v
  have := kanComplex_pairs hZ (i := i') (u ≫ v)
  refine (liftsFrom_hoPullback_snd_iff (α := 𝟙 _)
    (k := CobordismGeneral.Values.cellPairs sq v Z) ?_ (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _)).1 h
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, CobordismGeneral.Values.cellPairs_fst, pullback.lift_fst,
      pullback.lift_fst]
  · rw [Category.assoc, CobordismGeneral.Values.cellPairs_snd, pullback.lift_snd,
      pullback.lift_snd_assoc, Canon.mapSpace.precomp_comp]

/-- **Along a family of cells** over a contractible space whose boundaries stay in the smaller
diagram, the pairs may be taken at any parameter. -/
theorem liftsFrom_pairsMap_of_family {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) (hZC : Z = Local.model C) [Mono i] {S : SSet.{0}}
    (hS : Canon.IsContractibleSSet S) (H : B ⋙ tensorRight S ⟶ T) (G : O ⋙ tensorRight S ⟶ N)
    (hG : G ≫ a = Functor.whiskerRight i (tensorRight S) ≫ H) (s t : S _⦋0⦌)
    (ws : (Local.insertParam O s ≫ G) ≫ a = i ≫ Local.insertParam B s ≫ H)
    (wt : (Local.insertParam O t ≫ G) ≫ a = i ≫ Local.insertParam B t ≫ H) {k : ℕ}
    (h : LiftsFrom (hoPullback.snd (pairsMap ws Z) (𝟙 _)) k) :
    LiftsFrom (hoPullback.snd (pairsMap wt Z) (𝟙 _)) k := by
  subst hZC
  have : Mono (Functor.whiskerRight i (tensorRight S)) := Local.mono_whiskerRight _ _
  have key (r : S _⦋0⦌) (X : Local.Diagram n) :=
    (isLocal_insertParam_of_contractible hS X r).isWeakEquivalence hC
  exact (liftsFrom_pairsMap_iff_of_precomp hZ hG wt (Local.insertParam_naturality i t) rfl rfl
    (key t O) (key t B)).1
    ((liftsFrom_pairsMap_iff_of_precomp hZ hG ws (Local.insertParam_naturality i s) rfl rfl
      (key s O) (key s B)).2 h)

end FusionFieldTheory
