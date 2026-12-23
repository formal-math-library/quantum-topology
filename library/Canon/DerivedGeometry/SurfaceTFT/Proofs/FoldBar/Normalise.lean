import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Descent
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.Tuples
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleValues
import Canon.Lemmas.InfinityCat.SpanDiagram.EdgeFactorisation

/-!
# Forward edges over folds from those of pairs

A map of tuples over a fold of two points is the map of a pair of stacks `(A, B) ⟶ (P)` between
two renamings of positions.  So for the forward edges of products over `S` to be coCartesian it is
enough that those of pairs are.

## Main results

* `FieldTheoryResults.SurfaceTFT.sendsProductsToCoCartesian_of_foldMap`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- A map over a fold of two points is a pair map between renamings of positions. -/
theorem exists_eq_rename_foldMap {Y Z : PointedTuple (PerfectOver S)} (g : Y ⟶ Z)
    (i₁ i₂ : Fin Y.index.card) (j : Fin Z.index.card) (h₁ : g.index i₁ = some j)
    (h₂ : g.index i₂ = some j) (hne : i₁ ≠ i₂) (hall : ∀ i, i = i₁ ∨ i = i₂)
    (huniq : ∀ j', j' = j) :
    ∃ (s : Y ⟶ pairTuple (Y.obj i₁) (Y.obj i₂)) (t : singleTuple (Z.obj j) ⟶ Z),
      g = s ≫ foldMap (g.map i₁ j h₁) (g.map i₂ j h₂) ≫ t ∧
        (FinPtd.IsInert (PointedTuple.toFinPtd.map s) ∧
          ∀ i l (h : s.index i = some l), IsIso (s.map i l h)) ∧
        FinPtd.IsInert (PointedTuple.toFinPtd.map t) ∧
          ∀ i l (h : t.index i = some l), IsIso (t.map i l h) := by
  have h10 : ¬(if i₂ = i₁ then (0 : Fin 2) else 1) = 0 := by simp [Ne.symm hne]
  let s : Y ⟶ pairTuple (Y.obj i₁) (Y.obj i₂) :=
    { index := fun i => some (if i = i₁ then (0 : Fin 2) else 1)
      map := fun i l h => eqToHom (by
        obtain rfl := Option.some.inj h
        rcases hall i with rfl | rfl
        · simp
        · simp [Ne.symm hne]) }
  let t : singleTuple (Z.obj j) ⟶ Z :=
    { index := fun _ => some j
      map := fun _ l h => eqToHom (congrArg Z.obj (Option.some.inj h).symm) }
  refine ⟨s, t, Hom.ext' ?_ ?_, ⟨fun (l : Fin 2) => ?_, ?_⟩, fun l => ?_, ?_⟩
  · funext i
    rcases hall i with rfl | rfl
    · rw [h₁]
      rfl
    · rw [h₂]
      rfl
  · intro i l hl hr
    obtain rfl := huniq l
    refine Eq.symm ((Hom.comp_map s (foldMap _ _ ≫ t) (j := if i = i₁ then (0 : Fin 2) else 1)
      rfl rfl hr).trans ((congrArg (· ≫ _) (Hom.comp_map (foldMap _ _) t (j := (0 : Fin 1))
        rfl rfl rfl)).trans ?_))
    simp only [s, t, foldMap]
    rcases hall i with rfl | rfl
    · have key : ∀ (p : Fin 2) (e : (![Y.obj i, Y.obj i₂] p) = Y.obj i), p = 0 →
          (eqToHom rfl ≫ Fin.cases (motive := fun p => Z.obj l ⟶ ![Y.obj i, Y.obj i₂] p)
            (g.map i l h₁) (fun p => match p with | ⟨0, _⟩ => g.map i₂ l h₂) p) ≫ eqToHom e =
              g.map i l hl := by
        rintro p e rfl
        exact (Category.comp_id _).trans (Category.id_comp _)
      exact key _ _ (if_pos rfl)
    · have key : ∀ (p : Fin 2) (e : (![Y.obj i₁, Y.obj i] p) = Y.obj i), p = 1 →
          (eqToHom rfl ≫ Fin.cases (motive := fun p => Z.obj l ⟶ ![Y.obj i₁, Y.obj i] p)
            (g.map i₁ l h₁) (fun p => match p with | ⟨0, _⟩ => g.map i l h₂) p) ≫ eqToHom e =
              g.map i l hl := by
        rintro p e rfl
        exact (Category.comp_id _).trans (Category.id_comp _)
      exact key _ _ (if_neg (Ne.symm hne))
  · fin_cases l
    · exact ⟨i₁, congrArg some (if_pos rfl), fun i hi => (hall i).resolve_right fun e => h10 (by
        subst e
        exact Option.some.inj hi)⟩
    · exact ⟨i₂, congrArg some (if_neg (Ne.symm hne)), fun i hi => (hall i).resolve_left fun e => by
        subst e
        exact absurd ((if_pos rfl).symm.trans (Option.some.inj hi)) Fin.zero_ne_one⟩
  · intro i l h
    dsimp only [s]
    infer_instance
  · exact ⟨(0 : Fin 1), congrArg some (huniq l).symm, fun i _ => Subsingleton.elim (α := Fin 1) _ _⟩
  · intro i l h
    dsimp only [t]
    exact ⟨eqToHom (congrArg Z.obj (Option.some.inj h)), eqToHom_trans _ _, eqToHom_trans _ _⟩

variable (hS : IsPerfectQC S) (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))

/-- **It is enough to treat the maps of pairs.** -/
theorem sendsProductsToCoCartesian_of_foldMap
    (h : ∀ {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B), IsProductOver φA.hom φB.hom →
      IsCoCartesianEdge (baseProj hS Φ hΦ hpure) ((moduleMap hS Φ hΦ hpure).app _
        (spanDiagramsOver.forward isAdmissible_forward (n := ⦋1⦌)
          (ComposableArrows.mk₁ (foldMap φA φB))))) :
    SendsProductsToCoCartesian hS Φ hΦ hpure := by
  intro Y Z g i₁ i₂ j h₁ h₂ hne hall huniq hprod
  have hpin : InnerFibration PrLTensor.proj.{u, u + 1} :=
    (PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1}
      hasUniversalObject.{u}).isCoCartesianFibration.1
  have hin : InnerFibration (baseProj hS Φ hΦ hpure) :=
    commutativeModules.innerFibration_overProj _
  obtain ⟨s, t, hg, ⟨hs, hs'⟩, ht, ht'⟩ := exists_eq_rename_foldMap g i₁ i₂ j h₁ h₂ hne hall huniq
  have pure {U V : PointedTuple (PerfectOver S)} (r : U ⟶ V)
      (hr : FinPtd.IsInert (PointedTuple.toFinPtd.map r))
      (hr' : ∀ i l (h : r.index i = some l), IsIso (r.map i l h)) :=
    spanDiagramsOver.isCoCartesianEdge_toModules_forward_of_pure
      (isTerminalBasePoint hS) hpin Φ hpure hΦ _ (isAdmissible_pushDiagram hS)
      (spanDiagramsOver.isCoCartesianEdge_push_degenerate (isTerminalBasePoint hS) Φ hpure
        (isAdmissible_pushDiagram hS))
      (isOperadMap_unitsValue hS Φ hΦ hpure) isAdmissible_forward r hr hr'
  rw [hg]
  exact spanDiagramsOver.isCoCartesianEdge_forward_comp (moduleMap hS Φ hΦ hpure)
    isAdmissible_forward hin s _ (pure s hs hs')
    (spanDiagramsOver.isCoCartesianEdge_forward_comp (moduleMap hS Φ hΦ hpure)
      isAdmissible_forward hin _ t (h _ _ hprod) (pure t ht ht'))

end FieldTheoryResults.SurfaceTFT

end
