/-
Lifts up to a unit as commuting squares of chain maps.
-/
import Canon.BarNatan.ReidemeisterFrame
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.MovieRelabelDegree
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.Export.LinkHom.ComparisonComplex

/-!
# Lifts up to a unit as commuting squares of chain maps

Comparisons are isomorphisms of complexes.  Under them a chain map of disoriented complexes lifts
the entries of a step of a movie up to a unit exactly if it is a unit multiple of the chain map of
the step, oriented alternately.

## Main results

* `BarNatan.MovieStep.entry_eq_zero_of_height_ne`: a step has no entries between states of
  different heights.
* `Export.isLiftUpToUnit_iff`: lifts up to a unit as commuting squares.
-/

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker FurtherTheory.RTDefect

namespace BarNatan

/-- The entries of a local step vanish between states of different heights. -/
theorem LocalStep.entry_eq_zero_of_height_ne {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (a : L.State) (a' : L'.State)
    (h : (cubeHeight a : ℤ) - L.numNegative ≠ cubeHeight a' - L'.numNegative) :
    σ.entry a a' = 0 := by
  by_cases hσ : σ.IsReidemeister
  · obtain ⟨E, hE⟩ := hσ.exists_localEquiv
    exact hE ▸ E.support a a' h
  · refine absurd ?_ h
    cases σ
    case r1 | r1Inv | r2 | r2Inv | r3 | r3Inv => exact absurd trivial hσ
    all_goals rfl

/-- The entries of a step of a movie vanish between states of different heights. -/
theorem MovieStep.entry_eq_zero_of_height_ne {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (a : X.State) (a' : Y.State)
    (h : (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight a' - Y.numNegative) :
    σ.entry a a' = 0 := by
  cases σ with
  | relabel e r π hr =>
    refine relabelEntry_eq_zero e r π fun ha => h ?_
    rw [ha, cubeHeight_cubeReindex, hr.numNegative_eq.1]
  | @act d s₀ ss D L L' σ T m J ν hJ m' J' ν' hJ' =>
    by_cases hne : ∃ j : Fin d, pieceState (withActive L T) a j.succ ≠
        pieceState (withActive L' T) a' j.succ
    · obtain ⟨j, hj⟩ := hne
      exact D.actEntry_eq_zero_of_ne σ.entry T J ν hJ J' ν' hJ' a a' hj
    push Not at hne
    refine Eq.trans ?_ (D.actEntry_zero T J ν hJ J' ν' hJ' a a')
    have h1 : ∀ {M : OrientedTangleDiagram s₀} {n : ℕ}
        (K : D.PieceRegion (withActive M T) → Fin n) (μ) (hK)
        (c : (D.composite (withActive M T) K μ hK).State),
        cubeHeight c = @cubeHeight M.Crossing _ (pieceState (withActive M T) c 0) +
          ∑ l : Fin d, cubeHeight (pieceState (withActive M T) c l.succ) :=
      fun {M n} K μ hK c => (D.toPlanarArcCode.toArcDiagram.cubeHeight_eq_sum_pieceState
        D.toPlanarArcCode.isRegions.1
        (fun i => ((withActive M T) i).toTangleDiagram) c).trans (Fin.sum_univ_succ _)
    have hs : ∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ) =
        ∑ l : Fin d, cubeHeight (pieceState (withActive L' T) a' l.succ) :=
      Finset.sum_congr rfl fun l _ => congrArg cubeHeight (hne l)
    rw [h1 J ν hJ a, h1 J' ν' hJ' a', D.numNegative_composite_withActive T J ν hJ,
      D.numNegative_composite_withActive T J' ν' hJ', hs] at h
    show D.actEntry σ.entry T J ν hJ J' ν' hJ' a a' = _
    unfold OrientedPlanarArcCode.actEntry
    rw [σ.entry_eq_zero_of_height_ne (pieceState (withActive L T) a 0)
      (pieceState (withActive L' T) a' 0) fun e => h (by push_cast; linarith)]

end BarNatan

attribute [local instance] TensorCat.matCompletionLinear

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
  {so : LinearOrder X.State} {so' : LinearOrder Y.State}

variable (R ω) in
/-- A chain map of formal complexes, carried by the functor that orients alternately. -/
abbrev alternatingMap (f : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')) :
    alternatingComplex R ω X so ⟶ alternatingComplex R ω Y so' :=
  ((matFunctor (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω)).mapHomologicalComplex _).map f.hom

/-- The entries of the chain map of a step, oriented alternately, are those of the step. -/
theorem alternatingMap_map_f (σ : MovieStep X Y) (r : ℤ) (a b) :
    (alternatingMap R ω (σ.map so so')).f r a b =
      (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
        (σ.entry (summandState (R := R) (ω := ω) so r a).1
          (summandState (R := R) (ω := ω) so' r b).1) := by
  have h : (σ.map so so').hom.f r = cubeMatrix σ.entry so X.numNegative r so' Y.numNegative r := by
    refine (bracketMap_hom_f X Y so so' σ.entry (MovieStep.isChainMap_entry σ) r).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  show (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map ((σ.map so so').hom.f r a b) = _
  rw [h]
  rfl

/-- **Lifts up to a unit as commuting squares of chain maps**: a chain map of disoriented complexes
lifts the entries of a step up to a unit if and only if, under the isomorphisms of complexes that
the comparisons are, it is a unit multiple of the chain map of the step. -/
theorem isLiftUpToUnit_iff (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) (σ : MovieStep X Y) :
    IsLiftUpToUnit κ κ' φ σ.entry ↔ ∃ u : Rˣ, (κ.complexIso so).hom ≫ φ =
      (u : R) • (alternatingMap R ω (σ.map so so') ≫ (κ'.complexIso so').hom) := by
  have hl : ∀ r a (b : Y.toCode.1.StateLayer Y.toCode.2 r),
      ((κ.complexIso so).hom ≫ φ).f r a b =
        (κ.iso (summandState so r a).1).hom ≫ chainEntry φ (summandState so r a).1 b.1 := by
    intro r a b
    refine (Mat_.comp_apply ((κ.complexIso so).hom.f r) (φ.f r) a b).trans ?_
    refine (Fintype.sum_eq_single (summandEquiv so r a) fun c hc => ?_).trans ?_
    · rw [κ.complexIso_hom_f_of_ne so r a c hc.symm, Limits.zero_comp]
    · exact congrArg₂ (· ≫ ·) (κ.complexIso_hom_f_self so r a)
        (chainEntry_eq_f φ (summandState so r a) b).symm
  have hr : ∀ r a b, (alternatingMap R ω (σ.map so so') ≫ (κ'.complexIso so').hom).f r a
      (summandEquiv so' r b) = (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
        (σ.entry (summandState (R := R) (ω := ω) so r a).1
          (summandState (R := R) (ω := ω) so' r b).1) ≫ (κ'.iso (summandState so' r b).1).hom := by
    intro r a b
    refine (Mat_.comp_apply ((alternatingMap R ω (σ.map so so')).f r)
      ((κ'.complexIso so').hom.f r) a _).trans ?_
    refine (Fintype.sum_eq_single b fun c hc => ?_).trans ?_
    · rw [κ'.complexIso_hom_f_of_ne so' r c _ fun h => hc ((summandEquiv so' r).injective h),
        Limits.comp_zero]
    · exact congrArg₂ (· ≫ ·) (alternatingMap_map_f σ r a b) (κ'.complexIso_hom_f_self so' r b)
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    ext r a b
    obtain ⟨b, rfl⟩ := (summandEquiv (R := R) (ω := ω) so' r).surjective b
    refine (hl r a _).trans ((congrArg _ (hu _ _)).trans ?_)
    refine (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg ((u : R) • ·) ?_).trans
      (congrArg ((u : R) • ·) (hr r a b).symm))
    exact Iso.hom_inv_id_assoc _ _
  · rintro ⟨u, hu⟩
    refine ⟨u, fun s t => ?_⟩
    by_cases h : Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 s
    · obtain ⟨⟨r, a⟩, rfl⟩ := (allSummands (R := R) (ω := ω) so).surjective s
      obtain ⟨b, hb⟩ := (summandState_bijective (R := R) (ω := ω) so' r).2
        ⟨t, h.trans (summandState so r a).2⟩
      obtain rfl : (summandState so' r b).1 = t := congrArg (fun t => t.1) hb
      have e := congrFun (congrFun (congrArg (fun f => f.f r) hu) a) (summandEquiv so' r b)
      exact ((Iso.eq_inv_comp _).2 ((hl r a _).symm.trans (e.trans
        (congrArg ((u : R) • ·) (hr r a b))))).trans (Linear.comp_smul _ _ _ _ _ _)
    · refine (chainEntry_eq_zero φ h).trans ?_
      have h0 : (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (σ.entry s t) = 0 :=
        (congrArg _ (σ.entry_eq_zero_of_height_ne s t fun e => h
          ((stateHeight_eq_sub t).trans (e.symm.trans (stateHeight_eq_sub s).symm)))).trans
          (Functor.map_zero _ _ _)
      exact ((congrArg (fun z => (u : R) • ((κ.iso s).inv ≫ z ≫ (κ'.iso t).hom)) h0).trans
        ((congrArg ((u : R) • ·) ((congrArg (_ ≫ ·) Limits.zero_comp).trans
          Limits.comp_zero)).trans (smul_zero _))).symm

end Export
