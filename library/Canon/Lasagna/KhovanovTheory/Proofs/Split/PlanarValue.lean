/-
The integral value of a planar isotopy between frames of one record.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackClasses
import Canon.Bridge.Proofs.ClarkMorrisonWalker.UnionSign
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Lemmas.BarNatan.MovieCompEntry
import Canon.Lemmas.BarNatan.MovieRelabel
import Canon.Lemmas.Export.LinkHom.ColourGluing

/-!
# Planar isotopies between frames of one record

Two frames that show one record have the same colours and the same phase, so the value of a
planar isotopy between them is the identity.

## Main results

* `ClarkMorrisonWalker.recordPhase_eq_of_isPlaneRecord`;
* `ClarkMorrisonWalker.IsIntegralValue.of_isPlanarIsotopy_frames`.
-/

noncomputable section

open CategoryTheory

open BarNatan (OrientedTangleDiagram Movie MovieStep khovanovTQFT GradedModuleCatB Cob3l)
open Canon.LinkHomology (windingCycle)

namespace ClarkMorrisonWalker

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X : OrientedTangleDiagram []} {F G : Knot.Frame X.toCode}

/-- Two frames that show one record have one phase. -/
theorem recordPhase_eq_of_isPlaneRecord (hF : X.IsPlaneRecord F) (hG : X.IsPlaneRecord G) :
    recordPhase X F = recordPhase X G :=
  hF.recordPhase_eq.trans hG.recordPhase_eq.symm

/-- The chain map of the step that renames nothing is the identity. -/
theorem map_relabel_refl (h : X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _)) :
    (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) h).map (so X) (so X) = 𝟙 _ := by
  have he : (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) h).entry =
      BarNatan.cubeDelta fun u => Cob3l.of (X.smoothing u) := by
    funext a a'
    show BarNatan.relabelEntry (Equiv.refl _) _ (Equiv.refl _) a a' = _
    by_cases ha : a = a'
    · subst ha
      exact (BarNatan.relabelEntry_refl a).trans (by simp [BarNatan.cubeDelta])
    · rw [BarNatan.relabelEntry, if_neg fun hc => ha (funext fun c => (hc c).symm)]
      simp [BarNatan.cubeDelta, ha]
  have hmap : ∀ x (hx : BarNatan.IsChainMap X X x),
      x = (BarNatan.cubeDelta fun u => Cob3l.of (X.smoothing u)) →
      BarNatan.bracketMap X X (so X) (so X) x hx = 𝟙 _ := by
    rintro x hx rfl
    exact BarNatan.bracketMap_cubeDelta _ _
  exact hmap _ _ he

/-- **A planar isotopy between two frames that show one record has the identity as value.** -/
theorem IsIntegralValue.of_isPlanarIsotopy_frames (hF : X.IsPlaneRecord F)
    (hG : X.IsPlaneRecord G) {I : Knot.LinkCobordism F.link G.link}
    (h : Knot.IsPlanarIsotopy F G I) : IsIntegralValue so F G I fun _ => LinearMap.id := by
  have h0 : X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _) :=
    ⟨fun x => by rw [BarNatan.TangleDiagram.relabel_refl_zero,
      BarNatan.TangleDiagram.relabel_refl_zero], fun c => (Bool.xor_false _).symm,
      fun x => by rw [BarNatan.TangleDiagram.relabel_refl_zero], Equiv.refl _,
      fun x => by rw [BarNatan.TangleDiagram.relabel_refl_zero]; rfl, rfl,
      fun l => (congrFun Sym2.map_id' (X.sides l)).symm, fun _ => rfl⟩
  set σ : MovieStep X X := .relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) h0
  have hd : ∀ d : X.toCode.1.Dart, h0.mapDart d = d := fun d =>
    Prod.ext rfl (add_zero d.2)
  have hreal : σ.toKnot.IsRealizedBy F F (Knot.LinkCobordism.cylinder F.link) := by
    obtain ⟨n, L, D, hp, comp, par, hX, loop⟩ := F
    exact h0.isRealizedBy_cylinder (fun d => by rw [hd]) (fun d => by rw [hd]) fun l => rfl
  have hshown : σ.toKnot.IsShownBy F G I :=
    ⟨F, F, _, _, I, F.isPlanarIsotopy_cylinder_self, hreal, h,
      (Knot.LinkCobordism.isotopic_cylinder_stack I).comp
        (Knot.LinkCobordism.IsotopicB.stack_left
          (Knot.LinkCobordism.isotopic_cylinder_stack _) I)⟩
  obtain ⟨ε, hval, hε⟩ := exists_isIntegralValue_stepSign (so := so) hshown
  have hm : ((Movie.nil X).snoc σ).map so = 𝟙 _ :=
    (Category.id_comp _).trans (map_relabel_refl h0)
  have hpair : stepPairing so σ F G = 1 :=
    (stepPairing_eq_colourValue_entry (σ := σ) hF hG rfl rfl (𝟙 _)
      ((CategoryTheory.Functor.map_id _ _).trans
        (show σ.entry _ _ = _ from BarNatan.relabelEntry_refl _).symm)).trans
        (Export.colourValue_id _ _)
  have hone : ε = 1 := by
    rw [hpair, mul_one, recordPhase_eq_of_isPlaneRecord hF hG] at hε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · exact absurd hε (by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        exact fun e => (recordPhase X G).ne_zero (neg_eq_self.1 e))
  convert hval using 1
  funext r
  subst hone
  rw [Units.val_one, one_smul, Movie.homologyMap, hm]
  refine Eq.symm ((congrArg ModuleCat.Hom.hom ?_).trans ModuleCat.hom_id)
  exact (congrArg ((BarNatan.homology _ r).map ·) (CategoryTheory.Functor.map_id _ _)).trans
    (CategoryTheory.Functor.map_id _ _)

end ClarkMorrisonWalker

end
