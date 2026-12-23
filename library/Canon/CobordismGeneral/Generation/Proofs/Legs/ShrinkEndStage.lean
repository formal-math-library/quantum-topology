import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEndData
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEndNatural
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarLinks

/-!
# The end of the shrink as a stage

With the marks of the star part as factors the models at the end of the shrink, constant along the
interval, are a stage of a straightening.  Its deformation starts where the shrink ends.

## Main definitions

* `CobordismGeneral.Generation.starShrinkEnd`: the models.

## Main results

* `CobordismGeneral.Generation.isAxisStage_starShrinkEnd`: they form a stage.
* `CobordismGeneral.Generation.initial_starShrinkEnd`: it starts at the end of the shrink.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open CobordismGeneral.Sites (familyOf)
open scoped unitInterval

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)}
  (hQo : IsOpen {z | Q (ofJet (z : SymmetricJet (j + 2)).1)})

variable (p d) in
/-- The models at the end of the shrink, constant along the interval. -/
def starShrinkEnd ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) :
    AxisModel (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card :=
  ((starChart x).shrinkEnd (starMark hQo x)).comap ⟨Prod.fst, continuous_fst⟩

/-- **The ends of the shrink form a stage**, when the condition lies in the allowed data and
passes to positive multiples of the Hessian across the axis. -/
theorem isAxisStage_starShrinkEnd (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (hQc : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
        (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) →
          Q J → Q J') :
    IsAxisStage (starShrinkEnd p d hQo) where
  birth _ x := ((starChart x).isAxisBirth_shrinkEnd (isEndFactor_starMark hQo x (starChart x)) hQc
    fun s ↦ isAxisMargin_starMark hQo x (starChart x) s).comap _
  face L L' f x := by
    obtain ⟨Ψ, hΨ⟩ := (starChart x).exists_isLinearChange_shrinkEnd f.unop
      (NatTrans.naturality_apply (starPart p Q d).ι f x)
      (starChart ((starPart p Q d : SSet.{0}).map f x)) (L := starMark hQo x)
      (starMark_map hQo x f)
    exact ⟨_, hΨ.comap (⟨Prod.fst, continuous_fst⟩ :
      C(Canon.TopologicalSimplex L'.unop.len × I, Canon.TopologicalSimplex L'.unop.len))⟩
  slope _ x q X hX := (starChart x).isBirthSlope_shrinkEnd
    (isEndFactor_starMark hQo x (starChart x)) hQ x.2.2 (Ioo_subset_Icc_self (hX 0))
  rise _ x q hno X hX :=
    (starChart x).deriv_profile_shrinkEnd_ne (L := starMark hQo x) hno hX
  fall _ x q hneg :=
    (starChart x).exists_deriv_profile_shrinkEnd_neg (L := starMark hQo x) hneg

/-- **The stage starts at the end of the shrink.** -/
theorem initial_starShrinkEnd (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (hQc : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
        (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) →
          Q J → Q J') :
    (isAxisStage_starShrinkEnd hQo hQ hQc).initial = starShrunk (p := p) (d := d) hQo :=
  funext fun L ↦ funext fun x ↦
    (((starChart x).isAxisModel_shrinkEnd (isEndFactor_starMark hQo x (starChart x))).family_comap
        (⟨Prod.fst, continuous_fst⟩ : C(Canon.TopologicalSimplex L.unop.len × I,
          Canon.TopologicalSimplex L.unop.len)) (a := L.unop) _).trans
      ((starChart x).shrinkFamily_eq_family (isEndFactor_starMark hQo x (starChart x))
        ((starChart x).isPlaced_shrinkStage _ (fun s ↦ (one_lt_starMark hQo x s).le)
          fun s ↦ isScaleFactor_starMark hQo x (starChart x) s)
        (b := L.unop) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : I)))
        (fun s ↦ (shrinkStage_finish _ _ s).1) (fun s ↦ (shrinkStage_finish _ _ s).2.1)
        fun s ↦ (shrinkStage_finish _ _ s).2.2).symm

end CobordismGeneral.Generation
