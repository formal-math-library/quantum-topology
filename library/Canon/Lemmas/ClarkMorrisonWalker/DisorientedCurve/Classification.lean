/-
Disoriented smoothings are the classes of closed disoriented one-manifolds.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Existence
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Isomorphism
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Realisation

/-!
# The classification of closed disoriented one-manifolds

## Main results

* `ClarkMorrisonWalker.DisorientedSmoothing.exists_equiv_disorientedCurve`: the disoriented
  smoothings, up to isomorphism, are the closed disoriented one-manifolds up to homeomorphism.
* `ClarkMorrisonWalker.DisorientedCurve.HasType.of_smoothingIso`: a closed disoriented one-manifold
  has with one type all the isomorphic ones.
-/

open Sum

namespace ClarkMorrisonWalker

/-- A closed disoriented one-manifold of the type `S` has the isomorphic type `S'` as well. -/
theorem DisorientedCurve.HasType.of_smoothingIso {X : DisorientedCurve}
    {S S' : DisorientedSmoothing} (h : X.HasType S) (σ : SmoothingIso S' S) : X.HasType S' := by
  obtain ⟨P⟩ := h
  have hi (i : S'.Source × Bool) :
      S.interval (σ.source i.1, i.2) = (σ.sink (S'.interval i).1, (S'.interval i).2) :=
    σ.interval_source i.1 i.2
  refine ⟨{
    mark := P.mark ∘ σ.mark
    circle := P.circle ∘ σ.circle
    interval := fun i => P.interval (σ.source i.1, i.2)
    contMDiff_circle := fun c => P.contMDiff_circle _
    contMDiffOn_interval := fun i => P.contMDiffOn_interval _
    interval_zero := fun i => P.interval_zero _
    interval_one := fun i => (P.interval_one _).trans (by rw [hi]; rfl)
    bijective := ?_
    isPositive_circle := fun c => P.isPositive_circle _
    isPositive_interval := fun i => P.isPositive_interval _
    pointsToSide_start := fun i => P.pointsToSide_start (σ.source i.1, i.2)
    pointsToSide_finish := fun i => by
      simpa only [hi] using P.pointsToSide_finish (σ.source i.1, i.2) }⟩
  convert P.bijective.comp (σ.mark.sumCongr <| (σ.circle.prodCongr (Equiv.refl _)).sumCongr <|
    (σ.source.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).bijective using 1
  ext (m | ⟨c, w⟩ | ⟨i, t⟩) <;> rfl

/-- **Disoriented smoothings are the closed disoriented one-manifolds up to homeomorphism.**  The
classes of closed disoriented one-manifolds, up to homeomorphisms that keep marks, orientations and
fringes, are in bijection with the disoriented smoothings up to bijections of circles, sources and
sinks under which the intervals correspond.  The smoothing of a manifold records of which circles
and intervals it is made. -/
theorem DisorientedSmoothing.exists_equiv_disorientedCurve :
    Equivalence DisorientedCurve.Homeomorphic ∧
    Equivalence (fun S S' : DisorientedSmoothing => Nonempty (SmoothingIso S S')) ∧
    ∃ e : Quot DisorientedCurve.Homeomorphic ≃
        Quot fun S S' : DisorientedSmoothing => Nonempty (SmoothingIso S S'),
      ∀ (X : DisorientedCurve) (S : DisorientedSmoothing),
        e (Quot.mk _ X) = Quot.mk _ S ↔ X.HasType S := by
  choose Y hY using DisorientedCurve.exists_disorientedSmoothing
  choose R hR using DisorientedCurve.exists_hasType
  have hself {X : DisorientedCurve} {S S'} (h : X.HasType S) (h' : X.HasType S') :
      Nonempty (SmoothingIso S S') :=
    (h.homeomorphic_iff h').1 ((h.homeomorphic_iff h).2 ⟨.refl S⟩)
  have heq : Equivalence fun S S' : DisorientedSmoothing => Nonempty (SmoothingIso S S') :=
    ⟨fun S => ⟨.refl S⟩, fun ⟨σ⟩ => hself (hR _) ((hR _).of_smoothingIso σ),
      fun ⟨σ⟩ ⟨τ⟩ => hself (((hR _).of_smoothingIso τ).of_smoothingIso σ) (hR _)⟩
  have hiff (X X') : X.Homeomorphic X' ↔ Nonempty (SmoothingIso (Y X) (Y X')) :=
    (hY X).homeomorphic_iff (hY X')
  refine ⟨⟨fun X => (hiff X X).2 (heq.refl _), fun h => (hiff _ _).2 (heq.symm ((hiff _ _).1 h)),
    fun h h' => (hiff _ _).2 (heq.trans ((hiff _ _).1 h) ((hiff _ _).1 h'))⟩, heq,
    Equiv.ofBijective (Quot.map Y fun X X' => (hiff X X').1) ⟨?_, ?_⟩, fun X S => ?_⟩
  · rintro ⟨X⟩ ⟨X'⟩ h
    exact Quot.sound ((hiff X X').2 ((heq.quot_mk_eq_iff _ _).1 h))
  · rintro ⟨S⟩
    exact ⟨Quot.mk _ (R S), Quot.sound (hself (hY _) (hR S))⟩
  · refine (heq.quot_mk_eq_iff (Y X) S).trans ⟨fun h => ?_, hself (hY X)⟩
    obtain ⟨σ⟩ := heq.symm h
    exact (hY X).of_smoothingIso σ

end ClarkMorrisonWalker
