/-
Cobordisms with one formal value, from pair twins.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.PairTwin
import Canon.Bridge.Proofs.BarNatan.DrawnValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieMatrices

/-!
# Cobordisms with one formal value

The formal value of a cobordism between drawn ends is taken up to sign.  So two cobordisms with
movies whose matrices are pair twins, nothing being switched at the ends, have one value; and if
two cobordisms have one value between some drawings of their ends they have one between all
drawings.

## Main results

* `Canon.LinkCobordism.exists_isFormalValue`;
* `Canon.LinkCobordism.exists_isFormalValue_of_pairTwin`;
* `Knot.LinkCobordism.exists_isFormalValue_changeDrawings`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace Canon.LinkCobordism

open BarNatan LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {L₀ L₁ : Link} {D E : LinkDiagram}

/-- Every cobordism between drawn ends has a formal value. -/
theorem exists_isFormalValue (S : LinkCobordism L₀ L₁) (V : D.Drawing L₀) (W : E.Drawing L₁) :
    ∃ g, S.IsFormalValue V W g := by
  obtain ⟨T, hT, hin⟩ := S.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S.slice_zero V)
    (IsSliceAt.isGenericOver_of_drawing S.slice_one W)
  obtain ⟨J⟩ := hin.nonempty_movie V W
  obtain ⟨φ, hφ⟩ :=
    J.exists_isFormalMovieMap (k := ℤ) V.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram
  exact ⟨_, T, J, φ, hT.isIsotopicRelBoundary, hφ, rfl⟩

/-- **Pair twins give one value**: cobordisms isotopic to surfaces with movies whose matrices are
pair twins, nothing being switched at the ends, have one formal value. -/
theorem exists_isFormalValue_of_pairTwin {S S' T T' : LinkCobordism L₀ L₁}
    (hS : S.IsIsotopicRelBoundary T) (hS' : S'.IsIsotopicRelBoundary T') {V : D.Drawing L₀}
    {W : E.Drawing L₁} {J : Movie T 0 V 1 W} {J' : Movie T' 0 V 1 W}
    {G G' : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ W.isPlanar_ofLinkDiagram}
    (hG : J.HasMatrix G) (hG' : J'.HasMatrix G')
    (h : Twin.IsPairTwinMap (Twin.refl D) (Twin.refl E) ℤ G G')
    (hn : (ofLinkDiagram E).numNegative = (ofLinkDiagram D).numNegative) :
    ∃ g, S.IsFormalValue V W g ∧ S'.IsFormalValue V W g := by
  obtain ⟨hdeg, φ, hφ, hφG⟩ := hG
  obtain ⟨hdeg', φ', hφ', hφG'⟩ := hG'
  refine ⟨(toKobUpToSign ℤ).map φ, ⟨T, J, φ, hS, hφ, rfl⟩, T', J', φ', hS', hφ', ?_⟩
  rcases h.eq_or_eq_neg hdeg hdeg' hn hφG hφG' with rfl | rfl
  · rfl
  · exact (Quotient.functor_map_eq_iff (signRel _) _ _).2 (.inr (by simp))

end Canon.LinkCobordism

namespace Knot.LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {D₀ D₁ D₀' D₁' : Canon.LinkDiagram}
  {V₀ : D₀.Drawing L₀.toPeriodOne} {V₁ : D₁.Drawing L₁.toPeriodOne}

/-- Two cobordisms with one value between some drawings of the ends have one between any. -/
theorem exists_isFormalValue_changeDrawings {S S' : LinkCobordism L₀ L₁} {g : _}
    (h : S.toSlab.IsFormalValue V₀ V₁ g) (h' : S'.toSlab.IsFormalValue V₀ V₁ g)
    (V₀' : D₀'.Drawing L₀.toPeriodOne) (V₁' : D₁'.Drawing L₁.toPeriodOne) :
    ∃ g', S.toSlab.IsFormalValue V₀' V₁' g' ∧ S'.toSlab.IsFormalValue V₀' V₁' g' := by
  obtain ⟨a, ha⟩ := (cylinder L₀).toSlab.exists_isFormalValue V₀' V₀
  obtain ⟨b, hb⟩ := (cylinder L₁).toSlab.exists_isFormalValue V₁ V₁'
  refine ⟨a ≫ g ≫ b, ?_, ?_⟩
  · exact ((isFormalValue_stack ha (isFormalValue_stack h hb)).of_isotopic
      (isIsotopicRelBoundary_toSlab (isotopic_cylinder_stack (S.stack (cylinder L₁))))).of_isotopic
      (isIsotopicRelBoundary_toSlab (isotopic_stack_cylinder S))
  · exact ((isFormalValue_stack ha (isFormalValue_stack h' hb)).of_isotopic
      (isIsotopicRelBoundary_toSlab (isotopic_cylinder_stack (S'.stack (cylinder L₁))))).of_isotopic
      (isIsotopicRelBoundary_toSlab (isotopic_stack_cylinder S'))

end Knot.LinkCobordism

end
