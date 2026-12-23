import Canon.AlgebraicGeometry.IndCoh.Renormalization
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact.Sanity

universe w w' u' v u

open CategoryTheory Limits Simplicial Opposite Pretriangulated

set_option linter.checkUnivs false

namespace AlgebraicGeometry.SheafCategories.SingularSupport

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ} (ss : S.SingularSupport) {X : Cᵒᵖ}

/-- A vertex of `IndCoh_N(Y)` is a filtered colimit of objects of `Coh_N(Y)`.
Catalogue: rt-con-indcoh-support-condition. -/
theorem isFilteredColimitOfCohWithSupport_of_vertex {N : Set (ss.sing X)}
    (F : (ss.indCompletionCohWithSupport N : SSet.{u'}) _⦋0⦌) :
    ss.IsFilteredColimitOfCohWithSupport N F.1 := by
  have h := F.2 (𝟙 _)
  simp only [op_id, CategoryTheory.Functor.map_id, id_apply] at h
  exact h

/-- A filtered simplicial set has a vertex (the empty diagram has a cocone).
Catalogue: rt-con-indcoh-support-condition. -/
theorem nonempty_vertex_of_isCardinalFiltered {K : SSet.{u'}}
    (h : SSet.IsCardinalFiltered.{w'} Cardinal.aleph0 K) : Nonempty (K _⦋0⦌) := by
  have : IsEmpty (Σ n : ℕ, ((⊥ : K.Subcomplex) : SSet.{u'}).nonDegenerate n) :=
    ⟨fun ⟨_, ⟨⟨_, hx⟩, _⟩⟩ => by
      simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx⟩
  obtain ⟨c⟩ := h.2 _ (⊥ : K.Subcomplex).ι (by
    rw [Cardinal.mk_eq_zero, Cardinal.lift_zero, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_pos)
  exact ⟨SSet.coconeApex c⟩

/-- Degenerate case `N = ∅`: every object of `IndCoh_∅(Y)` lies in the colimit closure of the
zero objects of `QC^!(Y)` (`Coh_∅(Y)` consists of zero objects).
Catalogue: rt-con-indcoh-support-condition. -/
theorem colimitClosure_isZeroObject_of_vertex_empty
    (F : (ss.indCompletionCohWithSupport (∅ : Set (ss.sing X)) : SSet.{u'}) _⦋0⦌) :
    SSet.ColimitClosure (S.indCoh X).carrier (SSet.IsZeroObject _) F.1 := by
  obtain ⟨K, -, p, c, -, hv, hc, hF⟩ := ss.isFilteredColimitOfCohWithSupport_of_vertex F
  rw [← hF]
  exact .colimit p c (fun k => .base _ ((ss.singSupp_eq_empty_iff _).1
    (Set.subset_empty_iff.1 (hv k).2))) hc

/-- Every object of `IndCoh_N(Y)` lies in the colimit closure of the compact objects of
`QC^!(Y)` (`Coh_N(Y) ⊆ Coh(Y) = QC^!(Y)^c`).
Catalogue: rt-con-indcoh-support-condition. -/
theorem colimitClosure_isCompactObject_of_vertex {N : Set (ss.sing X)}
    (F : (ss.indCompletionCohWithSupport N : SSet.{u'}) _⦋0⦌) :
    SSet.ColimitClosure (S.indCoh X).carrier SSet.IsCompactObject.{w'} F.1 := by
  obtain ⟨K, -, p, c, -, hv, hc, hF⟩ := ss.isFilteredColimitOfCohWithSupport_of_vertex F
  rw [← hF]
  exact .colimit p c (fun k => .base _ ((S.isCoh_iff _).1 (hv k).1)) hc

/-- Every object of `IndCoh_N(Y)` is the colimit of a diagram in `Coh_N(Y)` with at least one
vertex: ind-objects are filtered colimits, never the empty colimit.
Catalogue: rt-con-indcoh-support-condition. -/
theorem exists_nonempty_diagram_of_vertex {N : Set (ss.sing X)}
    (F : (ss.indCompletionCohWithSupport N : SSet.{u'}) _⦋0⦌) :
    ∃ (K : SSet.{u'}) (p : K ⟶ (S.indCoh X).carrier) (c : (SSet.coconeSpace p) _⦋0⦌),
      Nonempty (K _⦋0⦌) ∧ (∀ k : K _⦋0⦌, S.isCoh (p.app _ k) ∧ ss.singSupp (p.app _ k) ⊆ N) ∧
        SSet.IsColimitCocone c ∧ SSet.coconeApex c = F.1 := by
  obtain ⟨K, -, p, c, hK, hv, hc, hF⟩ := ss.isFilteredColimitOfCohWithSupport_of_vertex F
  exact ⟨K, p, c, nonempty_vertex_of_isCardinalFiltered hK, hv, hc, hF⟩

/-- `IndCoh_N(Y)` is monotone in `N`: `N ⊆ N'` gives `IndCoh_N(Y) ⊆ IndCoh_{N'}(Y)`.
Catalogue: rt-con-indcoh-support-condition. -/
theorem indCompletionCohWithSupport_mono {N N' : Set (ss.sing X)} (h : N ⊆ N') :
    ss.indCompletionCohWithSupport N ≤ ss.indCompletionCohWithSupport N' := by
  intro n x hx
  simp only [indCompletionCohWithSupport, SSet.fullSubcomplex,
    IsFilteredColimitOfCohWithSupport] at hx ⊢
  intro f
  obtain ⟨K, hs, p, c, hK, hv, hc, ha⟩ := hx f
  exact ⟨K, hs, p, c, hK, fun k => ⟨(hv k).1, (hv k).2.trans h⟩, hc, ha⟩

end AlgebraicGeometry.SheafCategories.SingularSupport

namespace AlgebraicGeometry.MicrolocalSheafTheory.SheavesOnStack

open ComplementaryLemmas SingularSupportBettiCompactSanity

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))} (hY : 𝒳.IsQuasiCompact) (N : ArtinStack.ConicalSubset 𝒳)

/-- If every object of `Shv_N(Y)^access` is a coproduct of objects of `Shv_N(Y)^access` compact
in `Shv(Y)`, the pair `(Y, N)` is renormalization-adapted.
Catalogue: rt-def-renormalization-adapted-pair. -/
theorem isRenormalizationAdapted_of_forall_iso_sigma
    (h : ∀ F : P.SheavesOnStack 𝒳, accessible hY N F → ∃ (J : Type u) (G : J → P.SheavesOnStack 𝒳),
      (∀ j, accessible hY N (G j) ∧ IsHomCoproductCompact (G j)) ∧ Nonempty (F ≅ ∐ G)) :
    IsRenormalizationAdapted P hY N := by
  refine le_sInf fun Q ⟨hQ, hQi, _, hQc⟩ F hF => ?_
  obtain ⟨J, G, hG, ⟨e⟩⟩ := h F hF
  have := hQc J
  have h1 : Q (∐ G) := Q.colimitsOfShape_le (Discrete J) _
    ⟨ObjectProperty.ColimitOfShape.colimit (Discrete.functor G) fun j => hQ _ (hG j.as)⟩
  exact hQi.of_iso e.symm h1

/-- Non-instance: if `Shv(Y)` has no nonzero compact objects, a pair whose `Shv_N(Y)^access`
has a nonzero object is not renormalization-adapted.
Catalogue: rt-def-renormalization-adapted-pair. -/
theorem not_isRenormalizationAdapted_of_compact_isZero
    (hc : ∀ F : P.SheavesOnStack 𝒳, IsHomCoproductCompact F → IsZero F)
    {F : P.SheavesOnStack 𝒳} (hF : accessible hY N F) (hF0 : ¬ IsZero F) :
    ¬ IsRenormalizationAdapted P hY N := by
  intro h
  refine hF0 (sInf_le (a := fun X : P.SheavesOnStack 𝒳 => IsZero X) ?_ F (h F hF))
  rw [Set.mem_ofPred_eq]
  refine ⟨fun X hX => hc X hX.2, ⟨fun e hX => hX.of_iso e.symm⟩,
    { exists_zero := ⟨_, isZero_zero _, isZero_zero _⟩
      isStableUnderShiftBy := fun a => ⟨fun X hX => (shiftFunctor _ a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ObjectProperty.le_isoClosure _ _ (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃) },
    fun J => ⟨fun X ⟨p⟩ => ?_⟩⟩
  exact (IsZero.iff_id_eq_zero X).2
    (p.isColimit.hom_ext fun j => (p.prop_diag_obj j).eq_of_src _ _)

/-- Degenerate case: for the empty stack (`Shv(Y) = 0`, every object zero) every pair is
renormalization-adapted.
Catalogue: rt-def-renormalization-adapted-pair. -/
theorem isRenormalizationAdapted_of_forall_isZero (h0 : ∀ F : P.SheavesOnStack 𝒳, IsZero F) :
    IsRenormalizationAdapted P hY N :=
  le_sInf fun _ ⟨hQ, _, _, _⟩ F hF => hQ F ⟨hF, isHomCoproductCompact_of_isZero (h0 F)⟩

end AlgebraicGeometry.MicrolocalSheafTheory.SheavesOnStack
