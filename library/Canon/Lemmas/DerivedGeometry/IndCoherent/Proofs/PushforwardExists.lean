import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.LeftExact
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.TriangulatedPart

/-!
# The pushforward of ind-coherent sheaves exists and is unique

Let `f : X ⟶ Y` be any map of schemes almost of finite type.  Exactly one continuous left t-exact
functor `IndCoh(X) ⟶ IndCoh(Y)` lies over the pushforward of quasi-coherent sheaves.  On a coherent
sheaf it is the bounded below ind-coherent sheaf whose quasi-coherent sheaf is the pushforward, and
it is the extension of this functor to ind-coherent sheaves.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, Proposition 2.1.2.

## Main results

* `DerivedGeometry.Prestack.exists_isIndCoherentPushforward`: the pushforward exists.
* `DerivedGeometry.Prestack.IsIndCoherentPushforward.areNaturallyEquivalent`: it is unique up to
  natural equivalence.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
  {ΨY : (indCoherentSheaves Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
  {jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})}
  {jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1})}

/-- The inclusion of the bounded below ind-coherent sheaves is right exact. -/
theorem IsIndExtension.isRightExact_boundedBelow_ι (hjY : IsIndExtension jY ΨY)
    (hY : IsSchemeAlmostFiniteType Y) :
    SSet.IsRightExact (InfinityCat.fullSubcomplex _ (boundedBelow ΨY)).ι := by
  have hI := (isStableCategory_indCoherentSheaves hY).1
  obtain ⟨_, _, _, _, _, φ, _, hd⟩ := exists_isTriangulated_hoFunctor _ hI
  obtain ⟨t, -, hge⟩ := (hjY.isTStructure hY).1.exists_homotopy_tStructure hd
  have h : boundedBelow ΨY = {x | t.plus (hoObj x)} := by
    ext x
    refine Set.mem_iUnion.trans (exists_congr fun n => ?_)
    rw [← Set.ext hge]
    exact (Set.ext_iff.1 (coconnectiveUpTo_neg_ge_eq φ hI t n) x).trans
      ⟨fun h => ⟨h⟩, fun h => h.ge⟩
  rw [h]
  exact (FurtherTheorems.PerfectStacks.isStableCategory_of_isTriangulated hI φ
    (fun T hT => (hd T).2 hT) t.plus).2

/-- **Functors to bounded below quasi-coherent sheaves lift to ind-coherent ones**, and stay right
exact. -/
theorem IsIndExtension.exists_isRightExact_lift (hjY : IsIndExtension jY ΨY)
    (hY : IsSchemeAlmostFiniteType Y) {D : SSet.{u + 1}} [Quasicategory D]
    {g : D ⟶ (QCoh Y : SSet.{u + 1})} (hg : SSet.IsRightExact g)
    (hb : ∀ a, ∃ n : ℤ, g.app _ a ∈ coconnectiveUpTo (QCoh Y : SSet.{u + 1})
      (rightOrthogonal _ (connectiveSheaves Y)) (-n)) :
    ∃ h : D ⟶ (indCoherentSheaves Y : SSet.{u + 1}), SSet.IsRightExact h ∧
      (∀ a, h.app _ a ∈ boundedBelow ΨY) ∧ AreNaturallyEquivalent (h ≫ ΨY) g := by
  have := (isStableCategory_indCoherentSheaves hY).1.quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  have := InfinityCat.quasicategory_fullSubcomplex (X := (indCoherentSheaves Y : SSet.{u + 1}))
    (boundedBelow ΨY)
  let Q : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) := {d | ∃ c, ∃ e : Edge
    (((InfinityCat.fullSubcomplex _ (boundedBelow ΨY)).ι ≫ ΨY).app _ c) d, IsInvertibleEdge e}
  have := InfinityCat.quasicategory_fullSubcomplex Q
  obtain ⟨m, hm, hme⟩ := exists_isEquivalence_lift (A := (QCoh Y : SSet.{u + 1}))
    (isFullyFaithful_iff.2 (hjY.isFullyFaithful hY))
  obtain ⟨-, -, n, hmn, hnm⟩ := id hme
  have hgQ : ∀ a, g.app _ a ∈ Q := fun a => by
    obtain ⟨N, hN⟩ := hb a
    obtain ⟨G, hG, hGe⟩ := (hjY.isTStructure hY).2.2 N
    have := isEquivalence_hoFunctor_map hGe
    obtain ⟨⟨⟨x⟩⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := (hoFunctor.map G).toFunctor)
      (hoObj ⟨g.app _ a, (vertex_mem_fullSubcomplex_iff _).2 hN⟩)
    have hx : (InfinityCat.fullSubcomplex _ _).ι.app _ (G.app _ x) = ΨY.app _ x.1 :=
      congrArg (fun m => m.app (op ⦋0⦌) x) hG
    obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso (a := ΨY.app _ x.1)
      (b := g.app _ a) (eqToIso (congrArg hoObj hx.symm) ≪≫
        (hoFunctor.map (InfinityCat.fullSubcomplex _ _).ι).toFunctor.mapIso i)
    exact ⟨⟨x.1, (vertex_mem_fullSubcomplex_iff _).2
      (Set.mem_iUnion.2 ⟨N, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩)⟩, e, he⟩
  let g₀ : D ⟶ (InfinityCat.fullSubcomplex _ Q : SSet.{u + 1}) :=
    Subcomplex.lift g (range_le_fullSubcomplex g hgQ)
  refine ⟨g₀ ≫ n ≫ (InfinityCat.fullSubcomplex _ (boundedBelow ΨY)).ι, ?_, fun a => ?_, ?_⟩
  · exact isRightExact_comp (isRightExact_of_comp_fullSubcomplex_ι (by rwa [Subcomplex.lift_ι]))
      (isRightExact_comp (IsEquivalence.isRightExact ⟨‹_›, ‹_›, m, hnm.symm, hmn.symm⟩)
        (hjY.isRightExact_boundedBelow_ι hY))
  · exact (vertex_mem_fullSubcomplex_iff _).1 (n.app _ (g₀.app _ a)).2
  · have h := (hnm.comp_left g₀).comp_right (InfinityCat.fullSubcomplex _ Q).ι
    rwa [Category.comp_id, Subcomplex.lift_ι, Category.assoc, Category.assoc, hm] at h

/-- Pushforward of quasi-coherent sheaves keeps lower bounds. -/
theorem app_mem_coconnectiveUpTo (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y)
    {fqc : (⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩}
    (adj : InfinityCat.Adjunction (qcohPullback f) fqc) {x : (QCoh X : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hx : x ∈ coconnectiveUpTo _ (rightOrthogonal _ (connectiveSheaves X)) n) :
    fqc.hom.app _ x ∈ coconnectiveUpTo _ (rightOrthogonal _ (connectiveSheaves Y)) n := by
  have hQ := isStableCategory_qcoh Y
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  have hf := preservesSmallColimits_of_schemes hX hY adj
  obtain ⟨y, hy, hn⟩ := hx
  exact ⟨_, app_mem_rightOrthogonal_connectiveSheaves hX hY adj hy, hn.map fun _ _ hs =>
    isSuspension_map (fun d v hv => (preservesSmallColimits_iff _).1 hf _ (fun n => inferInstance)
      d v hv) (fun v hv => isZeroVertex_app_of_preservesSmallColimits hf hQ.exists_zero hv) hs⟩

/-- **The pushforward of ind-coherent sheaves exists** along every map of schemes almost of finite
type. -/
theorem exists_isIndCoherentPushforward (f : X ⟶ Y) (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndCompletion.{u} jX)
    (hjY : IsIndCompletion.{u} jY) : ∃ F, IsIndCoherentPushforward f jX jY F := by
  obtain ⟨ΨX, hΨX⟩ := exists_isIndExtension hX hjX
  obtain ⟨ΨY, hΨY⟩ := exists_isIndExtension hY hjY
  obtain ⟨fqc, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback_of_schemes f hX hY
    (quasicategory_qcoh X) (quasicategory_qcoh Y)
  obtain ⟨hCX, hincl, hsX, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  obtain ⟨hIX, -, hIXs⟩ := isStableCategory_indCoherentSheaves hX
  obtain ⟨hIY, hIYc, hIYs⟩ := isStableCategory_indCoherentSheaves hY
  have := hCX.quasicategory
  have := hIX.quasicategory
  have := hIY.quasicategory
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  have hfqc := preservesSmallColimits_of_schemes hX hY adj
  obtain ⟨h, hr, hb, e⟩ := hΨY.exists_isRightExact_lift hY (isRightExact_comp hincl
    (adj.isRightExact_of_isStableCategory (isStableCategory_qcoh Y) (isStableCategory_qcoh X)))
    fun a => (exists_coherent_mem_coconnectiveUpTo hX a).imp fun _ hn =>
      app_mem_coconnectiveUpTo hX hY adj hn
  obtain ⟨A, _, φ, hφ⟩ := exists_small_model hsX S hS
  obtain ⟨F, hF⟩ := hjX.exists_isFilteredExtension hφ (fun K hK _ p => hIYc K hK p) h
  obtain ⟨G, ⟨A⟩⟩ := hjX.exists_adjunction_of_isRightExact (D := ⟨_, hIX.quasicategory⟩)
    (D' := ⟨_, hIY.quasicategory⟩) (F := ObjectProperty.homMk F) hIXs hIYs hF.1
    (hasFiniteColimits_of_stable hCX) (hjX.isRightExact fun N _ =>
      hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hIX) N)
    (isRightExact_of_areNaturallyEquivalent (hasFiniteColimits_of_stable hIY) hr hF.2.symm) S
    fun a => by
      obtain ⟨s, hs, ⟨i⟩⟩ := hS a
      obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso (a := s) (b := a) i
      exact ⟨s, hs, e.map jX, he.map jX⟩
  have hFc : SSet.PreservesSmallColimits.{u} F := fun _ _ _ _ hc => A.mapsToColimit hc
  have e' : AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY) :=
    IsIndCompletion.areNaturallyEquivalent_of_comp (A := ⟨_, hCX.quasicategory⟩)
      (T := ⟨_, hIX.quasicategory⟩) (E := ⟨_, quasicategory_qcoh Y⟩)
      (j := ObjectProperty.homMk jX) hjX hsX S hS (fun K hK _ p => isCocomplete_qcoh Y K hK p)
      (hΨX.2.1.comp fun K hK p c _ hc => hfqc K hK p c hc) (hF.1.comp hΨY.2.1)
      ((hΨX.2.2.comp_right fqc.hom).trans (e.symm.trans (hF.2.symm.comp_right ΨY)))
  exact ⟨F, ΨX, ΨY, hΨX, hΨY, fqc, ⟨adj⟩, isContinuousLeftExact_of_boundedBelow hX hY hΨX hΨY adj
    hFc e' fun a => mem_boundedBelow_of_iso hY
      (vertexIso_app_of_areNaturallyEquivalent hF.2 a).some.symm (hb a), e'⟩

/-- **The pushforward of ind-coherent sheaves is unique** up to natural equivalence. -/
theorem IsIndCoherentPushforward.areNaturallyEquivalent
    {F F' : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
    (h : IsIndCoherentPushforward f jX jY F) (h' : IsIndCoherentPushforward f jX jY F')
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y) :
    AreNaturallyEquivalent F F' := by
  obtain ⟨ΨX, ΨY, hjX, hjY, fqc, ⟨adj⟩, hF, e⟩ := h
  obtain ⟨hF', e'⟩ := h'.isContinuousLeftExact hX hY hjX hjY adj
  obtain ⟨hCX, -, hsX, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  have hIX := (isStableCategory_indCoherentSheaves hX).1
  obtain ⟨hIY, hIYc, -⟩ := isStableCategory_indCoherentSheaves hY
  have := hCX.quasicategory
  have := hIX.quasicategory
  have := hIY.quasicategory
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  exact IsIndCompletion.areNaturallyEquivalent_of_comp (A := ⟨_, hCX.quasicategory⟩)
    (T := ⟨_, hIX.quasicategory⟩) (E := ⟨_, hIY.quasicategory⟩)
    (j := ObjectProperty.homMk jX) hjX.1 hsX S hS (fun K hK _ p => hIYc K hK p)
    hF.preservesFilteredColimits hF'.preservesFilteredColimits
    (areNaturallyEquivalent_of_comp_isFullyFaithful (hjY.isFullyFaithful hY)
      (fun a => hF.app_mem_boundedBelow hX hY (hjX.app_mem_boundedBelow hX a))
      (fun a => hF'.app_mem_boundedBelow hX hY (hjX.app_mem_boundedBelow hX a))
      ((e.symm.comp_left jX).trans (e'.comp_left jX)))

end DerivedGeometry.Prestack

end
