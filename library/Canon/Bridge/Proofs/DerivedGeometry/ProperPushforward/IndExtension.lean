import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Approximation
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.BoundedBelow
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FewCoherent
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EssentiallySmallStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Transformations
import Canon.DerivedGeometry.IndCoherentPushforward
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.FromCover
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal
import Canon.Lemmas.InfinityCat.FullyFaithfulWhisker
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TStructures

/-!
# Bounded below ind-coherent sheaves

Let `Ψ` be the functor from ind-coherent to quasi-coherent sheaves on a scheme almost of finite
type.  It preserves small colimits and is fully faithful on bounded below ind-coherent sheaves.
These contain the coherent sheaves, and functors that are left t-exact and preserve small colimits
keep them.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.Prestack.IsIndExtension.preservesSmallColimits`
* `DerivedGeometry.Prestack.IsIndExtension.isFullyFaithful`
* `DerivedGeometry.Prestack.IsIndExtension.app_mem_boundedBelow`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityFoundations

namespace InfinityCat

/-- A functor that restricts to an equivalence between two full subcategories is fully faithful on
the first. -/
theorem IsEquivalenceBetween.isFullyFaithful {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} {S : Set (C _⦋0⦌)} {T : Set (D _⦋0⦌)} (h : IsEquivalenceBetween F S T) :
    SSet.Quasicategory.IsFullyFaithful ((fullSubcomplex C S).ι ≫ F) := by
  obtain ⟨G, hG, hG'⟩ := h
  rw [← hG]
  exact isFullyFaithful_comp_fullInclusion
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat G).2
      hG'.isFullyFaithful_mapSpace) (isFullInclusion_infinityCat_fullSubcomplex _)

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Prestack k}

/-- The coherent sheaves on a scheme almost of finite type are an essentially small stable
infinity-category, and their inclusion is right exact. -/
theorem isStableCategory_coherentSheaves (hZ : IsSchemeAlmostFiniteType Z) :
    SSet.IsStableCategory (coherentSheaves Z) ∧ SSet.IsRightExact (coherentSheavesIncl Z) ∧
      HasSmallFillers.{u} (coherentSheaves Z) ∧
        ∃ (S : Set ((coherentSheaves Z) _⦋0⦌)) (_ : Small.{u} S),
          ∀ c, ∃ s ∈ S, (coherentSheaves Z).VertexIso s c := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Z
  obtain ⟨hCoh, hincl, -⟩ := isStableCategory_isExact_coherentSheaves hZ.isAlmostFiniteType hS hdet
  obtain ⟨ι, g, hg⟩ := exists_small_coherentObjects_of_isSchemeAlmostFiniteType hZ
  have := quasicategory_qcoh Z
  refine ⟨hCoh, hincl, (hasSmallFillers_qcoh_of_isSchemeAlmostFiniteType hZ).fullSubcomplex _,
    Set.range g, inferInstance, fun c => ?_⟩
  obtain ⟨i, hi⟩ := hg c.1 ((vertex_mem_fullSubcomplex_iff _).1 c.2)
  exact ⟨g i, ⟨i, rfl⟩, vertexIso_fullSubcomplex hi⟩

/-- Ind-coherent sheaves on a scheme almost of finite type are an Ind-completion of the coherent
ones. -/
theorem exists_isIndCompletion_of_isSchemeAlmostFiniteType (hZ : IsSchemeAlmostFiniteType Z) :
    ∃ j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}), IsIndCompletion.{u} j :=
  have ⟨j, _, hj, _⟩ :=
    (indCoherentSheaves_tStructure_of_hasAffineDiagonal hZ hZ.hasAffineDiagonal).1
  ⟨j, hj⟩

/-- Ind-coherent sheaves on a scheme almost of finite type form a stable infinity-category with
small colimits and small mapping spaces. -/
theorem isStableCategory_indCoherentSheaves (hZ : IsSchemeAlmostFiniteType Z) :
    SSet.IsStableCategory (indCoherentSheaves Z : SSet.{u + 1}) ∧
      SSet.IsCocomplete.{u} (indCoherentSheaves Z : SSet.{u + 1}) ∧
        HasSmallFillers.{u} (indCoherentSheaves Z : SSet.{u + 1}) := by
  obtain ⟨hC, -, hs, S, _, hS⟩ := isStableCategory_coherentSheaves hZ
  obtain ⟨j, hj⟩ := exists_isIndCompletion_of_isSchemeAlmostFiniteType hZ
  exact hj.isStableCategory_of_hasSmallFillers hC hs S hS

variable {j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
  {Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}

/-- The functor from ind-coherent to quasi-coherent sheaves preserves small colimits. -/
theorem IsIndExtension.preservesSmallColimits (h : IsIndExtension j Ψ)
    (hZ : IsSchemeAlmostFiniteType Z) : SSet.PreservesSmallColimits.{u} Ψ := by
  obtain ⟨hj, hΨ, e⟩ := h
  obtain ⟨hC, hincl, hs, S, _, hS⟩ := isStableCategory_coherentSheaves hZ
  obtain ⟨hI, -, hIs⟩ := isStableCategory_indCoherentSheaves hZ
  have hQ := isStableCategory_qcoh Z
  have := hj.fst
  have := hI.quasicategory
  have := hQ.quasicategory
  obtain ⟨Φ, ⟨adj⟩⟩ := hj.exists_adjunction_of_isRightExact (D := ⟨_, hI.quasicategory⟩)
    (D' := ⟨_, hQ.quasicategory⟩) (F := ObjectProperty.homMk Ψ) hIs
    (hasSmallFillers_qcoh_of_isSchemeAlmostFiniteType hZ) hΨ (hasFiniteColimits_of_stable hC)
    (hj.isRightExact fun N _ =>
      hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hI) N)
    (isRightExact_of_areNaturallyEquivalent (hasFiniteColimits_of_stable hQ) hincl e.symm) S
    fun a => by
      obtain ⟨s, hs, ⟨i⟩⟩ := hS a
      obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_iso (a := s) (b := a) i
      exact ⟨s, hs, e.map j, he.map j⟩
  exact fun _ _ _ _ hc => adj.mapsToColimit hc

/-- The connective sheaves on a scheme almost of finite type are the connective part of a
t-structure. -/
theorem isTStructure_connectiveSheaves (hZ : IsSchemeAlmostFiniteType Z) :
    IsTStructure (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      (rightOrthogonal _ (connectiveSheaves Z)) := by
  have h := isTStructure_connectiveSheaves_of_hasAffineDiagonal hZ.hasAffineDiagonal hZ.1.2
  rwa [SatakeTheory.DerivedFoundations.rightOrthogonal_eq h]

/-- The t-structure on ind-coherent sheaves. -/
theorem IsIndExtension.isTStructure (h : IsIndExtension j Ψ) (hZ : IsSchemeAlmostFiniteType Z) :
    let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Z}
    let Q := rightOrthogonal (indCoherentSheaves Z : SSet.{u + 1}) P
    let Q' := rightOrthogonal (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
    IsTStructure (indCoherentSheaves Z : SSet.{u + 1}) P Q ∧
      IsTExact Ψ P Q (connectiveSheaves Z) Q' ∧
        ∀ n : ℤ,
          IsEquivalenceBetween Ψ (coconnectiveUpTo _ Q (-n)) (coconnectiveUpTo _ Q' (-n)) := by
  have := h.1.fst
  have := (isStableCategory_qcoh Z).quasicategory
  obtain ⟨-, h₁, h₂, -, h₃, -⟩ :=
    (indCoherentSheaves_tStructure_of_hasAffineDiagonal hZ hZ.hasAffineDiagonal).2 j Ψ h.1
      (h.preservesSmallColimits hZ) (areNaturallyEquivalent_iff_nonempty_iso.1 h.2.2)
  exact ⟨h₁, h₂, h₃⟩

/-- The functors from ind-coherent to quasi-coherent sheaves are naturally equivalent. -/
theorem IsIndExtension.areNaturallyEquivalent
    {Ψ' : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (h : IsIndExtension j Ψ) (h' : IsIndExtension j Ψ') (hZ : IsSchemeAlmostFiniteType Z) :
    AreNaturallyEquivalent Ψ Ψ' := by
  have := quasicategory_qcoh Z
  obtain ⟨-, -, hs, S, _, hS⟩ := isStableCategory_coherentSheaves hZ
  exact IsIndCompletion.areNaturallyEquivalent_of_comp (A := ⟨_, h.1.fst⟩) (T := ⟨_, h.1.snd.fst⟩)
    (E := ⟨_, quasicategory_qcoh Z⟩) (j := ObjectProperty.homMk j) h.1 hs S hS
    (fun K hK _ p => isCocomplete_qcoh Z K hK p) h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm)

/-- The connective part of ind-coherent sheaves does not depend on the functor to quasi-coherent
sheaves. -/
theorem IsIndExtension.setOf_app_mem_connectiveSheaves
    {Ψ' : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (h : IsIndExtension j Ψ) (h' : IsIndExtension j Ψ') (hZ : IsSchemeAlmostFiniteType Z) :
    {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Z} = {x | Ψ'.app _ x ∈ connectiveSheaves Z} := by
  have := quasicategory_qcoh Z
  have := h.1.snd.fst
  have e := h.areNaturallyEquivalent h' hZ
  have hT := isTStructure_connectiveSheaves hZ
  exact Set.ext fun x => ⟨hT.connective_of_iso (vertexIso_app_of_areNaturallyEquivalent e x),
    hT.connective_of_iso (vertexIso_app_of_areNaturallyEquivalent e.symm x)⟩

/-- The ind-coherent sheaves that are bounded below, `Ψ` being the functor to quasi-coherent
sheaves. -/
def boundedBelow (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})) :
    Set ((indCoherentSheaves Z : SSet.{u + 1}) _⦋0⦌) :=
  ⋃ n : ℤ, coconnectiveUpTo _ (rightOrthogonal _ {x | Ψ.app _ x ∈ connectiveSheaves Z}) (-n)

/-- The functor from ind-coherent to quasi-coherent sheaves is fully faithful on bounded below
sheaves. -/
theorem IsIndExtension.isFullyFaithful (h : IsIndExtension j Ψ) (hZ : IsSchemeAlmostFiniteType Z)
    [Quasicategory (indCoherentSheaves Z : SSet.{u + 1})]
    [Quasicategory (QCoh Z : SSet.{u + 1})] :
    SSet.Quasicategory.IsFullyFaithful ((InfinityCat.fullSubcomplex _ (boundedBelow Ψ)).ι ≫ Ψ) := by
  obtain ⟨hT, -, heq⟩ := h.isTStructure hZ
  have hm := SatakeTheory.DerivedFoundations.coconnectiveUpTo_monotone hT
  refine isFullyFaithful_iUnion (fun m n => ⟨min m n, hm ?_, hm ?_⟩) fun n => ?_
  · simp
  · simp
  · exact (heq n).isFullyFaithful

/-- Maps from any ind-coherent sheaf to one that is bounded below are maps of quasi-coherent
sheaves. -/
theorem IsIndExtension.bijective_map (h : IsIndExtension j Ψ) (hZ : IsSchemeAlmostFiniteType Z)
    {y : (indCoherentSheaves Z : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ boundedBelow Ψ) (x) :
    Function.Bijective ((hoFunctor.map Ψ).toFunctor.map : (hoObj x ⟶ hoObj y) → _) := by
  obtain ⟨hT, hex, heq⟩ := h.isTStructure hZ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  exact bijective_map_of_mem_coconnectiveUpTo hT (isTStructure_connectiveSheaves hZ) hex heq
    (h.preservesSmallColimits hZ) (isStableCategory_indCoherentSheaves hZ).2.1 hn x

/-- Being bounded below only depends on the isomorphism class. -/
theorem mem_boundedBelow_of_iso (hZ : IsSchemeAlmostFiniteType Z)
    {x y : (indCoherentSheaves Z : SSet.{u + 1}) _⦋0⦌} (e : hoObj x ≅ hoObj y)
    (hx : x ∈ boundedBelow Ψ) : y ∈ boundedBelow Ψ := by
  obtain ⟨n, z, hz, hn⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨n, z, hz,
    IsShift.of_iso (isStableCategory_indCoherentSheaves hZ).1 (Iso.refl _) e hn⟩

/-- Quasi-coherent sheaves of bounded below ind-coherent ones are bounded below. -/
theorem IsIndExtension.exists_mem_coconnectiveUpTo (h : IsIndExtension j Ψ)
    (hZ : IsSchemeAlmostFiniteType Z) {y : (indCoherentSheaves Z : SSet.{u + 1}) _⦋0⦌}
    (hy : y ∈ boundedBelow Ψ) : ∃ n : ℤ, Ψ.app _ y ∈ coconnectiveUpTo (QCoh Z : SSet.{u + 1})
      (rightOrthogonal _ (connectiveSheaves Z)) (-n) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  obtain ⟨G, hG, -⟩ := (h.isTStructure hZ).2.2 n
  refine ⟨n, ?_⟩
  let y' : (InfinityCat.fullSubcomplex (indCoherentSheaves Z : SSet.{u + 1}) _ :
    SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hn⟩
  exact (congrArg (fun m => m.app (op ⦋0⦌) y') hG) ▸
    (vertex_mem_fullSubcomplex_iff _).1 (G.app _ y').2

/-- Coherent sheaves are bounded below. -/
theorem exists_coherent_mem_coconnectiveUpTo (hZ : IsSchemeAlmostFiniteType Z)
    (a : (coherentSheaves Z) _⦋0⦌) : ∃ n : ℤ, a.1 ∈ coconnectiveUpTo (QCoh Z : SSet.{u + 1})
      (rightOrthogonal _ (connectiveSheaves Z)) (-n) := by
  have hQ := isStableCategory_qcoh Z
  have := hQ.quasicategory
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hQ
  have h := isTStructure_connectiveSheaves_of_hasAffineDiagonal hZ.hasAffineDiagonal hZ.1.2
  obtain ⟨t, -, hge⟩ := h.exists_homotopy_tStructure hdist
  obtain ⟨n, hn⟩ := plus_of_mem_coherentObjects φ (fun F => (hge F).2)
    ((vertex_mem_fullSubcomplex_iff _).1 a.2)
  refine ⟨n, ?_⟩
  rw [SatakeTheory.DerivedFoundations.rightOrthogonal_eq h, ← Set.ext hge]
  exact (coconnectiveUpTo_neg_ge_eq φ hQ t n).superset hn.ge

/-- Maps between coherent sheaves are maps of quasi-coherent sheaves. -/
theorem IsIndExtension.bijective_map_value (h : IsIndExtension j Ψ)
    (a b : (coherentSheaves Z) _⦋0⦌) : Function.Bijective
      ((hoFunctor.map Ψ).toFunctor.map : (hoObj (j.app _ a) ⟶ hoObj (j.app _ b)) → _) := by
  have := h.1.snd.fst
  have := (isStableCategory_qcoh Z).quasicategory
  exact (bijective_map_of_natEquiv h.1.2.2.2.1
    (areNaturallyEquivalent_iff_nonempty_iso.1 h.2.2)).choose_spec a b

/-- Coherent sheaves are bounded below among ind-coherent ones. -/
theorem IsIndExtension.app_mem_boundedBelow (h : IsIndExtension j Ψ)
    (hZ : IsSchemeAlmostFiniteType Z) (a : (coherentSheaves Z) _⦋0⦌) :
    j.app _ a ∈ boundedBelow Ψ := by
  have hQ := isStableCategory_qcoh Z
  have := hQ.quasicategory
  have := h.1.fst
  have := h.1.snd.fst
  obtain ⟨hT, hex, heq⟩ := h.isTStructure hZ
  obtain ⟨n, y, hy, hn⟩ := exists_coherent_mem_coconnectiveUpTo hZ a
  refine Set.mem_iUnion.2 ⟨n, h.1.mem_coconnectiveUpTo (isStableCategory_coherentSheaves hZ).1 hT
    (isTStructure_connectiveSheaves hZ) hex heq (h.preservesSmallColimits hZ)
    (isStableCategory_indCoherentSheaves hZ).2.1 (fun b => h.bijective_map_value b a)
    ⟨y, hy, IsShift.of_iso hQ (Iso.refl _) ?_ hn⟩⟩
  exact (vertexIso_app_of_areNaturallyEquivalent h.2.2 a).some.symm

section LeftExact

variable {ΨX : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
  {ΨY : (indCoherentSheaves Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
  {F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
  {jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})}
  {jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1})}

/-- Continuous functors preserve filtered colimits. -/
theorem IsContinuousLeftExact.preservesFilteredColimits (h : IsContinuousLeftExact ΨX ΨY F) :
    InfinityCat.PreservesFilteredColimits.{u} F :=
  fun K hK p c _ hc => h.1 K hK p c hc

/-- Functors that preserve small colimits and are left t-exact keep bounded below sheaves. -/
theorem IsContinuousLeftExact.app_mem_boundedBelow (h : IsContinuousLeftExact ΨX ΨY F)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    {x : (indCoherentSheaves X : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ boundedBelow ΨX) :
    F.app _ x ∈ boundedBelow ΨY := by
  have hIY := (isStableCategory_indCoherentSheaves hY).1
  have := (isStableCategory_indCoherentSheaves hX).1.quasicategory
  have := hIY.quasicategory
  obtain ⟨n, y, hy, hn⟩ := Set.mem_iUnion.1 hx
  refine Set.mem_iUnion.2 ⟨n, _, h.2 y hy, hn.map fun _ _ hs => isSuspension_map
    (fun d v hv => (preservesSmallColimits_iff _).1 h.1 _ (fun n => inferInstance) d v hv)
    (fun v hv => isZeroVertex_app_of_preservesSmallColimits h.1 hIY.exists_zero hv) hs⟩

/-- A left t-exact functor of ind-coherent sheaves over a functor of quasi-coherent sheaves that
keeps coherent sheaves coherent extends its restriction to them. -/
theorem IsContinuousLeftExact.isFilteredExtension (h : IsContinuousLeftExact ΨX ΨY F)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndExtension jX ΨX)
    (hjY : IsIndExtension jY ΨY)
    {G : (QCoh X : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (e : AreNaturallyEquivalent (ΨX ≫ G) (F ≫ ΨY)) {fc : coherentSheaves X ⟶ coherentSheaves Y}
    (hfc : fc ≫ coherentSheavesIncl Y = coherentSheavesIncl X ≫ G) :
    IsFilteredExtension.{u} jX (fc ≫ jY) F := by
  have := hjX.1.fst
  have := hjX.1.snd.fst
  have := hjY.1.snd.fst
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  refine ⟨h.preservesFilteredColimits, areNaturallyEquivalent_of_comp_isFullyFaithful
    (hjY.isFullyFaithful hY)
    (fun a => h.app_mem_boundedBelow hX hY (hjX.app_mem_boundedBelow hX a))
    (fun a => hjY.app_mem_boundedBelow hY _) ?_⟩
  have e₁ := (e.symm.comp_left jX).trans (hjX.2.2.comp_right G)
  rw [← hfc] at e₁
  exact e₁.trans (hjY.2.2.symm.comp_left fc)

end LeftExact

end DerivedGeometry.Prestack
