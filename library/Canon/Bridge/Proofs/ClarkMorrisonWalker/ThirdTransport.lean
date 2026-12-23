/-
Read maps of third moves carry the inclusions and projections of the retract.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelInverse
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledEntries
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointReverse
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# Inclusions and projections carried by read maps

If relabellings of the codes before and after an interaction match the states of the retract, and
turn the allowed entries of a triangle on the codes with fixed slots into allowed entries in the
hole, then a map of that triangle, read between the diagrams, is homotopic to one that simplifies
onto the retract and unsimplifies from it, as soon as the allowed inclusions, or projections, have
simplifications.

## Main results

* `ClarkMorrisonWalker.exists_simplifiesThenIncludes_readChainMap`;
* `ClarkMorrisonWalker.exists_projectsThenUnsimplifies_readChainMap`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.Triangle

open CategoryTheory LinkHomology

variable {R : Type} [CommRing R] {ω : Rˣ} {P Q : LinkDiagram}

/-- The diagonal entry of the inclusion of the retract is the identity. -/
theorem eq_id_of_isRetractEntry (U : Triangle P Q) {B : Finset (Fin P.numCrossings)}
    {x : StateHom R ω B B} (h : IsEntryOf R ω (U.IsRetractEntry R B B) x) : x = 𝟙 _ := by
  rcases h with ⟨c, f, hc, hf, rfl⟩ | ⟨hno, -⟩
  · obtain ⟨rfl, rfl⟩ := (if_pos rfl).mp hc
    exact (one_smul R _).trans (stateHom_crossingMate_refl P B)
  · exact absurd ((if_pos rfl).mpr ⟨rfl, rfl⟩) (hno 1 _)

/-- The diagonal entry of the projection onto the retract is the identity. -/
theorem eq_id_of_isReverseRetractEntry (U : Triangle P Q) {B : Finset (Fin P.numCrossings)}
    {x : StateHom R ω B B} (h : IsReverseEntryOf R ω (U.IsRetractEntry R B B) x) : x = 𝟙 _ := by
  rcases h with ⟨c, f, hc, hf, rfl⟩ | ⟨hno, -⟩
  · obtain ⟨rfl, rfl⟩ := (if_pos rfl).mp hc
    exact (one_smul R _).trans (ofSurface_reverse_crossingMate_refl P B hf)
  · exact absurd ((if_pos rfl).mpr ⟨rfl, rfl⟩) (hno 1 _)

variable (R ω) in
/-- Every allowed inclusion of the retract of a triangle of the first configuration as a subcomplex
has a simplification: a map homotopic to the identity factors through it and fixes it. -/
def HasSimplifications {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
    (hD : IsSquareZero R ω D) : Prop :=
  let T := ofThree M
  ∀ g : ∀ B A, StateHom (D := D) (D' := D) R ω B A,
    (∀ B A, T.InSummand B → IsEntryOf R ω (T.IsRetractEntry R B A) (g B A)) →
    (∀ B C, T.InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter T.InSummand, (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C) →
    ∃ (p : ∀ A J, StateHom (D := D) (D' := D) R ω A J)
      (π : disorientedComplex D hD ⟶ disorientedComplex D hD),
      Nonempty (Homotopy π (𝟙 _)) ∧
      (∀ A C, mapEntry π A C = ∑ J ∈ Finset.univ.filter T.InSummand, p A J ≫ g J C) ∧
      ∀ B C, T.InSummand B → ∑ A, g B A ≫ mapEntry π A C = g B C

variable (R ω) in
/-- Every allowed projection of the complex after a triangle of the second configuration onto the
retract has an unsimplification: a map homotopic to the identity factors through it and fixes
it. -/
def HasUnsimplifications {D D' : LinkDiagram} (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hD' : IsSquareZero R ω D') : Prop :=
  let T := ofMirrorThree M
  ∀ (g : ∀ A J, StateHom (D := D) (D' := D) R ω A J)
    (g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J),
    (∀ A J, T.InSummand J → IsReverseEntryOf R ω (T.IsRetractEntry R J A) (g A J)) →
    (∀ B' J, T.InSummand J → IsReverseEntryOf R ω (T.IsSlideEntry R J B') (g' B' J)) →
    (∀ A J, T.InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter T.InSummand, g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) →
    (∀ B' J, T.InSummand J → ∑ C, edgeMap ω D' B' C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter T.InSummand, g' B' J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) →
    ∃ (i : ∀ J C, StateHom (D := D) (D' := D') R ω J C)
      (π : disorientedComplex D' hD' ⟶ disorientedComplex D' hD'),
      Nonempty (Homotopy π (𝟙 _)) ∧
      (∀ A C, mapEntry π A C = ∑ J ∈ Finset.univ.filter T.InSummand, g' A J ≫ i J C) ∧
      ∀ A J, T.InSummand J → ∑ C, mapEntry π A C ≫ g' C J = g' A J

end Canon.ClarkMorrisonWalker.Triangle

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory
open Canon.ClarkMorrisonWalker (dottedMap disorientedComplex)
open Canon.ClarkMorrisonWalker.Triangle (IsEntryOf IsReverseEntryOf ofThree ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Identities between sums over states follow from those on the relabelled codes. -/
theorem sum_univ_relabelledHom {X Y Z : OrientedTangleDiagram []} {D E F : Canon.LinkDiagram}
    (M : X.linkCode.Relabelling D) (N : Y.linkCode.Relabelling E) (P : Z.linkCode.Relabelling F)
    {a : Fin X.numCrossings → Bool} {a'' : Fin Z.numCrossings → Bool}
    {x : ∀ v, stateObject R ω X a ⟶ stateObject R ω Y v}
    {y : ∀ v, stateObject R ω Y v ⟶ stateObject R ω Z a''}
    {x' : ∀ B, dottedObject R ω D (imageState M a) ⟶ dottedObject R ω E B}
    {y' : ∀ B, dottedObject R ω E B ⟶ dottedObject R ω F (imageState P a'')}
    (hx : ∀ v, x' (imageState N v) = relabelledHom R ω M N a v (x v))
    (hy : ∀ v, y' (imageState N v) = relabelledHom R ω N P v a'' (y v)) :
    relabelledHom R ω M P a a'' (∑ v, x v ≫ y v) = ∑ B, x' B ≫ y' B := by
  rw [map_sum]
  refine Fintype.sum_bijective _ (imageState_bijective N) _ _ fun v => ?_
  rw [relabelledHom_comp M N P, hx v, hy v]

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω
    (D.composite (withActive L T) J ν hJ).linkCode}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω
    (D.composite (withActive L' T) J' ν' hJ').linkCode}
  {P Q : Canon.LinkDiagram} {hP : Canon.ClarkMorrisonWalker.IsSquareZero R ω P}
  {hQ : Canon.ClarkMorrisonWalker.IsSquareZero R ω Q}
  (M : (D.composite (withActive L T) J ν hJ).linkCode.Relabelling P)
  (N : (D.composite (withActive L' T) J' ν' hJ').linkCode.Relabelling Q)
  {ρ : disorientedComplex (D.composite (withActive L T) J ν hJ).linkCode hX' ⟶
    disorientedComplex P hP}
  (hρ : (Canon.LinkHomology.MovieStep.relabel M).IsDisorientedStepMap ρ)
  {f : disorientedComplex P hP ⟶ disorientedComplex Q hQ}
  {ρ' : disorientedComplex Q hQ ⟶
    disorientedComplex (D.composite (withActive L' T) J' ν' hJ').linkCode hY'}
  (hρ' : (Canon.LinkHomology.MovieStep.relabel N.inverse).IsDisorientedStepMap ρ')
  {retract : L.State → Prop} {incl : L.State → L.State → Prop}
  {slide : L.State → L'.State → R → Prop}

omit hρ' in
include hρ in
/-- A map homotopic to the identity is read as one. -/
theorem exists_isHomotopicToId_read {π : disorientedComplex P hP ⟶ disorientedComplex P hP}
    (H : Homotopy π (𝟙 _)) :
    IsHomotopicToId (D.composite (withActive L T) J ν hJ)
      fun v z => (relabelledHom R ω M M v z).symm (dottedMap
        (Canon.ClarkMorrisonWalker.mapEntry π (imageState M v) (imageState M z))) := by
  obtain ⟨σ, hσ, -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel M.inverse hP hX'
  exact ⟨Diagram.PD.readChainMap (ρ ≫ π ≫ σ),
    ⟨(Diagram.PD.readHomotopy ((((H.compRight σ).trans
        (Homotopy.ofEq (Category.id_comp σ))).compLeft ρ).trans
      (Homotopy.ofEq (Canon.ClarkMorrisonWalker.relabelMap_comp_inverse M hρ hσ)))).trans
        (Homotopy.ofEq Diagram.PD.readChainMap_id)⟩,
    fun v z => (LinearEquiv.eq_symm_apply _).2
      (relabelledHom_chainEntry_readChainMap M M π hρ hσ v z)⟩

include hρ hρ'

/-- **A read map of a triangle of the first configuration simplifies and unsimplifies**, up to
homotopy, if the allowed entries of the triangle are allowed entries in the hole and its inclusions
have simplifications. -/
theorem exists_simplifiesThenIncludes_readChainMap
    (U : Canon.LinkHomology.ReidemeisterThreeData P Q)
    (hkept : ∀ u, retract (holeState L T u) ↔ (ofThree U).InSummand (imageState M u))
    (hcorrection : ∀ u v
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState M u) (imageState M v)),
      retract (holeState L T u) → v ≠ u →
      IsEntryOf R ω ((ofThree U).IsRetractEntry R (imageState M u) (imageState M v)) x →
      IsRuledMultiple D T J ν hJ J ν hJ (fun p q k => incl p q ∧ IsUnit k) u v
        ((relabelledHom R ω M M u v).symm (dottedMap x)))
    (hslide : ∀ u w
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState M u) (imageState N w)),
      retract (holeState L T u) →
      IsEntryOf R ω ((ofThree U).IsSlideEntry R (imageState M u) (imageState N w)) x →
      IsRuledMultiple D T J ν hJ J' ν' hJ' slide u w
        ((relabelledHom R ω M N u w).symm (dottedMap x)))
    (hincl : ∀ p q, retract p → retract q → incl p q → q = p)
    (hsimp : Canon.ClarkMorrisonWalker.Triangle.HasSimplifications R ω U hP)
    (hf : Canon.ClarkMorrisonWalker.Triangle.CarriesInclusions R ω U f) :
    let X := D.composite (withActive L T) J ν hJ
    ∃ φ₀, Nonempty (Homotopy (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) φ₀) ∧
      SimplifiesThenIncludes (chainEntry φ₀)
        (X.toCode.1.edgeMap X.toCode.2 R ω) (fun u => retract (holeState L T u))
        (IsRuledMultiple D T J ν hJ J ν hJ fun p q k => incl p q ∧ IsUnit k)
        (IsRuledMultiple D T J ν hJ J' ν' hJ' slide) (IsHomotopicToId X) := by
  obtain ⟨G, G', hG, hG', hd, hmap⟩ := hf
  obtain ⟨p, π, ⟨H⟩, hπ, hfix⟩ := hsimp G hG hd
  refine ⟨Diagram.PD.readChainMap (ρ ≫ (π ≫ f) ≫ ρ'),
    ⟨(Diagram.PD.readHomotopy (((((H.compRight f).trans
      (Homotopy.ofEq (Category.id_comp f))).compRight ρ').compLeft ρ))).symm⟩, ?_⟩
  have hr : ∀ v z : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool,
      relabelledHom R ω M M v z (∑ u ∈ Finset.univ.filter fun u => retract (holeState L T u),
          (relabelledHom R ω M M v u).symm (dottedMap (p (imageState M v) (imageState M u))) ≫
            (relabelledHom R ω M M u z).symm (dottedMap (G (imageState M u) (imageState M z)))) =
        dottedMap (Canon.ClarkMorrisonWalker.mapEntry π (imageState M v) (imageState M z)) := by
    intro v z
    rw [hπ, Canon.ClarkMorrisonWalker.dottedMap_sum]
    exact (sum_relabelledHom M M M _ (ofThree U).InSummand hkept
        (x' := fun B => dottedMap (p (imageState M v) B))
        (y' := fun B => dottedMap (G B (imageState M z)))
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)).trans
      (Finset.sum_congr rfl fun B _ => (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm)
  refine SimplifiesThenIncludes.of_fixes (fun u v x hu hv hne hx =>
      (isRuledMultiple_iff_eq_zero hne fun _ hk => hincl _ _ hu hv hk.1).1 hx)
    (g := fun u v => (relabelledHom R ω M M u v).symm (dottedMap (G _ _)))
    (p := fun v u => (relabelledHom R ω M M v u).symm (dottedMap (p _ _)))
    (g' := fun u w => (relabelledHom R ω M N u w).symm (dottedMap (G' _ _))) ?_ (fun v w => ?_)
    fun u hu => ⟨?_, fun v hne => hcorrection u v _ hu hne (hG _ _ ((hkept u).1 hu)),
      fun w => hslide u w _ hu (hG' _ _ ((hkept u).1 hu)), fun z => ?_, fun z => ?_⟩
  · exact (funext₂ fun v z => ((LinearEquiv.eq_symm_apply _).2 (hr v z)).symm) ▸
      exists_isHomotopicToId_read M hρ H
  · refine (relabelledHom R ω M N v w).injective ?_
    refine (relabelledHom_chainEntry_readChainMap M N (π ≫ f) hρ hρ' v w).trans
      (Eq.trans ?_ (sum_relabelledHom M M N _ (ofThree U).InSummand hkept
        (x' := fun B => dottedMap (p (imageState M v) B))
        (y' := fun B => dottedMap (G' B (imageState N w)))
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)).symm)
    rw [Canon.ClarkMorrisonWalker.mapEntry_comp]
    simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
    refine Eq.trans ?_ (Canon.ClarkMorrisonWalker.dottedMap_sum _
      fun B => p (imageState M v) B ≫ G' B (imageState N w))
    refine congrArg dottedMap ?_
    simp only [hπ, Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun B hB => ?_)
    rw [← Preadditive.comp_sum, hmap _ _ (Finset.mem_filter.1 hB).2]
  · refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (relabelledHom_id M u).symm)
    rw [(ofThree U).eq_id_of_isRetractEntry (hG _ _ ((hkept u).1 hu))]
    exact CategoryTheory.Functor.map_id _ _
  · refine (LinearEquiv.eq_symm_apply _).2 ?_
    refine (sum_univ_relabelledHom M M M (x' := fun A => dottedMap (G (imageState M u) A))
      (y' := fun A => dottedMap (Canon.ClarkMorrisonWalker.mapEntry π A (imageState M z)))
      (fun _ => (LinearEquiv.apply_symm_apply _ _).symm) (fun v => (hr v z).symm)).trans ?_
    simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
    exact (Canon.ClarkMorrisonWalker.dottedMap_sum _ _).symm.trans
      (congrArg dottedMap (hfix _ _ ((hkept u).1 hu)))
  · refine (relabelledHom R ω M M u z).injective ?_
    rw [sum_univ_relabelledHom M M M (x' := fun A => dottedMap (G (imageState M u) A))
      (y' := fun A => dottedMap (Canon.ClarkMorrisonWalker.edgeMap ω P A (imageState M z)))
      (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)
      (fun v => (relabelledHom_edgeMap M v z).symm)]
    refine Eq.trans ?_ (sum_relabelledHom M M M _ (ofThree U).InSummand hkept
      (x' := fun B => dottedMap
        (∑ A, G (imageState M u) A ≫ Canon.ClarkMorrisonWalker.edgeMap ω P A B))
      (y' := fun B => dottedMap (G B (imageState M z))) (fun u₁ _ => ?_)
      (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)).symm
    · simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
      exact (Canon.ClarkMorrisonWalker.dottedMap_sum _ _).symm.trans
        ((congrArg dottedMap (hd _ _ ((hkept u).1 hu))).trans
          (Canon.ClarkMorrisonWalker.dottedMap_sum _ _))
    · rw [Canon.ClarkMorrisonWalker.dottedMap_sum]
      exact (Finset.sum_congr rfl fun A _ => Canon.ClarkMorrisonWalker.dottedMap_comp _ _).trans
        (sum_univ_relabelledHom M M M (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)
          (fun v => (relabelledHom_edgeMap M v u₁).symm)).symm

/-- **A read map of a triangle of the second configuration simplifies and unsimplifies**, up to
homotopy, if the allowed entries of the triangle are allowed entries in the hole and its
projections have unsimplifications. -/
theorem exists_projectsThenUnsimplifies_readChainMap
    (U : Canon.LinkHomology.ReidemeisterThreeData P.mirror Q.mirror)
    (hkept : ∀ u, retract (holeState L T u) ↔ (ofMirrorThree U).InSummand (imageState M u))
    (hcorrection : ∀ v u
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState M v) (imageState M u)),
      retract (holeState L T u) → v ≠ u →
      IsReverseEntryOf R ω
        ((ofMirrorThree U).IsRetractEntry R (imageState M u) (imageState M v)) x →
      IsRuledMultiple D T J ν hJ J ν hJ (fun q p k => incl p q ∧ IsUnit k) v u
        ((relabelledHom R ω M M v u).symm (dottedMap x)))
    (hslide : ∀ w u
      (x : Canon.ClarkMorrisonWalker.StateHom R ω (imageState N w) (imageState M u)),
      retract (holeState L T u) →
      IsReverseEntryOf R ω
        ((ofMirrorThree U).IsSlideEntry R (imageState M u) (imageState N w)) x →
      IsRuledMultiple D T J' ν' hJ' J ν hJ (fun q p k => slide p q k) w u
        ((relabelledHom R ω N M w u).symm (dottedMap x)))
    (hincl : ∀ p q, retract p → retract q → incl p q → q = p)
    (hsimp : Canon.ClarkMorrisonWalker.Triangle.HasUnsimplifications R ω U hQ)
    (hf : Canon.ClarkMorrisonWalker.Triangle.CarriesProjections R ω U f) :
    let X := D.composite (withActive L T) J ν hJ
    let Y := D.composite (withActive L' T) J' ν' hJ'
    ∃ φ₀, Nonempty (Homotopy (Diagram.PD.readChainMap (ρ ≫ f ≫ ρ')) φ₀) ∧
      ProjectsThenUnsimplifies (chainEntry φ₀)
        (X.toCode.1.edgeMap X.toCode.2 R ω) (Y.toCode.1.edgeMap Y.toCode.2 R ω)
        (fun u => retract (holeState L T u))
        (IsRuledMultiple D T J ν hJ J ν hJ fun q p k => incl p q ∧ IsUnit k)
        (IsRuledMultiple D T J' ν' hJ' J ν hJ fun q p k => slide p q k)
        (IsHomotopicToId Y) := by
  obtain ⟨G, G', hG, hG', hd, hd', hmap⟩ := hf
  obtain ⟨i, π, ⟨H⟩, hπ, hfix⟩ := hsimp G G' hG hG' hd hd'
  obtain ⟨σ, hσ, -⟩ :=
    Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel N hY' hQ
  refine ⟨Diagram.PD.readChainMap (ρ ≫ (f ≫ π) ≫ ρ'),
    ⟨(Diagram.PD.readHomotopy (((((H.compLeft f).trans
      (Homotopy.ofEq (Category.comp_id f))).compRight ρ').compLeft ρ))).symm⟩, ?_⟩
  have hr : ∀ w z : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool,
      relabelledHom R ω N N w z (∑ u ∈ Finset.univ.filter fun u => retract (holeState L T u),
          (relabelledHom R ω N M w u).symm (dottedMap (G' (imageState N w) (imageState M u))) ≫
            (relabelledHom R ω M N u z).symm (dottedMap (i (imageState M u) (imageState N z)))) =
        dottedMap (Canon.ClarkMorrisonWalker.mapEntry π (imageState N w) (imageState N z)) := by
    intro w z
    rw [hπ, Canon.ClarkMorrisonWalker.dottedMap_sum]
    exact (sum_relabelledHom N M N _ (ofMirrorThree U).InSummand hkept
        (x' := fun B => dottedMap (G' (imageState N w) B))
        (y' := fun B => dottedMap (i B (imageState N z)))
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)).trans
      (Finset.sum_congr rfl fun B _ => (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm)
  refine ProjectsThenUnsimplifies.of_fixes (fun v u x hu hv hne hx =>
      (isRuledMultiple_iff_eq_zero hne.symm
        fun _ hk => (hincl _ _ hu hv hk.1).symm).1 hx)
    (g := fun v u => (relabelledHom R ω M M v u).symm (dottedMap (G _ _)))
    (i := fun u w => (relabelledHom R ω M N u w).symm (dottedMap (i _ _)))
    (g' := fun w u => (relabelledHom R ω N M w u).symm (dottedMap (G' _ _))) ?_ (fun v w => ?_)
    fun u hu => ⟨?_, fun v hne => hcorrection v u _ hu hne (hG _ _ ((hkept u).1 hu)),
      fun w => hslide w u _ hu (hG' _ _ ((hkept u).1 hu)), fun v => ?_, fun v => ?_, fun w => ?_⟩
  · exact (funext₂ fun v z => ((LinearEquiv.eq_symm_apply _).2 (hr v z)).symm) ▸
      exists_isHomotopicToId_read N hσ H
  · refine (relabelledHom R ω M N v w).injective ?_
    refine (relabelledHom_chainEntry_readChainMap M N (f ≫ π) hρ hρ' v w).trans
      (Eq.trans ?_ (sum_relabelledHom M M N _ (ofMirrorThree U).InSummand hkept
        (x' := fun B => dottedMap (G (imageState M v) B))
        (y' := fun B => dottedMap (i B (imageState N w)))
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)
        (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm)).symm)
    rw [Canon.ClarkMorrisonWalker.mapEntry_comp]
    simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
    refine Eq.trans ?_ (Canon.ClarkMorrisonWalker.dottedMap_sum _
      fun B => G (imageState M v) B ≫ i B (imageState N w))
    refine congrArg dottedMap ?_
    simp only [hπ, Preadditive.comp_sum, ← Category.assoc]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun B hB => ?_)
    rw [← Preadditive.sum_comp, hmap _ _ (Finset.mem_filter.1 hB).2]
  · refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (relabelledHom_id M u).symm)
    rw [(ofMirrorThree U).eq_id_of_isReverseRetractEntry (hG _ _ ((hkept u).1 hu))]
    exact CategoryTheory.Functor.map_id _ _
  · refine (LinearEquiv.eq_symm_apply _).2 ?_
    rw [sum_univ_relabelledHom M N M
      (x' := fun A => dottedMap (Canon.ClarkMorrisonWalker.mapEntry (f ≫ π) (imageState M v) A))
      (y' := fun A => dottedMap (G' A (imageState M u)))
      (fun w => (relabelledHom_chainEntry_readChainMap M N (f ≫ π) hρ hρ' v w).symm)
      (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)]
    simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
    refine (Canon.ClarkMorrisonWalker.dottedMap_sum _ _).symm.trans (congrArg dottedMap ?_)
    simp only [Canon.ClarkMorrisonWalker.mapEntry_comp, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_comm]
    simp only [← Preadditive.comp_sum, hfix _ _ ((hkept u).1 hu)]
    exact hmap _ _ ((hkept u).1 hu)
  · refine (relabelledHom R ω M M v u).injective ?_
    beta_reduce
    refine (sum_univ_relabelledHom M M M
      (x' := fun C => dottedMap (Canon.ClarkMorrisonWalker.edgeMap ω P (imageState M v) C))
      (y' := fun C => dottedMap (G C (imageState M u)))
      (fun z => (relabelledHom_edgeMap M v z).symm)
      (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)).trans ?_
    refine Eq.trans ?_ (sum_relabelledHom M M M _ (ofMirrorThree U).InSummand hkept
      (x' := fun B => dottedMap (G (imageState M v) B))
      (y' := fun B => dottedMap
        (∑ C, Canon.ClarkMorrisonWalker.edgeMap ω P B C ≫ G C (imageState M u)))
      (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm) (fun u₁ _ => ?_)).symm
    · simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
      exact (Canon.ClarkMorrisonWalker.dottedMap_sum _ _).symm.trans
        ((congrArg dottedMap (hd _ _ ((hkept u).1 hu))).trans
          (Canon.ClarkMorrisonWalker.dottedMap_sum _ _))
    · rw [Canon.ClarkMorrisonWalker.dottedMap_sum]
      exact (Finset.sum_congr rfl fun A _ => Canon.ClarkMorrisonWalker.dottedMap_comp _ _).trans
        (sum_univ_relabelledHom M M M (fun z => (relabelledHom_edgeMap M u₁ z).symm)
          (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)).symm
  · refine (relabelledHom R ω N M w u).injective ?_
    beta_reduce
    refine (sum_univ_relabelledHom N N M
      (x' := fun C => dottedMap (Canon.ClarkMorrisonWalker.edgeMap ω Q (imageState N w) C))
      (y' := fun C => dottedMap (G' C (imageState M u)))
      (fun z => (relabelledHom_edgeMap N w z).symm)
      (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)).trans ?_
    refine Eq.trans ?_ (sum_relabelledHom N M M _ (ofMirrorThree U).InSummand hkept
      (x' := fun B => dottedMap (G' (imageState N w) B))
      (y' := fun B => dottedMap
        (∑ C, Canon.ClarkMorrisonWalker.edgeMap ω P B C ≫ G C (imageState M u)))
      (fun _ _ => (LinearEquiv.apply_symm_apply _ _).symm) (fun u₁ _ => ?_)).symm
    · simp only [← Canon.ClarkMorrisonWalker.dottedMap_comp]
      exact (Canon.ClarkMorrisonWalker.dottedMap_sum _ _).symm.trans
        ((congrArg dottedMap (hd' _ _ ((hkept u).1 hu))).trans
          (Canon.ClarkMorrisonWalker.dottedMap_sum _ _))
    · rw [Canon.ClarkMorrisonWalker.dottedMap_sum]
      exact (Finset.sum_congr rfl fun A _ => Canon.ClarkMorrisonWalker.dottedMap_comp _ _).trans
        (sum_univ_relabelledHom M M M (fun z => (relabelledHom_edgeMap M u₁ z).symm)
          (fun _ => (LinearEquiv.apply_symm_apply _ _).symm)).symm
end ClarkMorrisonWalker

end
