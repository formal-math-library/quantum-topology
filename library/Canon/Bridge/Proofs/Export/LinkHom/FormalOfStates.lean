/-
Comparisons of drawn codes from isomorphisms at the states of a tangle diagram without ends.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ColouredStates
import Canon.Bridge.Proofs.Export.LinkHom.SeamlessReading
import Canon.Bridge.Proofs.Export.LinkHom.SpannedSurfaces
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DottedBigon
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledHoms

/-!
# Comparisons of codes from coloured isomorphisms at states

Let `ω ^ 2 = -1`. Isomorphisms from the seamless circles of the smoothings to the disoriented
smoothings of the states that carry the edges of the cube to the signed saddles and are forwards
units times coloured surfaces come from a coloured comparison of the formal bracket of the code
with its disoriented complex. Both the inverses and the units on the edges are determined, as only
zero kills the value of an edge.

## Main results

* `Export.exists_formalComparison_of_states`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Sum
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface homEquivOfRelabellings)
open BarNatan (OrientedTangleDiagram Cob3l cubeEdge toUndotted)
open Canon.ClarkMorrisonWalker (dottedMap plainFunctor FormalComparison UndottedDisorientedCob)
open Canon.UnorientedVirtualTangleDiagram (edgeEntry)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

/-- Colours of a surface are colours of it relabelled. -/
theorem isColouredBy_relabel {S T S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    {α : Canon.ClarkMorrisonWalker.Relabelling S S'}
    {β : Canon.ClarkMorrisonWalker.Relabelling T T'}
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface S T}
    {cS : S'.Circle ⊕ S'.Mark × Bool → Bool} {cT : T'.Circle ⊕ T'.Mark × Bool → Bool}
    (h : f.IsColouredBy (cS ∘ Sum.map α.circle (Prod.map α.mark id))
      (cT ∘ Sum.map β.circle (Prod.map β.mark id))) :
    (f.relabel α β).IsColouredBy cS cT := by
  obtain ⟨c, hc, hS, hT⟩ := h
  have key : ∀ x, Canon.ClarkMorrisonWalker.DisorientedSurface.atomColour cS cT c
      (Sum.map α.circle (Sum.map β.circle id) x) =
        Canon.ClarkMorrisonWalker.DisorientedSurface.atomColour
          (cS ∘ Sum.map α.circle (Prod.map α.mark id))
          (cT ∘ Sum.map β.circle (Prod.map β.mark id)) c x := by
    rintro (x | x | ⟨z, b⟩) <;> rfl
  refine ⟨c, fun R hR x hx y hy => ?_, fun m b => ?_, fun m b => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact (key x).trans ((hc Q hQ x hx' y hy').trans (key y).symm)
  · simpa [Canon.ClarkMorrisonWalker.DisorientedSurface.relabel,
      Canon.ClarkMorrisonWalker.DisorientedSurface.atomColour] using hS (α.mark.symm m) b
  · simpa [Canon.ClarkMorrisonWalker.DisorientedSurface.relabel,
      Canon.ClarkMorrisonWalker.DisorientedSurface.atomColour] using hT (β.mark.symm m) b

variable {R : Type} [CommRing R] {ω : Rˣ} (X : OrientedTangleDiagram [])
  {hD : X.linkTangle.IsPlanar}

/-- Read on the plain circles, a morphism out of the circles of the state is that morphism after
the renaming. -/
theorem homEquiv_plainRelabelling_eq_comp (s : X.State) {T : DisorientedSmoothing}
    {T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T')
    (x : (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ⟶
      DisCob.of T) :
    homEquivOfRelabellings R ω (plainRelabelling (X.smoothing s)) β x =
      dottedMap (plainStateIso X hD s).hom ≫
        homEquivOfRelabellings R ω (stateRelabelling X hD s) β x := by
  refine (ClarkMorrisonWalker.homEquivOfRelabellings_apply _ _ _).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (ClarkMorrisonWalker.homEquivOfRelabellings_apply _ _ _)).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    (ClarkMorrisonWalker.otherClass_upper_lower (stateRelabelling X hD s)).symm).trans ?_)
  refine (congrArg (fun z => _ ≫ z ≫ _) (upperCylinder_comp_plainStateIso X s).symm).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (ClarkMorrisonWalker.otherClass_lower_upper _)).trans (Category.id_comp _)

variable {k : Canon.LinkHomology.PointColouring (X.toCode.1.toLinkDiagram X.toCode.2)}

/-- A coloured surface out of the circles of a smoothing is, with a surface back, a coloured pair
of surfaces of the drawn state. -/
theorem isColouredIso_of_surface (hk : Canon.LinkHomology.IsColoured
      (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    {s : X.State} {Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
      (X.toCode.1.disorientedSmoothing X.toCode.2 s)}
    (hd : ∀ r, Y.dots r = 0) (hdeg : Y.degree = 0)
    (hcol : Y.IsColouredBy (fun _ => false) (X.toCode.1.endColour X.toCode.2 s fun q =>
      k ((X.toCode.1.codeDartPoint X.toCode.2).symm q)))
    (hbij : Function.Bijective fun l => Y.compOf (Y.regionOf (inl l)))
    (hcell : ∀ a, Y.compOf (Y.regionOf (upperPiece Y a)) =
      Y.compOf (Y.regionOf (inl (cellLoop X hD s a))))
    {P Q} (h : Canon.ClarkMorrisonWalker.IsColouredIso
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (X.toCode.1.toLinkDiagram X.toCode.2) (X.stateSet s))
      (Canon.ClarkMorrisonWalker.markCircle hD (X.stateSet s))
      (Canon.ClarkMorrisonWalker.stateColour k (X.stateSet s)) P Q) :
    Canon.ClarkMorrisonWalker.IsColouredIso
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (X.toCode.1.toLinkDiagram X.toCode.2) (X.stateSet s))
      (Canon.ClarkMorrisonWalker.markCircle hD (X.stateSet s))
      (Canon.ClarkMorrisonWalker.stateColour k (X.stateSet s))
      (Y.toOther.relabel (stateRelabelling X hD s)
        (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))) Q := by
  let α := stateRelabelling X hD s
  let β := X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)
  have hu : (Y.toOther.relabel α β).IsUndotted := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    rw [ClarkMorrisonWalker.DisorientedSurface.regions_toOther] at hq
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hd r
  have hχ : (Y.toOther.relabel α β).eulerChar = 0 := by
    rw [← hdeg, ← ClarkMorrisonWalker.degree_toOtherCob,
      ← Canon.ClarkMorrisonWalker.DisorientedSurface.degree_relabel Y.toOther α β,
      Canon.ClarkMorrisonWalker.DisorientedSurface.degree]
    rw [Multiset.map_congr rfl hu]
    simp
  let π' : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
      (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark → (X.smoothing s).Loop :=
    fun y => cellLoop X hD s (y.map id fun m => (m, true))
  have hupper : ∀ y, endComponent Y (inr y) = Y.compOf (Y.regionOf (inl (π' y))) := by
    rintro (C | m)
    · exact hcell (inl C)
    · exact (Y.compOf_side (Y.seamOf (inr m)) true).symm.trans (hcell (inr (m, true)))
  have hπ : ∀ y, α.circle (π' y) = Canon.ClarkMorrisonWalker.markCircle hD (X.stateSet s)
      (Sum.map β.circle β.mark y) := fun y => by
    refine ((X.loopCircleEquiv hD s).apply_symm_apply _).trans ?_
    refine Eq.trans (stateCircle_cell X.toCode.1 X.toCode.2
      (X.toCode.1.mem_stateFinset s) hD (y.map id fun m => (m, true))).symm ?_
    rcases y with y | y <;> rfl
  refine ⟨hu, h.isUndotted_inv, hχ, h.eulerChar_inv,
    (spans_toOther_of_surjective fun c => ?_).relabel α β, h.spans_inv, ?_, h.isColouredBy_inv,
    fun a b => ?_, h.isLabelledBy_inv_iff⟩
  · obtain ⟨l, rfl⟩ := hbij.2 c
    exact ⟨inl (inl l), rfl⟩
  · refine isColouredBy_relabel (toOther_isColouredBy ?_)
    refine cast (congrArg (Y.IsColouredBy _) (funext fun x => ?_)) hcol
    exact (stateColour_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset s) hk x).symm
  · refine (Canon.ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_relabel_iff α β).trans
      (isLabelledBy_toOther_iff.trans ⟨?_, fun hab => ?_⟩)
    · rintro ⟨f, hf⟩ x
      obtain ⟨y, rfl⟩ : ∃ y, Sum.map β.circle β.mark y = x :=
        ⟨Sum.map β.circle.symm β.mark.symm x, by
          rcases x with x | x
          exacts [congrArg inl (β.circle.apply_symm_apply x),
            congrArg inr (β.mark.apply_symm_apply x)]⟩
      refine ((hf (inr y)).symm.trans ((congrArg f (hupper y)).trans
        (hf (inl (inl (π' y)))))).trans ?_
      exact congrArg (fun z => a (inl z)) (hπ y)
    · let ε := Equiv.ofBijective _ hbij
      refine ⟨fun c => a (inl (α.circle (ε.symm c))), ?_⟩
      rintro ((l | m) | y)
      · exact congrArg (fun z => a (inl (α.circle z))) (ε.symm_apply_apply l)
      · exact m.elim PEmpty.elim PEmpty.elim
      · refine (congrArg (fun c => a (inl (α.circle (ε.symm c)))) (hupper y)).trans ?_
        refine (congrArg (fun z => a (inl (α.circle z))) (ε.symm_apply_apply (π' y))).trans ?_
        exact (congrArg (fun z => a (inl z)) (hπ y)).trans (hab _).symm

/-- **A coloured comparison from the isomorphisms at the states.** Isomorphisms that carry the
edges of the cube to the signed saddles and are forwards units times coloured surfaces are those
of a coloured comparison. -/
theorem exists_formalComparison_of_states (hω : (ω : R) ^ 2 = -1)
    (hk : Canon.LinkHomology.IsCanonicalColour (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    (e : ∀ s : X.State,
      (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
        DisCob.of (X.toCode.1.disorientedSmoothing X.toCode.2 s))
    (hedge : ∀ s t, plainHomRead R ω ((Cob3l.quotient 0).map
        (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫ (e t).hom =
      (e s).hom ≫ X.toCode.1.edgeMap X.toCode.2 R ω s t)
    (he : ∀ s, ∃ (Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
        (X.toCode.1.disorientedSmoothing X.toCode.2 s)) (w : Rˣ),
      (e s).hom = (w : R) • DisCob.ofSurface Y ∧
      (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
      Y.IsColouredBy (fun _ => false) (X.toCode.1.endColour X.toCode.2 s fun q =>
        k ((X.toCode.1.codeDartPoint X.toCode.2).symm q)) ∧
      Function.Bijective (fun l => Y.compOf (Y.regionOf (inl l))) ∧
      ∀ a, Y.compOf (Y.regionOf (upperPiece Y a)) =
        Y.compOf (Y.regionOf (inl (cellLoop X hD s a)))) :
    ∃ κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD,
      (∀ B, κ.IsColouredAt k B) ∧ ∀ s, stateComparisonIso X κ s = e s := by
  classical
  let G := plainFunctor R ω
  let D := X.toCode.1.toLinkDiagram X.toCode.2
  let σ : X.State ≃ Finset (Fin D.numCrossings) := X.toCode.1.stateFinset
  -- the isomorphism at each state, with its surfaces
  have hI : ∀ s, ∃ (I : G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD
        (X.stateSet s)⟩ ≅
      (⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D (X.stateSet s),
        Canon.ClarkMorrisonWalker.stateShift D (X.stateSet s)⟩ : UndottedDisorientedCob R ω))
      (P : Canon.ClarkMorrisonWalker.DisorientedSurface
        (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
          (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)).Circle)
        (Canon.ClarkMorrisonWalker.disorientedSmoothing D (X.stateSet s)))
      (Q : Canon.ClarkMorrisonWalker.DisorientedSurface
        (Canon.ClarkMorrisonWalker.disorientedSmoothing D (X.stateSet s))
        (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
          (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)).Circle))
      (h : Canon.ClarkMorrisonWalker.IsColouredIso
        (Canon.ClarkMorrisonWalker.markCircle hD (X.stateSet s))
        (Canon.ClarkMorrisonWalker.stateColour k (X.stateSet s)) P Q),
      (∃ w : Rˣ, I.hom = (w : R) • UndottedDisorientedCob.ofSurface P h.isUndotted_hom) ∧
      (∃ w : Rˣ, I.inv = (w : R) • UndottedDisorientedCob.ofSurface Q h.isUndotted_inv) ∧
      homEquivOfRelabellings R ω (stateRelabelling X hD s)
        (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)) (e s).hom =
          dottedMap I.hom := by
    intro s
    obtain ⟨Y, w, hw, hd, hdeg, hcol, hbij, hcell⟩ := he s
    obtain ⟨P₀, Q, h₀, -, u, hu, hu'⟩ := Canon.ClarkMorrisonWalker.exists_isColouredIso_state
      (ω := ω) hD hk hω (subset_refl (Canon.ClarkMorrisonWalker.dottedNeckRelations R ω))
      (X.stateSet s)
    have h := isColouredIso_of_surface X hk.toIsColoured hd hdeg hcol hbij hcell h₀
    obtain ⟨c, hc⟩ := h.exists_unit_comp (fun C => by
      obtain ⟨p, rfl⟩ :=
        Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hD C
      obtain ⟨x, hx⟩ := Canon.ClarkMorrisonWalker.exists_liesOn (X.stateSet s) p
      exact ⟨x.map id Prod.fst, (Canon.ClarkMorrisonWalker.markCircle_map_fst x).trans
        (Canon.ClarkMorrisonWalker.stateCircle_eq hx)⟩) hω
      (subset_refl (Canon.ClarkMorrisonWalker.dottedNeckRelations R ω))
    let p := UndottedDisorientedCob.ofSurface (R := R) (ω := ω)
      (X := G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)⟩)
      (Y := ⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D (X.stateSet s),
        Canon.ClarkMorrisonWalker.stateShift D (X.stateSet s)⟩) _ h.isUndotted_hom
    let p₀ := UndottedDisorientedCob.ofSurface (R := R) (ω := ω)
      (X := G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)⟩)
      (Y := ⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D (X.stateSet s),
        Canon.ClarkMorrisonWalker.stateShift D (X.stateSet s)⟩) P₀ h₀.isUndotted_hom
    let q := UndottedDisorientedCob.ofSurface (R := R) (ω := ω)
      (X := ⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D (X.stateSet s),
        Canon.ClarkMorrisonWalker.stateShift D (X.stateSet s)⟩)
      (Y := G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)⟩)
      Q h₀.isUndotted_inv
    have hpq : p ≫ q = (c : R) • 𝟙 _ := Subtype.ext hc
    have hqp₀ : q ≫ p₀ = (u : R) • 𝟙 _ := Subtype.ext hu'
    -- the two forward surfaces differ by a unit
    have hpp : (u : R) • p = (c : R) • p₀ := by
      have := congrArg (· ≫ p₀) hpq
      simpa only [Category.assoc, hqp₀, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
        Category.id_comp] using this
    have hqp : q ≫ p = (c : R) • 𝟙 _ := by
      have := congrArg (fun z => ((u⁻¹ : Rˣ) : R) • (q ≫ z)) hpp
      simp only [Linear.comp_smul, hqp₀, smul_smul] at this
      rwa [Units.inv_mul, one_smul, mul_left_comm, Units.inv_mul, mul_one] at this
    refine ⟨⟨(w : R) • p, (((w * c)⁻¹ : Rˣ) : R) • q, ?_, ?_⟩, _, _, h, ⟨w, rfl⟩, ⟨_, rfl⟩, ?_⟩
    · rw [Linear.smul_comp, Linear.comp_smul, hpq, smul_smul, smul_smul, ← Units.val_mul,
        ← Units.val_mul, mul_comm w, mul_assoc, inv_mul_cancel, Units.val_one, one_smul]
    · rw [Linear.smul_comp, Linear.comp_smul, hqp, smul_smul, smul_smul, ← Units.val_mul,
        ← Units.val_mul, mul_assoc, inv_mul_cancel, Units.val_one, one_smul]
    · rw [hw, map_smul, ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface]
      exact (Canon.ClarkMorrisonWalker.dottedMap_smul (w : R) p).symm
  choose I P Q hPQ hhom hinv hdot using hI
  -- they carry edges to edges, as only zero kills the value of an edge
  have hmap : ∀ s t, G.map (edgeEntry R hD (X.stateSet s) (X.stateSet t)) ≫ (I t).hom =
      (I s).hom ≫ Canon.ClarkMorrisonWalker.edgeMap ω D (X.stateSet s) (X.stateSet t) := by
    intro s t
    have hdt : dottedMap (G.map (edgeEntry R hD (X.stateSet s) (X.stateSet t)) ≫ (I t).hom) =
        dottedMap ((I s).hom ≫
          Canon.ClarkMorrisonWalker.edgeMap ω D (X.stateSet s) (X.stateSet t)) := by
      let β := fun u : X.State =>
        X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset u)
      let p := fun u : X.State => (UndottedDisorientedCob.toDotted R ω).mapIso
        (plainStateIso (R := R) (ω := ω) X hD u)
      have hplain : ∀ u, homEquivOfRelabellings R ω (plainRelabelling (X.smoothing u)) (β u)
          (e u).hom = dottedMap ((plainStateIso X hD u).hom ≫ (I u).hom) := fun u =>
        (homEquiv_plainRelabelling_eq_comp X (hD := hD) u (β u) (e u).hom).trans
          ((congrArg (_ ≫ ·) (hdot u)).trans
            (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm)
      have h := ((ClarkMorrisonWalker.homEquivOfRelabellings_comp _
        (plainRelabelling (X.smoothing t)) _ _ _).symm.trans
          (congrArg (homEquivOfRelabellings R ω (plainRelabelling (X.smoothing s)) (β t))
            (hedge s t))).trans
          (ClarkMorrisonWalker.homEquivOfRelabellings_comp _ (β s) _ _ _)
      have h' := ((congrArg₂ (· ≫ ·) (homEquiv_plainHomRead _) (hplain t)).symm.trans h).trans
        (congrArg₂ (· ≫ ·) (hplain s) (X.toCode.1.codeHom_edgeMap X.toCode.2 s t))
      refine ((p s).cancel_iso_hom_left _ _).1 ?_
      refine (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans (Eq.trans ?_
        (Canon.ClarkMorrisonWalker.dottedMap_comp _ _))
      refine Eq.trans (congrArg dottedMap ?_) (((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).trans
        h').trans ((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans
          (congrArg dottedMap (Category.assoc _ _ _))))
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (plain_map_edge_comp_plainStateIso X (hD := hD) s t).symm)).trans (Category.assoc _ _ _)
    by_cases hcov : X.stateSet s ⋖ X.stateSet t
    · obtain ⟨v, hv⟩ := Canon.ClarkMorrisonWalker.exists_unit_map_edgeEntry hω hk hcov
        (hPQ s) (hPQ t) (I s) (I t) (hhom s) (hinv t)
      set E := edgeEntry R hD (X.stateSet s) (X.stateSet t)
      have hz : dottedMap (G.map (((v : R) - 1) • E) ≫ (I t).hom) = 0 := by
        rw [G.map_smul, Linear.smul_comp, Canon.ClarkMorrisonWalker.dottedMap_smul, sub_smul,
          one_smul, sub_eq_zero]
        refine ((congrArg (_ • ·) hdt).trans ?_)
        rw [← Canon.ClarkMorrisonWalker.dottedMap_smul, ← hv]
      rw [Canon.ClarkMorrisonWalker.dottedMap_comp] at hz
      have hz' : dottedMap (G.map (((v : R) - 1) • E)) = 0 :=
        (cancel_mono ((UndottedDisorientedCob.toDotted R ω).mapIso (I t)).hom).1
          (hz.trans Limits.zero_comp.symm)
      have hv1 := Canon.LinkHomology.eq_zero_of_smul_edgeEntry R hcov
        (Canon.ClarkMorrisonWalker.localValue_eq_zero_of_dottedMap _ hz')
      rw [hv, sub_eq_zero.1 hv1, one_smul]
    · have h0 : Canon.ClarkMorrisonWalker.edgeMap (R := R) ω D (X.stateSet s) (X.stateSet t) = 0 :=
        if_neg fun he => hcov ((Finset.covBy_iff_card_sdiff_eq_one).2
          ⟨he.1, by rw [Finset.card_sdiff_of_subset he.1, he.2]; omega⟩)
      rw [h0, Limits.comp_zero,
        Canon.UnorientedVirtualTangleDiagram.edgeEntry_of_not_covBy (k := R) (hD := hD) hcov]
      exact (congrArg (· ≫ (I t).hom) (G.map_zero _ _)).trans Limits.zero_comp
  let J : ∀ B : Finset (Fin D.numCrossings),
      G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD B⟩ ≅
        (⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D B,
          Canon.ClarkMorrisonWalker.stateShift D B⟩ : UndottedDisorientedCob R ω) :=
    σ.piCongrLeft (fun B => G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD B⟩ ≅
        (⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D B,
          Canon.ClarkMorrisonWalker.stateShift D B⟩ : UndottedDisorientedCob R ω)) I
  have hJ : ∀ s, J (X.stateSet s) = I s := Equiv.piCongrLeft_apply_apply (fun B =>
    G.obj ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD B⟩ ≅
      (⟨Canon.ClarkMorrisonWalker.disorientedSmoothing D B,
        Canon.ClarkMorrisonWalker.stateShift D B⟩ : UndottedDisorientedCob R ω)) σ I
  have hsurj : ∀ B, ∃ s, X.stateSet s = B := fun B => ⟨σ.symm B, σ.apply_symm_apply B⟩
  let κ : FormalComparison (D := D) G hD :=
    { iso := J
      map_edge := fun B B' => by
        obtain ⟨s, rfl⟩ := hsurj B
        obtain ⟨t, rfl⟩ := hsurj B'
        rw [hJ, hJ]
        exact hmap s t
      hom_mem := fun B => by
        obtain ⟨s, rfl⟩ := hsurj B
        obtain ⟨w, hw⟩ := hhom s
        rw [hJ, hw]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨P s, (hPQ s).isUndotted_hom, (hPQ s).eulerChar_hom, rfl⟩)
      inv_mem := fun B => by
        obtain ⟨s, rfl⟩ := hsurj B
        obtain ⟨w, hw⟩ := hinv s
        rw [hJ, hw]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨Q s, (hPQ s).isUndotted_inv, (hPQ s).eulerChar_inv, rfl⟩) }
  refine ⟨κ, fun B => ?_, fun s => Iso.ext ((homEquivOfRelabellings R ω (stateRelabelling X hD s)
    (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))).injective ?_)⟩
  · obtain ⟨s, rfl⟩ := hsurj B
    refine ⟨P s, Q s, hPQ s, ?_, ?_⟩
    · show ∃ w : Rˣ, (J _).hom = _
      rw [hJ]
      exact hhom s
    · show ∃ w : Rˣ, (J _).inv = _
      rw [hJ]
      exact hinv s
  · rw [hdot, homEquiv_stateComparisonIso_hom]
    exact congrArg (fun i => dottedMap i.hom) (hJ s)

end Export

end
