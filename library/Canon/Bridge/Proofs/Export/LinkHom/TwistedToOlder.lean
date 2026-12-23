/-
Twisted comparisons of link diagrams, read on their codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourLifts
import Canon.Bridge.Proofs.Export.LinkHom.ComparisonUnits
import Canon.Bridge.Proofs.Export.LinkHom.OlderComparisons
import Canon.Bridge.Proofs.Export.LinkHom.TwistedStates
import Canon.Lemmas.Export.LinkHom.ColourCylinder

/-!
# Twisted comparisons, read on the codes

A surface of the shape of a coloured cylinder is homeomorphic to it.  So a comparison of a link
diagram that is coloured and twisted by a colour of its points comes from a comparison of the
code that is coloured and twisted by that colouring.

## Main results

* `Export.isHomeomorphic_colourCylinder_of_seamEquiv`;
* `Export.FormalComparison.exists_isComparisonAt`.
-/

noncomputable section

open Sum
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface homEquivOfRelabellings)
open Canon.ClarkMorrisonWalker (plainFunctor gaussianUnitI)
open Canon.ClarkMorrisonWalker.DisorientedSurface (colourCylinder cylinderPiece renameSeams)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

/-- Of two equivalent elements that differ, each is at a step of the relation. -/
theorem eq_or_exists_step_of_eqvGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.EqvGen r a b) : a = b ∨ (∃ x, r a x ∨ r x a) ∧ ∃ y, r b y ∨ r y b := by
  induction h with
  | rel a b h => exact .inr ⟨⟨b, .inl h⟩, a, .inr h⟩
  | refl a => exact .inl rfl
  | symm a b _ ih => exact ih.elim (fun e => .inl e.symm) fun e => .inr ⟨e.2, e.1⟩
  | trans a b c _ _ ih ih' =>
    rcases ih with rfl | h
    · exact ih'
    rcases ih' with rfl | h'
    · exact .inr h
    · exact .inr ⟨h.1, h'.2⟩

variable {S T : DisorientedSmoothing} {T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
  [IsEmpty T'.Mark] {A : Type} [Fintype A] [DecidableEq A]
  {α : Canon.ClarkMorrisonWalker.Relabelling S.toOther
    (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A)}
  {β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'} {Y : DisorientedSurface S T}
  {e : T'.Circle ≃ A} {c : T'.Circle → Bool} {col : T.Circle → Bool} {π : T.Circle → S.Circle}

/-- **A surface of the shape of a coloured cylinder is homeomorphic to it.** -/
theorem isHomeomorphic_colourCylinder_of_seamEquiv (hπ : ∀ C, α.circle (π C) = e (β.circle C))
    (hcol : ∀ C, c (β.circle C) = col C) (hd : ∀ r, Y.dots r = 0) (hdeg : Y.degree = 0)
    (hbij : Function.Bijective fun l => Y.compOf (Y.regionOf (inl l)))
    (hup : ∀ C, Y.compOf (Y.regionOf (inr (inl C))) = Y.compOf (Y.regionOf (inl (π C))))
    (σ : Y.Seam ≃ {C : T.Circle // col C = true})
    (hσ : ∀ z, Y.regionOf (inr (inr (z, true))) = Y.regionOf (inl (π (σ z).1)) ∧
      Y.regionOf (inr (inr (z, false))) = Y.regionOf (inr (inl (σ z).1))) :
    (Y.toOther.relabel α β).IsHomeomorphic (colourCylinder e c) := by
  classical
  have hlow : ∀ C, col C = false → Y.regionOf (inr (inl C)) = Y.regionOf (inl (π C)) := by
    intro C hC
    refine (eq_or_exists_step_of_eqvGen (Quot.eqvGen_exact (hup C))).resolve_right ?_
    rintro ⟨⟨x, h⟩, -⟩
    obtain ⟨z, hz⟩ : ∃ z, Y.compOf (Y.regionOf (inr (inl C))) = Y.seamComp z := by
      rcases h with ⟨z, h, -⟩ | ⟨z, -, h⟩
      exacts [⟨z, (congrArg Y.compOf h).trans (Y.compOf_side z true)⟩,
        ⟨z, (congrArg Y.compOf h).trans (Y.compOf_side z false)⟩]
    have hzC : C = (σ z).1 := by
      refine β.circle.injective (e.injective ?_)
      refine (hπ C).symm.trans (Eq.trans (congrArg α.circle ?_) (hπ _))
      exact hbij.1 ((hup C).symm.trans (hz.trans (congrArg Y.compOf (hσ z).1)))
    exact absurd (hC.symm.trans (hzC ▸ (σ z).2)) Bool.false_ne_true
  have hloop : ∀ r, ∃ l, Y.compOf (Y.regionOf (inl l)) = Y.compOf r := fun r => hbij.2 _
  have hY : Function.Surjective (endComponent Y) := fun p => by
    obtain ⟨r, rfl⟩ := Quot.exists_rep p
    exact (hloop r).elim fun l hl => ⟨inl (inl l), hl⟩
  let ε : Y.Seam ≃ {s : T'.Circle // c s = true} := σ.trans
    (Equiv.subtypeEquiv β.circle fun C => by rw [← hcol])
  let rep : T'.Circle × Bool → Y.Region := fun q => bif q.2 then
      Y.regionOf (inr (inl (β.circle.symm q.1))) else Y.regionOf (inl (π (β.circle.symm q.1)))
  have hrep : ∀ p, Y.regionOf p =
      rep (cylinderPiece e c (renameSeams ε (Sum.map α.circle (Sum.map β.circle id) p))) := by
    rintro (l | C | ⟨z, b⟩)
    · show _ = Y.regionOf (inl (π (β.circle.symm (e.symm (α.circle l)))))
      obtain ⟨D, hD⟩ := β.circle.surjective (e.symm (α.circle l))
      have hl : π D = l := α.circle.injective (by rw [hπ, hD, Equiv.apply_symm_apply])
      rw [← hD, Equiv.symm_apply_apply, hl]
    · show _ = bif c (β.circle C) then Y.regionOf (inr (inl (β.circle.symm (β.circle C))))
        else Y.regionOf (inl (π (β.circle.symm (β.circle C))))
      rw [hcol, Equiv.symm_apply_apply]
      cases hC : col C
      exacts [hlow C hC, rfl]
    · show _ = bif !b then Y.regionOf (inr (inl (β.circle.symm (β.circle (σ z).1))))
        else Y.regionOf (inl (π (β.circle.symm (β.circle (σ z).1))))
      rw [Equiv.symm_apply_apply]
      cases b
      exacts [(hσ z).2, (hσ z).1]
  have hu : (Y.toOther.relabel α β).IsUndotted := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    rw [ClarkMorrisonWalker.DisorientedSurface.regions_toOther] at hq
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hd r
  refine Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_ofPieces _ _ _ _ hu
    (fun p hp => ?_) ε (fun m => ?_) (fun a b hab p hp ha => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact ((spans_toOther_of_surjective hY).nonempty q hq).image _
  · rcases m with m | m
    exacts [m.elim, isEmptyElim m]
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    rw [ClarkMorrisonWalker.DisorientedSurface.regions_toOther] at hq
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', rfl⟩ : ∃ b', Sum.map α.circle (Sum.map β.circle id) b' = b :=
      Sum.map_surjective.2 ⟨α.circle.surjective,
        Sum.map_surjective.2 ⟨β.circle.surjective, Function.surjective_id⟩⟩ b
    refine Finset.mem_image_of_mem _ (Y.mem_otherRegion.2 ?_)
    exact ((hrep b').trans ((congrArg rep hab).symm.trans (hrep a').symm)).trans
      (Y.mem_otherRegion.1 ha')
  · have h₀ : (colourCylinder e c).eulerChar = 0 :=
      Canon.ClarkMorrisonWalker.DisorientedSurface.eulerChar_colourCylinder e c
    rw [← colourCylinder, h₀, Canon.ClarkMorrisonWalker.DisorientedSurface.eulerChar_relabel,
      Y.eulerChar_toOther]
    have hzero : Y.degree = Y.eulerChar := by
      simp [ClarkMorrisonWalker.DisorientedSurface.degree, hd]
    rw [← hzero, hdeg]

variable {X : OrientedTangleDiagram []}

/-- Only zero kills the identity of a plain smoothing among dotted combinations. -/
theorem eq_zero_of_dottedMap_smul_id {R : Type} [CommRing R] {ω : Rˣ}
    {Z : Canon.BarNatan.UndottedCob R 0} {r : R}
    (h : Canon.ClarkMorrisonWalker.dottedMap
      ((plainFunctor R ω).map (r • CategoryTheory.CategoryStruct.id Z)) = 0) : r = 0 := by
  classical
  let x : Z.smoothing.Circle → Canon.LinkHomology.KhovanovLabel := fun _ => .x
  have h' := congrArg (fun v => v (Pi.single x 1) x)
    ((map_smul (Canon.BarNatan.localValue R Z.smoothing Z.smoothing) r _).symm.trans
      (Canon.ClarkMorrisonWalker.localValue_eq_zero_of_dottedMap _ h))
  exact (mul_one r).symm.trans ((congrArg (r * ·) ((Canon.BarNatan.localValue_single _ x x).trans
    ((Canon.BarNatan.cobordismCoeff_id x x).trans (if_pos rfl)))).symm.trans h')

variable (X) in
/-- The oriented state is the oriented resolution of the code. -/
theorem stateSet_orientedState :
    X.stateSet (X.toCode.1.orientedState X.toCode.2) =
      (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1 := by
  show X.toCode.1.stateFinset (X.toCode.1.orientedState X.toCode.2) =
    Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false
  ext c
  have hne : ¬Canon.ClarkMorrisonWalker.IsDisorientedAt (X.toCode.1.toLinkDiagram X.toCode.2)
      (X.toCode.1.stateFinset (X.toCode.1.orientedState X.toCode.2)) c := fun e =>
    (X.toCode.1.isDisorientedAt_toLinkDiagram X.toCode.2 (X.toCode.1.mem_stateFinset _) c).1 e rfl
  unfold Canon.ClarkMorrisonWalker.IsDisorientedAt at hne
  refine Iff.trans ?_ (Iff.trans (@Finset.mem_filter _ _ (_) _ c)
    (and_iff_right (Finset.mem_univ _))).symm
  cases hp : (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c <;> simp_all <;> exact hne

/-- **A coloured and twisted comparison comes from a coloured and twisted one of the code.** -/
theorem FormalComparison.exists_isComparisonAt
    (κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X) (hD : X.linkTangle.IsPlanar)
    (k : ClarkMorrisonWalker.CodePoint X.toCode → Bool) (hκ : κ.IsColouredBy k) (htw : κ.IsTwistedBy k)
    {k₀ : Canon.LinkHomology.PointColouring X.linkCode}
    (hk₀ : (fun p => k (ClarkMorrisonWalker.codePoint X p)) = k₀)
    (hk : Canon.LinkHomology.IsCanonicalColour X.linkCode
      (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1 k₀) :
    ∃ κ₀ : Canon.ClarkMorrisonWalker.FormalComparison (D := X.linkCode)
        (plainFunctor GaussianInt gaussianUnitI) hD,
      Canon.ClarkMorrisonWalker.IsComparisonAt
          (D := X.linkCode) hk κ₀ ∧
        ∀ s, stateComparisonIso X κ₀ s = κ.iso s := by
  subst hk₀
  obtain ⟨κ₀, hcol, hiso⟩ := κ.exists_codeComparison (by decide) hD k hκ
  refine ⟨κ₀, ⟨hcol, ?_⟩, hiso⟩
  obtain ⟨Y, ov, c, hc, hY, hcyl, -⟩ := htw
  have := isEmpty_mark_orientedState X
  have := ClarkMorrisonWalker.isEmpty_mark_ofCircles
    (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop
  have hdeg := hcyl.degree_eq_zero
  obtain ⟨hann, hbij, hup, σ, hσ⟩ := hcyl
  have hov := fun C => (hc _ C (Diagram.PD.liesOn_pieceRep _)).1.symm
  have hkc := fun C => (hc _ C (Diagram.PD.liesOn_pieceRep _)).2
  let k' := fun p => k (ClarkMorrisonWalker.codePoint X p)
  have hk' : Canon.LinkHomology.IsColoured X.linkCode _ k' := hκ.isCanonicalColour.toIsColoured
  have key : ∀ B, B = X.stateSet (X.toCode.1.orientedState X.toCode.2) →
      ∀ [IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing X.linkCode B).Mark]
        (e : (Canon.ClarkMorrisonWalker.disorientedSmoothing X.linkCode B).Circle ≃
          (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD B).Circle),
        (∀ C, e C = Canon.ClarkMorrisonWalker.stateCircle hD (inl C)) →
        Canon.ClarkMorrisonWalker.dottedMap (κ₀.iso B).hom = ClarkMorrisonWalker.otherClass
          (Canon.ClarkMorrisonWalker.DottedDisorientedCobordism.mk
            (colourCylinder e fun C => Canon.ClarkMorrisonWalker.stateColour k' B (inl C))) := by
    rintro B rfl _ e he
    refine ((homEquiv_stateComparisonIso_hom X κ₀ _).symm.trans ((congrArg _
      ((congrArg CategoryTheory.Iso.hom (hiso _)).trans hY)).trans
        (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface _ _ Y))).trans
      (congrArg ClarkMorrisonWalker.otherClass (Quotient.sound ?_))
    refine isHomeomorphic_colourCylinder_of_seamEquiv
      (T' := Canon.ClarkMorrisonWalker.disorientedSmoothing X.linkCode
        (X.stateSet (X.toCode.1.orientedState X.toCode.2))) (fun C => ?_) (fun C => ?_)
      (fun r => (hann r).1) hdeg hbij hup σ hσ
    · rw [hov]
      exact ((loopCircleEquiv_loopThrough hD _ _).trans
        (stateCircle_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset _) hD
          (inl C)).symm).trans
        (he _).symm
    · refine (stateColour_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset _) hk'
        (inl C)).trans ?_
      refine Eq.trans ?_ (hkc C)
      exact congrArg (X.toCode.1.endColour X.toCode.2 _ · (inl C))
        (funext fun q => congrArg k ((ClarkMorrisonWalker.codePoint X).apply_symm_apply q))
  let E := Equiv.ofBijective _ (Canon.ClarkMorrisonWalker.bijective_stateCircle (hD := hD)
    (B := (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1))
  obtain ⟨κ₁, hcol₁, hcyl⟩ := Canon.ClarkMorrisonWalker.exists_formalComparison
    (ω := gaussianUnitI) (hD := hD) (by decide) hk
    (Canon.ClarkMorrisonWalker.eq_zero_of_smul_map_edgeEntry_comp fun c hc => by simpa using hc)
    (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1
  obtain ⟨u, hu⟩ := exists_unit_iso_hom_eq (show (gaussianUnitI : GaussianInt) ^ 2 = -1 by decide)
    hcol₁ hcol
  have hone : ((u : GaussianInt) - 1) • Canon.ClarkMorrisonWalker.dottedMap
      (κ₁.iso (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1).hom = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    refine ((Canon.ClarkMorrisonWalker.dottedMap_smul _ _).symm.trans
      (congrArg Canon.ClarkMorrisonWalker.dottedMap (hu _)).symm).trans ?_
    exact (key _ (stateSet_orientedState X).symm E fun _ => rfl).trans
      (congrArg Canon.ClarkMorrisonWalker.dottedMap (hcyl E fun _ => rfl)).symm
  have hu1 : (u : GaussianInt) = 1 := by
    refine sub_eq_zero.1 (eq_zero_of_dottedMap_smul_id (ω := gaussianUnitI)
      (Z := ⟨Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD
        (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1⟩) ?_)
    refine (congrArg Canon.ClarkMorrisonWalker.dottedMap ?_).trans (Eq.trans
      (Canon.ClarkMorrisonWalker.dottedMap_comp (((u : GaussianInt) - 1) • (κ₁.iso _).hom)
        (κ₁.iso _).inv) ?_)
    · exact (((plainFunctor GaussianInt gaussianUnitI).map_smul _ _).trans (congrArg _
        (((plainFunctor GaussianInt gaussianUnitI).map_id _).trans
          (κ₁.iso _).hom_inv_id.symm))).trans (CategoryTheory.Linear.smul_comp _ _ _ _ _ _).symm
    · rw [Canon.ClarkMorrisonWalker.dottedMap_smul, hone, CategoryTheory.Limits.zero_comp]
  have h := Canon.ClarkMorrisonWalker.FormalComparison.isTwistedAt_of_colourCylinder E _
    ((hu _).trans ((congrArg (· • _) hu1).trans ((one_smul _ _).trans (hcyl E fun _ => rfl))))
  refine cast (congrArg (κ₀.IsTwistedAt _) (funext fun C => ?_)) h
  obtain ⟨C, rfl⟩ := E.surjective C
  refine (congrArg (fun t => Canon.ClarkMorrisonWalker.stateColour k' _ (inl t))
    (E.symm_apply_apply C)).trans ?_
  exact (Canon.ClarkMorrisonWalker.circleValue_stateCircle hk' (inl C)).symm

end Export

end
