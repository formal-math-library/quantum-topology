/-
Comparisons of codes carried along relabellings.
-/
import Canon.Bridge.Proofs.BarNatan.DressedEquations
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.BarNatan.MoveTransfer
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourKeeps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DottedBigon
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelInverse
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepEntries

/-!
# Comparisons along relabellings

A relabelling of codes carries a coloured comparison of one code to one of the other, with the
colours read along it, such that the comparisons make exactly the disoriented renaming cylinders
of the formal ones.  No rescaling along the edges is needed, so any commutative ring will do.

## Main results

* `Export.exists_formalComparison_of_relabelling`: comparisons come back along a relabelling;
* `Export.exists_formalComparison_to_relabelling`: and go forth.
-/

noncomputable section

open scoped Classical

namespace Export

open CategoryTheory
open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint PointColouring IsCanonicalColour)
open Canon.LinkHomology.MovieStep (relabelEntry disorientedRelabelEntry)
open Canon.VirtualTangleDiagram (ofLinkDiagram)
open Canon.UnorientedVirtualTangleDiagram (stateSmoothing edgeEntry)
open Canon.ClarkMorrisonWalker Canon.ClarkMorrisonWalker.DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {D E : LinkDiagram}

/-- Colours canonical at the oriented resolution stay so along a relabelling. -/
theorem isCanonicalColour_comp_point (M : D.Relabelling E) {k : PointColouring E}
    (hk : IsCanonicalColour E (Finset.univ.filter fun c => E.isPositive c = false) k) :
    IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false)
      fun p => k (M.point p) :=
  ((Canon.LinkHomology.IsCanonicalColour.isLeftColouring hk).comp_point M).isCanonicalColour

variable {hD : (ofLinkDiagram D).IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}

/-- Edges that renamings carry to compared edges are compared. -/
theorem edge_eq_of_renamed {C C' : Type*} [Category C] [Category C'] (G : C ⥤ C')
    {A B A' B' : C} {P Q P' Q' : C'} {rA : A ⟶ A'} {rB : B ⟶ B'} [IsIso rB] {f : A ⟶ B}
    {f' : A' ⟶ B'} {eA : G.obj A ≅ P} {eB : G.obj B ≅ Q} {eA' : G.obj A' ≅ P'}
    {eB' : G.obj B' ≅ Q'} {ρA : P ⟶ P'} {ρB : Q ⟶ Q'} {d : P ⟶ Q} {d' : P' ⟶ Q'}
    (hA : ρA = eA.inv ≫ G.map rA ≫ eA'.hom) (hB : ρB = eB.inv ≫ G.map rB ≫ eB'.hom)
    (hf : rA ≫ f' = f ≫ rB) (hd : ρA ≫ d' = d ≫ ρB)
    (h' : G.map f' ≫ eB'.hom = eA'.hom ≫ d') : G.map f ≫ eB.hom = eA.hom ≫ d := by
  rw [hA, hB, Category.assoc, Category.assoc, ← h', ← G.map_comp_assoc, hf,
    G.map_comp_assoc, ← Category.assoc, ← Category.assoc d, cancel_mono] at hd
  rw [← Iso.hom_inv_id_assoc eA (G.map f), hd, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Units before and inside a conjugate. -/
theorem smul_conj_eq {C : Type*} [Category C] [Preadditive C] [Linear R C] {X X' Y Y' : C}
    (f : X' ⟶ X) (z : X ⟶ Y) (g : Y ⟶ Y') (s u t : Rˣ) :
    (s : R) • ((u : R) • (f ≫ z ≫ g)) = ((s * u * t⁻¹ : Rˣ) : R) • (f ≫ ((t : R) • z) ≫ g) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    inv_mul_cancel_right]

/-- Between coloured isomorphisms at the two states the renaming cylinder is a unit times the
image of the formal one. -/
theorem exists_unit_relabel_iso (hω : (ω : R) ^ 2 = -1) (M : D.Relabelling E)
    {k : PointColouring D} {k' : PointColouring E}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour E (Finset.univ.filter fun c => E.isPositive c = false) k')
    (hkk : ∀ p, k' (M.point p) = k p) {B : Finset (Fin D.numCrossings)}
    {P Q P' Q'} (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hE (B.image M.crossing)) (stateColour k' (B.image M.crossing))
      P' Q')
    (e : (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω))
    (e' : (plainFunctor R ω).obj ⟨stateSmoothing hE (B.image M.crossing)⟩ ≅
      (⟨disorientedSmoothing E (B.image M.crossing), stateShift E (B.image M.crossing)⟩ :
        UndottedDisorientedCob R ω))
    (hhom : ∃ w : Rˣ, e.hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hP.isUndotted_hom)
    (hinv : ∃ w : Rˣ, e'.inv = (w : R) • UndottedDisorientedCob.ofSurface
      (X := ⟨disorientedSmoothing E (B.image M.crossing), stateShift E (B.image M.crossing)⟩)
      (Y := (plainFunctor R ω).obj ⟨stateSmoothing hE (B.image M.crossing)⟩) Q'
      hP'.isUndotted_inv) :
    ∃ u : Rˣ, disorientedRelabelEntry R ω M B (B.image M.crossing) =
      (u : R) • (e.inv ≫ (plainFunctor R ω).map (relabelEntry R hD hE M B (B.image M.crossing)) ≫
        e'.hom) := by
  have hjoin : ∀ z z', alongMap M.point z z' ↔
      ∃ e P Q, z = .inl P ∧ z' = .inr Q ∧ some e = some P ∧ some (M.point e) = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨x, x, _, hz, hz', rfl, rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨P, hz, hz'.trans (congrArg Sum.inr
        ((Option.some.inj hQ).symm.trans (congrArg M.point (Option.some.inj hP))))⟩⟩
  have hL : Canon.BarNatan.Cobordism.spanned (S := stateSmoothing hD B)
      (T := stateSmoothing hE (B.image M.crossing))
      (fun C C' => ∃ p q, q = M.point p ∧
        Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD B p = C ∧
        Canon.UnorientedVirtualTangleDiagram.closedCircleOf hE (B.image M.crossing) q = C')
      (fun _ => 0) = Canon.LinkHomology.linkSurface B (B.image M.crossing) fun p q => q = M.point p := by
    refine congrArg (Canon.BarNatan.Cobordism.spanned _) (funext fun x => ?_)
    rcases x with x | x | x
    · rfl
    · show 0 = (Finset.filter (fun q => Canon.UnorientedVirtualTangleDiagram.closedCircleOf hE
        (B.image M.crossing) q = x) (∅ : Finset (MarkedPoint E.toUnorientedDiagram))).card
      exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.mem_filter.1 hq).1)).symm
    · rfl
  obtain ⟨u, hu⟩ := exists_unit_ofSurface_eq_map hω hP hP' e e' hhom hinv
    (Y := stateSurface (isSeamPairing_crossingMate M.crossing B (B.image M.crossing))
      (alongMap M.point))
    (isUndotted_ofLinks _ _) (spans_stateSurface _)
    ((isCarried_relabel M).isColouredBy_stateSurface hk hk' (fun e P Q hP hQ => by
      obtain rfl := Option.some.inj hP
      obtain rfl := Option.some.inj hQ
      exact hkk e) hjoin B _) (fun p q => q = M.point p)
    ((isCarried_relabel M).isLabelledBy_iff hjoin fun P Q =>
      ⟨fun h => ⟨P, rfl, congrArg some h.symm⟩, fun ⟨e, hP, hQ⟩ =>
        (Option.some.inj hQ).symm.trans (congrArg M.point (Option.some.inj hP))⟩)
    ((eulerChar_stateSurface_relabel M B).trans
      ((congrArg Canon.BarNatan.Cobordism.degree hL).trans (Canon.LinkHomology.MovieStep.degree_relabelSurface M B)).symm)
  obtain ⟨s, hs⟩ : IsUnit (((Canon.LinkHomology.MovieStep.relabelSign M.crossing B : ℤ) : R)) :=
    (IsUnit.pow _ (isUnit_one.neg : IsUnit (-1 : ℤ))).map (Int.castRingHom R)
  obtain ⟨t, ht⟩ : IsUnit ((-1) ^ Canon.LinkHomology.inversionsOn M.crossing B : R) :=
    isUnit_one.neg.pow _
  refine ⟨s * u * t⁻¹, ?_⟩
  refine ((if_pos rfl).trans (congrArg₂ (· • ·) hs.symm hu)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => ((s * u * t⁻¹ : Rˣ) : R) • (e.inv ≫ z ≫ e'.hom))
    ((congrArg (plainFunctor R ω).map ((Canon.LinkHomology.MovieStep.relabelEntry_image R hD hE M
      B).trans (congrArg (· • _) ht.symm))).trans ((plainFunctor R ω).map_smul _ _))).symm
  exact smul_conj_eq _ _ _ s u t

/-- A renaming of states followed by the one back is the identity. -/
theorem formalRelabel_comp_inverse (M : D.Relabelling E) (B : Finset (Fin D.numCrossings)) :
    relabelEntry R hD hE M B (B.image M.crossing) ≫
      relabelEntry R hE hD M.inverse (B.image M.crossing) B = 𝟙 _ := by
  refine (Canon.LinkHomology.relabelEntry_comp_relabelEntry R hD hE hD
    (P := Canon.LinkHomology.identityRelabelling D) (M := M) (N := M.inverse)
    (fun c => (M.crossing.symm_apply_apply c).symm) (fun c => (M.circle.symm_apply_apply c).symm)
    B B).trans ?_
  obtain ⟨φ, hφ⟩ := Canon.LinkHomology.exists_isFormalStepMap_relabel R hD hD
    (Canon.LinkHomology.identityRelabelling D)
  let A : (ofLinkDiagram D).Layer (stateHeight D B) := ⟨B, rfl⟩
  refine (hφ _ A A).symm.trans ?_
  rw [Canon.LinkHomology.eq_id_of_isFormalStepMap_relabel (k := R)
    (Canon.LinkHomology.identityRelabelling D) rfl rfl hφ]
  exact Mat_.id_apply_self (((ofLinkDiagram D).bracket R hD).X (stateHeight D B)) A

/-- Of two isomorphisms that differ by a unit, the second is a unit times what the first is. -/
theorem exists_scaled_iso {C : Type*} [Category C] [Preadditive C] [Linear R C] {X Y : C}
    (e : X ≅ Y) (w : Rˣ) :
    ∃ e' : X ≅ Y, e'.hom = (w : R) • e.hom ∧ e'.inv = ((w⁻¹ : Rˣ) : R) • e.inv :=
  ⟨{hom := (w : R) • e.hom
    inv := ((w⁻¹ : Rˣ) : R) • e.inv
    hom_inv_id := by simp [smul_smul]
    inv_hom_id := by simp [smul_smul]}, rfl, rfl⟩

/-- **A coloured comparison comes back along a relabelling**, with the colours read along it. -/
theorem exists_formalComparison_of_relabelling (hω : (ω : R) ^ 2 = -1) (M : D.Relabelling E)
    {k' : PointColouring E}
    (hk' : IsCanonicalColour E (Finset.univ.filter fun c => E.isPositive c = false) k')
    (κ' : FormalComparison (plainFunctor R ω) hE) (hκ' : ∀ C, κ'.IsColouredAt k' C)
    (hD : (ofLinkDiagram D).IsPlanar) :
    ∃ κ : FormalComparison (plainFunctor R ω) hD,
      (∀ B, κ.IsColouredAt (fun p => k' (M.point p)) B) ∧
        ∀ B, disorientedRelabelEntry R ω M B (B.image M.crossing) =
          κ.entry κ' (relabelEntry R hD hE M B (B.image M.crossing)) := by
  have hk := isCanonicalColour_comp_point M hk'
  choose P Q hPQ hcyl u hu hu' using fun B => exists_isColouredIso_state (ω := ω) hD hk hω
    (subset_refl (dottedNeckRelations R ω)) B
  have key : ∀ B, ∃ e : (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω),
      (∃ w : Rˣ, e.hom = (w : R) • UndottedDisorientedCob.ofSurface (P B)
        (hPQ B).isUndotted_hom) ∧
      (∃ w : Rˣ, e.inv = (w : R) • UndottedDisorientedCob.ofSurface (Q B)
        (hPQ B).isUndotted_inv) ∧
      disorientedRelabelEntry R ω M B (B.image M.crossing) = e.inv ≫
        (plainFunctor R ω).map (relabelEntry R hD hE M B (B.image M.crossing)) ≫
          (κ'.iso (B.image M.crossing)).hom := by
    intro B
    have h₁ : UndottedDisorientedCob.ofSurface
        (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) (P B) (hPQ B).isUndotted_hom ≫
          UndottedDisorientedCob.ofSurface (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
            (Q B) (hPQ B).isUndotted_inv = (u B : R) • 𝟙 _ := Subtype.ext (hu B)
    have h₂ : UndottedDisorientedCob.ofSurface
        (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩) (Q B) (hPQ B).isUndotted_inv ≫
          UndottedDisorientedCob.ofSurface (Y := ⟨disorientedSmoothing D B, stateShift D B⟩)
            (P B) (hPQ B).isUndotted_hom = (u B : R) • 𝟙 _ := Subtype.ext (hu' B)
    let e₀ : (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
        (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω) :=
      { hom := UndottedDisorientedCob.ofSurface (P B) (hPQ B).isUndotted_hom
        inv := ((u B)⁻¹ : Rˣ).val • UndottedDisorientedCob.ofSurface (Q B) (hPQ B).isUndotted_inv
        hom_inv_id := by rw [Linear.comp_smul, h₁, smul_smul, Units.inv_mul, one_smul]
        inv_hom_id := by rw [Linear.smul_comp, h₂, smul_smul, Units.inv_mul, one_smul] }
    obtain ⟨P', Q', hP', -, hinv⟩ := hκ' (B.image M.crossing)
    obtain ⟨v, hv⟩ := exists_unit_relabel_iso hω M hk hk' (fun _ => rfl) (hPQ B) hP' e₀
      (κ'.iso (B.image M.crossing)) ⟨1, by simp [e₀]⟩ hinv
    obtain ⟨e, hh, hi⟩ := exists_scaled_iso e₀ v⁻¹
    exact ⟨e, ⟨v⁻¹, hh⟩, ⟨v * (u B)⁻¹, by rw [hi, inv_inv, Units.val_mul, ← smul_smul]⟩,
      by rw [hi, inv_inv, Linear.smul_comp, hv]⟩
  choose e hhom hinv hrel using key
  have hmem : ∀ B, (e B).hom ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _ ∧
      (e B).inv ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _ := fun B => by
    obtain ⟨⟨w, hw⟩, v, hv⟩ := And.intro (hhom B) (hinv B)
    exact ⟨hw ▸ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, (hPQ B).isUndotted_hom, (hPQ B).eulerChar_hom, rfl⟩),
      hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, (hPQ B).isUndotted_inv, (hPQ B).eulerChar_inv, rfl⟩)⟩
  have hedge : ∀ B C : Finset (Fin D.numCrossings), (plainFunctor R ω).map
      (Canon.UnorientedVirtualTangleDiagram.edgeMatrix R hD B C) ≫ (e C).hom =
        (e B).hom ≫ edgeMap ω D B C := by
    intro B C
    have hf : Canon.UnorientedVirtualTangleDiagram.edgeMatrix R hD B C ≫
        relabelEntry R hD hE M C (C.image M.crossing) =
      relabelEntry R hD hE M B (B.image M.crossing) ≫
        Canon.UnorientedVirtualTangleDiagram.edgeMatrix R hE (B.image M.crossing)
          (C.image M.crossing) :=
      (Canon.LinkHomology.relabelEntry_comp_edgeEntry R hD hE M B C).symm
    have hinvC : relabelEntry R hE hD M.inverse (C.image M.crossing) C ≫
        relabelEntry R hD hE M C (C.image M.crossing) = 𝟙 _ := by
      have h := formalRelabel_comp_inverse (R := R) (hD := hE) (hE := hD) M.inverse
        (C.image M.crossing)
      rwa [show (C.image M.crossing).image M.inverse.crossing = C by
        simp [Finset.image_image, Function.comp_def], M.inverse_inverse] at h
    have : IsIso (relabelEntry R hD hE M C (C.image M.crossing)) :=
      ⟨_, formalRelabel_comp_inverse M C, hinvC⟩
    exact edge_eq_of_renamed (plainFunctor R ω) (hrel B) (hrel C) hf.symm
      (disorientedRelabelEntry_comp_edgeMap (R := R) (ω := ω) M rfl rfl)
      (κ'.map_edge _ _)
  exact ⟨⟨e, hedge, fun B => (hmem B).1, fun B => (hmem B).2⟩,
    fun B => ⟨P B, Q B, hPQ B, hhom B, hinv B⟩, hrel⟩

/-- **A coloured comparison goes forth along a relabelling.** -/
theorem exists_formalComparison_to_relabelling (hω : (ω : R) ^ 2 = -1) (M : D.Relabelling E)
    {k : PointColouring D}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (κ : FormalComparison (plainFunctor R ω) hD) (hκ : ∀ B, κ.IsColouredAt k B)
    (hE : (ofLinkDiagram E).IsPlanar) :
    ∃ κ' : FormalComparison (plainFunctor R ω) hE,
      (∀ C, κ'.IsColouredAt (fun p => k (M.inverse.point p)) C) ∧
        ∀ B, disorientedRelabelEntry R ω M B (B.image M.crossing) =
          κ.entry κ' (relabelEntry R hD hE M B (B.image M.crossing)) := by
  obtain ⟨κ', hκ', hrel⟩ := exists_formalComparison_of_relabelling hω M.inverse hk κ hκ hE
  refine ⟨κ', hκ', fun B => ?_⟩
  have hB : (B.image M.crossing).image M.inverse.crossing = B := by
    simp [Finset.image_image, Function.comp_def]
  have h := hrel (B.image M.crossing)
  rw [hB] at h
  have hforth := relabelEntry_comp_inverse (R := R) (ω := ω) M.inverse (B.image M.crossing)
  rw [hB, M.inverse_inverse, h] at hforth
  have hid : κ.entry κ' (relabelEntry R hD hE M B (B.image M.crossing)) ≫
      κ'.entry κ (relabelEntry R hE hD M.inverse (B.image M.crossing) B) = 𝟙 _ := by
    rw [← FormalComparison.entry_comp, formalRelabel_comp_inverse, FormalComparison.entry_id]
  exact ((congrArg (· ≫ _) hid).trans (Category.id_comp _)).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hforth).trans (Category.comp_id _)))

end Export

end
