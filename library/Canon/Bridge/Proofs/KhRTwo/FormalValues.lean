/-
Formal maps of relabellings, births and deaths on labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.PlanarCodes
import Canon.Bridge.Proofs.KhRTwo.SurfaceValues
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip

/-!
# Formal maps on labelled states

A map of formal brackets acts on the labelled states of the codes with integral coefficients.  These
maps are composed as formal maps and commute with the differentials, and those of relabellings,
births and deaths are the usual ones.

## Main results

* `KhRTwo.formalChains_comp`: composites.
* `KhRTwo.khovanovDifferential_comp_formalChains`: chain maps.
* `KhRTwo.formalChains_relabel`, `KhRTwo.formalChains_birth`, `KhRTwo.formalChains_death`: the maps
  of relabellings, births and deaths.
-/

noncomputable section

open Function
open Canon.LinkHomology
open Canon (LinkDiagram VirtualTangleDiagram)
open TopologicalFour.BallSurfaces (exists_layerChains_eq formalChains_layerChains layerChains
  khovanovDifferential_layerChains labelMap labelMap_comp)
open scoped CategoryTheory

namespace KhRTwo

section Chains

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
  {E : ∀ B B', StateHom ℤ hD hD' B B'}

/-- The coefficients of a formal map with given entries, which keep the number of crossings with
their second smoothing. -/
theorem familyCoeff_chainFamily (hneg : D'.numNegative = D.numNegative)
    (h : ∀ r B B', chainEntry ℤ hD hD' φ r B B' = E (layerState B) (layerState B'))
    (h0 : ∀ B B', B'.card ≠ B.card → E B B' = 0) (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D'.toUnorientedDiagram) :
    familyCoeff (chainFamily φ) g g' = entryValue (E g.state g'.state) g.label g'.label := by
  have key : ∀ r r' (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
      (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r'),
      chainFamily φ r r' B B' = E (layerState B) (layerState B') := by
    rintro r r' ⟨B, hB⟩ ⟨B', hB'⟩
    by_cases hr : r = r'
    · subst hr
      refine Eq.trans ?_ (h r ⟨B, hB⟩ ⟨B', hB'⟩)
      simp only [chainFamily, dif_pos, CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
      rfl
    · rw [chainFamily, dif_neg hr]
      refine (h0 B B' fun hc => hr ?_).symm
      rw [← hB, ← hB']
      exact congrArg₂ (fun m n : ℕ => (m : ℤ) - n) hc.symm hneg.symm
  refine (congrArg (fun e => _ * entryValue e g.label g'.label)
    (key _ _ ⟨g.state, rfl⟩ ⟨g'.state, rfl⟩)).trans ?_
  by_cases hc : g'.state.card = g.state.card
  · rw [hc, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  · show _ * entryValue (E g.state g'.state) _ _ = _
    rw [h0 _ _ hc, entryValue_zero, mul_zero]

/-- Every labelled state is a labelling in its height. -/
theorem exists_layerChains_single (g : KhovanovGenerator D.toUnorientedDiagram) :
    ∃ w, layerChains hD g.homologicalDegree w = (Pi.single g 1 : Chains ℤ D) :=
  exists_layerChains_eq fun g' hg' => Pi.single_eq_of_ne (fun e => hg' (by rw [e])) _

/-- **Maps of labelled states are composed as formal maps.** -/
theorem formalChains_comp {D'' : LinkDiagram}
    {hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar}
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')
    (ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD'') :
    formalChains ℤ (φ ≫ ψ) = formalChains ℤ ψ ∘ₗ formalChains ℤ φ := by
  classical
  refine LinearMap.pi_ext' fun g => LinearMap.ext_ring ?_
  obtain ⟨w, hw⟩ := exists_layerChains_single (hD := hD) g
  show formalChains ℤ (φ ≫ ψ) (Pi.single g 1) = formalChains ℤ ψ (formalChains ℤ φ (Pi.single g 1))
  rw [← hw, formalChains_layerChains, formalChains_layerChains, formalChains_layerChains]
  exact congrArg _ (LinearMap.congr_fun (labelMap_comp _ _) w)

/-- **Formal maps commute with the differentials** on labelled states. -/
theorem khovanovDifferential_comp_formalChains
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') :
    khovanovDifferential ℤ D' ∘ₗ formalChains ℤ φ =
      formalChains ℤ φ ∘ₗ khovanovDifferential ℤ D := by
  classical
  refine LinearMap.pi_ext' fun g => LinearMap.ext_ring ?_
  obtain ⟨w, hw⟩ := exists_layerChains_single (hD := hD) g
  show khovanovDifferential ℤ D' (formalChains ℤ φ (Pi.single g 1)) =
    formalChains ℤ φ (khovanovDifferential ℤ D (Pi.single g 1))
  rw [← hw, formalChains_layerChains, khovanovDifferential_layerChains (isPlanar_code hD') rfl,
    khovanovDifferential_layerChains (isPlanar_code hD) rfl, formalChains_layerChains]
  exact congrArg _ (LinearMap.congr_fun ((labelMap_comp _ _).symm.trans
    ((congrArg labelMap (φ.comm _ _)).trans (labelMap_comp _ _))) w)

end Chains

section Relabel

variable {D D' : LinkDiagram} (M : D.Relabelling D')

variable {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

/-- The entries of the formal map of a relabelling. -/
theorem entryValue_relabelEntry {B : Finset (Fin D.numCrossings)} (x : D.Circle B → KhovanovLabel)
    (y : D'.Circle (B.image M.crossing) → KhovanovLabel)
    [Decidable (∀ p, y (markedCircle (M.point p) (B.image M.crossing)) = x (markedCircle p B))] :
    entryValue (MovieStep.relabelEntry ℤ hD hD' M B (B.image M.crossing)) x y =
      (-1) ^ inversionsOn M.crossing B *
        if ∀ p, y (markedCircle (M.point p) (B.image M.crossing)) = x (markedCircle p B) then 1
        else 0 := by
  rw [MovieStep.relabelEntry, if_pos rfl, entryValue_smul]
  refine congrArg (_ * ·) (entryValue_pointSurface _ _ _ ?_
    ⟨fun h => ⟨?_, fun a ha => ?_, fun b hb => ?_⟩, fun h p => (h.1 p _ rfl).symm⟩)
  · rintro p _ p' _ rfl rfl
    exact (markedCircle_relabelling_eq_iff M hD hD' B _ _).symm
  · rintro p _ rfl
    exact (h p).symm
  · obtain ⟨p, rfl⟩ := markedCircle_surjective B a
    exact absurd rfl (ha p _ rfl)
  · obtain ⟨q, rfl⟩ := markedCircle_surjective _ b
    obtain ⟨p, rfl⟩ : ∃ p, M.point p = q :=
      (M.crossing.surjective.prodMap surjective_id).sumMap M.circle.surjective q
    exact absurd rfl (hb p _ rfl)

/-- **The formal map of a relabelling relabels the labelled states.** -/
theorem formalChains_relabel {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : MovieStep.IsFormalStepMap ℤ hD hD' (.relabel M) φ) :
    formalChains ℤ φ = relabelChains ℤ M := by
  classical
  refine LinearMap.ext fun v => funext fun g' => Finset.sum_congr rfl fun g _ => ?_
  show (familyCoeff (chainFamily φ) g g' : ℤ) * v g = (if _ then 1 else 0) *
    ((-1) ^ inversionsOn M.crossing g.state * v g)
  rw [← mul_assoc]
  refine congrArg (· * v g) ((familyCoeff_chainFamily (Finset.card_equiv M.crossing fun c => by
    simp [M.isPositive_eq]).symm hφ (fun B B' h => if_neg fun hB => h ?_) g g').trans ?_)
  · rw [hB, Finset.card_image_of_injective _ M.crossing.injective]
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  by_cases hB : B' = B.image M.crossing
  · subst hB
    refine (entryValue_relabelEntry M x y).trans ?_
    rw [mul_comm]
    by_cases h : ∀ p, y (markedCircle (M.point p) (B.image M.crossing)) = x (markedCircle p B)
    · rw [if_pos h, if_pos ⟨Finset.inter_empty _, Finset.inter_empty _, by simp, h⟩]
    · rw [if_neg h, if_neg fun h' => h h'.2.2.2]
  · rw [MovieStep.relabelEntry, if_neg hB, entryValue_zero, if_neg, zero_mul]
    simpa using fun h => absurd h hB

end Relabel

section Circle

variable {D : LinkDiagram} {B : Finset (Fin D.numCrossings)}

/-- The circles of a state are kept when a free circle is added. -/
theorem markedCircle_keptPoint_eq_iff {p q : MarkedPoint D.toUnorientedDiagram} :
    markedCircle (keptPoint D p) B = markedCircle (keptPoint D q) B ↔
      markedCircle p B = markedCircle q B := by
  rcases p with u | k
  · rcases q with v | j
    · exact (circleThrough_eq_iff (D := D.addCircle.toUnorientedDiagram) B).trans
        (circleThrough_eq_iff B).symm
    · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
  · rcases q with v | j
    · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
    · exact Sum.inr_injective.eq_iff.trans ((Fin.castSucc_injective _).eq_iff.trans
        Sum.inr_injective.eq_iff.symm)

/-- Every other circle comes from a kept point. -/
theorem exists_keptPoint (b : D.addCircle.Circle B) :
    b = .inr (Fin.last D.numFreeCircles) ∨ ∃ p, markedCircle (keptPoint D p) B = b := by
  obtain ⟨u | k, rfl⟩ := markedCircle_surjective (D := D.addCircle.toUnorientedDiagram) B b
  · exact .inr ⟨.inl u, rfl⟩
  · induction k using Fin.lastCases with
    | last => exact .inl rfl
    | cast k => exact .inr ⟨.inr k, rfl⟩

/-- The added circle has no kept point. -/
theorem markedCircle_keptPoint_ne (p : MarkedPoint D.toUnorientedDiagram) :
    markedCircle (keptPoint D p) B ≠ .inr (Fin.last D.numFreeCircles) := by
  rcases p with u | k
  exacts [Sum.inl_ne_inr, fun h => (Fin.castSucc_lt_last k).ne (Sum.inr_injective h)]

variable {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hE : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar}

/-- The entries of the formal map of a birth. -/
theorem entryValue_birthEntry (x : D.Circle B → KhovanovLabel)
    (y : D.addCircle.Circle B → KhovanovLabel)
    [Decidable (AgreeOffNewCircle D ⟨B, x⟩ ⟨B, y⟩)] :
    entryValue (MovieStep.birthEntry ℤ hD hE B B) x y = if AgreeOffNewCircle D ⟨B, x⟩ ⟨B, y⟩ then
      frobeniusUnit (y (.inr (Fin.last D.numFreeCircles))) else 0 := by
  classical
  have h1 : MovieStep.birthEntry ℤ hD hE B B =
      pointSurface ℤ hD hE B B fun p q => q = keptPoint D p := if_pos rfl
  refine (congrArg (fun e => entryValue e x y) h1).trans ((entryValue_pointSurface
    (P := AgreeOffNewCircle D ⟨B, x⟩ ⟨B, y⟩ ∧ y (.inr (Fin.last D.numFreeCircles)) = .one) _ _ _ ?_
      ⟨fun h => ⟨?_, fun a ha => ?_, fun b hb => ?_⟩, fun h => ⟨⟨rfl, fun p => ?_⟩, ?_⟩⟩).trans ?_)
  · rintro p _ p' _ rfl rfl
    exact markedCircle_keptPoint_eq_iff.symm
  · rintro p _ rfl
    exact (h.1.2 p).symm
  · obtain ⟨p, rfl⟩ := markedCircle_surjective B a
    exact absurd rfl (ha p _ rfl)
  · rcases exists_keptPoint b with rfl | ⟨p, rfl⟩
    exacts [h.2, absurd rfl (hb p _ rfl)]
  · exact (h.1 p _ rfl).symm
  · refine h.2.2 _ ?_
    rintro p _ rfl
    exact markedCircle_keptPoint_ne p
  · rw [ite_and]
    cases y (.inr (Fin.last D.numFreeCircles)) <;> rfl

/-- The entries of the formal map of a death. -/
theorem entryValue_deathEntry (x : D.Circle B → KhovanovLabel)
    (y : D.addCircle.Circle B → KhovanovLabel)
    [Decidable (AgreeOffNewCircle D ⟨B, x⟩ ⟨B, y⟩)] :
    entryValue (MovieStep.deathEntry ℤ hD hE B B) y x = if AgreeOffNewCircle D ⟨B, x⟩ ⟨B, y⟩ then
      frobeniusCounit (y (.inr (Fin.last D.numFreeCircles))) else 0 := by
  classical
  have h1 : MovieStep.deathEntry ℤ hD hE B B =
      pointSurface ℤ hE hD B B fun p q => p = keptPoint D q := if_pos rfl
  refine (congrArg (fun e => entryValue e y x) h1).trans ((entryValue_pointSurface
    (P := AgreeOffNewCircle D ⟨B, x⟩ ⟨B, y⟩ ∧ y (.inr (Fin.last D.numFreeCircles)) = .x) _ _ _ ?_
      ⟨fun h => ⟨?_, fun b hb => ?_, fun a ha => ?_⟩, fun h => ⟨⟨rfl, fun p => ?_⟩, ?_⟩⟩).trans ?_)
  · rintro _ p _ p' rfl rfl
    exact markedCircle_keptPoint_eq_iff
  · rintro _ p rfl
    exact h.1.2 p
  · rcases exists_keptPoint b with rfl | ⟨p, rfl⟩
    exacts [h.2, absurd rfl (hb _ p rfl)]
  · obtain ⟨p, rfl⟩ := markedCircle_surjective B a
    exact absurd rfl (ha _ p rfl)
  · exact h.1 _ p rfl
  · refine h.2.1 _ ?_
    rintro _ p rfl
    exact markedCircle_keptPoint_ne p
  · rw [ite_and]
    cases y (.inr (Fin.last D.numFreeCircles)) <;> rfl

/-- **The formal map of a birth labels the new circle `1`.** -/
theorem formalChains_birth {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D.addCircle).bracket ℤ hE}
    (hφ : MovieStep.IsFormalStepMap ℤ hD hE (.birth D) φ) :
    formalChains ℤ φ = birthChains ℤ D := by
  classical
  refine LinearMap.ext fun v => funext fun g' => Finset.sum_congr rfl fun g _ => ?_
  show (familyCoeff (chainFamily φ) g g' : ℤ) * v g = (if AgreeOffNewCircle D g g' then
    frobeniusUnit (g'.label (.inr (Fin.last D.numFreeCircles))) else 0) * v g
  refine congrArg (· * v g) ((familyCoeff_chainFamily (φ := φ) (E := fun B B' =>
    MovieStep.birthEntry ℤ hD hE B B') rfl hφ (fun B B' h => if_neg fun hB => h (congrArg _ hB))
      g g').trans ?_)
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  by_cases hB : B' = B
  · obtain rfl : B = B' := hB.symm
    exact entryValue_birthEntry x y
  · have h0 : MovieStep.birthEntry ℤ hD hE B B' = 0 := if_neg hB
    show entryValue (MovieStep.birthEntry ℤ hD hE B B') x y = _
    rw [h0, entryValue_zero, if_neg fun h => hB h.1]

/-- **The formal map of a death keeps the states that label the circle `x`.** -/
theorem formalChains_death {φ : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).bracket ℤ hE ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    (hφ : MovieStep.IsFormalStepMap ℤ hE hD (.death D) φ) :
    formalChains ℤ φ = deathChains ℤ D := by
  classical
  refine LinearMap.ext fun v => funext fun g => Finset.sum_congr rfl fun g' _ => ?_
  show (familyCoeff (chainFamily φ) g' g : ℤ) * v g' = (if AgreeOffNewCircle D g g' then
    frobeniusCounit (g'.label (.inr (Fin.last D.numFreeCircles))) else 0) * v g'
  refine congrArg (· * v g') ((familyCoeff_chainFamily (φ := φ) (E := fun B' B =>
    MovieStep.deathEntry ℤ hD hE B' B) rfl hφ (fun B' B h => if_neg fun hB => h (congrArg _ hB))
      g' g).trans ?_)
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  by_cases hB : B = B'
  · subst hB
    exact entryValue_deathEntry x y
  · have h0 : MovieStep.deathEntry ℤ hD hE B' B = 0 := if_neg hB
    show entryValue (MovieStep.deathEntry ℤ hD hE B' B) y x = _
    rw [h0, entryValue_zero, if_neg fun h => hB h.1.symm]

end Circle

end KhRTwo

end
