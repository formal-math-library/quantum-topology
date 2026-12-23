/-
The composites of the cyclic closed third move are torsion free over the Gaussian integers.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMinimal
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveRelations
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours

/-!
# Composites of the cyclic closed third move that no scalar kills

The composite from the state before the small circle through the slide at the straight state to the
last state of the second side, closed by two saddles to the states with the small circle, is a
connected surface that can be coloured and has degree minus six, and there are six circles.  So over
the Gaussian integers at `ω = i` no scalar but zero kills it, and as all the composites of a slide
with a saddle into which it decomposes divide it, none kills those either.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.eq_zero_of_smul_long`: the long composite;
* `eq_zero_of_smul_saddle_straight`, `eq_zero_of_smul_homP_isoU`, `eq_zero_of_smul_homP_isoV`,
  `eq_zero_of_smul_homU`, `eq_zero_of_smul_homC`, `eq_zero_of_smul_homS`: its divisors.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels DisorientedSurface

set_option synthInstance.maxSize 32768

/-- Colours of the darts of the first diagram: opposite at two neighbouring darts of a crossing
that both come in or both go out. -/
def colour₀ : frame₀.toCode.1.Dart ⊕ Fin frame₀.toCode.1.loops → Bool :=
  Sum.elim (fun d => (924 : ℕ).testBit (dartNo d).val) fun _ => true

/-- Colours of the darts of the second diagram that agree along the nested arcs. -/
def colour₁ : frame₁.toCode.1.Dart ⊕ Fin frame₁.toCode.1.loops → Bool :=
  Sum.elim (fun d => (3171 : ℕ).testBit (dartNo d).val) fun _ => true

/-- The colours of the ends at a state of the first side. -/
abbrev ends₀ (a : frame₀.toCode.1.State) :=
  endColour frame₀.toCode.1 frame₀.toCode.2 a colour₀

/-- The colours of the ends at a state of the second side. -/
abbrev ends₁ (a : frame₁.toCode.1.State) :=
  endColour frame₁.toCode.1 frame₁.toCode.2 a colour₁

/-- The saddle from the state with the circle down is coloured. -/
theorem isColouredBy_circ_low :
    (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ low₀).IsColouredBy (ends₀ circ₀)
      (ends₀ low₀) :=
  isColouredBy_stateSurface _ colour₀ colour₀ (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- The saddle onto the straight state is coloured. -/
theorem isColouredBy_low_straight :
    (frame₀.toCode.1.saddleSurface frame₀.toCode.2 low₀ straight₀).IsColouredBy (ends₀ low₀)
      (ends₀ straight₀) :=
  isColouredBy_stateSurface _ colour₀ colour₀ (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- The slide at the straight state is coloured. -/
theorem isColouredBy_slideS : slideS.IsColouredBy (ends₀ straight₀) (ends₁ straight₁) :=
  isColouredBy_stateSurface _ colour₀ colour₁ (by decide +kernel)
    (by
      rintro _ _ ⟨u, v, rfl, rfl, e⟩
      exact (by decide +kernel : ∀ u v, sameArc₀₁ u v = true →
        colour₀ (inl u) = colour₁ (inl v)) u v e)
    (by decide +kernel)

/-- The saddle out of the straight state after the slide is coloured. -/
theorem isColouredBy_straight_high :
    (frame₁.toCode.1.saddleSurface frame₁.toCode.2 straight₁ high₁).IsColouredBy (ends₁ straight₁)
      (ends₁ high₁) :=
  isColouredBy_stateSurface _ colour₁ colour₁ (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- The saddle into the last state after the slide is coloured. -/
theorem isColouredBy_high_isoT :
    (frame₁.toCode.1.saddleSurface frame₁.toCode.2 high₁ isoT₁).IsColouredBy (ends₁ high₁)
      (ends₁ isoT₁) :=
  isColouredBy_stateSurface _ colour₁ colour₁ (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- The saddles back to the state with the circle after the slide are coloured. -/
theorem isColouredBy_isoT_circ :
    (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoT₁ circ₁).IsColouredBy (ends₁ isoT₁)
      (ends₁ circ₁) :=
  isColouredBy_stateSurface _ colour₁ colour₁ (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- Steps from every point of the slide at the straight state towards the first one: along an edge,
an oriented arc, a seam or an arc through the ends, or to the other side of a mark. -/
def slideSStep (p : TwoPoint frame₀.toCode.1 frame₁.toCode.1) :
    TwoPoint frame₀.toCode.1 frame₁.toCode.1 :=
  if (![0, 3, 1, 5, 1, 5, 1, 3, 1, 2, 1, 1, 1, 4, 5, 5, 1, 3, 1, 5, 1, 1, 4, 2] :
      Fin 24 → Fin 6) (pointNo p) = 5 then
    pointFlip frame₀.toCode.2 frame₁.toCode.2 straight₀ straight₁ p
  else routeStep (seams₀₁ slideSMate straight₀ straight₁) sameArc₀₁
    ![0, 3, 1, 0, 1, 0, 1, 3, 1, 2, 1, 1, 1, 4, 0, 0, 1, 3, 1, 0, 1, 1, 4, 2] p

/-- The slide at the straight state is connected. -/
theorem subsingleton_component_slideS : Subsingleton slideS.Component :=
  subsingleton_component_stateSurface isSeamPairing_slideS slideSStep
    (inl (inl ((crossingNo₀ 0), 0))) 6
    (fun p => by
      unfold slideSStep
      split_ifs
      · exact .inl rfl
      · exact .inr (routeStep_spec _ p))
    (by decide +kernel)

/-- The state with the small circle after the slide has no source. -/
instance : IsEmpty (S₁ circ₁).Source :=
  ⟨fun c => (by decide +kernel :
    ∀ c, ¬ frame₁.toCode.1.IsDisorientedAt frame₁.toCode.2 circ₁ c) c.1 c.2⟩

/-- The state with the small circle after the slide has no sink. -/
instance : IsEmpty (S₁ circ₁).Sink :=
  ⟨fun c => (by decide +kernel :
    ∀ c, ¬ frame₁.toCode.1.IsDisorientedAt frame₁.toCode.2 circ₁ c) c.1 c.2⟩

/-- The state with the small circle has no source. -/
instance : IsEmpty (S₀ circ₀).Source :=
  ⟨fun c => (by decide +kernel :
    ∀ c, ¬ frame₀.toCode.1.IsDisorientedAt frame₀.toCode.2 circ₀ c) c.1 c.2⟩

/-- The state with the small circle has no sink. -/
instance : IsEmpty (S₀ circ₀).Sink :=
  ⟨fun c => (by decide +kernel :
    ∀ c, ¬ frame₀.toCode.1.IsDisorientedAt frame₀.toCode.2 circ₀ c) c.1 c.2⟩

/-- The finitely many circles of the state with the small circle. -/
instance : Finite (S₀ circ₀).Circle :=
  inferInstanceAs (Finite (frame₀.toCode.1.UnmarkedCircle frame₀.toCode.2 circ₀))

/-- The finitely many circles of the state with the small circle after the slide. -/
instance : Finite (S₁ circ₁).Circle :=
  inferInstanceAs (Finite (frame₁.toCode.1.UnmarkedCircle frame₁.toCode.2 circ₁))

/-- **No scalar but zero kills the long composite.** -/
theorem eq_zero_of_smul_long {c : GaussianInt}
    (h : c • ((sad₀ low₀ straight₀ : stateObject GaussianInt gaussianI frame₀ low₀ ⟶ _) ≫ homS ≫
      sad₁ straight₁ high₁ ≫ sad₁ high₁ isoT₁) = 0) : c = 0 := by
  let A := frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ low₀
  let B := frame₀.toCode.1.saddleSurface frame₀.toCode.2 low₀ straight₀
  let E := frame₁.toCode.1.saddleSurface frame₁.toCode.2 straight₁ high₁
  let F := frame₁.toCode.1.saddleSurface frame₁.toCode.2 high₁ isoT₁
  let G := frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoT₁ circ₁
  have hup : ∀ {D : PD} (y : D.Dart ⊕ Fin D.loops), ∃ x, ∃ z,
      (inl x : TwoPoint D D) = inl z ∧ (inr y : TwoPoint D D) = inr z := fun y => ⟨y, y, rfl, rfl⟩
  have hE : Function.Surjective E.lowerComp := surjective_lowerComp_stateSurface _ hup
  have hF : Function.Surjective F.lowerComp := surjective_lowerComp_stateSurface _ hup
  have hG : Function.Surjective G.lowerComp := surjective_lowerComp_stateSurface _ hup
  have hB : Function.Surjective B.upperComp :=
    surjective_upperComp_stateSurface _ fun x => ⟨x, x, rfl, rfl⟩
  have hA : Function.Surjective A.upperComp :=
    surjective_upperComp_stateSurface _ fun x => ⟨x, x, rfl, rfl⟩
  have := subsingleton_component_slideS
  have : Nonempty slideS.Component :=
    ⟨pointComponent isSeamPairing_slideS (inl (inl (crossingNo₀ 0, 0)))⟩
  have := slideS.subsingleton_component_comp_right E hE
  have := slideS.nonempty_component_comp E
  have := (slideS.comp E).subsingleton_component_comp_right F hF
  have := (slideS.comp E).nonempty_component_comp F
  have := ((slideS.comp E).comp F).subsingleton_component_comp_right G hG
  have := ((slideS.comp E).comp F).nonempty_component_comp G
  let M := ((slideS.comp E).comp F).comp G
  have := B.subsingleton_component_comp_left M hB
  have := B.nonempty_component_comp' M
  have := A.subsingleton_component_comp_left (B.comp M) hA
  have := A.nonempty_component_comp' (B.comp M)
  have hS : slideS.degree = 0 := by
    rw [DisorientedSurface.degree, eulerChar_slideS,
      finsum_eq_zero_of_forall_eq_zero (fun r => by rfl), mul_zero, sub_zero]
  have hdeg : (A.comp (B.comp M)).degree = -6 := by
    have e : ∀ {U V W : DisorientedSmoothing} (f : DisorientedSurface U V)
        (g : DisorientedSurface V W), (f.comp g).degree = f.degree + g.degree := fun f g =>
      Discs.degree_comp (DisorientedCobordism.mk f) (DisorientedCobordism.mk g)
    simp only [M, e, hS, A, B, E, F, G, degree_saddleSurface, Nat.card_eq_fintype_card]
    rw [show Fintype.card {k // circ₀ k ≠ low₀ k} = 1 by decide +kernel,
      show Fintype.card {k // low₀ k ≠ straight₀ k} = 1 by decide +kernel,
      show Fintype.card {k // straight₁ k ≠ high₁ k} = 1 by decide +kernel,
      show Fintype.card {k // high₁ k ≠ isoT₁ k} = 1 by decide +kernel,
      show Fintype.card {k // isoT₁ k ≠ circ₁ k} = 2 by decide +kernel]
    norm_num
  refine DisCob.eq_zero_of_smul_ofSurface_coloured (A.comp (B.comp M)) ?_
    (isColouredBy_circ_low.comp (isColouredBy_low_straight.comp
      (((isColouredBy_slideS.comp isColouredBy_straight_high).comp isColouredBy_high_isoT).comp
        isColouredBy_isoT_circ))) ?_
  · rw [hdeg,
      show Nat.card (S₀ circ₀).Circle = 3 from
        (Nat.card_eq_fintype_card (α := frame₀.toCode.1.UnmarkedCircle frame₀.toCode.2 circ₀)).trans
        (by decide +kernel :
          Fintype.card (frame₀.toCode.1.UnmarkedCircle frame₀.toCode.2 circ₀) = 3),
      show Nat.card (S₁ circ₁).Circle = 3 from
        (Nat.card_eq_fintype_card (α := frame₁.toCode.1.UnmarkedCircle frame₁.toCode.2 circ₁)).trans
        (by decide +kernel :
          Fintype.card (frame₁.toCode.1.UnmarkedCircle frame₁.toCode.2 circ₁) = 3)]
    norm_num
  · have k : ∀ {U V W : DisorientedSmoothing} (f : DisorientedSurface U V)
        (g : DisorientedSurface V W), (DisCob.ofSurface (f.comp g) :
          (DisCob.of U : DisCob GaussianInt gaussianI) ⟶ DisCob.of W) =
        DisCob.ofSurface f ≫ DisCob.ofSurface g := fun f g =>
      (SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' (Y := f.comp g))).symm
    have e := congrArg (fun x => sad₀ circ₀ low₀ ≫ x ≫ sad₁ isoT₁ circ₁) h
    simp only [Linear.smul_comp, Linear.comp_smul, Limits.zero_comp, Limits.comp_zero,
      Category.assoc] at e
    rw [k A, k B, k _ G, k _ F, k slideS E]
    simp only [Category.assoc]
    exact e

/-- Two edges of a square of the second cube compose to the diagonal surface. -/
theorem sad₁_comp {R : Type} [CommRing R] {ω : Rˣ} (s : frame₁.toCode.1.State)
    (c d : frame₁.toCode.1.Crossing) (hcd : c ≠ d) {t u : frame₁.toCode.1.State}
    (ht : Function.update s c true = t) (hu : Function.update t d true = u) :
    (sad₁ s t : stateObject R ω frame₁ s ⟶ _) ≫ sad₁ t u = sad₁ s u := by
  subst ht hu
  exact frame₁.toCode.1.ofSurface_saddle_comp _ R ω s c d hcd

/-- The square after the slide from the state with the circle to the last state. -/
theorem square_circ_isoT {R : Type} [CommRing R] {ω : Rˣ} :
    (sad₁ circ₁ high₁ : stateObject R ω frame₁ circ₁ ⟶ _) ≫ sad₁ high₁ isoT₁ =
      sad₁ circ₁ isoU₁ ≫ sad₁ isoU₁ isoT₁ :=
  (sad₁_comp circ₁ (crossingNo₁ 0) (crossingNo₁ 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
    (sad₁_comp circ₁ (crossingNo₁ 2) (crossingNo₁ 0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).symm

/-- The square after the slide through the first isotopy states to the last state. -/
theorem square_iso_isoT {R : Type} [CommRing R] {ω : Rˣ} :
    (sad₁ iso₁ isoU₁ : stateObject R ω frame₁ iso₁ ⟶ _) ≫ sad₁ isoU₁ isoT₁ =
      sad₁ iso₁ isoV₁ ≫ sad₁ isoV₁ isoT₁ :=
  (sad₁_comp iso₁ (crossingNo₁ 1) (crossingNo₁ 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
    (sad₁_comp iso₁ (crossingNo₁ 0) (crossingNo₁ 1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).symm

variable {c : GaussianInt}

/-- No scalar but zero kills the slide at the straight state and the saddle after it. -/
theorem eq_zero_of_smul_homS
    (h : c • ((homS : stateObject GaussianInt gaussianI frame₀ straight₀ ⟶ _) ≫
      sad₁ straight₁ high₁) = 0) : c = 0 := by
  refine eq_zero_of_smul_long ?_
  rw [← Category.assoc homS, ← Linear.comp_smul, ← Linear.smul_comp, h, Limits.zero_comp,
    Limits.comp_zero]

/-- No scalar but zero kills the slide onto the circle and the saddle after it. -/
theorem eq_zero_of_smul_homC
    (h : c • ((homC : stateObject GaussianInt gaussianI frame₀ straight₀ ⟶ _) ≫
      sad₁ circ₁ isoU₁) = 0) : c = 0 := by
  refine eq_zero_of_smul_long ?_
  rw [← Category.assoc homS, ← square_SH, Category.assoc, square_circ_isoT,
    ← Category.assoc homC, ← Linear.comp_smul, ← Linear.smul_comp, h, Limits.zero_comp,
    Limits.comp_zero]

/-- No scalar but zero kills the first slide and the saddle on the straight side. -/
theorem eq_zero_of_smul_homP_isoU
    (h : c • ((homP : stateObject GaussianInt gaussianI frame₀ iso₀ ⟶ _) ≫
      sad₁ iso₁ isoU₁) = 0) : c = 0 := by
  refine eq_zero_of_smul_long ?_
  rw [← Category.assoc homS, ← square_SH, Category.assoc, square_circ_isoT,
    ← Category.assoc homC, ← square_SV, ← Category.assoc, ← Category.assoc, square_low_isoV,
    Category.assoc (sad₀ low₀ iso₀), square_PV, Category.assoc, ← Linear.comp_smul,
    ← Linear.smul_comp, h, Limits.zero_comp, Limits.comp_zero]

/-- No scalar but zero kills the first slide and the saddle on the side of the circle. -/
theorem eq_zero_of_smul_homP_isoV
    (h : c • ((homP : stateObject GaussianInt gaussianI frame₀ iso₀ ⟶ _) ≫
      sad₁ iso₁ isoV₁) = 0) : c = 0 := by
  refine eq_zero_of_smul_long ?_
  rw [← Category.assoc homS, ← square_SH, Category.assoc, square_circ_isoT,
    ← Category.assoc homC, ← square_SV, ← Category.assoc, ← Category.assoc, square_low_isoV,
    Category.assoc (sad₀ low₀ iso₀), square_PV, Category.assoc, Category.assoc, square_iso_isoT,
    ← Category.assoc homP, ← Linear.comp_smul,
    ← Linear.smul_comp, h, Limits.zero_comp, Limits.comp_zero]

/-- No scalar but zero kills the slide next to the circle and the saddle after it. -/
theorem eq_zero_of_smul_homU (hω : (gaussianI : GaussianInt) ^ 2 = -1)
    (h : c • ((homU : stateObject GaussianInt gaussianI frame₀ isoU₀ ⟶ _) ≫
      sad₁ isoV₁ isoT₁) = 0) : c = 0 := by
  refine eq_zero_of_smul_long ?_
  rw [← Category.assoc homS, ← square_SH, Category.assoc, square_circ_isoT,
    ← Category.assoc homC, ← square_SV, ← Category.assoc, ← Category.assoc, square_low_isoV,
    Category.assoc (sad₀ low₀ iso₀), square_PV, Category.assoc, Category.assoc, square_iso_isoT,
    ← Category.assoc homP, square_PU hω, Preadditive.neg_comp, Category.assoc,
    Preadditive.comp_neg, smul_neg, ← Linear.comp_smul, ← Linear.comp_smul, h, Limits.comp_zero,
    Limits.comp_zero, neg_zero]

/-- No scalar but zero kills the saddle between the straight state and the state after the
circle. -/
theorem eq_zero_of_smul_saddle_straight (hω : (gaussianI : GaussianInt) ^ 2 = -1)
    (h : c • (sad₀ straight₀ high₀ :
      stateObject GaussianInt gaussianI frame₀ straight₀ ⟶ _) = 0) : c = 0 := by
  have hsq : (sad₀ straight₀ isoV₀ : stateObject GaussianInt gaussianI frame₀ straight₀ ⟶ _) ≫
      sad₀ isoV₀ isoT₀ = sad₀ straight₀ high₀ ≫ sad₀ high₀ isoT₀ :=
    (sad₀_comp straight₀ (crossingNo₀ 2) (crossingNo₀ 1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans
      (sad₀_comp straight₀ (crossingNo₀ 1) (crossingNo₀ 2) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).symm
  refine eq_zero_of_smul_long ?_
  rw [← Category.assoc homS, ← square_SH, Category.assoc, square_circ_isoT,
    ← Category.assoc homC, ← square_SV, Category.assoc, square_VT hω, Preadditive.comp_neg,
    ← Category.assoc (sad₀ straight₀ isoV₀), hsq, Preadditive.comp_neg, smul_neg,
    Category.assoc, ← Linear.comp_smul, ← Linear.smul_comp, h, Limits.zero_comp,
    Limits.comp_zero, neg_zero]

end ClarkMorrisonWalker.CyclicClosure

end
