/-
Stages carried to one point by the translations of a chart.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStages
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.Manifold.ChartTranslation

/-!
# Moving a chain of stages to a point

A chain of moves which keep a set inside a chart becomes, when every stage is carried by the
translation of the chart which takes its basepoint to the centre, a chain of moves keeping this
centre: moves of circles and bends are carried to such moves by any diffeomorphism, and a family
keeping the set is corrected by the translations to one which fixes the centre.

## Main definitions

* `FloerAnalysis.MOV.Stage.moved`: a stage carried by a diffeomorphism.

## Main results

* `FloerAnalysis.MOV.Stage.AreJoinedBy.keepingPoint`: the chain at the centre.
-/

noncomputable section

open Set Function Metric Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV.Stage

variable {M : ClosedOrientedManifold 3} {A B : Stage M} {L : Set M.carrier}
  {F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The stage carried along by a diffeomorphism which preserves the orientation. -/
def moved (A : Stage M) (F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hF : IsOrientationPreserving M.orientation M.orientation F) : Stage M where
  diagram := A.diagram
  k_eq_one := A.k_eq_one
  side := F '' A.side
  isOpen_side := F.toHomeomorph.isOpenMap _ A.isOpen_side
  map := F ∘ A.map
  placed := image_empty F ▸ A.placed.map F hF

/-- A diffeomorphism which moves no point leaves a stage as it is. -/
theorem moved_eq_self (hF : IsOrientationPreserving M.orientation M.orientation F)
    (h : ∀ x, F x = x) : A.moved F hF = A := by
  have h' : (F : M.carrier → M.carrier) = id := funext h
  obtain ⟨D, hk, U, hU, e, he⟩ := A
  simp [moved, h']

/-- A stage is carried to the moved one by a diffeomorphism isotopic to the identity. -/
theorem isCarried_moved (hF : IsOrientationPreserving M.orientation M.orientation F)
    (h : _root_.Manifold.IsSmoothlyIsotopicRefl F) : IsCarried A (A.moved F hF) :=
  ⟨F, Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞, h,
    ⟨isOrientationPreservingOn_refl A.diagram, rfl, rfl, image_id _⟩, rfl, rfl⟩

/-- The moved stage is at the moved point. -/
theorem IsAtPoint.moved {p : M.carrier} (h : A.IsAtPoint p)
    (hF : IsOrientationPreserving M.orientation M.orientation F) :
    (A.moved F hF).IsAtPoint (F p) :=
  isAtPoint_of_carried (A := A) (B := A.moved F hF) (φ := id) (image_id _) rfl h

/-- Moves of circles are carried along. -/
theorem IsCircleStep.moved (h : IsCircleStep A B)
    (hF : IsOrientationPreserving M.orientation M.orientation F) :
    IsCircleStep (A.moved F hF) (B.moved F hF) := by
  obtain ⟨hs, e, he, hrest⟩ := h
  exact ⟨congrArg (F '' ·) hs, e, congrArg (F ∘ ·) he, hrest⟩

/-- Bends are carried along. -/
theorem IsBendStep.moved (h : IsBendStep A B)
    (hF : IsOrientationPreserving M.orientation M.orientation F) :
    IsBendStep (A.moved F hF) (B.moved F hF) := by
  obtain ⟨ψ, q, f, hψ, hq, hl, hu, hw, hreg, hst, hmap, hQw, hfix, a, b, ha, hb⟩ := h
  have hsrc : (F.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ).source = F '' ψ.source := by
    ext x
    rw [← Diffeomorph.coe_toHomeomorph, Homeomorph.image_eq_preimage_symm]
    simp
  have hdis : ∀ {C : Type} (γ : C → A.diagram.Surface), Disjoint ψ.source (range (A.map ∘ γ)) →
      Disjoint (F '' ψ.source) (range ((F ∘ A.map) ∘ γ)) := fun γ hγ => by
    rw [comp_assoc, range_comp F]
    exact (disjoint_image_iff F.injective).2 hγ
  refine ⟨F.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ, q, f,
    hψ.image F (image_empty _), ?_, fun i => hsrc ▸ hdis _ (hl i), fun i => hsrc ▸ hdis _ (hu i),
    hsrc ▸ hdis _ hw, hreg, hst, hmap, hQw, fun x hx => ?_,
    a, b, ?_, ?_⟩
  · show F (A.map q) = _
    rw [hq]
    rfl
  · obtain ⟨hxf, he⟩ := hfix x fun hxs => by
      have h : 71 ≤ ‖ψ (F.symm (F (A.map x)))‖ := hx (hsrc ▸ mem_image_of_mem F hxs)
      rwa [Diffeomorph.symm_apply_apply] at h
    exact ⟨hxf, congrArg F he⟩
  · show range ((F ∘ B.map) ∘ B.diagram.lower a) = _
    rw [comp_assoc, range_comp F, ha, image_image]
    rfl
  · show range ((F ∘ B.map) ∘ B.diagram.upper b) = _
    rw [comp_assoc, range_comp F, hb, image_image]
    rfl

variable {χ : EuclideanSpace ℝ (Fin 3) → M.carrier} {R : ℝ}
  {T : EuclideanSpace ℝ (Fin 3) → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The translations of a chart are isotopic to the identity. -/
theorem isSmoothlyIsotopicRefl_translation
    (hT : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
      fun p : EuclideanSpace ℝ (Fin 3) × M.carrier => T p.1 p.2)
    (h0 : ∀ x, T 0 x = x) (v : EuclideanSpace ℝ (Fin 3)) :
    _root_.Manifold.IsSmoothlyIsotopicRefl (T v) ∧
      IsOrientationPreserving M.orientation M.orientation (T v) := by
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × M.carrier => T (p.1 • v) p.2 :=
    hT.comp (((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have h0' : ∀ x, T ((0 : ℝ) • v) x = x := fun x => by rw [zero_smul, h0]
  refine ⟨.of_family (Ψ := fun t => T (t • v)) hfam h0' fun x => by rw [one_smul], ?_⟩
  have h := isOrientationPreserving_of_family (φ := fun t => T (t • v)) hfam h0'
  simpa using h

/-- Carrying along keeping a set in a chart becomes, after the translations to the centre,
carrying along keeping the centre. -/
theorem IsCarriedKeeping.moved (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) (hinj : Injective χ)
    (hT : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod (𝓡 3)) (𝓡 3) ∞
      fun p : EuclideanSpace ℝ (Fin 3) × M.carrier => T p.1 p.2)
    (hTR : ∀ v, ‖v‖ ≤ R → ∀ q, ‖q‖ ≤ R → T v (χ q) = χ (q + v))
    (hL : L ⊆ χ '' closedBall 0 R) (h : IsCarriedKeeping L A B) {p q : M.carrier}
    (hA : A.IsAtPoint p) (hp : p ∈ L) (hB : B.IsAtPoint q)
    (ha : IsOrientationPreserving M.orientation M.orientation (T (-invFun χ p)))
    (hb : IsOrientationPreserving M.orientation M.orientation (T (-invFun χ q))) :
    IsCarriedKeeping {χ 0} (A.moved _ ha) (B.moved _ hb) := by
  obtain ⟨Ψ, φ, hΨ, h0, hkeep, hφ, hs, he⟩ := h
  obtain rfl := hB.eq (isAtPoint_of_carried hφ.2.2.2 he hA)
  obtain ⟨Ψ', hΨ', h0', hfix, hend⟩ := _root_.Manifold.exists_family_fixing hχ hinj hT hTR hΨ h0
    (p := p) fun t => hL (hkeep t ▸ mem_image_of_mem _ hp)
  refine ⟨Ψ', φ, hΨ', h0', fun t => by rw [image_singleton, hfix], hφ, ?_, funext fun x => ?_⟩
  · show Ψ' 1 '' (T (-invFun χ p) '' A.side) = T (-invFun χ (Ψ 1 p)) '' B.side
    rw [← hs, image_image, image_image]
    exact image_congr fun x _ => hend x
  · show T (-invFun χ (Ψ 1 p)) (B.map (φ x)) = Ψ' 1 (T (-invFun χ p) (A.map x))
    rw [hend, show B.map (φ x) = Ψ 1 (A.map x) from congrFun he x]

/-- **A chain keeping a set in a chart becomes one keeping the centre**: stages at the centre
which are joined through stages with a property that follows isotopies by moves keeping the set
are joined through such stages at the centre by moves keeping it. -/
theorem AreJoinedBy.keepingPoint {P : Stage M → Prop}
    (hP : ∀ {X Y : Stage M}, IsCarried X Y → P X → P Y)
    (h : AreJoinedBy (IsStepKeeping L) P A B) (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ)
    (hinj : Injective χ) (hL : L ⊆ χ '' closedBall 0 R) (hL0 : χ 0 ∈ L)
    (hA : A.IsAtPoint (χ 0)) (hB : B.IsAtPoint (χ 0)) :
    AreJoinedBy (IsStepKeeping {χ 0}) (fun X => P X ∧ X.IsAtPoint (χ 0)) A B := by
  obtain ⟨T, hT, hT0, hTR⟩ := _root_.Manifold.exists_chartTranslations hχ hinj R
  have hrefl := fun p : M.carrier => isSmoothlyIsotopicRefl_translation hT hT0 (-invFun χ p)
  have hcentre : ∀ p ∈ L, T (-invFun χ p) p = χ 0 := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := hL hp
    rw [mem_closedBall_zero_iff] at hv
    rw [leftInverse_invFun hinj v, hTR _ (by rwa [norm_neg]) v hv, add_neg_cancel]
  have hself : ∀ X : Stage M, X.moved _ (hrefl (χ 0)).2 = X := fun X =>
    moved_eq_self _ fun x => by rw [leftInverse_invFun hinj, neg_zero, hT0]
  obtain ⟨hPA, hc⟩ := h
  suffices key : P B ∧ ∀ q ∈ L, B.IsAtPoint q →
      AreJoinedBy (IsStepKeeping {χ 0}) (fun X => P X ∧ X.IsAtPoint (χ 0)) A
        (B.moved _ (hrefl q).2) by
    simpa only [hself] using key.2 _ hL0 hB
  clear hB
  induction hc with
  | refl =>
    refine ⟨hPA, fun q _ hq => ?_⟩
    obtain rfl := hA.eq hq
    rw [hself]
    exact .refl ⟨hPA, hA⟩
  | @tail X Y _ hs ih =>
    obtain ⟨hstep, hPY⟩ := hs
    refine ⟨hPY, fun q hq hY => ?_⟩
    obtain ⟨p, hp, hX⟩ := hstep.symm.exists_isAtPoint hY hq
    have hend : P (Y.moved _ (hrefl q).2) ∧ (Y.moved _ (hrefl q).2).IsAtPoint (χ 0) := by
      have h := hY.moved (hrefl q).2
      rw [hcentre q hq] at h
      exact ⟨hP (isCarried_moved _ (hrefl q).1) hPY, h⟩
    refine (ih.2 p hp hX).trans (AreJoinedBy.of_step ?_
      ⟨hP (isCarried_moved _ (hrefl p).1) ih.1, hcentre p hp ▸ hX.moved (hrefl p).2⟩ hend)
    rcases hstep with (hc | hc | hc) | hc | hc | hc
    · exact .inl (.inl (hc.moved hχ hinj hT hTR hL hX hp hY _ _))
    · obtain rfl := hX.eq (hc.isAtPoint_iff.1 hY)
      exact .inl (.inr (.inl (hc.moved _)))
    · obtain rfl := hX.eq (hc.isAtPoint_iff.1 hY)
      exact .inl (.inr (.inr (hc.moved _)))
    · exact .inr (.inl (hc.moved hχ hinj hT hTR hL hY hq hX _ _))
    · obtain rfl := hX.eq (hc.isAtPoint_iff.2 hY)
      exact .inr (.inr (.inl (hc.moved _)))
    · obtain rfl := hX.eq (hc.isAtPoint_iff.2 hY)
      exact .inr (.inr (.inr (hc.moved _)))

end FloerAnalysis.MOV.Stage

end
