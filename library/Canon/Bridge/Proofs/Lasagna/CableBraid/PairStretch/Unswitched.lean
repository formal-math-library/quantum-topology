/-
Pair stretches between drawings without reversed crossings.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Stretch

/-!
# Pair stretches between drawings without reversed crossings

Where no crossing is reversed at the ends of a pair stretch the two movies are movies between the
same diagrams, and Bar-Natan's chain maps of the two are equal up to sign.

## Main results

* `LinkHomology.Twin.IsPairTwinMap.exists_sign_of_unswitched`;
* `LinkCobordism.HasPairStretch.exists_eq_or_eq_neg`.
-/

noncomputable section

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace LinkHomology.Twin

variable {D E : LinkDiagram} {τ : Twin D D} {τ' : Twin E E} {k : Type*} [CommRing k]
  {hD : (ofLinkDiagram D).IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}

/-- Without switched and moved crossings there is no gauge. -/
theorem gauge_eq_zero_of_unswitched (h : τ.arc = ∅) (hc : ∀ c, τ.crossing c = c)
    (B : Finset (Fin D.numCrossings)) : τ.gauge B = 0 := by
  have e : ∀ p q, pairGauge false p false q false = false := by decide
  have hsum : ∀ x y, pairTerm τ.crossing τ.arc B x y = 0 := fun x y => by
    by_cases hxy : x < y
    · simp [pairTerm, hxy, hxy.not_gt, hc, h, e, bit]
    · simp [pairTerm, hxy]
  simp only [gauge, switchGauge, hsum, Finset.sum_const_zero, zero_add]
  simp [h, bit]

/-- Pair twins between twins that switch and move nothing are equal up to sign. -/
theorem IsPairTwinMap.exists_sign_of_unswitched {F F' : allStates k hD ⟶ allStates k hE}
    (h : IsPairTwinMap τ τ' k F F') (ha : τ.arc = ∅) (ha' : τ'.arc = ∅)
    (hc : ∀ c, τ.crossing c = c) (hc' : ∀ c, τ'.crossing c = c) (hp : ∀ p, τ.point p = p)
    (hp' : ∀ p, τ'.point p = p) :
    ∃ ε : ℤˣ, ∀ B C, (F' B C : StateHom k hD hE B C) = ((ε : ℤ) : k) • F B C := by
  obtain ⟨ε, hε⟩ := h.agrees
  refine ⟨ε, fun B C => ?_⟩
  have hB : τ.state B = B := by
    ext c
    simp [state_apply, ha, Finset.mem_symmDiff, show τ.crossing = Equiv.refl _ from Equiv.ext hc]
  have hC : τ'.state C = C := by
    ext c
    simp [state_apply, ha', Finset.mem_symmDiff,
      show τ'.crossing = Equiv.refl _ from Equiv.ext hc']
  have hs : τ.sign τ' k B C = 1 := by
    rw [sign, gauge_eq_zero_of_unswitched ha hc, gauge_eq_zero_of_unswitched ha' hc', add_zero,
      ZMod.val_zero, pow_zero]
  have aux : ∀ (B₁ : Finset (Fin D.numCrossings)) (C₁ : Finset (Fin E.numCrossings)),
      B₁ = B → C₁ = C →
      (pointSurface k hD hD B B₁ (fun p q => q = τ.point p) ≫ F' B₁ C₁ :
          StateHom k hD hE B C₁) =
        ((ε : ℤ) : k) • (F B C ≫ pointSurface k hE hE C C₁ fun p q => q = τ'.point p :
          StateHom k hD hE B C₁) →
      (F' B C : StateHom k hD hE B C) = ((ε : ℤ) : k) • F B C := by
    rintro _ _ rfl rfl e
    simp only [hp, hp', eq_comm, pointSurface_eq_id] at e
    rwa [Category.id_comp, Category.comp_id] at e
  refine aux _ _ hB hC ((hε B C ?_ ?_).trans (by rw [hs, mul_one]; rfl)) <;>
    simp [IsBalanced, ha, ha']

end LinkHomology.Twin

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t t' : ℝ}
  {D E : LinkDiagram} {L L' N N' : Link} {V : D.Drawing L} {W : E.Drawing L'}

/-- The same along equalities of diagrams. -/
private theorem exists_eq_or_eq_neg_aux {D₁ E₁ : LinkDiagram} (eD : D₁ = D) (eE : E₁ = E)
    {V₁ : D₁.Drawing N} {W₁ : E₁.Drawing N'} {τ : Twin D D₁} {τ' : Twin E E₁}
    (ha : τ.arc = ∅) (ha' : τ'.arc = ∅) (hc : ∀ c, HEq (τ.crossing c) c)
    (hc' : ∀ c, HEq (τ'.crossing c) c) (hp : ∀ p, HEq (τ.point p) p)
    (hp' : ∀ p, HEq (τ'.point p) p)
    (hV : ∀ c, V₁.crossingPoint (τ.crossing c) = V.crossingPoint c)
    (hW : ∀ c, W₁.crossingPoint (τ'.crossing c) = W.crossingPoint c)
    {J : Movie T t V t' W} {J' : Movie T' t V₁ t' W₁}
    {G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ W.isPlanar_ofLinkDiagram}
    {G' : allStates ℤ V₁.isPlanar_ofLinkDiagram ⟶ allStates ℤ W₁.isPlanar_ofLinkDiagram}
    (hJ : J.HasNoMorseStep) (hJ' : J'.HasNoMorseStep) (hG : J.HasMatrix G)
    (hG' : J'.HasMatrix G') (hpair : Twin.IsPairTwinMap τ τ' ℤ G G') :
    ∃ (V₂ : D.Drawing N) (W₂ : E.Drawing N') (J : Movie T t V t' W) (J' : Movie T' t V₂ t' W₂)
      (φ : (ofLinkDiagram D).bracket ℤ V.isPlanar_ofLinkDiagram ⟶
        (ofLinkDiagram E).bracket ℤ W.isPlanar_ofLinkDiagram)
      (φ' : (ofLinkDiagram D).bracket ℤ V₂.isPlanar_ofLinkDiagram ⟶
        (ofLinkDiagram E).bracket ℤ W₂.isPlanar_ofLinkDiagram),
      HEq V₂ V₁ ∧ HEq W₂ W₁ ∧ (∀ c, V₂.crossingPoint c = V.crossingPoint c) ∧
        (∀ c, W₂.crossingPoint c = W.crossingPoint c) ∧ J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧
        J.IsFormalMovieMap ℤ V.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram φ ∧
        J'.IsFormalMovieMap ℤ V₂.isPlanar_ofLinkDiagram W₂.isPlanar_ofLinkDiagram φ' ∧
        (φ' = φ ∨ φ' = -φ) := by
  subst eD eE
  simp only [heq_eq_eq] at hc hc' hp hp'
  obtain ⟨ε, hε⟩ := hpair.exists_sign_of_unswitched ha ha' hc hc' hp hp'
  obtain ⟨-, φ, hφ, hφG⟩ := hG
  obtain ⟨-, φ', hφ', hφG'⟩ := hG'
  refine ⟨V₁, W₁, J, J', φ, φ', .rfl, .rfl, fun c => by simpa only [hc] using hV c,
    fun c => by simpa only [hc'] using hW c, hJ, hJ', hφ, hφ', ?_⟩
  have key : ∀ r S S', chainEntry ℤ V.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram φ' r S S' =
      ((ε : ℤ) : ℤ) • chainEntry ℤ V.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram φ r S S' :=
    fun r S S' => by rw [hφG]; exact (hφG' r S S').trans (hε _ _)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact .inl (HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun S S' =>
      (key r S S').trans (by rw [Units.val_one, one_smul]; rfl))
  · exact .inr (HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun S S' =>
      (key r S S').trans (by
        rw [Units.val_neg, Units.val_one, neg_smul, one_smul]; rfl))

/-- **A pair stretch between drawings without reversed crossings** gives two movies between the
same diagrams, the second between the switched drawings at the same crossings, whose chain maps are
equal up to sign. -/
theorem HasPairStretch.exists_eq_or_eq_neg {S : V.Switching ∅ N} {S' : W.Switching ∅ N'}
    {odd : Fin D.numCrossings → Bool} {odd' : Fin E.numCrossings → Bool}
    (h : HasPairStretch T T' t t' S S' odd odd') :
    ∃ (V₂ : D.Drawing N) (W₂ : E.Drawing N') (J : Movie T t V t' W) (J' : Movie T' t V₂ t' W₂)
      (φ : (ofLinkDiagram D).bracket ℤ V.isPlanar_ofLinkDiagram ⟶
        (ofLinkDiagram E).bracket ℤ W.isPlanar_ofLinkDiagram)
      (φ' : (ofLinkDiagram D).bracket ℤ V₂.isPlanar_ofLinkDiagram ⟶
        (ofLinkDiagram E).bracket ℤ W₂.isPlanar_ofLinkDiagram),
      HEq V₂ S.drawing ∧ HEq W₂ S'.drawing ∧ (∀ c, V₂.crossingPoint c = V.crossingPoint c) ∧
        (∀ c, W₂.crossingPoint c = W.crossingPoint c) ∧ J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧
        J.IsFormalMovieMap ℤ V.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram φ ∧
        J'.IsFormalMovieMap ℤ V₂.isPlanar_ofLinkDiagram W₂.isPlanar_ofLinkDiagram φ' ∧
        (φ' = φ ∨ φ' = -φ) := by
  obtain ⟨J, J', G, G', hJ, hJ', hG, hG', hpair⟩ := h
  have hpt : ∀ (F : LinkDiagram) (x : (Fin F.numCrossings × Fin 4) ⊕ Fin F.numFreeCircles),
      F.switchPoint ∅ x = x := by
    rintro F (x | k)
    · exact congrArg Sum.inl ((Equiv.symm_apply_eq _).2
        (F.rotateSlots_of_eq_zero (by simp [LinkDiagram.switchTurn])).symm)
    · rfl
  exact exists_eq_or_eq_neg_aux D.switchSet_empty E.switchSet_empty
    (τ := Twin.switchSet D ∅ odd) (τ' := Twin.switchSet E ∅ odd') rfl rfl (fun _ => HEq.rfl)
    (fun _ => HEq.rfl) (fun p => heq_of_eq (hpt D p)) (fun p => heq_of_eq (hpt E p))
    S.crossingPoint_drawing S'.crossingPoint_drawing hJ hJ' hG hG' hpair

end LinkCobordism

end Canon

end
