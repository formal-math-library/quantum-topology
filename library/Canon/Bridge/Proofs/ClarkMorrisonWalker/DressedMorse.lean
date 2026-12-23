/-
The entries of births, deaths and saddles between relabellings.
-/
import Canon.Bridge.Proofs.BarNatan.BirthStep
import Canon.Bridge.Proofs.BarNatan.SaddleStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedSurfaces
import Canon.Bridge.Proofs.ClarkMorrisonWalker.JoinClasses

/-!
# Morse steps between relabellings

A step that keeps the crossings, between two relabellings that keep their order, has between a
state and its copy the surface with the seams along the composite bijection and the joins carried
along, and zero between other states.

## Main results

* `Canon.ClarkMorrisonWalker.relabelEntry_comp_sameStateEntry_comp`: the composite;
* `Canon.ClarkMorrisonWalker.dressed_saddleEntry`, `dressed_birthEntry`, `dressed_deathEntry`:
  the readings of the three steps.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology Sum
open LinkHomology.MovieStep (disorientedRelabelEntry sameStateEntry saddleJoin birthJoin deathJoin
  relabelSign)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Relabellings that keep the order give no sign. -/
theorem relabelSign_of_strictMono {D D' : LinkDiagram}
    {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (he : StrictMono e)
    (B : Finset (Fin D.numCrossings)) : relabelSign e B = 1 := by
  rw [relabelSign, inversionsOn_of_strictMono he, pow_zero]

/-- The seams along a composite bijection are those in the middle carried along. -/
theorem crossingMate_dressed {P D E Q : LinkDiagram} (M : P.Relabelling D) (N : E.Relabelling Q)
    (σ : Fin D.numCrossings ≃ Fin E.numCrossings) (e : Fin P.numCrossings ≃ Fin Q.numCrossings)
    (he : ∀ c, e c = N.crossing (σ (M.crossing c))) {B : Finset (Fin P.numCrossings)}
    {B₁ : Finset (Fin D.numCrossings)} {C : Finset (Fin E.numCrossings)}
    {C₁ : Finset (Fin Q.numCrossings)} (hB : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B)
    (hC : ∀ c, N.crossing c ∈ C₁ ↔ c ∈ C) (hcopy : ∀ c, σ c ∈ C ↔ c ∈ B₁)
    (hpos : ∀ c, E.isPositive (σ c) = D.isPositive c) (m : StateMark D B₁ ⊕ StateMark E C) :
    crossingMate e B C₁ (Sum.map (copyMark M hB).symm (copyMark N hC) m) =
      Sum.map (copyMark M hB).symm (copyMark N hC) (crossingMate σ B₁ C m) := by
  have hσ : ∀ c, IsDisorientedAt E C (σ c) ↔ IsDisorientedAt D B₁ c := fun c => by
    simp only [IsDisorientedAt, hpos, hcopy]
  have hd : ∀ c, IsDisorientedAt D B₁ (M.crossing c) → IsDisorientedAt Q C₁ (e c) := fun c h => by
    rw [he]
    exact (isDisorientedAt_crossing N hC _).2 ((hσ _).2 h)
  rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c', hc⟩, t⟩
  · obtain ⟨a, rfl⟩ := M.crossing.surjective c
    rw [crossingMate_inl_of_dis (σ := σ) hc ((hσ _).2 hc) t]
    have ha : IsDisorientedAt P B a := (isDisorientedAt_crossing M hB a).1 hc
    have hl : (copyMark M hB).symm (⟨M.crossing a, hc⟩, t) = (⟨a, ha⟩, t) :=
      (copyMark M hB).symm_apply_eq.2 rfl
    simp only [Sum.map_inl, Sum.map_inr, hl]
    refine (crossingMate_inl_of_dis ha (hd a hc) t).trans ?_
    exact congrArg Sum.inr (Prod.ext (Subtype.ext (he a)) rfl)
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    obtain ⟨a, rfl⟩ := M.crossing.surjective c
    have hc' := (hσ _).1 hc
    rw [crossingMate_inr_of_dis (σ := σ) hc hc' t]
    have ha : IsDisorientedAt P B a := (isDisorientedAt_crossing M hB a).1 hc'
    have hl : (copyMark M hB).symm (⟨M.crossing a, hc'⟩, t) = (⟨a, ha⟩, t) :=
      (copyMark M hB).symm_apply_eq.2 rfl
    simp only [Sum.map_inl, Sum.map_inr, hl]
    refine Eq.trans (congrArg (fun z => crossingMate e B C₁ (Sum.inr z)) ?_)
      (crossingMate_inr_of_dis (hd a hc') ha t)
    exact Prod.ext (Subtype.ext (he a).symm) rfl

/-- **A step that keeps the crossings between relabellings that keep their order.** -/
theorem relabelEntry_comp_sameStateEntry_comp {P D E Q : LinkDiagram} (M : P.Relabelling D)
    (N : E.Relabelling Q) (hn : D.numCrossings = E.numCrossings)
    (hpos : ∀ c, E.isPositive (finCongr hn c) = D.isPositive c) (hM : StrictMono M.crossing)
    (hN : StrictMono N.crossing) (e : Fin P.numCrossings ≃ Fin Q.numCrossings)
    (he : ∀ c, e c = N.crossing (finCongr hn (M.crossing c)))
    {join : EndPoint D E → EndPoint D E → Prop}
    {join' : EndPoint P Q → EndPoint P Q → Prop}
    (hj : ∀ p q, join' (Sum.map (pointEquiv M).symm (pointEquiv N) p)
      (Sum.map (pointEquiv M).symm (pointEquiv N) q) ↔ join p q)
    (S : Finset (Fin P.numCrossings)) (S₂ : Finset (Fin E.numCrossings)) :
    disorientedRelabelEntry R ω M S (S.image M.crossing) ≫
        sameStateEntry R ω hn join (S.image M.crossing) S₂ ≫
          disorientedRelabelEntry R ω N S₂ (S₂.image N.crossing) =
      if S₂.image N.crossing = S.image e then
        stateHom R ω (isSeamPairing_crossingMate e S (S₂.image N.crossing)) join'
      else 0 := by
  have hiff : S₂.image N.crossing = S.image e ↔
      S₂ = (S.image M.crossing).image (finCongr hn) := by
    rw [← (Finset.image_injective N.crossing.injective).eq_iff (a := S₂), Finset.image_image,
      Finset.image_image]
    exact Eq.congr_right (congrArg (fun f => S.image f) (funext fun c => he c))
  unfold sameStateEntry
  by_cases h : S₂ = (S.image M.crossing).image (finCongr hn)
  · rw [if_pos (show MovieStep.IsCopyState (finCongr hn) (S.image M.crossing) S₂ from h),
      if_pos (hiff.2 h), ← one_smul R (stateHom R ω _ join),
      relabelEntry_comp_smul_comp M N rfl rfl 1
        (isSeamPairing_crossingMate e S (S₂.image N.crossing)) _
        (crossingMate_dressed M N (finCongr hn) e he _ _ (fun c => ?_) hpos) hj,
      relabelSign_of_strictMono hM, relabelSign_of_strictMono hN]
    · simp
    · rw [h]
      exact (finCongr hn).injective.mem_finset_image
  · rw [if_neg (show ¬ MovieStep.IsCopyState (finCongr hn) (S.image M.crossing) S₂ from h),
      if_neg (fun h' => h (hiff.1 h')), Limits.zero_comp, Limits.comp_zero]

/-- The identity relabelling moves no point. -/
theorem pointEquiv_identityRelabelling (D : LinkDiagram)
    (p : MarkedPoint D.toUnorientedDiagram) : pointEquiv (identityRelabelling D) p = p := by
  rw [pointEquiv_apply]
  rcases p with x | k <;> rfl

/-- **A saddle followed by a relabelling** that keeps the order. -/
theorem dressed_saddleEntry {D E : LinkDiagram} (band : D.SaddleBand)
    (M : (D.saddle band).Relabelling E) (hM : StrictMono M.crossing)
    (S : Finset (Fin D.numCrossings)) (S₂ : Finset (Fin D.numCrossings)) :
    disorientedRelabelEntry R ω (identityRelabelling D) S
          (S.image (identityRelabelling D).crossing) ≫
        sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band)
            (S.image (identityRelabelling D).crossing) S₂ ≫
          disorientedRelabelEntry R ω M S₂ (S₂.image M.crossing) =
      if S₂.image M.crossing = S.image M.crossing then
        stateHom R ω (isSeamPairing_crossingMate (D := D) (D' := E) M.crossing S
            (S₂.image M.crossing)) (relationJoin (saddleLink M))
      else 0 := by
  refine relabelEntry_comp_sameStateEntry_comp (D := D) (E := D.saddle band)
    (identityRelabelling D) M rfl (fun _ => rfl) strictMono_id hM M.crossing (fun _ => rfl)
    (fun p q => ?_) S S₂
  constructor
  · rintro ⟨x, y, hx, hy, q₀, hq₀, rfl⟩
    rcases p with p | p
    · rcases q with q | q
      · exact absurd hy Sum.inl_ne_inr
      · obtain rfl : p = x := by
          rw [← Sum.inl_injective hx, ← pointEquiv_identityRelabelling D
            ((pointEquiv (identityRelabelling D)).symm p), Equiv.apply_symm_apply]
        obtain rfl : q = q₀ := (pointEquiv M).injective
          ((Sum.inr_injective hy).trans (pointEquiv_apply M q₀).symm)
        rcases hq₀ with rfl | ⟨he, hn⟩
        · exact .inl ⟨p, rfl, rfl⟩
        · exact .inr ⟨he.imp (congrArg Sum.inl) (congrArg Sum.inl),
            hn.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
    · exact absurd hx Sum.inr_ne_inl
  · intro h
    have hsymm : ∀ x, (pointEquiv (identityRelabelling D)).symm x = x := fun x =>
      (Equiv.symm_apply_eq _).2 (pointEquiv_identityRelabelling D x).symm
    rcases h with ⟨x, rfl, rfl⟩ | ⟨hp, hq⟩
    · exact ⟨x, M.point (band.point x), congrArg Sum.inl (hsymm x),
        congrArg Sum.inr (pointEquiv_apply M _), _, .inl rfl, rfl⟩
    · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact ⟨_, _, congrArg Sum.inl (hsymm _), congrArg Sum.inr (pointEquiv_apply M _), _,
          .inr ⟨.inl rfl, .inl rfl⟩, rfl⟩
      · exact ⟨_, _, congrArg Sum.inl (hsymm _), congrArg Sum.inr (pointEquiv_apply M _), _,
          .inr ⟨.inl rfl, .inr rfl⟩, rfl⟩
      · exact ⟨_, _, congrArg Sum.inl (hsymm _), congrArg Sum.inr (pointEquiv_apply M _), _,
          .inr ⟨.inr rfl, .inl rfl⟩, rfl⟩
      · exact ⟨_, _, congrArg Sum.inl (hsymm _), congrArg Sum.inr (pointEquiv_apply M _), _,
          .inr ⟨.inr rfl, .inr rfl⟩, rfl⟩

/-- **A birth followed by a relabelling** that keeps the order. -/
theorem dressed_birthEntry {D E : LinkDiagram} (M : D.addCircle.Relabelling E)
    (hM : StrictMono M.crossing) (S : Finset (Fin D.numCrossings))
    (S₂ : Finset (Fin D.numCrossings)) :
    disorientedRelabelEntry R ω (identityRelabelling D) S
          (S.image (identityRelabelling D).crossing) ≫
        sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D)
            (S.image (identityRelabelling D).crossing) S₂ ≫
          disorientedRelabelEntry R ω M S₂ (S₂.image M.crossing) =
      if S₂.image M.crossing = S.image M.crossing then
        stateHom R ω (isSeamPairing_crossingMate (D := D) (D' := E) M.crossing S
            (S₂.image M.crossing)) (relationJoin fun p q => q = M.point (keptPoint D p))
      else 0 := by
  refine relabelEntry_comp_sameStateEntry_comp (D := D) (E := D.addCircle)
    (identityRelabelling D) M rfl (fun _ => rfl) strictMono_id hM M.crossing (fun _ => rfl)
    (fun p q => ?_) S S₂
  constructor
  · rintro ⟨x, _, hx, hy, rfl⟩
    rcases p with p | p
    · rcases q with q | q
      · exact absurd hy Sum.inl_ne_inr
      · obtain rfl : p = x := by
          rw [← Sum.inl_injective hx, ← pointEquiv_identityRelabelling D
            ((pointEquiv (identityRelabelling D)).symm p), Equiv.apply_symm_apply]
        exact ⟨p, rfl, congrArg Sum.inr ((pointEquiv M).injective
          ((Sum.inr_injective hy).trans (pointEquiv_apply M _).symm))⟩
    · exact absurd hx Sum.inr_ne_inl
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨x, _, congrArg Sum.inl ((Equiv.symm_apply_eq _).2
      (pointEquiv_identityRelabelling D x).symm), congrArg Sum.inr (pointEquiv_apply M _), rfl⟩

/-- **A relabelling that keeps the order followed by a death.** -/
theorem dressed_deathEntry {D E : LinkDiagram} (P : E.Relabelling D.addCircle)
    (hP : StrictMono P.crossing) (S : Finset (Fin E.numCrossings))
    (S₂ : Finset (Fin D.numCrossings)) :
    disorientedRelabelEntry R ω P S (S.image P.crossing) ≫
        sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) (S.image P.crossing) S₂ ≫
          disorientedRelabelEntry R ω (identityRelabelling D) S₂
            (S₂.image (identityRelabelling D).crossing) =
      if S₂.image (identityRelabelling D).crossing = S.image P.crossing then
        stateHom R ω (isSeamPairing_crossingMate (D := E) (D' := D) P.crossing S
            (S₂.image (identityRelabelling D).crossing))
          (relationJoin fun q p => P.point q = keptPoint D p)
      else 0 := by
  refine relabelEntry_comp_sameStateEntry_comp (D := D.addCircle) (E := D)
    P (identityRelabelling D) rfl (fun _ => rfl) hP strictMono_id P.crossing (fun _ => rfl)
    (fun p q => ?_) S S₂
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    rcases p with p | p
    · rcases q with q | q
      · exact absurd hy Sum.inl_ne_inr
      · obtain rfl := Sum.inl_injective hx
        obtain rfl : q = y := (pointEquiv_identityRelabelling D q).symm.trans (Sum.inr_injective hy)
        have hxy : p = keptPoint D q :=
          (((pointEquiv P).apply_symm_apply p).symm.trans (pointEquiv_apply P _)).trans hxy
        exact ⟨q, congrArg Sum.inl hxy, rfl⟩
    · exact absurd hx Sum.inr_ne_inl
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨_, x, rfl, congrArg Sum.inr (pointEquiv_identityRelabelling D x),
      (pointEquiv_apply P _).symm.trans ((pointEquiv P).apply_symm_apply _)⟩

end Canon.ClarkMorrisonWalker
