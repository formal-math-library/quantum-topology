/-
Maps of labelled states along a saddle of codes are multiples of the saddle.
-/
import Canon.Bridge.Proofs.BarNatan.SaddleBandCircles
import Canon.Bridge.Proofs.KhRTwo.SaddleCircles
import Canon.Bridge.Proofs.KhRTwo.StateMaps
import Canon.Bridge.Proofs.LevineZemke.PointCalculus
import Canon.Lemmas.Khovanov.Odd.CircleComparison

/-!
# Saddles of labelled states

On the labelled states of one smoothing a saddle of planar codes merges two circles or splits one.
A chain map along the saddle that has its degree, keeps the smoothings and commutes with dots on
every circle is an integral multiple of it.

## Main definitions

* `KhRTwo.circleBefore`, `KhRTwo.circleAfter`: the circles through the points and the sides.
* `KhRTwo.MatchesPoints`: pairs of marked points before and after the saddle.

## Main results

* `KhRTwo.saddleChains_place`: a saddle on the labellings of one state.
* `KhRTwo.MatchesPoints.exists_eq_smul_saddleChains`: chain maps along a saddle.
-/

noncomputable section

open Canon Canon.LinkHomology FoamCat.KhRTwo FoamCat.Sl2 Function KhovanovB.CubeCommutes

namespace KhRTwo

section Place

variable {K : UnorientedDiagram} {B : Finset (Fin K.numCrossings)}

/-- The coefficient of a labelling. -/
theorem place_labelOf (F : (K.Circle B → Bool) → ℤ) (ℓ : K.Circle B → Bool) :
    place B F ⟨B, labelOf ℓ⟩ = F ℓ := by
  rw [place_mk, isX_labelOf]

/-- The chains of the labellings of one state are different. -/
theorem place_injective : Injective (place B) := fun F F' h => funext fun ℓ => by
  rw [← place_labelOf F, h, place_labelOf]

open FoamCat.Sl2 in
/-- The coefficients of the differential at the end of an edge. -/
theorem bracketDifferential_place_labelOf (hK : K.IsPlanar) {a : Fin K.numCrossings} (ha : a ∉ B)
    (F : (K.Circle B → Bool) → ℤ) :
    (fun ℓ => bracketDifferential ℤ K 0 0 (place B F) ⟨insert a B, labelOf ℓ⟩) =
      ((-1 : ℤ) ^ (B.filter fun b => a < b).card) • edgeLin (K.circleOf B)
        (K.circleOf (insert a B)) (.inl (a, 0)) (.inl (a, 2)) F := by
  funext ℓ
  rw [bracketDifferential_place hK, Finset.sum_apply, Finset.sum_eq_single a]
  · rw [if_pos ha, Pi.smul_apply, place_labelOf, Pi.smul_apply]
  · intro c _ hca
    split_ifs with hc
    · rfl
    · rw [Pi.smul_apply, place_of_ne, smul_zero]
      intro h
      exact (Finset.mem_insert.1 ((show insert a B = insert c B from h) ▸
        Finset.mem_insert_self c B)).elim hca hc
  · exact fun h => (h (Finset.mem_univ a)).elim

end Place

variable {C : LinkDiagram} (b : C.SaddleBand) (B : Finset (Fin C.numCrossings))

theorem beforeBand_surjective : Surjective (beforeBand b) := fun p => ⟨.inl p, rfl⟩

theorem afterBand_surjective : Surjective (afterBand b) := by
  rintro (x | q)
  · exact ⟨.inl (.inl x), b.point_inl x⟩
  · rcases b.exists_point_or_newEnds q with ⟨k, -, hk⟩ | h | h
    exacts [⟨.inl (.inr k), hk⟩, ⟨.inr false, h⟩, ⟨.inr true, h⟩]

theorem afterBand_inl (x : Fin C.numCrossings × Fin 4) : afterBand b (.inl (.inl x)) = .inl x :=
  b.point_inl x

theorem circleBefore_surjective : Surjective (circleBefore b B) :=
  (markedCircle_surjective B).comp (beforeBand_surjective b)

theorem circleAfter_surjective : Surjective (circleAfter b B) :=
  (markedCircle_surjective (D := (C.saddle b).toUnorientedDiagram) B).comp (afterBand_surjective b)

variable {b B} (hC : C.IsPlanar)

/-- The multiplication of labels. -/
theorem frobeniusMul_eq (u v w : KhovanovLabel) :
    frobeniusMul (0 : ℤ) 0 u v w = mulCoeff (u = .x) (v = .x) (w = .x) := by
  cases u <;> cases v <;> cases w <;> simp [frobeniusMul, mulCoeff]

/-- The comultiplication of labels. -/
theorem frobeniusComul_eq (u v w : KhovanovLabel) :
    frobeniusComul (0 : ℤ) 0 u v w = comulCoeff (u = .x) (v = .x) (w = .x) := by
  cases u <;> cases v <;> cases w <;> simp [frobeniusComul, comulCoeff]

include hC in
/-- **A saddle** on the labellings of one state is the map of an edge. -/
theorem saddleChains_place (F : (C.Circle B → Bool) → ℤ) :
    saddleChains ℤ 0 0 b (place B F) = place (K := (C.saddle b).toUnorientedDiagram) B
      (edgeLin (circleBefore b B) (circleAfter b B) (.inr false) (.inr true) F) := by
  have key : (saddleChains ℤ 0 0 b).comp (place B) =
      (place (K := (C.saddle b).toUnorientedDiagram) B).comp
        (edgeLin (circleBefore b B) (circleAfter b B) (.inr false) (.inr true)) := by
    refine (Pi.basisFun ℤ _).ext fun ℓ => funext fun g => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, place_single, LinearMap.comp_apply, saddleChains,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply]
    obtain ⟨B', l⟩ := g
    by_cases hB : @Eq (Finset (Fin C.numCrossings)) B' B
    · subst hB
      refine Eq.trans ?_ ((place_mk _ _).trans (edgeLin_single _ _)).symm
      conv_rhs => rw [← isX_labelOf ℓ]
      generalize labelOf ℓ = k
      have hx : ∀ c c', isX l c = isX k c' ↔ l c = k c' := fun c c' => by
        unfold isX
        cases l c <;> cases k c' <;> simp
      refine if_congr ⟨fun h => ?_, fun h => ⟨rfl, fun z h₁ h₂ => (hx _ _).1 (h (.inl z) h₁ h₂)⟩⟩
        ?_ rfl
      · rintro (z | _ | _) h₁ h₂
        exacts [(hx _ _).2 (h.2 z h₁ h₂), (h₁ rfl).elim, (h₂ rfl).elim]
      · by_cases he : circleBefore b B' (.inr false) = circleBefore b B' (.inr true)
        · have hs := (mergeOrSplit_band b B' hC).split he
          exact (if_neg (not_not.2 he)).trans ((if_pos hs.1).trans
            ((frobeniusComul_eq _ _ _).trans (if_pos he).symm))
        · exact (if_pos he).trans ((frobeniusMul_eq _ _ _).trans (if_neg he).symm)
    · exact (if_neg fun h => hB h.1).trans
        (place_of_ne (K := (C.saddle b).toUnorientedDiagram) _ hB).symm
  exact LinearMap.congr_fun key F

/-- The relation `R` matches points before and after the saddle, on every circle: those that keep
their place, or ends of the band with its sides. -/
structure MatchesPoints (b : C.SaddleBand)
    (R : MarkedPoint C.toUnorientedDiagram → MarkedPoint (C.saddle b).toUnorientedDiagram → Prop) :
    Prop where
  samePlace : ∀ p p', R p p' →
    (C.saddle b).SamePlace (b.point p) p' ∨ b.IsEndPlace p ∧ b.IsSidePlace p'
  before : ∀ B (k : C.Circle B), ∃ p p', R p p' ∧ markedCircle p B = k
  after : ∀ B (k : (C.saddle b).Circle B), ∃ p p', R p p' ∧ markedCircle p' B = k

variable {R : MarkedPoint C.toUnorientedDiagram →
  MarkedPoint (C.saddle b).toUnorientedDiagram → Prop}

include hC in
/-- Every point or side of the band is on the circles of a matched pair. -/
theorem MatchesPoints.exists_pair (h : MatchesPoints b R)
    (e : MarkedPoint C.toUnorientedDiagram ⊕ Bool) :
    ∃ p p', R p p' ∧ markedCircle p B = circleBefore b B e ∧
      markedCircle p' B = circleAfter b B e := by
  have hm := mergeOrSplit_band b B hC
  -- a matched pair is on the circles of some point or side
  have key : ∀ p p', R p p' → ∃ e', markedCircle p B = circleBefore b B e' ∧
      markedCircle p' B = circleAfter b B e' := by
    intro p p' hp
    rcases h.samePlace p p' hp with h' | ⟨h₁, h₂⟩
    · exact ⟨.inl p, rfl, (markedCircle_eq_of_samePlace h' B).symm⟩
    obtain ⟨i, hi⟩ : ∃ i, circleBefore b B (.inr i) = markedCircle p B :=
      ((b.isEndPlace_iff p).1 h₁).elim (fun h => ⟨false, markedCircle_eq_of_samePlace h B⟩)
        fun h => ⟨true, markedCircle_eq_of_samePlace h B⟩
    obtain ⟨j, hj⟩ : ∃ j, circleAfter b B (.inr j) = markedCircle p' B :=
      ((b.isSidePlace_iff p').1 h₂).elim (fun h => ⟨false, markedCircle_eq_of_samePlace h B⟩)
        fun h => ⟨true, markedCircle_eq_of_samePlace h B⟩
    rcases hm with hm | hm
    · refine ⟨.inr i, hi.symm, hj.symm.trans ?_⟩
      have := hm.2.1
      cases i <;> cases j <;> first | rfl | exact this | exact this.symm
    · refine ⟨.inr j, hi.symm.trans ?_, hj.symm⟩
      have := hm.2.1
      cases i <;> cases j <;> first | rfl | exact this | exact this.symm
  rcases hm with hm | hm
  · obtain ⟨p, p', hp, he⟩ := h.before B (circleBefore b B e)
    obtain ⟨e', h₁, h₂⟩ := key p p' hp
    exact ⟨p, p', hp, he, h₂.trans ((hm.2.2 _ _).2 (.inl (h₁.symm.trans he)))⟩
  · obtain ⟨p, p', hp, he⟩ := h.after B (circleAfter b B e)
    obtain ⟨e', h₁, h₂⟩ := key p p' hp
    exact ⟨p, p', hp, h₁.trans ((hm.2.2 _ _).2 (.inl (h₂.symm.trans he))), he⟩

include hC in
/-- On one state a map that commutes with the dots of the matched points and has the degree of the
saddle is a multiple of it. -/
theorem MatchesPoints.exists_eq_smul_edgeLin (h : MatchesPoints b R)
    (φ : ((C.Circle B → Bool) → ℤ) →ₗ[ℤ] (((C.saddle b).Circle B → Bool) → ℤ))
    (hφ : ∀ p p', R p p' → ∀ F,
      φ (labelVar (markedCircle p B) F) = labelVar (markedCircle p' B) (φ F))
    (hdeg : ∀ ℓ, φ (unit (C.Circle B)) ℓ ≠ 0 → 2 * (xCount ℓ : ℤ) =
      Fintype.card ((C.saddle b).Circle B) - Fintype.card (C.Circle B) + 1) :
    ∃ r : ℤ, φ = r • edgeLin (circleBefore b B) (circleAfter b B) (.inr false) (.inr true) := by
  have hm := mergeOrSplit_band b B hC
  have hf := circleBefore_surjective b B
  have hg := circleAfter_surjective b B
  refine FoamCat.Sl2.exists_eq_smul_edgeLin hm hf hg φ (fun e F => ?_) fun ℓ hℓ => ?_
  · obtain ⟨p, p', hp, h₁, h₂⟩ := h.exists_pair hC (B := B) e
    rw [← h₁, ← h₂, hφ p p' hp]
  · have hd := hdeg ℓ hℓ
    unfold edgeShift
    split_ifs with he
    · have := KhovanovOdd.card_circles_of_refines (hm.split he) hg hf
      omega
    · have := KhovanovOdd.card_circles_of_refines (hm.merge he) hf hg
      omega

/-- Edge maps may be read on more points. -/
theorem edgeLin_comp {X Y A A' : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] {f : X → A} {g : X → A'} {π : Y → X}
    (hπ : Surjective π) (p q : Y) :
    edgeLin (f ∘ π) (g ∘ π) p q = edgeLin f g (π p) (π q) := by
  refine LinearMap.ext fun F => funext fun ℓ' => Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  exact if_congr (hπ.forall (p := fun z => f z ≠ f (π p) → f z ≠ f (π q) → ℓ' (g z) = ℓ (f z))).symm
    rfl rfl

section Maps

variable {L L' : Link} (V : C.Drawing L) (V' : (C.saddle b).Drawing L')
  {E : Chains ℤ C →ₗ[ℤ] Chains ℤ (C.saddle b)}

include V V' in
/-- **Chain maps along a saddle** that keep the smoothings, have the degree of the saddle and
commute with the dots of matched points are multiples of it. -/
theorem MatchesPoints.exists_eq_smul_saddleChains (h : MatchesPoints b R)
    (hdot : ∀ p p', R p p' → pointDot ℤ (C.saddle b) p' ∘ₗ E = E ∘ₗ pointDot ℤ C p)
    (hstate : ∀ v g', E v g' ≠ 0 →
      ∃ g, v g ≠ 0 ∧ @Eq (Finset (Fin C.numCrossings)) g.state g'.state)
    (hdeg : ∀ v g', E v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ g'.quantumDegree + 1 = g.quantumDegree)
    (hd : khovanovDifferential ℤ (C.saddle b) ∘ₗ E = E ∘ₗ khovanovDifferential ℤ C) :
    ∃ n : ℤ, E = n • saddleChains ℤ 0 0 b := by
  have hC : C.IsPlanar := isPlanar_diagram ⟨L, C, V⟩
  have hS : (C.saddle b).IsPlanar := isPlanar_diagram ⟨L', C.saddle b, V'⟩
  -- the map on one state
  let φ : ∀ B : Finset (Fin C.numCrossings),
      ((C.Circle B → Bool) → ℤ) →ₗ[ℤ] (((C.saddle b).Circle B → Bool) → ℤ) := fun B =>
    LinearMap.funLeft ℤ ℤ (fun ℓ => (⟨B, labelOf ℓ⟩ :
      KhovanovGenerator (C.saddle b).toUnorientedDiagram)) ∘ₗ E ∘ₗ place B
  have hφ : ∀ B F, E (place B F) = place (K := (C.saddle b).toUnorientedDiagram) B (φ B F) := by
    intro B F
    funext ⟨B', l⟩
    by_cases hB : @Eq (Finset (Fin C.numCrossings)) B' B
    · subst hB
      refine Eq.trans ?_ (place_mk _ _).symm
      show _ = E (place (K := C.toUnorientedDiagram) B' F) ⟨B', labelOf (isX l)⟩
      rw [labelOf_isX]
    · refine Eq.trans ?_ (place_of_ne (K := (C.saddle b).toUnorientedDiagram) _ hB).symm
      by_contra hne
      obtain ⟨g, hg, he⟩ := hstate _ _ hne
      exact hg (place_of_ne _ fun e => hB (he.symm.trans e))
  have hr : ∀ B, ∃ r : ℤ, φ B =
      r • edgeLin (circleBefore b B) (circleAfter b B) (.inr false) (.inr true) := fun B => by
    refine h.exists_eq_smul_edgeLin hC (φ B) (fun p p' hp F => ?_) fun ℓ hℓ => ?_
    · have e := LinearMap.congr_fun (hdot p p' hp) (place B F)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pointDot_place (X := ⟨L, C, V⟩), hφ, hφ] at e
      exact (place_injective (K := (C.saddle b).toUnorientedDiagram)
        ((pointDot_place (X := ⟨L', C.saddle b, V'⟩) p' _).symm.trans e)).symm
    · have hu := place_single (K := C.toUnorientedDiagram) (B := B) fun _ => false
      obtain ⟨g, hg, he⟩ := hdeg (place B (unit _)) ⟨B, labelOf ℓ⟩ hℓ
      obtain rfl : g = ⟨B, labelOf fun _ => false⟩ := by
        by_contra hne
        exact hg (by rw [unit, hu, Pi.single_eq_of_ne hne])
      have h₁ := bracketDegree_mk (X := ⟨L, C, V⟩) (B := B) (labelOf fun _ => false)
      have h₂ := bracketDegree_mk (X := ⟨L', C.saddle b, V'⟩) (B := B) (labelOf ℓ)
      rw [isX_labelOf] at h₁ h₂
      have h0 : xCount (fun _ : C.Circle B => false) = 0 := by simp [xCount]
      rw [h0] at h₁
      replace he : KhovanovGenerator.bracketDegree (D := (C.saddle b).toUnorientedDiagram)
          ⟨B, labelOf ℓ⟩ + C.numPositive - 2 * C.numNegative + 1 =
        KhovanovGenerator.bracketDegree (D := C.toUnorientedDiagram) ⟨B, labelOf fun _ => false⟩ +
          C.numPositive - 2 * C.numNegative := he
      have h₁' : KhovanovGenerator.bracketDegree (D := C.toUnorientedDiagram)
        ⟨B, labelOf fun _ => false⟩ = Fintype.card (C.Circle B) - 2 * (0 : ℕ) + B.card := h₁
      have h₂' : KhovanovGenerator.bracketDegree (D := (C.saddle b).toUnorientedDiagram)
        ⟨B, labelOf ℓ⟩ = Fintype.card ((C.saddle b).Circle B) - 2 * xCount ℓ + B.card := h₂
      push_cast at h₁'
      linarith
  choose r hr using hr
  have hE : ∀ B F, E (place B F) = r B • saddleChains ℤ 0 0 b (place B F) := fun B F => by
    rw [hφ, hr, saddleChains_place hC]
    exact (place (K := (C.saddle b).toUnorientedDiagram) B).map_smul (r B) _
  -- the values on one state come from that state
  have hloc : ∀ (v : Chains ℤ C) B (ℓ : (C.saddle b).Circle B → Bool), E v ⟨B, labelOf ℓ⟩ =
      φ B (fun ℓ : C.Circle B → Bool => v ⟨B, labelOf ℓ⟩) ℓ := fun v B ℓ => by
    refine sub_eq_zero.1 (by_contra fun hne => ?_)
    obtain ⟨⟨B', l⟩, hg, he⟩ := hstate (v - place (K := C.toUnorientedDiagram) B
      fun ℓ => v ⟨B, labelOf ℓ⟩) ⟨B, labelOf ℓ⟩ (by rwa [map_sub])
    obtain rfl : B' = B := he
    exact hg (by rw [Pi.sub_apply, place_mk, labelOf_isX, sub_self])
  have hins : ∀ a B, a ∉ B → r (insert a B) = r B := fun a B ha => by
    have hm : MergeOrSplit (circleBefore b B) (circleBefore b (insert a B)) (.inl (.inl (a, 0)))
      (.inl (.inl (a, 2))) := MergeOrSplit.comp (beforeBand b) (mergeOrSplit_circleOf hC ha)
    have hm' : MergeOrSplit (circleAfter b B) (circleAfter b (insert a B)) (.inl (.inl (a, 0)))
        (.inl (.inl (a, 2))) := MergeOrSplit.comp (afterBand b) (by
      rw [afterBand_inl, afterBand_inl]
      exact mergeOrSplit_circleOf hS ha)
    obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.1 (edgeLin_edgeLin_unit_ne_zero hm
      (mergeOrSplit_band b _ hC) (circleBefore_surjective b B) (circleBefore_surjective b _)
      (circleAfter_surjective b _))
    let g : KhovanovGenerator (C.saddle b).toUnorientedDiagram := ⟨insert a B, labelOf ℓ⟩
    have e := ((congrArg (fun v => khovanovDifferential ℤ (C.saddle b) v g)
      (hφ B (unit _))).trans (congrFun (bracketDifferential_place_labelOf hS ha _) ℓ)).symm.trans
      ((congrFun (LinearMap.congr_fun hd (place B (unit _))) g).trans ((hloc _ _ ℓ).trans
        (congrArg (fun F => φ (insert a B) F ℓ) (bracketDifferential_place_labelOf hC ha _))))
    have hsq := congrFun (edgeLin_comm hm (mergeOrSplit_band b _ hC) (circleBefore_surjective b B)
      (circleBefore_surjective b _) (circleAfter_surjective b _) (mergeOrSplit_band b B hC) hm'
      (circleAfter_surjective b B) (unit _)) ℓ
    rw [hr, hr, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul] at e
    have h₁ : edgeLin (circleBefore b B) (circleBefore b (insert a B)) (.inl (.inl (a, 0)))
        (.inl (.inl (a, 2))) = edgeLin (C.circleOf B) (C.circleOf (insert a B)) (.inl (a, 0))
          (.inl (a, 2)) := edgeLin_comp (beforeBand_surjective b) _ _
    let D := C.saddle b
    have h₂ : edgeLin (circleAfter b B) (circleAfter b (insert a B)) (.inl (.inl (a, 0)))
        (.inl (.inl (a, 2))) = edgeLin (D.circleOf B) (D.circleOf (insert a B)) (.inl (a, 0))
          (.inl (a, 2)) := (edgeLin_comp (afterBand_surjective b) _ _).trans
      (congrArg₂ (fun p q => edgeLin (D.circleOf B) (D.circleOf (insert a B)) p q)
        (afterBand_inl b _) (afterBand_inl b _))
    rw [h₁] at hℓ hsq
    rw [h₂] at hsq
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (B.filter fun b => a < b).card
      (by decide : (-1 : ℤ) ≠ 0)) hℓ) (e.symm.trans ?_)
    exact (congrArg (fun z => (-1) ^ (B.filter fun b => a < b).card * (r B * z)) hsq.symm).trans
      (mul_left_comm _ _ _)
  have hn : ∀ B, r B = r ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih => rw [hins a B ha, ih]
  refine ⟨r ∅, (Pi.basisFun ℤ _).ext fun ⟨B, l⟩ => ?_⟩
  have hl := place_single (K := C.toUnorientedDiagram) (isX l)
  rw [labelOf_isX] at hl
  rw [Pi.basisFun_apply, ← hl, hE, hn]
  rfl

end Maps

end KhRTwo

end
