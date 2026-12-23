import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonWeights
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainValue
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SecondMoveMaps

/-!
# The signs of the maps of a second move

The square of the two new crossings over a markless state, closed by the saddle back, is worth
the same on both its sides.  So the unit of a map of the move against the directions is minus the
ratio of the signs of the two edges, there and, as the old edges commute with the move, at every
state.

## Main results

* `ClarkMorrisonWalker.mapEntry_eq_sign_smul`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Function Sum Relation DisorientedSurface BigonPoints
  UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

/-- Labels under a saddle that are false above are false. -/
theorem eq_false_of_isLabelledBy_saddle {B C : Finset (Fin D.numCrossings)}
    {b : (disorientedSmoothing D B).Circle ⊕ StateMark D B → Bool}
    (h : (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B C) (samePoint D)).IsLabelledBy b
      fun _ => false) : b = fun _ => false := by
  let H := isSeamPairing_crossingMate (Equiv.refl (Fin D.numCrossings)) B C
  obtain ⟨c, hc, hb, ht⟩ := h
  have hat : ∀ x, atomLabel b (fun _ => false) c (endAtom B C H.seamOf x) =
      Sum.elim (cellLabel b) (cellLabel fun _ => false) x := by
    rintro ((_ | ⟨m, s⟩) | (_ | ⟨m, s⟩))
    exacts [rfl, hb m, rfl, ht m]
  have hpoint : ∀ a, cellLabel b a = false := fun a => by
    obtain ⟨P, hP⟩ := exists_point a
    obtain ⟨a', ha'⟩ := exists_liesOn C P
    obtain ⟨R, hR, hu⟩ := exists_mem_region (stateSurface H (samePoint D))
      (endAtom B C H.seamOf (inl a))
    refine (hat (inl a)).symm.trans ((hc R hR _ hu (endAtom B C H.seamOf (inr a')) ?_).trans
      ((hat (inr a')).trans (by rcases a' with _ | ⟨_, _⟩ <;> rfl)))
    obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hR
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Eq.trans ?_ (Finset.mem_filter.1 hu).2⟩
    have e := Relation.EqvGen.rel (r := fun u v => IntervalStep H.seamOf u v ∨ ∃ p q x y,
        samePoint D p q ∧ EndLiesOn B C p x ∧ EndLiesOn B C q y ∧
          endAtom B C H.seamOf x = u ∧ endAtom B C H.seamOf y = v) _ _
      (.inr ⟨inl P, inr P, inl a, inr a', ⟨P, rfl, rfl⟩, hP, ha', rfl, rfl⟩)
    refine Finset.ext fun w => ?_
    simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw => .trans _ _ _ e hw, fun hw => .trans _ _ _ (.symm _ _ e) hw⟩
  funext a
  rcases a with a | m
  exacts [hpoint (inl a), hpoint (inr (m, true))]

variable (M : ReidemeisterTwoData D D') {B : Finset (Fin D.numCrossings)}

/-- At colours that agree off the bigon the two strands through it lie over two strands. -/
theorem strandBelow_ne (hB : ∀ c, ¬IsDisorientedAt D B c) {k : PointColouring D}
    {k' : PointColouring D'}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : M.AgreesOffBigon k k') (hA : D'.isPositive M.crossingA = true) :
    strandBelow M B (inl (aSlot M 1)) ≠ strandBelow M B (inl (aSlot M 2)) := by
  intro e
  have hle : pieces M B ⊔ EqvGen.setoid (bigonJoin M) ≤ Setoid.ker (Sum.elim k k') := by
    refine sup_le (pieces_le M B (fun u => ?_) fun u => ?_) (Setoid.eqvGen_le fun z z' h => ?_)
    · rcases u with y | u
      exacts [(hk.edge y).symm, (hk'.edge u).symm]
    · rcases u with y | u
      · rw [show stopStep M B (inl y) = inl (orientedPartner D y) from
          (if_neg id).trans (if_neg (hB _))]
        exact (hk.smoothPartner y).symm
      rcases old_or_new M u with ⟨y, rfl⟩ | hn
      · have hne : ¬IsEntrance M (Prod.map M.old id y) := fun h =>
          h.1.elim (M.old_ne_crossingA y.1) (M.old_ne_crossingB y.1)
        rw [show stopStep M B (inr _) = _ from
          (if_neg hne).trans ((crossStep_old M B y).trans (if_neg (hB _))), ← orientedPartner_old]
        exact (hk'.smoothPartner _).symm
      · by_cases hin : M.IsInner u
        · rw [show stopStep M B (inr u) = inr (D'.edge u) from
            ((if_neg fun h => h.2 hin).trans (crossStep_new M B hn)).trans
              (congrArg inr (edge_of_isInner M hin).symm)]
          exact (hk'.edge u).symm
        · rw [show stopStep M B (inr u) = inr u from if_pos ⟨hn, hin⟩]
    · obtain ⟨P, Q, rfl, rfl, hQ, hc⟩ := bigonJoin_spec h
      exact (hkk _ hk.toIsColoured P Q hQ (hc _)).symm
  have h₁ := regionKey_entrance M B (isEntrance_aSlot M (.inl rfl : (1 : Fin 4) = 1 ∨ _)).1
  have h₂ := regionKey_entrance M B (isEntrance_aSlot M (.inr rfl : (2 : Fin 4) = 1 ∨ _)).1
  have key : Setoid.ker (regionKey M B) (up (aSlot M 1)) (up (aSlot M 2)) := by
    show regionKey M B _ = regionKey M B _
    rw [h₁, h₂, e]
  have h : k' (inl (M.crossingA, M.s + 1)) = k' (inl (M.crossingA, M.s + 2)) :=
    ((pieces_sup_join M B).ge.trans hle) key
  rw [colour_slot_eq hk' M.crossingA (M.s + 1), colour_slot_eq hk' M.crossingA (M.s + 2), hA] at h
  have hs := M.s_even
  revert h hs
  generalize M.s = u
  generalize k' (inl (M.crossingA, 0)) = α
  revert u α
  decide

section square

variable {xo xn : Fin D'.numCrossings}
  (hxs : xo = M.crossingA ∧ xn = M.crossingB ∨ xo = M.crossingB ∧ xn = M.crossingA)
  (hpo : D'.isPositive xo = false) (hpn : D'.isPositive xn = true)
  (hB : ∀ c, ¬IsDisorientedAt D B c) (v : Bool)
include hxs hpo hpn hB

/-- **The two composites with the saddle back have one value**, not zero, at colours for which
both surfaces of the move have one true degree. -/
theorem exists_values_bigon {k : PointColouring D} {k' : PointColouring D'}
    (hk' : IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hne : ∀ c, c = M.crossingA ∨ c = M.crossingB → k' (inl (c, 0)) ≠ k' (inl (c, 2))) {d : ℤ}
    (hf : ∀ x, x = M.crossingA ∨ x = M.crossingB →
      (stateSurface (isSeamPairing_bigonMate M B (upperState M B x)) (bigonJoin M)).HasWeight
        (stateColour k B) (stateColour k' (upperState M B x)) 1 d) :
    ∃ (_ : IsEmpty (disorientedSmoothing D B).Mark)
      (_ : IsEmpty (disorientedSmoothing D' (upperState M B xo)).Mark) (X : ℂ), X ≠ 0 ∧
      ∀ x, x = xo ∨ x = xn →
        homColour (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
          (Y := ⟨disorientedSmoothing D' (upperState M B xo), stateShift D' (upperState M B xo)⟩)
          (fun s => stateColour k B (inl s)) (fun s => stateColour k' (upperState M B xo) (inl s))
          ((bigonHom M B x GaussianInt gaussianUnitI ≫
            stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _)
              (upperState M B x) (insert xn (upperState M B xo))) (samePoint D')) ≫
            stateHom GaussianInt gaussianUnitI (isSeamPairing_crossingMate (Equiv.refl _)
              (insert xn (upperState M B xo)) (upperState M B xo)) (samePoint D')) = X := by
  have hab := M.crossingA_ne_crossingB
  have hxo : xo = M.crossingA ∨ xo = M.crossingB := hxs.imp And.left And.left
  have hxn : xn = M.crossingA ∨ xn = M.crossingB := hxs.symm.imp And.right And.right
  have hnew : ∀ c, c = M.crossingA ∨ c = M.crossingB → c = xo ∨ c = xn := fun c hc => by
    rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hc, hc.symm]
  have hswap : Equiv.swap M.crossingA M.crossingB xo = xn := by
    rcases hxs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  set O := upperState M B xo
  set N := upperState M B xn
  set T := insert xn O
  have hTN : T = insert xo N := Finset.insert_comm _ _ _
  have hdO : ∀ c, ¬IsDisorientedAt D' O c := fun c h => by
    rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
    · exact hB d ((isDisorientedAt_bigonState_old M hxo d).1 h)
    · rw [isDisorientedAt_bigonState_new M hxo hn, hpo] at h
      exact Bool.noConfusion h
  have hdN : ∀ c, IsDisorientedAt D' N c ↔ c = xo ∨ c = xn := fun c => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
      · exact absurd ((isDisorientedAt_bigonState_old M hxn d).1 h) (hB d)
      · exact hnew c hn
    · exact (isDisorientedAt_bigonState_new M hxn (h.elim (· ▸ hxo) (· ▸ hxn))).2 hpn
  have hnmem : ∀ {c y : Fin D'.numCrossings}, (c = M.crossingA ∨ c = M.crossingB) → c ≠ y →
      c ∉ insert y (B.image M.old) := fun hc hcy h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hcy h
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 h
      exact hc.elim (M.old_ne_crossingA d) (M.old_ne_crossingB d)
  have hxy : xo ≠ xn := fun e => by rw [e, hpn] at hpo; exact Bool.noConfusion hpo
  have hOT := isDisorientedAt_insert_iff (D := D') (hnmem (y := xo) hxn hxy.symm)
  have hNT : ∀ c, (IsDisorientedAt D' N c ↔ IsDisorientedAt D' T c) ↔ c ≠ xo := fun c => by
    rw [hTN]
    exact isDisorientedAt_insert_iff (D := D') (hnmem (y := xn) hxo hxy) c
  have hdT : ∀ c, IsDisorientedAt D' T c ↔ c = xn := fun c => by
    have h := hOT c
    have h' := hdO c
    tauto
  have hcT : IsDisorientedAt D' T xn := (hdT xn).2 rfl
  have : IsEmpty (StateMark D B) := ⟨fun m => hB _ m.1.2⟩
  have : IsEmpty (StateMark D' O) := ⟨fun m => hdO _ m.1.2⟩
  refine ⟨‹IsEmpty (StateMark D B)›, ‹IsEmpty (StateMark D' O)›, ?_⟩
  have hne' : ∀ {C C' : Finset (Fin D'.numCrossings)},
      (∀ c, IsDisorientedAt D' C c ∨ IsDisorientedAt D' C' c → c = xo ∨ c = xn) →
      ∀ c, IsDisorientedAt D' C c ∨ IsDisorientedAt D' C' c → k' (inl (c, 0)) ≠ k' (inl (c, 2)) :=
    fun h c hc => hne c ((h c hc).elim (· ▸ hxo) (· ▸ hxn))
  have hSO := hasWeight_saddle_of_ne hk' (hne' (C := O) (C' := T) fun c h =>
    .inr ((hdT c).1 (h.resolve_left (hdO c)))) (c := xn) hOT
  have hSN := hasWeight_saddle_of_ne hk' (hne' (C := N) (C' := T) fun c h =>
    h.elim (hdN c).1 fun h => .inr ((hdT c).1 h)) (c := xo) hNT
  have hg := hasWeight_saddle_of_ne hk' (hne' (C := T) (C' := O) fun c h =>
    .inr ((hdT c).1 (h.resolve_right (hdO c)))) (c := xn) fun c => iff_comm.trans (hOT c)
  set fO := stateSurface (isSeamPairing_bigonMate M B O) (bigonJoin M)
  set fN := stateSurface (isSeamPairing_bigonMate M B N) (bigonJoin M)
  set sO := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) O T) (samePoint D')
  set sN := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N T) (samePoint D')
  set g := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D')
  have hspO : (fO.stack sO).Spans :=
    (spans_stack_iff (spans_stateSurface _) (spans_stateSurface _)).2
    fun _ _ h => eq_false_of_isLabelledBy_saddle h
  have hspN : (fN.stack sN).Spans :=
    (spans_stack_iff (spans_stateSurface _) (spans_stateSurface _)).2
    fun _ _ h => eq_false_of_isLabelledBy_saddle h
  have hspO' : ((fO.stack sO).stack g).Spans := (spans_stack_iff hspO (spans_stateSurface _)).2
    fun _ _ h => eq_false_of_isLabelledBy_saddle h
  have hspN' : ((fN.stack sN).stack g).Spans := (spans_stack_iff hspN (spans_stateSurface _)).2
    fun _ _ h => eq_false_of_isLabelledBy_saddle h
  -- the side through the oriented state
  have hcapf : fO.IsCapped := fun m => isEmptyElim (α := StateMark D' O) m
  have hwO : (fO.stack sO).HasWeight (stateColour k B) (stateColour k' T) 1 (d + -2) := by
    have h := (hf xo hxo).stack_crossings hcapf hSO hspO
    rwa [one_mul, one_mul, Finset.prod_eq_one fun r _ => isEmptyElim (α := StateMark D' O) r] at h
  have hcapO : (fO.stack sO).IsCapped := hcapf.stack
  -- the side against the directions: each middle mark leads to a mark of the upper end
  have hvert : ∀ t (h : IsDisorientedAt D' N xn),
      stackedSeamAt fN sN (inl (inr (⟨xn, h⟩, t))) =
        stackedSeamAt fN sN (inr (inr (⟨xn, hcT⟩, t))) := fun t h =>
    (stackedSeamAt_otherCopy fN sN (inl (inr (⟨xn, h⟩, t)))).symm.trans
      (stackedSeamAt_mate_upper ((mate_stateSurface _ _ _).trans
        (crossingMate_inl_of_dis (σ := Equiv.refl _) h hcT t)))
  have hbig : ∀ t (h : IsDisorientedAt D' N xo) (h' : IsDisorientedAt D' N xn),
      stackedSeamAt fN sN (inl (inr (⟨xo, h⟩, t))) =
        stackedSeamAt fN sN (inl (inr (⟨xn, h'⟩, !t))) := fun t h h' =>
    stackedSeamAt_mate_lower ((mate_stateSurface _ _ _).trans
      ((bigonMate_inr_new h hxo t).trans (by rw [dif_pos (hswap.symm ▸ h')]; congr!)))
  have hno : ¬IsDisorientedAt D' T xo := fun h => hxy ((hdT xo).1 h)
  have hdown : ∀ t (h : IsDisorientedAt D' N xo),
      stackedSeamAt fN sN (inl (inr (⟨xo, h⟩, t))) =
        stackedSeamAt fN sN (inl (inr (⟨xo, h⟩, !t))) := fun t h =>
    (stackedSeamAt_otherCopy fN sN (inl (inr (⟨xo, h⟩, t)))).symm.trans
      ((stackedSeamAt_mate_upper ((mate_stateSurface _ _ _).trans
        (crossingMate_inl_of_not (σ := Equiv.refl _) h hno t))).trans
        (stackedSeamAt_otherCopy fN sN (inl (inr (⟨xo, h⟩, !t)))))
  have hwN : (fN.stack sN).HasWeight (stateColour k B) (stateColour k' T) 1 (d + -2) := by
    have h := (hf xn hxn).stack hSN hspN ∅ (by simp) (by simp) fun m => ?_
    · simpa using h
    obtain ⟨⟨c, hc⟩, t⟩ := m
    rcases (hdN c).1 hc with rfl | rfl
    · exact .inl ⟨inr (⟨xn, hcT⟩, !t),
        ((hbig t hc ((hdN xn).2 (.inr rfl))).trans (hvert (!t) _)).symm⟩
    · exact .inl ⟨inr (⟨c, hcT⟩, t), (hvert t hc).symm⟩
  have hcapN : (fN.stack sN).IsCapped := fun m => by
    obtain ⟨⟨c, hc⟩, t⟩ := m
    obtain rfl := (hdT c).1 hc
    refine (((fN.stack sN).seamOf_eq_iff.1 (?_ : (fN.stack sN).seamOf (inr (⟨c, hc⟩, !t)) =
      (fN.stack sN).seamOf (inr (⟨c, hc⟩, t)))).resolve_left fun e =>
        Bool.not_ne_self t (congrArg Prod.snd (Sum.inr_injective e))).symm
    have ho := (hdN xo).2 (.inl rfl)
    have hn := (hdN c).2 (.inr rfl)
    have e := hbig (!t) ho hn
    rw [Bool.not_not] at e
    show stackedSeamAt fN sN (inr (inr (⟨c, hc⟩, !t))) =
      stackedSeamAt fN sN (inr (inr (⟨c, hc⟩, t)))
    rw [← hvert (!t) hn, ← hvert t hn, ← e, ← hbig t ho hn]
    exact hdown t ho
  -- the values
  have huniq : ∀ c, IsDisorientedAt D' T c → c = xn := fun c => (hdT c).1
  have h₁ := hwO.stack_capped hcapO hg hspO' hcT huniq
  have h₂ := hwN.stack_capped hcapN hg hspN' hcT huniq
  have huO : ((fO.stack sO).stack g).IsUndotted :=
    ((isUndotted_ofLinks _ _).stack (isUndotted_ofLinks _ _)).stack (isUndotted_ofLinks _ _)
  have huN : ((fN.stack sN).stack g).IsUndotted :=
    ((isUndotted_ofLinks _ _).stack (isUndotted_ofLinks _ _)).stack (isUndotted_ofLinks _ _)
  have : IsEmpty (disorientedSmoothing D B).Mark := ‹IsEmpty (StateMark D B)›
  have : IsEmpty (disorientedSmoothing D' O).Mark := ‹IsEmpty (StateMark D' O)›
  obtain ⟨n, hn, hv₁⟩ := h₁.seamedColour_eq huO hspO'
  obtain ⟨n', hn', hv₂⟩ := h₂.seamedColour_eq huN hspN'
  obtain rfl : n' = n := by omega
  refine ⟨1 * 1 * fringeSign (stateColour k' T (inr ((⟨xn, hcT⟩, true), true))) * Complex.I ^ n',
    ?_, fun x hx => ?_⟩
  swap
  · rcases hx with rfl | rfl
    · unfold bigonHom stateHom
      exact (congrArg (homColour _ _) ((congrArg (· ≫ _) (ofSurface_comp_ofSurface _ _)).trans
        (ofSurface_comp_ofSurface _ _))).trans ((homColour_ofSurface _ _ _).trans hv₁)
    · unfold bigonHom stateHom
      exact (congrArg (homColour _ _) ((congrArg (· ≫ _) (ofSurface_comp_ofSurface _ _)).trans
        (ofSurface_comp_ofSurface _ _))).trans ((homColour_ofSurface _ _ _).trans hv₂)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero one_ne_zero) ?_)
    (zpow_ne_zero _ Complex.I_ne_zero)
  unfold fringeSign
  split <;> norm_num

end square

variable {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
  (hφ : (ReidemeisterMove.two M).IsDisorientedMoveMap φ)
  (hlt : M.crossingA < M.crossingB)
include hφ hlt

/-- The unit against the directions over a markless state. -/
theorem mapEntry_eq_sign_smul_of_markless (hB : ∀ c, ¬IsDisorientedAt D B c)
    {k : PointColouring D} {k' : PointColouring D'}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : M.AgreesOffBigon k k') {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) (hp : D'.isPositive x = true) :
    mapEntry φ B (insert x (B.image M.old)) =
      (if D'.isPositive M.crossingA = false then 1 else -1 : GaussianInt) •
        bigonHom M B x GaussianInt gaussianUnitI := by
  have hab := M.crossingA_ne_crossingB
  have hpB := isPositive_crossingB M
  obtain ⟨xo, hxoeq⟩ : ∃ xo, xo = orientedCrossing M := ⟨_, rfl⟩
  have hxo := orientedCrossing_eq_or M
  have hpo := isPositive_orientedCrossing M
  rw [← hxoeq] at hxo hpo
  have hxs : xo = M.crossingA ∧ x = M.crossingB ∨ xo = M.crossingB ∧ x = M.crossingA := by
    rw [hxoeq, orientedCrossing]
    cases hA : D'.isPositive M.crossingA <;> rcases hx with rfl | rfl <;> simp_all
  obtain ⟨k₁, k₁', d, hk₁, hk₁', hne, hf⟩ : ∃ (k₁ : PointColouring D) (k₁' : PointColouring D')
      (d : ℤ), IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) k₁ ∧
      IsColoured D' (Finset.univ.filter fun c => D'.isPositive c = false) k₁' ∧
      (∀ c, c = M.crossingA ∨ c = M.crossingB → k₁' (inl (c, 0)) ≠ k₁' (inl (c, 2))) ∧
      ∀ y, y = M.crossingA ∨ y = M.crossingB →
        (stateSurface (isSeamPairing_bigonMate M B (upperState M B y)) (bigonJoin M)).HasWeight
          (stateColour k₁ B) (stateColour k₁' (upperState M B y)) 1 d := by
    cases hA : D'.isPositive M.crossingA
    · exact ⟨_, _, 4, isColoured_lower M hB (ker_regionKey_le_turnColour M),
        isColoured_upper M hB (ker_regionKey_le_turnColour M) (turnColour_arc M hA),
        fun c hc => ne_at_new M (by simp [(turnColour_aSlot M _).1])
          (by simp [(turnColour_aSlot M _).2]) hc,
        fun y hy => hasWeight_bigonSurface_turn M hy hA hB⟩
    · have hK := strandBelow_ne M hB hk hk' hkk hA
      exact ⟨_, _, 0, isColoured_lower M hB (ker_regionKey_le_passColour M),
        isColoured_upper M hB (ker_regionKey_le_passColour M) (passColour_arc M hA hK),
        fun c hc => ne_at_new M (by simp [(passColour_aSlot M hK _).1])
          (by simp [(passColour_aSlot M hK _).2]) hc,
        fun y hy => hasWeight_bigonSurface_pass M hy hA hB hK⟩
  obtain ⟨_, _, X, hX, hval⟩ := exists_values_bigon M hxs hpo hp hB hk₁' hne hf
  -- the chain rule at the state with both new `1`-smoothings
  obtain ⟨u, hu, -⟩ := exists_unit_of_isBigonEntry M B hx (hφ.2 B _)
  obtain ⟨uo, huo, hu1⟩ := exists_unit_of_isBigonEntry M B hxo (hφ.2 B _)
  rw [hu1 hpo, Units.val_one, one_smul] at huo
  set O := upperState M B xo
  set N := upperState M B x
  set T := insert x O
  have hnmem : ∀ {c y : Fin D'.numCrossings}, (c = M.crossingA ∨ c = M.crossingB) → c ≠ y →
      c ∉ insert y (B.image M.old) := fun hc hcy h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hcy h
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
      exact hc.elim (M.old_ne_crossingA e) (M.old_ne_crossingB e)
  have hxy : xo ≠ x := fun e => by rw [e, hp] at hpo; exact Bool.noConfusion hpo
  have hTN : T = insert xo N := Finset.insert_comm _ _ _
  have heO : IsEdge O T := ⟨Finset.subset_insert _ _,
    Finset.card_insert_of_notMem (hnmem hx hxy.symm)⟩
  have heN : IsEdge N T := by
    rw [hTN]
    exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem (hnmem hxo hxy)⟩
  have hchain : mapEntry φ B O ≫ edgeMap gaussianUnitI D' O T +
      mapEntry φ B N ≫ edgeMap gaussianUnitI D' N T = 0 := by
    have e := (isBigonSupported_of_isDisorientedMoveMap M hφ).add_eq_zero B
    have hT : T = insert M.crossingA (insert M.crossingB (B.image M.old)) := by
      rcases hxs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [T, O, h₁, h₂]
      exact Finset.insert_comm _ _ _
    rw [← hT] at e
    rcases hxs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · subst h₁; subst h₂
      exact e
    · subst h₁; subst h₂
      rw [add_comm]
      exact e
  have hdO : ∀ c, ¬IsDisorientedAt D' O c := fun c hc => by
    rcases eq_old_or_new M c with ⟨e, rfl⟩ | hn
    · exact hB e ((isDisorientedAt_bigonState_old M hxo e).1 hc)
    · rw [isDisorientedAt_bigonState_new M hxo hn, hpo] at hc
      exact Bool.noConfusion hc
  have hsO : edgeSign D' O T = 1 := by
    rw [edgeSign_insert_eq (hnmem hx hxy.symm),
      Finset.filter_eq_empty_iff.2 fun c _ hc => hdO c hc.2]
    rfl
  have hsN : edgeSign D' N T = if D'.isPositive M.crossingA = false then -1 else 1 := by
    rw [hTN, edgeSign_insert_eq (hnmem hxo hxy)]
    have hdN : ∀ c, IsDisorientedAt D' N c ↔ c = M.crossingA ∨ c = M.crossingB := fun c => by
      refine ⟨fun h => ?_, fun h => (isDisorientedAt_bigonState_new M hx h).2 hp⟩
      rcases eq_old_or_new M c with ⟨e, rfl⟩ | hn
      · exact absurd ((isDisorientedAt_bigonState_old M hx e).1 h) (hB e)
      · exact hn
    cases hA : D'.isPositive M.crossingA
    · rw [show xo = M.crossingA from hxoeq.trans (if_neg (by simp [hA])),
        show (Finset.univ.filter fun c => M.crossingA < c ∧ IsDisorientedAt D' N c) =
          {M.crossingB} from Finset.ext fun c => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdN, Finset.mem_singleton]
            exact ⟨fun ⟨hc, hc'⟩ => hc'.resolve_left hc.ne', fun e => ⟨e.symm ▸ hlt, .inr e⟩⟩]
      rfl
    · rw [show xo = M.crossingB from hxoeq.trans (if_pos hA),
        show (Finset.univ.filter fun c => M.crossingB < c ∧ IsDisorientedAt D' N c) = ∅ from
          Finset.filter_eq_empty_iff.2 fun c _ hc => ((hdN c).1 hc.2).elim
            (fun e => (e ▸ hc.1).asymm hlt) fun e => lt_irrefl _ (e ▸ hc.1)]
      rfl
  rw [hu, huo, edgeMap_eq_smul heO, edgeMap_eq_smul heN, Linear.comp_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul] at hchain
  have hv := congrArg (homColour (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
    (Y := ⟨disorientedSmoothing D' O, stateShift D' O⟩) (fun s => stateColour k₁ B (inl s))
    (fun s => stateColour k₁' O (inl s))) (congrArg (· ≫ stateHom GaussianInt gaussianUnitI
      (isSeamPairing_crossingMate (Equiv.refl _) T O) (samePoint D')) hchain)
  simp only [Preadditive.add_comp, Linear.smul_comp, Limits.zero_comp] at hv
  rw [_root_.map_add, _root_.map_zero, homColour_smul, homColour_smul, hval _ (.inl rfl),
    hval _ (.inr rfl), ← add_mul, ← _root_.map_add, mul_eq_zero, GaussianInt.toComplex_eq_zero,
    or_iff_left hX, hsO, hsN] at hv
  rw [hu]
  congr 1
  split_ifs at hv ⊢ with hA <;> push_cast at hv
  · linear_combination -hv
  · linear_combination hv

omit hφ in
/-- With the new crossings last an old edge keeps its sign at both states of the move. -/
theorem edgeSign_bigonState_last (hlast : ∀ c, M.old c < M.crossingA) {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) {c : Fin D.numCrossings} (hc : c ∉ B) :
    edgeSign D' (insert x (B.image M.old)) (insert x ((insert c B).image M.old)) =
      edgeSign D B (insert c B) := by
  rw [Finset.image_insert, Finset.insert_comm,
    edgeSign_insert_eq fun h => hc ((old_mem_bigonState_iff M hx c).1 h), edgeSign_insert_eq hc]
  have hset : (Finset.univ.filter fun y => M.old c < y ∧
        IsDisorientedAt D' (insert x (B.image M.old)) y) =
      (Finset.univ.filter fun d => c < d ∧ IsDisorientedAt D B d).image M.old ∪
        if D'.isPositive x = true then {M.crossingA, M.crossingB} else ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    rcases eq_old_or_new M y with ⟨d, rfl⟩ | hn
    · have hmem : M.old d ∉ (if D'.isPositive x = true then {M.crossingA, M.crossingB} else ∅ :
          Finset (Fin D'.numCrossings)) := by
        split_ifs <;> simp [M.old_ne_crossingA, M.old_ne_crossingB]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact .inl ⟨d, ⟨h₁, (isDisorientedAt_bigonState_old M hx d).1 h₂⟩, rfl⟩
      · rintro (⟨d', ⟨h₁, h₂⟩, e⟩ | h)
        · obtain rfl := M.old_injective e
          exact ⟨h₁, (isDisorientedAt_bigonState_old M hx d').2 h₂⟩
        · exact absurd h hmem
    · rw [isDisorientedAt_bigonState_new M hx hn]
      have hold : ∀ d, M.old d ≠ y := fun d e =>
        hn.elim (fun h => M.old_ne_crossingA d (e.trans h))
          fun h => M.old_ne_crossingB d (e.trans h)
      constructor
      · rintro ⟨-, hp⟩
        exact .inr (by rw [if_pos hp]; simpa using hn)
      · rintro (⟨d, -, e⟩ | h)
        · exact absurd e (hold d)
        · split_ifs at h with hp
          · exact ⟨hn.elim (· ▸ hlast c) (· ▸ (hlast c).trans hlt), hp⟩
          · simp at h
  rw [hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ M.old_injective]
  · split_ifs
    · rw [Finset.card_pair M.crossingA_ne_crossingB, pow_add]
      simp
    · rw [Finset.card_empty, add_zero]
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hy
    split_ifs at hy' <;> simp [M.old_ne_crossingA, M.old_ne_crossingB] at hy'

omit hφ in
/-- With the new crossings last the surfaces of the move commute with the old edges. -/
theorem bigonHom_comp_edgeMap_last (hlast : ∀ c, M.old c < M.crossingA) {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) {c : Fin D.numCrossings} (hc : c ∉ B) :
    bigonHom M B x GaussianInt gaussianUnitI ≫ edgeMap gaussianUnitI D'
        (insert x (B.image M.old)) (insert x ((insert c B).image M.old)) =
      edgeMap gaussianUnitI D B (insert c B) ≫
        bigonHom M (insert c B) x GaussianInt gaussianUnitI := by
  have he : IsEdge B (insert c B) :=
    ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hc⟩
  have he' : IsEdge (insert x (B.image M.old)) (insert x ((insert c B).image M.old)) := by
    rw [Finset.image_insert, Finset.insert_comm]
    exact ⟨Finset.subset_insert _ _,
      Finset.card_insert_of_notMem fun h => hc ((old_mem_bigonState_iff M hx c).1 h)⟩
  rw [edgeMap, edgeMap, if_pos he, if_pos he', edgeSign_bigonState_last M hlt hlast hx hc,
    Linear.smul_comp, Linear.comp_smul]
  refine congrArg (_ • ·) ?_
  have hchi := fun A => eulerChar_bigonSurface M A hx
  cases hs : D.isPositive c
  · exact (isVerticalChange_bigonMate M hx (B := insert c B) (C := B) (c := c)
      (by simp [IsDisorientedAt, hs]) (by simp [IsDisorientedAt, hs, hc])
      fun d hd => by simp [hd]).stateHom_comp_edge_symm ((hchi _).trans (hchi _).symm)
  · exact (isVerticalChange_bigonMate M hx (B := B) (C := insert c B) (c := c)
      (by simp [IsDisorientedAt, hs, hc]) (by simp [IsDisorientedAt, hs])
      fun d hd => by simp [hd]).stateHom_comp_edge ((hchi _).trans (hchi _).symm)

/-- **The unit of a map of a second move against the directions**, the new crossings being last:
one if the first is negative and minus one if it is positive. -/
theorem mapEntry_eq_sign_smul {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
    {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'} {k : PointColouring D}
    {k' : PointColouring D'} (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkeep : (ReidemeisterMove.two M).KeepsColours k k') (hlast : ∀ c, M.old c < M.crossingA)
    {x : Fin D'.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB)
    (hp : D'.isPositive x = true) (B : Finset (Fin D.numCrossings)) :
    mapEntry φ B (insert x (B.image M.old)) =
      (if D'.isPositive M.crossingA = false then 1 else -1 : GaussianInt) •
        bigonHom M B x GaussianInt gaussianUnitI := by
  choose u hu using fun A => exists_unit_of_isBigonEntry M A hx (hφ.2 A _)
  obtain ⟨⟨φ₀, hφ₀, -⟩, -⟩ :=
    (ReidemeisterMove.two M).exists_isFormalMoveMap GaussianInt hD hD'
  have hstep : ∀ A a, a ∉ A → (u (insert a A) : GaussianInt) = u A := fun A a ha => by
    obtain ⟨w, hw⟩ := FormalComparison.IsColouredAt.exists_unit_bigon (M := M) (by decide) hk hk'
      hkeep (hκ (insert a A)) hx (hκ' _) (eulerChar_bigonSurface M (insert a A) hx)
    have e := (isBigonSupported_of_isDisorientedMoveMap M hφ).comp_edgeMap_eq (B := A) (c := a) x hx
    rw [(hu A).1, (hu (insert a A)).1, Linear.smul_comp,
      bigonHom_comp_edgeMap_last M hlt hlast hx ha, Linear.comp_smul] at e
    refine (sub_eq_zero.1 ((κ.eq_zero_of_smul_bigon M κ' (fun c hc => by simpa using hc)
      hφ₀ A hx _).2 a ha ?_)).symm
    rw [hw, Linear.comp_smul, smul_comm, sub_smul, e, sub_self, smul_zero]
  have hconst : ∀ A, (u A : GaussianInt) = u ∅ := fun A => by
    induction A using Finset.induction_on with
    | empty => rfl
    | insert a A ha ih => rw [hstep A a ha, ih]
  set B₀ := Finset.univ.filter fun c => D.isPositive c = false
  have hB₀ : ∀ c, ¬IsDisorientedAt D B₀ c := fun c => by
    cases hc : D.isPositive c <;> simp [IsDisorientedAt, B₀, hc]
  have e := mapEntry_eq_sign_smul_of_markless M hφ hlt hB₀ hk hk' hkeep hx hp
  obtain ⟨w, hw⟩ := FormalComparison.IsColouredAt.exists_unit_bigon (M := M) (by decide) hk hk'
    hkeep (hκ B₀) hx (hκ' _) (eulerChar_bigonSurface M B₀ hx)
  have h0 : (u B₀ : GaussianInt) = if D'.isPositive M.crossingA = false then 1 else -1 := by
    refine sub_eq_zero.1 ((κ.eq_zero_of_smul_bigon M κ' (fun c hc => by simpa using hc)
      hφ₀ B₀ hx _).1 ?_)
    rw [hw, Linear.smul_comp, smul_comm, ← Linear.smul_comp, sub_smul, ← (hu B₀).1, e, sub_self,
      Limits.zero_comp, smul_zero]
  rw [(hu B).1, hconst, ← hconst B₀, h0]

/-- The same unit at any of the two states against the directions, with any seams of the move. -/
theorem mapEntry_eq_sign_smul_of_isDisorientedAt {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar}
    {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
    {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'} {k : PointColouring D}
    {k' : PointColouring D'} (hκ : ∀ B, κ.IsColouredAt k B) (hκ' : ∀ B, κ'.IsColouredAt k' B)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkeep : (ReidemeisterMove.two M).KeepsColours k k') (hlast : ∀ c, M.old c < M.crossingA)
    {B' : Finset (Fin D'.numCrossings)}
    (hB' : B' = insert M.crossingB (B.image M.old) ∨ B' = insert M.crossingA (B.image M.old))
    (hd : IsDisorientedAt D' B' M.crossingA)
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (hv : IsVerticalOn M.old Set.univ mate) (hc : IsBigonCap M.crossingA M.crossingB mate) :
    mapEntry φ B B' = (if D'.isPositive M.crossingA = false then 1 else -1 : GaussianInt) •
      stateHom GaussianInt gaussianUnitI hm (bigonJoin M) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, (x = M.crossingA ∨ x = M.crossingB) ∧
      B' = insert x (B.image M.old) :=
    hB'.elim (fun e => ⟨_, .inr rfl, e⟩) fun e => ⟨_, .inl rfl, e⟩
  obtain rfl := eq_bigonMate M B hx hm hv hc
  exact mapEntry_eq_sign_smul M hφ hlt hκ hκ' hk hk' hkeep hlast hx
    ((isDisorientedAt_bigonState_new M hx (.inl rfl)).1 hd) B

end Canon.ClarkMorrisonWalker

end
