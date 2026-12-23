/-
Pair stretches in which the pair slides over a crossing, in the other configuration.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.TwinSymm
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.ThirdMove

/-!
# Slides of the pair in the other configuration

If the apex of a third move of the other configuration is reversed and the two other corners are
not, the switched move is a third move of the first configuration, and the reversed pair is a third
move with a switched apex read backwards.  So such a move is a pair stretch.

## Main results

* `LinkHomology.ReidemeisterThreeData.exists_isApexStep_exchanged_mirror`;
* `LinkHomology.Twin.IsThreeStep.isDrawnOver_exchanged_mirrorRight`;
* `LinkCobordism.hasPairStretch_mirrorThree`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Sum (inl inr)

namespace LinkHomology.ReidemeisterThreeData

open Twin

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin D'.numCrossings → Bool}

/-- Complements taken in a bijective image and carried back are complements. -/
private theorem mem_map_compl_iff {α β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (s : Finset α) (c : α) : c ∈ ((s.map e.toEmbedding)ᶜ).map e.symm.toEmbedding ↔ c ∉ s := by
  simp

/-- **A third move of the other configuration with its apex switched and `a` and `b` not is, read
backwards, a third move with a switched apex**: the switched move is of the first configuration. -/
theorem exists_isApexStep_exchanged_mirror (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hc : M.crossingC ∈ T) (ha : M.crossingA ∉ T) (hb : M.crossingB ∉ T)
    (harc : ∀ x, M.samePlace x ∈ T' ↔ x ∈ T)
    (hodd : ∀ x : Fin D.mirror.numCrossings, x ∈ T →
      odd' (M.samePlace x) = (odd x ^^ decide (x = M.crossingC))) :
    ∃ M₂ : ReidemeisterThreeData
        ((D.switchSet T).renumber (m := D.numCrossings)
          (Equiv.swap M.crossingA M.crossingB))
        ((D'.switchSet T').renumber (m := D'.numCrossings)
          (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))),
      IsApexStep (exchanged D T odd M.crossingA M.crossingB).symm
        (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)).symm M₂ M ∧
      ∃ o o', IsThreeStep
        ((exchanged D T odd M.crossingA M.crossingB).symm.mirrorRight o).symm
        ((exchanged D' T' odd' (M.samePlace M.crossingA)
          (M.samePlace M.crossingB)).symm.mirrorRight o').symm M M₂ := by
  set τ := exchanged D T odd M.crossingA M.crossingB
  set τ' := exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)
  let o : Fin ((D.switchSet T).renumber (m := D.numCrossings)
      (Equiv.swap M.crossingA M.crossingB)).numCrossings → Bool := fun x =>
    decide ((τ.crossing.symm x).val = M.crossingA.val)
  let o' : Fin ((D'.switchSet T').renumber (m := D'.numCrossings)
      (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).numCrossings → Bool :=
    fun y => decide ((τ'.crossing.symm y).val = (M.samePlace M.crossingA).val)
  let k : Fin D.numCrossings → Fin 4 := fun c => mirrorShift D c - D.switchTurn T c
  let k' : Fin D'.numCrossings → Fin 4 := fun c => mirrorShift D' c - D'.switchTurn T' c
  have hτ : (τ.symm.mirrorRight o).symm.IsTurning k := by
    refine Eq.mp (congrArg (IsTurning _) (funext fun c => ?_))
      ((isTurning_exchanged T odd M.crossingA M.crossingB).symm.mirrorRight (o := o)).symm
    exact (congrArg (fun z => -(- -D.switchTurn T z - mirrorShift D z))
      (τ.crossing.symm_apply_apply c)).trans ((neg_sub _ _).trans (congrArg _ (neg_neg _)))
  have hτ' : (τ'.symm.mirrorRight o').symm.IsTurning k' := by
    refine Eq.mp (congrArg (IsTurning _) (funext fun c => ?_))
      ((isTurning_exchanged T' odd' (M.samePlace M.crossingA)
        (M.samePlace M.crossingB)).symm.mirrorRight (o := o')).symm
    exact (congrArg (fun z => -(- -D'.switchTurn T' z - mirrorShift D' z))
      (τ'.crossing.symm_apply_apply c)).trans ((neg_sub _ _).trans (congrArg _ (neg_neg _)))
  have par : ∀ c : Fin D.numCrossings, (k c : ℕ) % 2 = if c ∈ T then 0 else 1 := fun c => by
    have key : ∀ (q : Bool) (t : Fin 4),
        (((if q then 3 else 1) - t : Fin 4) : ℕ) % 2 = 1 - ((-t : Fin 4) : ℕ) % 2 := by decide
    show ((mirrorShift D c - D.switchTurn T c : Fin 4) : ℕ) % 2 = _
    rw [mirrorShift, key, LinkDiagram.neg_switchTurn_parity]
    split_ifs <;> rfl
  have hk : ∀ x, k' (M.samePlace x) = k (Equiv.swap M.crossingA M.crossingB x) := by
    intro x
    have e := M.isPositive_eq (Equiv.swap M.crossingA M.crossingB x)
    rw [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1)
      (Equiv.swap M.crossingA M.crossingB x) = x from Equiv.swap_apply_self _ _ x] at e
    replace e : D'.isPositive (M.samePlace x) =
      D.isPositive (Equiv.swap M.crossingA M.crossingB x) := Bool.not_inj e
    have hmem : M.samePlace x ∈ T' ↔ Equiv.swap M.crossingA M.crossingB x ∈ T := by
      refine (harc x).trans ?_
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> simp [*]
    exact congrArg₂ (· - ·) (congrArg (fun p : Bool => if p then (3 : Fin 4) else 1) e)
      (LinkDiagram.switchTurn_congr hmem e)
  have hT : ∀ c : Fin D.numCrossings, c ∈ (τ.symm.mirrorRight o).symm.arc ↔ c ∉ T :=
    fun c => mem_map_compl_iff τ.crossing T c
  have hT' : ∀ c : Fin D'.numCrossings, c ∈ (τ'.symm.mirrorRight o').symm.arc ↔ c ∉ T' :=
    fun c => mem_map_compl_iff τ'.crossing T' c
  have ho : ∀ x, (τ.symm.mirrorRight o).symm.odd x = decide (x.val = M.crossingA.val) :=
    fun x => congrArg (fun z : Fin D.numCrossings => decide (z.val = M.crossingA.val))
      (τ.crossing.symm_apply_apply x)
  have ho' : ∀ y, (τ'.symm.mirrorRight o').symm.odd y =
      decide (y.val = (M.samePlace M.crossingA).val) :=
    fun y => congrArg
      (fun z : Fin D'.numCrossings => decide (z.val = (M.samePlace M.crossingA).val))
      (τ'.crossing.symm_apply_apply y)
  obtain ⟨M₂, h⟩ := hτ.exists_isThreeStep hτ' M hk ((par _).trans (if_neg ha))
    ((par _).trans (if_neg hb)) ((par _).trans (if_pos hc)) M.three_le
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    (Equiv.swap_apply_of_ne_of_ne M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm)
    (fun x => congrArg Fin.val (M.samePlace_injective.swap_apply _ _ x)) ((hT _).2 ha)
    ((hT _).2 hb) (fun e => (hT _).1 e hc)
    (fun x => (hT' _).trans ((not_congr (harc x)).trans (hT x).symm))
    (fun x _ => (ho' _).trans ((decide_eq_decide.2 (Fin.val_inj.trans
      (M.samePlace_injective.eq_iff.trans Fin.val_inj.symm))).trans (ho x).symm))
    (fun e => M.crossing_ne.1 (Fin.ext ((decide_eq_decide.1 ((ho _).symm.trans (e.trans (ho _)))).1
      rfl).symm))
  refine ⟨M₂, ⟨⟨o, o', h.of_symm⟩, fun x hx => ?_⟩, o, o', h⟩
  obtain ⟨y, rfl⟩ : ∃ y : Fin D.mirror.numCrossings, τ.crossing y = x := τ.crossing.surjective x
  have hy : y ∈ T := (Finset.mem_map' τ.crossing.toEmbedding).1 hx
  have e : M₂.samePlace (τ.crossing y) = τ'.crossing (M.samePlace y) :=
    (h.crossing_samePlace y).symm
  have hd : decide (τ.crossing y = M₂.crossingC) = decide (y = M.crossingC) :=
    decide_eq_decide.2 ⟨fun e' => τ.crossing.injective (e'.trans h.crossing_crossingC.symm),
      fun e' => e' ▸ h.crossing_crossingC⟩
  simp only [Twin.symm, Function.comp_apply, e, hd]
  exact (congrArg τ'.odd (τ'.crossing.symm_apply_apply _)).trans ((hodd y hy).trans
    (congrArg (· ^^ decide (y = M.crossingC))
      (congrArg τ.odd (τ.crossing.symm_apply_apply y)).symm))

end LinkHomology.ReidemeisterThreeData

namespace LinkHomology.Twin

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin D'.numCrossings → Bool}

/-- A slot of an exchanged twin is the place of a slot of the mirror image. -/
private theorem exists_slot {a b : Fin D.numCrossings}
    (o : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings → Bool)
    (y : Fin ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap a b)).numCrossings ×
      Fin 4) :
    ∃ z : Fin D.numCrossings × Fin 4,
      ((exchanged D T odd a b).symm.mirrorRight o).symm.point (inl z) = inl y ∧
        (exchanged D T odd a b).crossing z.1 = y.1 ∧
        (exchanged D T odd a b).point (inl (D.rotateSlots (mirrorShift D) z)) = inl y := by
  obtain ⟨x, hx, hc⟩ := exists_point_exchanged (odd := odd) (T := T) (a := a) (b := b) y
  have hz : D.rotateSlots (mirrorShift D) ((D.rotateSlots (mirrorShift D)).symm x) = x :=
    Equiv.apply_symm_apply _ _
  refine ⟨(D.rotateSlots (mirrorShift D)).symm x, ?_, hc, by rw [hz]; exact hx⟩
  show (exchanged D T odd a b).point
    (inl (D.rotateSlots (mirrorShift D) ((D.rotateSlots (mirrorShift D)).symm x))) = _
  rw [hz]
  exact hx

variable {L L' N N' : Link} {V : D.Drawing L} {V' : D'.Drawing L'} {O : Set (ℝ × ℝ)}
  (S : V.Switching T N) (S' : V'.Switching T' N')

/-- **The switched move of a third move of the other configuration is made where the move is.** -/
theorem IsThreeStep.isDrawnOver_exchanged_mirrorRight
    {M : ReidemeisterThreeData D.mirror D'.mirror}
    {M₂ : ReidemeisterThreeData
      ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
      ((D'.switchSet T').renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB)))}
    {o : Fin ((D.switchSet T).renumber (m := D.numCrossings)
      (Equiv.swap M.crossingA M.crossingB)).numCrossings → Bool}
    {o' : Fin ((D'.switchSet T').renumber (m := D'.numCrossings)
      (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).numCrossings → Bool}
    (ht : IsThreeStep ((exchanged D T odd M.crossingA M.crossingB).symm.mirrorRight o).symm
      ((exchanged D' T' odd' (M.samePlace M.crossingA)
        (M.samePlace M.crossingB)).symm.mirrorRight o').symm M M₂)
    (hV : (ReidemeisterMove.mirrorThree M).IsDrawnOver V V' O)
    (himage : N.image \ cylinderOver O = N'.image \ cylinderOver O)
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2) :
    (ReidemeisterMove.three M₂).IsDrawnOver
      (S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
      (S'.drawing.renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))) O := by
  rw [M.isDrawnOver_mirrorThree_iff] at hV
  obtain ⟨hagree, hold, hnew, hold', hnew'⟩ := hV
  refine M₂.isDrawnOver_three_iff.2 ⟨agreesOutside_exchanged (odd := odd) (odd' := odd') S S' hagree
    himage hpoint ?_ ?_ fun c => (ht.crossing_samePlace c).symm, fun y hy => ?_, fun y hy => ?_,
    fun y h₁ h₂ => ?_, fun y h₁ h₂ => ?_⟩
  · exact apply_mem_triple_iff (exchanged D T odd M.crossingA M.crossingB).crossing.injective
      ht.crossing_crossingA ht.crossing_crossingB ht.crossing_crossingC
  · exact apply_mem_triple_iff (exchanged D' T' odd' _ _).crossing.injective
      ((ht.crossing_samePlace _).trans (congrArg _ ht.crossing_crossingA))
      ((ht.crossing_samePlace _).trans (congrArg _ ht.crossing_crossingB))
      ((ht.crossing_samePlace _).trans (congrArg _ ht.crossing_crossingC))
  · obtain ⟨z, hz, -, hrot⟩ := exists_slot (odd := odd) (T := T) o y
    exact (edgeInside_exchanged S hrot O).2 (hold z ((ht.isSidePoint_iff _).1 (hz ▸ hy)))
  · obtain ⟨z, hz, -, hrot⟩ := exists_slot (odd := odd') (T := T') o' y
    exact (edgeInside_exchanged S' hrot O).2 (hnew z ((ht.isSlidSidePoint_iff _).1 (hz ▸ hy)))
  · obtain ⟨z, hz, hc, hrot⟩ := exists_slot (odd := odd) (T := T) o y
    replace h₁ : V.crossingPoint z.1 ∈ O := (congrArg (· ∈ O) ((congrArg _ hc.symm).trans
      (crossingPoint_exchanged (odd := odd) S M.crossingA M.crossingB z.1))).mp h₁
    exact hz ▸ (ht.isSidePoint_iff _).2 (hold' z h₁ ((edgeInside_exchanged S hrot _).1 h₂))
  · obtain ⟨z, hz, hc, hrot⟩ := exists_slot (odd := odd') (T := T') o' y
    replace h₁ : V'.crossingPoint z.1 ∈ O := (congrArg (· ∈ O) ((congrArg _ hc.symm).trans
      (crossingPoint_exchanged (odd := odd') S' (M.samePlace M.crossingA)
        (M.samePlace M.crossingB) z.1))).mp h₁
    exact hz ▸ (ht.isSlidSidePoint_iff _).2 (hnew' z h₁ ((edgeInside_exchanged S' hrot _).1 h₂))

end LinkHomology.Twin

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t m m' t' : ℝ}
  {D E : LinkDiagram} {L L' N N' L₀ N₀ L₁ N₁ : Link} {V : D.Drawing L} {W : E.Drawing L'}
  {V₀ : D.Drawing L₀} {W₁ : E.Drawing L₁}
  {U : Finset (Fin D.numCrossings)} {U' : Finset (Fin E.numCrossings)} {S : V.Switching U N}
  {S' : W.Switching U' N'} {S₀ : V₀.Switching U N₀} {S₁ : W₁.Switching U' N₁}
  {odd : Fin D.numCrossings → Bool} {odd' : Fin E.numCrossings → Bool}
  {q : ℝ × ℝ} {radius : ℝ}

/-- **A third move of the other configuration with the reversed apex is a pair stretch**, the
parity changing at the apex. -/
theorem hasPairStretch_mirrorThree {M : ReidemeisterThreeData D.mirror E.mirror}
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V W (openRoundDisc q radius))
    (hp : T.IsLocalIsotopyPiece m m' L L' (openRoundDisc q radius))
    (hp' : T'.IsLocalIsotopyPiece m m' N N' (openRoundDisc q radius))
    (himage : N.image \ cylinderOver (openRoundDisc q radius) =
      N'.image \ cylinderOver (openRoundDisc q radius))
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (p' : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ openRoundDisc q radius → L.curve p.1 p.2 = L'.curve p'.1 p'.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component p'.1) p'.2)
    (htm : t < m) (hmm : m < m') (hmt : m' < t') (hstart : T.IsSliceAt m L)
    (hstart' : T'.IsSliceAt m N)
    (hend : T.IsSliceAt m' L') (hend' : T'.IsSliceAt m' N')
    (hend₁ : T.IsSliceAt t' L₁) (hend₁' : T'.IsSliceAt t' N₁)
    (hr₀ : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t m V₀ V)
    (hr₀' : (MovieStep.relabel ((D.switchSet U).renumberRelabelling (m := D.numCrossings)
      (Equiv.swap M.crossingA M.crossingB))).IsSweptOut T' t m S₀.drawing
        (S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB)))
    (hr₁ : (MovieStep.relabel E.identityRelabelling).IsSweptOut T m' t' W W₁)
    (hr₁' : (MovieStep.relabel ((E.switchSet U').renumberRelabellingBack (m := E.numCrossings)
      (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB)))).IsSweptOut T' m' t'
        (S'.drawing.renumber (m := E.numCrossings)
          (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))) S₁.drawing)
    (hc : M.crossingC ∈ U)
    (ha : M.crossingA ∉ U) (hb : M.crossingB ∉ U) (hU : ∀ x, M.samePlace x ∈ U' ↔ x ∈ U)
    (hodd : ∀ x : Fin D.mirror.numCrossings, x ∈ U →
      odd' (M.samePlace x) = (odd x ^^ decide (x = M.crossingC))) :
    HasPairStretch T T' t t' S₀ S₁ odd odd' := by
  obtain ⟨M₂, hM, o, o', ht⟩ := M.exists_isApexStep_exchanged_mirror hc ha hb hU hodd
  obtain ⟨φ, G, φ₂, G', ⟨hφ, -, hG, hGe⟩, ⟨hφ', -, hG', hGe'⟩, hpair⟩ :=
    hM.exists_isPairTwinMap (k := ℤ)
      (hD := (S.drawing.renumber (m := D.numCrossings) _).isPlanar_ofLinkDiagram)
      (hD' := (S'.drawing.renumber (m := E.numCrossings) _).isPlanar_ofLinkDiagram)
      (hE := V.isPlanar_ofLinkDiagram) (hE' := W.isPlanar_ofLinkDiagram)
  exact hasPairStretch_of_step (step := .move (.mirrorThree M)) (step' := .move (.three M₂))
    trivial trivial htm hmm hmt hstart hstart' hend hend' hend₁
    hend₁' hr₀ hr₀' hr₁ hr₁' ⟨q, radius, hp, hm⟩
    ⟨q, radius, hp', ht.isDrawnOver_exchanged_mirrorRight S S' hm himage hpoint⟩
    ⟨hG', φ₂, hφ', hGe'⟩ ⟨hG, φ, hφ, hGe⟩ hpair.of_symm

end LinkCobordism

end Canon

end
