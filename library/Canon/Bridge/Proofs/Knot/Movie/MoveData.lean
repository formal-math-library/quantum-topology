import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RestingCrossings
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Side
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TriangleData
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# First and third moves from lists of crossings

Lists of the crossings of a moving link at two times that differ by a loop, or by the corners of a
triangle, with the changed parts over a set, give drawings at the two times that differ by a first
or a third move over the set.

## Main results

* `Canon.CurveFamily.exists_isDrawnOver_one`, `Canon.CurveFamily.exists_isDrawnOver_three`.
-/

noncomputable section

open Set Function

namespace Canon

open LinkHomology

/-- Any three different elements can be numbered last, in their order. -/
private theorem exists_cornerNumbering {C : Type*} [Fintype C] [DecidableEq C] {t : Fin 3 → C}
    (ht : Injective t) :
    ∃ (n : ℕ) (h3 : 3 ≤ n) (e : Fin n ≃ C), ∀ k, e (lastThreeCrossing h3 k) = t k := by
  let rest : {d : C // d ∉ Set.range t} ≃ Fin (Fintype.card {d : C // d ∉ Set.range t}) :=
    Fintype.equivFin _
  refine ⟨_ + 3, Nat.le_add_left 3 _, (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans
    ((Equiv.sumCongr (Equiv.ofInjective t ht) rest.symm).trans
      (Equiv.sumCompl fun d => d ∈ Set.range t)), fun k => ?_⟩
  have hk : lastThreeCrossing (Nat.le_add_left 3 (Fintype.card {d : C // d ∉ Set.range t})) k =
      Fin.natAdd _ k := Fin.ext (by simp [lastThreeCrossing])
  simp [hk]

/-- The drawings put each crossing of the triangle of a third move and the crossing of the same two
strands after it at a pair of points in `T`; of the other moves nothing is asked. -/
def LinkHomology.ReidemeisterMove.PairsPlaces {D D' : LinkDiagram} {L L' : Link}
    (m : ReidemeisterMove D D') (V : D.Drawing L) (V' : D'.Drawing L')
    (T : Set ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  match m with
  | .one _ | .two _ => True
  | .three M => ∀ k, (k = M.crossingA ∨ k = M.crossingB ∨ k = M.crossingC) →
      (V.crossingPoint k, V'.crossingPoint
        (M.samePlace (Equiv.swap M.crossingA M.crossingB k))) ∈ T
  | .mirrorThree M =>
      let a : Fin D.numCrossings := M.crossingA
      let b : Fin D.numCrossings := M.crossingB
      let c : Fin D.numCrossings := M.crossingC
      ∀ k, (k = a ∨ k = b ∨ k = c) →
        (V.crossingPoint k, V'.crossingPoint (M.samePlace (Equiv.swap a b k))) ∈ T

/-- Pairing in a set is pairing in every larger one. -/
theorem LinkHomology.ReidemeisterMove.PairsPlaces.mono {D D' : LinkDiagram} {L L' : Link}
    {m : ReidemeisterMove D D'} {V : D.Drawing L} {V' : D'.Drawing L'}
    {T T' : Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : m.PairsPlaces V V' T) (hT : T ⊆ T') :
    m.PairsPlaces V V' T' := by
  cases m
  exacts [trivial, trivial, fun k hk => hT (h k hk), fun k hk => hT (h k hk)]

/-- Pairing depends only on the places of the crossings. -/
theorem LinkHomology.ReidemeisterMove.PairsPlaces.congr {D D' : LinkDiagram} {L L' M M' : Link}
    {m : ReidemeisterMove D D'} {V : D.Drawing L} {V' : D'.Drawing L'} {W : D.Drawing M}
    {W' : D'.Drawing M'} {T : Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : m.PairsPlaces V V' T)
    (hW : ∀ k, W.crossingPoint k = V.crossingPoint k)
    (hW' : ∀ k, W'.crossingPoint k = V'.crossingPoint k) : m.PairsPlaces W W' T := by
  cases m
  exacts [trivial, trivial, fun k hk => by rw [hW, hW']; exact h k hk,
    fun k hk => Eq.subst (motive := (· ∈ T)) (Prod.ext (hW _).symm (hW' _).symm) (h k hk)]

namespace CurveFamily

variable {F : CurveFamily}

/-- The free circles of a link before a loop is put on a component can be numbered as those after,
followed by that component if it was free. -/
private theorem exists_freeNumbering {n m' : ℕ} {A B : Fin n → Prop} (i₀ : Fin n)
    (hB : ∀ i, B i ↔ A i ∧ i ≠ i₀) (τ : Fin m' ≃ {i // B i}) :
    ∃ (m : ℕ) (σ : Fin m ≃ {i // A i}), ∀ k : Fin m,
      if h : (k : ℕ) < m' then (σ k).1 = (τ ⟨k, h⟩).1 else (σ k).1 = i₀ := by
  classical
  by_cases hA : A i₀
  · let e : Option {i // B i} ≃ {i // A i} :=
      { toFun := fun o => o.elim ⟨i₀, hA⟩ fun i => ⟨i.1, ((hB _).1 i.2).1⟩
        invFun := fun i => if h : i.1 = i₀ then none else some ⟨i.1, (hB _).2 ⟨i.2, h⟩⟩
        left_inv := by
          rintro (_ | ⟨i, hi⟩)
          · simp
          · simp [((hB i).1 hi).2]
        right_inv := by
          rintro ⟨i, hi⟩
          dsimp only
          split_ifs with h
          · simp [h]
          · rfl }
    refine ⟨m' + 1, (finSuccEquivLast.trans (Equiv.optionCongr τ)).trans e, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [dif_neg (by simp)]
      simp [e]
    · rw [dif_pos (by simp)]
      simp [e]
  · refine ⟨m', τ.trans (Equiv.subtypeEquivRight fun i => (hB i).trans
      ⟨And.left, fun h => ⟨h, fun e => hA (e ▸ h)⟩⟩), fun k => ?_⟩
    rw [dif_pos k.2]
    rfl

/-- Two times of a moving link, one with a loop over `U` and one without, with everything else at
rest outside `U`, have drawings that differ by a first move over `U`. -/
theorem exists_isDrawnOver_one {C : Type} [Fintype C] {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hgσ : (F.link hσ).IsGeneric) (hgτ : (F.link hτ).IsGeneric)
    {U : Set (ℝ × ℝ)} {P : C × Bool → Fin F.numComponents × ℝ}
    {Q : Option C × Bool → Fin F.numComponents × ℝ} (hP : (F.link hσ).IsCrossingList P)
    (hQ : (F.link hτ).IsCrossingList Q) (hcomp : ∀ y, (Q (Prod.map some id y)).1 = (P y).1)
    (hfloor : ∀ y z, (P y).1 = (P z).1 → y ≠ z → ⌊(P z).2 - (P y).2⌋ =
      ⌊(Q (Prod.map some id z)).2 - (Q (Prod.map some id y)).2⌋)
    (hsign : ∀ c, 0 < F.cross σ (P (c, true)) (P (c, false)) ↔
      0 < F.cross τ (Q (some c, true)) (Q (some c, false)))
    (hplace : ∀ c, F.plane (Q (some c, true)).1 (τ, (Q (some c, true)).2) =
        F.plane (P (c, true)).1 (σ, (P (c, true)).2) ∧
      F.plane (P (c, true)).1 (σ, (P (c, true)).2) ∉ closure U)
    {b : Bool} {i₀ : Fin F.numComponents} {u v : ℝ} (hb : Q (none, b) = (i₀, u))
    (hb' : Q (none, !b) = (i₀, v)) (huv : u < v) (hvu : v < u + 1)
    (hgap : ∀ y, (Q (Prod.map some id y)).1 = i₀ →
      circleGap u v < circleGap u (Q (Prod.map some id y)).2)
    (hwin : ∀ t ∈ Icc u v, F.plane i₀ (τ, t) ∈ U)
    {w w' : ℝ} (hwu : w < u) (hvw : v - 1 ≤ w) (hvw' : v < w') (hwu' : w' ≤ u + 1)
    (hw : F.plane i₀ (τ, w) ∉ closure U) (hw' : F.plane i₀ (τ, w') ∉ closure U)
    (himg : (F.link hσ).image \ cylinderOver U = (F.link hτ).image \ cylinderOver U)
    (hout : ∀ i, ∃ t t', (F.link hσ).shadow i t ∉ U ∧ (F.link hτ).shadow i t' ∉ U ∧
      (F.link hσ).curve i t = (F.link hτ).curve i t') :
    ∃ (D D' : LinkDiagram) (V : D.Drawing (F.link hσ)) (V' : D'.Drawing (F.link hτ))
      (M : ReidemeisterOneData D D'), (ReidemeisterMove.one M).IsDrawnOver V V' U := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ C) := ⟨_, ⟨(Fintype.equivFin C).symm⟩⟩
  obtain ⟨m', ⟨τQ⟩⟩ : ∃ m', Nonempty (Fin m' ≃
      {i : Fin (F.link hτ).numComponents // ∀ y, (Q y).1 ≠ i}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨D', V', hn', rfl, hV', hfree'⟩ := LinkDiagram.exists_numberedDrawing hgτ hQ
    (finSuccEquivLast.trans (Equiv.optionCongr e)) τQ
  have hB : ∀ i, (∀ y, (Q y).1 ≠ i) ↔ (∀ y, (P y).1 ≠ i) ∧ i ≠ i₀ := fun i => by
    refine ⟨fun h => ⟨fun y => hcomp y ▸ h (Prod.map some id y), fun e' => h (none, b) ?_⟩, ?_⟩
    · rw [hb, e']
    · rintro ⟨h, hi⟩ ⟨_ | c, β⟩
      · rcases Bool.eq_or_eq_not β b with rfl | rfl
        exacts [by rw [hb]; exact hi.symm, by rw [hb']; exact hi.symm]
      · rw [show (Q (some c, β)).1 = (P (c, β)).1 from hcomp (c, β)]
        exact h _
  obtain ⟨m, τP, hτP⟩ := exists_freeNumbering (A := fun i => ∀ y, (P y).1 ≠ i) i₀ hB τQ
  obtain ⟨D, V, rfl, rfl, hV, hfree⟩ := LinkDiagram.exists_numberedDrawing hgσ hP e τP
  -- the numbering of the crossings after the loop is put on
  let eQ : Fin D'.numCrossings ≃ Option C :=
    (finCongr hn').trans (finSuccEquivLast.trans (Equiv.optionCongr e))
  set a : Fin D'.numCrossings := Fin.cast hn'.symm (Fin.last _) with ha
  have ha' : eQ a = none := by simp [eQ, ha]
  have hold : ∀ c : Fin D.numCrossings, eQ (Fin.cast hn'.symm c.castSucc) = some (e c) :=
    fun c => by simp [eQ]
  have hVQ : ∀ y, SameParam (V'.strand y) (Q (eQ y.1, y.2)) := fun y => hV' y
  have hVP : ∀ y, SameParam (V.strand y) (P (e y.1, y.2)) := fun y => hV y
  have hu : SameParam (V'.strand (a, b)) (i₀, u) := by
    have h := hVQ (a, b)
    rw [ha', hb] at h
    exact h
  have hv : SameParam (V'.strand (a, !b)) (i₀, v) := by
    have h := hVQ (a, !b)
    rw [ha', hb'] at h
    exact h
  -- the only double points on the loop are its ends
  have hlisted : ∀ (i : Fin F.numComponents) (t : ℝ), (F.link hτ).IsDoublePoint (i, t) →
      ∃ y, SameParam (Q y) (i, t) := fun i t hd => by
    obtain ⟨y, hy⟩ := V'.exists_sameParam_strand hd
    exact ⟨_, (hVQ y).symm.trans hy⟩
  have hnone : ∀ t ∈ Ioo u v, ¬ (F.link hτ).IsDoublePoint (i₀, t) := fun t ht hd => by
    obtain ⟨⟨_ | c, β⟩, hy₁, k, hk⟩ := hlisted i₀ t hd
    · have hend : ∀ w : ℝ, t = w + k → w = u ∨ w = v → False := fun w hw hw' => by
        have h₁ : ((-1 : ℤ) : ℝ) < k := by
          push_cast
          rcases hw' with rfl | rfl <;> linarith [ht.1, ht.2]
        have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          rcases hw' with rfl | rfl <;> linarith [ht.1, ht.2]
        rw [Int.cast_lt] at h₁ h₂
        obtain rfl : k = 0 := by omega
        rcases hw' with rfl | rfl <;> simp at hw <;> linarith [ht.1, ht.2]
      rcases Bool.eq_or_eq_not β b with rfl | rfl
      · exact hend u (by simpa [hb] using hk) (.inl rfl)
      · exact hend v (by simpa [hb'] using hk) (.inr rfl)
    · have h := hgap (c, β) hy₁
      simp only at hk
      rw [circleGap_eq (d := v - u) (by linarith) (by linarith) ⟨0, by simp⟩,
        show circleGap u (Q (Prod.map some id (c, β))).2 = t - u from
          circleGap_eq (by linarith [ht.1]) (by linarith [ht.2]) ⟨k, by
            show u + (t - u) = (Q (some c, β)).2 + k
            linarith⟩] at h
      linarith [ht.2]
  obtain ⟨s, hkink, hbeyond, hloop, hs, hends⟩ := V'.exists_isKink_of_loop hu hv huv hnone
  -- erasing the loop
  have hpos : ∀ c, D.isPositive c = D'.isPositive (eQ.symm (some (e c))) := fun c => by
    have h₁ := V.positive c
    have h₂ := V'.positive (eQ.symm (some (e c)))
    rw [← (F.link hσ).deriv_shadow_eq_of_sameParam (hVP (c, true)),
      ← (F.link hσ).deriv_shadow_eq_of_sameParam (hVP (c, false)), deriv_link_shadow,
      deriv_link_shadow] at h₁
    rw [← (F.link hτ).deriv_shadow_eq_of_sameParam (hVQ (_, true)),
      ← (F.link hτ).deriv_shadow_eq_of_sameParam (hVQ (_, false)), deriv_link_shadow,
      deriv_link_shadow, Equiv.apply_symm_apply] at h₂
    rw [Bool.eq_iff_iff, h₁, h₂]
    exact hsign (e c)
  have hsymm : ∀ c, eQ.symm (some (e c)) = Fin.cast hn'.symm c.castSucc := fun c =>
    eQ.symm_apply_eq.2 (hold c).symm
  obtain ⟨-, -, herase⟩ := LinkDiagram.exists_isKink_of_adjacent (Q := Q) (P := P) (e := eQ)
    (e' := e) (V'.followsOrder_numbered hQ eQ hVQ) (V.followsOrder_numbered hP e hVP)
    (fun y z => by rw [hcomp, hcomp]) hfloor hpos
    (by rw [V'.isProjectionOf.numComponents_eq, V.isProjectionOf.numComponents_eq]; rfl)
    (b := b) (by rw [hb, hb']) (fun y hy => by
      rw [hb, hb'] at *
      exact hgap y hy)
  simp only [hsymm, eQ.symm_apply_eq.2 ha'.symm] at herase
  let M : ReidemeisterOneData D D' :=
    ⟨hn'.symm, s, hkink, herase, fun c => by rw [hpos c, hsymm c]⟩
  have hedge : V'.EdgeInside (a, s) U := fun p hp => by
    obtain ⟨hp₁, k, hk⟩ := hloop p hp
    have h := hwin _ hk
    rw [F.plane_add_int] at h
    rw [congrFun (link_shadow hτ p.1) p.2, hp₁]
    exact h
  have hcP : ∀ c, V.crossingPoint c = F.plane (P (e c, true)).1 (σ, (P (e c, true)).2) :=
    fun c => by
      rw [LinkDiagram.Drawing.crossingPoint,
        ← (F.link hσ).shadow_eq_of_sameParam (hVP (c, true)), link_shadow]
  have hcQ : ∀ c, V'.crossingPoint c = F.plane (Q (eQ c, true)).1 (τ, (Q (eQ c, true)).2) :=
    fun c => by
      rw [LinkDiagram.Drawing.crossingPoint,
        ← (F.link hτ).shadow_eq_of_sameParam (hVQ (c, true)), link_shadow]
  refine ⟨D, D', V, V', M, ?_⟩
  refine ⟨⟨fun c _ => ⟨?_, ?_, ?_⟩, fun c hc => absurd hc (Finset.notMem_empty c),
    fun c hc => ?_, fun k => ?_, himg⟩, fun y hy => absurd hy List.not_mem_nil, ?_,
    fun y hy => absurd (subset_closure hy) (hcP y.1 ▸ (hplace (e y.1)).2), fun y hy hin => ?_⟩
  · simp [ReidemeisterOneData.old, ReidemeisterOneData.crossing, (Fin.castSucc_lt_last c).ne]
  · exact hcP c ▸ (hplace (e c)).2
  · rw [hcP, hcQ, show M.old c = Fin.cast hn'.symm c.castSucc from rfl, hold]
    exact (hplace (e c)).1
  · obtain rfl : c = a := Finset.mem_singleton.1 hc
    rw [hcQ, ha']
    cases b
    · rw [show Q (none, true) = (i₀, v) from hb']
      exact hwin v (right_mem_Icc.2 huv.le)
    · rw [hb]
      exact hwin u (left_mem_Icc.2 huv.le)
  · obtain ⟨t, t', ht, ht', htt'⟩ := hout (V.freeCircle k).1
    refine ⟨((V.freeCircle k).1, t), ((V.freeCircle k).1, t'), rfl, ?_, ht, htt'⟩
    have hτk := hτP (Fin.cast rfl k)
    simp only [kinkPoint]
    split_ifs with hlt
    · rw [dif_pos (show ((Fin.cast rfl k : Fin D.numFreeCircles) : ℕ) < _ from hlt)] at hτk
      exact (hfree k).trans (hτk.trans (hfree' ⟨k, hlt⟩).symm)
    · rw [dif_neg (show ¬((Fin.cast rfl k : Fin D.numFreeCircles) : ℕ) < _ from hlt)] at hτk
      have hk : (V.freeCircle k).1 = i₀ := (hfree k).trans hτk
      have honly : ∀ w, (F.link hτ).IsDoublePoint (i₀, w) → ∃ j : ℤ, w = u + j ∨ w = v + j :=
        fun w hd => by
          obtain ⟨⟨_ | c, β⟩, hy₁, j, hj⟩ := hlisted i₀ w hd
          · rcases Bool.eq_or_eq_not β b with rfl | rfl
            · exact ⟨j, .inl (by simpa [hb] using hj)⟩
            · exact ⟨j, .inr (by simpa [hb'] using hj)⟩
          · refine absurd ?_ ((V.freeCircle k).2 (e.symm c, β))
            rw [(hVP (e.symm c, β)).1, e.apply_symm_apply, ← hcomp (c, β), hk]
            exact hy₁
      have houtside : ∀ j : ℤ, t' + j ∉ Icc u v := fun j hj => by
        have h := hwin _ hj
        rw [F.plane_add_int] at h
        rw [congrFun (link_shadow hτ (V.freeCircle k).1) t', hk] at ht'
        exact ht' h
      obtain ⟨h₁, h₂⟩ := V'.liesOn_beyond hu hv honly houtside huv.le
      rw [hk]
      rcases hbeyond with hs | hs
      · exact (congrArg Sum.inl hs).symm ▸ h₁
      · exact (congrArg Sum.inl hs).symm ▸ h₂
  · intro y hy
    obtain rfl : y = (a, s) := List.mem_singleton.1 hy
    exact hedge
  · -- the other edges at the new crossing leave the disc
    obtain ⟨c, q⟩ := y
    obtain rfl : c = a := by
      by_contra hca
      obtain ⟨c', hc'⟩ : ∃ c', eQ c = some c' :=
        Option.ne_none_iff_exists'.1 fun h => hca (eQ.injective (h.trans ha'.symm))
      refine absurd (subset_closure hy) ?_
      rw [hcQ, hc', (hplace c').1]
      exact (hplace c').2
    have hdouble : ∀ t, (∀ j : ℤ, t ≠ u + j ∧ t ≠ v + j) → (F.link hτ).IsDoublePoint (i₀, t) →
        (F.link hτ).shadow i₀ t ∉ closure U := fun t ht hd => by
      obtain ⟨⟨_ | c', β⟩, hy'⟩ := hlisted i₀ t hd
      · obtain ⟨-, j, hj⟩ := hy'
        rcases Bool.eq_or_eq_not β b with rfl | rfl
        · exact absurd (by simpa [hb] using hj) (ht j).1
        · exact absurd (by simpa [hb'] using hj) (ht j).2
      · have hpl := congrArg (· ∉ closure U)
          ((F.link hτ).shadow_eq_of_sameParam hy')
        refine hpl.mpr ?_
        rw [congrFun (link_shadow hτ _) _]
        cases β
        · rw [← show F.plane (Q (some c', true)).1 (τ, (Q (some c', true)).2) =
            F.plane (Q (some c', false)).1 (τ, (Q (some c', false)).2) from
              (congrFun (link_shadow hτ _) _).symm.trans ((hQ.shadow_eq (some c')).trans
                (congrFun (link_shadow hτ _) _)), (hplace c').1]
          exact (hplace c').2
        · rw [(hplace c').1]
          exact (hplace c').2
    have hnot : ∀ t, v - 1 < t → t < u ∨ v < t → t < u + 1 →
        ∀ j : ℤ, t ≠ u + j ∧ t ≠ v + j := fun t h₁ h₂ h₃ j => by
      have key : ∀ z : ℝ, z = u ∨ z = v → t ≠ z + j := fun z hz htj => by
        have hlo : ((-1 : ℤ) : ℝ) < j := by
          push_cast
          rcases hz with rfl | rfl <;> linarith
        have hhi : (j : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          rcases hz with rfl | rfl <;> linarith
        rw [Int.cast_lt] at hlo hhi
        obtain rfl : j = 0 := by omega
        rcases hz with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;> simp at htj <;> linarith
      exact ⟨key u (.inl rfl), key v (.inr rfl)⟩
    have hbefore : ¬ V'.EdgeInside (a, D'.inSlot a b) (closure U) := by
      have h := V'.not_edgeInside_sideSlot (a, b) hu hwu.ne' isClosed_closure
        ((congrFun (link_shadow hτ i₀) w).symm ▸ hw) fun t ht =>
          hdouble t (by
            rw [uIoo_of_gt hwu] at ht
            exact hnot t (hvw.trans_lt ht.1) (.inl ht.2) (by linarith [ht.2]))
      simpa [LinkDiagram.sideSlot, hwu.not_gt] using h
    have hafter : ¬ V'.EdgeInside (a, D'.outSlot a (!b)) (closure U) := by
      have h := V'.not_edgeInside_sideSlot (a, !b) hv hvw'.ne isClosed_closure
        ((congrFun (link_shadow hτ i₀) w').symm ▸ hw') fun t ht =>
          hdouble t (by
            rw [uIoo_of_lt hvw'] at ht
            exact hnot t (by linarith [ht.1]) (.inr ht.1) (ht.2.trans_le hwu'))
      simpa [LinkDiagram.sideSlot, hvw'] using h
    have hmem : ∀ z, z = (a, D'.outSlot a b) ∨ z = (a, D'.inSlot a (!b)) →
        z ∈ [(a, s)] ∨ D'.edge z ∈ [(a, s)] := by
      simp only [List.mem_singleton]
      rintro z (rfl | rfl) <;> rcases hs with rfl | rfl
      exacts [.inl rfl, .inr hends, .inr (hends ▸ D'.edge_edge _), .inl rfl]
    have hfour : ∀ q : Fin 4, q = D'.outSlot a b ∨ q = D'.inSlot a (!b) ∨
        q = D'.inSlot a b ∨ q = D'.outSlot a (!b) := by
      unfold LinkDiagram.inSlot LinkDiagram.outSlot
      cases b <;> cases D'.isPositive a <;> decide
    rcases hfour q with rfl | rfl | rfl | rfl
    exacts [hmem _ (.inl rfl), hmem _ (.inr rfl), absurd hin hbefore, absurd hin hafter]

/-- A side named by a list, between two parameters over the set, is drawn over it. -/
private theorem edgeInside_of_list {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {E : LinkDiagram}
    (W : E.Drawing (F.link hσ)) {C : Type} {k : Fin E.numCrossings → C} (hk : Surjective k)
    {Q : C × Bool → Fin F.numComponents × ℝ} (hQ : (F.link hσ).IsCrossingList Q)
    (hW : ∀ x, SameParam (W.strand x) (Q (k x.1, x.2))) {π : C × Bool → C × Bool}
    (htwin : ∀ x, (Q (π x)).1 = (Q x).1) {B : Set (ℝ × ℝ)}
    (hseg : ∀ x, π x ≠ x → ∀ u ∈ uIcc (Q x).2 (Q (π x)).2, F.plane (Q x).1 (σ, u) ∈ B)
    (y : Fin E.numCrossings × Bool) (hy : π (k y.1, y.2) ≠ (k y.1, y.2)) :
    W.EdgeInside (y.1, E.sideSlot y
      (decide ((Q (k y.1, y.2)).2 < (Q (π (k y.1, y.2))).2))) B := by
  set x := (k y.1, y.2)
  refine W.edgeInside_sideSlot y (i := (Q x).1) (s := (Q x).2) (t := (Q (π x)).2)
    (hW y) (fun heq => hy (hQ.eq_of_sameParam _ _ ⟨htwin x, 0, by simp [heq]⟩)) ?_ fun u hu => ?_
  · obtain ⟨l, hl⟩ := hk (π x).1
    have h' : SameParam (W.strand (l, (π x).2)) (Q (π x)) := by simpa [hl] using hW (l, (π x).2)
    obtain ⟨hi, m, hm⟩ := h'
    rw [hm, ← htwin x, ← hi]
    exact ((F.link hσ).isDoublePoint_iff_of_eq_add_int _ _ m).2 ((W.mem_range _).1 ⟨_, rfl⟩).2
  · rw [congrFun (link_shadow hσ _) u]
    exact hseg x hy u (Ioo_subset_Icc_self hu)

/-- An edge leaves a closed set if a parameter beyond its visit is drawn outside and no visit
paired by the list that is drawn in the set comes before. -/
private theorem not_edgeInside_of_list {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {E : LinkDiagram}
    (W : E.Drawing (F.link hσ)) {C : Type} {k : Fin E.numCrossings → C}
    {Q : C × Bool → Fin F.numComponents × ℝ}
    (hW : ∀ x, SameParam (W.strand x) (Q (k x.1, x.2))) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    {π : C × Bool → C × Bool} (hoff : ∀ x, π x = x → F.plane (Q x).1 (σ, (Q x).2) ∉ K)
    (y : Fin E.numCrossings × Bool) {w : ℝ} (hne : (Q (k y.1, y.2)).2 ≠ w)
    (hw : F.plane (Q (k y.1, y.2)).1 (σ, w) ∉ K)
    (hfree : ∀ z, π z ≠ z → ∀ u ∈ uIoo (Q (k y.1, y.2)).2 w,
      ¬ SameParam (Q z) ((Q (k y.1, y.2)).1, u)) :
    ¬ W.EdgeInside (y.1, E.sideSlot y (decide ((Q (k y.1, y.2)).2 < w))) K := by
  refine W.not_edgeInside_sideSlot y (hW y) hne hK ((congrFun (link_shadow hσ _) w).symm ▸ hw)
    fun u hu hd => ?_
  obtain ⟨z, hz⟩ := W.exists_sameParam_strand hd
  have hz' := (hW z).symm.trans hz
  by_cases hπ : π (k z.1, z.2) = (k z.1, z.2)
  · rw [congrFun (link_shadow hσ _) u]
    exact plane_eq_of_sameParam hz' σ ▸ hoff _ hπ
  · exact absurd hz' (hfree _ hπ u hu)

/-- Two times with lists of crossings that differ by the visits of a triangle, those of the
triangle and its sides over a set, the others off it in the same places, each strand leaving the
set beyond the triangle, have drawings that differ by a third move over the set. -/
theorem exists_isDrawnOver_three {C : Type} [Fintype C] [DecidableEq C]
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    {Q Q' : C × Bool → Fin F.numComponents × ℝ} {c₁ c₂ c₃ : C} (h₁₂ : c₁ ≠ c₂) (h₂₃ : c₂ ≠ c₃)
    (h₁₃ : c₁ ≠ c₃)
    (hPs : (F.link hs).IsCrossingList Q) (hgs : (F.link hs).IsGeneric)
    (hPs' : (F.link hs').IsCrossingList Q') (hgs' : (F.link hs').IsGeneric)
    (hcomp : ∀ x, (Q' x).1 = (Q x).1)
    (htwin : ∀ x, (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).1 = (Q x).1)
    {p : C → Bool} (hp : ∀ d, decide (0 < F.cross s (Q (d, true)) (Q (d, false))) = p d)
    (hp' : ∀ d, decide (0 < F.cross s' (Q' (d, true)) (Q' (d, false))) = p d)
    (hnext : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      (Q x).2 < (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2 →
        IsNextVisit Q x (LinkDiagram.triangleVisits c₁ c₂ c₃ x))
    (hM : decide ((Q (c₁, false)).2 < (Q (c₃, true)).2) =
      ((decide ((Q (c₁, true)).2 < (Q (c₂, true)).2) == p c₂) == p c₃))
    (hB : decide ((Q (c₂, false)).2 < (Q (c₃, false)).2) =
      (decide ((Q (c₁, true)).2 < (Q (c₂, true)).2) == (p c₁ == p c₃)))
    (hflip : ∀ x y, (Q x).1 = (Q y).1 → x ≠ y → ⌊(Q y).2 - (Q x).2⌋ =
      ⌊(Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ y)).2 -
        (Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2⌋)
    {B : Set (ℝ × ℝ)}
    (hin : ∀ d, (d = c₁ ∨ d = c₂ ∨ d = c₃) → F.plane (Q (d, true)).1 (s, (Q (d, true)).2) ∈ B ∧
      F.plane (Q' (d, true)).1 (s', (Q' (d, true)).2) ∈ B)
    (hstay : ∀ d, ¬ (d = c₁ ∨ d = c₂ ∨ d = c₃) →
      F.plane (Q (d, true)).1 (s, (Q (d, true)).2) ∉ closure B ∧
      F.plane (Q (d, true)).1 (s, (Q (d, true)).2) =
        F.plane (Q' (d, true)).1 (s', (Q' (d, true)).2))
    (hseg : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      ∀ u ∈ uIcc (Q x).2 (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2,
        F.plane (Q x).1 (s, u) ∈ B)
    (hseg' : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      ∀ u ∈ uIcc (Q' x).2 (Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2,
        F.plane (Q' x).1 (s', u) ∈ B)
    (hexit : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x → ∃ w,
      0 < (w - (Q x).2) * ((Q x).2 - (Q (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2) ∧
        F.plane (Q x).1 (s, w) ∉ closure B ∧ ∀ z, LinkDiagram.triangleVisits c₁ c₂ c₃ z ≠ z →
          ∀ u ∈ uIoo (Q x).2 w, ¬ SameParam (Q z) ((Q x).1, u))
    (hexit' : ∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x → ∃ w,
      0 < (w - (Q' x).2) * ((Q' x).2 - (Q' (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2) ∧
        F.plane (Q' x).1 (s', w) ∉ closure B ∧ ∀ z, LinkDiagram.triangleVisits c₁ c₂ c₃ z ≠ z →
          ∀ u ∈ uIoo (Q' x).2 w, ¬ SameParam (Q' z) ((Q' x).1, u))
    (hpoint : ∀ i, ∃ v v', F.plane i (s, v) ∉ B ∧
      (F.link hs).curve i v = (F.link hs').curve i v')
    (himage : (F.link hs).image \ cylinderOver B = (F.link hs').image \ cylinderOver B) :
    ∃ (D D' : LinkDiagram) (V : D.Drawing (F.link hs)) (V' : D'.Drawing (F.link hs'))
      (m : ReidemeisterMove D D'), m.IsDrawnOver V V' B ∧
        m.PairsPlaces V V' {q | ∃ d, (d = c₁ ∨ d = c₂ ∨ d = c₃) ∧
          q = (F.plane (Q (d, true)).1 (s, (Q (d, true)).2),
            F.plane (Q' (d, true)).1 (s', (Q' (d, true)).2))} := by
  set π := LinkDiagram.triangleVisits c₁ c₂ c₃
  have htwin' : ∀ x, (Q' (π x)).1 = (Q' x).1 := fun x => by rw [hcomp, hcomp, htwin]
  -- the numbering
  set par := ((p c₁ == p c₂) == p c₃)
  let t : Fin 3 → C := if par then ![c₃, c₂, c₁] else ![c₁, c₂, c₃]
  have ht : Injective t := by
    intro i j
    simp only [t]
    cases par <;> fin_cases i <;> fin_cases j <;>
      simp [h₁₂, h₁₂.symm, h₂₃, h₂₃.symm, h₁₃, h₁₃.symm]
  have htmem : ∀ d, (d = t 0 ∨ d = t 1 ∨ d = t 2) ↔ (d = c₁ ∨ d = c₂ ∨ d = c₃) := fun d => by
    simp only [t]
    cases par
    · simp
    · simp
      tauto
  obtain ⟨n, h3, e, he⟩ := exists_cornerNumbering ht
  let e' : Fin n ≃ C := e.trans (Equiv.swap (t 0) (t 1))
  obtain ⟨m, ⟨g⟩⟩ : ∃ m, Nonempty (Fin m ≃ {i // ∀ x, (Q x).1 ≠ i}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨D, V, hn, hm, hV, hVg⟩ := LinkDiagram.exists_numberedDrawing hgs hPs e g
  obtain ⟨D', V', hn', hm', hV', hV'g⟩ := LinkDiagram.exists_numberedDrawing hgs' hPs' e'
    (g.trans (Equiv.subtypeEquivRight fun i => forall_congr' fun x => by rw [hcomp x]; rfl))
  subst hn hm
  have hnn : D.numCrossings = D'.numCrossings := hn'.symm
  let f : Fin D'.numCrossings → C := fun k => e' (Fin.cast hn' k)
  have hv := V.followsOrder_numbered hPs (fun k => e k) hV
  have hv' := V'.followsOrder_numbered hPs' f hV'
  have hpos : ∀ k, D.isPositive k = p (e k) := fun k => by
    rw [← hp, Bool.eq_iff_iff, V.positive, decide_eq_true_iff, ← planeCross_link hs,
      (F.link hs).deriv_shadow_eq_of_sameParam (hV (k, true)).symm,
      (F.link hs).deriv_shadow_eq_of_sameParam (hV (k, false)).symm]
    rfl
  have hpos' : ∀ k, D'.isPositive k = p (f k) := fun k => by
    rw [← hp', Bool.eq_iff_iff, V'.positive, decide_eq_true_iff, ← planeCross_link hs',
      (F.link hs').deriv_shadow_eq_of_sameParam (hV' (k, true)).symm,
      (F.link hs').deriv_shadow_eq_of_sameParam (hV' (k, false)).symm]
  have hpt : ∀ k, V.crossingPoint k = F.plane (Q (e k, true)).1 (s, (Q (e k, true)).2) :=
    fun k => ((F.link hs).shadow_eq_of_sameParam (hV (k, true)).symm).trans
      (congrFun (link_shadow hs _) _)
  have hpt' : ∀ k, V'.crossingPoint k = F.plane (Q' (f k, true)).1 (s', (Q' (f k, true)).2) :=
    fun k => ((F.link hs').shadow_eq_of_sameParam (hV' (k, true)).symm).trans
      (congrFun (link_shadow hs' _) _)
  set A := lastThreeCrossing h3 0
  set Bc := lastThreeCrossing h3 1
  set Cc := lastThreeCrossing h3 2
  have hswap : ∀ k, f (Fin.cast hnn (Equiv.swap A Bc k)) = e k := fun k => by
    show Equiv.swap (t 0) (t 1) (e (Equiv.swap A Bc k)) = e k
    rw [← he 0, ← he 1, e.injective.map_swap, Equiv.swap_apply_self]
  have hmem : ∀ k, k ∈ ({A, Bc, Cc} : Finset _) ↔ (e k = c₁ ∨ e k = c₂ ∨ e k = c₃) := fun k => by
    rw [← htmem, ← he 0, ← he 1, ← he 2]
    simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff]
    rfl
  have hkeep : ∀ k, k ∈ ({A, Bc, Cc} : Finset _) ↔
      (f (Fin.cast hnn k) = c₁ ∨ f (Fin.cast hnn k) = c₂ ∨ f (Fin.cast hnn k) = c₃) := fun k => by
    rw [show f (Fin.cast hnn k) = Equiv.swap (t 0) (t 1) (e k) from rfl, hmem, ← htmem, ← htmem]
    rcases eq_or_ne (e k) (t 0) with h0 | h0
    · simp [h0]
    rcases eq_or_ne (e k) (t 1) with h1 | h1
    · simp [h1]
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hagree : V.AgreesOutside V' B {A, Bc, Cc}
      {Fin.cast hnn A, Fin.cast hnn Bc, Fin.cast hnn Cc} (Fin.cast hnn)
      (fun k => .inr (Fin.cast hm'.symm k)) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k => ?_, ?_⟩
    · have hk' := (hmem k).not.1 hk
      have hek : f (Fin.cast hnn k) = e k := by
        rw [show f (Fin.cast hnn k) = Equiv.swap (t 0) (t 1) (e k) from rfl]
        exact Equiv.swap_apply_of_ne_of_ne (fun h0 => hk' ((htmem _).1 (Or.inl h0)))
          fun h1 => hk' ((htmem _).1 (Or.inr (Or.inl h1)))
      obtain ⟨hoff, hsame⟩ := hstay (e k) hk'
      refine ⟨fun h => hk ?_, fun h => hoff ?_, ?_⟩
      · simpa [Fin.ext_iff] using h
      · rwa [← hpt]
      · rw [hpt, hpt', hek, hsame]
    · rw [hpt]
      exact (hin _ ((hmem k).1 hk)).1
    · obtain ⟨k', rfl⟩ := (finCongr hnn).surjective k
      rw [hpt']
      exact (hin _ ((hkeep k').1 (by simpa [Fin.ext_iff] using hk))).2
    · obtain ⟨v, v', hv, hvv⟩ := hpoint (g k).1
      exact ⟨((g k).1, v), ((g k).1, v'), (hVg k).symm,
        ((hV'g (Fin.cast hm'.symm k)).trans rfl).symm,
        (congrFun (link_shadow hs (g k).1) v).symm ▸ hv, hvv⟩
    · exact himage
  -- the sides
  have hcompE : ∀ x, Prod.map e id
      (LinkDiagram.triangleVisits (e.symm c₁) (e.symm c₂) (e.symm c₃) x) = π (Prod.map e id x) :=
    fun x => by
      have := LinkDiagram.triangleVisits_map e (e.symm c₁) (e.symm c₂) (e.symm c₃) x
      simpa only [Equiv.apply_symm_apply] using this
  set π' := LinkDiagram.triangleVisits (e.symm c₁) (e.symm c₂) (e.symm c₃)
  have hmv : ∀ x, π' x ≠ x → π (Prod.map e id x) ≠ Prod.map e id x := fun x hx h => hx
    ((e.injective.prodMap injective_id) ((hcompE x).trans h))
  have hP' : ∀ x : Fin D.numCrossings × Bool,
      Q' (f ((Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id ∘ π') x).1, (π' x).2) =
        Q' (π (Prod.map e id x)) := fun x => by
    rw [← hcompE]
    exact congrArg (fun d => Q' (d, (π' x).2)) (hswap _)
  have hk : LinkDiagram.KeepsOrder (fun x : Fin D.numCrossings × Bool => Q (e x.1, x.2))
      (fun y => Q' (f y.1, y.2))
      (Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id ∘ π') := by
    refine LinkDiagram.keepsOrder_of_floor hv hv'
      ((((Fin.cast_injective hnn).comp (Equiv.injective _)).prodMap injective_id).comp
        π'.injective) (fun x y => ?_) fun x y hxy hne => ?_
    · show (Q _).1 = (Q _).1 ↔ (Q' (f _, (π' x).2)).1 = (Q' (f _, (π' y).2)).1
      rw [hP', hP', hcomp, hcomp, htwin, htwin]
      rfl
    · show ⌊_⌋ = ⌊(Q' (f _, (π' y).2)).2 - (Q' (f _, (π' x).2)).2⌋
      rw [hP', hP']
      exact hflip _ _ hxy fun h => hne ((e.injective.prodMap injective_id) h)
  have hold : ∀ x, π' x ≠ x → V.EdgeInside (x.1, D.sideSlot x
      (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2))) B := fun x hx => by
    rw [hcompE]
    exact edgeInside_of_list hs V e.surjective hPs hV htwin hseg x (hmv x hx)
  have hππ : ∀ z, π (π z) = z := LinkDiagram.triangleVisits_triangleVisits h₁₂ h₂₃ h₁₃
  -- the direction is the same on both sides
  have hdir : ∀ z, π z ≠ z →
      decide ((Q' (π z)).2 < (Q' z).2) = decide ((Q z).2 < (Q (π z)).2) := fun z hz => by
    have hfl := hflip _ _ (htwin _).symm hz.symm
    rw [hππ] at hfl
    have h0 : (Q (π z)).2 - (Q z).2 ≠ 0 := fun h => hz
      (hPs.eq_of_sameParam _ _ ⟨htwin _, 0, by simp; linarith⟩)
    have h0' : (Q' z).2 - (Q' (π z)).2 ≠ 0 := fun h => hz
      (hPs'.eq_of_sameParam _ _ ⟨htwin' _, 0, by simp; linarith⟩)
    have hiff : ∀ d : ℝ, d ≠ 0 → (0 < d ↔ 0 ≤ ⌊d⌋) := fun d hd => by
      rw [Int.floor_nonneg]
      exact ⟨le_of_lt, fun h => h.lt_of_ne hd.symm⟩
    rw [decide_eq_decide, ← sub_pos, ← sub_pos (b := (Q z).2), hiff _ h0', ← hfl, ← hiff _ h0]
  have hnew : ∀ x, π' x ≠ x →
      let y := Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id (π' x)
      V'.EdgeInside (y.1, D'.sideSlot y
        (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2))) B := by
    intro x hx y
    have hy : (f y.1, y.2) = π (Prod.map e id x) := by
      rw [← hcompE]
      exact Prod.ext (hswap _) rfl
    have hxx := hmv x hx
    have hyne : π (π (Prod.map e id x)) ≠ π (Prod.map e id x) := by
      rw [hππ]
      exact hxx.symm
    have hfe : Surjective f := fun d => ⟨Fin.cast hn'.symm (e'.symm d), by simp [f]⟩
    have := edgeInside_of_list hs' V' hfe hPs' hV' htwin' hseg' y (by rw [hy]; exact hyne)
    rw [hy, hππ] at this
    rw [hcompE]
    rw [hdir _ hxx] at this
    exact this
  -- the other edges leave the set
  have hfour : ∀ (E : LinkDiagram) (d : Fin E.numCrossings) (q : Fin 4),
      ∃ β o, q = E.sideSlot (d, β) o := fun E d => by
    unfold LinkDiagram.sideSlot LinkDiagram.inSlot LinkDiagram.outSlot
    cases hp : E.isPositive d <;> simp only [hp] <;> decide
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := LinkDiagram.triangleVisits_apply h₁₂ h₂₃ h₁₃
  have hmoved : ∀ d β, d = c₁ ∨ d = c₂ ∨ d = c₃ → π (d, β) ≠ (d, β) := fun d β hd h => by
    rcases hd with rfl | rfl | rfl <;> cases β <;>
      simp [π, r₁, r₂, r₃, r₄, r₅, r₆, h₁₂, h₁₂.symm, h₂₃, h₂₃.symm, h₁₃, h₁₃.symm] at h
  have hrest : ∀ x, π x = x → ¬ (x.1 = c₁ ∨ x.1 = c₂ ∨ x.1 = c₃) := fun x hx hd =>
    hmoved x.1 x.2 hd hx
  have hoff : ∀ x, π x = x → F.plane (Q x).1 (s, (Q x).2) ∉ closure B := by
    rintro ⟨d, β⟩ hx
    cases β
    · exact (congrFun (link_shadow hs _) _).symm.trans ((hPs.shadow_eq d).symm.trans
        (congrFun (link_shadow hs _) _)) ▸ (hstay d (hrest _ hx)).1
    · exact (hstay d (hrest _ hx)).1
  have hoff' : ∀ x, π x = x → F.plane (Q' x).1 (s', (Q' x).2) ∉ closure B := by
    rintro ⟨d, β⟩ hx
    cases β
    · exact (congrFun (link_shadow hs' _) _).symm.trans ((hPs'.shadow_eq d).symm.trans
        (congrFun (link_shadow hs' _) _)) ▸ (hstay d (hrest _ hx)).2 ▸ (hstay d (hrest _ hx)).1
    · exact (hstay d (hrest _ hx)).2 ▸ (hstay d (hrest _ hx)).1
  have hopp : ∀ a b w : ℝ, 0 < (w - a) * (a - b) →
      a ≠ w ∧ decide (a < w) = !decide (a < b) := fun a b w h => by
    have hne : a ≠ w := fun e => by simp [e] at h
    refine ⟨hne, ?_⟩
    rw [← decide_not, decide_eq_decide]
    constructor <;> intro h'
    · intro hab
      nlinarith
    · rcases lt_or_gt_of_ne hne with h'' | h''
      · exact h''
      · exact absurd (by nlinarith : a < b) h'
  have hclosed : IsClosed (closure B) := isClosed_closure
  have hcover : ∀ (l : List (Fin D.numCrossings × Fin 4))
      (l' : List (Fin D'.numCrossings × Fin 4)),
      (∀ x, π' x ≠ x →
        let z := (x.1, D.sideSlot x (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))
        let y := Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id (π' x)
        let z' := (y.1, D'.sideSlot y
          (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))
        (z ∈ l ∨ D.edge z ∈ l) ∧ (z' ∈ l' ∨ D'.edge z' ∈ l')) →
      (∀ x, V.crossingPoint x.1 ∈ B → V.EdgeInside x (closure B) → x ∈ l ∨ D.edge x ∈ l) ∧
      ∀ x, V'.crossingPoint x.1 ∈ B → V'.EdgeInside x (closure B) →
        x ∈ l' ∨ D'.edge x ∈ l' := by
    refine fun l l' H => ⟨fun z hB' hz => ?_, fun z hB' hz => ?_⟩
    · obtain ⟨d, q⟩ := z
      have hd : d ∈ ({A, Bc, Cc} : Finset _) := by
        by_contra hd
        exact (hagree.1 d hd).2.1 (subset_closure hB')
      obtain ⟨β, o, rfl⟩ := hfour D d q
      have hx : π (e d, β) ≠ (e d, β) := hmoved _ _ ((hmem d).1 hd)
      have hx' : π' (d, β) ≠ (d, β) := fun h => hx <| by
        have := hcompE (d, β)
        rw [h] at this
        exact this.symm
      rcases Bool.eq_or_eq_not o (decide ((Q (e d, β)).2 < (Q (π (e d, β))).2)) with rfl | rfl
      · have := (H (d, β) hx').1
        rw [hcompE] at this
        exact this
      · obtain ⟨w, hw, hwout, hfree⟩ := hexit _ hx
        obtain ⟨hne, hdec⟩ := hopp _ _ _ hw
        refine absurd hz ?_
        have := not_edgeInside_of_list hs V hV hclosed hoff (d, β) hne hwout hfree
        rwa [hdec] at this
    · obtain ⟨d', q⟩ := z
      obtain ⟨d, rfl⟩ : ∃ d, Fin.cast hnn (Equiv.swap A Bc d) = d' :=
        ⟨Equiv.swap A Bc (Fin.cast hnn.symm d'), by simp⟩
      have hd : Fin.cast hnn (Equiv.swap A Bc d) ∈
          ({Fin.cast hnn A, Fin.cast hnn Bc, Fin.cast hnn Cc} : Finset _) := by
        by_contra hd
        have hd' : Equiv.swap A Bc d ∉ ({A, Bc, Cc} : Finset _) := fun h =>
          hd (by simpa [Fin.ext_iff] using h)
        obtain ⟨-, hout, hsame⟩ := hagree.1 _ hd'
        exact hout (subset_closure (hsame ▸ hB'))
      obtain ⟨β, o, rfl⟩ := hfour D' (Fin.cast hnn (Equiv.swap A Bc d)) q
      have hy : π (e d, β) ≠ (e d, β) := hmoved _ _ <| hswap d ▸ (hkeep (Equiv.swap A Bc d)).1
        (by simpa [Fin.ext_iff] using hd)
      set x := π' (d, β)
      have hxy : π' x = (d, β) := LinkDiagram.triangleVisits_triangleVisits
        (fun h => h₁₂ (e.symm.injective h)) (fun h => h₂₃ (e.symm.injective h))
        (fun h => h₁₃ (e.symm.injective h)) (d, β)
      have hex : π (Prod.map e id x) = (e d, β) := by
        rw [← hcompE, hxy]
        rfl
      have hx : π' x ≠ x := fun h => hy <| by
        rw [hxy] at h
        have := hcompE (d, β)
        rw [show π' (d, β) = x from rfl, ← h] at this
        exact this.symm
      rcases Bool.eq_or_eq_not o
          (decide ((Q' (e d, β)).2 < (Q' (π (e d, β))).2)) with rfl | rfl
      · have := (H x hx).2
        rw [hcompE, hxy] at this
        rw [show decide ((Q' (e d, β)).2 < (Q' (π (e d, β))).2) =
          decide ((Q (e x.1, x.2)).2 < (Q (π (Prod.map e id x))).2) from by
            rw [← hex, hππ]
            exact hdir _ (hmv x hx)]
        exact this
      · obtain ⟨w, hw, hwout, hfree⟩ := hexit' _ hy
        obtain ⟨hne, hdec⟩ := hopp _ _ _ hw
        refine absurd hz ?_
        have := not_edgeInside_of_list hs' V' (k := f) hV' hclosed hoff'
          (Fin.cast hnn (Equiv.swap A Bc d), β) (w := w) (by rw [hswap]; exact hne)
          (by rw [hswap]; exact hwout) (by rw [hswap]; exact hfree)
        rw [hswap, hdec] at this
        exact this
  -- the move
  have hdata : ((D.isPositive (e.symm c₁) == D.isPositive (e.symm c₂)) ==
      D.isPositive (e.symm c₃)) = par := by simp [hpos, par]
  have hargs : (∀ x, π' x ≠ x → (Q (Prod.map e id (π' x))).1 = (Q (e x.1, x.2)).1) ∧
      (∀ x, π' x ≠ x → (Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2 →
        ∀ z : Fin D.numCrossings × Bool, (Q (e z.1, z.2)).1 = (Q (e x.1, x.2)).1 → z ≠ π' x →
          circleGap (Q (e x.1, x.2)).2 (Q (Prod.map e id (π' x))).2 <
            circleGap (Q (e x.1, x.2)).2 (Q (e z.1, z.2)).2) := by
    refine ⟨fun x hx => by rw [hcompE]; exact htwin _, fun x hx hlt z hz hzx => ?_⟩
    rw [hcompE] at hlt ⊢
    exact (hnext _ (hmv x hx) hlt).2 (Prod.map e id z) hz fun h => hzx
      ((e.injective.prodMap injective_id) (h.trans (hcompE x).symm))
  have hsgn : ∀ d, D'.isPositive (Fin.cast hnn (Equiv.swap A Bc d)) = D.isPositive d := fun d => by
    rw [hpos', hpos, hswap]
  have hedges : ∀ (l : List (Fin D.numCrossings × Fin 4)) (l' : List (Fin D'.numCrossings × Fin 4)),
      (∀ z ∈ l, ∃ x, π' x ≠ x ∧ z = (x.1, D.sideSlot x
        (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))) →
      (∀ z ∈ l', ∃ x, π' x ≠ x ∧
        let y := Prod.map (fun d => Fin.cast hnn (Equiv.swap A Bc d)) id (π' x)
        z = (y.1, D'.sideSlot y
          (decide ((Q (e x.1, x.2)).2 < (Q (Prod.map e id (π' x))).2)))) →
      (∀ z ∈ l, V.EdgeInside z B) ∧ ∀ z ∈ l', V'.EdgeInside z B := fun l l' h₁ h₂ =>
    ⟨fun z hz => by obtain ⟨x, hx, rfl⟩ := h₁ z hz; exact hold x hx,
      fun z hz => by obtain ⟨x, hx, rfl⟩ := h₂ z hz; exact hnew x hx⟩
  have hpairs : ∀ k, (k = A ∨ k = Bc ∨ k = Cc) →
      (V.crossingPoint k, V'.crossingPoint (Fin.cast hnn (Equiv.swap A Bc k))) ∈
        {q | ∃ d, (d = c₁ ∨ d = c₂ ∨ d = c₃) ∧
          q = (F.plane (Q (d, true)).1 (s, (Q (d, true)).2),
            F.plane (Q' (d, true)).1 (s', (Q' (d, true)).2))} := fun k hk =>
    ⟨e k, (hmem k).1 (by simpa using hk), by rw [hpt, hpt', hswap]⟩
  cases hpar : par with
  | false =>
    have htt : t = ![c₁, c₂, c₃] := by simp [t, hpar]
    have hA : e.symm c₁ = A := e.symm_apply_eq.2 (by simp [A, he, htt])
    have hB' : e.symm c₂ = Bc := e.symm_apply_eq.2 (by simp [Bc, he, htt])
    have hC : e.symm c₃ = Cc := e.symm_apply_eq.2 (by simp [Cc, he, htt])
    obtain ⟨M, hMo, hMn, hMe⟩ := LinkDiagram.exists_three (v := fun x => Q (e x.1, x.2)) hnn h3
      hm'.symm hv hv' (a := A) (b := Bc) (c := Cc) rfl rfl rfl hsgn
      (by rw [← hA, ← hB', ← hC]; exact hdata.trans hpar)
      (by rw [← hA, ← hB', ← hC]; exact hargs.1) (by rw [← hA, ← hB', ← hC]; exact hargs.2)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hM)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hB)
      (by simp only [π', hA, hB', hC] at hk; exact hk)
    obtain ⟨hins, hins'⟩ : _ ∧ _ := hedges _ _ (by simp only [π', hA, hB', hC]; exact hMo)
      (by simp only [π', hA, hB', hC]; exact hMn)
    exact ⟨D, D', V, V', .three M, ⟨hagree, hins, hins',
      hcover _ _ (by simp only [π', hA, hB', hC]; exact hMe)⟩, hpairs⟩
  | true =>
    have htt : t = ![c₃, c₂, c₁] := by simp [t, hpar]
    have hA : e.symm c₃ = A := e.symm_apply_eq.2 (by simp [A, he, htt])
    have hB' : e.symm c₂ = Bc := e.symm_apply_eq.2 (by simp [Bc, he, htt])
    have hC : e.symm c₁ = Cc := e.symm_apply_eq.2 (by simp [Cc, he, htt])
    obtain ⟨M, hMo, hMn, hMe⟩ := LinkDiagram.exists_mirrorThree (v := fun x => Q (e x.1, x.2))
      hnn h3
      hm'.symm hv hv' (a := Cc) (b := Bc) (c := A) rfl rfl rfl hsgn
      (by rw [← hA, ← hB', ← hC]; exact hdata.trans hpar)
      (by rw [← hA, ← hB', ← hC]; exact hargs.1) (by rw [← hA, ← hB', ← hC]; exact hargs.2)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hM)
      (by rw [← hA, ← hB', ← hC]; simpa [hpos] using hB)
      (by simp only [π', hA, hB', hC] at hk; exact hk)
    obtain ⟨hins, hins'⟩ : _ ∧ _ := hedges _ _ (by simp only [π', hA, hB', hC]; exact hMo)
      (by simp only [π', hA, hB', hC]; exact hMn)
    exact ⟨D, D', V, V', .mirrorThree M, ⟨hagree, hins, hins',
      hcover _ _ (by simp only [π', hA, hB', hC]; exact hMe)⟩, hpairs⟩

end CurveFamily

end Canon
