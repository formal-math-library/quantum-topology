import Canon.Bridge.Proofs.CGP.State.Johnson.EigenColours

/-!
# The value of the network and the weight of the model, with eigen-coupons

The network with eigen-coupons at the points has a value that is not zero, and gives the model a
weight for which its lower coupon is an eigenvector of the twist at each point.

## Main results

* `Canon.UnrolledWeightModule.exists_eigenNetwork_value`
* `Canon.JohnsonModel.exists_eigenModelWeight`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

namespace Canon.UnrolledWeightModule

open RenormalizedInvariant SlicedTangle Generator

variable {r : ℕ} [r.AtLeastTwo]

/-- An equal coupon is an eigenvector at the same end. -/
lemma eigen_of_coupon_eq {s t s' t' : List (TangleEnd (UnrolledWeightModule r))}
    {f : CouponColour (UnrolledWeightModule r) s t}
    {f' : CouponColour (UnrolledWeightModule r) s' t'}
    (h : (Generator.coupon f : Generator (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))) = .coupon f') {n : ℕ} {c : ℂ}
    (he : (show endsObject id s' ⟶ endsObject id t' from f') ≫ lineInsert (colourTwist r) t' n =
      c • f') :
    (show endsObject id s ⟶ endsObject id t from f) ≫ lineInsert (colourTwist r) t n = c • f := by
  cases h
  exact he

set_option maxRecDepth 8000 in
/-- As `exists_network_value`, from the colours with eigen-coupons: the lower coupon is an
eigenvector of the twist at each point. -/
theorem exists_eigenNetwork_value (hr : 3 ≤ r) {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ p ∈ P, ¬ IsZero p.1)
    (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (k : ℤ) (Q : CouponColour (UnrolledWeightModule r) (gradingEnds r k) (gradingEnds r k))
      (ev : Fin P.length → ℂ), (∀ i, ev i ≠ 0) ∧
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → ∃ c : ℂ, c ≠ 0 ∧
        ((kirbyColour r α).sum fun U z => z • ((encircling true (gradingEnds r k) U).whiskerLeft
          P : WeightDiagram _ _).eval id couponColour) =
            c • (((ofGenerator (coupon Q)).whiskerLeft P : WeightDiagram (P ++ gradingEnds r k)
              (P ++ gradingEnds r k))).eval id couponColour) ∧
      ∀ {a : ℂ}, (∀ t : ℚ, a ≠ t) → ∀ {j₀ j₁ : ℂ} {J J' : List ℂ},
        (∀ j ∈ j₀ :: J, ∀ n : ℤ, j ≠ n) → (∀ j ∈ j₁ :: J', ∀ n : ℤ, j ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
        let V' := highestWeightModule r (-(a + 2 * s))
        let V := highestWeightModule r a
        ∃ (B : CouponColour (UnrolledWeightModule r) [] ((V', true) :: sideEnds r a (j₀ :: J) P k))
          (B' : CouponColour (UnrolledWeightModule r) []
            (dualEnds (sideEnds r a (j₀ :: J) P k) ++ [(V', false)]))
          (A : CouponColour (UnrolledWeightModule r) [(V', true), (V, true)]
            (loopEnds r (j₁ :: J')))
          (A' : CouponColour (UnrolledWeightModule r) [(V, false), (V', false)]
            (dualEnds (loopEnds r (j₁ :: J')))),
          (∀ i : Fin P.length,
            (show endsObject id [] ⟶ endsObject id ((V', true) :: sideEnds r a (j₀ :: J) P k)
              from B) ≫ lineInsert (colourTwist r) ((V', true) :: sideEnds r a (j₀ :: J) P k)
                ((loopEnds r (j₀ :: J)).length + 1 + i + 1) = ev i • B) ∧
          ∀ (β : ℂ) (gb : Fin ((j₀ :: J).map (highestWeightModule r)).length → ℂ)
            (ga : Fin ((j₁ :: J').map (highestWeightModule r)).length → ℂ),
            (∀ n : ℤ, β ≠ n) → (∀ i, ∀ n : ℤ, gb i ≠ n) → (∀ i, ∀ n : ℤ, ga i ≠ n) →
            ∃ w : ℂ, w ≠ 0 ∧ IsExtendedRenormalizedValue
              (fun c => network true V' V
                (bottomNetwork (x := (V', true)) (y := (V, true)) (j₀ :: J) B B'
                  ((ofGenerator (coupon Q)).whiskerLeft P)
                  ((c ∘ Fin.castAdd _) ∘ Fin.castAdd 1))
                ((c ∘ Fin.castAdd _) (Fin.natAdd _ 0))
                (topNetwork (x := (V', true)) (y := (V, true)) (j₁ :: J') A A'
                  (c ∘ Fin.natAdd _)))
              (Fin.append (Fin.append (fun i => kirbyColour r (gb i))
                fun _ : Fin 1 => kirbyColour r β) fun i => kirbyColour r (ga i)) w := by
  obtain ⟨k, Q, ev, hev, hQ, hs⟩ := exists_eigenNetworkColours hr hP hP0
  refine ⟨k, Q, ev, hev, fun α hα => ?_, fun {a} ha {j₀ j₁ J J'} hJ hJ' s hs1 => ?_⟩
  · obtain ⟨c, hc, h⟩ := hQ α hα
    refine ⟨c, hc, ?_⟩
    rw [← colourSum_one _ (fun d => (encircling true (gradingEnds r k) (d 0)).whiskerLeft P),
      colourSum_whiskerLeft, colourSum_one, eval_whiskerLeft]
    refine (congrArg (padLeft id P) h).trans ((padLeft_smul P c _).trans ?_)
    erw [eval_ofGenerator]
    rfl
  · intro V' V
    obtain ⟨B, B', A, A', he, hb, hA⟩ := hs ha hJ hJ' s hs1
    refine ⟨B, B', A, A', he, fun β gb ga hβ hgb hga => ?_⟩
    obtain ⟨Kb, hKb, hfb⟩ := exists_fusion_scalars hJ hgb
    obtain ⟨Ka, hKa, hfa⟩ := exists_fusion_scalars hJ' hga
    have hna : ∀ n : ℤ, -(a + 2 * s) ≠ n := fun n h => by
      refine ne_intCast_of_irrational ha (-n - 2 * s) ?_
      push_cast
      linear_combination -h
    have haT : a ∈ typicalParameters r := Or.inl (ne_intCast_of_irrational ha)
    refine ⟨pairFusionScalar r a * (∏ i, Kb i) * (∏ i, Ka i) * modifiedDim r (-(a + 2 * s)),
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pairFusionScalar_ne_zero haT) hKb) hKa)
        (modifiedDim_ne_zero (Or.inl hna)),
      isExtendedRenormalizedValue_network true (Or.inl hna) V (kirbyColour r β)
        (sum_kirbyColour_eval_encircling_pair haT hβ) _ _ _ _ ?_ ?_⟩
    · exact (colourSum_bottomNetwork (x := (V', true)) (j₀ :: J) B B' _ _ Kb hfb).trans
        (congrArg _ hb)
    · exact (colourSum_topNetwork (x := (V', true)) (j₁ :: J') A A' _ Ka hfa).trans
        (congrArg _ hA)

end Canon.UnrolledWeightModule

namespace Canon.JohnsonModel

open SlicedTangle UnrolledWeightModule RenormalizedInvariant ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- **The weight of the model, with eigen-coupons.** As `exists_modelWeight`; the lower coupons
are eigenvectors of the twist at the points. -/
theorem exists_eigenModelWeight (hr : 3 ≤ r) {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ e ∈ P, ¬ Limits.IsZero e.1)
    (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (k : ℤ) (phase : ℂ → ℂ) (ev : Fin P.length → ℂ), (∀ i, ev i ≠ 0) ∧
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → phase α ≠ 0) ∧
      ∀ {g p : ℕ}, 0 < p → ∀ (hp : p + 1 < g) {a : ℂ}, (∀ t : ℚ, a ≠ t) →
      ∀ {j : Fin g → ℂ}, (∀ i, ∀ n : ℤ, j i ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
        ∀ {n : ℕ} (pts : Fin n → TangleEnd (UnrolledWeightModule r))
        (hpts : List.ofFn pts = P ++ gradingEnds r k),
        let C := fun c => networkColouring ⟨g, p, n, by omega⟩ a s j pts c
        ∃ B : ∀ c, Boxes (C c) (CouponColour (UnrolledWeightModule r)),
          (∀ c, ∀ i : Fin P.length,
            (show endsObject id [] ⟶ endsObject id (C c).lowerEnds from (B c).lower) ≫
              lineInsert (colourTwist r) (C c).lowerEnds (2 * p + 2 + i) = ev i • (B c).lower) ∧
          ∀ β : Fin g → ℂ, (∀ i, ∀ n : ℤ, β i ≠ n) →
            ∃ c : Fin g → UnrolledWeightModule r,
              (∀ i, c i ∈ (kirbyColour r (β i)).support) ∧
              ∃ weight : ℂ, weight ≠ 0 ∧
                ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))), L.numComponents = 1 →
                ∀ (hd : Disjoint L.image (graph (C c) (B c)).1.image),
                (∀ u : Fin L.numComponents → UnrolledWeightModule r, ∀ i,
                  ∃ G' : SpaceRibbonGraph r,
                    (SpaceRibbonGraph.withLoops (graph (C c) (B c)) L u hd).IsIsotopic G' ∧
                    Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1)
                      (⟨word (C c) (B c) (pointsWord (C c)
                          ((encircling true (gradingEnds r k) (u i)).whiskerLeft P :
                            WeightDiagram _ _).slices),
                        isPath_word (C c) (B c) (isPath_pointsWord (C c) hpts
                          ((encircling true (gradingEnds r k) (u i)).whiskerLeft P :
                            WeightDiagram _ _).isPath)⟩ :
                        ClosedRibbonGraphDiagram (UnrolledWeightModule r))) →
                ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
                  SpaceRibbonGraph.valueWithLoops (graph (C c) (B c)) L
                    (fun _ => kirbyColour r α) = phase α * weight := by
  classical
  obtain ⟨k, Q, ev, hev, hQ, hs⟩ := exists_eigenNetwork_value hr hP hP0
  choose φ hφ0 hφ using hQ
  refine ⟨k, fun α => if h : ∀ n : ℤ, α ≠ n then φ α h else 0, ev, hev, fun α h => by
    simpa [dif_pos h] using hφ0 α h, fun {g p} hp0 hp {a} ha {j} hj s hs1 n pts hpts => ?_⟩
  let l₀ : Layout := ⟨g, p, 0, by omega⟩
  have hne₀ : (holes l₀ 0 p).map j ≠ [] := fun h => by
    simpa [l₀, length_holes (show p ≤ l₀.genus by simp [l₀]; omega), hp0.ne'] using
      congrArg List.length h
  have hne₁ : (holes l₀ (p + 1) g).map j ≠ [] := fun h => by
    have := congrArg List.length h
    simp [l₀, length_holes (show g ≤ l₀.genus by simp [l₀])] at this
    omega
  obtain ⟨j₀, J, hJ⟩ := List.exists_cons_of_ne_nil hne₀
  obtain ⟨j₁, J', hJ'⟩ := List.exists_cons_of_ne_nil hne₁
  have hJi : ∀ x ∈ j₀ :: J, ∀ n : ℤ, x ≠ n := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hJ ▸ hx)
    exact hj i
  have hJi' : ∀ x ∈ j₁ :: J', ∀ n : ℤ, x ≠ n := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hJ' ▸ hx)
    exact hj i
  intro C
  set V' := highestWeightModule r (-(a + 2 * (s : ℂ)))
  set V := highestWeightModule r a
  obtain ⟨B₀, B₀', A₀, A₀', he₀, hval⟩ := hs ha hJi hJi' s hs1
  let c₀ : Fin g → UnrolledWeightModule r := fun _ => V
  have hlow : (C c₀).lowerEnds =
      (V', true) :: (V, true) :: (loopEnds r (j₀ :: J) ++ (P ++ gradingEnds r k)) := by
    rw [lowerEnds_networkColouring, ← hJ, ← hpts]
    rfl
  have hmiddle : (C c₀).middleEnds = [(V', true), (V, true)] := middleEnds_networkColouring
  have hupper : (C c₀).upperEnds = loopEnds r (j₁ :: J') := by
    rw [upperEnds_networkColouring, ← hJ']
    rfl
  obtain ⟨Bx, hB, hB', hA, hA'⟩ := exists_boxes (C c₀)
    (Coupon := CouponColour (UnrolledWeightModule r)) hlow.symm
    (t := dualEnds (sideEnds r a (j₀ :: J) P k) ++ [(V', false)])
    (by
      rw [hlow, Colouring.mirrorEnds_eq_dualEnds]
      simp [sideEnds, dualEnds, TangleEnd.flip, V])
    hmiddle.symm (m' := [(V, false), (V', false)])
    (by rw [hmiddle, Colouring.mirrorEnds_eq_dualEnds]; rfl)
    hupper.symm (u' := dualEnds (loopEnds r (j₁ :: J')))
    (by rw [hupper, Colouring.mirrorEnds_eq_dualEnds]) B₀ B₀' A₀ A₀'
  have hlen : (loopEnds r (j₀ :: J)).length = 2 * p := by
    have h : (j₀ :: J).length = p := by
      rw [← hJ, List.length_map, length_holes (show p ≤ l₀.genus by simp [l₀]; omega), Nat.sub_zero]
    simp only [loopEnds, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, smul_eq_mul] at h ⊢
    omega
  refine ⟨fun c => Bx.withCircles c, fun c i => eigen_of_coupon_eq hB ?_, fun β hβ => ?_⟩
  · have h := he₀ i
    rwa [hlen, show 2 * p + 1 + i.1 + 1 = 2 * p + 2 + i.1 by ring] at h
  -- the middle with the coupon
  set M₀ : WeightDiagram (P ++ gradingEnds r k) (P ++ gradingEnds r k) :=
    (ofGenerator (Generator.coupon Q)).whiskerLeft P
  have hmid₀ : IsPath (Colouring.rowEnds (C c₀).lowerEnds) (pointsWord (C c₀) M₀.slices)
      (Colouring.rowEnds (C c₀).lowerEnds) :=
    isPath_pointsWord (C c₀) hpts M₀.isPath
  obtain ⟨w, hw0, hwv⟩ := hval (β ⟨p, by omega⟩)
    (fun i => β ((holes l₀ 0 p)[i.1]'(by
      have := i.2
      simp only [← hJ, List.length_map] at this
      exact this)))
    (fun i => β ((holes l₀ (p + 1) g)[i.1]'(by
      have := i.2
      simp only [← hJ', List.length_map] at this
      exact this)))
    (hβ _) (fun _ => hβ _) (fun _ => hβ _)
  have hword := isExtendedRenormalizedValue_word (C c₀) Bx (V' := V') (V := V)
    (by simp [C, networkColouring, V']) rfl j
    (fun i hi => if_neg hi) hpts (J := j₀ :: J) (J' := j₁ :: J') hJ hJ'
    hB hB' hA hA' M₀ hmid₀ (by
      rw [pointsWord, (C c₀).pointRow_zero, Colouring.mirrorEnds_eq_dualEnds, hlow]
      have e := lowerEnds_networkColouring (l := (⟨g, p, n, by omega⟩ : Layout)) (a := a)
        (s := s) (j := j) (pts := pts) (circle := c₀)
      rw [Colouring.lowerEnds_eq, Colouring.pointRow, List.take_of_length_le (by simp)] at e
      have e' : (C c₀).legPairs (holes ⟨g, p, n, by omega⟩ 0 (p + 1)) =
          (V', true) :: (V, true) :: loopEnds r (j₀ :: J) := by
        refine List.append_cancel_right (bs := List.ofFn pts) ?_
        rw [show (C c₀).point = pts from rfl] at *
        refine e.trans ?_
        rw [← hJ]
        rfl
      rw [e']
      simp [dualEnds, TangleEnd.flip])
    (fun i => kirbyColour r (β i)) hwv
  obtain ⟨value, hvalue, hsum⟩ := hword
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ Fintype.piFinset fun i => (kirbyColour r (β i)).support,
      value c ≠ 0 := by
    by_contra! h
    exact hw0 (hsum.trans (Finset.sum_eq_zero fun c hc => by rw [h c hc, mul_zero]))
  refine ⟨c, Fintype.mem_piFinset.1 hc, value c, hcv, fun L hL hd hdraw α hα => ?_⟩
  -- the outside of the middle
  set post := Colouring.mirrorEnds (C c).lowerEnds
  set row := (C c).pointRow 0 ++ ((P ++ gradingEnds r k) ++ post)
  have hrow : Colouring.rowEnds (C c).lowerEnds = row := by
    rw [rowEnds_lowerEnds, show List.ofFn (C c).point = _ from hpts]
  set first : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
    [⟨[], .coupon (Bx.withCircles c).lower, []⟩,
      ⟨(C c).lowerEnds, .coupon (Bx.withCircles c).lowerMirror, []⟩]
  obtain ⟨rest, hrest⟩ : ∃ rest, ∀ mid, word (C c) (Bx.withCircles c) mid =
      first ++ mid ++ rest := ⟨_, fun mid => by simp only [word, List.append_assoc]; rfl⟩
  obtain ⟨t, h1, h2⟩ := isPath_append_iff.1
    (hrest [] ▸ isPath_word (C c) (Bx.withCircles c) (mid := []) rfl)
  obtain rfl : t = row := by
    rw [← hrow]
    simp [first, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, Colouring.rowEnds,
      eq_comm] at h1 ⊢
    exact h1.2
  let b : WeightDiagram [] row := ⟨first, by simpa using h1⟩
  let A : WeightDiagram row [] := ⟨rest, h2⟩
  let Z : WeightDiagram (P ++ gradingEnds r k) (P ++ gradingEnds r k) → WeightDiagram row row :=
    fun M => (M.whiskerRight post).whiskerLeft ((C c).pointRow 0)
  have hZ : ∀ M, ((b.comp (Z M)).comp A).slices =
      word (C c) (Bx.withCircles c) (pointsWord (C c) M.slices) := fun M => by
    rw [hrest]
    simp [b, A, Z, SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
      pointsWord, post, Slice.whisker, Function.comp_def]
  have he : ((V', true) : TangleEnd (UnrolledWeightModule r)) ∈ row := by
    rw [← hrow, Colouring.rowEnds]
    refine List.mem_append_left _ ?_
    rw [show (C c).lowerEnds = (C c₀).lowerEnds from rfl, hlow]
    exact List.mem_cons_self
  have hproj : Projective ((V', true) : TangleEnd (UnrolledWeightModule r)).1 :=
    projective_highestWeightModule fun m h =>
      ne_intCast_of_irrational ha (-m - 2 * s) (by push_cast; linear_combination -h)
  have hcoupon : value c = typicalTrace r _ (endsObject_mem_ideal he hproj)
      (A.eval id couponColour ≫ b.eval id couponColour ≫ (Z M₀).eval id couponColour) := by
    refine (isProjectiveRenormalizedValue_unique (hvalue c hc) ?_).trans
      (congrArg (fun f => typicalTrace r _ (endsObject_mem_ideal he hproj)
        (A.eval id couponColour ≫ f)) (eval_comp _ _ _ _))
    convert isProjectiveRenormalizedValue_comp he hproj (b.comp (Z M₀)) A using 1
    exact SlicedTangle.ext (hZ M₀).symm
  have key : ∀ N, N = 1 → ∀ (i : Fin N) (Ω : UnrolledWeightModule r →₀ ℂ)
      (T : UnrolledWeightModule r → WeightDiagram row row),
      colourSum (fun _ : Fin N => Ω) (fun d => T (d i)) =
        colourSum (fun _ : Fin 1 => Ω) (fun d => T (d 0)) := by
    rintro _ rfl i Ω T
    rw [Subsingleton.elim i 0]
  let i₀ : Fin L.numComponents := ⟨0, by omega⟩
  simp only [dif_pos hα]
  rw [hcoupon]
  refine SpaceRibbonGraph.valueWithLoops_eq_mul_of_middle _ hd he hproj b A
    (fun u => Z ((encircling true (gradingEnds r k) (u i₀)).whiskerLeft P)) (fun u _ => ?_) ?_
  · obtain ⟨G', hiso, hdr⟩ := hdraw u i₀
    refine ⟨G', hiso, ?_⟩
    convert hdr using 1
    exact SlicedTangle.ext (hZ _)
  · rw [key _ hL i₀ _ fun U => Z ((encircling true (gradingEnds r k) U).whiskerLeft P),
      colourSum_whiskerLeft, colourSum_whiskerRight, colourSum_one, hφ α hα]
    erw [padRight_smul, padLeft_smul]
    refine congrArg _ ?_
    simp only [Z, M₀, eval_whiskerLeft]
    erw [eval_whiskerRight, eval_whiskerLeft]

end Canon.JohnsonModel

end
