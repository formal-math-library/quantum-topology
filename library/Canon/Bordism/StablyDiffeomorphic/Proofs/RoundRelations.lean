/-
The relations between the round disc and the round pair of pants.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundGluings

/-!
# The algebra of the round pair of pants

In a round model the ball is a unit of the pair of pants, which is commutative and invariant under
a cyclic permutation of its three legs when composed with itself, and the reversed pair of pants
is obtained from the pair of pants and the copairing, the ball followed by the reversed pair of
pants.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.pants_comm`, `pants_unit`, `pants_rotate`,
  `pants_frobenius`: the relations.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- An affine combination of two points of the first axis. -/
theorem pt_add_smul {n : ℕ} [NeZero n] (a b r : ℝ) :
    (pt a + r • pt b : EuclideanSpace ℝ (Fin n)) = pt (a + r * b) := by
  ext i
  simp [pt, PiLp.single_apply]
  split_ifs <;> simp

variable {m n : ℕ} [NeZero n] {Y : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}

namespace RoundModel

variable (M : RoundModel n Y o) {W : BordismB (ClosedOrientedManifold.empty m) Y}
  {P : BordismB (Y.sum Y) Y}

/-- Exchanging the two legs of the pair of pants gives the same class. -/
theorem pants_comm (hn : 2 ≤ n)
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    Hom.mk (P.relabelIn (ClosedOrientedManifold.sumComm Y Y)
      (ClosedOrientedManifold.preserves_sumComm Y Y)) = Hom.mk P := by
  have hL : ‖(pt (-(1 / 2)) : EuclideanSpace ℝ (Fin n))‖ + 2 * (1 / 4) ≤ 1 := by
    rw [norm_pt]; norm_num
  have hR : ‖(pt (1 / 2) : EuclideanSpace ℝ (Fin n))‖ + 2 * (1 / 4) ≤ 1 := by
    rw [norm_pt]; norm_num
  obtain ⟨h, hh, h₁, h₂⟩ := exists_isMove_two hn (s₁ := 1 / 4) (s₂ := 1 / 4) (t₁ := 1 / 4)
    (t₂ := 1 / 4) (c₁ := pt (-(1 / 2))) (c₂ := pt (1 / 2)) (d₁ := pt (1 / 2))
    (d₂ := pt (-(1 / 2))) (by norm_num) (by norm_num) hL hR (by rw [dist_pt]; norm_num)
    (by norm_num) (by norm_num) hR hL (by rw [dist_pt]; norm_num)
  refine (Realises.mk_eq_mk ((hP.map_emb hh.isEmb).congr ?_ ?_ (boundary_comp_isMove M hh))
    (hP.relabelIn _ _)).symm
  · rw [pants, hh.image_diff, image_union, image_ball_of_eqOn (by norm_num) h₁,
      image_ball_of_eqOn (by norm_num) h₂, (isRound_hom _ (by norm_num)).image_ball,
      (isRound_hom _ (by norm_num)).image_ball, union_comm]
  · refine (M.lift_comp_elim (A := Y) (B := Y) _ _ _).trans ((congrArg₂ Sum.elim
      (M.lift_comp_boundary fun v hv => h₁ v hv.le)
      (M.lift_comp_boundary fun v hv => h₂ v hv.le)).trans ?_)
    funext x
    rcases x with x | x <;> rfl

variable [T2Space X] [BoundarylessManifold I X]

omit [NeZero n] in
/-- Two thick shells compose to a thicker one. -/
theorem exists_comp_annulus {A B : ClosedOrientedManifold m} {V : BordismB A Y}
    {U : BordismB Y B} {a : A.carrier → X} {b : B.carrier → X} {c : EuclideanSpace ℝ (Fin n)}
    {r s R : ℝ} (hs : 0 < s) (hr : r ≤ 3 / 4 * s) (hR : 5 / 4 * s ≤ R)
    (hV : M.Realises V (annulus c r s) a (M.boundary (hom c s)))
    (hU : M.Realises U (annulus c s R) (M.boundary (hom c s)) b) :
    ∃ T : BordismB A B, (Hom.mk V).comp (Hom.mk U) = Hom.mk T ∧
      M.Realises T (annulus c r R) a b := by
  have hγ := isRound_hom c hs
  obtain ⟨T, hT, hTr⟩ := hV.comp hU (M.band_pos (isEmb_hom c hs))
    (fun y => M.posBand_zero _ y)
    (fun p => by
      obtain ⟨q, hq, hle, -, hd⟩ := M.dist_posBand hγ p
      show M.proj (M.posBand (hom c s) p) ∈ _ ↔ _
      simp only [annulus, mem_ofPred_eq, hd]
      rw [← hle]
      constructor
      · intro h
        nlinarith [h.2]
      · intro h
        constructor <;> nlinarith [(abs_lt.1 hq).1])
    (fun p => by
      obtain ⟨q, hq, -, hge, hd⟩ := M.dist_posBand hγ p
      show M.proj (M.posBand (hom c s) p) ∈ _ ↔ _
      simp only [annulus, mem_ofPred_eq, hd]
      rw [← hge]
      constructor
      · intro h
        nlinarith [h.1]
      · intro h
        constructor <;> nlinarith [(abs_lt.1 hq).2])
    (by
      rw [M.range_boundary_round hγ (isEmb_hom c hs).2.1]
      exact preimage_mono fun x hx => Metric.mem_sphere.2 (le_antisymm hx.1.2 hx.2.1))
  refine ⟨T, hT, hTr.congr ?_ rfl rfl⟩
  ext x
  simp only [annulus, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  · intro h
    rcases le_total (dist x c) s with h' | h'
    · exact Or.inl ⟨h.1, h'⟩
    · exact Or.inr ⟨h', h.2⟩

omit [NeZero n] [T2Space X] [BoundarylessManifold I X] in
/-- The cylinder between two concentric round spheres. -/
theorem realises_cylinder_hom (c : EuclideanSpace ℝ (Fin n)) {s r : ℝ} (hs : 0 < s)
    (hr : r = s * (2 / 3)) :
    M.Realises (cylinder Y) (annulus c r s) (M.boundary (hom c r)) (M.boundary (hom c s)) := by
  subst hr
  exact (M.realises_cylinder_pos (isEmb_hom c hs) (isRound_hom c hs)).congr rfl
    (by rw [hom_comp_smul]) rfl

omit [NeZero n] in
/-- The shell of radii `8 / 27` and `1` about the origin realises the identity. -/
theorem exists_realises_shell :
    ∃ V : BordismB Y Y, Hom.mk V = Hom.id Y ∧
      M.Realises V (annulus 0 (8 / 27) 1) (M.boundary (hom 0 (8 / 27))) (M.boundary (hom 0 1)) := by
  obtain ⟨T, hT, hTr⟩ := M.exists_comp_annulus (by norm_num : (0 : ℝ) < 4 / 9) (by norm_num)
    (by norm_num) (M.realises_cylinder_hom 0 (by norm_num) (by norm_num : (8 / 27 : ℝ) = _))
    (M.realises_cylinder_hom 0 (by norm_num) (by norm_num : (4 / 9 : ℝ) = 2 / 3 * (2 / 3)))
  obtain ⟨V, hV, hVr⟩ := M.exists_comp_annulus (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    (by norm_num) hTr (M.realises_cylinder_hom 0 (by norm_num) (by norm_num : (2 / 3 : ℝ) = 1 * _))
  exact ⟨V, by rw [← hV, ← hT]; exact ((Hom.comp_id _).trans (Hom.comp_id _)), hVr⟩

/-- **The ball is a unit of the pair of pants.** -/
theorem pants_unit (hn : 2 ≤ n)
    (hW : M.Realises W (Metric.closedBall 0 1) isEmptyElim (M.boundary id))
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    (Hom.mk (W.sum (cylinder Y))).comp (Hom.mk P) =
      Hom.ofDiffeo (ClosedOrientedManifold.emptySum Y)
        (ClosedOrientedManifold.preserves_emptySum Y) := by
  set cL : EuclideanSpace ℝ (Fin n) := pt (-(1 / 2)) with hcL
  set cR : EuclideanSpace ℝ (Fin n) := pt (1 / 2) with hcR
  have h₁ : M.Realises W (Metric.closedBall cL (1 / 4) \ ∅) isEmptyElim
      (M.boundary (hom cL (1 / 4))) :=
    (hW.map_emb (isEmb_hom cL (by norm_num : (0 : ℝ) < 1 / 4))).congr
      (by rw [sdiff_empty, (isRound_hom cL (by norm_num)).image_closedBall])
      (funext fun x => isEmptyElim x) (M.lift_comp_boundary fun v _ => rfl)
  have h₂ : M.Realises (cylinder Y) (Metric.closedBall cR (1 / 4) \ Metric.ball cR (1 / 6))
      (M.boundary (hom cR (1 / 6))) (M.boundary (hom cR (1 / 4))) :=
    (M.realises_cylinder_hom cR (by norm_num) (by norm_num)).congr
      (by ext x; simp [annulus, and_comm]) rfl rfl
  obtain ⟨U, hU, hUr⟩ := M.exists_comp_legs hP h₁ h₂ (empty_subset _)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨h, hh, h₀, -⟩ := exists_isMove_two hn (c₁ := cR) (c₂ := cL) (d₁ := 0)
    (d₂ := pt (4 / 5)) (s₁ := 1 / 6) (s₂ := 1 / 16) (t₁ := 8 / 27) (t₂ := 1 / 20) (by norm_num)
    (by norm_num) (by rw [hcR, norm_pt]; norm_num) (by rw [hcL, norm_pt]; norm_num)
    (by rw [hcL, hcR, dist_pt]; norm_num) (by norm_num) (by norm_num)
    (by rw [norm_zero]; norm_num) (by rw [norm_pt]; norm_num)
    (by rw [dist_zero_left, norm_pt]; norm_num)
  obtain ⟨V, hV, hVr⟩ := M.exists_realises_shell
  rw [hU, ← Hom.comp_id (Hom.ofDiffeo _ _), ← hV, Hom.ofDiffeo_comp_mk]
  refine Realises.mk_eq_mk ((hUr.map_emb hh.isEmb).congr ?_ ?_ ?_) (hVr.relabelIn _ _)
  · rw [empty_union, hh.image_diff, image_ball_of_eqOn (by norm_num) h₀,
      (isRound_hom _ (by norm_num)).image_ball]
    ext x
    simp [annulus, and_comm]
  · funext x
    rcases x with x | x
    · exact isEmptyElim x
    · exact congrFun (M.lift_comp_boundary fun v hv => h₀ v hv.le) x
  · rw [boundary_comp_isMove M hh]
    exact M.boundary_congr fun v _ => by simp [hom]

/-- **The pair of pants in the first leg of itself is invariant under the cyclic permutation of
the three legs.** -/
theorem pants_rotate (hn : 2 ≤ n)
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    (Hom.ofDiffeo ((ClosedOrientedManifold.sumComm (Y.sum Y) Y).trans
        (ClosedOrientedManifold.sumAssoc Y Y Y).symm)
      (preserves_trans (ClosedOrientedManifold.preserves_sumComm _ _)
        (ClosedOrientedManifold.preserves_sumAssoc_symm _ _ _))).comp
      ((Hom.mk (P.sum (cylinder Y))).comp (Hom.mk P)) =
      (Hom.mk (P.sum (cylinder Y))).comp (Hom.mk P) := by
  set cL : EuclideanSpace ℝ (Fin n) := pt (-(1 / 2)) with hcL
  set cR : EuclideanSpace ℝ (Fin n) := pt (1 / 2) with hcR
  have hL := isEmb_hom cL (by norm_num : (0 : ℝ) < 1 / 4)
  have e₁ : hom cL (1 / 4) ∘ hom cL (1 / 4) = hom (pt (-(5 / 8))) (1 / 16) := by
    rw [hom_comp_hom, hcL, pt_add_smul]
    norm_num
  have e₂ : hom cL (1 / 4) ∘ hom cR (1 / 4) = hom (pt (-(3 / 8))) (1 / 16) := by
    rw [hom_comp_hom, hcL, hcR, pt_add_smul]
    norm_num
  have e₁' : hom cL (1 / 4) '' Metric.ball cL (1 / 4) =
      Metric.ball (pt (-(5 / 8)) : EuclideanSpace ℝ (Fin n)) (1 / 16) := by
    rw [← (isRound_hom cL (by norm_num)).image_ball, ← image_comp, e₁,
      (isRound_hom _ (by norm_num)).image_ball]
  have e₂' : hom cL (1 / 4) '' Metric.ball cR (1 / 4) =
      Metric.ball (pt (-(3 / 8)) : EuclideanSpace ℝ (Fin n)) (1 / 16) := by
    rw [← (isRound_hom cR (by norm_num)).image_ball, ← image_comp, e₂,
      (isRound_hom _ (by norm_num)).image_ball]
  have h₁ : M.Realises P (Metric.closedBall cL (1 / 4) \
      (Metric.ball (pt (-(5 / 8))) (1 / 16) ∪ Metric.ball (pt (-(3 / 8))) (1 / 16)))
      (Sum.elim (M.boundary (hom (pt (-(5 / 8))) (1 / 16)))
        (M.boundary (hom (pt (-(3 / 8))) (1 / 16)))) (M.boundary (hom cL (1 / 4))) :=
    (hP.map_emb hL).congr
      (by rw [pants, image_sdiff hL.2.1, image_union, e₁', e₂',
        (isRound_hom cL (by norm_num)).image_closedBall])
      ((M.lift_comp_elim (A := Y) (B := Y) _ _ _).trans (congrArg₂ Sum.elim
        (M.lift_comp_boundary fun v _ => congrFun e₁ v)
        (M.lift_comp_boundary fun v _ => congrFun e₂ v)))
      (M.lift_comp_boundary fun v _ => rfl)
  have h₂ : M.Realises (cylinder Y) (Metric.closedBall cR (1 / 4) \ Metric.ball cR (1 / 6))
      (M.boundary (hom cR (1 / 6))) (M.boundary (hom cR (1 / 4))) :=
    (M.realises_cylinder_hom cR (by norm_num) (by norm_num)).congr
      (by ext x; simp [annulus, and_comm]) rfl rfl
  obtain ⟨U, hU, hUr⟩ := M.exists_comp_legs hP h₁ h₂
    (union_subset (fun x hx => mem_closedBall.2 ((dist_triangle x (pt (-(5 / 8))) _).trans (by
        have := mem_ball.1 hx
        rw [dist_pt]
        norm_num
        linarith)))
      fun x hx => mem_closedBall.2 ((dist_triangle x (pt (-(3 / 8))) _).trans (by
        have := mem_ball.1 hx
        rw [dist_pt]
        norm_num
        linarith)))
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  rw [hU, Hom.ofDiffeo_comp_mk]
  let c : Fin 3 → EuclideanSpace ℝ (Fin n) := ![pt (-(5 / 8)), pt (-(3 / 8)), cR]
  let d : Fin 3 → EuclideanSpace ℝ (Fin n) := ![pt (-(3 / 8)), cR, pt (-(5 / 8))]
  let s : Fin 3 → ℝ := ![1 / 16, 1 / 16, 1 / 6]
  let t : Fin 3 → ℝ := ![1 / 16, 1 / 6, 1 / 16]
  obtain ⟨h, hh, he⟩ := exists_isMove_three hn (c := c) (d := d) (s := s) (t := t)
    (by intro i; fin_cases i <;> norm_num [s])
    (by intro i; fin_cases i <;> simp [c, s, hcR] <;> norm_num)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [c, s, hcR, Real.dist_eq] at hij ⊢ <;> norm_num)
    (by intro i; fin_cases i <;> norm_num [t])
    (by intro i; fin_cases i <;> simp [d, t, hcR] <;> norm_num)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [d, t, hcR, Real.dist_eq] at hij ⊢ <;> norm_num)
  refine (Realises.mk_eq_mk ((hUr.map_emb hh.isEmb).congr ?_ ?_ (boundary_comp_isMove M hh))
    (hUr.relabelIn _ _)).symm
  · have h0 : ∀ v, ‖v‖ ≤ 1 →
        h (hom (pt (-(5 / 8))) (1 / 16) v) = hom (pt (-(3 / 8))) (1 / 16) v := fun v hv => he 0 v hv
    have h1 : ∀ v, ‖v‖ ≤ 1 → h (hom (pt (-(3 / 8))) (1 / 16) v) = hom cR (1 / 6) v :=
      fun v hv => he 1 v hv
    have h2 : ∀ v, ‖v‖ ≤ 1 → h (hom cR (1 / 6) v) = hom (pt (-(5 / 8))) (1 / 16) v :=
      fun v hv => he 2 v hv
    rw [hh.image_diff, image_union, image_union,
      image_ball_of_eqOn (by norm_num) h0, image_ball_of_eqOn (by norm_num) h1,
      image_ball_of_eqOn (by norm_num) h2, (isRound_hom _ (by norm_num)).image_ball,
      (isRound_hom _ (by norm_num)).image_ball, (isRound_hom _ (by norm_num)).image_ball]
    rw [union_assoc (Metric.ball (pt (-(5 / 8))) (1 / 16)),
      union_comm (Metric.ball (pt (-(5 / 8))) (1 / 16))]
  · funext x
    rcases x with (x | x) | x
    · exact congrFun (M.lift_comp_boundary fun v hv => he 0 v hv.le) x
    · exact congrFun (M.lift_comp_boundary fun v hv => he 1 v hv.le) x
    · exact congrFun (M.lift_comp_boundary fun v hv => he 2 v hv.le) x

/-- The ball followed by the reversed pair of pants, a ball less a ball with two outgoing
ends. -/
theorem exists_copairing (hn : 2 ≤ n)
    (hW : M.Realises W (Metric.closedBall 0 1) isEmptyElim (M.boundary id))
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    ∃ T : BordismB (ClosedOrientedManifold.empty m) (Y.sum Y),
      (Hom.mk W).comp (Hom.mk P.reverse) = Hom.mk T ∧
      M.Realises T (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 4)) isEmptyElim
        (Sum.elim (M.boundary id) (M.boundary (mirror 0 (1 / 4)))) := by
  set a : EuclideanSpace ℝ (Fin n) := pt (3 / 4) with ha
  have hs : (0 : ℝ) < 1 / 16 := by norm_num
  have hna : ‖a‖ = 3 / 4 := by rw [ha, norm_pt]; norm_num
  have hd0 : dist a 0 = 3 / 4 := by rw [dist_zero_right, hna]
  have hγ := isRound_hom a hs
  obtain ⟨T, hT, hTr⟩ := Realises.comp (hW.map_emb (isEmb_hom a hs))
    ((M.realises_reverse_pants hn hP hs (by norm_num : (0 : ℝ) < 1 / 4)
      (by rw [hna]; norm_num) (by rw [norm_zero]; norm_num) (by rw [hd0]; norm_num)).congr rfl
      (M.lift_comp_boundary fun v _ => rfl).symm rfl)
    (M.band_pos (isEmb_hom a hs))
    (fun y => (M.posBand_zero _ y).trans
      (congrFun (M.lift_comp_boundary (γ := id) fun v _ => rfl) y).symm)
    (fun p => by
      obtain ⟨q, hq, hle, -, hd⟩ := M.dist_posBand hγ p
      show M.proj (M.posBand (hom a (1 / 16)) p) ∈ _ ↔ _
      rw [hγ.image_closedBall, mem_closedBall, hd, ← hle]
      constructor <;> intro h <;> linarith)
    (fun p => by
      obtain ⟨q, hq, -, hge, hd⟩ := M.dist_posBand hγ p
      show M.proj (M.posBand (hom a (1 / 16)) p) ∈ _ ↔ _
      rw [← hge]
      set x := M.proj (M.posBand (hom a (1 / 16)) p)
      constructor
      · intro h
        by_contra hc
        exact h.2 (Or.inl (mem_ball.2 (by linarith)))
      · intro h
        refine ⟨mem_closedBall_of_dist (c := a) le_rfl (by linarith [(abs_lt.1 hq).2]), ?_⟩
        rintro (hx | hx)
        · linarith [mem_ball.1 hx]
        · linarith [mem_ball.1 hx, dist_triangle a x 0, dist_comm a x, (abs_lt.1 hq).2])
    (by
      rw [hγ.image_closedBall,
        M.lift_comp_boundary (γ := id) (γ' := hom a (1 / 16)) fun v _ => rfl,
        M.range_boundary_round hγ (isEmb_hom a hs).2.1]
      exact preimage_mono fun x hx => Metric.mem_sphere.2
        (le_antisymm (mem_closedBall.1 hx.1) (not_lt.1 fun hc => hx.2.2 (Or.inl hc))))
  refine ⟨T, hT, hTr.congr ?_ (funext fun x => isEmptyElim x) rfl⟩
  rw [hγ.image_closedBall]
  ext x
  constructor
  · rintro (hx | hx)
    · refine ⟨mem_closedBall_of_dist (mem_closedBall.1 hx) (by linarith), fun h => ?_⟩
      linarith [mem_ball.1 h, mem_closedBall.1 hx, dist_triangle a x 0, dist_comm a x]
    · exact ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
  · rintro ⟨hx, hn⟩
    by_cases h : x ∈ Metric.ball a (1 / 16)
    · exact Or.inl (ball_subset_closedBall h)
    · exact Or.inr ⟨hx, fun h' => h'.elim h hn⟩

/-- **The reversed pair of pants is the pair of pants with the copairing in one leg.** -/
theorem pants_frobenius (hn : 2 ≤ n)
    (hW : M.Realises W (Metric.closedBall 0 1) isEmptyElim (M.boundary id))
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    ((Hom.ofDiffeo (ClosedOrientedManifold.sumEmpty Y).symm
        (preserves_symm _ (ClosedOrientedManifold.preserves_sumEmpty Y))).comp
      (Hom.tensor (Hom.id Y) ((Hom.mk W).comp (Hom.mk P.reverse)))).comp
      ((Hom.ofDiffeo (ClosedOrientedManifold.sumAssoc Y Y Y).symm
        (ClosedOrientedManifold.preserves_sumAssoc_symm Y Y Y)).comp
        (Hom.tensor (Hom.mk P) (Hom.id Y))) = Hom.mk P.reverse := by
  obtain ⟨T, hT, hTr⟩ := M.exists_copairing hn hW hP
  rw [hT]
  set cL : EuclideanSpace ℝ (Fin n) := pt (-(1 / 2)) with hcL
  set cR : EuclideanSpace ℝ (Fin n) := pt (1 / 2) with hcR
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have h16 : (0 : ℝ) < 1 / 16 := by norm_num
  have hnL : ‖cL‖ = 1 / 2 := by rw [hcL, norm_pt]; norm_num
  have hnR : ‖cR‖ = 1 / 2 := by rw [hcR, norm_pt]; norm_num
  have hD : (1 : ℝ) ≤ dist cL cR := by rw [hcL, hcR, dist_pt]; norm_num
  have hD' : (1 : ℝ) ≤ dist cR cL := by rwa [dist_comm]
  have hL := isRound_hom cL h4
  have hR := isRound_hom cR h4
  have hDr := isRound_mirror cR h16
  -- the lower half
  have eD : hom cR (1 / 4) ∘ mirror 0 (1 / 4) = mirror cR (1 / 16) := by
    rw [hom_comp_mirror]; norm_num
  have hT' : M.Realises T (Metric.closedBall cR (1 / 4) \ Metric.ball cR (1 / 16)) isEmptyElim
      (Sum.elim (M.boundary (hom cR (1 / 4))) (M.boundary (mirror cR (1 / 16)))) :=
    (hTr.map_emb (isEmb_hom cR h4)).congr
      (by rw [image_sdiff (isEmb_hom cR h4).2.1, hR.image_closedBall,
        ← (isRound_hom (0 : EuclideanSpace ℝ (Fin n)) h4).image_ball, ← image_comp, hom_comp_hom,
        (isRound_hom _ (by norm_num)).image_ball]; norm_num)
      (funext fun x => isEmptyElim x)
      ((M.lift_comp_elim (A := Y) (B := Y) _ _ _).trans (congrArg₂ Sum.elim
        (M.lift_comp_boundary fun v _ => rfl)
        (M.lift_comp_boundary fun v _ => congrFun eD v)))
  have hlo := (((M.realises_cylinder_hom cL h4 (by norm_num : (1 / 6 : ℝ) = _)).sum hT'
      (Set.disjoint_left.2 fun x hx hx' => by
        linarith [dist_triangle cL x cR, dist_comm cL x, hx.2, mem_closedBall.1 hx'.1])).relabelIn
      (ClosedOrientedManifold.sumEmpty Y).symm
      (preserves_symm _ (ClosedOrientedManifold.preserves_sumEmpty Y))).congr rfl
    (a' := M.boundary (hom cL (1 / 6))) (funext fun x => rfl) rfl
  -- the upper half
  have hup := ((hP.sum ((M.realises_cylinder_neg (isEmb_mirror cR h16) hDr).congr rfl rfl
      (by rw [mirror_comp_smul]))
      (Set.disjoint_left.2 fun x hx hx' => hx.2 (Or.inr (mem_ball.2 (by
        linarith [hx'.2]))))).relabelIn
      (ClosedOrientedManifold.sumAssoc Y Y Y).symm
      (ClosedOrientedManifold.preserves_sumAssoc_symm Y Y Y)).congr rfl
    (a' := Sum.elim (M.boundary (hom cL (1 / 4)))
      (Sum.elim (M.boundary (hom cR (1 / 4))) (M.boundary (mirror cR (1 / 16)))))
    (funext fun x => by rcases x with x | x | x <;> rfl) rfl
  -- the bands
  have hLp : ∀ p : ℝ × Y.carrier, M.proj (M.posBand (hom cL (1 / 4)) p) ∈
      Metric.ball cL (5 / 16) := fun p => by
    obtain ⟨q, hq', -, -, hd⟩ := M.dist_posBand hL p
    rw [mem_ball, hd]
    linarith [(abs_lt.1 hq').2]
  have hRp : ∀ p : ℝ × Y.carrier, 3 / 16 < dist (M.proj (M.posBand (hom cR (1 / 4)) p)) cR ∧
      dist (M.proj (M.posBand (hom cR (1 / 4)) p)) cR < 5 / 16 := fun p => by
    obtain ⟨q, hq', -, -, hd⟩ := M.dist_posBand hR p
    rw [hd]
    constructor <;> linarith [(abs_lt.1 hq').1, (abs_lt.1 hq').2]
  have hDp : ∀ p : ℝ × Y.carrier, dist (M.proj (M.negBand (mirror cR (1 / 16)) p)) cR < 5 / 64 :=
    fun p => by
    obtain ⟨q, hq', -, -, hd⟩ := M.dist_negBand hDr p
    rw [hd]
    linarith [(abs_lt.1 hq').2]
  have hb₂ := IsBand.sum (M.band_pos (isEmb_hom cR h4)) (M.band_neg (isEmb_mirror cR h16))
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', e⟩
      have h1 := (hRp p).1
      have h2 := hDp p'
      simp only [posBand, negBand] at h1 h2
      dsimp only at e
      rw [e] at h2
      linarith)
  have hband := IsBand.sum (M.band_pos (isEmb_hom cL h4)) hb₂
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨⟨t, y⟩, e⟩
      have h1 := mem_ball.1 (hLp p)
      simp only [posBand] at h1
      dsimp only at e
      rw [← e] at h1
      rcases y with y | y
      · have h2 := (hRp (t, y)).2
        simp only [posBand] at h2
        dsimp only [Sum.elim_inl] at h1
        linarith [dist_triangle cL (M.proj (M.lift (hom cR (1 / 4)) (M.collar (squash t, y)))) cR,
          dist_comm cL (M.proj (M.lift (hom cR (1 / 4)) (M.collar (squash t, y))))]
      · have h2 := hDp (t, y)
        simp only [negBand] at h2
        dsimp only [Sum.elim_inr] at h1
        linarith [dist_triangle cL
            (M.proj (M.lift (mirror cR (1 / 16)) (M.collar (-squash t, y)))) cR,
          dist_comm cL (M.proj (M.lift (mirror cR (1 / 16)) (M.collar (-squash t, y))))])
  obtain ⟨U, hU, hUr⟩ := hlo.comp hup hband
    (fun y => by
      rcases y with y | y | y
      exacts [M.posBand_zero _ y, M.posBand_zero _ y, M.negBand_zero _ y])
    (by
      rintro ⟨t, y | y | y⟩
      · show M.proj (M.posBand (hom cL (1 / 4)) (t, y)) ∈ _ ↔ t ≤ 0
        obtain ⟨q, hq', hle, -, hd⟩ := M.dist_posBand hL (t, y)
        set x := M.proj (M.posBand (hom cL (1 / 4)) (t, y))
        constructor
        · rintro (h | h)
          · exact hle.1 (by linarith [h.2])
          · linarith [mem_closedBall.1 h.1, dist_triangle cL x cR, dist_comm cL x,
              (abs_lt.1 hq').2]
        · intro ht
          exact Or.inl ⟨by linarith [(abs_lt.1 hq').1], by linarith [hle.2 ht]⟩
      · show M.proj (M.posBand (hom cR (1 / 4)) (t, y)) ∈ _ ↔ t ≤ 0
        obtain ⟨q, hq', hle, -, hd⟩ := M.dist_posBand hR (t, y)
        set x := M.proj (M.posBand (hom cR (1 / 4)) (t, y))
        constructor
        · rintro (h | h)
          · linarith [h.2, dist_triangle cR x cL, dist_comm cR x, (abs_lt.1 hq').2]
          · exact hle.1 (by linarith [mem_closedBall.1 h.1])
        · intro ht
          refine Or.inr ⟨mem_closedBall.2 (by linarith [hle.2 ht]), fun h => ?_⟩
          linarith [mem_ball.1 h, (abs_lt.1 hq').1]
      · show M.proj (M.negBand (mirror cR (1 / 16)) (t, y)) ∈ _ ↔ t ≤ 0
        obtain ⟨q, hq', -, hge, hd⟩ := M.dist_negBand hDr (t, y)
        set x := M.proj (M.negBand (mirror cR (1 / 16)) (t, y))
        constructor
        · rintro (h | h)
          · linarith [h.2, dist_triangle cR x cL, dist_comm cR x, (abs_lt.1 hq').2]
          · exact hge.1 (not_lt.1 fun hc => h.2 (mem_ball.2 (by linarith)))
        · intro ht
          refine Or.inr ⟨mem_closedBall.2 (by linarith [(abs_lt.1 hq').2]), fun h => ?_⟩
          linarith [mem_ball.1 h, hge.2 ht])
    (by
      rintro ⟨t, y | y | y⟩
      · show M.proj (M.posBand (hom cL (1 / 4)) (t, y)) ∈ _ ↔ 0 ≤ t
        obtain ⟨q, hq', -, hge, hd⟩ := M.dist_posBand hL (t, y)
        set x := M.proj (M.posBand (hom cL (1 / 4)) (t, y))
        constructor
        · rintro (h | h)
          · exact hge.1 (not_lt.1 fun hc => h.2 (Or.inl (mem_ball.2 (by linarith))))
          · linarith [h.2, dist_triangle cL x cR, dist_comm cL x, (abs_lt.1 hq').2]
        · intro ht
          refine Or.inl ⟨mem_closedBall_of_dist (c := cL) le_rfl
            (by linarith [(abs_lt.1 hq').2]), ?_⟩
          rintro (h | h)
          · linarith [mem_ball.1 h, hge.2 ht]
          · linarith [mem_ball.1 h, dist_triangle cL x cR, dist_comm cL x, (abs_lt.1 hq').2]
      · show M.proj (M.posBand (hom cR (1 / 4)) (t, y)) ∈ _ ↔ 0 ≤ t
        obtain ⟨q, hq', -, hge, hd⟩ := M.dist_posBand hR (t, y)
        set x := M.proj (M.posBand (hom cR (1 / 4)) (t, y))
        constructor
        · rintro (h | h)
          · exact hge.1 (not_lt.1 fun hc => h.2 (Or.inr (mem_ball.2 (by linarith))))
          · linarith [h.2, (abs_lt.1 hq').1]
        · intro ht
          refine Or.inl ⟨mem_closedBall_of_dist (c := cR) le_rfl
            (by linarith [(abs_lt.1 hq').2]), ?_⟩
          rintro (h | h)
          · linarith [mem_ball.1 h, dist_triangle cR x cL, dist_comm cR x, (abs_lt.1 hq').2]
          · linarith [mem_ball.1 h, hge.2 ht]
      · show M.proj (M.negBand (mirror cR (1 / 16)) (t, y)) ∈ _ ↔ 0 ≤ t
        obtain ⟨q, hq', hle, -, hd⟩ := M.dist_negBand hDr (t, y)
        set x := M.proj (M.negBand (mirror cR (1 / 16)) (t, y))
        constructor
        · rintro (h | h)
          · exact absurd (mem_ball.2 (by linarith [(abs_lt.1 hq').2]))
              fun hc => h.2 (Or.inr hc)
          · exact hle.1 (by linarith [h.2])
        · intro ht
          exact Or.inr ⟨by linarith [(abs_lt.1 hq').1], by linarith [hle.2 ht]⟩)
    (by
      rintro x ⟨(h | h), (h' | h')⟩
      · have hs : M.proj x ∈ Metric.sphere cL (1 / 4) := Metric.mem_sphere.2
          (le_antisymm h.2 (not_lt.1 fun hc => h'.2 (Or.inl (mem_ball.2 hc))))
        obtain ⟨y, hy⟩ : x ∈ range (M.boundary (hom cL (1 / 4))) := by
          rw [M.range_boundary_round hL (isEmb_hom cL h4).2.1]
          exact hs
        exact ⟨Sum.inl y, hy⟩
      · linarith [h.2, h'.2, dist_triangle cL (M.proj x) cR, dist_comm cL (M.proj x)]
      · have hs : M.proj x ∈ Metric.sphere cR (1 / 4) := Metric.mem_sphere.2
          (le_antisymm (mem_closedBall.1 h.1) (not_lt.1 fun hc => h'.2 (Or.inr (mem_ball.2 hc))))
        obtain ⟨y, hy⟩ : x ∈ range (M.boundary (hom cR (1 / 4))) := by
          rw [M.range_boundary_round hR (isEmb_hom cR h4).2.1]
          exact hs
        exact ⟨Sum.inr (Sum.inl y), hy⟩
      · have hs : M.proj x ∈ Metric.sphere cR (1 / 16) := Metric.mem_sphere.2
          (le_antisymm h'.2 (not_lt.1 fun hc => h.2 (mem_ball.2 hc)))
        obtain ⟨y, hy⟩ : x ∈ range (M.boundary (mirror cR (1 / 16))) := by
          rw [M.range_boundary_round hDr (isEmb_mirror cR h16).2.1]
          exact hs
        exact ⟨Sum.inr (Sum.inr y), hy⟩)
  rw [Hom.id, Hom.mk_tensor_mk, Hom.mk_tensor_mk, Hom.ofDiffeo_comp_mk, Hom.ofDiffeo_comp_mk, hU]
  refine Realises.mk_eq_mk hUr ((M.realises_reverse_pants hn hP (a := cL) (c := cR) (s := 1 / 6)
    (t := 1 / 24) (by norm_num) (by norm_num) (by rw [hnL]; norm_num) (by rw [hnR]; norm_num)
    (by linarith)).congr ?_ rfl ?_)
  · ext x
    constructor
    · rintro ⟨hx, hn⟩
      by_cases h1 : x ∈ Metric.ball cL (1 / 4)
      · exact Or.inl (Or.inl ⟨not_lt.1 fun hc => hn (Or.inl (mem_ball.2 hc)),
          (mem_ball.1 h1).le⟩)
      by_cases h2 : x ∈ Metric.ball cR (1 / 4)
      · by_cases h3 : x ∈ Metric.ball cR (1 / 16)
        · refine Or.inr (Or.inr ⟨?_, (mem_ball.1 h3).le⟩)
          have := not_lt.1 fun hc => hn (Or.inr (mem_ball.2 hc))
          linarith
        · exact Or.inl (Or.inr ⟨ball_subset_closedBall h2, h3⟩)
      exact Or.inr (Or.inl ⟨hx, fun h => h.elim h1 h2⟩)
    · rintro ((h | h) | (h | h))
      · refine ⟨mem_closedBall_of_dist (c := cL) h.2 (by linarith), ?_⟩
        rintro (h' | h')
        · linarith [mem_ball.1 h', h.1]
        · linarith [mem_ball.1 h', h.2, dist_triangle cL x cR, dist_comm cL x]
      · refine ⟨mem_closedBall_of_dist (c := cR) (mem_closedBall.1 h.1) (by linarith), ?_⟩
        rintro (h' | h')
        · linarith [mem_ball.1 h', mem_closedBall.1 h.1, dist_triangle cR x cL, dist_comm cR x]
        · exact h.2 (mem_ball.2 (by linarith [mem_ball.1 h']))
      · refine ⟨h.1, ?_⟩
        rintro (h' | h')
        · exact h.2 (Or.inl (mem_ball.2 (by linarith [mem_ball.1 h'])))
        · exact h.2 (Or.inr (mem_ball.2 (by linarith [mem_ball.1 h'])))
      · refine ⟨mem_closedBall_of_dist (c := cR) h.2 (by linarith), ?_⟩
        rintro (h' | h')
        · linarith [mem_ball.1 h', h.2, dist_triangle cR x cL, dist_comm cR x]
        · linarith [mem_ball.1 h', h.1]
  · norm_num
    rfl

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
