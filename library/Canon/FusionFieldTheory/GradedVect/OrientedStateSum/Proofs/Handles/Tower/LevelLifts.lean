/-
The cut shifts of the two levels of a step and the squares of its outer parts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HybridLevel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PlaneLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabSteps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.TopSlab

/-!
# The lifts of the planar levels of a step

The shift of a level of a tower, cut at the ends of a slab, leads from the end of the step of
either chain at that level to the stabilised cut planar level. Over an outer part of the step the
shifts of its two levels and the stabilised motion to the hybrid level fit together by squares.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_levelCutLift`: the cut shift of a level.
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_forwardPlaneLifts`,
  `FusionFieldTheory.Handles.Tower.LevelChains.exists_reversedPlaneLifts`: **the lifts.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- A point outside the inner ends of the windows of radius `r` round the ends of a slab is at
least the half width less `r` from its centre. -/
theorem abs_le_of_outside {m w r x : ℝ} (h : x ≤ m - w + r ∨ m + w - r ≤ x) :
    w - r ≤ |x - m| := by
  rcases h with h | h
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

namespace LevelChains

open Stabilise CosliceTwo

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
  {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam c η} (T : LevelChains φ φ' hΦ M)

/-- The intervals of the surface of a level are the outer ones and the unit interval. -/
theorem q_intervals (l : Fin (g + 1)) :
    (T.q l).1.1 = outerFamily T.pos (IntSimplex.unit _ 0) := by
  obtain ⟨p', hp, hpI, -⟩ := exists_tuple_heq
    (k' := fun i : Fin 2 => surfaceSteps i.castSucc) (funext fun i => by fin_cases i <;> rfl)
    (fun i => (chainIntervals T.ts T.mono T.pos (Fin.castSucc i)).reindex
      (loopIndexMap 2 (vertexIndex l.succ) (Fin.castSucc i)).toOrderHom) (T.p l) (T.p_intervals l)
  rw [← T.stabilise l, stabiliseLevel_app hΦ (T.p l) p' hp]
  show prodIntervals p'.1.1 = _
  rw [hpI]
  funext k
  fin_cases k <;> refine IntSimplex.ext (funext₂ fun j _ => ?_) (funext₂ fun j _ => ?_)
  all_goals fin_cases j
  all_goals rfl

/-- The intervals of a cut level are the outer ones, cut. -/
theorem cut_intervals {P : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} {l : Fin (g + 1)} {j : Fin g}
    (hP : P.1.1 = (T.p l).1.1) (hq : IsSlabCut j T.ε P q) (k : Fin 2) :
    q.1.1 k ≍
      cutFamily _ (monotone_slabValues j) T.pos (IntSimplex.unit _ 0) k.castSucc := by
  obtain ⟨_, _, _, _, hI⟩ := hq.intervals
  rw [hI]
  fin_cases k
  · refine heq_of_eq ((congrFun hP 0).trans ((eq_of_heq (T.p_intervals l 0)).trans ?_))
    exact IntSimplex.ext (funext₂ fun k _ => rfl) (funext₂ fun k _ => rfl)
  · have h := (congrFun hP 1).trans (eq_of_heq (T.p_intervals l 1))
    refine heq_of_eq (IntSimplex.ext (funext₂ fun k u => ?_) (funext₂ fun k u => ?_))
    all_goals
      change Fin 4 at k
      fin_cases k
    all_goals first
      | rfl
      | exact congrArg (fun I : IntSimplex 1 0 => I.a 0 u) h
      | exact congrArg (fun I : IntSimplex 1 0 => I.b 0 u) h
      | exact congrArg (fun I : IntSimplex 1 0 => I.a 1 u) h
      | exact congrArg (fun I : IntSimplex 1 0 => I.b 1 u) h

variable [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']

omit [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The cut shift of a level.** A shift of the level `l` by frames of normal vectors to the
vertex `k` of a chain of the height `T'` of the sign of the chain `i` leads, cut at the ends of
the slab `j`, from the end at that level of a step to the stabilised cut planar level. -/
theorem exists_levelCutLift (l : Fin (g + 1)) (j : Fin g) (i : Fin 2)
    {T' : EuclideanSpace ℝ (Fin 3) → ℝ} (hT' : T' = fun q => chainSign i * height g lam q)
    {m : ℕ} {ts' : Fin (m + 1) → ℝ} {hts' : Monotone ts'} {k : Fin (m + 1)}
    (hk : ts' k = chainSign i * T.ts l.succ)
    {t : (((oriented E').obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts' hts' T.pos)
    (htG : t.1.2 0 = heightGraph T' (T.F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({q : EuclideanSpace ℝ (Fin 3) // ts' 0 - T.ε < T' q ∧ T' q < ts' (Fin.last m) + T.ε},
        EuclideanSpace ℝ (Fin 3)))))
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
      ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    {x : (closedCells 2 (n := 1) (oriented E')).Obj}
    (hx : ((closedCells 2 (n := 1) (oriented E')).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op).app (op ⦋0⦌) (loopedCell (oriented E') ⦋m⦌ t ht) =
        (closedCells 2 (n := 1) (oriented E')).objZero x)
    {s : hoCat.mk (surfaceObj (T.q l) (T.surface l).hasUnitFaces) ≅ hoCat.mk x}
    (hs : IsNormalShift T.normal i T' (ts' k) (height g lam) (T.ts l.succ)
      (fun a => (chainIntervals ts' hts' T.pos a).reindex
        (loopIndexMap 2 (vertexIndex k) a).toOrderHom) s)
    {ks : Fin 2 → ℝ} {hks : Monotone ks} {v : Fin 2} (hv : ks v = chainSign i * T.ts l.succ)
    {e : C({z : EuclideanSpace ℝ (Fin 3) // ks 0 - T.ε < T' z ∧ T' z < ks 1 + T.ε},
      OrthonormalFrameB 3 E')} (he : ∀ z h, e ⟨z, h⟩ = T.F₀ z)
    {p : (((oriented E').obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (hpI : p.1.1 = stepIntervals _ (monotone_slabValues j) ks hks T.pos)
    (hpG : p.1.2 0 = heightGraph T' e)
    {qc : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} (hqc : IsSlabCut j T.ε (T.p l) qc) :
    ∃ s₁ s₂ : (((oriented E').obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌,
      (s₁.1.1 = cutFamily _ (monotone_slabValues j) T.pos
          ((levelIntervals (fun _ : Fin 1 => chainSign i * T.ts l.succ) monotone_const
            T.pos).spatial fun _ => 0) ∧
        s₁.1.2 0 = retimedGraph T' (fun u => Real.smoothTransition (u.1 1))
          (fun _ => chainSign i * T.ts l.succ) s₁.1.1 T.F₀ ∧
        s₂.1.1 = cutFamily _ (monotone_slabValues j) T.pos (mixIntervals
          (levelIntervals (fun _ : Fin 1 => chainSign i * T.ts l.succ) monotone_const T.pos)
          (IntSimplex.unit _ 0)) ∧
        s₂.1.2 0 = T.normal.liftGraph i (fun _ q => height g lam q - T.ts l.succ) (shiftAngle i)
          shiftTime s₂.1.1) ∧
      IsCutLift s s₁ s₂ ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) s₁ =
        (((oriented E').obj (1 : ℕ)).map (endFace v).op).app (op ⦋0⦌) p ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) s₂ =
        (stabiliseCut hΦ).app (op ⦋0⦌) qc := by
  have hsign : |chainSign i| = 1 := by fin_cases i <;> simp [chainSign]
  have hs0 : chainSign i ≠ 0 := fun h => by simp [h] at hsign
  have hh : ContDiff ℝ ∞ (height g lam) := contDiff_height fun a => (M.lam_pos a).le
  have hTd : ContDiff ℝ ∞ T' := hT' ▸ contDiff_const.mul hh
  have hd : ∀ z u, fderiv ℝ T' z u = chainSign i * fderiv ℝ (height g lam) z u := fun z u => by
    rw [hT', ((hh.differentiable (by simp) z).hasFDerivAt.const_mul (chainSign i)).fderiv]
    rfl
  have hI : (fun a => (chainIntervals ts' hts' T.pos a).reindex
      (loopIndexMap 2 (vertexIndex k) a).toOrderHom) =
      outerFamily T.pos (levelIntervals (fun _ : Fin 1 => ts' k) monotone_const T.pos) := by
    funext a
    fin_cases a <;> refine IntSimplex.ext (funext₂ fun b _ => ?_) (funext₂ fun b _ => ?_)
    all_goals fin_cases b
    all_goals rfl
  obtain ⟨hlo, hhi⟩ := T.cut_bounds j
  have hab : centre g j - halfWidth g ≤ centre g j + halfWidth g := by linarith [halfWidth_pos j]
  obtain ⟨s₁, s₂, h₁I, h₁G, h₂I, h₂G, hcut, h₀, h₁⟩ := exists_cutLift hs hTd T.pos hab
    (by linarith [T.le_one]) (by linarith [T.le_one]) (monotone_slabValues j) hI (T.q_intervals l)
    (fun z hz hzx => by
      simp only [hd, mul_ne_zero_iff, ne_eq, hs0, not_false_eq_true, true_and]
      refine T.vary_slab l j z ?_ hzx
      rw [← one_mul |height g lam z - T.ts l.succ|, ← hsign, ← abs_mul, mul_sub, ← hk]
      rw [hT'] at hz
      exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    fun z hz hzx => T.vary_slab l j z (by rw [hz, sub_self, abs_zero]; exact T.pos.le) hzx
  refine ⟨s₁, s₂, ?_, hcut, ?_, ?_⟩
  · rw [hk] at h₁I h₁G h₂I
    exact ⟨h₁I, h₁G, h₂I, h₂G⟩
  · have hy : (((oriented E').obj (1 : ℕ)).map (loopIndexMap 2 (vertexIndex k)).op).app (op ⦋0⦌) t =
        (closedCells.toCell 2 (n := 1) (oriented E') (zeroIndex 1)).app (op ⦋0⦌) x := by
      rw [eq_ofCell_vertex ht hx]
      exact (closedCells.toCell_ofCell 2 (n := 1) (oriented E') _ _ _).symm
    have hyI : ((closedCells.toCell 2 (n := 1) (oriented E') (zeroIndex 1)).app (op ⦋0⦌) x).1.1 =
        outerFamily T.pos (levelIntervals (fun _ : Fin 1 => ts' k) monotone_const T.pos) := by
      rw [← hy, ← hI, ← htI]
      rfl
    have hsI : (StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) s₁).1.1 =
        cutFamily _ (monotone_slabValues j) T.pos
          (levelIntervals (fun _ : Fin 1 => ts' k) monotone_const T.pos) := by
      refine (congrArg (fun J a => (J a).spatial fun _ : Fin 1 => (0 : Fin 2)) h₁I).trans ?_
      funext a
      fin_cases a <;> rfl
    refine (stepEnd_eq_refinement (hxs := monotone_slabValues j) (hv.trans hk.symm)
      (fun z hz => ?_) (fun z h _ => he z h) htI htG hpI hpG hy
      (hy₀ := fun u => hyI ▸ (outerFamily_bounds T.pos _ (by linarith [T.le_one])
        (by linarith [T.le_one]) u).1)
      (hy₁ := fun u => hyI ▸ (outerFamily_bounds (a := centre g j - halfWidth g) T.pos _
        (by linarith [T.le_one]) (by linarith [T.le_one]) u).2)
      (hr := T.pos) (hab := hab) (hsI.trans (cutIntervals_eq_cutFamily hyI).symm) h₀).symm
    obtain ⟨ha, hb⟩ := abs_lt.1 hz
    have h0 := hts' (Fin.zero_le k)
    have h1 := hts' (Fin.le_last k)
    have hk0 := hks (Fin.zero_le v)
    have hk1 : ks v ≤ ks 1 := hks (Fin.le_last v)
    rw [hv, ← hk] at hk0 hk1
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨_, _, hp₀, hp₁, hpI'⟩ := hqc.intervals
    have hsI : (StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) s₂).1.1 =
        cutFamily _ (monotone_slabValues j) T.pos (IntSimplex.unit _ 0) := by
      refine (congrArg (fun J a => (J a).spatial fun _ : Fin 1 => (1 : Fin 2)) h₂I).trans ?_
      funext a
      fin_cases a
      · rfl
      · rfl
      · refine IntSimplex.ext (funext₂ fun b u => ?_) (funext₂ fun b u => ?_) <;>
          · have hu : Real.smoothTransition
                ((ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) u).1 1) = 1 := by
              rw [ExtSimplex.eq_vertex_zero u, ExtSimplex.map_vertex]
              simp [ExtSimplex.vertex, Real.smoothTransition.one]
            simp [cutFamily, mixIntervals, IntSimplex.spatial, IntSimplex.unit, hu]
    exact (stabiliseCut_eq_refinement hΦ hpI' hqc.long (T.stabilise l)
      (hy₀ := fun u => (T.q_intervals l).symm ▸ (outerFamily_bounds T.pos _
        (by linarith [T.le_one]) (by linarith [T.le_one]) u).1)
      (hy₁ := fun u => (T.q_intervals l).symm ▸ (outerFamily_bounds
        (a := centre g j - halfWidth g) T.pos _
        (by linarith [T.le_one]) (by linarith [T.le_one]) u).2)
      (hsI.trans (cutIntervals_eq_cutFamily (T.q_intervals l)).symm) h₁).symm

variable {qA qB : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} {κ : (lengthCells (planar E) ⦋3⦌) _⦋1⦌}

omit [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The stabilised motion to the hybrid level is a product which outside the ends of the slab
moves from the lower to the upper level. -/
theorem stabilised_hybrid (j : Fin g) (i : Fin 2)
    (hB : IsSlabCut j T.ε (T.p (σ j).castSucc) qB)
    (hκI : κ.1.1 = fun k => (qB.1.1 k).spatial fun _ : Fin 2 => (0 : Fin 1))
    (hκG : κ.1.2 0 = T.normal.planeGraph
      (fun s => T.hybridLevel j (Real.smoothTransition (s.1 1))) κ.1.1) :
    ((stabiliseCut hΦ).app (op ⦋1⦌) κ).1.1 =
        cutFamily _ (monotone_slabValues j) T.pos (IntSimplex.unit _ 1) ∧
      ((stabiliseCut hΦ).app (op ⦋1⦌) κ).1.2 0 = T.normal.liftGraph i
        (fun s => T.hybridLevel j (Real.smoothTransition (s.1 1))) (fun _ => 0) (fun _ => 1)
        ((stabiliseCut hΦ).app (op ⦋1⦌) κ).1.1 := by
  refine T.normal.stabiliseCut_planeGraph hΦ i κ (fun k => ?_) hκG
  rw [hκI]
  have h := T.cut_intervals rfl hB k
  fin_cases k
  all_goals
    refine heq_of_eq ((congrArg (fun J : IntSimplex _ 0 => J.spatial fun _ : Fin 2 => (0 : Fin 1))
      (eq_of_heq h)).trans ?_)
    rfl

omit [TopologicalSpace Q'] in
/-- **The lifts at a step of the chain of the height**: the cut shifts of both levels, from the
ends of the step to the stabilised cut levels, and the squares of the outer parts. -/
theorem exists_forwardPlaneLifts (j : Fin g) (hεη : T.ε < η) (hε : T.ε < halfWidth g)
    (hA : IsSlabCut j T.ε (T.p (σ j).succ) qA) (hB : IsSlabCut j T.ε (T.p (σ j).castSucc) qB)
    (hκI : κ.1.1 = fun k => (qB.1.1 k).spatial fun _ : Fin 2 => (0 : Fin 1))
    (hκG : κ.1.2 0 = T.normal.planeGraph
      (fun s => T.hybridLevel j (Real.smoothTransition (s.1 1))) κ.1.1)
    {hks : Monotone ![T.ts (σ j).castSucc.succ, T.ts (σ j).succ.succ]}
    {e : C({q : EuclideanSpace ℝ (Fin 3) // T.ts (σ j).castSucc.succ - T.ε < height g lam q ∧
      height g lam q < T.ts (σ j).succ.succ + T.ε}, OrthonormalFrameB 3 E')}
    (he : ∀ q h, e ⟨q, h⟩ = T.F₀ q)
    {p : (((oriented E').obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (hpI : p.1.1 = stepIntervals _ (monotone_slabValues j) _ hks T.pos)
    (hpG : p.1.2 0 = heightGraph (height g lam) e) :
    ∃ s₁ s₂ : Fin 2 → (((oriented E').obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌,
      (IsCutLift (T.sh (σ j).castSucc) (s₁ 0) (s₂ 0) ∧ IsCutLift (T.sh (σ j).succ) (s₁ 1) (s₂ 1)) ∧
      (∀ u, StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (s₁ u) =
        (((oriented E').obj (1 : ℕ)).map (endFace u).op).app (op ⦋0⦌) p) ∧
      (∀ u, StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (s₂ u) =
        (stabiliseCut hΦ).app (op ⦋0⦌) (![qB, qA] u)) ∧
      ∀ d : ⦋1⦌ ⟶ ⦋3⦌, d.toOrderHom 1 ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
        HasOuterSquares 0 p s₁ s₂ ((stabiliseCut hΦ).app (op ⦋1⦌) κ) d := by
  have hlam : ∀ a, 0 ≤ lam a := fun a => (M.lam_pos a).le
  have hT' : height g lam = fun q => chainSign 0 * height g lam q :=
    funext fun q => (one_mul (height g lam q)).symm
  have hv : ∀ l : Fin (g + 1), T.ts l.succ = chainSign 0 * T.ts l.succ := fun l => (one_mul _).symm
  obtain ⟨a₁, a₂, hfa, hca, ha₀, ha₁⟩ := T.exists_levelCutLift (σ j).castSucc j 0 hT' (hv _)
    T.t_intervals T.t_graph T.t_faces (T.objZero_x _) (T.shift_normal _) (v := 0) (hv _) he hpI hpG
    hB
  obtain ⟨b₁, b₂, hfb, hcb, hb₀, hb₁⟩ := T.exists_levelCutLift (σ j).succ j 0 hT' (hv _)
    T.t_intervals T.t_graph T.t_faces (T.objZero_x _) (T.shift_normal _) (v := 1) (hv _) he hpI hpG
    hA
  obtain ⟨hκI', hκG'⟩ := T.stabilised_hybrid j 0 hB hκI hκG
  obtain ⟨hK, hregion, hends, hout⟩ := slab_conditions hlam M.strictMono.monotone M.last
    T.le_eta M.slice M.region j (σ j) (M.outer j)
  rw [← T.succ_eq, ← T.succ_eq] at hK hregion hends hout
  refine ⟨![a₁, b₁], ![a₂, b₂], ⟨hca, hcb⟩, Fin.forall_fin_two.2 ⟨ha₀, hb₀⟩,
    Fin.forall_fin_two.2 ⟨ha₁, hb₁⟩, fun d hd => ?_⟩
  exact exists_outerSquares T.normal 0 (w := ![T.ts (σ j).castSucc.succ, T.ts (σ j).succ.succ])
    (contDiff_height hlam) (fun q => rfl) hT' T.pos T.le_one (T.step_le j) (hv _) (hv _) hK
    hregion hends hout (fun q => (he q.1 q.2).symm) hpI hpG
    (Fin.forall_fin_two.2 ⟨hfa.1, hfb.1⟩) (Fin.forall_fin_two.2 ⟨hfa.2.1, hfb.2.1⟩)
    (Fin.forall_fin_two.2 ⟨hfa.2.2.1, hfb.2.2.1⟩) (Fin.forall_fin_two.2 ⟨hfa.2.2.2, hfb.2.2.2⟩)
    hκI' hκG' (fun s q hq => T.hybridLevel_off j hεη hε _ (abs_le_of_outside hq)) d hd

omit [TopologicalSpace Q'] in
/-- **The lifts at a step of the chain of minus the height**: the cut shifts of both levels, from
the ends of the step to the stabilised cut levels, and the squares of the outer parts. -/
theorem exists_reversedPlaneLifts (j : Fin g) (hεη : T.ε < η) (hε : T.ε < halfWidth g)
    (hA : IsSlabCut j T.ε (T.p (σ j).succ) qA) (hB : IsSlabCut j T.ε (T.p (σ j).castSucc) qB)
    (hκI : κ.1.1 = fun k => (qB.1.1 k).spatial fun _ : Fin 2 => (0 : Fin 1))
    (hκG : κ.1.2 0 = T.normal.planeGraph
      (fun s => T.hybridLevel j (Real.smoothTransition (s.1 1))) κ.1.1)
    {hks : Monotone ![-T.ts (σ j).succ.succ, -T.ts (σ j).castSucc.succ]}
    {e : C({q : EuclideanSpace ℝ (Fin 3) // -T.ts (σ j).succ.succ - T.ε < -height g lam q ∧
      -height g lam q < -T.ts (σ j).castSucc.succ + T.ε}, OrthonormalFrameB 3 E')}
    (he : ∀ q h, e ⟨q, h⟩ = T.F₀ q)
    {p : (((oriented E').obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (hpI : p.1.1 = stepIntervals _ (monotone_slabValues j) _ hks T.pos)
    (hpG : p.1.2 0 = heightGraph (fun q => -height g lam q) e) :
    ∃ s₁ s₂ : Fin 2 → (((oriented E').obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌,
      (IsCutLift (T.sh' (σ j).castSucc) (s₁ 0) (s₂ 0) ∧
        IsCutLift (T.sh' (σ j).succ) (s₁ 1) (s₂ 1)) ∧
      (∀ u, StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (s₁ u) =
        (((oriented E').obj (1 : ℕ)).map (endFace u.rev).op).app (op ⦋0⦌) p) ∧
      (∀ u, StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (s₂ u) =
        (stabiliseCut hΦ).app (op ⦋0⦌) (![qB, qA] u)) ∧
      ∀ d : ⦋1⦌ ⟶ ⦋3⦌, d.toOrderHom 1 ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
        HasOuterSquares 1 p s₁ s₂ ((stabiliseCut hΦ).app (op ⦋1⦌) κ) d := by
  have hlam : ∀ a, 0 ≤ lam a := fun a => (M.lam_pos a).le
  have hT' : (fun q => -height g lam q) = fun q => chainSign 1 * height g lam q :=
    funext fun q => (neg_one_mul (height g lam q)).symm
  have hv : ∀ l : Fin (g + 1), -T.ts l.succ = chainSign 1 * T.ts l.succ := fun l =>
    (neg_one_mul _).symm
  have hk : ∀ l : Fin (g + 1), -T.ts l.succ.rev.rev = chainSign 1 * T.ts l.succ := fun l => by
    rw [Fin.rev_rev]
    exact hv l
  obtain ⟨a₁, a₂, hfa, hca, ha₀, ha₁⟩ := T.exists_levelCutLift (σ j).castSucc j 1 hT'
    (ts' := fun a => -T.ts a.rev) (k := (σ j).castSucc.succ.rev) (hk _)
    T.t'_intervals T.t'_graph T.t'_faces (T.objZero_y _) (T.shift'_normal _) (v := 1) (hv _) he
    hpI hpG hB
  obtain ⟨b₁, b₂, hfb, hcb, hb₀, hb₁⟩ := T.exists_levelCutLift (σ j).succ j 1 hT'
    (ts' := fun a => -T.ts a.rev) (k := (σ j).succ.succ.rev) (hk _)
    T.t'_intervals T.t'_graph T.t'_faces (T.objZero_y _) (T.shift'_normal _) (v := 0) (hv _) he
    hpI hpG hA
  obtain ⟨hκI', hκG'⟩ := T.stabilised_hybrid j 1 hB hκI hκG
  obtain ⟨hK, hregion, hends, hout⟩ := reversedSlab_conditions hlam M.strictMono.monotone M.last
    T.le_eta M.slice M.region j (σ j) (M.outer j)
  rw [← T.succ_eq, ← T.succ_eq] at hK hregion hends hout
  refine ⟨![a₁, b₁], ![a₂, b₂], ⟨hca, hcb⟩, Fin.forall_fin_two.2 ⟨ha₀, hb₀⟩,
    Fin.forall_fin_two.2 ⟨ha₁, hb₁⟩, fun d hd => ?_⟩
  exact exists_outerSquares T.normal 1 (w := ![T.ts (σ j).castSucc.succ, T.ts (σ j).succ.succ])
    (contDiff_height hlam) (fun q => height_reflectZ g lam q) hT' T.pos T.le_one (T.step_le j)
    (hv _) (hv _) hK hregion hends hout (fun q => (he q.1 q.2).symm) hpI hpG
    (Fin.forall_fin_two.2 ⟨hfa.1, hfb.1⟩) (Fin.forall_fin_two.2 ⟨hfa.2.1, hfb.2.1⟩)
    (Fin.forall_fin_two.2 ⟨hfa.2.2.1, hfb.2.2.1⟩) (Fin.forall_fin_two.2 ⟨hfa.2.2.2, hfb.2.2.2⟩)
    hκI' hκG' (fun s q hq => T.hybridLevel_off j hεη hε _ (abs_le_of_outside hq)) d hd

end LevelChains

end FusionFieldTheory.Handles.Tower
