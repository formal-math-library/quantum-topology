import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairCell
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Attached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Contractible
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# The upper left boxes of the second pair step are maxima

A fold model of sign minus one with strictly concave critical values, a critical point whose two
times have given slots and labels in a given class, is a family of maxima of that class: the last
time `μ X - Y ^ 2` has negative definite second derivative.  Over the four frames of signs the
upper left boxes of the pair configuration are such models, one in each class, so their cell
attaches the maxima.

## Main definitions

* `CobordismLow.Sites.signClasses`: the classes of the upper left boxes of the signs.

## Main results

* `CobordismLow.Sites.IsFoldModel.isExtremumAt_neg`: such models are families of maxima.
* `CobordismLow.Sites.isExtremumAt_upperLeft_signFrames`: the upper left boxes of the signs.
* `CobordismLow.Sites.exists_attached_signFrames`: their cell attaches the maxima.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Filter Function Canon
  Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace CobordismLow.Sites.IsFoldModel

variable {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin 2 → ℕ} {m : ℕ}
  {D : MovingGrid P k} {μ : ℝ × P → ℝ} {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ} {β : Fin m}
  (h : IsFoldModel D μ (-1) F (some β)) {tag : (Fin 2 → ℝ) × P → ℝ × ℝ}
  (ha : ContinuousOn tag {q | foldTimes (-1) μ q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

include h ha in
/-- **A concave fold of sign minus one is a family of maxima.** -/
theorem isExtremumAt_neg (hμ : ∀ p, IsConcave fun x ↦ μ (x, p)) {c : P → ℝ}
    (hc : ∀ p, deriv (fun x ↦ μ (x, p)) (c p) = 0) {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (hends : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1)
    (hs : HasSlots D θ fun p ↦ ![c p, μ (c p, p)]) {C : Set (ℝ × ℝ)} (hC : IsOpen C)
    (hdet : ∀ q, foldTimes (-1) μ q ∈ D.span q.2 → Sites.frameDet (F q) ≠ 0)
    (hl : ∀ p J, IsFoldData (-1) (iteratedDeriv 2 (fun x ↦ μ (x, p)) (c p))
      (iteratedDeriv 3 (fun x ↦ μ (x, p)) (c p)) (F (![c p, 0], p)) (tag (![c p, 0], p)) J →
        (J.normalLabel, J.label.2) ∈ C) :
    IsExtremumAt (-1) C β θ (h.labelled ha g) := by
  have hP := h.isPatchOf ha g
  let G : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ := fun q ↦
    foldTimes (-1) μ (q.1, g q.2) 1
  have hG : IsSmoothAlongFibres G univ :=
    (((isSmoothAlongFibres_foldParam (ε := (-1 : ℝ)) h.smooth).pullback g.continuous).mono
      fun _ _ ↦ trivial).comp_left
        ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _))
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hD : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len, fibreDeriv G q =
      deriv (fun x ↦ μ (x, g q.2)) (q.1 0) • p₀ + (2 * (-1 : ℝ) * q.1 1) • p₁ := fun q ↦
    (hasFDerivAt_pi.1 (hasFDerivAt_foldTimes (ε := (-1 : ℝ)) h.smooth q.1 (g q.2)) 1).fderiv
  have hsign : ∀ q v, v ≠ 0 → 0 < (-1 : ℝ) * fibreDeriv (fibreDeriv G) q v v := fun q v hv ↦ by
    have hf : ContDiff ℝ ∞ fun x ↦ μ (x, g q.2) :=
      contDiff_iff_contDiffAt.2 fun x ↦ h.smooth.1 (x, g q.2) trivial
    have h₂ : HasDerivAt (deriv fun x ↦ μ (x, g q.2))
        (iteratedDeriv 2 (fun x ↦ μ (x, g q.2)) (q.1 0)) (q.1 0) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) _).hasDerivAt
    have e : fibreDeriv (fibreDeriv G) q =
        (iteratedDeriv 2 (fun x ↦ μ (x, g q.2)) (q.1 0) • p₀).smulRight p₀ +
          ((2 * (-1 : ℝ)) • p₁).smulRight p₁ := by
      show fderiv ℝ (fun u ↦ fibreDeriv G (u, q.2)) q.1 = _
      simp only [hD]
      exact (((h₂.comp_hasFDerivAt (f := fun u : Fin 2 → ℝ ↦ u 0) q.1
        (hasFDerivAt_apply 0 q.1)).smul_const p₀).add
          (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q.1).const_mul (2 * (-1 : ℝ))).smul_const
            p₁)).fderiv
    rw [e]
    simp only [p₀, p₁, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hneg := hμ (g q.2) (q.1 0)
    rcases eq_or_ne (v 0) 0 with h₀ | h₀
    · have h₁ : v 1 ≠ 0 := fun h₁ ↦ hv (funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))
      rw [h₀]
      nlinarith [mul_self_pos.2 h₁]
    · nlinarith [mul_pos (neg_pos.2 hneg) (mul_self_pos.2 h₀), mul_self_nonneg (v 1)]
  have hform : IsExtremumForm (-1) (h.labelled ha g).family.total univ :=
    ⟨3, _, _, G, hP, hG, hsign, fun _ _ ↦ rfl⟩
  have ht : ∀ p, foldTimes (-1) μ (![c p, 0], p) = ![c p, μ (c p, p)] := fun p ↦ by
    simp [foldTimes]
  have hdom : ∀ s, ((![c (g s), 0], s) : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) ∈
      ({q | (some β).isSome ∧ foldTimes (-1) μ (q.1, g q.2) ∈ D.span (g q.2)} :
        Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)) := fun s ↦
    ⟨rfl, (ht (g s)).symm ▸ hs.mem_span hends (g s)⟩
  have hzero : ∀ s, fibreDeriv G (![c (g s), 0], s) = 0 := fun s ↦ by
    rw [hD]
    simp [hc]
  let e₀ : Canon.TopologicalSimplex a.len → Bordism.Ambient 2 := fun s ↦
    inclLinear 2 3 (Patches.markPoint 0 ![c (g s), 0], foldTimes (-1) μ (![c (g s), 0], g s))
  have hcentre : ∀ s, IsCentre (h.labelled ha g) (e₀ s) s := fun s ↦
    (isCentre_iff hP hG (fun _ _ ↦ rfl) (hdom s)).2 (hzero s)
  have hσ : IsExtremum (h.labelled ha g) (-1) := ⟨hform, fun s ↦ ⟨_, hcentre s⟩⟩
  have he : ∀ s, Sites.centre (h.labelled ha g) s = e₀ s := fun s ↦
    (hσ.eq_centre (hcentre s)).symm
  refine ⟨hσ, h.hasCriticalPointsIn ha g (isOpenCondition_labelValues hC).isKernelDetermined hdet
    fun _ t X _ hd J hJ ↦ ?_, fun s ↦ ?_, fun s i ↦ ?_⟩
  · obtain rfl := eq_of_fold_critical (hμ (g t)) hd (hc (g t))
    exact hl _ J hJ
  · rw [he]
    obtain ⟨i, hi⟩ : ∃ i, (some β).toList.get i = β := (exists_get_toList_iff _ β).2 rfl
    exact ((foldPatches D μ (-1) F (some β)).mem_piece_iff g
      (fun i ↦ (foldPatches D μ (-1) F (some β)).label i = β) _).2
        ⟨i, ![c (g s), 0], hi, (hdom s).2, rfl⟩
  · rw [he]
    have e : (e₀ s).2 i = (![c (g s), μ (c (g s), g s)] : Fin 2 → ℝ) i := congrFun (ht (g s)) i
    rw [e]
    exact hs.slot_grid g i s

end CobordismLow.Sites.IsFoldModel

namespace CobordismLow.Sites

open CobordismLow.Local (unitIndex)

/-- A map of an extended simplex to the signs has one value. -/
theorem read_signSimplices {l : SimplexCategoryᵒᵖ} (u : signSimplices.obj l)
    (x : Canon.TopologicalSimplex l.unop.len) (y : Canon.TopologicalSimplex l.unop.len) :
    (stdReading (Bool × Bool)).read u x = (stdReading (Bool × Bool)).read u y :=
  HigherBord.ExtSimplex.apply_eq_of_discrete
    (u : C(HigherBord.ExtSimplex l.unop.len, Bool × Bool)) _ _

/-- The class of the upper left box over the signs: the first sign is turned. -/
def signClasses : signSimplices ⟶ Canon.discreteSSet (Bool × Bool) where
  app l := ↾fun u ↦
    (!((stdReading (Bool × Bool)).read u (stdSimplex.vertex 0)).1,
      ((stdReading (Bool × Bool)).read u (stdSimplex.vertex 0)).2)
  naturality l l' f := by
    ext u
    have e : (stdReading (Bool × Bool)).read (signSimplices.map f u) (stdSimplex.vertex 0) =
        (stdReading (Bool × Bool)).read u (stdSimplex.vertex 0) :=
      (DFunLike.congr_fun ((stdReading (Bool × Bool)).read_map f u) _).trans
        (read_signSimplices u _ _)
    exact congrArg (fun p : Bool × Bool ↦ (!p.1, p.2)) e

/-- The four classes are the simplices of the signs. -/
theorem isWeakEquivalence_signClasses : Canon.IsWeakEquivalence signClasses := by
  have : IsIso signClasses := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
      ⟨fun u v h ↦ ?_, fun b ↦ ?_⟩
    · let u' : C(HigherBord.ExtSimplex l.unop.len, Bool × Bool) := u
      let v' : C(HigherBord.ExtSimplex l.unop.len, Bool × Bool) := v
      refine ContinuousMap.ext (f := u') (g := v') fun s ↦ ?_
      have h₀ : (stdReading (Bool × Bool)).read u (stdSimplex.vertex 0) =
          (stdReading (Bool × Bool)).read v (stdSimplex.vertex 0) :=
        Prod.ext (Bool.not_inj_iff.1 (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      exact (HigherBord.ExtSimplex.apply_eq_of_discrete u' s _).trans
        (h₀.trans (HigherBord.ExtSimplex.apply_eq_of_discrete v' _ s))
    · exact ⟨ContinuousMap.const (HigherBord.ExtSimplex l.unop.len) ((!b.1, b.2) : Bool × Bool),
        Prod.ext (Bool.not_not b.1) rfl⟩
  exact Canon.IsWeakEquivalence.of_isIso _

/-- **The upper left boxes over the signs are maxima of their classes.** -/
theorem isExtremumAt_upperLeft_signFrames {l : SimplexCategoryᵒᵖ} (u : signSimplices.obj l) :
    IsExtremumAt (-1) (labelQuadrant (signClasses.app l u)) (0 : Fin 1) (fun _ ↦ OrderHom.id)
      (signFrames.upperLeftFamily (stdReading (Bool × Bool)) u) := by
  set p := (stdReading (Bool × Bool)).read u (stdSimplex.vertex 0)
  have hM : frameDet ![![signValue p.1, 0], ![0, 1]] ≠ 0 := by
    obtain ⟨σ, τ⟩ := p
    cases σ <;> simp [frameDet, signValue]
  have hgrid := isSaddleGrid_upperLeft (Bool × Bool)
  let F : (Fin 2 → ℝ) × (Bool × Bool) → Fin 2 → Fin 2 → ℝ := fun _ ↦
    ![![signValue p.1, 0], ![0, 1]]
  have hm : IsFoldModel (upperLeftGrid (Bool × Bool)) (fun q ↦ cellProfile q.1) (-1) F
      (some (0 : Fin 1)) :=
    { ne_zero := by norm_num
      smooth := hgrid.smooth
      continuousOn_frame := continuousOn_const
      frame_indep := fun _ _ ↦ linearIndependent_of_frameDet hM
      first := fun _ q X j ht hX ↦ (hgrid.le q j X hX).not_gt (ht 1).1
      last := fun _ q X j _ hd ↦ by
        rw [eq_of_fold_critical (hgrid.concave q) hd (hgrid.deriv_centre q)]
        exact hgrid.slots.notMem q 1 j }
  have e : signFrames.upperLeftFamily (stdReading (Bool × Bool)) u =
      hm.labelled (tag := fun _ ↦ (signValue p.1, signValue p.2)) continuousOn_const
        ((stdReading (Bool × Bool)).read u) := by
    let z : Local.Index.mk 1 Local.pairIndex ⟶ Local.Index.mk 1 unitIndex :=
      Local.faceHom Local.upperLeftVertices (Function.Embedding.refl (Fin 1)) ≫ 𝟙 _
    refine (signFrames.isFoldModel_pair z
      (upperLeft_mem (l := l) (𝟙 (Local.Index.mk 1 unitIndex)))).labelled_congr_on
      signFrames.labelAt.continuous.continuousOn ((stdReading (Bool × Bool)).read u) hm
      continuousOn_const ((stdReading (Bool × Bool)).read u)
      ((colour_faceHom_comp Local.upperLeftVertices _).trans
        (finSuccEquiv_succ (n := 1) (0 : Fin 1))) rfl
      (fun s X hX ↦ eqOn_cellProfile ?_) fun v s _ ↦ ?_
    · exact (hX.2.trans_eq (upperLeft_grid (Bool × Bool) _ 1).1.2).le.trans_eq (by norm_num)
    · have hs : (stdReading (Bool × Bool)).read u s = p := read_signSimplices u _ _
      exact ⟨by simp [F, signFrames, PairData.frameAt, hs],
        by simp [signFrames, PairData.labelAt, hs]⟩
  rw [e]
  refine hm.isExtremumAt_neg continuousOn_const _ hgrid.concave (c := fun _ ↦ -1)
    hgrid.deriv_centre hgrid.ends hgrid.slots (isOpen_labelQuadrant _) (fun _ _ ↦ hM)
    fun q J hJ ↦ ?_
  show _ ∈ labelQuadrant (!p.1, p.2)
  rw [hJ.hessian.normalLabel_eq hM hJ.label, hJ.label]
  obtain ⟨σ, τ⟩ := p
  cases σ <;> cases τ <;>
    simp [F, labelQuadrant, signValue, frameDet, labelX, labelY]

/-- **The births of indices one and two start from a cell attaching the maxima.** -/
theorem exists_attached_signFrames :
    ∃ (Z : Local.Diagram 2)
      (w₀ : (Local.part (Local.boundary 1 unitIndex)).toDiagram ⋙ tensorRight signSimplices ⟶
        DimensionTwo.Generation.birthSub.toDiagram)
      (a : DimensionTwo.Generation.birthSub.toDiagram ⟶ Z)
      (c : Local.corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight signSimplices ⟶ Z)
      (e : Z ⟶ DimensionTwo.Generation.maximumSub.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (Local.part (Local.boundary 1 unitIndex)).ι
        (tensorRight _)) a c ∧
      Local.IsLocal e ∧ a ≫ e = Local.Sub.homOfLE DimensionTwo.Generation.birthSub_le ∧
      c ≫ e ≫ DimensionTwo.Generation.maximumSub.ι =
        Functor.whiskerRight upperLeftRegion (tensorRight _) ≫
          signFrames.pairMap (stdReading (Bool × Bool)) :=
  exists_attached_maximum_cell signClasses isWeakEquivalence_signClasses _
    (fun _ u ↦ isExtremumAt_upperLeft_signFrames u)
    (fun hC hc _ _ _ hθ ↦ isContractible_extremumPart (Or.inr rfl) hθ hC hc) _

end CobordismLow.Sites
