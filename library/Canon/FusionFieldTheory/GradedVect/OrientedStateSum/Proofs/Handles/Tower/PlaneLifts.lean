/-
The outer parts of a step between the cut shifts of the two levels at its ends.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PartSquares

/-!
# The outer parts of a step and the shifts of its levels

An outer part of a step is joined to the degeneracy of an object at the lower value by a path
which at the lower end is the retiming of the cut shift there and at the upper end retimes the
band of the upper value to the lower one. Two squares join the latter, the cut shifts of both
levels and the motion of a stabilised planar level which on the outer part goes from one level to
the other.

## Main definitions

* `FusionFieldTheory.Handles.Tower.partEnd`: an end of a part of a step.
* `FusionFieldTheory.Handles.Tower.HasOuterSquares`: the path and the squares of a part.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_outerSquares`: **the squares of an outer part.**
* `FusionFieldTheory.Handles.Tower.NormalFrames.stabiliseCut_planeGraph`: a stabilised cut
  planar graph is a product.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- An end of a part of a step in the last direction. -/
def partEnd (v : Fin 2) : partObjIndex ⟶ partIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋1⦌
  | 2 => SimplexCategory.const ⦋0⦌ ⦋1⦌ v

/-- An end of a part of a step is the part of an end of the step. -/
theorem partEnd_comp_partFace (v : Fin 2) (d : ⦋1⦌ ⟶ ⦋3⦌) :
    partEnd v ≫ partFace d = cutPart d ≫ endFace v := by
  funext i
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- An end of a degenerate part is the object. -/
theorem partEnd_comp_partCollapse (v : Fin 2) : partEnd v ≫ partCollapse = 𝟙 partObjIndex := by
  funext i
  fin_cases i <;>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
      first
        | rfl
        | exact Subsingleton.elim (α := Fin 1) _ _))

variable {X X₂ Q Q' : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- The part `d` of a step `p` has a path to the degeneracy of an object, still at the lower end
with the first edge `s₁ i` of the cut shift there, and two squares with a common side between it,
the edges `s₁` and `s₂` of the cut shifts of the two levels and the edge `κ`, all over the part. -/
def HasOuterSquares (i : Fin 2)
    (p : (((oriented E).obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌)
    (s₁ s₂ : Fin 2 → (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌)
    (κ : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌)
    (d : ⦋1⦌ ⟶ ⦋3⦌) : Prop :=
  ∃ (po : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋0⦌)
    (P : (((oriented E).obj (1 : ℕ)).obj (op partIndex)) _⦋1⦌)
    (R₁ R₂ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌),
    let cut := (((oriented E).obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌)
    let side := fun v => (((oriented E).obj (1 : ℕ)).map (partEnd v).op).app (op ⦋1⦌) P
    ((((oriented E).obj (1 : ℕ)).obj (op partIndex)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op P =
        (((oriented E).obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) p ∧
      (((oriented E).obj (1 : ℕ)).obj (op partIndex)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op P =
        (((oriented E).obj (1 : ℕ)).map partCollapse.op).app (op ⦋0⦌) po ∧
      AvoidsIntervals (k := 1) (m := 2) po ∧ AvoidsIntervals (k := 1) (m := 2) P) ∧
    side 0 = cut (s₁ i) ∧
    AvoidsIntervals (k := 1) (m := 2) R₁ ∧ AvoidsIntervals (k := 1) (m := 2) R₂ ∧
    StableStrTuple.spatial (squareSide 0) R₁ =
      StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 2)) (cut (s₁ i.rev)) ∧
    StableStrTuple.spatial (squareSide' i.rev) R₁ = cut (s₁ i.rev) ∧
    StableStrTuple.spatial (squareSide' i) R₁ = side 1 ∧
    StableStrTuple.spatial (squareSide 1) R₁ = StableStrTuple.spatial (squareSide 0) R₂ ∧
    (∀ u, StableStrTuple.spatial (squareSide' u) R₂ = cut (s₂ u)) ∧
    StableStrTuple.spatial (squareSide 1) R₂ = cut κ

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [MulAction (Matrix.rotationGroup 3) Q']
  [TopologicalSpace X₂] {E₂ : X₂ → Type}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  {φ : Q → OrthonormalFrameB 2 E₂} {φ' : Q' → OrthonormalFrameB 3 E}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  {l : ℕ}

omit [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [MulAction (Matrix.rotationGroup 3) Q'] in
/-- Families of functions with the same values and differentials in the boxes have the same
products. -/
theorem NormalFrames.liftGraph_congr {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E}
    (N : NormalFrames φ φ' Φ f) (i : Fin 2)
    {G G' : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ} (θ τ : ExtSimplex l → ℝ)
    {K : Fin 3 → ℕ} (I : ∀ j, IntSimplex (K j) l)
    (h : ∀ s (q : EuclideanSpace ℝ (Fin 3)) t, (![q 1, q 0, t], s) ∈ boxFamily I →
      G s q = G' s q ∧ fderiv ℝ (G s) q = fderiv ℝ (G' s) q) :
    N.liftGraph i G θ τ I = N.liftGraph i G' θ τ I := by
  have key : ∀ {G G' : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ s (q : EuclideanSpace ℝ (Fin 3)) t, (![q 1, q 0, t], s) ∈ boxFamily I →
        G s q = G' s q ∧ fderiv ℝ (G s) q = fderiv ℝ (G' s) q) →
      N.liftGraph i G θ τ I ⊆ N.liftGraph i G' θ τ I := by
    rintro G G' h _ ⟨s, q, a, t, c, hw, hT, hb, ha, rfl⟩
    obtain ⟨hv, hd⟩ := h s q t hb
    have hg : ∇ (G' s) q = ∇ (G s) q := by rw [gradient, gradient, hd]
    refine ⟨s, q, a, t, c, hg ▸ hw, hv ▸ hT, hb, hd ▸ ha, ?_⟩
    rw [show (⟨∇ (G' s) q, hg ▸ hw⟩ : NormalVector) = ⟨∇ (G s) q, hw⟩ from Subtype.ext hg]
  exact Subset.antisymm (key h) (key fun s q t hb => ⟨(h s q t hb).1.symm, (h s q t hb).2.symm⟩)

/-- **The squares of an outer part.** Let `p` be the step of the height `T`, the sign of the
chain `i` times `h`, between its values at `w 0 ≤ w 1`, cut at `a` and `b`; let `s₁ u` and `s₂ u`
be the retiming and the product of the cut shift at `w u`, and `κ` a family of products of levels
which outside `a` and `b` moves from `w 0` to `w 1`. Then every part outside has the squares. -/
theorem exists_outerSquares {f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)}
    (N : NormalFrames φ φ' Φ f) (i : Fin 2) {h T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContDiff ℝ ∞ h) (hR : ∀ q, h (chainTurn i q) = h q)
    (hT : T = fun q => chainSign i * h q) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {a b : ℝ}
    {hxs : Monotone ![-4, a, b, 4]} {w : Fin 2 → ℝ} (hw : w 0 ≤ w 1)
    {ks : Fin 2 → ℝ} {hks : Monotone ks} (hk₀ : ks 0 = chainSign i * w i)
    (hk₁ : ks 1 = chainSign i * w i.rev)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2)
    (hends : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0 - a| ≤ r ∨ |q 0 - b| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hout : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → q 0 ≤ a + r ∨ b - r ≤ q 0 →
      fderiv ℝ T q ≠ 0)
    {e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E)} (he : ∀ q, f q.1 = e q)
    {p : (((oriented E).obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
    (hpI : p.1.1 = stepIntervals _ hxs ks hks hr) (hpG : p.1.2 0 = heightGraph T e)
    {s₁ s₂ : Fin 2 → (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌}
    (hs₁I : ∀ u, (s₁ u).1.1 = cutFamily _ hxs hr
      ((levelIntervals (fun _ : Fin 1 => chainSign i * w u) monotone_const hr).spatial fun _ => 0))
    (hs₁G : ∀ u, (s₁ u).1.2 0 = retimedGraph T (fun s => Real.smoothTransition (s.1 1))
      (fun _ => chainSign i * w u) (s₁ u).1.1 f)
    (hs₂I : ∀ u, (s₂ u).1.1 = cutFamily _ hxs hr (mixIntervals
      (levelIntervals (fun _ : Fin 1 => chainSign i * w u) monotone_const hr)
      (IntSimplex.unit _ 0)))
    (hs₂G : ∀ u, (s₂ u).1.2 0 =
      N.liftGraph i (fun _ q => h q - w u) (shiftAngle i) shiftTime (s₂ u).1.1)
    {κ : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌}
    {G : ExtSimplex 1 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hκI : κ.1.1 = cutFamily _ hxs hr (IntSimplex.unit _ 1))
    (hκG : κ.1.2 0 = N.liftGraph i G (fun _ => 0) (fun _ => 1) κ.1.1)
    (hG : ∀ (s : ExtSimplex 1) (q : EuclideanSpace ℝ (Fin 3)),
      q 0 ≤ a + r ∨ b - r ≤ q 0 →
      G s q = h q - (w 0 + Real.smoothTransition (s.1 1) * (w 1 - w 0)) ∧
        fderiv ℝ (G s) q = fderiv ℝ h q)
    (d : ⦋1⦌ ⟶ ⦋3⦌) (hd : d.toOrderHom 1 ≤ 1 ∨ 2 ≤ d.toOrderHom 0) :
    HasOuterSquares i p s₁ s₂ κ d := by
  obtain ⟨B, hB⟩ : ∃ B, B = Icc (ks 0 - r) (ks 1 + r) := ⟨_, rfl⟩
  let xs : Fin 2 → ℝ := fun j => ![-4, a, b, 4] (d.toOrderHom j)
  have hxd : Monotone xs := monotone_partValues hxs d
  have hside : ∀ z, z ≤ xs 1 + r → xs 0 - r ≤ z → z ≤ a + r ∨ b - r ≤ z := fun z h1 h2 => by
    rcases hd with hd | hd
    · exact Or.inl (h1.trans (add_le_add (hxs hd) le_rfl))
    · exact Or.inr ((sub_le_sub_right (hxs hd) r).trans h2)
  have hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      T q ∈ Icc (ks 0 - r) (ks 1 + r) → fderiv ℝ T q ≠ 0 ∧ |q 1| < 2 := fun q h1 h2 hq =>
    ⟨hout q hq (hside _ h2 h1), (hregion q hq).2⟩
  have hcut : ∀ (k : Fin 4) (q : EuclideanSpace ℝ (Fin 3)),
      |q 0 - ![-4, a, b, 4] k| ≤ r → T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0 := by
    intro k q hq hTq
    have h2 := abs_lt.1 (hregion q hTq).1
    have h3 := abs_le.1 hq
    fin_cases k
    · exact absurd h3.2 (not_le.2 (show r < q 0 - -4 by linarith [h2.1]))
    · exact hends q hTq (Or.inl hq)
    · exact hends q hTq (Or.inr hq)
    · exact absurd h3.1 (not_le.2 (show q 0 - 4 < -r by linarith [h2.2]))
  have hTd : ContDiff ℝ ∞ T := hT ▸ contDiff_const.mul hh
  obtain ⟨po, P, -, -, hP₀, hP₁, hpo, hP, hPI, hPG, -⟩ :=
    exists_partPath hTd hr hr1 hxs hks hK d hpoint (fun j => hcut _) e hpI hpG
  let side := fun v => (((oriented E).obj (1 : ℕ)).map (partEnd v).op).app (op ⦋1⦌) P
  let cut := (((oriented E).obj (1 : ℕ)).map (cutPart d).op).app (op ⦋1⦌)
  have hsI : ∀ v, (side v).1.1 = partFamily xs hxd hr
      ((levelIntervals (fun _ : Fin 1 => ks v) monotone_const hr).segment
        (levelIntervals (fun _ : Fin 1 => ks 0) monotone_const hr)) := fun v => by
    show (fun j => (P.1.1 j).reindex (partEnd v j).toOrderHom) = _
    rw [hPI]
    funext j
    fin_cases j <;> refine IntSimplex.ext (funext₂ fun k s => ?_) (funext₂ fun k s => ?_)
    all_goals first
      | rfl
      | exact (segment_self_apply (levelIntervals outerValues monotone_outerValues hr) k s).1
      | exact (segment_self_apply (levelIntervals outerValues monotone_outerValues hr) k s).2
      | exact (segment_self_apply (levelIntervals xs hxd hr) k s).1
      | exact (segment_self_apply (levelIntervals xs hxd hr) k s).2
  have hsG : ∀ v, (side v).1.2 0 = retimedGraph T (fun s => Real.smoothTransition (s.1 1))
      (fun _ => ks 0) (side v).1.1 f := fun v => by
    show P.1.2 0 ∩ _ = _
    rw [hPG f he, retimeGraph_eq_retimedGraph hTd]
    exact retimedGraph_inter _ _ _ _ f (boxFamily_reindex_subset P.1.1 _)
  have hband : ∀ u, chainSign i * w u - r ∈ Icc (ks 0 - r) (ks 1 + r) ∧
      chainSign i * w u + r ∈ Icc (ks 0 - r) (ks 1 + r) := fun u => by
    have hk : ks 0 ≤ ks 1 := hks (Fin.zero_le _)
    obtain rfl | rfl : u = i ∨ u = i.rev := by fin_cases i <;> fin_cases u <;> simp
    · rw [← hk₀]
      exact ⟨⟨le_rfl, by linarith⟩, by linarith, by linarith⟩
    · rw [← hk₁]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, le_rfl⟩
  have hw' : ![w 0, w 1] = w := by funext u; fin_cases u <;> rfl
  obtain ⟨R₁, R₂, hR₁, hR₂, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_partSquares N i hh hR hT hxd hr hr1
    hw hK (hband 0) (hband 1) hpoint (fun j => hcut _) i.rev
    (γ := fun u => cut (s₁ u)) (δ := fun u => cut (s₂ u))
    (by rw [hw']; exact (cutPart_retimed (hs₁I _) (hs₁G _) d).1)
    (by rw [hw']; exact (cutPart_retimed (hs₁I _) (hs₁G _) d).2)
    (fun u => by rw [hw']; exact (cutPart_lifted (hs₂I u) (hs₂G u) d).1)
    (fun u => by rw [hw']; exact (cutPart_lifted (hs₂I u) (hs₂G u) d).2)
    (g := side 1) (by rw [hw', Fin.rev_rev, ← hk₀, ← hk₁]; exact hsI 1)
    (by rw [hw', Fin.rev_rev, ← hk₀]; exact hsG 1)
    (κ := cut κ) (cutPart_lifted hκI hκG d).1 (by
      refine (cutPart_lifted hκI hκG d).2.trans (N.liftGraph_congr i _ _ _ fun s q t hb => ?_)
      have hJ : (cut κ).1.1 = partFamily xs hxd hr (IntSimplex.unit _ 1) :=
        (cutPart_lifted hκI hκG d).1
      rw [hJ] at hb
      obtain ⟨hG₁, hG₂⟩ := hG s q (hside _ (hb 1).2.le (hb 1).1.le)
      exact ⟨hG₁, hG₂.trans (fderiv_sub_const _).symm⟩)
  refine ⟨po, P, R₁, R₂, ⟨hP₀, hP₁, hpo, hP⟩, ?_, hR₁, hR₂, h₁, h₂, ?_, h₄, h₅, h₆⟩
  · obtain ⟨hcI, hcG⟩ := cutPart_retimed (hs₁I i) (hs₁G i) d
    have hI : (side 0).1.1 = (cut (s₁ i)).1.1 := by
      rw [hsI, hcI, hk₀]
      refine congrArg _ (IntSimplex.ext (funext₂ fun k s => ?_) (funext₂ fun k s => ?_))
      exacts [(segment_self_apply _ k s).1, (segment_self_apply _ k s).2]
    refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hsG, hk₀]
    exact (congrArg (fun J => retimedGraph T _ _ J f) hI).trans hcG.symm
  · rw [Fin.rev_rev] at h₃
    exact h₃

section Planar

open Stabilise

variable [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₂]
  (hΦ : IsStabilisingIso Φ) {xs : Fin 4 → ℝ} {r : ℝ}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [MulAction (Matrix.rotationGroup 3) Q'] in
/-- **A stabilised cut planar graph is a product**: without a turn, at the last time and over
the unit interval. -/
theorem NormalFrames.stabiliseCut_planeGraph {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E}
    (N : NormalFrames φ φ' Φ f) (i : Fin 2) {hxs : Monotone xs} {hr : 0 < r}
    {G : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ}
    (κ : (((planar E₂).obj (1 : ℕ)).obj
      (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋3⦌)))) _⦋l⦌)
    (hI : ∀ k, κ.1.1 k ≍ cutFamily xs hxs hr (IntSimplex.unit _ l) k.castSucc)
    (hG : κ.1.2 0 = N.planeGraph G κ.1.1) :
    ((stabiliseCut hΦ).app (op ⦋l⦌) κ).1.1 = cutFamily xs hxs hr (IntSimplex.unit _ l) ∧
      ((stabiliseCut hΦ).app (op ⦋l⦌) κ).1.2 0 =
        N.liftGraph i G (fun _ => 0) (fun _ => 1) ((stabiliseCut hΦ).app (op ⦋l⦌) κ).1.1 := by
  obtain ⟨κ', hκ, hκI, hκG⟩ := exists_tuple_heq
    (k' := fun k : Fin 2 => (loopIndex 1 cutSteps (Fin.castSucc k)).len)
    (funext fun k => by fin_cases k <;> rfl)
    (fun k => cutFamily xs hxs hr (IntSimplex.unit _ l) k.castSucc) κ hI
  rw [stabiliseCut_app hΦ κ κ' hκ]
  have hJ : prodIntervals (k := fun i => (loopIndex 1 cutSteps i).len) κ'.1.1 =
      cutFamily xs hxs hr (IntSimplex.unit _ l) := by
    rw [hκI]
    funext k
    fin_cases k <;> rfl
  refine ⟨hJ, ?_⟩
  show stabiliseGraph Φ (κ'.1.2 0) =
    N.liftGraph i G _ _ (prodIntervals (k := fun i => (loopIndex 1 cutSteps i).len) κ'.1.1)
  rw [hκG, hG, hJ]
  have hbox : ∀ (s : ExtSimplex l) (q : Fin 3 → ℝ), (![q 1, q 0], s) ∈ boxFamily κ.1.1 ↔
      ∀ k : Fin 2, (cutFamily xs hxs hr (IntSimplex.unit _ l) k.castSucc).a 0 s < ![q 1, q 0] k ∧
        ![q 1, q 0] k < (cutFamily xs hxs hr (IntSimplex.unit _ l) k.castSucc).b (Fin.last _) s :=
    fun s q => forall_congr' fun k => by
      have := hI k
      fin_cases k <;> rw [eq_of_heq this] <;> exact Iff.rfl
  refine N.stabiliseGraph_planeGraph i G _ _ (fun s q hb t ht => ?_) (fun s q t hb => ⟨?_, ?_⟩)
    (fun _ => rfl) fun _ => le_rfl
  · intro k
    fin_cases k
    exacts [(hbox s q).1 hb 0, (hbox s q).1 hb 1, ht]
  · refine (hbox s q).2 fun k => ?_
    fin_cases k
    exacts [hb 0, hb 1]
  · exact hb 2

end Planar

end FusionFieldTheory.Handles.Tower
