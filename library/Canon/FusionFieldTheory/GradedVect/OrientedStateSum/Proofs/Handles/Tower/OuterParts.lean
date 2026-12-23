/-
A part of a step without critical points as the degeneracy of an object.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Slices

/-!
# The outer parts of a step

Between two values of the second direction over which the height of a step has no critical point,
the face of the step is joined, by retiming, to the degeneracy of an object.  The path keeps
strictly between the intervals of the first direction, so it is a path of closed cells, and at
each of the two values it is the path at that slice.

## Main definitions

* `FusionFieldTheory.Handles.Tower.partFace`, `FusionFieldTheory.Handles.Tower.partCollapse`:
  the face and the degeneracy.
* `FusionFieldTheory.Handles.Tower.partIntervals`: the intervals of the object.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_partPath`: **the path of a part.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The multi-index of a part of a step. -/
abbrev partIndex : Fin 3 → SimplexCategory :=
  loopIndex 1 ((consFunctor 1).obj (⦋1⦌, bandIndex))

/-- The multi-index of the object at a part of a step. -/
abbrev partObjIndex : Fin 3 → SimplexCategory :=
  loopIndex 1 ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))

/-- The face of a step between two values of the second direction. -/
def partFace (d : ⦋1⦌ ⟶ ⦋3⦌) : partIndex ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => d
  | 2 => 𝟙 ⦋1⦌

/-- The degeneracy of the objects at a part. -/
def partCollapse : partIndex ⟶ partObjIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋1⦌
  | 2 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0

/-- The intervals of the object at a part with the ends `xs` and the level `t`. -/
def partIntervals (xs : Fin 2 → ℝ) (hxs : Monotone xs) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ i : Fin 3, IntSimplex (partObjIndex i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals outerValues monotone_outerValues hr
  | 1 => levelIntervals xs hxs hr
  | 2 => levelIntervals (fun _ : Fin 1 => t) monotone_const hr

/-- The values of a step at the ends of a part increase. -/
theorem monotone_partValues {xs : Fin 4 → ℝ} (hxs : Monotone xs) (d : ⦋1⦌ ⟶ ⦋3⦌) :
    Monotone fun j => xs (d.toOrderHom j) :=
  hxs.comp d.toOrderHom.monotone

/-- When a height has no critical point in a band over a part, varies along the slices at its ends
and keeps off the intervals of the first direction, it does so in the boxes of a segment of
intervals that is constant in the two first directions. -/
theorem partConditions {T : EuclideanSpace ℝ (Fin 3) → ℝ} {r a₀ b₀ : ℝ} {xs : Fin 2 → ℝ}
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      T q ∈ Icc a₀ b₀ → fderiv ℝ T q ≠ 0 ∧ |q 1| < 2)
    (hends : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs j| ≤ r → T q ∈ Icc a₀ b₀ →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hr1 : r ≤ 1) {L : Fin 3 → SimplexCategory} (I I' : ∀ j, IntSimplex (L j).len 0)
    (hI1 : ∀ j s, ∃ i,
      ((I 1).segment (I' 1)).a j s = xs i - r ∧ ((I 1).segment (I' 1)).b j s = xs i + r)
    (hx₀ : ∀ s, xs 0 - r ≤ ((I 1).segment (I' 1)).a 0 s)
    (hx₁ : ∀ s, ((I 1).segment (I' 1)).b (Fin.last _) s ≤ xs 1 + r)
    (hI0 : ∀ j s, ((I 0).segment (I' 0)).b j s ≤ -4 + r ∨ 4 - r ≤ ((I 0).segment (I' 0)).a j s) :
    (∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I' j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a₀ b₀ →
      fderiv ℝ T (heightSpace 1 x.toAmbient) ≠ 0 ∧ |x.2.1 0| < 2) ∧
    ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I' j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a₀ b₀ → ∀ a j,
      ((I a).segment (I' a)).a j x.2.2 ≤ x.2.1 a → x.2.1 a ≤ ((I a).segment (I' a)).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 ∧
        ∀ a', a ≤ a' → ![u 1, u 0, 0] a' = 0 := by
  have hd : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I' j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a₀ b₀ →
      fderiv ℝ T (heightSpace 1 x.toAmbient) ≠ 0 ∧ |x.2.1 0| < 2 := by
    intro x hx hTx
    have h := hx 1
    exact hpoint (heightSpace 1 x.toAmbient)
      (show xs 0 - r ≤ x.2.1 1 from (hx₀ x.2.2).trans h.1.le)
      (show x.2.1 1 ≤ xs 1 + r from h.2.le.trans (hx₁ x.2.2)) hTx
  refine ⟨hd, fun x hx hTx a j h1 h2 => ?_⟩
  obtain ⟨hd', hy⟩ := hd x hx hTx
  rw [abs_lt] at hy
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · rcases hI0 j x.2.2 with h | h
    · exact absurd (h2.trans h) (by linarith [hy.1])
    · exact absurd (h.trans h1) (by linarith [hy.2])
  · obtain ⟨i, ha, hb⟩ := hI1 j x.2.2
    refine exists_cutVector (hends i _ ?_ hTx) one_ne_zero
    show |x.2.1 1 - xs i| ≤ r
    exact abs_le.2 ⟨by linarith [ha.symm.trans_le h1], by linarith [h2.trans_eq hb]⟩
  · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 := by
      by_contra! h
      exact hd' (ContinuousLinearMap.ext h)
    exact ⟨u, hu, fun a' ha' => by
      obtain rfl : a' = 2 := by omega
      simp⟩

variable {g : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ}

/-- **The path of a part.** The face of a step between two values over which the height has no
critical point is joined, strictly between the intervals of the first direction, to the
degeneracy of an object, by the retiming to the lower value. -/
theorem exists_partPath {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r)
    (hr1 : r ≤ 1) {xs : Fin 4 → ℝ} (hxs : Monotone xs) {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)}) (d : ⦋1⦌ ⟶ ⦋3⦌)
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs (d.toOrderHom 0) - r ≤ q 0 →
      q 0 ≤ xs (d.toOrderHom 1) + r → T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      fderiv ℝ T q ≠ 0 ∧ |q 1| < 2)
    (hends : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs (d.toOrderHom j)| ≤ r →
      T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧
      T q < ks 1 + r}, OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e) :
    ∃ (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op partObjIndex)) _⦋0⦌)
      (σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op partIndex)) _⦋1⦌),
      p.1.1 = partIntervals _ (monotone_partValues hxs d) (ks 0) hr ∧
      p.1.2 0 = {w | ∃ q u, ∃ t τ : ℝ, T q.1 = ks 0 ∧
        fderiv ℝ T q.1 u = 0 ∧
        (![q.1 1, q.1 0, t], ExtSimplex.vertex 0) ∈ boxFamily
          (partIntervals _ (monotone_partValues hxs d) (ks 0) hr) ∧
        w = ((Total.toInf ((fun _ => q.1 2, ![q.1 1, q.1 0, t], ExtSimplex.vertex 0) :
            Total 1 3 0), (extendZero 1 fun _ => u 2, ![u 1, u 0, τ])),
        (⟨(e q).proj, (e q).basis.repr.symm (u + τ • ∇ T q.1)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E))} ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op partIndex)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map (partFace d).op).app
          (op ⦋0⦌) s ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op partIndex)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map partCollapse.op).app
          (op ⦋0⦌) p ∧
      AvoidsIntervals (k := 1) (m := 2) p ∧ AvoidsIntervals (k := 1) (m := 2) σ ∧
      (σ.1.1 = fun j => ((stepIntervals _ hxs ks hks hr j).reindex
          (partFace d j).toOrderHom).segment ((partIntervals _ (monotone_partValues hxs d) (ks 0)
          hr j).reindex (partCollapse j).toOrderHom)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E, (∀ q, f q.1 = e q) →
        σ.1.2 0 = retimeGraph T (ks 0) σ.1.1 f) ∧
      ∀ j, (∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → r < |q 0 - xs (d.toOrderHom j)|) →
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map (loopIndexMap 1
          ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 bandIndex) :
            ((⦋0⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
              (⦋1⦌, bandIndex)))).op).app (op ⦋1⦌) σ).1.2 0 = ∅ := by
  have hk : ks 0 ≤ ks 1 := hks (Fin.zero_le _)
  have hc : ks 0 - r < ks 0 ∧ ks 0 < ks 1 + r := ⟨by linarith, by linarith⟩
  have houter : ∀ j a,
      ((levelIntervals outerValues monotone_outerValues hr).segment
        (levelIntervals outerValues monotone_outerValues hr)).b j a ≤ -4 + r ∨
      4 - r ≤ ((levelIntervals outerValues monotone_outerValues hr).segment
        (levelIntervals outerValues monotone_outerValues hr)).a j a := by
    intro j a
    rw [(segment_self_apply _ j a).1, (segment_self_apply _ j a).2]
    fin_cases j <;> simp [levelIntervals, outerValues]
  let J := partIntervals _ (monotone_partValues hxs d) (ks 0) hr
  let I : ∀ j, IntSimplex (partIndex j).len 0 := fun j =>
    (stepIntervals _ hxs ks hks hr j).reindex (partFace d j).toOrderHom
  let I' : ∀ j, IntSimplex (partIndex j).len 0 := fun j =>
    (J j).reindex (partCollapse j).toOrderHom
  -- the edge
  have hI1 := fun (j : Fin 2) a => segment_self_apply (J 1) j a
  obtain ⟨hreg, hcut⟩ := partConditions (xs := fun j => xs (d.toOrderHom j)) hpoint hends hr1 I I'
    (fun j a => ⟨j, hI1 j a⟩) (fun a => (hI1 0 a).1.ge) (fun a => (hI1 1 a).2.le) houter
  obtain ⟨σ, hσ, hσf, hσ0, hσ1, hσS, hσG0, hσG1⟩ := exists_retimedEdge hT I I'
    (a := ks 0 - r) (b := ks 1 + r) ⟨le_rfl, le_rfl⟩
    ⟨le_rfl, show ks 0 + r ≤ ks 1 + r by linarith⟩ hc hK (fun x hx hTx => (hreg x hx hTx).1) hcut e
  -- the object
  obtain ⟨hreg₀, hcut₀⟩ := partConditions (xs := fun j => xs (d.toOrderHom j)) hpoint hends hr1 J J
    (fun j a => ⟨j, hI1 j a⟩) (fun a => (hI1 0 a).1.ge) (fun a => (hI1 1 a).2.le) houter
  obtain ⟨σ₀, -, -, -, hσ₀I, -, -, hσ₀G⟩ := exists_retimedEdge hT J J
    (a := ks 0 - r) (b := ks 1 + r) ⟨le_rfl, le_rfl⟩
    ⟨show ks 0 + r ≤ ks 1 + r by linarith, show ks 0 + r ≤ ks 1 + r by linarith⟩ hc hK
    (fun x hx hTx => (hreg₀ x hx hTx).1) hcut₀ e
  refine ⟨_, σ, hσ₀I, hσ₀G, ?_, ?_, ?_, ?_, hσ, hσf, ?_⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · refine hσ0.trans ?_
      show I = fun j => (s.1.1 j).reindex (partFace d j).toOrderHom
      rw [hsI]
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine hσG0.trans ?_
      show _ = s.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun j =>
        (s.1.1 j).reindex (partFace d j).toOrderHom}
      rw [hsI, hsG]
      ext w
      constructor
      · rintro ⟨q, u, hb, rfl⟩
        exact ⟨⟨q, u, rfl⟩, hb⟩
      · rintro ⟨⟨q, u, rfl⟩, hb⟩
        exact ⟨q, u, hb, rfl⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · exact hσ1.trans (congrArg (fun K : ∀ j, IntSimplex (partObjIndex j).len 0 =>
        fun j => (K j).reindex (partCollapse j).toOrderHom) hσ₀I.symm)
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine hσG1.trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun G (K : ∀ j, IntSimplex (partObjIndex j).len 0) =>
        G ∩ {w | w.1.1.2 ∈ boxFamily fun j => (K j).reindex (partCollapse j).toOrderHom})
        hσ₀G.symm hσ₀I.symm)
      have hbox : ∀ p, p ∈ boxFamily I' ↔ p ∈ boxFamily J := fun p =>
        forall_congr' fun j => by fin_cases j <;> exact Iff.rfl
      ext w
      constructor
      · rintro ⟨q, u, t, τ, h1, h2, hb, rfl⟩
        exact ⟨⟨q, u, t, τ, h1, h2, (hbox _).1 hb, rfl⟩, hb⟩
      · rintro ⟨⟨q, u, t, τ, h1, h2, -, rfl⟩, hb⟩
        exact ⟨q, u, t, τ, h1, h2, hb, rfl⟩
  · intro y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hσ₀G] at hw
    obtain ⟨q, u, t, τ, hq, -, hb, rfl⟩ := hw
    have hy' := (hpoint q.1 (show xs (d.toOrderHom 0) - r ≤ q.1 0 from (hb 1).1.le)
      (show q.1 0 ≤ xs (d.toOrderHom 1) + r from (hb 1).2.le) ⟨q.2.1.le, q.2.2.le⟩).2
    rw [hσ₀I]
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy'
    fin_cases j
    · exact Or.inr (show -4 + r ≤ q.1 1 by linarith)
    · exact Or.inl (show q.1 1 ≤ 4 - r by linarith)
  · intro y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    obtain ⟨x, rfl, hx, hTx⟩ := hσS y hy
    obtain ⟨-, hy'⟩ := hreg x hx ⟨hTx.1.le, hTx.2.le⟩
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy'
    rw [hσ]
    rcases houter j x.2.2 with h0 | h0
    · exact Or.inr (h0.trans (show -4 + r ≤ x.2.1 0 by linarith))
    · exact Or.inl ((show x.2.1 0 ≤ 4 - r by linarith).trans h0)
  · intro j hj
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨hz, hbox⟩ := hz
    obtain ⟨x, hzx, hx, hTx⟩ := hσS _ ⟨z, hz, rfl⟩
    have hb : (σ.1.1 1).a j z.1.1.2.2 < z.1.1.2.1 1 ∧ z.1.1.2.1 1 < (σ.1.1 1).b j z.1.1.2.2 :=
      hbox 1
    have hp : z.1.1.2 = x.2 := congrArg (fun y : TotalInf 3 1 => y.2) hzx
    rw [hσ, hp] at hb
    have h1 : xs (d.toOrderHom j) - r < x.2.1 1 := (hI1 j x.2.2).1.symm.trans_lt hb.1
    have h2 : x.2.1 1 < xs (d.toOrderHom j) + r := hb.2.trans_eq (hI1 j x.2.2).2
    exact not_le.2 (hj _ ⟨hTx.1.le, hTx.2.le⟩)
      (abs_le.2 ⟨show -r ≤ x.2.1 1 - _ by linarith, show x.2.1 1 - _ ≤ r by linarith⟩)

end FusionFieldTheory.Handles.Tower
