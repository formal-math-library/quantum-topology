/-
The slices of a step joined to degenerate objects.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Retime
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Steps
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# The slices at the cuts of a step

At an inner cut of the second direction the height of a step varies along the slice, so the
retiming joins that slice, moving the interval of the last direction to a small one round the
lower level, to the degeneracy of an object: the product of the circles of the slice at that level
with the small interval. The whole edge stays strictly between the intervals of the first
direction.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_slicePath`: **the path at a cut.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- One interval in the last direction, as a multi-index. -/
abbrev bandIndex : Fin 1 → SimplexCategory :=
  (consFunctor 0).obj (⦋1⦌, zeroIndex 0)

/-- The multi-index of a slice of a step. -/
abbrev sliceIndex : Fin 3 → SimplexCategory :=
  loopIndex 1 ((consFunctor 1).obj (⦋0⦌, bandIndex))

/-- The multi-index of the object at a slice. -/
abbrev sliceObjIndex : Fin 3 → SimplexCategory :=
  loopIndex 1 (zeroIndex 2)

/-- The slice of a step at a value of the second direction. -/
def sliceFace (v : Fin 4) : sliceIndex ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.const ⦋0⦌ ⦋3⦌ v
  | 2 => 𝟙 ⦋1⦌

/-- The degeneracy of the objects at a slice. -/
def sliceCollapse : sliceIndex ⟶ sliceObjIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋0⦌
  | 2 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0

/-- The intervals of the object at the slice `x` and the level `t`. -/
def sliceIntervals (x t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ i : Fin 3, IntSimplex (sliceObjIndex i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals outerValues monotone_outerValues hr
  | 1 => levelIntervals (fun _ : Fin 1 => x) monotone_const hr
  | 2 => levelIntervals (fun _ : Fin 1 => t) monotone_const hr

/-- The segment from intervals to themselves is constant. -/
theorem segment_self_apply {m : ℕ} (J : IntSimplex m 0) (j : Fin (m + 1)) (s : ExtSimplex 1) :
    (J.segment J).a j s = J.a j (ExtSimplex.vertex 0) ∧
      (J.segment J).b j s = J.b j (ExtSimplex.vertex 0) := by
  constructor <;> simp [IntSimplex.segment] <;> ring

/-- A function varying in the free or the first coordinate of a slice varies at every cut after
the first direction by a vector that keeps the later coordinates. -/
theorem exists_cutVector {f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : f (EuclideanSpace.single 1 1) ≠ 0 ∨ f (EuclideanSpace.single 2 1) ≠ 0) {a : Fin 3}
    (ha : a ≠ 0) : ∃ u : EuclideanSpace ℝ (Fin 3), f u ≠ 0 ∧
      ∀ a', a ≤ a' → ![u 1, u 0, 0] a' = 0 := by
  rcases h with h | h
  all_goals
    refine ⟨_, h, fun a' ha' => ?_⟩
    have h0 : a' ≠ 0 := fun e => ha (Fin.le_zero_iff.1 (e ▸ ha'))
    fin_cases a' <;> simp_all

/-- When the points of a band over a slab of radius `r` round `x₀` vary along the slice and keep
off the intervals of the first direction, so do those in the boxes of a segment of intervals that
is constant in the two first directions. -/
theorem retimeConditions {T : EuclideanSpace ℝ (Fin 3) → ℝ} {x₀ r a₀ b₀ : ℝ}
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), x₀ - r ≤ q 0 → q 0 ≤ x₀ + r → T q ∈ Icc a₀ b₀ →
      (fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0) ∧ |q 1| < 2)
    (hr1 : r ≤ 1) {L : Fin 3 → SimplexCategory} (I I' : ∀ j, IntSimplex (L j).len 0)
    (hI1 : ∀ j s, ((I 1).segment (I' 1)).a j s = x₀ - r ∧ ((I 1).segment (I' 1)).b j s = x₀ + r)
    (hI0 : ∀ j s, ((I 0).segment (I' 0)).b j s ≤ -4 + r ∨ 4 - r ≤ ((I 0).segment (I' 0)).a j s) :
    (∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I' j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a₀ b₀ →
      fderiv ℝ T (heightSpace 1 x.toAmbient) ≠ 0) ∧
    ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I' j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a₀ b₀ → ∀ a j,
      ((I a).segment (I' a)).a j x.2.2 ≤ x.2.1 a → x.2.1 a ≤ ((I a).segment (I' a)).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 ∧
        ∀ a', a ≤ a' → ![u 1, u 0, 0] a' = 0 := by
  have hd : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I' j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc a₀ b₀ →
      (fderiv ℝ T (heightSpace 1 x.toAmbient) (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ T (heightSpace 1 x.toAmbient) (EuclideanSpace.single 2 1) ≠ 0) ∧
      |x.2.1 0| < 2 := by
    intro x hx hTx
    have h := hx 1
    rw [(hI1 0 x.2.2).1, (hI1 _ x.2.2).2] at h
    have h' := hpoint (heightSpace 1 x.toAmbient) (show x₀ - r ≤ x.2.1 1 from h.1.le)
      (show x.2.1 1 ≤ x₀ + r from h.2.le) hTx
    exact ⟨h'.1, h'.2⟩
  refine ⟨fun x hx hTx h0 => ?_, fun x hx hTx a j h1 h2 => ?_⟩
  · rcases (hd x hx hTx).1 with h | h <;> simp [h0] at h
  · obtain ⟨hd', hy⟩ := hd x hx hTx
    rw [abs_lt] at hy
    rcases eq_or_ne a 0 with rfl | ha
    · rcases hI0 j x.2.2 with h | h
      · exact absurd (h2.trans h) (by linarith [hy.1])
      · exact absurd (h.trans h1) (by linarith [hy.2])
    · exact exists_cutVector hd' ha

variable {g : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ}

/-- **The path at a cut.** An inner slice of a step is joined, strictly between the intervals of
the first direction, to the degeneracy of an object, whose graph is the product of the circles of
the slice at the lower level with a small interval. -/
theorem exists_slicePath {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r)
    (hr1 : r ≤ 1) {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {i : Fin g}
    (hslice : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      |(|q 0 - centre g i|) - halfWidth g| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hxs : Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧
      T q < ks 1 + r}, OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr)
    (hsG : s.1.2 0 = heightGraph T e) (v : Fin 4) (hv : v = 1 ∨ v = 2) :
    ∃ (o : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op sliceObjIndex)) _⦋0⦌)
      (σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op sliceIndex)) _⦋1⦌),
      o.1.1 = sliceIntervals (![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4] v)
        (ks 0) hr ∧
      o.1.2 0 = {w | ∃ q u, ∃ t τ : ℝ, T q.1 = ks 0 ∧
        fderiv ℝ T q.1 u = 0 ∧
        (![q.1 1, q.1 0, t], ExtSimplex.vertex 0) ∈ boxFamily
          (sliceIntervals (![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4] v)
            (ks 0) hr) ∧
        w = ((Total.toInf ((fun _ => q.1 2, ![q.1 1, q.1 0, t], ExtSimplex.vertex 0) :
            Total 1 3 0), (extendZero 1 fun _ => u 2, ![u 1, u 0, τ])),
        (⟨(e q).proj, (e q).basis.repr.symm (u + τ • ∇ T q.1)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E))} ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op sliceIndex)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map (sliceFace v).op).app
          (op ⦋0⦌) s ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op sliceIndex)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map sliceCollapse.op).app
          (op ⦋0⦌) o ∧
      AvoidsIntervals (k := 1) (m := 2) o ∧ AvoidsIntervals (k := 1) (m := 2) σ := by
  set xv : ℝ := ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4] v with hxv
  have hk : ks 0 ≤ ks 1 := hks (Fin.zero_le _)
  have hc : ks 0 - r < ks 0 ∧ ks 0 < ks 1 + r := ⟨by linarith, by linarith⟩
  -- the points of a slice
  have hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xv - r ≤ q 0 → q 0 ≤ xv + r →
      T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      (fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0) ∧ |q 1| < 2 := by
    intro q h1 h2 hq
    refine ⟨hslice q hq ?_, (hregion q hq).2⟩
    have ha : 0 ≤ halfWidth g := (halfWidth_pos i).le
    rcases hv with rfl | rfl
    · have hx : xv = centre g i - halfWidth g := rfl
      refine le_trans (b := |q 0 - (centre g i - halfWidth g)|) ?_ ?_
      · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (-halfWidth g)
        rwa [abs_neg, abs_of_nonneg ha, show q 0 - centre g i - -halfWidth g =
          q 0 - (centre g i - halfWidth g) by ring] at h
      · exact abs_le.2 ⟨by linarith, by linarith⟩
    · have hx : xv = centre g i + halfWidth g := rfl
      refine le_trans (b := |q 0 - (centre g i + halfWidth g)|) ?_ ?_
      · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (halfWidth g)
        rwa [abs_of_nonneg ha, sub_sub] at h
      · exact abs_le.2 ⟨by linarith, by linarith⟩
  have houter : ∀ j a,
      ((levelIntervals outerValues monotone_outerValues hr).segment
        (levelIntervals outerValues monotone_outerValues hr)).b j a ≤ -4 + r ∨
      4 - r ≤ ((levelIntervals outerValues monotone_outerValues hr).segment
        (levelIntervals outerValues monotone_outerValues hr)).a j a := by
    intro j a
    rw [(segment_self_apply _ j a).1, (segment_self_apply _ j a).2]
    fin_cases j <;> simp [levelIntervals, outerValues]
  let J := sliceIntervals xv (ks 0) hr
  let I : ∀ j, IntSimplex (sliceIndex j).len 0 := fun j =>
    (stepIntervals _ hxs ks hks hr j).reindex (sliceFace v j).toOrderHom
  let I' : ∀ j, IntSimplex (sliceIndex j).len 0 := fun j =>
    (J j).reindex (sliceCollapse j).toOrderHom
  -- the object
  obtain ⟨hreg₀, hcut₀⟩ := retimeConditions hpoint hr1 J J
    (fun j a => segment_self_apply _ j a) houter
  obtain ⟨σ₀, -, -, -, hσ₀I, -, -, hσ₀G⟩ := exists_retimedEdge hT J J
    (a := ks 0 - r) (b := ks 1 + r) ⟨le_rfl, le_rfl⟩
    ⟨show ks 0 + r ≤ ks 1 + r by linarith, show ks 0 + r ≤ ks 1 + r by linarith⟩ hc hK hreg₀ hcut₀ e
  -- the edge
  obtain ⟨hreg, hcut⟩ := retimeConditions hpoint hr1 I I'
    (fun j a => segment_self_apply (J 1) j a)
    houter
  obtain ⟨σ, hσ, -, hσ0, hσ1, hσS, hσG0, hσG1⟩ := exists_retimedEdge hT I I'
    (a := ks 0 - r) (b := ks 1 + r) ⟨le_rfl, le_rfl⟩
    ⟨le_rfl, show ks 0 + r ≤ ks 1 + r by linarith⟩ hc hK hreg hcut e
  refine ⟨_, σ, hσ₀I, hσ₀G, ?_, ?_, ?_, ?_⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · refine hσ0.trans ?_
      show I = fun j => (s.1.1 j).reindex (sliceFace v j).toOrderHom
      rw [hsI]
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine hσG0.trans ?_
      show _ = s.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun j =>
        (s.1.1 j).reindex (sliceFace v j).toOrderHom}
      rw [hsI, hsG]
      ext w
      constructor
      · rintro ⟨q, u, hb, rfl⟩
        exact ⟨⟨q, u, rfl⟩, hb⟩
      · rintro ⟨⟨q, u, rfl⟩, hb⟩
        exact ⟨q, u, hb, rfl⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · exact hσ1.trans (congrArg (fun K : ∀ j, IntSimplex (sliceObjIndex j).len 0 =>
        fun j => (K j).reindex (sliceCollapse j).toOrderHom) hσ₀I.symm)
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine hσG1.trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun G (K : ∀ j, IntSimplex (sliceObjIndex j).len 0) =>
        G ∩ {w | w.1.1.2 ∈ boxFamily fun j => (K j).reindex (sliceCollapse j).toOrderHom})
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
    have hy' := (hpoint q.1 (show xv - r ≤ q.1 0 from (hb 1).1.le)
      (show q.1 0 ≤ xv + r from (hb 1).2.le) ⟨q.2.1.le, q.2.2.le⟩).2
    rw [hσ₀I]
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy'
    fin_cases j
    · exact Or.inr (show -4 + r ≤ q.1 1 by linarith)
    · exact Or.inl (show q.1 1 ≤ 4 - r by linarith)
  · intro y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    obtain ⟨x, rfl, hx, hTx⟩ := hσS y hy
    have h := hx 1
    have h' := hpoint (heightSpace 1 x.toAmbient)
      (show xv - r ≤ x.2.1 1 from (segment_self_apply (J 1) 0 x.2.2).1.symm.trans_le h.1.le)
      (show x.2.1 1 ≤ xv + r from h.2.le.trans_eq (segment_self_apply (J 1) _ x.2.2).2)
      ⟨hTx.1.le, hTx.2.le⟩
    obtain ⟨hy1, hy2⟩ := abs_lt.1 h'.2
    rw [hσ]
    rcases houter j x.2.2 with h0 | h0
    · exact Or.inr (h0.trans (show -4 + r ≤ x.2.1 0 by linarith [show -2 < x.2.1 0 from hy1]))
    · exact Or.inl ((show x.2.1 0 ≤ 4 - r by linarith [show x.2.1 0 < 2 from hy2]).trans h0)

end FusionFieldTheory.Handles.Tower
