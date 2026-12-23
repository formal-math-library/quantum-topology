/-
The slab of a step cut between its two halves.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Triangles

/-!
# The slab of a step cut between its halves

Over a slab the points of a step keep off a band round `y = 0`, so the middle part of the step,
cut also there, is a vertex with three values in the first direction. Its long face is the middle
part of the step, its three vertices in that direction are empty, and its two short faces are
closed cells, the two halves.

## Main definitions

* `FusionFieldTheory.Handles.Tower.slabIntervals`: the intervals of the cut slab.
* `FusionFieldTheory.Handles.Tower.middleFace`, `FusionFieldTheory.Handles.Tower.slabFace`,
  `FusionFieldTheory.Handles.Tower.slabVertexFace`: the faces.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_slabHalves`: **the cut slab.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The multi-index of a cut slab. -/
abbrev slabIndex : Fin 3 → SimplexCategory :=
  ![⦋2⦌, ⦋1⦌, ⦋1⦌]

/-- The three values of the first direction at a cut slab. -/
def halvesValues : Fin 3 → ℝ := ![-4, 0, 4]

/-- The three values increase. -/
theorem monotone_halvesValues : Monotone halvesValues := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [halvesValues]

/-- The intervals of a cut slab with the ends `xs`. -/
def slabIntervals (xs : Fin 2 → ℝ) (hxs : Monotone xs) (ts : Fin 2 → ℝ) (hts : Monotone ts)
    {r : ℝ} (hr : 0 < r) : ∀ i : Fin 3, IntSimplex (slabIndex i).len 0 := fun i =>
  match i with
  | 0 => levelIntervals halvesValues monotone_halvesValues hr
  | 1 => levelIntervals xs hxs hr
  | 2 => levelIntervals ts hts hr

/-- The middle part of a step. -/
def middleFace : loopIndex 1 ((consFunctor 1).obj (⦋1⦌, bandIndex)) ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.mkOfLe (1 : Fin 4) 2 (by decide)
  | 2 => 𝟙 ⦋1⦌

/-- The face of a cut slab at two values of the first direction. -/
def slabFace (d : ⦋1⦌ ⟶ ⦋2⦌) :
    loopIndex 1 ((consFunctor 1).obj (⦋1⦌, bandIndex)) ⟶ slabIndex := fun i =>
  match i with
  | 0 => d
  | 1 => 𝟙 ⦋1⦌
  | 2 => 𝟙 ⦋1⦌

/-- A vertex of a cut slab in the first direction. -/
def slabVertexFace (j : Fin 3) :
    (consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋1⦌, bandIndex)) ⟶ slabIndex := fun i =>
  match i with
  | 0 => SimplexCategory.const ⦋0⦌ ⦋2⦌ j
  | 1 => 𝟙 ⦋1⦌
  | 2 => 𝟙 ⦋1⦌

/-- A point keeping off the three intervals of the first direction of a cut slab. -/
theorem avoids_halvesValues {r y : ℝ} (hr1 : r ≤ 1) (hy : r < |y|) (hy2 : |y| < 2) (j : Fin 3) :
    y < halvesValues j - r ∨ halvesValues j + r < y := by
  obtain ⟨hy1, hy1'⟩ := abs_lt.1 hy2
  fin_cases j
  · exact Or.inr (show -4 + r < y from (add_le_add le_rfl hr1).trans_lt (by linarith))
  · rcases lt_abs.1 hy with h | h
    · exact Or.inr (show 0 + r < y by linarith)
    · exact Or.inl (show y < 0 - r by linarith)
  · exact Or.inl (show y < 4 - r from (show y < 4 - 1 by linarith).trans_le (sub_le_sub le_rfl hr1))

variable {g : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ}

/-- **The cut slab.** The middle part of a step `s` over the slab `i`, cut also at `y = 0`: its
long face is that part, its vertices in the first direction are empty and its faces avoid the
intervals of that direction. -/
theorem exists_slabHalves {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r)
    (hr1 : r ≤ 1) {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {i : Fin g}
    (hmid : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hslice : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      |(|q 0 - centre g i|) - halfWidth g| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hreg : ∀ q, |T q - ks 0| ≤ r ∨ |T q - ks 1| ≤ r → fderiv ℝ T q ≠ 0)
    (hxs : Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4])
    (hab : Monotone ![centre g i - halfWidth g, centre g i + halfWidth g])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op slabIndex)) _⦋0⦌,
      p.1.1 = slabIntervals _ hab ks hks hr ∧
      p.1.2 0 = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily (slabIntervals _ hab ks hks hr)} ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (slabFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide))).op).app (op ⦋0⦌) p =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map middleFace.op).app
          (op ⦋0⦌) s ∧
      (∀ d, AvoidsIntervals (k := 1) (m := 2) (K := (consFunctor 1).obj (⦋1⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (slabFace d).op).app (op ⦋0⦌) p)) ∧
      ∀ j, ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (slabVertexFace j).op).app (op ⦋0⦌) p).1.2 0 = ∅ := by
  let I := slabIntervals _ hab ks hks hr
  have ha : 0 ≤ halfWidth g := (halfWidth_pos i).le
  -- the points over the slab
  have hpts : ∀ q, ks 0 - r < T q → T q < ks 1 + r → (heightPoint T q).2 ∈ boxFamily I →
      ∀ j, q 1 < halvesValues j - r ∨ halvesValues j + r < q 1 := by
    intro q h1 h2 hb
    have h : centre g i - halfWidth g - r < q 0 ∧ q 0 < centre g i + halfWidth g + r := hb 1
    exact avoids_halvesValues hr1
      (hmid q ⟨h1.le, h2.le⟩ (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩))
      (hregion q ⟨h1.le, h2.le⟩).2
  obtain ⟨p, hI, hS, hG⟩ := exists_boxedSlabVertex hT I hK hpts
    (fun q h1 h2 _ j h3 h4 => hslice q ⟨h1.le, h2.le⟩ (by
      fin_cases j
      · refine le_trans (b := |q 0 - (centre g i - halfWidth g)|) ?_ ?_
        · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (-halfWidth g)
          rwa [abs_neg, abs_of_nonneg ha, show q 0 - centre g i - -halfWidth g =
            q 0 - (centre g i - halfWidth g) by ring] at h
        · exact abs_le.2 ⟨by linarith [show centre g i - halfWidth g - r ≤ q 0 from h3],
            by linarith [show q 0 ≤ centre g i - halfWidth g + r from h4]⟩
      · refine le_trans (b := |q 0 - (centre g i + halfWidth g)|) ?_ ?_
        · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (halfWidth g)
          rwa [abs_of_nonneg ha, sub_sub] at h
        · exact abs_le.2 ⟨by linarith [show centre g i + halfWidth g - r ≤ q 0 from h3],
            by linarith [show q 0 ≤ centre g i + halfWidth g + r from h4]⟩))
    (fun q j h1 h2 => by
      fin_cases j
      · exact hreg q (Or.inl (abs_le.2 ⟨by linarith [show ks 0 - r ≤ T q from h1],
          by linarith [show T q ≤ ks 0 + r from h2]⟩))
      · exact hreg q (Or.inr (abs_le.2 ⟨by linarith [show ks 1 - r ≤ T q from h1],
          by linarith [show T q ≤ ks 1 + r from h2]⟩)))
    e
  -- the points of a face
  have hface : ∀ {L : Fin 3 → SimplexCategory} (φ : L ⟶ slabIndex) (y : TotalInf 3 0),
      y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
        (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map φ.op).app
          (op ⦋0⦌) p).1.2 0) →
      (∀ j, y.2.1 0 < halvesValues j - r ∨ halvesValues j + r < y.2.1 0) ∧
        y.2 ∈ boxFamily fun l => (I l).reindex (φ l).toOrderHom := by
    intro L φ y hy
    rw [hS φ] at hy
    obtain ⟨q, ⟨⟨h1, h2⟩, hb⟩, rfl⟩ := hy
    exact ⟨hpts q h1 h2 fun l => ⟨((I l).a_mono 0 _ (Fin.zero_le _) _).trans_lt (hb l).1,
      (hb l).2.trans_le ((I l).b_mono _ _ (Fin.le_last _) _)⟩, hb⟩
  refine ⟨p, hI, hG, ?_, fun d => ?_, fun j => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · show (fun l => (p.1.1 l).reindex _) = fun l => (s.1.1 l).reindex _
      rw [hI, hsI]
      funext l
      fin_cases l <;>
        refine IntSimplex.ext (funext₂ fun k _ => ?_) (funext₂ fun k _ => ?_) <;>
        fin_cases k <;> rfl
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      show p.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (p.1.1 l).reindex _} =
        s.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (s.1.1 l).reindex (middleFace l).toOrderHom}
      rw [hG, hI, hsG, hsI, inter_assoc]
      have hbox : ∀ z, z ∈ boxFamily (fun l => (I l).reindex
          (slabFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) l).toOrderHom) ↔
          z ∈ boxFamily fun l => (stepIntervals _ hxs ks hks hr l).reindex
            (middleFace l).toOrderHom := fun z =>
        forall_congr' fun l => by fin_cases l <;> exact Iff.rfl
      refine congrArg (heightGraph T e ∩ ·) (Set.ext fun w => ?_)
      refine ⟨fun h => (hbox _).1 h.2, fun h => ⟨fun l => ?_, (hbox _).2 h⟩⟩
      have hl := ((hbox _).2 h) l
      exact ⟨((I l).a_mono 0 _ (Fin.zero_le _) _).trans_lt hl.1,
        hl.2.trans_le ((I l).b_mono _ _ (Fin.le_last _) _)⟩
  · intro y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    change y.2.1 0 ≤ ((p.1.1 0).reindex d.toOrderHom).a j y.2.2 ∨
      ((p.1.1 0).reindex d.toOrderHom).b j y.2.2 ≤ y.2.1 0
    rw [hI]
    exact ((hface _ y hy).1 (d.toOrderHom j)).imp le_of_lt le_of_lt
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨hy, hb⟩ := hface _ _ ⟨z, hz, rfl⟩
    have h : halvesValues j - r < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < halvesValues j + r := hb 0
    rcases hy j with h' | h'
    · linarith [h.1]
    · linarith [h.2]

end FusionFieldTheory.Handles.Tower
