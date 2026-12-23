/-
Codes that differ by a relabelling present the same tangles.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Sweep
import Canon.Lemmas.Tangle.MarkingPoints

/-!
# Relabelled codes

A relabelling of the crossings of a tangle code, with a rotation of the labels of the four ends at
each crossing, changes nothing about the tangles that the code presents.  So the picture of a planar
code is a picture of the code itself, up to the components without crossings.

## Main results

* `Checks.PlanarTangleCode.presents_of_isoCarrying`: codes that differ by a relabelling.
* `Checks.PlanarTangleCode.exists_presents_withLoops`: a planar code presents a tangle, with some
  number of components without crossings.
-/

open Set TangleB Sum

namespace Checks.PlanarTangleCode

variable {a b k l : ℕ}

/-- **Codes that differ by a relabelling present the same tangles.** -/
theorem presents_of_isoCarrying {P P' : RawPD a b} {o : P.Orientation} {o' : P'.Orientation}
    {T : TangleB k l} (h : P'.Presents o' T) (hP : RawPD.IsoCarrying P P' o.out o'.out) :
    P.Presents o T := by
  obtain ⟨hT, comp, par, hm⟩ := h
  obtain ⟨hloops, e, r, hedge, hover, hout⟩ := hP
  obtain ⟨φ, hφ⟩ : ∃ φ : P.Dart → P'.Dart, φ = RawPD.dartMap e r := ⟨_, rfl⟩
  rw [← hφ] at hedge hout
  have hr : ∀ p, φ (inr p) = inr p := fun p => congrFun hφ _
  have h₀ : ∀ c, φ (inl (c, 0)) = inl (e c, r c) := fun c => by
    rw [hφ]
    exact congrArg (fun i => inl (e c, i)) (zero_add _)
  have h₁ : ∀ c, φ (inl (c, 1)) = inl (P'.rot (e c, r c)) := fun c => by
    rw [hφ]
    exact congrArg (fun i => inl (e c, i)) (add_comm _ _)
  have hopp : ∀ x, φ (inl (P.opp x)) = inl (P'.opp (e x.1, x.2 + r x.1)) := fun x => by
    rw [hφ]
    exact congrArg (fun i => inl (e x.1, i)) (add_right_comm _ _ _)
  have hin : ∀ x, φ (inl x) = inl (e x.1, x.2 + r x.1) := fun x => congrFun hφ _
  obtain ⟨m₁, m₂, -, -, -, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄⟩ := id hm
  refine ⟨hT, fun d => comp (φ d), fun d => par (φ d), fun x => ?_, fun d => m₂ _, fun c => ?_,
    fun c => ?_, fun c => ?_, ?_, fun i => ?_, ?_, ?_, fun i => ?_, ?_, ?_, fun d hd => ?_,
    hloops.trans m₁₄⟩
  · beta_reduce
    rw [hopp, hin]
    exact m₁ _
  · beta_reduce
    rw [h₀, h₁]
    exact ⟨(hm.markPoint_rot_ne _).symm, (hm.proj_markPoint_rot _).symm⟩
  · beta_reduce
    rw [h₀, h₁]
    have e₁ : P.oddOver c = P'.isOver (P'.rot (e c, r c)) :=
      (show P.oddOver c = P.isOver (c, 1) by simp [RawPD.isOver]).trans ((hover (c, 1)).symm.trans
        (congrArg (fun i => P'.isOver (e c, i)) (add_comm _ _)))
    have e₂ : P'.rot (P'.rot (e c, r c)) = P'.opp (e c, r c) :=
      Prod.ext rfl (add_assoc _ _ _)
    rw [e₁, hm.isOver_iff, e₂, hm.markPoint_opp]
    rfl
  · beta_reduce
    rw [← hout, ← hout, h₀, h₁]
    have h := hm.det2_markDir_rot_pos hT (e c, r c)
    rw [RawPD.markDir, RawPD.markDir] at h
    cases h₂ : o'.out (inl (e c, r c)) <;> cases h₃ : o'.out (inl (P'.rot (e c, r c))) <;>
      simp only [h₂, h₃, Bool.false_eq_true, if_false, if_true, det2_neg_left,
        det2_neg_right, neg_neg] at h ⊢
    · simpa using h
    · simpa using h.le
    · simpa using h.le
    · simpa using h
  · refine (m₆.comp (Set.bijOn_univ.2 e.bijective)).congr fun c _ => ?_
    beta_reduce
    rw [h₀]
    exact (hm.proj_markPoint_eq (e c, r c)).symm
  · simpa only [hr, ← hout] using m₇ i
  · simpa only [hr] using m₈
  · simpa only [hr] using m₉
  · simpa only [hr, ← hout] using m₁₀ i
  · simpa only [hr] using m₁₁
  · simpa only [hr] using m₁₂
  · have := m₁₃ (φ d) ((hout d).trans hd)
    rwa [hedge] at this

/-- A code with another number of components without crossings. -/
def withLoops (P : RawPD a b) (m : ℕ) : RawPD a b :=
  { P with loops := m }

/-- The directions of the darts, with any directions of the components without crossings. -/
def withLoopsOrientation {P : RawPD a b} (o : P.Orientation) (m : ℕ) :
    (withLoops P m).Orientation where
  out := o.out
  out_edge := o.out_edge
  out_opp := o.out_opp
  loopDir _ := true

/-- **A planar code presents a tangle**, with some number of components without crossings. -/
theorem exists_presents_withLoops {P : RawPD a b} (hP : P.IsPlanar) (o : P.Orientation) :
    ∃ (m k l : ℕ) (T : TangleB k l), (withLoops P m).Presents (withLoopsOrientation o m) T := by
  obtain ⟨edge, out, cs, hee, hout, hedge, hout', hnd, hcs, a', b', k, l, Q, oQ, ι, T, hι, hT, rfl,
    ha, hb⟩ := exists_isDrawn hP o fun x => decide (x.2 = 1 ∨ x.2 = 3) ==
      Fin.append P.oddOver (fun _ => false) x.1
  obtain rfl : a' = a := by simpa using congrArg List.length ha
  obtain rfl : b' = b := by simpa using congrArg List.length hb
  replace ha := congrFun (List.ofFn_injective ha)
  replace hb := congrFun (List.ofFn_injective hb)
  rw [List.nodup_ofFn] at hnd
  simp only [List.mem_ofFn] at hcs
  choose e₀ he₀ using fun c => (hcs (Fin.castAdd _ c)).2 ⟨c, rfl⟩
  have he : Function.Bijective e₀ := by
    refine ⟨fun c c' h => Fin.castAdd_injective _ (a' + b') ?_, fun c => ?_⟩
    · rw [← he₀, ← he₀, h]
    · obtain ⟨c', hc'⟩ := (hcs _).1 ⟨c, rfl⟩
      exact ⟨c', hnd ((he₀ c').trans hc')⟩
  let e : (withLoops P Q.loops).Crossing ≃ Q.Crossing := Equiv.ofBijective e₀ he
  let r : (withLoops P Q.loops).Crossing → ZMod 4 := fun c => -(ι (inl (e c, 0))).2
  have hname : ∀ d : P.Dart, ι (RawPD.dartMap (D := withLoops P Q.loops) e r d) = place P d := by
    rintro (⟨c, i⟩ | i | i)
    · refine (hι.turn (e c) (i + r c)).trans (Prod.ext (he₀ c) ?_)
      show (ι (inl (e c, 0))).2 + (i + -(ι (inl (e c, 0))).2) = i
      ring
    · exact ha i
    · exact hb i
  refine ⟨Q.loops, k, l, T, presents_of_isoCarrying hT ⟨rfl, e, r, fun d => ?_, fun ⟨c, i⟩ => ?_,
    fun d => ?_⟩⟩
  · obtain ⟨d', hd'⟩ : ∃ d' : P.Dart, RawPD.dartMap (D := withLoops P Q.loops) e r d' =
        Q.edge (RawPD.dartMap e r d) := by
      rcases Q.edge (RawPD.dartMap e r d) with ⟨c, i⟩ | p
      · refine ⟨inl (e.symm c, i - r (e.symm c)), ?_⟩
        show inl (e (e.symm c), i - r (e.symm c) + r (e.symm c)) = _
        rw [e.apply_symm_apply, sub_add_cancel]
      · exact ⟨inr p, rfl⟩
    have h := (hname d').symm.trans ((congrArg ι hd').trans ((hι.edge_eq _).trans
      ((congrArg edge (hname d)).trans (hedge d))))
    rw [← hd', place_injective P h]
    rfl
  · have h : Q.oddOver (e c) = (decide ((ι (inl (e c, 0))).2 + 1 = 1 ∨
        (ι (inl (e c, 0))).2 + 1 = 3) == P.oddOver c) := by
      rw [hι.front_eq, hι.turn, show (ι (inl (e c, 0))).1 = Fin.castAdd (a' + b') c from he₀ c]
      exact congrArg _ (Fin.append_left P.oddOver (fun _ => false) c)
    show (decide (i + -(ι (inl (e c, 0))).2 = 1 ∨ i + -(ι (inl (e c, 0))).2 = 3) ==
      Q.oddOver (e c)) = (decide (i = 1 ∨ i = 3) == P.oddOver c)
    rw [h]
    generalize (ι (inl (e c, 0))).2 = j
    generalize P.oddOver c = s
    revert i j s
    decide
  · exact (hι.out_eq _).trans ((congrArg out (hname d)).trans (hout' d))

end Checks.PlanarTangleCode
