/-
Folds among alternating parallels and the cobordism `⌣ ∘ ⌢` of a sorted cable.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Balanced
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.BirthTargets
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Exchange
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Fold

/-!
# Folds at targets

The isomorphism from the alternating cable to a target after a birth carries the fold over the
segment between the born parallels to the cobordism `⌣ ∘ ⌢` of the last pair.

## Main results

* `Lasagna.Shape.IsBornMotion.comp`: motions with a moving arc and their times.
* `FoamCat.KirbyColour.targetMap_comp_fold`: folds at targets.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius Strand bornArc cable Diagram SphereLink)
open Lasagna.Shape

noncomputable section

namespace Lasagna.Shape

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {W : σ → ℝ → ℂ} {i : Fin m}
  {Γ : ℝ → ℝ → ℂ} {s₀ : ℝ}

/-- A motion with a moving arc, with another time among those of the arc. -/
theorem IsBornMotion.comp (h : IsBornMotion cmp dir W i Γ s₀) (hs₀ : 0 ≤ s₀) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hm : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Icc s₀ 1) :
    IsBornMotion cmp dir (fun a s => W a (φ s)) i (fun s => Γ (φ s)) 0 :=
  ⟨⟨fun a => (h.motion.contDiff a).comp hφ, h.motion.dir_sq, fun a b s hs =>
      h.motion.injective a b _ ⟨hs₀.trans (hm s hs).1, (hm s hs).2⟩⟩,
    h.contDiff.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd),
    fun a ha s hs => h.apart a ha _ (hm s hs), fun s hs => h.symm_ne _ (hm s hs),
    fun s hs => h.middle _ (hm s hs)⟩

/-- The curves of a fold at one time depend on the places at this time only. -/
theorem stillFold_congr {W' : σ → ℝ → ℂ} {Γ' : ℝ → ℝ → ℂ} {s s' : ℝ} (hW : ∀ a, W a s = W' a s')
    (hΓ : Γ s = Γ' s') :
    (foldCurve W dir Γ fun _ => s) = foldCurve W' dir Γ' fun _ => s' := by
  funext α u
  rcases α with a | b
  · exact Prod.ext rfl (hW a)
  · exact Prod.ext rfl (congrFun hΓ _)

end Lasagna.Shape

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)}
  {f : Parallel m ≃ Strand k} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {T : Knot.Tube L} {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2}

/-- The segment between two neighbours runs along the axis without a stop. -/
theorem re_deriv_cupSegment_ne (j : ℕ) :
    (deriv (fun t => (cupSegment j t : ℂ)) (1 / 2)).re ≠ 0 := by
  have hd : HasDerivAt (cupSegment j) (copyRadius (negNumber j) - copyRadius (posNumber j))
      (1 / 2) :=
    ((((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).mul_const (copyRadius (posNumber j))).add
      ((hasDerivAt_id (1 / 2 : ℝ)).mul_const (copyRadius (negNumber j)))).congr_deriv (by ring)
  rw [hd.ofReal_comp.deriv, Complex.ofReal_re, sub_ne_zero]
  intro e
  have := Lasagna.Strand.copyRadius_injective e
  rcases posNumber_cases j with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

variable (T) in
/-- **The fold over the segment between two new neighbours has a diagram.** -/
theorem exists_stillFold (hj : j ≤ m i) :
    ∃ F : Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T (addPair m i)),
      (∀ x ∈ closedBall 0 1, (F.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
      F.surface.carrier = carrier T.toSphere (ofCurves (pairComp (fun a : Parallel m => a.1) i)
        (foldCurve (fun a _ => (copyRadius (newNumber i j a) : ℂ)) (fun a => parallelSign a.2)
          (fun _ t => (cupSegment j t : ℂ)) fun _ => 0)) := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have hseg : cupArcAt (halves m) i j 1 (1 / 2) = fun t => (cupSegment j t : ℂ) :=
    funext fun t => (cupArcAt_ends t).1
  have hM := (isBornMotion_cup (i := i) (j := j) one_pos (isTarget_sortTarget m)).comp
    (by norm_num) (φ := fun _ => 1 / 2) contDiff_const fun _ _ => h2
  simp only [(cupPath_ends _).2.1, hseg] at hM
  have hK : IsPlaced T.toSphere (framedCable T (addPair m i))
      (pairComp (fun a : Parallel m => a.1) i)
      (fun a => pairPath (fun a _ => (copyRadius (newNumber i j a) : ℂ))
        (fun _ t => (cupSegment j t : ℂ)) a 0) (pairDir fun a => parallelSign a.2) := by
    convert isPlaced_cupMiddle (H := 1) (f := sortTarget m) T hj using 1
    funext a
    rcases a with a | b
    · exact (cupPath_ends a).2.1.symm
    · exact (congrFun hseg _).symm
  obtain ⟨F, hb, hF⟩ := exists_foldDiagram hM (isSchedule_const (by simp : (0 : ℝ) ∈ Icc 0 1))
    (fun _ => re_deriv_cupSegment_ne j) hK hK
  exact ⟨F, fun x _ => hb x, hF.carrier_eq⟩

/-- **A fold at targets**: the isomorphism to a target after a birth carries the fold over the
segment between the born parallels to the cobordism `⌣ ∘ ⌢` of the last pair. -/
theorem targetMap_comp_fold (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q) (hj : j ≤ m i) (hf : IsTarget f)
    {W : Parallel m → ℝ → ℂ} {Γ : ℝ → ℝ → ℂ} {s : ℝ}
    (hW : ∀ a, W a s = copyRadius (newNumber i j a)) (hΓ : Γ s = fun t => (cupSegment j t : ℂ))
    {F : Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T (addPair m i))}
    (hb : ∀ x ∈ closedBall 0 1, (F.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hF : F.surface.carrier = carrier T.toSphere (ofCurves (pairComp (fun a : Parallel m => a.1) i)
      (foldCurve W (fun a => parallelSign a.2) Γ fun _ => s)))
    {E : Diagram (fun _ : Unit => cable T.toSphere (Lasagna.addPair k i))
      (cable T.toSphere (Lasagna.addPair k i))} (hE : StatementNotions.IsCapCup T.toSphere i E) :
    (targetMap T hfac ((isExtendedTarget_extendTarget hj f).isTarget hf)).toLinearMap ∘ₗ
        A.totalMap F =
      A.totalMap E ∘ₗ
        (targetMap T hfac ((isExtendedTarget_extendTarget hj f).isTarget hf)).toLinearMap := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hC : copyRadius (numberBound m k) < 1 := copyRadius_lt_one _
  set H := (1 - copyRadius (numberBound m k)) / 4 with hHdef
  have hH : 0 < H := by linarith
  have hborn := isBornMotion_cup (i := i) (j := j) (k := k) hH hf
  have hM := hborn.comp h2.1 (φ := fun s => 1 / 2 + (1 - 1 / 2) * s)
    (contDiff_const.add (contDiff_const.mul contDiff_id)) fun s hs => by
      constructor <;> linarith [hs.1, hs.2]
  have hg := (isExtendedTarget_extendTarget hj f).isTarget hf
  have hc : (fun q => pairComp (fun p : Parallel m => p.1) i ((pairEquiv hj).symm q)) =
      fun q : Parallel (addPair m i) => q.1 := funext fun q => (pairEquiv_spec hj q).1
  have hd : (fun q => pairDir (fun p : Parallel m => parallelSign p.2) ((pairEquiv hj).symm q)) =
      fun q : Parallel (addPair m i) => parallelSign q.2 := funext fun q => (pairEquiv_spec hj q).2
  have hP : IsTargetMotion (extendTarget hj f) (pairMotion hj H f) := by
    refine ⟨?_, pairMotion_zero hj, pairMotion_one hj, fun a t ht =>
      (norm_lt_one_of_lift hH (by linarith) hj t).2 a ht⟩
    have h := (hborn.isMotion_pairPath h2).reindex (pairEquiv hj).symm
    simp only [Function.comp_def, hc, hd] at h
    exact h
  have he := (isMotionMap_targetMap (A := A) (T := T) hfac hg hP).reindex (pairEquiv hj)
  have hc' : (fun a : Parallel (addPair m i) => a.1) ∘ pairEquiv hj =
      pairComp (fun p : Parallel m => p.1) i := by
    rw [← hc]; funext a; simp
  have hd' : (fun a : Parallel (addPair m i) => parallelSign a.2) ∘ pairEquiv hj =
      pairDir fun p : Parallel m => parallelSign p.2 := by
    rw [← hd]; funext a; simp
  have hp' : pairMotion hj H f ∘ pairEquiv hj =
      pairPath (fun a s => cupPath i j H f a (1 / 2 + (1 - 1 / 2) * s))
        (fun s => cupArcAt k i j H (1 / 2 + (1 - 1 / 2) * s)) := by
    funext a s
    simp only [Function.comp_apply, pairMotion, Equiv.symm_apply_apply]
    rcases a with a | b <;> rfl
  rw [hc', hd', hp'] at he
  have e0 : (1 / 2 + (1 - 1 / 2) * 0 : ℝ) = 1 / 2 := by norm_num
  have e1 : (1 / 2 + (1 - 1 / 2) * 1 : ℝ) = 1 := by norm_num
  have hp : ∀ x : ℝ, (fun a => pairPath (fun a s => cupPath i j H f a (1 / 2 + (1 - 1 / 2) * s))
      (fun s => cupArcAt k i j H (1 / 2 + (1 - 1 / 2) * s)) a x) =
      fun a => pairPath (cupPath i j H f) (cupArcAt k i j H) a (1 / 2 + (1 - 1 / 2) * x) :=
    fun x => funext (by rintro (a | b) <;> rfl)
  have hmid : cupArcAt k i j H (1 / 2 + (1 - 1 / 2) * 0) = fun t => (cupSegment j t : ℂ) := by
    rw [e0]; exact funext fun t => (cupArcAt_ends t).1
  have hend : cupArcAt k i j H (1 / 2 + (1 - 1 / 2) * 1) = bornArc k i := by
    rw [e1]; exact funext fun t => (cupArcAt_ends t).2
  refine Lasagna.Theory.totalMap_fold_comm hI hM ?_ ?_ ?_ ?_ he F E hb hE.1 (hF.trans ?_)
    (hE.carrier_eq_fold (fun a => parallelSign_mul_self a.2) f (fun a => (hf a).1)
      (fun a => by rw [e1]; exact (cupPath_ends a).2.2) hend)
  · rw [hmid]
    exact re_deriv_cupSegment_ne j
  · rw [hend]
    exact (Lasagna.deriv_bornArc_half_re k i).ne
  · rw [hp, e0]
    exact isPlaced_cupMiddle T hj
  · rw [hp, e1]
    exact isPlaced_cupEnd T hf
  · rw [stillFold_congr (W' := fun a s => cupPath i j H f a (1 / 2 + (1 - 1 / 2) * s))
      (Γ' := fun s => cupArcAt k i j H (1 / 2 + (1 - 1 / 2) * s)) (s' := 0)
      (fun a => by rw [hW, e0, (cupPath_ends a).2.1]) (hΓ.trans hmid.symm)]

end FoamCat.KirbyColour

end
