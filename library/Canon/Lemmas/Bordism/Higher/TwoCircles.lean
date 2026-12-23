import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.Lemmas.Bordism.Higher.ClosedFibreBetween
import Canon.Lemmas.Bordism.Higher.ColouredCircle

/-!
# Two circles of two colours as a 1-morphism

Two disjoint copies of the circle times an interval, coloured `false` and `true`, form the
disjoint union of two circles as a 1-morphism of coloured framed surfaces.

## Main definitions

* `HigherBord.twoCircles`: this 1-morphism.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

/-- The two coloured circles, as a pair of 1-morphisms. -/
def circlesPair :
    StableStrTuple (EuclideanSpace ℝ (Fin (1 + 1)))
      (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1) 2
      (fun i => ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌) i).len) 0 :=
  ⟨(circleInterval.1.1, fun β : Fin 2 => colouredCircleGraph (decide (β = 1))), by
    refine ⟨?_, fun β β' hne => ?_⟩
    · obtain ⟨⟨r, hr⟩, -⟩ := circleInterval.2
      obtain ⟨σ, hI, hG⟩ := hr 0
      refine ⟨r + 1, fun β => ⟨(σ.recolour (decide (β = 1))).shift
        (colourPosition (decide (β = 1))), hI, ?_⟩⟩
      rw [StrSimplex.graphInf_shift, StrSimplex.graphInf_recolour, hG]
      rfl
    · refine Set.disjoint_left.2 ?_
      rintro y ⟨_, ⟨_, ⟨z, -, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨z', -, rfl⟩, rfl⟩, he⟩
      have h : colourPosition (decide (β' = 1)) = colourPosition (decide (β = 1)) :=
        congrArg (fun y => y.1 0) he
      fin_cases β <;> fin_cases β' <;> simp [colourPosition] at h hne⟩

/-- Two circles of the two colours times an interval, a 1-morphism of coloured framed surfaces. -/
def twoCircles :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌ :=
  StableStrTuple.gamma (![0, 1, 1] : Fin (2 + 1) → Fin (1 + 1)) circlesPair

/-- The points of the two circles are those of the two copies. -/
theorem mem_twoCircles
    (z : GraphInf (EuclideanSpace ℝ (Fin (1 + 1)))
      (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) 0) :
    z ∈ twoCircles.1.2 0 ↔ ∃ c, z ∈ colouredCircleGraph c := by
  constructor
  · intro h
    obtain ⟨β, -, hz⟩ := Set.mem_iUnion₂.1 h
    exact ⟨_, hz⟩
  · rintro ⟨c, hz⟩
    refine Set.mem_iUnion₂.2 ?_
    cases c
    · exact ⟨(0 : Fin 2), rfl, hz⟩
    · exact ⟨(1 : Fin 2), rfl, hz⟩

/-- Both colours occur on the two circles. -/
theorem exists_proj_twoCircles (c : Bool) : ∃ z ∈ twoCircles.1.2 0, z.2.proj = c := by
  obtain ⟨z, hz, -⟩ : circleMid 1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (circleInterval.1.2 0) := by
    obtain ⟨r, j', -, -, -, -, hr⟩ := isEmbeddedClosedManifold_circleInterval
    exact (hr.subset ⟨(1 : Circle), rfl⟩).1
  exact ⟨_, (mem_twoCircles _).2 ⟨c, _, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩

/-- The two copies of the circle, embedded side by side. -/
def twoCirclesPoint (z : Circle ⊕ Circle) : (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ) :=
  (Fin.cons (z.elim (fun _ => (0 : ℝ)) fun _ => 1) (midScale ((z.elim id id : Circle) : ℂ)).1,
    (midScale ((z.elim id id : Circle) : ℂ)).2)

/-- The two copies of the circle are embedded smoothly. -/
theorem contMDiff_twoCirclesPoint :
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ)) ∞ twoCirclesPoint := by
  have hF : ContDiff ℝ ∞ fun q : ℝ × ((Fin 1 → ℝ) × (Fin (1 + 1) → ℝ)) =>
      ((Fin.cons q.1 q.2.1 : Fin 2 → ℝ), q.2.2) := by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_snd.comp contDiff_snd)
    match i with
    | 0 => exact contDiff_fst
    | 1 => exact (contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_fst.comp contDiff_snd)
  exact hF.contMDiff.comp ((contMDiff_const.sumElim contMDiff_const).prodMk_space
    (contMDiff_midScale_circle.comp (contMDiff_id.sumElim contMDiff_id)))

/-- Forgetting the position of a copy. -/
def forgetPosition :
    ((Fin 2 → ℝ) × (Fin (1 + 1) → ℝ)) →L[ℝ] (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) :=
  (Pi.compRightL ℝ (fun _ => ℝ) Fin.succ).prodMap (ContinuousLinearMap.id ℝ _)

/-- Without their positions the two copies are the scaled circle. -/
theorem forgetPosition_twoCirclesPoint (z : Circle ⊕ Circle) :
    forgetPosition (twoCirclesPoint z) = midScale ((z.elim id id : Circle) : ℂ) := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i
  rfl

/-- A map of the circle that is the scaled circle once the position is forgotten has injective
differentials. -/
theorem injective_mfderiv_of_forgetPosition {f : Circle → (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ)}
    (hf : ∀ w, forgetPosition (f w) = midScale (w : ℂ)) (y : Circle)
    (hd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ)) f y) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ)) f y) := by
  intro v v' hv
  have h := (forgetPosition.hasFDerivAt.hasMFDerivAt.comp y hd.hasMFDerivAt).mfderiv
  rw [show (forgetPosition : _ → _) ∘ f = fun w : Circle => midScale (w : ℂ) from funext hf] at h
  refine injective_mfderiv_midScale_circle y ?_
  rw [h]
  exact congrArg forgetPosition hv

/-- The differentials of the two embedded circles are injective. -/
theorem injective_mfderiv_twoCirclesPoint (z : Circle ⊕ Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ)) twoCirclesPoint z) :=
  by
  have hd : ∀ z, MDifferentiableAt (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 1) → ℝ))
      twoCirclesPoint z := fun z => contMDiff_twoCirclesPoint.mdifferentiableAt (by simp)
  cases z with
  | inl y =>
    have h1 := mfderiv_comp y (hd _)
      (ContMDiff.inl.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
    rw [mfderiv_sumInl (p := (Sum.inl y : Circle ⊕ Circle))] at h1
    intro v v' hv
    refine injective_mfderiv_of_forgetPosition (f := twoCirclesPoint ∘ Sum.inl) (fun w => ?_) y
      ((hd _).comp y (ContMDiff.inl.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)) ?_
    · exact forgetPosition_twoCirclesPoint _
    · rw [h1]
      exact hv
  | inr y =>
    have h1 := mfderiv_comp y (hd _)
      (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
    rw [mfderiv_sumInr] at h1
    intro v v' hv
    refine injective_mfderiv_of_forgetPosition (f := twoCirclesPoint ∘ Sum.inr) (fun w => ?_) y
      ((hd _).comp y (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)) ?_
    · exact forgetPosition_twoCirclesPoint _
    · rw [h1]
      exact hv

/-- The copies of the circle lie at their positions in `ℝ^∞`. -/
theorem toInf_twoCirclesPoint (z : Circle ⊕ Circle) :
    Total.toInf ((twoCirclesPoint z).1, (twoCirclesPoint z).2, ExtSimplex.vertex 0) =
      (shiftInf (z.elim (fun _ => (0 : ℝ)) fun _ => 1) (circleMid (z.elim id id)).1,
        (circleMid (z.elim id id)).2) :=
  Prod.ext ((extendZero_eq_shiftInf _ (Fin.cons_zero _ _)).trans
    (congrArg _ (congrArg (extendZero 1) (funext fun i => Fin.cons_succ _ _ i)))) rfl

/-- The two circles are the disjoint union of two circles as a 1-morphism. -/
theorem isClosedOneMorphism_twoCircles :
    PBordStrGamma.IsClosedOneMorphism (k := 1) twoCircles
      (Unoriented.BordismB.circleManifold.sum Unoriented.BordismB.circleManifold) := by
  let j : Circle ⊕ Circle → TotalInf (1 + 1) 0 := fun z =>
    Total.toInf ((twoCirclesPoint z).1, (twoCirclesPoint z).2, ExtSimplex.vertex 0)
  obtain ⟨-, -, -, -, -, -, hr⟩ := isEmbeddedClosedManifold_circleInterval
  have hemb : PBordGamma.IsEmbeddedClosedManifold
      ((((PBordStrGamma.forget (F := EuclideanSpace ℝ (Fin (1 + 1)))
          (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).app
            (1 : ℕ)).app _).app (op ⦋0⦌) twoCircles)
      (Unoriented.BordismB.circleManifold.sum Unoriented.BordismB.circleManifold) j := by
    refine ⟨2, twoCirclesPoint, contMDiff_twoCirclesPoint, ?_, injective_mfderiv_twoCirclesPoint,
      fun _ => rfl, ?_⟩
    · intro (z : Circle ⊕ Circle) (w : Circle ⊕ Circle) h
      have h0 := congrArg (fun q => q.1 0) h
      have h2 := congrArg forgetPosition h
      replace h2 := ((forgetPosition_twoCirclesPoint z).symm.trans h2).trans
        (forgetPosition_twoCirclesPoint w)
      rw [midScale_eq] at h2
      have he := Subtype.ext (injective_midScaleLinear (add_right_cancel h2))
      rcases z with z | z <;> rcases w with w | w <;> simp [twoCirclesPoint] at h0 he ⊢ <;>
        exact congrArg _ he
    · ext y
      change y ∈ Set.range j ↔ y ∈ GraphInf.support _ _ (twoCircles.1.2 0) ∧
        y.2.1 1 = ((circleInterval.1.1 1).a 0 (ExtSimplex.vertex 0) +
          (circleInterval.1.1 1).b 0 (ExtSimplex.vertex 0)) / 2
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨⟨x, hx, hxe⟩, hmid⟩ := hr.subset ⟨(z.elim id id : Circle), rfl⟩
        refine ⟨⟨GraphInf.shift (z.elim (fun _ => (0 : ℝ)) fun _ => 1)
          (GraphInf.recolour (z.elim (fun _ => false) fun _ => true) x), ?_, ?_⟩, ?_⟩
        · refine (mem_twoCircles _).2 ⟨z.elim (fun _ => false) fun _ => true, ?_⟩
          refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
          cases z <;> rfl
        · rw [show j z = _ from toInf_twoCirclesPoint z, ← hxe]
          rfl
        · rw [show j z = _ from toInf_twoCirclesPoint z]
          exact hmid
      · rintro ⟨⟨g, hg, rfl⟩, hy⟩
        obtain ⟨c, _, ⟨x, hx, rfl⟩, rfl⟩ := (mem_twoCircles _).1 hg
        obtain ⟨(w : Circle), hw⟩ := hr.superset ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨if c then Sum.inr w else Sum.inl w, ?_⟩
        rw [show j _ = _ from toInf_twoCirclesPoint _]
        cases c <;> simp [GraphInf.shift, GraphInf.recolour, colourPosition, hw]
  exact ⟨⟨j, hemb⟩, fun y hy => between_of_isEmbeddedClosedManifold twoCircles hemb y hy⟩

end HigherBord
