/-
One strip beyond the marked plane, and homotopies of paths of such morphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSitePaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath

/-!
# A strip beyond the marked plane

The marked plane pushed from its end and one strip beyond it give a morphism from the marked plane
and a plane to the marked plane. The pairs of maps that give one form a convex set, so paths of
such morphisms with the same ends are homotopic along straight interpolations.

* `FactorizationHomology.Bridge.IsStripBeyond`, `endStrip`: the morphisms.
* `homotopic_of_endStrip`: a straight path and a further one are homotopic to any third.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-- A push fixing the origin and a strip on the positive side beyond it. -/
structure IsStripBeyond (β a : IncreasingMap) : Prop where
  map_zero : β 0 = 0
  pos : ∀ x, 0 < a x
  lt : ∀ x y, β x < a y

theorem IsStripBeyond.mix {β a β' a' : IncreasingMap} (h : IsStripBeyond β a)
    (h' : IsStripBeyond β' a') (t : I) :
    IsStripBeyond (IncreasingMap.mix t β β') (IncreasingMap.mix t a a') where
  map_zero := by simp [h.map_zero, h'.map_zero]
  pos x := by
    have := lt_mix (t := t) (a := a) (b := a') (A := (0 : ℝ)) (B := (0 : ℝ)) (h.pos x) (h'.pos x)
    simpa using this
  lt x y := (mix_lt (h.lt x y) (h'.lt x y)).trans_le (le_of_eq (mix_apply _ _ _ _).symm)

/-- The marked plane pushed and a strip beyond it. -/
def endStrip (β a : IncreasingMap) (h : IsStripBeyond β a) :
    markedPair markedPlane.{w + 1} MarkedPointSurface.plane ⟶ markedOne markedPlane :=
  pairTo (stripEnd β h.map_zero) (stripIn a fun x => (h.pos x).ne')
    (disjoint_markedEnd_discIn _ (inSeparated_stripEnd (fun x => (h.pos x).ne')
      fun x y => (h.lt x y).ne))
    fun q hq => Or.inl (hits_stripEnd β h.map_zero q hq)

theorem endStrip_congr {β β' a a' : IncreasingMap} (e : β = β') (e' : a = a') (h h') :
    endStrip.{w} β a h = endStrip β' a' h' := by
  subst e e'
  rfl

theorem continuous_endStrip {T : Type*} [TopologicalSpace T] (β a : T → IncreasingMap)
    (hβ : Continuous fun q : T × ℝ => β q.1 q.2) (ha : Continuous fun q : T × ℝ => a q.1 q.2)
    (h : ∀ t, IsStripBeyond (β t) (a t)) :
    Continuous fun t => endStrip.{w} (β t) (a t) (h t) :=
  continuous_pairTo _ _
    ((continuous_planeProd _ _ hβ continuous_snd).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp ((continuous_liftPunctured _
      (continuous_planeProd _ _ ha continuous_snd)
        (fun t => planeProd_ne_zero fun x => ((h t).pos x).ne')).prodMk
        continuous_const)).subtype_mk _) _ _

/-- Interpolations between two continuous families of maps are continuous. -/
theorem continuous_mix₂ {T : Type*} [TopologicalSpace T] (f g : T → IncreasingMap)
    (hf : Continuous fun q : T × ℝ => f q.1 q.2) (hg : Continuous fun q : T × ℝ => g q.1 q.2) :
    Continuous fun q : (I × T) × ℝ => IncreasingMap.mix q.1.1 (f q.1.2) (g q.1.2) q.2 := by
  have hf' : Continuous fun q : (I × T) × ℝ => f q.1.2 q.2 :=
    hf.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hg' : Continuous fun q : (I × T) × ℝ => g q.1.2 q.2 :=
    hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  simp only [mix_apply]
  fun_prop

theorem mix_self (t : I) (a : IncreasingMap) : IncreasingMap.mix t a a = a := by
  ext x
  simp only [mix_apply]
  ring

/-- A straight path followed by one of strips is homotopic to one of strips with the same ends. -/
theorem homotopic_of_endStrip
    {F₀ F₁ F₂ : markedPair markedPlane.{w + 1} MarkedPointSurface.plane ⟶ markedOne markedPlane}
    (A : Path F₀ F₁) (B : Path F₁ F₂) (C : Path F₀ F₂) (βB aB βC aC : I → IncreasingMap)
    (hB : ∀ t, IsStripBeyond (βB t) (aB t)) (hC : ∀ t, IsStripBeyond (βC t) (aC t))
    (cβB : Continuous fun q : I × ℝ => βB q.1 q.2) (caB : Continuous fun q : I × ℝ => aB q.1 q.2)
    (cβC : Continuous fun q : I × ℝ => βC q.1 q.2) (caC : Continuous fun q : I × ℝ => aC q.1 q.2)
    (eA : ∀ t, A t = endStrip (IncreasingMap.mix t (βC 0) (βB 0))
      (IncreasingMap.mix t (aC 0) (aB 0)) ((hC 0).mix (hB 0) t))
    (eB : ∀ t, B t = endStrip (βB t) (aB t) (hB t))
    (eC : ∀ t, C t = endStrip (βC t) (aC t) (hC t))
    (eβ : βC 1 = βB 1) (ea : aC 1 = aB 1) : (A.trans B).Homotopic C := by
  have e₀ : F₀ = endStrip (βC 0) (aC 0) (hC 0) := C.source.symm.trans (eC 0)
  have e₂ : F₂ = endStrip (βB 1) (aB 1) (hB 1) := B.target.symm.trans (eB 1)
  -- the straight path between the two ends
  let C' : Path F₀ F₂ :=
    { toFun := fun t => endStrip (IncreasingMap.mix t (βC 0) (βB 1))
        (IncreasingMap.mix t (aC 0) (aB 1)) ((hC 0).mix (hB 1) t)
      continuous_toFun := continuous_endStrip _ _ (continuous_mix _ _) (continuous_mix _ _) _
      source' := (endStrip_congr (mix_zero _ _) (mix_zero _ _) _ _).trans e₀.symm
      target' := (endStrip_congr (mix_one _ _) (mix_one _ _) _ _).trans e₂.symm }
  have hcont : Continuous fun p : I × I =>
      endStrip.{w} (IncreasingMap.mix p.1 (βC 0) (βB p.2))
        (IncreasingMap.mix p.1 (aC 0) (aB p.2)) ((hC 0).mix (hB p.2) p.1) :=
    continuous_endStrip _ _
      (continuous_mix₂ (fun _ => βC 0) βB ((βC 0).contDiff.continuous.comp continuous_snd) cβB)
      (continuous_mix₂ (fun _ => aC 0) aB ((aC 0).contDiff.continuous.comp continuous_snd) caB) _
  have h₁ : (A.trans B).Homotopic ((Path.refl F₀).trans C') :=
    Canon.trans_homotopic_trans_of_square ⟨_, hcont⟩ A C' (Path.refl F₀) B eA (fun _ => rfl)
      (fun s => e₀.trans (endStrip_congr (mix_zero _ _).symm (mix_zero _ _).symm _
        ((hC 0).mix (hB s) 0)))
      fun s => (eB s).trans (endStrip_congr (mix_one _ _).symm (mix_one _ _).symm _
        ((hC 0).mix (hB s) 1))
  have hcont' : Continuous fun p : I × I =>
      endStrip.{w} (IncreasingMap.mix p.1 (IncreasingMap.mix p.2 (βC 0) (βB 1)) (βC p.2))
        (IncreasingMap.mix p.1 (IncreasingMap.mix p.2 (aC 0) (aB 1)) (aC p.2))
        (((hC 0).mix (hB 1) p.2).mix (hC p.2) p.1) :=
    continuous_endStrip _ _
      (continuous_mix₂ (fun t => IncreasingMap.mix t (βC 0) (βB 1)) βC (continuous_mix _ _) cβC)
      (continuous_mix₂ (fun t => IncreasingMap.mix t (aC 0) (aB 1)) aC (continuous_mix _ _) caC) _
  have h₂ : C'.Homotopic C :=
    ⟨{ toFun := _
       continuous_toFun := hcont'
       map_zero_left := fun t =>
        endStrip_congr (mix_zero _ _) (mix_zero _ _) _ ((hC 0).mix (hB 1) t)
       map_one_left := fun t =>
        (endStrip_congr (mix_one _ _) (mix_one _ _) _ (hC t)).trans (eC t).symm
       prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · exact endStrip_congr ((congrArg (IncreasingMap.mix s · _) (mix_zero _ _)).trans
            ((mix_self _ _).trans (mix_zero _ _).symm))
            ((congrArg (IncreasingMap.mix s · _) (mix_zero _ _)).trans
              ((mix_self _ _).trans (mix_zero _ _).symm))
            (((hC 0).mix (hB 1) 0).mix (hC 0) s) ((hC 0).mix (hB 1) 0)
        · exact endStrip_congr ((congrArg₂ (IncreasingMap.mix s) (mix_one _ _) eβ).trans
            ((mix_self _ _).trans (mix_one _ _).symm))
            ((congrArg₂ (IncreasingMap.mix s) (mix_one _ _) ea).trans
              ((mix_self _ _).trans (mix_one _ _).symm))
            (((hC 0).mix (hB 1) 1).mix (hC 1) s) ((hC 0).mix (hB 1) 1) }⟩
  exact h₁.trans ((Path.Homotopic.refl_trans C').trans h₂)

end FactorizationHomology.Bridge

end
