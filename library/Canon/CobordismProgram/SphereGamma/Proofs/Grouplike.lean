import Canon.CobordismProgram.SphereGamma.Proofs.Special
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The Γ-space of an infinite loop space is grouplike

A loop suspended once has as inverse the same suspension run backwards in the new coordinate: the
loop in the wedge of two copies that runs through the first copy forwards and the second backwards
folds to a loop that contracts by shrinking the time.

## Main results

* `CobordismProgram.isInvertibleObj_infiniteLoopGamma`: every object has an inverse.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram

namespace SphereGamma

open SequentialSpectrum

variable (E : SequentialSpectrum.{0})

/-- The time of the fold: out and back, scaled by `1 - s`. -/
def tentTime : C(I × I, I) :=
  ⟨fun r => Set.projIcc 0 1 zero_le_one ((1 - (r.1 : ℝ)) * (1 - abs (2 * (r.2 : ℝ) - 1))),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The inclusion of the only element as the first of two. -/
def firstIncl : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun fun _ => 1

/-- The inclusion of the only element as the second of two. -/
def secondIncl : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun fun _ => 2

/-- The value of the loop that runs out in the first copy and back in the second. -/
def outBackValue (n : ℕ) (t : I) (x : ((smashFiniteSet E).obj (1 : ℕ)).space n) :
    ((smashFiniteSet E).obj (2 : ℕ)).space (n + 1) :=
  if (t : ℝ) ≤ 1 / 2 then
    Hom.app ((smashFiniteSet E).map firstIncl) (n + 1)
      (((smashFiniteSet E).obj (1 : ℕ)).structMap n (leftTime (1, t), x))
  else
    Hom.app ((smashFiniteSet E).map secondIncl) (n + 1)
      (((smashFiniteSet E).obj (1 : ℕ)).structMap n (σ (rightTime (1, t)), x))

/-- The value out and back is jointly continuous. -/
theorem continuous_outBackValue (n : ℕ) :
    Continuous fun r : I × ((smashFiniteSet E).obj (1 : ℕ)).space n =>
      outBackValue E n r.1 r.2 := by
  refine Continuous.if_le
    (f' := fun r : I × ((smashFiniteSet E).obj (1 : ℕ)).space n =>
      Hom.app ((smashFiniteSet E).map firstIncl) (n + 1)
        (((smashFiniteSet E).obj (1 : ℕ)).structMap n (leftTime (1, r.1), r.2)))
    (g' := fun r : I × ((smashFiniteSet E).obj (1 : ℕ)).space n =>
      Hom.app ((smashFiniteSet E).map secondIncl) (n + 1)
        (((smashFiniteSet E).obj (1 : ℕ)).structMap n (σ (rightTime (1, r.1)), r.2)))
    (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun r hr => ?_
  rw [leftTime_one_of_half_le hr.ge, rightTime_one_of_le_half hr.le, unitInterval.symm_zero,
    SequentialSpectrum.structMap_one]
  exact ((smashFiniteSet E).map firstIncl).app_base _ |>.trans
    (((smashFiniteSet E).map secondIncl).app_base _).symm

/-- The loop that runs out in the first copy and back in the second. -/
def outBack (q : ℕ) :
    C(I × GenLoop (Fin q) (((smashFiniteSet E).obj (1 : ℕ)).space q)
        (((smashFiniteSet E).obj (1 : ℕ)).base q),
      GenLoop (Fin (q + 1)) (((smashFiniteSet E).obj (2 : ℕ)).space (q + 1))
        (((smashFiniteSet E).obj (2 : ℕ)).base (q + 1))) :=
  suspendWith _ _ ⟨fun r => outBackValue E q r.1.2 r.2,
      (continuous_outBackValue E q).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
    (fun _ x => by
      change outBackValue E q 0 x = _
      rw [outBackValue, if_pos (by norm_num), leftTime_start, SequentialSpectrum.structMap_zero]
      exact ((smashFiniteSet E).map firstIncl).app_base _)
    (fun _ x => by
      change outBackValue E q 1 x = _
      rw [outBackValue, if_neg (by norm_num), rightTime_end, unitInterval.symm_one,
        SequentialSpectrum.structMap_zero]
      exact ((smashFiniteSet E).map secondIncl).app_base _)
    (fun _ t => by
      change outBackValue E q t _ = _
      simp only [outBackValue, SequentialSpectrum.structMap_base]
      split_ifs
      exacts [((smashFiniteSet E).map firstIncl).app_base _,
        ((smashFiniteSet E).map secondIncl).app_base _])

/-- The first projection of the out-and-back loop is the hurried suspension. -/
theorem loopMap_fst_outBack (q : ℕ) (γ : GenLoop (Fin q) (((smashFiniteSet E).obj (1 : ℕ)).space q)
    (((smashFiniteSet E).obj (1 : ℕ)).base q)) :
    loopMap ((smashFiniteSet E).map (SegalGamma.segalMorphism 2 0)) (q + 1) (q + 1)
        (outBack E q (0, γ)) =
      reparamLoop _ leftTime leftTime_start leftTime_end q q (1, γ) := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [loopMap_apply, outBack, suspendWith_apply, ContinuousMap.coe_mk]
  rw [reparamLoop_apply, outBackValue]
  split_ifs with ht
  · exact congrArg (fun f => Hom.app f (q + 1) _) (show (smashFiniteSet E).map firstIncl ≫
        (smashFiniteSet E).map (SegalGamma.segalMorphism 2 0) = 𝟙 _ by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact congrArg _ (SegalGamma.hom_ext (by decide)))
  · rw [leftTime_one_of_half_le (not_le.1 ht).le, SequentialSpectrum.structMap_one]
    induction ((smashFiniteSet E).obj (1 : ℕ)).structMap q
        (σ (rightTime (1, y 0)), γ fun i => y i.succ) using Quot.ind with
    | _ p =>
      refine Quot.sound ⟨Or.inr ?_, Or.inl rfl⟩
      exact congrFun (show (fun l : Fin 2 => (SegalGamma.segalMorphism 2 0).hom.toFun
        (secondIncl.hom.toFun l)) = fun _ => (0 : Fin 2) by decide) p.2

/-- The fold of the out-and-back loop is the suspension run out and back. -/
theorem loopMap_fold_outBack (q : ℕ) (γ : GenLoop (Fin q) (((smashFiniteSet E).obj (1 : ℕ)).space q)
    (((smashFiniteSet E).obj (1 : ℕ)).base q)) (y : Fin (q + 1) → I) :
    loopMap ((smashFiniteSet E).map TensorCat.foldMorphism) (q + 1) (q + 1)
        (outBack E q (0, γ)) y =
      ((smashFiniteSet E).obj (1 : ℕ)).structMap q (tentTime (0, y 0), γ fun i => y i.succ) := by
  have hfirst : (smashFiniteSet E).map firstIncl ≫ (smashFiniteSet E).map
      TensorCat.foldMorphism = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (SegalGamma.hom_ext (by decide))
  have hsecond : (smashFiniteSet E).map secondIncl ≫ (smashFiniteSet E).map
      TensorCat.foldMorphism = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (SegalGamma.hom_ext (by decide))
  simp only [loopMap_apply, outBack, suspendWith_apply, ContinuousMap.coe_mk]
  rw [outBackValue]
  split_ifs with ht
  · refine (congrArg (fun f => Hom.app f (q + 1) _) hfirst).trans
      (congrArg (((smashFiniteSet E).obj (1 : ℕ)).structMap q) (Prod.ext (Subtype.ext ?_) rfl))
    simp [leftTime, tentTime, abs_of_nonpos (show 2 * ((y 0 : I) : ℝ) - 1 ≤ 0 by linarith),
      min_eq_right (show 2 * ((y 0 : I) : ℝ) ≤ 1 by linarith)]
  · refine (congrArg (fun f => Hom.app f (q + 1) _) hsecond).trans
      (congrArg (((smashFiniteSet E).obj (1 : ℕ)).structMap q) (Prod.ext (Subtype.ext ?_) rfl))
    have h₀ : (0 : ℝ) ≤ 2 * (y 0 : ℝ) - 1 := by linarith
    simp only [rightTime, tentTime, ContinuousMap.coe_mk, unitInterval.coe_symm_eq, Set.Icc.coe_one,
      Set.Icc.coe_zero, sub_self, zero_mul, zero_add, one_mul, sub_zero, abs_of_nonneg h₀,
      max_eq_right h₀]
    rw [Set.projIcc_of_mem, Set.projIcc_of_mem] <;> constructor <;> linarith [(y 0).2.2]

/-- A path of loops gives an edge of the infinite loop space. -/
def edgeOfPath {F : SequentialSpectrum.{0}} {q : ℕ} {a b : loopStage F q}
    (c : C(I, loopStage F q)) (h₀ : c 0 = a) (h₁ : c 1 = b) :
    SSet.Edge ((colimit.ι (loopSystem F) q).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a))
      ((colimit.ι (loopSystem F) q).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm b)) :=
  SSet.Edge.map (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm ⟨c, h₀, h₁⟩))
    (colimit.ι (loopSystem F) q)

end SphereGamma

open SphereGamma in
/-- **The Γ-space of an infinite loop space is grouplike.** -/
theorem isInvertibleObj_infiniteLoopGamma (E : SequentialSpectrum.{0})
    (x : ((constantTarget 1 (infiniteLoopGamma E)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (constantTarget 1 (infiniteLoopGamma E)) x := by
  let U := (smashFiniteSet E).obj (1 : ℕ)
  obtain ⟨q, x₀, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (colimit.isColimit (loopSystem U))) x
  obtain ⟨γ, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x₀
  let W := (smashFiniteSet E).obj (2 : ℕ)
  let p₀ := outBack E q (0, γ)
  let p : ((infiniteLoopGamma E).obj (2 : ℕ)).obj (op ⦋0⦌) :=
    (colimit.ι (loopSystem W) (q + 1)).app _ (TopCat.toSSetObj₀Equiv.symm p₀)
  have hmap (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      ((infiniteLoopGamma E).map f).app _ p = (colimit.ι (loopSystem U) (q + 1)).app _
        (TopCat.toSSetObj₀Equiv.symm (loopMap ((smashFiniteSet E).map f) (q + 1) (q + 1) p₀)) :=
    ConcreteCategory.congr_hom (congrArg (fun g : (loopSystem W).obj (q + 1) ⟶ infiniteLoop.obj U =>
      g.app (op ⦋0⦌)) (ι_colimMap (loopSystemMap ((smashFiniteSet E).map f)) (q + 1))) _
  refine ⟨((infiniteLoopGamma E).map (SegalGamma.segalMorphism 2 1)).app _ p, p,
    (colimit.ι (loopSystem ((smashFiniteSet E).obj (0 : ℕ))) (q + 1)).app _
      (TopCat.toSSetObj₀Equiv.symm GenLoop.const),
    isEquivalentObj_of_nonempty_edge _ ?_, isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩,
    isEquivalentObj_of_nonempty_edge _ ?_⟩
  · have hsucc : (colimit.ι (loopSystem U) q).app _ (TopCat.toSSetObj₀Equiv.symm γ) =
        (colimit.ι (loopSystem U) (q + 1)).app _
          (TopCat.toSSetObj₀Equiv.symm (loopStageSucc U q γ)) := by
      rw [← colimit.w (loopSystem U) (homOfLE q.le_succ), loopSystem_map_succ]
      rfl
    have c := edgeOfPath (F := U) (q := q + 1)
      (a := reparamLoop U leftTime leftTime_start leftTime_end q q (1, γ))
      (b := loopStageSucc U q γ)
      ((reparamLoop U leftTime leftTime_start leftTime_end q q).comp
        ((⟨σ, by fun_prop⟩ : C(I, I)).prodMk (ContinuousMap.const _ γ)))
      (by simp) (by
        refine (reparamLoop_eq_suspendLoop leftTime leftTime_start leftTime_end ?_ γ)
        simpa using leftTime_zero)
    rw [← loopMap_fst_outBack E q γ, ← hmap, ← hsucc] at c
    exact ⟨c⟩
  · let Φ : C((I × I) × U.space q, U.space (q + 1)) :=
      (U.structMap q).comp (tentTime.prodMap (ContinuousMap.id _))
    let c₀ : C(I, loopStage U (q + 1)) :=
      (suspendWith U U Φ (fun s v => by simp [Φ, tentTime, U.structMap_zero])
        (fun s v => by norm_num [Φ, tentTime, U.structMap_zero])
        (fun s t => by simp [Φ, U.structMap_base])).comp
        ((ContinuousMap.id I).prodMk (ContinuousMap.const _ γ))
    have c := edgeOfPath (F := U) (q := q + 1)
      (a := loopMap ((smashFiniteSet E).map TensorCat.foldMorphism) (q + 1) (q + 1) p₀)
      (b := GenLoop.const) c₀
      (GenLoop.ext _ _ fun y => (loopMap_fold_outBack E q γ y).symm)
      (GenLoop.ext _ _ fun y => by simp [c₀, Φ, tentTime, U.structMap_zero])
    rw [← hmap] at c
    refine ⟨c.ofEq rfl ?_⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg
      (fun g : (loopSystem ((smashFiniteSet E).obj (0 : ℕ))).obj (q + 1) ⟶ infiniteLoop.obj U =>
        g.app (op ⦋0⦌))
      (ι_colimMap (loopSystemMap ((smashFiniteSet E).map TensorCat.unitMorphism)) (q + 1))) _).symm
    exact congrArg (fun v => (colimit.ι (loopSystem U) (q + 1)).app _
      (TopCat.toSSetObj₀Equiv.symm v))
      (show GenLoop.const = loopMap ((smashFiniteSet E).map TensorCat.unitMorphism) (q + 1) (q + 1)
          GenLoop.const from GenLoop.ext _ _ fun y =>
        (((smashFiniteSet E).map TensorCat.unitMorphism).app_base _).symm)

end CobordismProgram
