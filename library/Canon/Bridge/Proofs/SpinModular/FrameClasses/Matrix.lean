import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinGluing

/-!
# Classes on positive frames with values in an abelian group

A homomorphism on the first homology of the positive matrices that takes a value `c` of order at
most two on the full turn is the parity followed by the homomorphism `1 ↦ c` of `ℤ/2`.  So a
class on the frames over a set, with the value `c` on the turns, is that of the matrices plus a
class on the set, for every field of frames on the set.

## Main definitions

* `SpinModular.twoTorsionHom c hc`: the homomorphism `1 ↦ c` of `ℤ/2`.
* `SpinModular.HasTurnValue c u`: the class `u` takes the value `c` on the turns.

## Main results

* `SpinModular.apply_combineMap`
* `SpinModular.existsUnique_hasTurnValue_of_field`
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace SpinModular

open Canon Canon.PositiveFrames
open Canon.SpinBall (PosMatrix turnMatrix matrixParity rowPair pairMatrix matrixHomotopy)
open Canon.Skein.FrameParity (E3)

variable {G : Type*} [AddCommGroup G] {c : G}

/-- The homomorphism of `ℤ/2` that sends `1` to an element killed by two. -/
def twoTorsionHom (c : G) (hc : c + c = 0) : ZMod 2 →+ G :=
  ZMod.lift 2 ⟨zmultiplesHom G c, by simp [two_zsmul, hc]⟩

/-- The value at an integer of the homomorphism `1 ↦ c` of `ℤ/2`. -/
@[simp] theorem twoTorsionHom_intCast (hc : c + c = 0) (a : ℤ) :
    twoTorsionHom c hc (a : ZMod 2) = a • c := by
  simp [twoTorsionHom]

/-- The value at `1` of the homomorphism `1 ↦ c` of `ℤ/2`. -/
@[simp] theorem twoTorsionHom_one (hc : c + c = 0) : twoTorsionHom c hc 1 = c := by
  simpa using twoTorsionHom_intCast hc 1

/-- A class on the positive matrices with the value `c` on the full turn is the parity followed
by `1 ↦ c`. -/
theorem eq_comp_matrixParity {u : singularHomology 1 PosMatrix →+ G} (hc : c + c = 0)
    (hu : u (closedCurveClass turnMatrix) = c) :
    u = (twoTorsionHom c hc).comp matrixParity := by
  have hh : ∀ (v : singularHomology 1 PosMatrix →+ G) z,
      v z = v (singularHomologyMap 1 pairMatrix (singularHomologyMap 1 rowPair z)) := fun v z => by
    rw [← singularHomologyMap_comp,
      ← Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨matrixHomotopy⟩,
      singularHomologyMap_id]
  refine AddMonoidHom.ext fun z => ?_
  rw [AddMonoidHom.comp_apply, hh u z, matrixParity, AddMonoidHom.comp_apply]
  set x := singularHomologyMap 1 rowPair z
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (SpinBall.parity x) with h | h
  · rw [h, SpinBall.parity_injective (h.trans (map_zero SpinBall.parity).symm), map_zero,
      map_zero, map_zero]
  · have hx : x = singularHomologyMap 1 rowPair (closedCurveClass turnMatrix) :=
      SpinBall.parity_injective (h.trans SpinBall.matrixParity_turnMatrix.symm)
    rw [h, hx, ← hh u, hu, twoTorsionHom_one]

/-- A class with the value `c` on the turns has, on a product of a space with the positive
matrices, the parity of the matrices followed by `1 ↦ c`, plus its value on the space. -/
theorem apply_prodMk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (hc : c + c = 0)
    (u : singularHomology 1 Y →+ G) (F : C(X × PosMatrix, Y))
    (hu : ∀ x, u (closedCurveClass (F.comp ((ContinuousMap.const Circle x).prodMk turnMatrix))) = c)
    (d : C(Circle, X)) (A : C(Circle, PosMatrix)) :
    u (closedCurveClass (F.comp (d.prodMk A))) =
      twoTorsionHom c hc (matrixParity (closedCurveClass A)) +
        u (closedCurveClass (F.comp (d.prodMk (ContinuousMap.const _ ⟨1, by simp⟩)))) := by
  rw [closedCurveClass_comp_prodMk, map_add, add_comm]
  congr 1
  · let J : C(PosMatrix, Y) := F.comp ((ContinuousMap.const _ (d 1)).prodMk (ContinuousMap.id _))
    have hJ := eq_comp_matrixParity (u := u.comp (singularHomologyMap 1 J)) hc (by
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
      exact hu (d 1))
    rw [← AddMonoidHom.comp_apply (twoTorsionHom c hc), ← hJ, AddMonoidHom.comp_apply,
      singularHomologyMap_closedCurveClass]
    rfl
  · obtain ⟨p⟩ := PathConnectedSpace.joined (A 1) (⟨1, by simp⟩ : PosMatrix)
    refine congrArg u (closedCurveClass_eq_of_homotopic ?_)
    exact (ContinuousMap.Homotopic.refl F).comp ((ContinuousMap.Homotopic.refl d).prodMk
      ⟨⟨⟨fun y => p y.1, by fun_prop⟩, fun _ => p.source, fun _ => p.target⟩⟩)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {W : Set M}

/-- A class on a set of positive frames takes the value `c` on every full turn in a plane that
lies in the set. -/
def HasTurnValue (c : G) {S : Set (PositiveFrames o 3)} (u : singularHomology 1 S →+ G) : Prop :=
  ∀ γ : C(Circle, S),
    IsPlaneTurn ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, PositiveFrames o 3)).comp γ) →
      u (closedCurveClass γ) = c

/-- The restriction of a class with the value `c` on turns has the value `c` on turns. -/
theorem HasTurnValue.restrictHom {S T : Set (PositiveFrames o 3)}
    {u : singularHomology 1 T →+ G} (hu : HasTurnValue c u) (h : S ⊆ T) :
    HasTurnValue c (Canon.restrictHom h u) := fun γ hγ => by
  rw [restrictHom_closedCurveClass]
  exact hu _ hγ

/-- A class on all positive frames with the value `c` on turns, on the frames over a set. -/
theorem hasTurnValue_comp_subtypeInclusion {s : singularHomology 1 (PositiveFrames o 3) →+ G}
    (hs : ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    (S : Set (PositiveFrames o 3)) :
    HasTurnValue c (s.comp (singularHomologyMap 1 (subtypeInclusion S))) := fun γ hγ => by
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  exact hs _ hγ

/-- Along a field of frames, a class on all frames with the value `c` on turns is the parity of
the matrices followed by `1 ↦ c`, plus the class of the field. -/
theorem apply_combineMap {X : Type} [TopologicalSpace X] (hc : c + c = 0)
    {s : singularHomology 1 (PositiveFrames o 3) →+ G}
    (hs : ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    (e : C(X, PositiveFrames o 3)) (d : C(Circle, X)) (A : C(Circle, PosMatrix)) :
    s (closedCurveClass (combineMap A (e.comp d))) =
      twoTorsionHom c hc (matrixParity (closedCurveClass A)) +
        s (closedCurveClass (e.comp d)) := by
  let F : C(X × PosMatrix, PositiveFrames o 3) :=
    ⟨fun p => combine p.2 (e p.1), continuous_combine continuous_snd
      (e.continuous.comp continuous_fst)⟩
  refine (apply_prodMk hc s F (fun x => ?_) d A).trans ?_
  · exact hs _ (isPlaneTurn_combine_turnMatrix (e x))
  · congr 3
    exact ContinuousMap.ext fun z => combine_one (e (d z))

/-- A class with the value `c` on turns is known from the curves of a field. -/
theorem HasTurnValue.apply_closedCurveClass (hc : c + c = 0)
    {u : singularHomology 1 ↥(framesOver o W) →+ G} (hu : HasTurnValue c u)
    (e : C(W, PositiveFrames o 3)) (he : ∀ x, PositiveFrames.foot o 3 (e x) = x)
    (γ : C(Circle, ↥(framesOver o W))) (d : C(Circle, W)) (A : C(Circle, PosMatrix))
    (hγ : ∀ z, (γ z).1 = combine (A z) (e (d z))) :
    u (closedCurveClass γ) = twoTorsionHom c hc (matrixParity (closedCurveClass A)) +
      u (closedCurveClass ((fieldLift e he).comp d)) := by
  have hp : ∀ p : ↥W × PosMatrix, combine p.2 (e p.1) ∈ framesOver o W := fun p =>
    Set.mem_preimage.2
      (Set.mem_of_eq_of_mem ((foot_combine p.2 (e p.1)).trans (he p.1)) p.1.2)
  let F : C(↥W × PosMatrix, ↥(framesOver o W)) :=
    ⟨fun p => ⟨combine p.2 (e p.1), hp p⟩,
      (continuous_combine continuous_snd (e.continuous.comp continuous_fst)).subtype_mk hp⟩
  rw [show γ = F.comp (d.prodMk A) from ContinuousMap.ext fun z => Subtype.ext (hγ z)]
  refine (apply_prodMk hc u F (fun x => hu _ (isPlaneTurn_combine_turnMatrix (e x))) d A).trans ?_
  congr 3
  exact ContinuousMap.ext fun z => Subtype.ext (combine_one (e (d z)))

/-- Classes with the value `c` on turns that agree on a field are equal. -/
theorem HasTurnValue.ext_of_field (hc : c + c = 0)
    {u v : singularHomology 1 ↥(framesOver o W) →+ G}
    (hu : HasTurnValue c u) (hv : HasTurnValue c v) (e : C(W, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x)
    (h : ∀ d : C(Circle, W), u (closedCurveClass ((fieldLift e he).comp d)) =
      v (closedCurveClass ((fieldLift e he).comp d))) : u = v := by
  refine addMonoidHom_ext_closedCurveClass fun γ => ?_
  let d : C(Circle, W) :=
    ⟨fun z => ⟨PositiveFrames.foot o 3 (γ z).1, (γ z).2⟩,
      ((PositiveFrames.foot o 3).continuous.comp
        (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  have hf : ∀ z, PositiveFrames.foot o 3 (e (d z)) = PositiveFrames.foot o 3 (γ z).1 := fun z =>
    he (d z)
  let A := ratioMap (e.comp d)
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(framesOver o W), PositiveFrames o 3)).comp γ) hf
  have hγ : ∀ z, (γ z).1 = combine (A z) (e (d z)) := fun z => (combine_ratio _ _ (hf z)).symm
  rw [hu.apply_closedCurveClass hc e he γ d A hγ, hv.apply_closedCurveClass hc e he γ d A hγ, h]

/-- Over a set with a field, every class of the set gives exactly one class on its frames with the
value `c` on turns. -/
theorem existsUnique_hasTurnValue_of_field (hc : c + c = 0) (e : C(W, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) (α : singularHomology 1 W →+ G) :
    ∃! u : singularHomology 1 ↥(framesOver o W) →+ G, HasTurnValue c u ∧
      ∀ d : C(Circle, W), u (closedCurveClass ((fieldLift e he).comp d)) =
        α (closedCurveClass d) := by
  let f : C(↥(framesOver o W), W) :=
    ⟨fun p => ⟨PositiveFrames.foot o 3 p.1, p.2⟩,
      ((PositiveFrames.foot o 3).continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the class modulo two of the matrices, of which a multiple of `c` is taken
  obtain ⟨u₂, ⟨hu₂, hu₂e⟩, -⟩ := existsUnique_turnOdd_of_field e he 0
  let u := (twoTorsionHom c hc).comp u₂ + α.comp (singularHomologyMap 1 f)
  have hval : ∀ γ, u (closedCurveClass γ) = twoTorsionHom c hc (u₂ (closedCurveClass γ)) +
      α (closedCurveClass (f.comp γ)) := fun γ => by
    simp [u, singularHomologyMap_closedCurveClass]
  have hu : HasTurnValue c u := fun γ hγ => by
    obtain ⟨p, hp⟩ := hγ.foot_const
    have hfc : f.comp γ = ContinuousMap.const _ (f (γ 1)) := ContinuousMap.ext fun z =>
      Subtype.ext ((DFunLike.congr_fun hp z).trans (DFunLike.congr_fun hp 1).symm)
    rw [hval, hfc, closedCurveClass_const, map_zero, add_zero, hu₂ γ hγ, twoTorsionHom_one]
  have hd : ∀ d : C(Circle, W), u (closedCurveClass ((fieldLift e he).comp d)) =
      α (closedCurveClass d) := fun d => by
    rw [hval, hu₂e, AddMonoidHom.zero_apply, map_zero, zero_add,
      show f.comp ((fieldLift e he).comp d) = d from ContinuousMap.ext fun z => Subtype.ext (he _)]
  exact ⟨u, ⟨hu, hd⟩, fun v hv => hv.1.ext_of_field hc hu e he
    fun d => (hv.2 d).trans (hd d).symm⟩

end SpinModular

end
