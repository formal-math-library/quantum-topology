/-
The convex space of the maps of the first coordinate of pushed surfaces with discs.
-/
import Canon.Lemmas.FactorizationHomology.CollarPush
import Mathlib.Topology.CompactOpen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Data of pushes

* `PushData n`: an increasing map that fixes the nonpositive numbers and `n` more, each with
  values above those of all the previous ones; the conditions are convex.
* `PushData.segment`: the straight path; `PushData.homotopic`: paths with the same ends are
  homotopic.
* `pushHom₄`, `continuous_pushHomOne`, `continuous_pushHom₄`: the morphisms of families from a
  surface with one or three planes to the surface.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap

/-- Increasing maps with values in increasing order, the first fixing the nonpositive numbers. -/
structure PushData (n : ℕ) where
  /-- The map of the surface. -/
  base : IncreasingMap
  fixes : base.FixesNonpos
  /-- The maps of the planes. -/
  disc : Fin n → IncreasingMap
  base_lt : ∀ i x y, base x < disc i y
  disc_lt : ∀ i j, i < j → ∀ x y, disc i x < disc j y

namespace PushData

variable {n : ℕ}

/-- An increasing map as a continuous map. -/
def toMap (a : IncreasingMap) : C(ℝ, ℝ) :=
  ⟨a, a.contDiff.continuous⟩

instance : TopologicalSpace (PushData n) :=
  TopologicalSpace.induced (fun d => (toMap d.base, fun i => toMap (d.disc i))) inferInstance

theorem ext' {d d' : PushData n} (h : d.base = d'.base) (h' : d.disc = d'.disc) : d = d' := by
  cases d; cases d'; cases h; cases h'; rfl

variable {T : Type*} [TopologicalSpace T]

theorem continuous_base_apply {φ : T → PushData n} (h : Continuous φ) :
    Continuous fun q : T × ℝ => (φ q.1).base q.2 :=
  (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).comp
    (((continuous_fst.comp (continuous_induced_dom.comp h)).comp continuous_fst).prodMk
      continuous_snd)

theorem continuous_disc_apply {φ : T → PushData n} (h : Continuous φ) (i : Fin n) :
    Continuous fun q : T × ℝ => (φ q.1).disc i q.2 :=
  (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).comp
    ((((continuous_apply i).comp (continuous_snd.comp (continuous_induced_dom.comp h))).comp
      continuous_fst).prodMk continuous_snd)

theorem continuous_of_apply {φ : T → PushData n}
    (hb : Continuous fun q : T × ℝ => (φ q.1).base q.2)
    (hd : ∀ i, Continuous fun q : T × ℝ => (φ q.1).disc i q.2) : Continuous φ :=
  continuous_induced_rng.2 ((ContinuousMap.continuous_of_continuous_uncurry _ hb).prodMk
    (continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ (hd i)))

/-- The point of the segment. -/
def between (t : I) (d d' : PushData n) : PushData n where
  base := mix t d.base d'.base
  fixes := d.fixes.mix d'.fixes t
  disc i := mix t (d.disc i) (d'.disc i)
  base_lt i x y := by
    refine lt_of_lt_of_le (mix_lt (d.base_lt i x y) (d'.base_lt i x y)) (le_of_eq ?_)
    simp [mix_apply]
  disc_lt i j h x y := by
    refine lt_of_lt_of_le (mix_lt (d.disc_lt i j h x y) (d'.disc_lt i j h x y)) (le_of_eq ?_)
    simp [mix_apply]

theorem between_zero (d d' : PushData n) : between 0 d d' = d :=
  ext' (mix_zero _ _) (funext fun _ => mix_zero _ _)

theorem between_one (d d' : PushData n) : between 1 d d' = d' :=
  ext' (mix_one _ _) (funext fun _ => mix_one _ _)

theorem between_self (t : I) (d : PushData n) : between t d d = d := by
  refine ext' (IncreasingMap.ext fun x => ?_) (funext fun i => IncreasingMap.ext fun x => ?_)
  · change mix t d.base d.base x = _
    rw [mix_apply]
    ring
  · change mix t (d.disc i) (d.disc i) x = _
    rw [mix_apply]
    ring

theorem continuous_between {t : T → I} {φ ψ : T → PushData n} (ht : Continuous t)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous fun s => between (t s) (φ s) (ψ s) := by
  have h' : Continuous fun q : T × ℝ => (t q.1 : ℝ) :=
    continuous_subtype_val.comp (ht.comp continuous_fst)
  refine continuous_of_apply ?_ fun i => ?_
  · simp only [between, mix_apply]
    exact ((continuous_const.sub h').mul (continuous_base_apply hφ)).add
      (h'.mul (continuous_base_apply hψ))
  · simp only [between, mix_apply]
    exact ((continuous_const.sub h').mul (continuous_disc_apply hφ i)).add
      (h'.mul (continuous_disc_apply hψ i))

/-- The straight path. -/
def segment (d d' : PushData n) : Path d d' where
  toFun t := between t d d'
  continuous_toFun := continuous_between continuous_id continuous_const continuous_const
  source' := between_zero d d'
  target' := between_one d d'

/-- Paths with the same ends are homotopic. -/
theorem homotopic {d d' : PushData n} (p q : Path d d') : p.Homotopic q :=
  ⟨{  toFun := fun z => between z.1 (p z.2) (q z.2)
      continuous_toFun := continuous_between continuous_fst
        (p.continuous.comp continuous_snd) (q.continuous.comp continuous_snd)
      map_zero_left := fun s => between_zero _ _
      map_one_left := fun s => between_one _ _
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · change between t (p 0) (q 0) = p 0
          rw [p.source, q.source, between_self]
        · change between t (p 1) (q 1) = p 1
          rw [p.target, q.target, between_self] }⟩

end PushData

open Mfld2Op

variable {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)

/-- The family of a surface and three planes. -/
abbrev withThreeDisks (S : Surface.{u} false) :
    Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) :=
  ⟨4, ![S, Surface.plane.{u} false, Surface.plane.{u} false, Surface.plane.{u} false]⟩

/-- The components of the morphism of a push with three planes. -/
def pushComponent₄ (d : PushData 3) : ∀ i : Fin 4, (withThreeDisks S).2 i ⟶ S
  | 0 => Surface.push c hc d.base d.fixes
  | 1 => Surface.planeProd (d.disc 0) IncreasingMap.id ≫ c
  | 2 => Surface.planeProd (d.disc 1) IncreasingMap.id ≫ c
  | 3 => Surface.planeProd (d.disc 2) IncreasingMap.id ≫ c

theorem pushComponent₄_ne (d : PushData 3) (i i' : Fin 4) (hii' : i < i')
    (x : (Surface.forget false).obj ((withThreeDisks S).2 i))
    (x' : (Surface.forget false).obj ((withThreeDisks S).2 i')) :
    (⟨0, (Surface.forget false).map (pushComponent₄ c hc d i) x⟩ :
      Σ j, (Surface.forget false).obj ((single S).2 j)) ≠
        ⟨0, (Surface.forget false).map (pushComponent₄ c hc d i') x'⟩ := by
  have hb : ∀ j, ∀ a b, d.base a ≠ d.disc j b := fun j a b => (d.base_lt j a b).ne
  have hd : ∀ {j j' : Fin 3}, j < j' → ∀ a b, d.disc j a ≠ d.disc j' b :=
    fun h a b => (d.disc_lt _ _ h a b).ne
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd hii' (by decide)
    | exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc d.fixes (hb _) x x')
    | exact Fam.sigma_mk_ne
        (Surface.forget_map_planeProd_comp_ne c (hd (by decide)) x x')

/-- The morphism that pushes the surface and embeds three planes beyond it. -/
def pushHom₄ (d : PushData 3) : withThreeDisks S ⟶ single S :=
  Fam.Hom.ofIndexed (fun _ => 0) (pushComponent₄ c hc d)
    (fun _ => Surface.injective_forget_false_map _) (pushComponent₄_ne c hc d)

theorem continuous_pushHom₄ : Continuous (pushHom₄ c hc) := by
  refine Fam.Hom.continuous_ofIndexed (X := withThreeDisks S) (Y := single S) (fun _ => 0)
    (fun d : PushData 3 => pushComponent₄ c hc d) _ _ fun i => ?_
  fin_cases i
  · exact Surface.continuous_push c hc (fun d : PushData 3 => d.base) (fun d => d.fixes)
      (PushData.continuous_base_apply continuous_id)
  all_goals
    exact (Surface.continuous_comp false _ _ _).comp ((Surface.continuous_planeProd _ _
      (PushData.continuous_disc_apply continuous_id _) continuous_snd).prodMk continuous_const)

/-- The morphism of a push with one plane. -/
def pushHomOne (d : PushData 1) : withDisk S ⟶ single S :=
  pushHom₂ c hc d.base d.fixes (d.disc 0) (d.base_lt 0)

theorem continuous_pushHomOne : Continuous (pushHomOne c hc) := by
  unfold pushHomOne pushHom₂
  refine Fam.Hom.continuous_ofIndexed (X := withDisk S) (Y := single S) (fun _ => 0)
    (fun d : PushData 1 => pushComponent₂ c hc d.base d.fixes (d.disc 0)) _ _ fun i => ?_
  fin_cases i
  · exact Surface.continuous_push c hc (fun d : PushData 1 => d.base) (fun d => d.fixes)
      (PushData.continuous_base_apply continuous_id)
  · exact (Surface.continuous_comp false _ _ _).comp ((Surface.continuous_planeProd _ _
      (PushData.continuous_disc_apply continuous_id _) continuous_snd).prodMk continuous_const)

end FactorizationHomology.Bridge

end
