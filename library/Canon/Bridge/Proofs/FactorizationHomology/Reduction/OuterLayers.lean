/-
A surface and planes in layers along a collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLifts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadLayers

/-!
# Layers along a collar

A surface and planes are placed along a collar by increasing maps, each with values below those
of the next.  These sequences of maps are convex, so two isotopies through such morphisms with
the same ends in the maps are homotopic.

* `FactorizationHomology.Bridge.CollarLayers`: the sequences of maps, with their topology.
* `IsLayered`: a path of values at layers with given ends; `IsLayered.trans`,
  `IsLayered.homotopic`.
* `pairLayers`, `tripleLayers`, `quadLayers`: the morphisms.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- Increasing maps, each below the next, the first fixing the nonpositive numbers. -/
structure CollarLayers (n : ℕ) where
  /-- The maps. -/
  map : Fin (n + 1) → IncreasingMap
  fixes : (map 0).FixesNonpos
  lt : ∀ i j, i < j → ∀ x y, map i x < map j y

namespace CollarLayers

variable {n : ℕ}

@[ext] theorem ext {P Q : CollarLayers n} (h : ∀ i, P.map i = Q.map i) : P = Q := by
  obtain ⟨p, _, _⟩ := P
  obtain ⟨q, _, _⟩ := Q
  obtain rfl : p = q := funext h
  rfl

instance : TopologicalSpace (CollarLayers n) :=
  .induced (fun P i => (⟨P.map i, (P.map i).contDiff.continuous⟩ : C(ℝ, ℝ))) inferInstance

theorem continuous_eval (i : Fin (n + 1)) :
    Continuous fun q : CollarLayers n × ℝ => q.1.map i q.2 :=
  have hi : Continuous fun P : CollarLayers n =>
      (⟨P.map i, (P.map i).contDiff.continuous⟩ : C(ℝ, ℝ)) :=
    (continuous_apply i).comp (continuous_induced_dom
      (f := fun (P : CollarLayers n) i => (⟨P.map i, (P.map i).contDiff.continuous⟩ : C(ℝ, ℝ))))
  show Continuous ((fun fx : C(ℝ, ℝ) × ℝ => fx.1 fx.2) ∘ fun q : CollarLayers n × ℝ =>
      ((⟨q.1.map i, (q.1.map i).contDiff.continuous⟩ : C(ℝ, ℝ)), q.2)) from
    ContinuousEval.continuous_eval.comp ((hi.comp continuous_fst).prodMk continuous_snd)

theorem continuous_of_eval {T : Type*} [TopologicalSpace T] (P : T → CollarLayers n)
    (h : ∀ i, Continuous fun q : T × ℝ => (P q.1).map i q.2) : Continuous P :=
  continuous_induced_rng.2 <| continuous_pi fun i =>
    ContinuousMap.continuous_of_continuous_uncurry _ (h i)

/-- Layers between two sequences of layers. -/
def mix (s : I) (P Q : CollarLayers n) : CollarLayers n where
  map i := IncreasingMap.mix s (P.map i) (Q.map i)
  fixes := P.fixes.mix Q.fixes s
  lt i j h x y := (IncreasingMap.mix_lt (P.lt i j h x y) (Q.lt i j h x y)).trans_eq
    (IncreasingMap.mix_apply _ _ _ _).symm

theorem mix_self (s : I) (P : CollarLayers n) : mix s P P = P :=
  ext fun i => IncreasingMap.ext fun x => by
    rw [mix, IncreasingMap.mix_apply]
    ring

/-- The four layers from three comparisons. -/
def four (a b d e : IncreasingMap) (ha : a.FixesNonpos) (hab : ∀ x y, a x < b y)
    (hbd : ∀ x y, b x < d y) (hde : ∀ x y, d x < e y) : CollarLayers 3 where
  map := ![a, b, d, e]
  fixes := ha
  lt i j h x y := by
    rcases fin_four_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    exacts [hab x y, (hab x 0).trans (hbd 0 y), ((hab x 0).trans (hbd 0 0)).trans (hde 0 y),
      hbd x y, (hbd x 0).trans (hde 0 y), hde x y]

/-- The three layers from two comparisons. -/
def three (a b d : IncreasingMap) (ha : a.FixesNonpos) (hab : ∀ x y, a x < b y)
    (hbd : ∀ x y, b x < d y) : CollarLayers 2 where
  map := ![a, b, d]
  fixes := ha
  lt i j h x y := by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab x y, (hab x 0).trans (hbd 0 y), hbd x y]

/-- The two layers from one comparison. -/
def two (a b : IncreasingMap) (ha : a.FixesNonpos) (hab : ∀ x y, a x < b y) :
    CollarLayers 1 where
  map := ![a, b]
  fixes := ha
  lt i j h x y := by
    obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
    exact hab x y

end CollarLayers

section Layered

variable {n : ℕ} {X : Type*} [TopologicalSpace X] (F : CollarLayers n → X)

/-- A path of values at layers which move between two given sequences of layers. -/
def IsLayered {x y : X} (γ : Path x y) (a b : CollarLayers n) : Prop :=
  ∃ P : Path a b, ∀ t, γ t = F (P t)

variable {F} {x y z : X} {a b c : CollarLayers n}

theorem isLayered_of_eval {γ : Path x y} (P : I → CollarLayers n)
    (hP : ∀ i, Continuous fun q : I × ℝ => (P q.1).map i q.2) (h₀ : P 0 = a) (h₁ : P 1 = b)
    (h : ∀ t, γ t = F (P t)) : IsLayered F γ a b :=
  ⟨⟨⟨P, CollarLayers.continuous_of_eval P hP⟩, h₀, h₁⟩, h⟩

theorem IsLayered.trans {γ : Path x y} {γ' : Path y z} (h : IsLayered F γ a b)
    (h' : IsLayered F γ' b c) : IsLayered F (γ.trans γ') a c := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  refine ⟨P.trans Q, fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

theorem IsLayered.cast {γ : Path x y} (h : IsLayered F γ a b) {x' y' : X} (hx : x' = x)
    (hy : y' = y) : IsLayered F (γ.cast hx hy) a b :=
  h

/-- Two paths through layers with the same ends in the layers are homotopic. -/
theorem IsLayered.homotopic (hF : Continuous F) {γ γ' : Path x y} (h : IsLayered F γ a b)
    (h' : IsLayered F γ' a b) : γ.Homotopic γ' := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  have hc : Continuous fun q : I × I => CollarLayers.mix q.1 (P q.2) (Q q.2) := by
    refine CollarLayers.continuous_of_eval _ fun i => ?_
    have hs : Continuous fun q : (I × I) × ℝ => ((q.1.1 : I) : ℝ) := by fun_prop
    have hp := (CollarLayers.continuous_eval i).comp
      ((P.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd : Continuous fun q : (I × I) × ℝ => q.2))
    have hq := (CollarLayers.continuous_eval i).comp
      ((Q.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd : Continuous fun q : (I × I) × ℝ => q.2))
    exact ((continuous_const.sub hs).mul hp).add (hs.mul hq)
  refine ⟨{ toFun := fun q => F (CollarLayers.mix q.1 (P q.2) (Q q.2))
            continuous_toFun := hF.comp hc
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · exact (congrArg F (CollarLayers.ext fun i => IncreasingMap.mix_zero _ _)).trans (hP t).symm
  · exact (congrArg F (CollarLayers.ext fun i => IncreasingMap.mix_one _ _)).trans (hQ t).symm
  · have e : P t = Q t := by
      rcases ht with rfl | rfl
      exacts [P.source.trans Q.source.symm, P.target.trans Q.target.symm]
    change F (CollarLayers.mix s (P t) (Q t)) = γ t
    rw [← e, CollarLayers.mix_self, hP]

end Layered

/-! ### The morphisms -/

variable {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)

/-- The surface pushed along the collar, without marks. -/
abbrev pushedSurface (a : IncreasingMap) (ha : a.FixesNonpos) : unmarked S ⟶ unmarked S :=
  unmarkedFunctor.map (Surface.push c hc a ha)

/-- A plane in a layer of the collar, without marks. -/
abbrev layerPlane (a : IncreasingMap) : unmarked (Surface.plane false) ⟶ unmarked S :=
  unmarkedFunctor.map (Surface.planeProd a IncreasingMap.id ≫ c)

theorem disjoint_pushedSurface {a b : IncreasingMap} (ha : a.FixesNonpos) (h : ∀ x y, a x < b y) :
    Disjoint (range (MarkedPointSurface.forget.map (pushedSurface c hc a ha)))
      (range (MarkedPointSurface.forget.map (layerPlane c b))) :=
  Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨x', hx'⟩ =>
    Surface.forget_map_push_ne c hc ha (fun x y => (h x y).ne) x x' (hx.trans hx'.symm)

theorem disjoint_layerPlane {a b : IncreasingMap} (h : ∀ x y, a x < b y) :
    Disjoint (range (MarkedPointSurface.forget.map (layerPlane c a)))
      (range (MarkedPointSurface.forget.map (layerPlane c b))) :=
  Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨x', hx'⟩ =>
    Surface.forget_map_planeProd_comp_ne c (fun x y => (h x y).ne) x x' (hx.trans hx'.symm)

/-- A surface and a plane in two layers. -/
def pairLayers (P : CollarLayers 1) :
    markedPair (unmarked S) (unmarked (Surface.plane.{u} false)) ⟶ markedOne (unmarked S) :=
  pairTo (pushedSurface c hc (P.map 0) P.fixes) (layerPlane c (P.map 1))
    (disjoint_pushedSurface c hc P.fixes (P.lt 0 1 (by decide)))
    fun _ hq => absurd hq (Finset.notMem_empty _)

/-- A surface and two planes in three layers. -/
def tripleLayers (P : CollarLayers 2) :
    markedTriple (unmarked S) (unmarked (Surface.plane.{u} false))
      (unmarked (Surface.plane.{u} false)) ⟶ markedOne (unmarked S) :=
  tripleTo (pushedSurface c hc (P.map 0) P.fixes) (layerPlane c (P.map 1))
    (layerPlane c (P.map 2))
    (disjoint_pushedSurface c hc P.fixes (P.lt 0 1 (by decide)))
    (disjoint_pushedSurface c hc P.fixes (P.lt 0 2 (by decide)))
    (disjoint_layerPlane c (P.lt 1 2 (by decide))) fun _ hq => absurd hq (Finset.notMem_empty _)

/-- A surface and three planes in four layers. -/
def quadLayers (P : CollarLayers 3) :
    markedQuad (unmarked S) (unmarked (Surface.plane.{u} false))
      (unmarked (Surface.plane.{u} false)) (unmarked (Surface.plane.{u} false)) ⟶
        markedOne (unmarked S) :=
  quadHom (Y := markedOne (unmarked S)) (fun _ => (0 : Fin 1))
    (pushedSurface c hc (P.map 0) P.fixes) (layerPlane c (P.map 1)) (layerPlane c (P.map 2))
    (layerPlane c (P.map 3))
    ⟨quadValue_disjoint_of (disjoint_pushedSurface c hc P.fixes (P.lt 0 1 (by decide))),
      quadValue_disjoint_of (disjoint_pushedSurface c hc P.fixes (P.lt 0 2 (by decide))),
      quadValue_disjoint_of (disjoint_pushedSurface c hc P.fixes (P.lt 0 3 (by decide))),
      quadValue_disjoint_of (disjoint_layerPlane c (P.lt 1 2 (by decide))),
      quadValue_disjoint_of (disjoint_layerPlane c (P.lt 1 3 (by decide))),
      quadValue_disjoint_of (disjoint_layerPlane c (P.lt 2 3 (by decide)))⟩
    fun _ _ hq => absurd hq (Finset.notMem_empty _)

theorem continuous_pushedSurface {n : ℕ} :
    Continuous fun P : CollarLayers n => pushedSurface c hc (P.map 0) P.fixes :=
  (continuous_unmarkedFunctor_map _ _).comp
    (Surface.continuous_push c hc _ _ (CollarLayers.continuous_eval 0))

theorem continuous_layerPlane {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun P : CollarLayers n => layerPlane c (P.map i) :=
  (continuous_unmarkedFunctor_map _ _).comp ((Surface.continuous_comp false _ _ _).comp
    ((Surface.continuous_planeProd _ _ (CollarLayers.continuous_eval i) continuous_snd).prodMk
      continuous_const))

theorem continuous_pairLayers : Continuous (pairLayers c hc) :=
  continuous_pairTo _ _ (continuous_pushedSurface c hc) (continuous_layerPlane c 1) _ _

theorem continuous_quadLayers : Continuous (quadLayers c hc) :=
  continuous_quadHom (Y := markedOne (unmarked S)) (fun _ => (0 : Fin 1)) _ _ _ _
    (continuous_pushedSurface c hc)
    (continuous_layerPlane c 1) (continuous_layerPlane c 2) (continuous_layerPlane c 3) _ _

end FactorizationHomology.Bridge

end
