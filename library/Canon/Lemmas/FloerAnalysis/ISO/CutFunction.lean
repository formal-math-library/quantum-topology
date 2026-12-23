/-
Cut functions of closed curves, and the change of a circle-valued map along a path.
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Cut functions and crossing numbers

A cut function of a two-sided closed subset `C` of a space `X` is a real function `c`, continuous
off `C`, which near every point of `C` is a continuous function on one side and the same function
less one on the other side.  Its class modulo integers is then a continuous map to the circle,
the collapse of a collar of `C`, and the number of times a path crosses `C`, with sign, is the
change of this circle map along the path less the change of `c`.

## Main results

* `FloerAnalysis.Isotopy.IsCutFunction.circleMap`: the collapse map.
* `FloerAnalysis.Isotopy.change`: the change of a circle map along a path, with
  `change_eq_sub` to compute it from any lift and `change_eq_of_homotopic`.
* `FloerAnalysis.Isotopy.crossing`: the crossing number of a path with a cut.
-/

open Set Filter Topology unitInterval

namespace FloerAnalysis.Isotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The real function `c` is a cut function of the closed set `C`: it is continuous off `C`, and
every point of `C` has arbitrarily small neighbourhoods `U` with two connected open sides `Up`,
`Um` of `C` on which `c` differs from one continuous function `g` by one and by zero; on `C`
itself `c` agrees with `g`. -/
structure IsCutFunction (C : Set X) (c : X → ℝ) : Prop where
  isClosed : IsClosed C
  continuousOn : ContinuousOn c Cᶜ
  sides : ∀ p ∈ C, ∀ N ∈ 𝓝 p, ∃ (U Up Um : Set X) (g : X → ℝ),
    IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ IsOpen Up ∧ IsOpen Um ∧ IsPreconnected Up ∧ IsPreconnected Um ∧
      Disjoint Up Um ∧ Up ∪ Um = U \ C ∧ p ∈ closure Up ∧ p ∈ closure Um ∧ ContinuousOn g U ∧
      (∀ x ∈ Up, g x = c x + 1) ∧ ∀ x ∈ U \ Up, g x = c x

namespace IsCutFunction

variable {C : Set X} {c : X → ℝ}

/-- The class of a cut function modulo integers is continuous. -/
theorem continuous_coe (h : IsCutFunction C c) :
    Continuous fun x => (c x : AddCircle (1 : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ C
  · obtain ⟨U, Up, Um, g, hU, hpU, -, -, -, -, -, -, -, -, -, hg, hgp, hgm⟩ :=
      h.sides p hp univ univ_mem
    have hgc : ContinuousAt (fun x => (g x : AddCircle (1 : ℝ))) p :=
      ((AddCircle.continuous_mk' 1).continuousAt).comp (hg.continuousAt (hU.mem_nhds hpU))
    refine hgc.congr ?_
    filter_upwards [hU.mem_nhds hpU] with x hx
    by_cases hxp : x ∈ Up
    · rw [hgp x hxp, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · rw [hgm x ⟨hx, hxp⟩]
  · exact ((AddCircle.continuous_mk' 1).continuousAt).comp
      (h.continuousOn.continuousAt (h.isClosed.isOpen_compl.mem_nhds hp))

/-- The collapse map of a cut. -/
noncomputable def circleMap (h : IsCutFunction C c) : C(X, AddCircle (1 : ℝ)) :=
  ⟨fun x => (c x : AddCircle (1 : ℝ)), h.continuous_coe⟩

/-- The collapse map is the class of the cut function. -/
@[simp] theorem circleMap_apply (h : IsCutFunction C c) (x : X) :
    h.circleMap x = (c x : AddCircle (1 : ℝ)) := rfl

/-- A cut function is carried along by a homeomorphism. -/
theorem comp_homeomorph (h : IsCutFunction C c) (e : Y ≃ₜ X) :
    IsCutFunction (e ⁻¹' C) (c ∘ e) where
  isClosed := h.isClosed.preimage e.continuous
  continuousOn := h.continuousOn.comp e.continuous.continuousOn fun _ hx => hx
  sides p hp N hN := by
    have hN' : e.symm ⁻¹' N ∈ 𝓝 (e p) :=
      e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hN)
    obtain ⟨U, Up, Um, g, hU, hpU, hUN, hUp, hUm, hcp, hcm, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
      h.sides (e p) hp _ hN'
    refine ⟨e ⁻¹' U, e ⁻¹' Up, e ⁻¹' Um, g ∘ e, hU.preimage e.continuous, hpU, ?_,
      hUp.preimage e.continuous, hUm.preimage e.continuous, ?_, ?_, hd.preimage e, ?_, ?_, ?_,
      hg.comp e.continuous.continuousOn fun _ hx => hx, fun x hx => hgp _ hx,
      fun x hx => hgm _ hx⟩
    · intro x hx
      simpa using hUN hx
    · exact e.isPreconnected_preimage.2 hcp
    · exact e.isPreconnected_preimage.2 hcm
    · rw [← preimage_union, hun, preimage_sdiff]
    · rw [← e.preimage_closure]
      exact hclp
    · rw [← e.preimage_closure]
      exact hclm

/-- The complement of a cut is dense. -/
theorem dense_compl (h : IsCutFunction C c) : Dense Cᶜ := by
  intro p
  by_cases hp : p ∈ C
  · obtain ⟨U, Up, Um, g, -, -, -, -, -, -, -, -, hun, hclp, -⟩ := h.sides p hp univ univ_mem
    exact closure_mono (fun x hx => (hun.subset (Or.inl hx)).2) hclp
  · exact subset_closure hp

end IsCutFunction

/-! ### The change of a circle map along a path -/

/-- A real number in a given class modulo integers. -/
noncomputable def realPreimage (a : AddCircle (1 : ℝ)) : ℝ :=
  Function.surjInv QuotientAddGroup.mk_surjective a

/-- The chosen real number lies in the given class. -/
theorem coe_realPreimage (a : AddCircle (1 : ℝ)) : (realPreimage a : AddCircle (1 : ℝ)) = a :=
  Function.surjInv_eq QuotientAddGroup.mk_surjective a

/-- The change along the path `γ` of the circle map `f`, counted in turns: the end less the
start of a lift to the real line. -/
noncomputable def change (f : C(X, AddCircle (1 : ℝ))) {x y : X} (γ : Path x y) : ℝ :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath (f.comp γ.toContinuousMap)
      (realPreimage (f x)) (by simp [coe_realPreimage]) 1 -
    realPreimage (f x)

/-- Two lifts of one path in the circle differ by a constant. -/
theorem sub_eq_sub_of_coe_eq {h h' : C(I, ℝ)}
    (hh : ∀ t, (h t : AddCircle (1 : ℝ)) = (h' t : AddCircle (1 : ℝ))) :
    h 1 - h 0 = h' 1 - h' 0 := by
  have hi : ∀ t, ∃ k : ℤ, (k : ℝ) = h t - h' t := fun t => by
    have h0 : ((h t - h' t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hh t, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
    exact ⟨k, by simpa using hk⟩
  choose k hk using hi
  have hkc : Continuous k := by
    refine (Int.isClosedEmbedding_coe_real.isInducing).continuous_iff.2 ?_
    have : (fun t => ((k t : ℤ) : ℝ)) = fun t => h t - h' t := funext hk
    show Continuous fun t => ((k t : ℤ) : ℝ)
    rw [this]
    fun_prop
  have := PreconnectedSpace.constant inferInstance hkc (x := (1 : I)) (y := (0 : I))
  have h1 := hk 1
  have h0 := hk 0
  rw [this] at h1
  linarith

/-- The change is the end less the start of any lift. -/
theorem change_eq_sub (f : C(X, AddCircle (1 : ℝ))) {x y : X} (γ : Path x y) (h : C(I, ℝ))
    (hh : ∀ t, (h t : AddCircle (1 : ℝ)) = f (γ t)) : change f γ = h 1 - h 0 := by
  have hp : (f.comp γ.toContinuousMap) 0 = ((realPreimage (f x) : ℝ) :
      AddCircle (1 : ℝ)) := by
    simp [coe_realPreimage]
  have h0 := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero (f.comp γ.toContinuousMap) _ hp
  have hl := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts (f.comp γ.toContinuousMap) _ hp
  refine Eq.trans ?_ (sub_eq_sub_of_coe_eq fun t => (congrFun hl t).trans (hh t).symm)
  rw [h0]
  rfl

/-- Homotopic paths have the same change. -/
theorem change_eq_of_homotopic (f : C(X, AddCircle (1 : ℝ))) {x y : X} {γ γ' : Path x y}
    (hγ : γ.Homotopic γ') : change f γ = change f γ' := by
  have h : (f.comp γ.toContinuousMap).HomotopicRel (f.comp γ'.toContinuousMap) {0, 1} :=
    ContinuousMap.HomotopicRel.comp_continuousMap hγ f
  unfold change
  congr 1
  exact (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_apply_one_eq_of_homotopicRel h _ _ _

/-- The change along a path carried by a continuous map. -/
theorem change_map (f : C(Y, AddCircle (1 : ℝ))) (e : C(X, Y)) {x y : X} (γ : Path x y) :
    change f (γ.map e.continuous) = change (f.comp e) γ := rfl

/-! ### Crossing numbers -/

/-- The crossing number of the path `γ` with a cut: the change of the collapse map along `γ`
less the change of the cut function. -/
noncomputable def crossing {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {x y : X}
    (γ : Path x y) : ℝ :=
  change h.circleMap γ - (c y - c x)

/-- Homotopic paths cross a cut equally often. -/
theorem crossing_eq_of_homotopic {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {x y : X}
    {γ γ' : Path x y} (hγ : γ.Homotopic γ') : crossing h γ = crossing h γ' := by
  rw [crossing, crossing, change_eq_of_homotopic _ hγ]

/-- A path that misses the cut crosses it zero times. -/
theorem crossing_eq_zero {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {x y : X}
    (γ : Path x y) (hγ : ∀ t, γ t ∉ C) : crossing h γ = 0 := by
  have hc : Continuous fun t => c (γ t) :=
    h.continuousOn.comp_continuous γ.continuous hγ
  rw [crossing, change_eq_sub h.circleMap γ ⟨_, hc⟩ fun t => rfl]
  simp

/-- The crossing number with a cut carried by a homeomorphism is that of the carried path. -/
theorem crossing_comp_homeomorph {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) (e : Y ≃ₜ X)
    {x y : Y} (γ : Path x y) :
    crossing (h.comp_homeomorph e) γ = crossing h (γ.map e.continuous) := rfl

/-- The change along a concatenation is the sum of the changes. -/
theorem change_trans (f : C(X, AddCircle (1 : ℝ))) {x y z : X} (γ : Path x y) (γ' : Path y z) :
    change f (γ.trans γ') = change f γ + change f γ' := by
  have hp : f x = ((realPreimage (f x) : ℝ) : AddCircle (1 : ℝ)) :=
    (coe_realPreimage _).symm
  set cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h1 : (f.comp γ.toContinuousMap) 0 = ((realPreimage (f x) : ℝ) :
      AddCircle (1 : ℝ)) := by simpa using hp
  set e := cov.liftPath (f.comp γ.toContinuousMap) _ h1 with he
  have he1 : f y = ((e 1 : ℝ) : AddCircle (1 : ℝ)) := by
    have := congrFun (cov.liftPath_lifts (f.comp γ.toContinuousMap) _ h1) 1
    simpa [he] using this.symm
  have h2 : (f.comp γ'.toContinuousMap) 0 = ((e 1 : ℝ) : AddCircle (1 : ℝ)) := by simpa using he1
  set e' := cov.liftPath (f.comp γ'.toContinuousMap) _ h2 with he'
  let p : Path (e 0) (e 1) := ⟨e, rfl, rfl⟩
  let q : Path (e 1) (e' 1) := ⟨e', cov.liftPath_zero _ _ _, rfl⟩
  have hl : ∀ t, ((p.trans q) t : AddCircle (1 : ℝ)) = f ((γ.trans γ') t) := by
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact congrFun (cov.liftPath_lifts (f.comp γ.toContinuousMap) _ h1) _
    · exact congrFun (cov.liftPath_lifts (f.comp γ'.toContinuousMap) _ h2) _
  rw [change_eq_sub f (γ.trans γ') (p.trans q).toContinuousMap hl,
    change_eq_sub f γ e fun t => congrFun (cov.liftPath_lifts _ _ h1) t,
    change_eq_sub f γ' e' fun t => congrFun (cov.liftPath_lifts _ _ h2) t,
    cov.liftPath_zero (f.comp γ'.toContinuousMap) _ h2]
  simp only [Path.coe_toContinuousMap, Path.source, Path.target]
  ring

/-- Crossing numbers add along a concatenation. -/
theorem crossing_trans {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {x y z : X}
    (γ : Path x y) (γ' : Path y z) :
    crossing h (γ.trans γ') = crossing h γ + crossing h γ' := by
  rw [crossing, crossing, crossing, change_trans]
  ring

/-- A path inside one neighbourhood of the sides of a cut from the side `Um` to the side `Up`
crosses the cut once. -/
theorem crossing_eq_one {C : Set X} {c : X → ℝ} (h : IsCutFunction C c) {U Up : Set X}
    {g : X → ℝ} (hg : ContinuousOn g U) (hgp : ∀ x ∈ Up, g x = c x + 1)
    (hgm : ∀ x ∈ U \ Up, g x = c x) {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ U)
    (hx : x ∉ Up) (hy : y ∈ Up) : crossing h γ = 1 := by
  have hc : Continuous fun t => g (γ t) := hg.comp_continuous γ.continuous hγ
  rw [crossing, change_eq_sub h.circleMap γ ⟨_, hc⟩ fun t => ?_]
  · have hxU : x ∈ U := by simpa using hγ 0
    simp [hgp y hy, hgm x ⟨hxU, hx⟩]
  · show (g (γ t) : AddCircle (1 : ℝ)) = (c (γ t) : AddCircle (1 : ℝ))
    by_cases ht : γ t ∈ Up
    · rw [hgp _ ht, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · rw [hgm _ ⟨hγ t, ht⟩]

end FloerAnalysis.Isotopy
