import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Families of loops and the infinite loop space

A continuous family of loops at a stage, over the realization of a simplicial set, gives a map of
the simplicial set into the infinite loop space. Over a finite simplicial set every map is such
a family, and two families give one map exactly when they agree at a later stage.

## Main definitions

* `CobordismProgram.loopClass E k`: the class of a family of loops at a stage.
* `CobordismProgram.familyMap`: the map of a family of loops.

## Main results

* `CobordismProgram.exists_familyMap_eq`, `CobordismProgram.eventually_familyMap_eq`.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open SphereGamma (exists_stage exists_stage_eq)

variable {E E' : SequentialSpectrum.{0}} (f : E ⟶ E')

/-- The class in the infinite loop space of a family of loops at a stage. -/
def loopClass (E : SequentialSpectrum.{0}) (k : ℕ) :
    TopCat.toSSet.obj (loopStage E k) ⟶ infiniteLoop.obj E :=
  colimit.ι (loopSystem E) k

/-- Suspending does not change the class. -/
theorem loopClass_succ (E : SequentialSpectrum.{0}) (k : ℕ) :
    TopCat.toSSet.map (loopStageSucc E k) ≫ loopClass E (k + 1) = loopClass E k :=
  (congrArg (· ≫ colimit.ι (loopSystem E) (k + 1))
    (Functor.ofSequence_map_homOfLE_succ
      (fun q => TopCat.toSSet.map (loopStageSucc E q)) k).symm).trans
    (colimit.w (loopSystem E) (homOfLE k.le_succ))

/-- Classes are natural in the spectrum. -/
theorem loopClass_map (k : ℕ) :
    loopClass E k ≫ infiniteLoop.map f = TopCat.toSSet.map (loopStageMap f k) ≫ loopClass E' k :=
  ι_colimMap (loopSystemMap f) k

/-- Classes of later stages. -/
theorem comp_map_loopClass {E : SequentialSpectrum.{0}} {K : SSet.{0}} {p n : ℕ} (h : p ≤ n)
    (u : K ⟶ (loopSystem E).obj p) :
    (show K ⟶ TopCat.toSSet.obj (loopStage E n) from u ≫ (loopSystem E).map (homOfLE h)) ≫
      loopClass E n = u ≫ colimit.ι (loopSystem E) p :=
  (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (colimit.w (loopSystem E) (homOfLE h)))

/-- The map of a stage of loops to a later one, by iterated suspension. -/
def loopStageTrans (E : SequentialSpectrum.{0}) {p n : ℕ} (h : p ≤ n) :
    loopStage E p ⟶ loopStage E n :=
  (Functor.ofSequence fun q => loopStageSucc E q).map (homOfLE h)

/-- The maps to later stages compose. -/
theorem loopStageTrans_trans (E : SequentialSpectrum.{0}) {p n r : ℕ} (h : p ≤ n) (h' : n ≤ r) :
    loopStageTrans E h ≫ loopStageTrans E h' = loopStageTrans E (h.trans h') :=
  ((Functor.ofSequence fun q => loopStageSucc E q).map_comp (homOfLE h) (homOfLE h')).symm

/-- The map of a stage to itself is the identity. -/
theorem loopStageTrans_refl (E : SequentialSpectrum.{0}) (p : ℕ) :
    loopStageTrans E (le_refl p) = 𝟙 _ :=
  (congrArg (Functor.ofSequence fun q => loopStageSucc E q).map
    (Subsingleton.elim (homOfLE (le_refl p)) (𝟙 p))).trans (CategoryTheory.Functor.map_id _ p)

/-- The map to the next stage is the suspension. -/
theorem loopStageTrans_succ (E : SequentialSpectrum.{0}) (p : ℕ) :
    loopStageTrans E p.le_succ = loopStageSucc E p :=
  Functor.ofSequence_map_homOfLE_succ _ p

/-- The maps to later stages are natural in the spectrum. -/
theorem loopStageMap_trans {p n : ℕ} (h : p ≤ n) :
    loopStageMap f p ≫ loopStageTrans E' h = loopStageTrans E h ≫ loopStageMap f n := by
  induction n, h using Nat.le_induction with
  | base => rw [loopStageTrans_refl, loopStageTrans_refl, Category.comp_id, Category.id_comp]
  | succ n h ih =>
    rw [← loopStageTrans_trans E' h n.le_succ, ← loopStageTrans_trans E h n.le_succ,
      reassoc_of% ih, Category.assoc, loopStageTrans_succ, loopStageTrans_succ, loopStageMap_succ]

/-- The transitions of the system of singular sets are those of the spaces. -/
theorem loopSystem_map_eq (E : SequentialSpectrum.{0}) {p n : ℕ} (h : p ≤ n) :
    (loopSystem E).map (homOfLE h) = TopCat.toSSet.map (loopStageTrans E h) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl p) = 𝟙 p from Subsingleton.elim _ _, loopStageTrans_refl]
    exact ((loopSystem E).map_id p).trans (TopCat.toSSet.map_id _).symm
  | succ n h ih =>
    rw [show homOfLE (h.trans n.le_succ) = homOfLE h ≫ homOfLE n.le_succ from
      Subsingleton.elim _ _, Functor.map_comp, ih, SphereGamma.loopSystem_map_succ,
      ← loopStageTrans_trans E h n.le_succ, loopStageTrans_succ]
    exact (TopCat.toSSet.map_comp _ _).symm

variable {K L : SSet.{0}} {p q : ℕ}

/-- The map into the infinite loop space of a family of loops at a stage. -/
def familyMap (a : SSet.toTop.obj K ⟶ loopStage E p) : K ⟶ infiniteLoop.obj E :=
  sSetTopAdj.homEquiv K _ a ≫ loopClass E p

/-- The map of a family restricted along a simplicial map. -/
theorem comp_familyMap (g : L ⟶ K) (a : SSet.toTop.obj K ⟶ loopStage E p) :
    g ≫ familyMap a = familyMap (SSet.toTop.map g ≫ a) := by
  rw [familyMap, familyMap, Adjunction.homEquiv_naturality_left, Category.assoc]

/-- The map of a family followed by the map of a map of spectra. -/
theorem familyMap_map (a : SSet.toTop.obj K ⟶ loopStage E p) :
    familyMap a ≫ infiniteLoop.map f = familyMap (a ≫ loopStageMap f p) := by
  rw [familyMap, familyMap, Category.assoc, loopClass_map,
    Adjunction.homEquiv_naturality_right, Category.assoc]

/-- A family suspended has the same map. -/
theorem familyMap_succ (a : SSet.toTop.obj K ⟶ loopStage E p) :
    familyMap (a ≫ loopStageSucc E p) = familyMap a := by
  rw [familyMap, familyMap, Adjunction.homEquiv_naturality_right, Category.assoc, loopClass_succ]

/-- A family at a later stage has the same map. -/
theorem familyMap_map_homOfLE (a : SSet.toTop.obj K ⟶ loopStage E p) (h : p ≤ q) :
    familyMap (a ≫ loopStageTrans E h) = familyMap a := by
  rw [familyMap, familyMap, Adjunction.homEquiv_naturality_right, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← loopSystem_map_eq E h]
  exact colimit.w (loopSystem E) (homOfLE h)

/-- Over a finite simplicial set every map is the map of a family. -/
theorem exists_familyMap_eq [K.Finite] (x : K ⟶ infiniteLoop.obj E) :
    ∃ (n : ℕ) (a : SSet.toTop.obj K ⟶ loopStage E n), familyMap a = x := by
  obtain ⟨n, y, hy⟩ := exists_stage (colimit.isColimit (loopSystem E)) x
  exact ⟨n, (sSetTopAdj.homEquiv K _).symm y,
    (congrArg (· ≫ loopClass E n) ((sSetTopAdj.homEquiv K _).apply_symm_apply y)).trans hy⟩

/-- Over a finite simplicial set two families with one map agree at all late stages. -/
theorem eventually_familyMap_eq [K.Finite] (a : SSet.toTop.obj K ⟶ loopStage E p)
    (b : SSet.toTop.obj K ⟶ loopStage E q) (h : familyMap a = familyMap b) :
    ∀ᶠ n in Filter.atTop, ∀ (hp : p ≤ n) (hq : q ≤ n),
      a ≫ loopStageTrans E hp = b ≫ loopStageTrans E hq := by
  have hc := colimit.isColimit (loopSystem E)
  let r := max p q
  let a' := a ≫ loopStageTrans E (le_max_left p q)
  let b' := b ≫ loopStageTrans E (le_max_right p q)
  obtain ⟨m, hm, e⟩ := exists_stage_eq hc (sSetTopAdj.homEquiv K _ a') (sSetTopAdj.homEquiv K _ b')
    ((familyMap_map_homOfLE a _).trans (h.trans (familyMap_map_homOfLE b _).symm))
  rw [loopSystem_map_eq] at e
  have e' : a' ≫ loopStageTrans E hm =
      b' ≫ loopStageTrans E hm := by
    apply (sSetTopAdj.homEquiv K _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    exact e
  refine Filter.eventually_atTop.2 ⟨m, fun n hn hp hq => ?_⟩
  rw [show loopStageTrans E hp = loopStageTrans E (le_max_left p q) ≫ loopStageTrans E hm ≫
      loopStageTrans E hn by rw [loopStageTrans_trans, loopStageTrans_trans],
    show loopStageTrans E hq = loopStageTrans E (le_max_right p q) ≫ loopStageTrans E hm ≫
      loopStageTrans E hn by rw [loopStageTrans_trans, loopStageTrans_trans]]
  simpa only [a', b', Category.assoc] using congrArg (· ≫ loopStageTrans E hn) e'

end CobordismProgram
