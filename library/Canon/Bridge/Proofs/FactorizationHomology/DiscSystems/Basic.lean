/-
Systems of spaces acted on by configurations of round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Composition

/-!
# Systems of families of discs

A system gives for every number `r` a space of families of `r` discs, on which the configurations
of smaller round discs act. The embedded discs of an oriented surface form one, and so do the
configurations inside a fixed number of discs.

## Main definitions

* `FactorizationHomology.Bridge.DiscSystem`: the systems.
* `DiscSystem.Map`: the maps commuting with configurations.
* `DiscSystem.disc`: the embedded discs of an oriented surface.
* `DiscSystem.conf`: the configurations inside `n` discs.
* `DiscSystem.orbitMap`: the configurations inside one family, as a map of systems.

## Main results

* `DiscSystem.assoc_zero` and the other ends of the standard motions.
-/

open Canon Set Topology DiscConfiguration
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe uY uZ uW uM

/-- Spaces of families of discs with an action of the configurations of smaller round discs. -/
structure DiscSystem : Type (uY + 1) where
  /-- The families of `r` discs. -/
  Y : ℕ → Type uY
  [topology : ∀ r, TopologicalSpace (Y r)]
  /-- The smaller discs inside a family of discs. -/
  pre : ∀ {s r : ℕ}, DiscConfiguration s r → C(Y r, Y s)
  pre_pre : ∀ {q s r : ℕ} (c : DiscConfiguration q s) (d : DiscConfiguration s r) (y : Y r),
    pre c (pre d y) = pre (compConfig c d) y
  pre_one : ∀ {r : ℕ} (y : Y r), pre (relabel 1) y = y
  continuous_pre : ∀ {s r : ℕ},
    Continuous fun p : DiscConfiguration s r × Y r => pre p.1 p.2

section Continuity

variable {q s r : ℕ}

theorem continuous_data :
    Continuous fun c : DiscConfiguration s r => (c.target, c.centre, c.scale) :=
  continuous_induced_dom

theorem continuous_target : Continuous fun c : DiscConfiguration s r => c.target :=
  continuous_fst.comp continuous_data

theorem continuous_centre : Continuous fun c : DiscConfiguration s r => c.centre :=
  (continuous_fst.comp continuous_snd).comp continuous_data

theorem continuous_scale : Continuous fun c : DiscConfiguration s r => c.scale :=
  (continuous_snd.comp continuous_snd).comp continuous_data

theorem continuous_evalAt {X : Type*} [TopologicalSpace X] :
    Continuous fun p : (Fin s → X) × Fin s => p.1 p.2 :=
  continuous_prod_of_discrete_right.2 fun i => continuous_apply i

theorem continuous_motion_config (m : DiscMotion s r) : Continuous m.config :=
  continuous_induced_rng.2 (((continuous_const (y := m.target)).congr fun t =>
    (m.target_eq t).symm).prodMk (m.continuous_centre.prodMk m.continuous_scale))

theorem continuous_toFun_uncurry :
    Continuous fun p : DiscConfiguration s r × (Fin s × PlaneDisc) => p.1.toFun p.2 :=
  have hi : Continuous fun p : DiscConfiguration s r × (Fin s × PlaneDisc) => p.2.1 :=
    continuous_fst.comp continuous_snd
  (continuous_evalAt.comp ((continuous_target.comp continuous_fst).prodMk hi)).prodMk
    (Continuous.subtype_mk ((continuous_evalAt.comp ((continuous_centre.comp
      continuous_fst).prodMk hi)).add ((continuous_evalAt.comp ((continuous_scale.comp
        continuous_fst).prodMk hi)).mul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)))) _)

theorem continuous_compConfig :
    Continuous fun p : DiscConfiguration q s × DiscConfiguration s r => compConfig p.1 p.2 := by
  have ht : ∀ i, Continuous fun p : DiscConfiguration q s × DiscConfiguration s r =>
      p.1.target i := fun i => ((continuous_apply i).comp continuous_target).comp continuous_fst
  have h2 {X : Type} [TopologicalSpace X] {f : DiscConfiguration s r → Fin s → X}
      (hf : Continuous f) (i : Fin q) :
      Continuous fun p : DiscConfiguration q s × DiscConfiguration s r =>
        f p.2 (p.1.target i) :=
    continuous_evalAt.comp ((hf.comp continuous_snd).prodMk (ht i))
  exact continuous_induced_rng.2 (.prodMk (continuous_pi fun i => h2 continuous_target i)
    (.prodMk
      (continuous_pi fun i => (h2 continuous_centre i).add ((h2 continuous_scale i).mul
        (((continuous_apply i).comp continuous_centre).comp continuous_fst)))
      (continuous_pi fun i => (h2 continuous_scale i).mul
        (((continuous_apply i).comp continuous_scale).comp continuous_fst))))

end Continuity

namespace DiscSystem

instance (S : DiscSystem.{uY}) (r : ℕ) : TopologicalSpace (S.Y r) :=
  S.topology r

/-- A map of systems: continuous maps commuting with the configurations. -/
structure Map (S : DiscSystem.{uY}) (T : DiscSystem.{uZ}) where
  /-- The maps of families. -/
  toMap : ∀ r, C(S.Y r, T.Y r)
  toMap_pre : ∀ {s r : ℕ} (c : DiscConfiguration s r) (y : S.Y r),
    toMap s (S.pre c y) = T.pre c (toMap r y)

namespace Map

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {U : DiscSystem.{uW}}

/-- The identity of a system. -/
def id (S : DiscSystem.{uY}) : Map S S where
  toMap r := .id _
  toMap_pre _ _ := rfl

/-- The composite of two maps of systems. -/
def comp (φ : Map S T) (ψ : Map T U) : Map S U where
  toMap r := (ψ.toMap r).comp (φ.toMap r)
  toMap_pre c y := (congrArg (ψ.toMap _) (φ.toMap_pre c y)).trans (ψ.toMap_pre c _)

end Map

section Ends

variable (S : DiscSystem.{uY}) {r : ℕ}

theorem relabel_mul (τ τ' : Equiv.Perm (Fin r)) (y : S.Y r) :
    S.pre (relabel (τ * τ')) y = S.pre (relabel τ') (S.pre (relabel τ) y) := by
  rw [S.pre_pre, config_relabel_mul]

theorem pair_relabel (τ : Equiv.Perm (Fin r)) (y : S.Y (r + 1)) :
    S.pre (relabel (fixFirst (fixFirst τ))) (S.pre (pair r) y) =
      S.pre (pair r) (S.pre (relabel (fixFirst τ)) y) := by
  rw [S.pre_pre, S.pre_pre, config_pair_relabel]

theorem drop_relabel (τ : Equiv.Perm (Fin r)) (y : S.Y (r + 1)) :
    S.pre (relabel τ) (S.pre (drop r) y) = S.pre (drop r) (S.pre (relabel (fixFirst τ)) y) := by
  rw [S.pre_pre, S.pre_pre, config_drop_relabel]

theorem pair_pair (y : S.Y (r + 2)) :
    S.pre (pair (r + 2)) (S.pre (relabel (swapOuter r)) (S.pre (pair (r + 1)) y)) =
      S.pre (relabel (reverseFour r)) (S.pre (pair (r + 2)) (S.pre (relabel (swapOuter r))
        (S.pre (pair (r + 1)) (S.pre (relabel (swapFirst r)) y)))) := by
  simp only [S.pre_pre]
  rw [config_pair_pair]

theorem drop_drop (y : S.Y (r + 2)) :
    S.pre (drop r) (S.pre (drop (r + 1)) y) =
      S.pre (drop r) (S.pre (drop (r + 1)) (S.pre (relabel (swapFirst r)) y)) := by
  simp only [S.pre_pre]
  rw [config_drop_drop]

theorem pair_drop (y : S.Y (r + 2)) :
    S.pre (pair r) (S.pre (drop (r + 1)) (S.pre (relabel (swapFirst r)) y)) =
      S.pre (relabel (swapFirst r)) (S.pre (drop (r + 2))
        (S.pre (relabel (swapOuter r)) (S.pre (pair (r + 1)) y))) := by
  simp only [S.pre_pre]
  rw [config_pair_drop]

theorem assoc_zero (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.assoc r).config 0) y = S.pre (pair (r + 1)) (S.pre (pair r) y) := by
  rw [config_assoc_zero, S.pre_pre]

theorem assoc_one (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.assoc r).config 1) y = S.pre (relabel (rotateThree r))
      (S.pre (pair (r + 1)) (S.pre (relabel (swapFirst r)) (S.pre (pair r) y))) := by
  simp only [S.pre_pre, config_assoc_one]

theorem grow_one_zero (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.grow r 1 norm_one).config 0) y =
      S.pre (drop (r + 1)) (S.pre (pair r) y) := by
  rw [config_grow_one_zero, S.pre_pre]

theorem grow_neg_one_zero (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.grow r (-1) (by simp)).config 0) y =
      S.pre (drop (r + 1)) (S.pre (relabel (swapFirst r)) (S.pre (pair r) y)) := by
  simp only [S.pre_pre, config_grow_neg_one_zero]

theorem grow_one (ε : ℂ) (hε : ‖ε‖ = 1) (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.grow r ε hε).config 1) y = y := by
  rw [config_grow_one, S.pre_one]

theorem halfTurn_zero (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.halfTurn r).config 0) y = S.pre (pair r) y := by
  rw [config_halfTurn_zero]

theorem halfTurn_one (y : S.Y (r + 1)) :
    S.pre ((DiscMotion.halfTurn r).config 1) y =
      S.pre (relabel (swapFirst r)) (S.pre (pair r) y) := by
  rw [config_halfTurn_one, S.pre_pre]

theorem fullTurn_zero (y : S.Y (r + 1)) : S.pre ((DiscMotion.fullTurn r).config 0) y = y := by
  rw [config_fullTurn_zero, S.pre_one]

theorem fullTurn_one (y : S.Y (r + 1)) : S.pre ((DiscMotion.fullTurn r).config 1) y = y := by
  rw [config_fullTurn_one, S.pre_one]

/-- The motion of smaller discs inside a family, as a path between its ends. -/
def motionPath {s : ℕ} (m : DiscMotion s r) (y : S.Y r) {x z : S.Y s}
    (hx : S.pre (m.config 0) y = x) (hz : S.pre (m.config 1) y = z) : Path x z where
  toFun t := S.pre (m.config t) y
  continuous_toFun := S.continuous_pre.comp ((continuous_motion_config m).prodMk continuous_const)
  source' := hx
  target' := hz

end Ends

section Disc

variable {M : Type uM} [TopologicalSpace M]

/-- The embedded discs of an oriented surface. -/
@[reducible]
def disc (o : SurfaceOrientation M) : DiscSystem.{uM} where
  Y r := DiscEmbeddings o r
  pre c := c.precomp
  pre_pre c d y := DiscEmbeddings.ext fun i z => congrArg y.1 (toFun_compConfig c d (i, z)).symm
  pre_one := relabel_one_precomp
  continuous_pre {_s _r} := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    exact (continuous_eval (F := C(Fin _r × PlaneDisc, M))).comp
      (((continuous_subtype_val.comp continuous_snd).comp continuous_fst).prodMk
        (continuous_toFun_uncurry.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

end Disc

section Conf

/-- The configurations inside `n` discs. -/
@[reducible]
def conf (n : ℕ) : DiscSystem.{0} where
  Y s := DiscConfiguration s n
  pre c :=
    ⟨compConfig c, continuous_compConfig.comp (continuous_const.prodMk continuous_id)⟩
  pre_pre c d e := (compConfig_assoc c d e).symm
  pre_one := relabel_one_compConfig
  continuous_pre := continuous_compConfig

variable (S : DiscSystem.{uY}) {n : ℕ}

/-- The configurations inside one family, as families of the system. -/
def orbitMap (y : S.Y n) : Map (conf n) S where
  toMap _ := ⟨fun c => S.pre c y, S.continuous_pre.comp (continuous_id.prodMk continuous_const)⟩
  toMap_pre c d := (S.pre_pre c d y).symm

theorem orbitMap_one (y : S.Y n) : (orbitMap S y).toMap n (relabel 1) = y :=
  S.pre_one y

end Conf

end DiscSystem

end FactorizationHomology.Bridge

end
