import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Degree
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.SmashNone
import Canon.Lemmas.StableHomotopy.CollapseLoop

/-!
# The unit of the sphere spectrum

The unit in the naive homotopy groups of the sphere spectrum is not zero.

## Main results

* `ComplementaryLemmas.ringOne_sphere_ne_zero`
-/

open OnePoint SymmetricRingSpectrum SymmetricSpectrum

universe u

noncomputable section

namespace ComplementaryLemmas

open SymmetricProducts

/-- Constant loops have the class zero. -/
theorem LoopRep.cls_eq_zero {X : SymmetricSpectrum.{u}} {k : ℤ} (p : LoopRep X k) (h : 0 < p.dim)
    (hp : ∀ t, p.loop t = X.base p.level) : p.cls = 0 := by
  have e : GenLoop.transAt ⟨0, h⟩ p.loop p.loop = p.loop := GenLoop.ext _ _ fun t => by
    simp only [GenLoop.transAt, GenLoop.coe_copy, hp, ite_self]
  have h' := p.cls_transAt p.loop ⟨0, h⟩
  rw [e] at h'
  exact left_eq_add.1 h'

/-- Suspensions of constant loops are constant. -/
theorem LoopRep.stab_loop_eq {X : SymmetricSpectrum.{u}} {k : ℤ} (p : LoopRep X k)
    (hp : ∀ t, p.loop t = X.base p.level) (m : ℕ) (t) :
    (p.stab m).loop t = X.base (p.stab m).level := by
  induction m with
  | zero => exact hp t
  | succ m ih => exact (congrArg (X.σ _ · _) (ih _)).trans (X.σ_base _ _)

/-- The collapse of a cube is the smash product of those of its coordinates. -/
theorem sphereSmash_cubeSphere (n : ℕ) (t : Fin (n + 1) → unitInterval) :
    sphereSmash n 1 (cubeSphere n (Fin.init t), circleCoord.1 (t (Fin.last n))) =
      cubeSphere (n + 1) t := by
  generalize hx : cubeSphere (n + 1) t = x
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨i, hi⟩ := (cubeSphere_eq_infty_iff _ _).1 hx
    induction i using Fin.lastCases with
    | last =>
      have h : circleCoord.1 (t (Fin.last n)) = ∞ := by
        rcases hi with h | h <;> rw [h]
        · exact circleCoord.2.1
        · exact circleCoord.2.2
      rw [h]
      induction cubeSphere n (Fin.init t) using OnePoint.rec <;> rfl
    | cast i =>
      rw [(cubeSphere_eq_infty_iff n (Fin.init t)).2 ⟨i, hi⟩]
      rfl
  | coe v =>
    have h := (cubeSphere_eq_coe_iff _ _ _).1 hx
    rw [(cubeSphere_eq_coe_iff n (Fin.init t) (Fin.init v)).2 fun i => h i.castSucc, h (Fin.last n)]
    refine congrArg OnePoint.some (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => exact Fin.append_right (Fin.init v) (fun _ => v (Fin.last n)) (0 : Fin 1)
    | cast i => exact Fin.append_left (Fin.init v) (fun _ => v (Fin.last n)) i

/-- The suspensions of the unit of the sphere spectrum are the collapses of the cubes. -/
theorem stab_unitLoop_sphere (m : ℕ) (t : Fin (0 + m) → unitInterval) :
    ((unitLoop sphereSpectrum).stab m).loop t = cubeSphere (0 + m) t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans ?_ (sphereSmash_cubeSphere (0 + m) t)
    exact congrArg (fun x => sphereSmash (0 + m) 1 (x, circleCoord.1 (t (Fin.last (0 + m)))))
      (ih (Fin.init t))

/-- The collapse of a cube is onto and injective in the interior. -/
theorem cubeSphere_collapse {n : ℕ} (hn : 0 < n) : Function.Surjective (cubeSphere n) ∧
    ∀ t t', cubeSphere n t = cubeSphere n t' →
      (t ∈ Cube.boundary (Fin n) ∧ t' ∈ Cube.boundary (Fin n)) ∨ t = t' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨(FurtherTheory.StableConjugation.isQuotientMap_cubeToSphere d).surjective,
    fun t t' h => (FurtherTheory.StableConjugation.eq_or_mem_boundary h).symm⟩

/-- **The unit of the sphere spectrum** is not zero. -/
theorem ringOne_sphere_ne_zero : ringOne sphereSpectrum ≠ 0 := fun h => by
  -- a constant loop of dimension two
  let p : LoopRep (forgetToSpectrum.obj sphereSpectrum) 0 := ⟨2, 2, rfl, GenLoop.const⟩
  have hp : p.cls = 0 := p.cls_eq_zero Nat.two_pos fun _ => rfl
  obtain ⟨m, m', r, hr, e⟩ := LoopRep.exists_homotopic_of_cls_eq (h.trans hp.symm)
  have hl : 0 + m = 2 + m' := congrArg LoopRep.level e
  have hc (t) : r t = ∞ := by
    have h := p.stab_loop_eq (fun _ => rfl) m'
    rw [← e] at h
    exact h t
  obtain rfl : r = GenLoop.const := GenLoop.ext _ _ hc
  have hm : 0 < 0 + m := by omega
  refine GenLoop.not_homotopic_const_of_collapse (Z := sphere (0 + m)) hm _ (fun x => ?_)
    (fun t t' ht => (cubeSphere_collapse hm).2 t t' ?_) hr
  · obtain ⟨t, rfl⟩ := (cubeSphere_collapse hm).1 x
    exact ⟨t, stab_unitLoop_sphere m t⟩
  · exact (stab_unitLoop_sphere m t).symm.trans (ht.trans (stab_unitLoop_sphere m t'))

end ComplementaryLemmas
