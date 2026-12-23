/-
The action of the twist along a band on paths across it.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarTwist

/-!
# The action of twists on paths

A twist fixes what misses the middle of its band and follows a path across the middle by turns
round the band.

## Main results

* `Canon.Band.twist_apply_of_forall_ne`: what misses the middle strip is fixed.
* `Canon.Band.map_twist_path`, `Canon.Band.map_twist_bandSeg`: a path through the middle of a band
  gets turns.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

open AxisPunctures Skein.Torus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {b b' : ℝ × ℝ → M}

/-- A path in a space is homotopic to a composite when lifts of the three to a simply connected
space have the same ends. -/
private lemma mk_trans_of_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (F : C(Y, X)) {a b c : X}
    {p : Path a b} {q : Path b c} {r : Path a c} {u v w : Y}
    (P : Path u v) (Q : Path v w) (R : Path u w) (hp : ∀ t, p t = F (P t))
    (hq : ∀ t, q t = F (Q t)) (hr : ∀ t, r t = F (R t)) : (mk p).trans (mk q) = mk r := by
  obtain rfl : F u = a := by rw [← p.source, hp, P.source]
  obtain rfl : F v = b := by rw [← p.target, hp, P.target]
  obtain rfl : F w = c := by rw [← q.target, hq, Q.target]
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq,
    show p = P.map F.continuous from Path.ext (funext hp),
    show q = Q.map F.continuous from Path.ext (funext hq),
    show r = R.map F.continuous from Path.ext (funext hr), ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map F

/-- The loop once round a band from the point over `q`. -/
def bandLoop (hb : IsAnnularBand (𝓡 2) b) {q : ℝ × ℝ} {x : M} (h : b q = x) : Path x x where
  toFun t := b (q.1 + (t : ℝ), q.2)
  continuous_toFun := hb.contMDiff.continuous.comp
    ((continuous_const.add continuous_subtype_val).prodMk continuous_const)
  source' := by simpa using h
  target' := by simpa using (hb.periodic q.1 q.2).trans h

/-- The straight path of a band between the points over two points of the plane. -/
def bandLink (hb : IsAnnularBand (𝓡 2) b) {q q' : ℝ × ℝ} {x y : M} (h : b q = x)
    (h' : b q' = y) : Path x y :=
  ((Path.segment q q').map hb.contMDiff.continuous).cast h.symm h'.symm

namespace Band

/-- A point which is no point of the band of height less than one half in absolute value is fixed
by the twist. -/
theorem twist_apply_of_forall_ne (hb : IsAnnularBand (𝓡 2) b) (n : ℤ) {x : M}
    (hx : ∀ u s, |s| < 1 / 2 → b (u, s) ≠ x) : twist b n x = x := by
  by_cases hxr : x ∈ range b
  · obtain ⟨⟨u, s⟩, rfl⟩ := hxr
    obtain ⟨m, hm⟩ : ∃ m : ℤ, step s = m := by
      have hs : 1 / 2 ≤ |s| := le_of_not_gt fun h => hx u s h rfl
      rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hs
      · exact ⟨1, (Real.smoothTransition.one_of_one_le (by linarith)).trans Int.cast_one.symm⟩
      · exact ⟨0, (Real.smoothTransition.zero_of_nonpos (by linarith)).trans Int.cast_zero.symm⟩
    rw [twist_apply hb, shear, hm, ← Int.cast_mul, hb.apply_add_int]
  · exact twist_of_notMem hxr n

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- The twist as a continuous map. -/
def twistMap (hb : IsAnnularBand (𝓡 2) b) (n : ℤ) : C(M, M) :=
  ⟨twist b n, (contMDiff_twist hb n).continuous⟩

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- The powers of the loop round a band are its multiples. -/
theorem bandLoop_zpow (hb : IsAnnularBand (𝓡 2) b) {v : ℝ × ℝ} {y : M} (h : b v = y) (k : ℤ)
    (h' : b (v.1 + k, v.2) = y) :
    FundamentalGroup.fromPath (mk (bandLoop hb h)) ^ k =
      FundamentalGroup.fromPath (mk (bandLink hb h h')) := by
  let F : C(ℝ × ℝ, M) := ⟨b, hb.contMDiff.continuous⟩
  let line : ∀ k : ℤ, Path y y := fun k =>
    bandLink hb (q' := (v.1 + k, v.2)) h ((hb.apply_add_int v.1 v.2 k).trans h)
  have step : ∀ k : ℤ, FundamentalGroup.fromPath (mk (bandLoop hb h)) *
      FundamentalGroup.fromPath (mk (line k)) =
        FundamentalGroup.fromPath (mk (line (k + 1))) := fun k => by
    rw [FundamentalGroup.mul_def]
    refine mk_trans_of_lift F (Path.segment v (v.1 + k, v.2))
      (Path.segment (v.1 + k, v.2) (v.1 + (k + 1 : ℤ), v.2))
      (Path.segment v (v.1 + (k + 1 : ℤ), v.2)) (fun _ => rfl) (fun t => ?_) fun _ => rfl
    show b (v.1 + t, v.2) = _
    rw [← hb.apply_add_int _ _ k]
    refine congrArg b ?_
    ext <;> simp [AffineMap.lineMap_apply_module] <;> ring
  suffices ∀ k : ℤ, FundamentalGroup.fromPath (mk (bandLoop hb h)) ^ k =
      FundamentalGroup.fromPath (mk (line k)) from this k
  intro k
  induction k with
  | zero =>
    rw [zpow_zero, FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl]
    exact congrArg mk (Path.ext (funext fun t => by simp [line, bandLink, h]))
  | succ k ih => rw [← step, ← ih, ← zpow_one_add, add_comm]
  | pred k ih =>
    have h1 := step (-(k : ℤ) - 1)
    rw [sub_add_cancel, ← ih] at h1
    refine mul_left_cancel (a := FundamentalGroup.fromPath (mk (bandLoop hb h))) ?_
    rw [h1, ← zpow_one_add]
    congr 1
    ring

omit [IsManifold (𝓡 2) ∞ M] in
/-- A path of the band from below its middle strip to above it is followed, under the twist, by
the turns of the loop round the band at its upper end. -/
theorem map_twist_path (hb : IsAnnularBand (𝓡 2) b) (n : ℤ) {u v : ℝ × ℝ} (hu : u.2 ≤ -(1 / 2))
    (hv : 1 / 2 ≤ v.2) {x y : M} (h : b v = y) (p : Path x y) (L : Path u v)
    (hp : ∀ t, p t = b (L t)) (h0 : twist b n x = x) (h1 : twist b n y = y) :
    ((mk p).map (twistMap hb n)).cast h0.symm h1.symm =
      (mk p).trans
        (FundamentalGroup.toPath (FundamentalGroup.fromPath (mk (bandLoop hb h)) ^ n)) := by
  rw [bandLoop_zpow hb h n ((hb.apply_add_int v.1 v.2 n).trans h),
    ← Path.Homotopic.Quotient.mk_map]
  refine (Path.Homotopic.Quotient.mk_cast _ _ _).symm.trans ?_
  let R : Path u (v.1 + n, v.2) :=
    { toFun := fun t => shear n (L t)
      continuous_toFun := (contDiff_shear n).continuous.comp L.continuous
      source' := by
        rw [L.source, shear, step, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
          add_zero]
      target' := by
        rw [L.target, shear, step, Real.smoothTransition.one_of_one_le (by linarith), mul_one] }
  refine (mk_trans_of_lift ⟨b, hb.contMDiff.continuous⟩ L (Path.segment v (v.1 + n, v.2)) R hp
    (fun t => rfl) fun t => ?_).symm
  change twist b n (p t) = b (R t)
  rw [hp, twist_apply hb]
  rfl

omit [IsManifold (𝓡 2) ∞ M] in
/-- The straight path across a band gets the turns of the twist. -/
theorem map_twist_bandSeg (hb : IsAnnularBand (𝓡 2) b) (n : ℤ) {c : ℝ} (hc : 1 / 2 ≤ c)
    (h0 : twist b n (b (0, -c)) = b (0, -c)) (h1 : twist b n (b (0, c)) = b (0, c)) :
    ((mk (bandSeg hb (-c) c)).map (twistMap hb n)).cast h0.symm h1.symm =
      (mk (bandSeg hb (-c) c)).trans
        (FundamentalGroup.toPath (FundamentalGroup.fromPath (mk (bandEdge hb c)) ^ n)) := by
  have e : bandLoop hb (rfl : b (0, c) = b (0, c)) = bandEdge hb c :=
    Path.ext (funext fun t => by simp [bandLoop])
  rw [← e]
  exact map_twist_path hb n (u := (0, -c)) (v := (0, c))
    (by linarith : (((0 : ℝ), -c) : ℝ × ℝ).2 ≤ -(1 / 2)) hc rfl _
    (Path.segment _ _) (fun t => by simp [AffineMap.lineMap_apply_module]) h0 h1

end Band

end Canon

end
