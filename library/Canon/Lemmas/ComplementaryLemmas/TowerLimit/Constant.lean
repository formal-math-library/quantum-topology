import Canon.Lemmas.ComplementaryLemmas.TowerLimit.HomotopyEqualizer
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The homotopy limit of a constant tower

A point of the homotopy limit of the constant tower of a space `P` is a sequence `x` of points with
a path from `x (k + 1)` to `x k` for every `k`.  The paths make a ray in `P`, which can be pulled
back to its beginning `x 0`.  So `x ↦ x 0` is a homotopy equivalence from the homotopy limit to `P`.
-/

open ContinuousMap unitInterval

namespace ComplementaryLemmas

variable {P : Type*} [TopologicalSpace P]

variable (P) in
/-- The shift of sequences of points. -/
def shiftMap : C(ℕ → P, ℕ → P) where
  toFun x k := x (k + 1)
  continuous_toFun := continuous_pi fun k => continuous_apply (k + 1)

/-- The ray that the paths of a point of the homotopy limit of a constant tower make. -/
noncomputable def ray (p : HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) (t : ℝ) : P :=
  p.path (Set.projIcc 0 1 zero_le_one (⌊t⌋₊ + 1 - t)) ⌊t⌋₊

theorem ray_eq (p : HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) {n : ℕ} {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : n ≤ t) (h₂ : t ≤ n + 1) :
    ray p t = p.path (Set.projIcc 0 1 zero_le_one (n + 1 - t)) n := by
  rcases h₂.eq_or_lt with rfl | h
  · have e : ⌊(n + 1 : ℝ)⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
    rw [ray, e]
    have e₁ := congrFun p.target (n + 1)
    have e₀ := congrFun p.source n
    simpa using e₁.trans e₀.symm
  · rw [ray, (Nat.floor_eq_iff h₀).2 ⟨h₁, h⟩]

theorem ray_sub (p : HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) (k : ℕ) (u : I) :
    ray p (k + 1 - u) = p.path u k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [ray_eq p (n := k) (by linarith [u.2.2]) (by linarith [u.2.2]) (by linarith [u.2.1]),
    sub_sub_cancel, Set.projIcc_val]

theorem ray_natCast (p : HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) (k : ℕ) :
    ray p k = p.pt k := by
  have h := ray_sub p k 1
  rw [Set.Icc.coe_one, add_sub_cancel_right] at h
  exact h.trans (congrFun p.target k)

theorem continuous_ray :
    Continuous fun q : HomotopyEqualizer (shiftMap P) (.id (ℕ → P)) × Set.Ici (0 : ℝ) =>
      ray q.1 q.2 := by
  have hf : LocallyFinite fun n : ℕ =>
      {q : HomotopyEqualizer (shiftMap P) (.id (ℕ → P)) × Set.Ici (0 : ℝ) |
        (n : ℝ) ≤ q.2 ∧ (q.2 : ℝ) ≤ n + 1} := by
    intro q
    refine ⟨{r | (r.2 : ℝ) < q.2 + 1}, (isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const).mem_nhds (show (q.2 : ℝ) < q.2 + 1 from lt_add_one _),
      (Set.finite_Iic ⌊(q.2 : ℝ) + 1⌋₊).subset ?_⟩
    rintro n ⟨r, ⟨hn, -⟩, hr⟩
    exact Nat.le_floor (hn.trans (le_of_lt hr))
  refine hf.continuous ?_ (fun n => ?_) fun n => ?_
  · refine Set.eq_univ_of_forall fun q => Set.mem_iUnion.2 ⟨⌊(q.2 : ℝ)⌋₊, Nat.floor_le q.2.2,
      (Nat.lt_floor_add_one _).le⟩
  · exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  · refine ContinuousOn.congr (f := fun q => q.1.path (Set.projIcc 0 1 zero_le_one
      (n + 1 - (q.2 : ℝ))) n) (Continuous.continuousOn ?_) fun q hq => ray_eq q.1 q.2.2 hq.1 hq.2
    exact (continuous_apply n).comp (HomotopyEqualizer.continuous_eval continuous_fst
      (continuous_projIcc.comp (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))

/-- The projection of the homotopy limit of a constant tower to its first stage. -/
def firstPoint : C(HomotopyEqualizer (shiftMap P) (.id (ℕ → P)), P) where
  toFun p := p.pt 0
  continuous_toFun := (continuous_apply 0).comp HomotopyEqualizer.continuous_pt

/-- The points of the homotopy limit of a constant tower with constant paths. -/
def constantPoint : C(P, HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) :=
  HomotopyEqualizer.lift ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩
    ⟨fun q _ => q.1, continuous_pi fun _ => continuous_fst⟩ (fun _ => rfl) fun _ => rfl

/-- **The homotopy limit of a constant tower is the space itself**: the projection to the first
stage is a homotopy equivalence. -/
theorem isHomotopyEquiv_firstPoint : IsHomotopyEquiv (firstPoint (P := P)) := by
  have h₀ (q : I × HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) (k : ℕ) (u : I) :
      (0 : ℝ) ≤ q.1 * (k + 1 - u) :=
    mul_nonneg q.1.2.1 (by linarith [u.2.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h₁ (q : I × HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) (k : ℕ) :
      (0 : ℝ) ≤ q.1 * k := mul_nonneg q.1.2.1 (Nat.cast_nonneg k)
  let H : C(I × HomotopyEqualizer (shiftMap P) (.id (ℕ → P)),
      HomotopyEqualizer (shiftMap P) (.id (ℕ → P))) :=
    HomotopyEqualizer.lift
      ⟨fun q k => ray q.2 (q.1 * k), continuous_pi fun k => continuous_ray.comp
        (continuous_snd.prodMk (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const) fun q => h₁ q k))⟩
      ⟨fun q k => ray q.1.2 (q.1.1 * (k + 1 - q.2)), continuous_pi fun k => continuous_ray.comp
        ((continuous_snd.comp continuous_fst).prodMk (Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
              fun q => h₀ q.1 k q.2))⟩
      (fun q => funext fun k => congrArg (ray q.2) (by simp))
      fun q => funext fun k => congrArg (ray q.2) (by simp)
  refine ⟨constantPoint, ⟨⟨H, fun p => ?_, fun p => ?_⟩⟩, .refl _⟩
  · have h (t : ℝ) : ray p ((0 : I) * t) = p.pt 0 := by
      rw [Set.Icc.coe_zero, zero_mul, ← Nat.cast_zero, ray_natCast]
    exact HomotopyEqualizer.ext (funext fun k => h k)
      (ContinuousMap.ext fun u => funext fun k => h (k + 1 - u))
  · have h (t : ℝ) : ray p ((1 : I) * t) = ray p t := by rw [Set.Icc.coe_one, one_mul]
    exact HomotopyEqualizer.ext (funext fun k => (h k).trans (ray_natCast p k))
      (ContinuousMap.ext fun u => funext fun k => (h (k + 1 - u)).trans (ray_sub p k u))

end ComplementaryLemmas
