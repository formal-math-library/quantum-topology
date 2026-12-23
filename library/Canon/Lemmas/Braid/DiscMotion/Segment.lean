import Canon.Lemmas.Braid.DiscMotion.Conf
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Straight paths of configurations

Two configurations of points of the disc are joined by a straight path of configurations as soon
as the points of the tuples of the segment between them stay distinct.  The homotopy classes of
these straight paths are the currency of the proof that every motion of the punctures is a
product of rotations: in a convex set of tuples of distinct points every path is homotopic to
the straight path between its ends, so that the classes of straight paths in such a set multiply
like the arrows of a codiscrete groupoid.

## Main definitions

* `Braid.InjConvex K`: the set `K` of tuples of points of the plane is convex and its tuples are
  injective.
* `Braid.SegInj x y`: the tuples of the segment from `x` to `y` are injective.
* `Braid.segPath x y h`: the straight path of configurations from `x` to `y`.
* `Braid.segClass x y h`: its homotopy class.

## Main results

* `Braid.convex_discTuples`: the tuples of points of the open unit disc form a convex set.
* `Braid.homotopic_of_segInj`: two paths of configurations with the same ends are homotopic if
  the segments between their points at equal times consist of injective tuples.
* `Braid.mk_eq_segClass`: a path of configurations in a convex set of injective tuples is
  homotopic to the straight path between its ends.
* `Braid.segClass_trans`: in a convex set of injective tuples the classes of straight paths
  compose to the class of a straight path.
* `Braid.mk_eq_segClass_trans_of_halves`: a path whose first half stays in one such set and
  whose second half stays in another is the product of two straight paths through its midpoint.
-/

namespace Braid

/-- The tuples of points of the open unit disc form a convex set. -/
theorem convex_discTuples (n : ℕ) : Convex ℝ {R : Fin n → ℂ | ∀ k, ‖R k‖ < 1} := by
  intro R hR S hS a b ha hb hab k
  have h := convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (hR k)) (mem_ball_zero_iff.2 (hS k))
    ha hb hab
  exact mem_ball_zero_iff.1 h

variable {n : ℕ}

/-- A set of tuples of points of the plane is *convex with injective tuples* if it is convex
and each of its tuples consists of distinct points. -/
structure InjConvex (K : Set (Fin n → ℂ)) : Prop where
  /-- The set is convex. -/
  convex : Convex ℝ K
  /-- The tuples of the set are injective. -/
  injective : ∀ R ∈ K, Function.Injective R

/-- The tuples of the segment from `x` to `y` are injective. -/
def SegInj (x y : Fin n → ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Function.Injective ((1 - t) • x + t • y)

/-- The segment between two tuples of a convex set of injective tuples consists of injective
tuples. -/
theorem InjConvex.segInj {K : Set (Fin n → ℂ)} (hK : InjConvex K) {x y : Fin n → ℂ}
    (hx : x ∈ K) (hy : y ∈ K) : SegInj x y :=
  fun t h0 h1 => hK.injective _ (hK.convex hx hy (sub_nonneg.2 h1) h0 (by ring))

/-- The segment between two tuples, when its tuples are injective, is a convex set of injective
tuples. -/
theorem injConvex_segment {x y : Fin n → ℂ} (h : SegInj x y) : InjConvex (segment ℝ x y) := by
  refine ⟨convex_segment x y, ?_⟩
  rintro R ⟨a, b, ha, hb, hab, rfl⟩
  have ha' : a = 1 - b := by linarith
  rw [ha']
  exact h b hb (by linarith)

/-- The straight path of configurations between two configurations such that the tuples of the
segment between them are injective. -/
noncomputable def segPath (x y : DiscConf n) (h : SegInj x.1 y.1) : Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1, h t t.2.1 t.2.2,
    convex_discTuples n x.2.2 y.2.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The tuple at the time `t` of a straight path of configurations. -/
theorem segPath_apply (x y : DiscConf n) (h : SegInj x.1 y.1) (t : unitInterval) :
    (segPath x y h t).1 = (1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1 :=
  rfl

/-- A straight path between two configurations of a convex set stays in the set. -/
theorem segPath_mem {K : Set (Fin n → ℂ)} (hK : Convex ℝ K) {x y : DiscConf n}
    (hx : x.1 ∈ K) (hy : y.1 ∈ K) (h : SegInj x.1 y.1) (t : unitInterval) :
    (segPath x y h t).1 ∈ K :=
  hK hx hy (sub_nonneg.2 t.2.2) t.2.1 (by ring)

/-- The homotopy class of the straight path of configurations between two configurations. -/
noncomputable def segClass (x y : DiscConf n) (h : SegInj x.1 y.1) :
    Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk (segPath x y h)

/-- Two paths of configurations with the same ends are homotopic if, at each time, the tuples of
the segment between their two points are injective: the homotopy moves along these segments. -/
theorem homotopic_of_segInj {x y : DiscConf n} (γ γ' : Path x y)
    (h : ∀ s, SegInj (γ s).1 (γ' s).1) : γ.Homotopic γ' := by
  refine ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (γ p.2).1 + (p.1 : ℝ) • (γ' p.2).1,
      h p.2 p.1 p.1.2.1 p.1.2.2,
      convex_discTuples n (γ p.2).2.2 (γ' p.2).2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun s => Subtype.ext (by simp)
    map_one_left := fun s => Subtype.ext (by simp)
    prop' := ?_ }⟩
  rintro t s (rfl | hs)
  · refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, Path.source, Path.coe_toContinuousMap]
    rw [← add_smul, sub_add_cancel, one_smul]
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, Path.target, Path.coe_toContinuousMap]
    rw [← add_smul, sub_add_cancel, one_smul]

/-- A path of configurations in a convex set of injective tuples is homotopic to the straight
path between its ends. -/
theorem mk_eq_segClass {K : Set (Fin n → ℂ)} (hK : InjConvex K) {x y : DiscConf n}
    (γ : Path x y) (hγ : ∀ s, (γ s).1 ∈ K) (h : SegInj x.1 y.1) :
    Path.Homotopic.Quotient.mk γ = segClass x y h := by
  have hx : x.1 ∈ K := by simpa using hγ 0
  have hy : y.1 ∈ K := by simpa using hγ 1
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_segInj γ (segPath x y h) fun s =>
    hK.segInj (hγ s) (segPath_mem hK.convex hx hy h s))

/-- The straight path from a configuration to itself is constant. -/
theorem segClass_self (x : DiscConf n) (h : SegInj x.1 x.1) :
    segClass x x h = Path.Homotopic.Quotient.refl x := by
  have h1 : segPath x x h = Path.refl x := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    rw [segPath_apply, ← add_smul, sub_add_cancel, one_smul]
    rfl
  rw [segClass, h1, Path.Homotopic.Quotient.mk_refl]

/-- In a convex set of injective tuples, the straight path from `x` to `y` followed by the
straight path from `y` to `z` is homotopic to the straight path from `x` to `z`. -/
theorem segClass_trans {K : Set (Fin n → ℂ)} (hK : InjConvex K) {x y z : DiscConf n}
    (hx : x.1 ∈ K) (hy : y.1 ∈ K) (hz : z.1 ∈ K) :
    (segClass x y (hK.segInj hx hy)).trans (segClass y z (hK.segInj hy hz)) =
      segClass x z (hK.segInj hx hz) := by
  rw [segClass, segClass, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_segClass hK _ (fun s => ?_) _
  rw [Path.trans_apply]
  split_ifs
  · exact segPath_mem hK.convex hx hy _ _
  · exact segPath_mem hK.convex hy hz _ _

/-- In a convex set of injective tuples, a straight path from `x` to `y`, then the straight path
from `y` to `z`, then a class `q`, is the straight path from `x` to `z` followed by `q`. -/
theorem segClass_trans_assoc {K : Set (Fin n → ℂ)} (hK : InjConvex K) {x y z w : DiscConf n}
    (hx : x.1 ∈ K) (hy : y.1 ∈ K) (hz : z.1 ∈ K) (q : Path.Homotopic.Quotient z w) :
    (segClass x y (hK.segInj hx hy)).trans ((segClass y z (hK.segInj hy hz)).trans q) =
      (segClass x z (hK.segInj hx hz)).trans q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, segClass_trans hK hx hy hz]

/-- A straight path followed by the straight path back is homotopic to a constant path. -/
theorem segClass_trans_symm (x y : DiscConf n) (h : SegInj x.1 y.1) (h' : SegInj y.1 x.1) :
    (segClass x y h).trans (segClass y x h') = Path.Homotopic.Quotient.refl x := by
  have hK := injConvex_segment h
  rw [segClass_trans hK (left_mem_segment ℝ x.1 y.1) (right_mem_segment ℝ x.1 y.1)
    (left_mem_segment ℝ x.1 y.1), segClass_self]

/-- A straight path, then the straight path back, then a class `q`, is `q`. -/
theorem segClass_trans_symm_assoc (x y : DiscConf n) (h : SegInj x.1 y.1) (h' : SegInj y.1 x.1)
    {w : DiscConf n} (q : Path.Homotopic.Quotient x w) :
    (segClass x y h).trans ((segClass y x h').trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, segClass_trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A path of configurations whose first half stays in a convex set of injective tuples and
whose second half stays in another one is homotopic to the straight path from its source to its
midpoint followed by the straight path from its midpoint to its target. -/
theorem mk_eq_segClass_trans_of_halves {K₁ K₂ : Set (Fin n → ℂ)} (hK₁ : InjConvex K₁)
    (hK₂ : InjConvex K₂) {x y : DiscConf n} (γ : Path x y)
    (h₁ : ∀ s : unitInterval, (s : ℝ) ≤ 1 / 2 → (γ s).1 ∈ K₁)
    (h₂ : ∀ s : unitInterval, 1 / 2 ≤ (s : ℝ) → (γ s).1 ∈ K₂)
    (hxm : SegInj x.1 (γ ⟨1 / 2, by norm_num, by norm_num⟩).1)
    (hmy : SegInj (γ ⟨1 / 2, by norm_num, by norm_num⟩).1 y.1) :
    Path.Homotopic.Quotient.mk γ =
      (segClass x (γ ⟨1 / 2, by norm_num, by norm_num⟩) hxm).trans
        (segClass (γ ⟨1 / 2, by norm_num, by norm_num⟩) y hmy) := by
  have hx : x.1 ∈ K₁ := by simpa using h₁ 0 (by norm_num)
  have hy : y.1 ∈ K₂ := by simpa using h₂ 1 (by norm_num)
  have hm₁ := h₁ ⟨1 / 2, by norm_num, by norm_num⟩ le_rfl
  have hm₂ := h₂ ⟨1 / 2, by norm_num, by norm_num⟩ le_rfl
  rw [segClass, segClass, ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  refine homotopic_of_segInj _ _ fun s => ?_
  rw [Path.trans_apply]
  split_ifs with hs
  · exact hK₁.segInj (h₁ s hs) (segPath_mem hK₁.convex hx hm₁ _ _)
  · exact hK₂.segInj (h₂ s (not_le.1 hs).le) (segPath_mem hK₂.convex hm₂ hy _ _)

end Braid
