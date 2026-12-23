/-
Isotopies of oriented links in a manifold, their composition, and isotopies between isotopies.
-/
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.Reparam

/-!
# Isotopies of oriented links

An oriented link does not care how its components are numbered or parametrized, so an isotopy
from the oriented link `L` to the oriented link `L'` is a smooth motion that starts at the
parametrized link `L` and ends at some parametrization of `L'` in its own directions.  Unlike
`Knot.Link.IsotopicB`, which only records that two links are isotopic, an isotopy is kept as
data: two isotopies between the same links may fail to be isotopic to each other.

## Main definitions

* `Knot.Link.Isotopy L L'`: isotopies of oriented links from `L` to `L'`.
* `Knot.Link.Isotopy.IsIsotopic`: two isotopies are joined by a smooth family of isotopies.
* `Knot.Link.Isotopy.refl`, `Knot.Link.Isotopy.trans`: the isotopy that does not move, and one
  isotopy followed by another.

## Implementation notes

An isotopy rests near and before the time `0` and near and after the time `1`, so that the
composite of two isotopies is smooth.  The parametrization of `L'` at which an isotopy arrives is
not data: it is determined by the isotopy (`Knot.Link.Isotopy.trans_apply_of_gt`).
-/

open scoped Manifold ContDiff Topology

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- An isotopy of oriented links from `L` to `L'`, two links with `n` components in the manifold
`M`: a family of links with `n` components, indexed by a real time, such that

* the position of the point with parameter `s` of the `i`-th component at the time `t` is a smooth
  function of the pair `(t, s)`, for each `i`;
* at all times before some positive time the link is `L`;
* after some time less than `1` it no longer moves;
* where it rests at the end it is the oriented link `L'` with its components renumbered and
  reparametrized in their own directions (`Knot.Link.IsReparametrization`).

See more: clark-morrison-walker-functoriality p.3
Convention: a link is a `Knot.Link`, a numbered and parametrized one; the isotopy starts at that parametrization of `L` and may end at any numbering and orientation-preserving parametrization of `L'`, so that it is an isotopy of oriented links; it rests near both ends of `[0, 1]`; the ambient manifold is arbitrary, the source's case being the 3-sphere. -/
structure Isotopy (L L' : Link I M n) where
  /-- The link at each time. -/
  toFun : ℝ → Link I M n
  /-- The motion is smooth in the time and the parameter together. -/
  contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => toFun p.1 i p.2
  /-- It rests at `L` up to some positive time. -/
  start' : ∃ ε > 0, ∀ t < ε, toFun t = L
  /-- It rests from some time less than `1` on. -/
  finish' : ∃ ε > 0, ∀ t > 1 - ε, toFun t = toFun 1
  /-- It ends at `L'`, renumbered and reparametrized in the same directions. -/
  isReparametrization' : L'.IsReparametrization (toFun 1)

namespace Isotopy

variable {L L' L'' : Link I M n}

/-- Two isotopies from `L` to `L'` are isotopic: a family of isotopies from `L` to `L'`, indexed by
a real number `u`, is the first one at `u = 0` and the second one at `u = 1`, and the position of
a point is a smooth function of `u`, the time and the parameter together.

See more: clark-morrison-walker-functoriality p.3
Convention: the parametrization of `L'` at which the isotopies of the family arrive may vary with `u`. -/
def IsIsotopic (f g : Isotopy L L') : Prop :=
  ∃ F : ℝ → Isotopy L L', F 0 = f ∧ F 1 = g ∧
    ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I ∞
      fun p : ℝ × ℝ × ℝ => (F p.1).toFun p.2.1 i p.2.2

/-- The isotopy of a link that does not move: it is `L` at every time.  Its type alone makes it
a loop at `L`; among the loops it is the one at rest, the unit of composition up to isotopy.

See more: clark-morrison-walker-functoriality p.3 -/
def refl (L : Link I M n) : Isotopy L L where
  toFun _ := L
  contMDiff' i := (L.contMDiff i).comp contMDiff_snd
  start' := ⟨1, one_pos, fun _ _ => rfl⟩
  finish' := ⟨1, one_pos, fun _ _ => rfl⟩
  isReparametrization' := ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun t => by simp, fun _ => rfl,
    fun _ => rfl⟩⟩

/-- The numbering of `L'` at which an isotopy to `L'` arrives. -/
noncomputable def endPerm (f : Isotopy L L') : Equiv.Perm (Fin n) :=
  f.isReparametrization'.choose

/-- The parameters of `L'` at which an isotopy to `L'` arrives. -/
noncomputable def endParam (f : Isotopy L L') : Fin n → ℝ → ℝ :=
  f.isReparametrization'.choose_spec.choose

theorem endParam_spec (f : Isotopy L L') (i : Fin n) :
    ContDiff ℝ ∞ (f.endParam i) ∧ (∀ t, 0 < deriv (f.endParam i) t) ∧
      (∀ t, f.endParam i (t + 2 * Real.pi) = f.endParam i t + 2 * Real.pi) ∧
      ∀ t, f.toFun 1 i t = L' (f.endPerm i) (f.endParam i t) :=
  f.isReparametrization'.choose_spec.choose_spec i

/-- An isotopy to `L'` followed at the time `t` by the motion of `g`: the link of `g` at the time
`t`, renumbered and reparametrized as `f` arrives at `L'`. -/
noncomputable def follow (f : Isotopy L L') (g : Isotopy L' L'') (t : ℝ) : Link I M n :=
  ((g.toFun t).reindex f.endPerm).reparam f.endParam (fun i => (f.endParam_spec i).1)
    (fun i => (f.endParam_spec i).2.1) fun i => (f.endParam_spec i).2.2.1

theorem follow_apply (f : Isotopy L L') (g : Isotopy L' L'') (t : ℝ) (i : Fin n) (s : ℝ) :
    f.follow g t i s = g.toFun t (f.endPerm i) (f.endParam i s) := rfl

/-- Where `g` rests at `L'`, the followed motion is the last link of `f`. -/
theorem follow_eq (f : Isotopy L L') (g : Isotopy L' L'') {t : ℝ} (ht : g.toFun t = L') :
    f.follow g t = f.toFun 1 := by
  ext i s
  rw [follow_apply, ht, (f.endParam_spec i).2.2.2 s]

/-- The isotopy `f` followed by the isotopy `g`: until the time `1 / 2` it is `f` run at double
speed, and afterwards it is `g` run at double speed, each point of a component going on as the
point of `L'` at which `f` has brought it.

See more: clark-morrison-walker-functoriality p.3
Convention: the source names no clock; here each isotopy takes half of the time, and a composite run by another clock is isotopic to this one. -/
noncomputable def trans (f : Isotopy L L') (g : Isotopy L' L'') : Isotopy L L'' where
  toFun t := if t ≤ 1 / 2 then f.toFun (2 * t) else f.follow g (2 * t - 1)
  contMDiff' i := by
    obtain ⟨ε, hε, hf⟩ := f.finish'
    obtain ⟨ε', hε', hg⟩ := g.start'
    have htwo : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ => 2 * q.1 :=
      (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)).comp contMDiff_fst
    have htwo' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ => 2 * q.1 - 1 :=
      (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp
        contMDiff_fst
    have hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ => f.endParam i q.2 :=
      (contMDiff_iff_contDiff.2 (f.endParam_spec i).1).comp contMDiff_snd
    intro p
    rcases lt_trichotomy p.1 (1 / 2) with hp | hp | hp
    · refine ((f.contMDiff' i).comp (htwo.prodMk contMDiff_snd)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hp] with q hq
      simp only [Function.comp, if_pos hq.le]
    · refine (((f.toFun 1).contMDiff i).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 1 - ε < 2 * q.1 :=
        continuousAt_const.eventually_lt (by fun_prop) (by rw [hp]; linarith)
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 2 * q.1 - 1 < ε' :=
        (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => 2 * q.1 - 1) p).eventually_lt
          continuousAt_const (by rw [hp]; linarith)
      filter_upwards [h1, h2] with q hq hq'
      simp only [Function.comp]
      split_ifs
      · rw [hf _ hq]
      · rw [f.follow_eq g (hg _ hq')]
    · refine ((g.contMDiff' (f.endPerm i)).comp
        (htwo'.prodMk hθ)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hp] with q hq
      simp only [Function.comp, if_neg (not_le.2 hq), follow_apply]
  start' := by
    obtain ⟨ε, hε, hf⟩ := f.start'
    refine ⟨min (ε / 2) (1 / 2), by positivity, fun t ht => ?_⟩
    have := min_le_left (ε / 2) (1 / 2)
    have := min_le_right (ε / 2) (1 / 2)
    rw [if_pos (by linarith), hf _ (by linarith)]
  finish' := by
    obtain ⟨ε, hε, hg⟩ := g.finish'
    refine ⟨min (ε / 2) (1 / 2), by positivity, fun t ht => ?_⟩
    have := min_le_left (ε / 2) (1 / 2)
    have := min_le_right (ε / 2) (1 / 2)
    have h1 : g.toFun (2 * t - 1) = g.toFun (2 * 1 - 1) := by
      rw [hg _ (by linarith), show (2 * 1 - 1 : ℝ) = 1 by norm_num]
    rw [if_neg (by linarith), if_neg (by norm_num)]
    ext i s
    rw [follow_apply, follow_apply, h1]
  isReparametrization' := by
    refine ⟨f.endPerm.trans g.endPerm, fun i t => g.endParam (f.endPerm i) (f.endParam i t),
      fun i => ?_⟩
    obtain ⟨hf, hf', hfp, -⟩ := f.endParam_spec i
    obtain ⟨hg, hg', hgp, hge⟩ := g.endParam_spec (f.endPerm i)
    refine ⟨hg.comp hf, fun t => ?_, fun t => by simp only [hfp, hgp], fun t => ?_⟩
    · have hd : HasDerivAt (g.endParam (f.endPerm i) ∘ f.endParam i)
          (deriv (g.endParam (f.endPerm i)) (f.endParam i t) * deriv (f.endParam i) t) t :=
        (((hg.differentiable (by simp)) _).hasDerivAt).comp t
          (((hf.differentiable (by simp)) t).hasDerivAt)
      exact hd.deriv ▸ mul_pos (hg' _) (hf' t)
    · rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), follow_apply,
        show (2 * 1 - 1 : ℝ) = 1 by norm_num]
      exact hge _

/-- Until the time `1 / 2` the composite is the first isotopy at double speed. -/
theorem trans_apply_of_le (f : Isotopy L L') (g : Isotopy L' L'') {t : ℝ} (ht : t ≤ 1 / 2) :
    (f.trans g).toFun t = f.toFun (2 * t) :=
  if_pos ht

/-- The composite does not depend on how the arrival of the first isotopy at `L'` is written:
after the time `1 / 2` it is, for any numbering `σ` and parameters `θ` at which `f` arrives, the
second isotopy seen through them. -/
theorem trans_apply_of_gt (f : Isotopy L L') (g : Isotopy L' L'') {t : ℝ} (ht : 1 / 2 < t)
    (i : Fin n) (s : ℝ) {j : Fin n} {u : ℝ} (h : f.toFun 1 i s = L' j u) :
    (f.trans g).toFun t i s = g.toFun (2 * t - 1) j u := by
  rw [(f.endParam_spec i).2.2.2 s] at h
  obtain ⟨rfl, k, hk⟩ := L'.injective h
  show (if t ≤ 1 / 2 then f.toFun (2 * t) else f.follow g (2 * t - 1)) i s = _
  rw [if_neg (not_le.2 ht), follow_apply, show f.endParam i s = u + k * (2 * Real.pi) by linarith]
  exact ((g.toFun (2 * t - 1)).periodic _).int_mul k u

end Isotopy

end Knot.Link
