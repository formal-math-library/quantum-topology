/-
The wedge of boxes is the wedge sum of round spheres.
-/
import Canon.Lemmas.BoxMap.WedgeMap
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The wedge of boxes and round spheres

The space `BoxMap.Wedge X k` is made of one unit box for every `x ∈ X` by collapsing all the
boundaries to one point. Here it is compared with the unit spheres of Euclidean space: with one
label it is the sphere of dimension `k`, and in general it is the wedge sum, that is the coproduct
of pointed spaces, of one such sphere for every label.

## Main results

* `BoxMap.Wedge.exists_homeomorph_sphere`: with one label, a homeomorphism with the unit sphere,
  for any base point of the sphere.
* `BoxMap.Wedge.exists_sphere_existsUnique`: the universal property of the wedge sum of spheres.
-/

universe u v

open Metric Set Topology

namespace BoxMap

namespace Wedge

variable {X : Type u} {k : ℕ}

/-- The interior of the box of a label lies in the wedge as an open subspace. -/
theorem isOpenEmbedding_mk_sigmoid (x : X) :
    IsOpenEmbedding fun a : Fin k → ℝ =>
      (mk x fun j => unitInterval.sigmoid (a j) : Wedge X k) := by
  have hσ : IsOpenEmbedding fun (a : Fin k → ℝ) j => unitInterval.sigmoid (a j) := by
    refine ⟨IsEmbedding.piMap fun _ => isEmbedding_sigmoid, ?_⟩
    rw [show (fun (a : Fin k → ℝ) j => unitInterval.sigmoid (a j)) =
      Pi.map fun _ => unitInterval.sigmoid from rfl, range_piMap, unitInterval.range_sigmoid]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine .of_continuous_injective_isOpenMap ((continuous_mk x).comp hσ.continuous) ?_ ?_
  · intro a b h
    rcases (mk_eq_mk_iff x x _ _).1 h with h | ⟨⟨j, hj | hj⟩, -⟩
    · exact hσ.injective h.2
    · exact absurd hj (unitInterval.sigmoid_pos _).ne'
    · exact absurd hj (unitInterval.sigmoid_lt_one _).ne
  · intro U hU
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert (IsOpenEmbedding.inl (Y := PUnit.{u + 1})).isOpenMap _
      ((IsOpenEmbedding.sigmaMk (σ := fun _ : X => Fin k → unitInterval) (i := x)).isOpenMap _
        (hσ.isOpenMap U hU)) using 1
    ext a
    constructor
    · rintro ⟨b, hb, h⟩
      rcases (quot_mk_eq_iff _ _).1 h with h | ⟨⟨j, hj | hj⟩, -⟩
      · exact ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, h⟩
      · exact absurd hj (unitInterval.sigmoid_pos _).ne'
      · exact absurd hj (unitInterval.sigmoid_lt_one _).ne
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨b, hb, rfl⟩

/-- The wedge with one label is the one-point compactification of the space `ℝ^k`, which is the
interior of its box. -/
theorem range_mk_sigmoid [Unique X] :
    range (fun a : Fin k → ℝ => (mk default fun j => unitInterval.sigmoid (a j) : Wedge X k)) =
      {base}ᶜ := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩ h
    rcases (mk_eq_base_iff _ _).1 h with ⟨j, hj | hj⟩
    · exact (unitInterval.sigmoid_pos _).ne' hj
    · exact (unitInterval.sigmoid_lt_one _).ne hj
  · intro hz
    induction z using Wedge.ind with
    | hbase => exact absurd rfl hz
    | hmk x p =>
      have h (j) : p j ∈ range unitInterval.sigmoid := by
        rw [unitInterval.range_sigmoid]
        exact ⟨bot_lt_iff_ne_bot.2 fun h => hz ((mk_eq_base_iff x p).2 ⟨j, .inl h⟩),
          lt_top_iff_ne_top.2 fun h => hz ((mk_eq_base_iff x p).2 ⟨j, .inr h⟩)⟩
      choose a ha using h
      exact ⟨a, by rw [Unique.eq_default x, ← funext ha]⟩

/-- The wedge with one label is the round sphere: for every point `s` of the unit sphere of
Euclidean space of dimension `k + 1` there is a homeomorphism that sends the base point to `s`. -/
theorem exists_homeomorph_sphere (X : Type u) [Unique X] (k : ℕ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ∃ e : Wedge X k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, e base = s := by
  let e := (OnePoint.equivOfIsEmbeddingOfRangeEq (base : Wedge X k) _
    (isOpenEmbedding_mk_sigmoid default).isEmbedding range_mk_sigmoid).symm.trans
      (onePointEquivSphereOfFinrankEq (ι := Fin (k + 1)) (V := Fin k → ℝ) (by simp))
  let r := (ℝ ∙ ((e base : EuclideanSpace ℝ (Fin (k + 1))) - s))ᗮ.reflection
  refine ⟨e.trans (r.toHomeomorph.subtype fun a => ?_), Subtype.ext ?_⟩
  · simp
  · exact Submodule.reflection_sub (by simp)

/-- **The wedge of boxes is the wedge sum of round spheres**: for a point `s` of the unit sphere of
Euclidean space of dimension `k + 1` there are maps `i x` of this sphere to `BoxMap.Wedge X k`, one
for every label `x`, that send `s` to the base point and have the universal property of the
coproduct of pointed spaces: maps `f x` of the sphere to a space `Y` that send `s` to one point `y`
are the composites with exactly one continuous map of the wedge that sends the base point to `y`. -/
theorem exists_sphere_existsUnique (X : Type u) (k : ℕ)
    (s : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ∃ i : X → C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Wedge X k), (∀ x, i x s = base) ∧
      ∀ (Y : Type v) [TopologicalSpace Y] (y : Y)
        (f : X → C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y)), (∀ x, f x s = y) →
        ∃! g : C(Wedge X k, Y), g base = y ∧ ∀ x, g.comp (i x) = f x := by
  obtain ⟨e, he⟩ := exists_homeomorph_sphere PUnit.{u + 1} k s
  have hs : e.symm s = base := e.symm_apply_eq.2 he.symm
  refine ⟨fun x => ⟨fun a => map (fun _ => x) (e.symm a),
    (continuous_map _).comp e.symm.continuous⟩, fun x => congrArg (map fun _ => x) hs, ?_⟩
  intro Y _ y f hf
  refine ⟨⟨Quot.lift (Sum.elim (fun q => f q.1 (e (mk PUnit.unit q.2))) fun _ => y) ?_,
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun x =>
      (f x).continuous.comp (e.continuous.comp (continuous_mk _)), continuous_const⟩)⟩,
    ⟨rfl, fun x => ContinuousMap.ext fun a => ?_⟩, ?_⟩
  · have h (q : Σ _ : X, Fin k → unitInterval) (hq : ∃ j, q.2 j = 0 ∨ q.2 j = 1) :
        f q.1 (e (mk PUnit.unit q.2)) = y := by
      rw [mk_eq_base _ hq, he, hf]
    rintro (p | _) (q | _) ⟨h₁, h₂⟩
    exacts [(h p h₁).trans (h q h₂).symm, h p h₁, (h q h₂).symm, rfl]
  · obtain ⟨z, rfl⟩ := e.surjective a
    change Quot.lift _ _ (map (fun _ => x) (e.symm (e z))) = _
    rw [e.symm_apply_apply]
    induction z using Wedge.ind with
    | hbase => exact ((congrArg (f x) he).trans (hf x)).symm
    | hmk _ p => rfl
  · rintro g ⟨hg, h⟩
    ext z
    induction z using Wedge.ind with
    | hbase => exact hg
    | hmk x p =>
      have := congrArg (fun φ => φ (e (mk PUnit.unit p))) (h x)
      change g (map (fun _ => x) (e.symm (e (mk PUnit.unit p)))) = _ at this
      rwa [e.symm_apply_apply] at this

end Wedge

end BoxMap
