/-
The cone of a map of complexes with weight filtrations, and strict maps.
-/
import Canon.Lemmas.DeligneWeight.Algebra.SpectralEquiv
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Strict maps of complexes with weight filtrations

If the weight spectral sequence of the cone of a map `f` degenerates at the second page, then `f` is
strict for the weights: a class whose image has weight at most `m` has the same image as a class of
weight at most `m`.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.cone f`: the cone of the map `f`.
* `FurtherNotions.DeligneWeight.FilteredComplex.IsAcyclicBelow K`: in low weights `K` is exact.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.IsDegenerate.exists_d_eq`: if the spectral sequence of
  `K` degenerates, a differential of weight at most `l` is that of an element of weight at most
  `l + 1`.
* `FurtherNotions.DeligneWeight.FilteredComplex.Hom.exists_weight_of_isDegenerate`: the map `f` is
  strict.
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex

universe u v

variable {K : FilteredComplex.{u}} {L : FilteredComplex.{v}} {n m l : ℤ}

variable (K) in
/-- In **low weights the complex is exact**: the elements that are of each weight, if there are any,
form an exact complex. -/
def IsAcyclicBelow : Prop :=
  ∃ k, ∀ m ≤ k, ∀ n, ∀ x ∈ K.weight n m, K.d x = 0 → ∃ y ∈ K.weight (n - 1) m, K.d y = x

/-- If the weight spectral sequence degenerates, a differential of weight at most `l` is that of an
element of weight at most `l + 1`. -/
theorem IsDegenerate.exists_d_eq (hK : K.IsDegenerate) (h : K.IsAcyclicBelow) {x : K}
    (hx : x ∈ K.cocycles n m l) : ∃ y ∈ K.weight n (l + 1), K.d y = K.d x := by
  obtain ⟨k, hk⟩ := h
  have step (j : ℕ) : ∃ y ∈ K.weight n (l + 1), K.d (x - y) ∈ K.weight (n + 1) (l - j) := by
    induction j with
    | zero => exact ⟨0, zero_mem _, by simpa using hx.2⟩
    | succ j ih =>
      obtain ⟨y, hy, h⟩ := ih
      obtain ⟨v, hv, h'⟩ := mem_secondCoboundaries.1 <| hK n (max m (l + 1)) (l - j) (x - y) <|
        mem_cocycles.2 ⟨sub_mem (weight_le (le_max_left _ _) hx.1)
          (weight_le (le_max_right _ _) hy), h⟩
      refine ⟨y + v, add_mem hy (weight_le (by omega) (mem_cocycles.1 hv).1), ?_⟩
      rwa [← map_sub, sub_sub, sub_sub] at h'
  obtain ⟨y, hy, h⟩ := step (l - k).toNat
  obtain ⟨z, hz, h'⟩ := hk (min k l) (min_le_left _ _) (n + 1) _ (weight_le (by omega) h) (K.d_d _)
  rw [add_sub_cancel_right] at hz
  exact ⟨y + z, add_mem hy (weight_le (by omega) hz), by rw [map_add, h', map_sub, add_sub_cancel]⟩

/-- The **cone** of a map of complexes with weight filtrations.  The elements of `K` have one degree
less in it and one weight more, so the map is a part of the differential of the first page. -/
def cone (f : Hom K L) : FilteredComplex.{max u v} where
  carrier := K × L
  d := (-K.d.comp (AddMonoidHom.fst K L)).prod
    (f.toFun.comp (AddMonoidHom.fst K L) + L.d.comp (AddMonoidHom.snd K L))
  weight n m := (K.weight (n + 1) (m - 1)).prod (L.weight n m)
  d_d x := Prod.ext (by simp [K.d_d]) (by simp [L.d_d, f.map_d'])
  monotone_weight n m m' h := AddSubgroup.prod_mono (weight_le (by omega)) (weight_le h)
  d_mem hx := AddSubgroup.mem_prod.2 ⟨neg_mem (K.d_mem hx.1),
    add_mem (weight_le (by omega) (f.map_mem hx.1)) (L.d_mem hx.2)⟩

namespace Hom

variable {f : Hom K L}

/-- The differential of the cone. -/
theorem cone_d_apply (x : K) (y : L) : (cone f).d (x, y) = (-K.d x, f x + L.d y) := rfl

/-- The weights of the elements of the cone. -/
theorem mem_cone_weight {x : K} {y : L} :
    (x, y) ∈ (cone f).weight n m ↔ x ∈ K.weight (n + 1) (m - 1) ∧ y ∈ L.weight n m := Iff.rfl

/-- **Strictness**: if the weight spectral sequence of the cone of `f` degenerates and the image of
a cocycle is of weight at most `m` up to a differential, then it is up to a differential the image
of a cocycle of weight at most `m`. -/
theorem exists_weight_of_isDegenerate (hf : (cone f).IsDegenerate) (h : (cone f).IsAcyclicBelow)
    {k k' : ℤ} {x : K} (hx : x ∈ K.weight (n + 1) k) (hdx : K.d x = 0) {z : L}
    (hz : z ∈ L.weight n k') (hxz : f x - L.d z ∈ L.weight (n + 1) m) :
    ∃ y ∈ K.weight (n + 1) m, K.d y = 0 ∧ ∃ z, f x - f y = L.d z := by
  have hc : (x, -z) ∈ (cone f).weight n (max (k + 1) k') := mem_cone_weight.2
    ⟨weight_le (by omega) hx, neg_mem (weight_le (le_max_right _ _) hz)⟩
  obtain ⟨⟨y, w⟩, hy, h'⟩ := hf.exists_d_eq h (l := m) <| mem_cocycles.2 ⟨hc, by
    rw [cone_d_apply, hdx, map_neg, ← sub_eq_add_neg]
    exact mem_cone_weight.2 ⟨by simp, hxz⟩⟩
  have h₁ : -K.d y = -K.d x := congrArg Prod.fst h'
  have h₂ : f y + L.d w = f x + L.d (-z) := congrArg Prod.snd h'
  refine ⟨y, weight_le (by omega) (mem_cone_weight.1 hy).1, by rw [neg_inj.1 h₁, hdx], z + w, ?_⟩
  rw [eq_sub_of_add_eq h₂, map_neg, map_add]
  abel

end Hom

end FurtherNotions.DeligneWeight.FilteredComplex
