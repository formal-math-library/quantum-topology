/-
Side functions of the lines over a simple loop.
-/
import Canon.Lemmas.Covering.Lines
import Canon.Lemmas.Covering.Separation

/-!
# The two sides of a line over a simple loop

Let `p : E → X` be a covering map with simply connected total space, `c` a simple loop of the
Hausdorff space `X`, and `s` a *collar coordinate* of the loop: a continuous function on an
open neighbourhood `W` of the loop whose zero set is the loop.

* `IsCoveringMap.exists_side_function_of_mem_lines`: every line `L` over the loop has a side
  function: a function with values `±1` on `E`, locally constant off `L`, which near `L` is the
  sign of the collar coordinate.
-/

open Set Filter Topology Pointwise Separation

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {c : ℝ → X}

/-- **The side function of a line.**  Let `c` be a simple loop of a Hausdorff space `X` with a
collar coordinate `s`, a continuous function on an open neighbourhood `W` of the loop whose
zero set is the loop, and let `L` be a line over `c` in a simply connected covering space `E`
of `X`.  There are a function `f` on `E` with values `±1` which is locally constant off `L`, and
an open neighbourhood `N` of `L` over `W`, in which the zero set of `s ∘ p` is `L`, such that
`f` is `1` at the points of `N` where `s ∘ p` is positive and `-1` where it is negative. -/
theorem exists_side_function_of_mem_lines [T2Space X] (hp : IsCoveringMap p)
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hc : Continuous c)
    (hper : ∀ t, c (t + 1) = c t) (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k)
    {W : Set X} (hW : IsOpen W) (hcW : range c ⊆ W) {s : X → ℝ} (hs : ContinuousOn s W)
    (hs0 : ∀ x ∈ W, s x = 0 ↔ x ∈ range c) {L : Set E} (hL : L ∈ lines p c) :
    ∃ (f : E → ℤˣ) (N : Set E), IsOpen N ∧ L ⊆ N ∧ N ⊆ p ⁻¹' W ∧
      (∀ x ∈ N, s (p x) = 0 ↔ x ∈ L) ∧ (∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) ∧
      (∀ x ∈ N, 0 < s (p x) → f x = 1) ∧ ∀ x ∈ N, s (p x) < 0 → f x = -1 := by
  obtain ⟨K, hK, hpK, rfl⟩ := hL
  have hLcl : IsClosed (range K) := hp.isClosed_range_of_lift hc hper hinj hK hpK
  have hcl : IsClosed (range c) := by
    have hP : Function.Periodic c 1 := hper
    rw [← hP.image_Icc one_pos 0]
    exact (isCompact_Icc.image hc).isClosed
  -- an open set around the line which contains no other point over the loop
  set V : Set E := interior {e | p e ∈ range c → e ∈ range K} with hV
  have hKV : range K ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (hp.eventually_mem_range_of_lift hc hper hinj hK hpK t)
  set N₀ : Set E := p ⁻¹' W ∩ ((p ⁻¹' range c)ᶜ ∪ V) with hN₀
  have hN₀open : IsOpen N₀ :=
    (hW.preimage hp.continuous).inter
      ((hcl.preimage hp.continuous).isOpen_compl.union isOpen_interior)
  have hKN₀ : range K ⊆ N₀ := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hcW ⟨t, (hpK t).symm⟩, Or.inr (hKV ⟨t, rfl⟩)⟩
  have hN₀K : ∀ x ∈ N₀, p x ∈ range c → x ∈ range K := by
    rintro x ⟨-, hx | hx⟩ hxc
    · exact absurd hxc hx
    · exact interior_subset hx hxc
  -- the path component of the line in this open set
  set N : Set E := pathComponentIn N₀ (K 0) with hN
  have hNN₀ : N ⊆ N₀ := pathComponentIn_subset
  have hKN : range K ⊆ N :=
    (isPathConnected_range hK).subset_pathComponentIn ⟨0, rfl⟩ hKN₀
  have hNW : N ⊆ p ⁻¹' W := fun x hx => (hNN₀ hx).1
  have hzero : ∀ x ∈ N, s (p x) = 0 ↔ x ∈ range K := by
    intro x hx
    rw [hs0 _ (hNW hx)]
    refine ⟨hN₀K x (hNN₀ hx), ?_⟩
    rintro ⟨t, rfl⟩
    exact ⟨t, (hpK t).symm⟩
  obtain ⟨f, hf, hfpos, hfneg⟩ := exists_side_function hLcl (hN₀open.pathComponentIn (K 0)) hKN
    (isPathConnected_pathComponentIn (hKN₀ ⟨0, rfl⟩)) (c := fun x => s (p x))
    (hs.comp hp.continuous.continuousOn hNW) hzero
  exact ⟨f, N, hN₀open.pathComponentIn (K 0), hKN, hNW, hzero, hf, hfpos, hfneg⟩

end IsCoveringMap
