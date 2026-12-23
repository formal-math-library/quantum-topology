import Canon.Lemmas.CombinatorialMap.GenusZeroGluing

/-!
# Labelling the vertices of a combinatorial map

A function `base` on the darts labels the cycles of the rotation `σ` when two darts have the
same label exactly if they lie on one cycle (`CombinatorialMapB.IsCycleLabelling`): the label of
a dart is the name of its vertex. The labelling follows the rotation through the surgeries of
`Canon/Lemmas/CombinatorialMap/GenusZeroGluing.lean`:

* `CombinatorialMapB.IsCycleLabelling.mul_swap_update`: a dart that is alone at its vertex is
  placed after a dart `x` and takes the label of `x`;
* `CombinatorialMapB.IsCycleLabelling.mul_swap_inv_update`: a dart is taken out of its vertex and
  gets a label that no dart has;
* `CombinatorialMapB.IsCycleLabelling.update`: a dart that is alone at its vertex gets a label
  that no dart has.
-/

namespace CombinatorialMapB

open Equiv

variable {D W : Type*}

/-- The function `base` labels the cycles of `σ`: it is constant along `σ`, and two darts with
the same label lie on one cycle. -/
def IsCycleLabelling (σ : Perm D) (base : D → W) : Prop :=
  (∀ d, base (σ d) = base d) ∧ ∀ d d', base d = base d' → σ.SameCycle d d'

/-- The inverse of the rotation keeps the label. -/
theorem IsCycleLabelling.base_inv {σ : Perm D} {base : D → W} (h : IsCycleLabelling σ base)
    (d : D) : base (σ⁻¹ d) = base d := by
  have h1 := h.1 (σ⁻¹ d)
  rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- A dart whose label no other dart has is fixed by the rotation. -/
theorem IsCycleLabelling.apply_eq_self {σ : Perm D} {base : D → W} (h : IsCycleLabelling σ base)
    {y : D} (hy : ∀ d, base d = base y → d = y) : σ y = y :=
  hy (σ y) (h.1 y)

variable [DecidableEq D]

/-- **Gluing a dart into a vertex.** Let `y` be a dart whose label no other dart has, and `x`
another dart. Placing `y` after `x` in the rotation and giving it the label of `x` is a
labelling of the cycles of the new rotation. -/
theorem IsCycleLabelling.mul_swap_update {σ : Perm D} {base : D → W}
    (h : IsCycleLabelling σ base) {x y : D} (hy : ∀ d, base d = base y → d = y) (hxy : x ≠ y) :
    IsCycleLabelling (σ * swap x y) (Function.update base y (base x)) := by
  have hσy : σ y = y := h.apply_eq_self hy
  have hxy' : (σ * swap x y).SameCycle x y :=
    ⟨1, by rw [zpow_one, Perm.mul_swap_apply_left, hσy]⟩
  refine ⟨fun d => ?_, fun d d' hdd' => ?_⟩
  · by_cases hdx : d = x
    · rw [hdx, Perm.mul_swap_apply_left, hσy, Function.update_self,
        Function.update_of_ne hxy]
    · by_cases hdy : d = y
      · have h1 : σ x ≠ y := fun h1 => hxy (σ.injective (h1.trans hσy.symm))
        rw [hdy, Perm.mul_swap_apply_right, Function.update_self, Function.update_of_ne h1, h.1]
      · have h1 : σ d ≠ y := fun h1 => hdy (σ.injective (h1.trans hσy.symm))
        rw [Perm.mul_swap_apply_of_ne_of_ne σ hdx hdy, Function.update_of_ne h1,
          Function.update_of_ne hdy, h.1]
  · have mono : ∀ {a b : D}, σ.SameCycle a b → (σ * swap x y).SameCycle a b := fun hab =>
      Perm.SameCycle.mul_swap_of_sameCycle_mul_swap hxy' hab
    by_cases hdy : d = y
    · by_cases hdy' : d' = y
      · rw [hdy, hdy']
      · rw [hdy, Function.update_self, Function.update_of_ne hdy'] at hdd'
        rw [hdy]
        exact hxy'.symm.trans (mono (h.2 x d' hdd'))
    · by_cases hdy' : d' = y
      · rw [hdy', Function.update_self, Function.update_of_ne hdy] at hdd'
        rw [hdy']
        exact (mono (h.2 d x hdd')).trans hxy'
      · rw [Function.update_of_ne hdy, Function.update_of_ne hdy'] at hdd'
        exact mono (h.2 d d' hdd')

/-- **Taking a dart out of its vertex.** Letting the rotation skip the dart `a` and giving `a`
a label that no dart has is a labelling of the cycles of the new rotation. -/
theorem IsCycleLabelling.mul_swap_inv_update {σ : Perm D} {base : D → W}
    (h : IsCycleLabelling σ base) (a : D) {l : W} (hl : ∀ d, base d ≠ l) :
    IsCycleLabelling (σ * swap (σ⁻¹ a) a) (Function.update base a l) := by
  have hfix : (σ * swap (σ⁻¹ a) a) a = a := mul_swap_inv_apply_self σ a
  refine ⟨fun d => ?_, fun d d' hdd' => ?_⟩
  · by_cases hda : d = a
    · rw [hda, hfix]
    · have h1 : (σ * swap (σ⁻¹ a) a) d ≠ a := fun h1 =>
        hda ((σ * swap (σ⁻¹ a) a).injective (h1.trans hfix.symm))
      rw [Function.update_of_ne h1, Function.update_of_ne hda]
      by_cases hdy : d = σ⁻¹ a
      · rw [hdy, Perm.mul_swap_apply_left, h.1, h.base_inv]
      · rw [Perm.mul_swap_apply_of_ne_of_ne σ hdy hda, h.1]
  · by_cases hda : d = a
    · by_cases hda' : d' = a
      · rw [hda, hda']
      · rw [hda, Function.update_self, Function.update_of_ne hda'] at hdd'
        exact absurd hdd'.symm (hl d')
    · by_cases hda' : d' = a
      · rw [hda', Function.update_self, Function.update_of_ne hda] at hdd'
        exact absurd hdd' (hl d)
      · rw [Function.update_of_ne hda, Function.update_of_ne hda'] at hdd'
        exact sameCycle_mul_swap_inv (h.2 d d' hdd') hda hda'

/-- **Renaming a vertex with one dart.** A dart whose label no other dart has may get any label
that no dart has. -/
theorem IsCycleLabelling.update {σ : Perm D} {base : D → W} (h : IsCycleLabelling σ base)
    {y : D} (hy : ∀ d, base d = base y → d = y) {l : W} (hl : ∀ d, base d ≠ l) :
    IsCycleLabelling σ (Function.update base y l) := by
  have hσy : σ y = y := h.apply_eq_self hy
  refine ⟨fun d => ?_, fun d d' hdd' => ?_⟩
  · by_cases hdy : d = y
    · rw [hdy, hσy]
    · have h1 : σ d ≠ y := fun h1 => hdy (σ.injective (h1.trans hσy.symm))
      rw [Function.update_of_ne h1, Function.update_of_ne hdy, h.1]
  · by_cases hdy : d = y
    · by_cases hdy' : d' = y
      · rw [hdy, hdy']
      · rw [hdy, Function.update_self, Function.update_of_ne hdy'] at hdd'
        exact absurd hdd'.symm (hl d')
    · by_cases hdy' : d' = y
      · rw [hdy', Function.update_self, Function.update_of_ne hdy] at hdd'
        exact absurd hdd' (hl d)
      · rw [Function.update_of_ne hdy, Function.update_of_ne hdy'] at hdd'
        exact h.2 d d' hdd'

end CombinatorialMapB
