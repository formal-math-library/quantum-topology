import Canon.Lemmas.CombinatorialMap.Cycles

/-!
# Face potentials under surgery of a combinatorial map

A finite combinatorial map is a finite type `D` of darts with a permutation `σ` (the turn about
each vertex) and a fixed-point-free involution `α` (the two darts of each edge).  It has genus
zero exactly when every one-cycle is the coboundary of a function on faces
(`CombinatorialMapB.exists_face_potential`,
`CombinatorialMapB.euler_of_integer_cycles_coboundaries`).  This file names that property,
`CombinatorialMapB.HasPotentials`, and shows that it survives four operations on maps:

* `CombinatorialMapB.HasPotentials.sumCongr`: the disjoint union of two maps;
* `CombinatorialMapB.HasPotentials.mul_swap`: merging two vertices that lie in different
  connected pieces into one vertex;
* `CombinatorialMapB.HasPotentials.cut_pair`: cutting out two darts `x`, `y` that follow each
  other about a vertex, joining their former partners by one edge and leaving `x`, `y` as a
  vertex with one loop;
* `CombinatorialMapB.HasPotentials.of_injective`: passing to a union of connected pieces.

Together they give the planarity of diagrams obtained by placing two tangle diagrams side by side
and joining neighbouring end points.
-/

open Equiv

namespace CombinatorialMapB

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Every rational one-cycle of the map with turn `σ` and edge involution `α` is the coboundary of
a function on faces: if `z` changes sign under `α` and is orthogonal to the functions that are
constant around the vertices, then `z d = g d - g (α d)` for a function `g` that is constant
around the faces, the cycles of `σ * α`. -/
def HasPotentials (σ α : Perm D) : Prop :=
  ∀ z : D → ℚ, (∀ d, z (α d) = -z d) →
    (∀ u : D → ℚ, (∀ d, u (σ d) = u d) → ∑ d, u d * z d = 0) →
    ∃ g : D → ℚ, (∀ d, g (σ (α d)) = g d) ∧ ∀ d, z d = g d - g (α d)

/-- A map that satisfies Euler's formula `V + F = E + 2 c` has face potentials. -/
theorem hasPotentials_of_euler (σ α : Perm D) (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (euler : numOrbits ({σ} : Set (Perm D)) + numOrbits ({σ * α} : Set (Perm D)) =
      numOrbits ({α} : Set (Perm D)) + 2 * numOrbits ({σ, α} : Set (Perm D))) :
    HasPotentials σ α :=
  fun z hz hc => exists_face_potential σ α hα hα' euler z hz hc

/-- The disjoint union of two maps with face potentials has face potentials. -/
theorem HasPotentials.sumCongr {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁] [Fintype D₂]
    [DecidableEq D₂] {σ₁ α₁ : Perm D₁} {σ₂ α₂ : Perm D₂} (h₁ : HasPotentials σ₁ α₁)
    (h₂ : HasPotentials σ₂ α₂) :
    HasPotentials (Equiv.sumCongr σ₁ σ₂) (Equiv.sumCongr α₁ α₂) := by
  intro z hz hc
  obtain ⟨g₁, hg₁, hz₁⟩ := h₁ (fun d => z (Sum.inl d)) (fun d => hz (Sum.inl d)) (fun u hu => by
    have h := hc (Sum.elim u 0) (by rintro (d | d) <;> simp [hu])
    simpa [Fintype.sum_sum_type] using h)
  obtain ⟨g₂, hg₂, hz₂⟩ := h₂ (fun d => z (Sum.inr d)) (fun d => hz (Sum.inr d)) (fun u hu => by
    have h := hc (Sum.elim 0 u) (by rintro (d | d) <;> simp [hu])
    simpa [Fintype.sum_sum_type] using h)
  refine ⟨Sum.elim g₁ g₂, ?_, ?_⟩
  · rintro (d | d)
    · simpa using hg₁ d
    · simpa using hg₂ d
  · rintro (d | d)
    · simpa using hz₁ d
    · simpa using hz₂ d

/-- **Merging two vertices.**  Let `p` and `q` be darts of a map with face potentials that lie in
different connected pieces: some function `χ` that is constant around the vertices and along the
edges takes the value `1` at `p` and `0` at `q`.  Then the map in which the vertices of `p` and
`q` are merged into one, the darts of the vertex of `q` being placed after `p`, has face
potentials. -/
theorem HasPotentials.mul_swap {σ α : Perm D} (h : HasPotentials σ α) (hα : ∀ d, α (α d) = d)
    {p q : D} (χ : D → ℚ) (hχσ : ∀ d, χ (σ d) = χ d) (hχα : ∀ d, χ (α d) = χ d) (hp : χ p = 1)
    (hq : χ q = 0) : HasPotentials (σ * swap p q) α := by
  intro z hz hc
  -- the flow through a connected piece vanishes
  have hχz : ∑ d, χ d * z d = 0 := by
    have h1 : ∑ d, χ (α d) * z (α d) = ∑ d, χ d * z d := Equiv.sum_comp α fun d => χ d * z d
    have h2 : ∑ d, χ (α d) * z (α d) = -∑ d, χ d * z d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [hχα, hz]; ring
    linarith
  have hc' : ∀ u : D → ℚ, (∀ d, u (σ d) = u d) → ∑ d, u d * z d = 0 := by
    intro u hu
    have h1 := hc (fun d => u d - (u p - u q) * χ d) (by
      intro d
      rw [Perm.mul_apply]
      simp only [hu, hχσ]
      by_cases hdp : d = p
      · subst hdp
        rw [swap_apply_left, hp, hq]
        ring
      · by_cases hdq : d = q
        · subst hdq
          rw [swap_apply_right, hp, hq]
          ring
        · rw [swap_apply_of_ne_of_ne hdp hdq])
    have h2 : ∑ d, (u d - (u p - u q) * χ d) * z d =
        ∑ d, u d * z d - (u p - u q) * ∑ d, χ d * z d := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [h2, hχz] at h1
    linarith
  obtain ⟨g, hg, hzg⟩ := h z hz hc'
  refine ⟨fun d => g d + (g (α q) - g (α p)) * χ d, ?_, ?_⟩
  · intro d
    show g ((σ * swap p q) (α d)) + (g (α q) - g (α p)) * χ ((σ * swap p q) (α d)) =
      g d + (g (α q) - g (α p)) * χ d
    rw [Perm.mul_apply]
    by_cases hdp : α d = p
    · have hd : d = α p := by rw [← hdp, hα]
      have e1 : g (σ q) = g (α q) := by
        have := hg (α q)
        rwa [hα] at this
      rw [hdp, swap_apply_left, hχσ, hq, e1, hd, hχα, hp]
      ring
    · by_cases hdq : α d = q
      · have hd : d = α q := by rw [← hdq, hα]
        have e1 : g (σ p) = g (α p) := by
          have := hg (α p)
          rwa [hα] at this
        rw [hdq, swap_apply_right, hχσ, hp, e1, hd, hχα, hq]
        ring
      · rw [swap_apply_of_ne_of_ne hdp hdq, hg, hχσ, hχα]
  · intro d
    show z d = g d + (g (α q) - g (α p)) * χ d - (g (α d) + (g (α q) - g (α p)) * χ (α d))
    rw [hχα, hzg d]
    ring

/-- **Cutting out two neighbouring darts.**  Let `x` and `y` be darts of a map with face
potentials such that `y` follows `x` about a vertex, and let `w` be the dart before `x`.  In the
new map `x` and `y` are taken out of the turn about their vertex and form a vertex of their own,
with one loop joining them, and the former partners of `x` and `y` are joined by one edge; the
new edge involution `α'` is described by its values.  The new map has face potentials. -/
theorem HasPotentials.cut_pair {σ α α' : Perm D} (h : HasPotentials σ α)
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) {w x y : D} (hxy : x ≠ y) (hw : σ w = x)
    (hσ : σ x = y) (hx : α' x = y) (hy : α' y = x)
    (hpx : α x ≠ y → α' (α x) = α y) (hpy : α x ≠ y → α' (α y) = α x)
    (hrest : ∀ d, d ≠ x → d ≠ y → d ≠ α x → d ≠ α y → α' d = α d) :
    HasPotentials (σ * swap w y) α' := by
  intro z hz hc
  have hzy : z y = -z x := by rw [← hx, hz]
  have hαyx : α x = y → α y = x := fun e => by rw [← e, hα]
  have hαyx' : α x ≠ y → α y ≠ x := fun e e' => e (by rw [← e', hα])
  -- the one-cycle of the old map: the flow along the new edge is led through `x` and `y`
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℚ, (α x = y → c = -z x) ∧ (α x ≠ y → c = -z (α x) - z x) := by
    by_cases hA : α x = y
    · exact ⟨-z x, fun _ => rfl, fun e => absurd hA e⟩
    · exact ⟨-z (α x) - z x, fun e => absurd e hA, fun _ => rfl⟩
  obtain ⟨Z, hZx, hZy, hZo⟩ : ∃ Z : D → ℚ, Z x = z x + c ∧ Z y = -z x - c ∧
      ∀ d, d ≠ x → d ≠ y → Z d = z d := by
    refine ⟨fun d => if d = x then z x + c else if d = y then -z x - c else z d, ?_, ?_, ?_⟩
    · show (if x = x then z x + c else if x = y then -z x - c else z x) = z x + c
      rw [if_pos rfl]
    · show (if y = x then z x + c else if y = y then -z x - c else z y) = -z x - c
      rw [if_neg hxy.symm, if_pos rfl]
    · intro d h1 h2
      show (if d = x then z x + c else if d = y then -z x - c else z d) = z d
      rw [if_neg h1, if_neg h2]
  have hZα : ∀ d, Z (α d) = -Z d := by
    intro d
    by_cases hA : α x = y
    · have hA' := hαyx hA
      by_cases h1 : d = x
      · rw [h1, hA, hZy, hZx, hc0 hA]
        ring
      · by_cases h2 : d = y
        · rw [h2, hA', hZx, hZy, hc0 hA]
          ring
        · have h3 : α d ≠ x := fun e => h2 (by rw [← hA, ← e, hα])
          have h4 : α d ≠ y := fun e => h1 (by rw [← hA', ← e, hα])
          rw [hZo _ h3 h4, hZo _ h1 h2,
            ← hrest d h1 h2 (by rw [hA]; exact h2) (by rw [hA']; exact h1), hz]
    · have hA' := hαyx' hA
      have hzαy : z (α y) = -z (α x) := by rw [← hpx hA, hz]
      by_cases h1 : d = x
      · rw [h1, hZo _ (hα' x) hA, hZx, hc1 hA]
        ring
      · by_cases h2 : d = y
        · rw [h2, hZo _ hA' (hα' y), hZy, hc1 hA, hzαy]
          ring
        · by_cases h3 : d = α x
          · rw [h3, hα, hZx, hZo _ (hα' x) hA, hc1 hA]
            ring
          · by_cases h4 : d = α y
            · rw [h4, hα, hZy, hZo _ hA' (hα' y), hc1 hA, hzαy]
              ring
            · have h5 : α d ≠ x := fun e => h3 (by rw [← e, hα])
              have h6 : α d ≠ y := fun e => h4 (by rw [← e, hα])
              rw [hZo _ h5 h6, hZo _ h1 h2, ← hrest d h1 h2 h3 h4, hz]
  have hZc : ∀ u : D → ℚ, (∀ d, u (σ d) = u d) → ∑ d, u d * Z d = 0 := by
    intro u hu
    have hux : u y = u x := by rw [← hσ, hu]
    have huw : u w = u x := by rw [← hw, hu]
    have h1 := hc u (by
      intro d
      rw [Perm.mul_apply, hu]
      by_cases hdw : d = w
      · rw [hdw, swap_apply_left, hux, huw]
      · by_cases hdy : d = y
        · rw [hdy, swap_apply_right, huw, hux]
        · rw [swap_apply_of_ne_of_ne hdw hdy])
    have h2 : ∀ d, u d * Z d =
        u d * z d + (if d = x then u x * c else 0) - (if d = y then u y * c else 0) := by
      intro d
      by_cases e1 : d = x
      · rw [e1, hZx, if_pos rfl, if_neg hxy]
        ring
      · by_cases e2 : d = y
        · rw [e2, hZy, if_neg hxy.symm, if_pos rfl, hzy]
          ring
        · rw [hZo d e1 e2, if_neg e1, if_neg e2]
          ring
    rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), h1, hux]
    ring
  obtain ⟨g, hg, hZg⟩ := h Z hZα hZc
  -- the faces at `x` and `y`
  have F1 : g y = g (α x) := by
    have := hg (α x)
    rwa [hα, hσ] at this
  have F2 : g (σ y) = g (α y) := by
    have := hg (α y)
    rwa [hα] at this
  have F6 : g (σ y) = g x := by
    have e1 := hZg x
    have e2 := hZg y
    rw [hZx, ← F1] at e1
    rw [hZy, ← F2] at e2
    linarith
  have F7 : g (α y) = g x := by rw [← F2, F6]
  have P1 : ∀ d, d ≠ x → d ≠ y → g (α' d) = g (α d) := by
    intro d h1 h2
    by_cases h3 : d = α x
    · have hA : α x ≠ y := fun e => h2 (h3.trans e)
      rw [h3, hpx hA, hα, F7]
    · by_cases h4 : d = α y
      · have hA : α x ≠ y := fun e => h1 (by rw [h4, hαyx e])
        rw [h4, hpy hA, hα, F1]
      · rw [hrest d h1 h2 h3 h4]
  have P3 : ∀ d, d ≠ x → d ≠ y → g (σ (α' d)) = g (σ (α d)) := by
    intro d h1 h2
    by_cases h3 : d = α x
    · have hA : α x ≠ y := fun e => h2 (h3.trans e)
      rw [h3, hpx hA, hα, hg, hσ]
    · by_cases h4 : d = α y
      · have hA : α x ≠ y := fun e => h1 (by rw [h4, hαyx e])
        rw [h4, hpy hA, hα, hg, F6]
      · rw [hrest d h1 h2 h3 h4]
  refine ⟨fun d => if d = x then z x else if d = y then 0 else g d, ?_, ?_⟩
  · intro d
    show (if (σ * swap w y) (α' d) = x then z x else
      if (σ * swap w y) (α' d) = y then 0 else g ((σ * swap w y) (α' d))) =
        if d = x then z x else if d = y then 0 else g d
    by_cases h1 : d = x
    · have e : (σ * swap w y) (α' d) = x := by
        rw [h1, hx, Perm.mul_apply, swap_apply_right, hw]
      rw [e, if_pos rfl, if_pos h1]
    · by_cases h2 : d = y
      · have hxw : x ≠ w := fun e => hxy (by
          have e' := hw
          rw [← e, hσ] at e'
          exact e'.symm)
        have e : (σ * swap w y) (α' d) = y := by
          rw [h2, hy, Perm.mul_apply, swap_apply_of_ne_of_ne hxw hxy, hσ]
        rw [e, if_neg hxy.symm, if_pos rfl, if_neg h1, if_pos h2]
      · have h3 : α' d ≠ x := fun e => h2 (α'.injective (e.trans hy.symm))
        have h4 : α' d ≠ y := fun e => h1 (α'.injective (e.trans hx.symm))
        rw [if_neg h1, if_neg h2]
        by_cases h5 : α' d = w
        · have hwy : w ≠ y := h5 ▸ h4
          have e : (σ * swap w y) (α' d) = σ y := by
            rw [h5, Perm.mul_apply, swap_apply_left]
          have e1 : σ y ≠ x := fun e' => hwy (σ.injective (hw.trans e'.symm))
          have e2 : σ y ≠ y := fun e' => hxy (σ.injective (hσ.trans e'.symm))
          rw [e, if_neg e1, if_neg e2, F6, ← hg d, ← P3 d h1 h2, h5, hw]
        · have e : (σ * swap w y) (α' d) = σ (α' d) := by
            rw [Perm.mul_apply, swap_apply_of_ne_of_ne h5 h4]
          have e1 : σ (α' d) ≠ x := fun e' => h5 (σ.injective (e'.trans hw.symm))
          have e2 : σ (α' d) ≠ y := fun e' => h3 (σ.injective (e'.trans hσ.symm))
          rw [e, if_neg e1, if_neg e2, P3 d h1 h2, hg]
  · intro d
    show z d = (if d = x then z x else if d = y then 0 else g d) -
      (if α' d = x then z x else if α' d = y then 0 else g (α' d))
    by_cases h1 : d = x
    · rw [h1, hx, if_pos rfl, if_neg hxy.symm, if_pos rfl]
      ring
    · by_cases h2 : d = y
      · rw [h2, hy, if_neg hxy.symm, if_pos rfl, if_pos rfl, hzy]
        ring
      · have h3 : α' d ≠ x := fun e => h2 (α'.injective (e.trans hy.symm))
        have h4 : α' d ≠ y := fun e => h1 (α'.injective (e.trans hx.symm))
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, P1 d h1 h2, ← hZo d h1 h2, hZg d]

/-- **A union of connected pieces.**  If the darts `D'` of a map are embedded in the darts of a
map with face potentials, compatibly with the turns about the vertices and with the edges, then
the map on `D'` has face potentials. -/
theorem HasPotentials.of_injective {D' : Type*} [Fintype D'] [DecidableEq D'] {σ α : Perm D}
    {σ' α' : Perm D'} (h : HasPotentials σ α) (ι : D' → D) (hι : Function.Injective ι)
    (hσ : ∀ d, ι (σ' d) = σ (ι d)) (hα : ∀ d, ι (α' d) = α (ι d)) : HasPotentials σ' α' := by
  intro z hz hc
  have hext : ∀ d, Function.extend ι z 0 (ι d) = z d := fun d => hι.extend_apply z 0 d
  have hrange : ∀ d, d ∉ Set.range ι → α d ∉ Set.range ι := by
    rintro d hd ⟨d', hd'⟩
    apply hd
    refine ⟨α'.symm d', ?_⟩
    apply α.injective
    rw [← hα, Equiv.apply_symm_apply, hd']
  obtain ⟨g, hg, hzg⟩ := h (Function.extend ι z 0) (by
    intro d
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨d', rfl⟩ := hd
      rw [← hα, hext, hext, hz]
    · rw [Function.extend_apply' _ _ _ (hrange d hd), Function.extend_apply' _ _ _ hd]
      simp) (by
    intro u hu
    rw [← hc (fun d => u (ι d)) (fun d => by rw [hσ, hu])]
    symm
    apply Fintype.sum_of_injective ι hι
    · intro d hd
      rw [Function.extend_apply' _ _ _ hd]
      simp
    · intro d
      rw [hext])
  refine ⟨fun d => g (ι d), fun d => ?_, fun d => ?_⟩
  · show g (ι (σ' (α' d))) = g (ι d)
    rw [hσ, hα, hg]
  · show z d = g (ι d) - g (ι (α' d))
    rw [hα, ← hzg, hext]

end CombinatorialMapB
