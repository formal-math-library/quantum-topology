/-
Tests for the link presented by a planar grid diagram with numbered components.
-/
import Canon.Grid.NumberedLink
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Grid.Diagram.PresentsNumbered`

* Examples: the grid diagram of grid number two presents the unknot, both `O`s pointing to its
  only component; a grid diagram of grid number four presents the Hopf link, the `O`s of the
  columns `0` and `2` on its first circle and those of the columns `1` and `3` on the second; a
  grid diagram of grid number five presents the left-handed trefoil; every grid diagram presents
  a link for every numbering of its `O`s that numbers the components of the diagram one to one.
* Values and properties: the link is isotopic to a link of `ℝ³` whose component number `e i`
  passes through the centre of the square of the `O` of column `i`, and in a link in grid position
  no other component does; two `O`s have the same number exactly when they lie on the same
  component of the diagram; every component of the link carries an `O`; the `O`s with a given
  number are as many as the `O`s of a component of the diagram; the numbered link is unique up to
  isotopy; renumbering the components of the link changes the numbering accordingly; the two
  circles of a link presented by the diagram of the Hopf link have linking number `-1`.
* The other forms: forgetting the numbering gives `Grid.Diagram.Presents`; the numberings that
  fix given marked columns give `Grid.Diagram.PresentsAt`; for a knot the numbering says nothing.
* Non-examples: a numbering that separates two `O`s of one component, or that misses a component
  of the link; the diagram of the unknot does not present the trefoil and the diagram of the
  Hopf link does not present its mirror image, under any numbering; the empty diagram presents
  no link with a component.
-/

namespace Grid

namespace NumberedLinkSanity

open scoped Manifold ContDiff

variable {n l : ℕ}

/-! ### Examples -/

/-- Example: the grid diagram of grid number two with its `O`s on the diagonal and its `X`s on the
antidiagonal presents the unknot; both `O`s lie on its only component. -/
theorem presentsNumbered_unknot :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).PresentsNumbered ![0, 0] Knot.unknot.toSphere :=
  ⟨![0], (Diagram.presentsAt_toSphere Diagram.unknotTwo_bijective
    (Diagram.isGridCurve_gridLink _ _ Diagram.unknotTwo_injective)).of_isotopic
    Diagram.isotopic_gridLink_unknotTwo.toSphere, by decide⟩

/-- Example: the grid diagram of grid number four with the `O` of column `i` in row `i` and its `X`
in row `i + 2` presents the Hopf link `Knot.hopfLink`; the `O`s of the columns `0` and `2` lie on
its component number `0`, the circle `t ↦ (cos t, sin t, 0)`, and the `O`s of the columns `1` and
`3` on its component number `1`, the circle `t ↦ (1 + cos t, 0, sin t)`. -/
theorem presentsNumbered_hopfLink :
    (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsNumbered ![0, 1, 0, 1]
      Knot.hopfLink.toSphere :=
  ⟨![0, 1], (Diagram.presentsAt_toSphere Diagram.hopfFour_bijective
    (Diagram.isGridCurve_gridLink _ _ Diagram.hopfFour_injective)).of_isotopic
    Diagram.isotopic_gridLink_hopfFour.toSphere, by decide⟩

/-- Example: the grid diagram of grid number five with the `O` of column `i` in row `i` and its
`X` in row `i + 2` modulo `5` presents the left-handed trefoil; all five `O`s lie on its only
component. -/
theorem presentsNumbered_leftTrefoil :
    (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
      Diagram 5).PresentsNumbered (fun _ => 0) Knot.leftTrefoil.toSphere :=
  ⟨![0], Diagram.presentsAt_leftTrefoil, by decide⟩

/-! ### The numbering -/

/-- The `O` of the `k`-th marked column of a grid presentation lies on the `k`-th component: a
numbering that belongs to marked columns sends the `k`-th of them to `k`. -/
theorem numbering_marked {G : Diagram n} {marked : Fin l → Fin n} {e : Fin n → Fin l}
    (hm : Function.Injective (G.comp ∘ marked))
    (he : ∀ i, G.comp i = G.comp (marked (e i))) (k : Fin l) : e (marked k) = k :=
  hm (he (marked k)).symm

/-- Two `O`s have the same number if and only if they lie on the same component of the
diagram. -/
theorem numbering_eq_iff {G : Diagram n} {e : Fin n → Fin l}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) {i j : Fin n} : e i = e j ↔ G.comp i = G.comp j := by
  obtain ⟨marked, hK, he⟩ := h
  refine ⟨fun hij => by rw [he i, he j, hij], fun hij => hK.bijective.1 ?_⟩
  exact (he i).symm.trans (hij.trans (he j))

/-- Every component of the link carries an `O`: the numbering is onto. -/
theorem numbering_surjective {G : Diagram n} {e : Fin n → Fin l}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) : Function.Surjective e := by
  obtain ⟨marked, hK, he⟩ := h
  exact fun k => ⟨marked k, numbering_marked hK.bijective.1 he k⟩

/-- The `O`s that carry the same number as the `O` of column `i` are as many as the `O`s on the
component of the diagram through column `i`. -/
theorem card_numbering_eq {G : Diagram n} {e : Fin n → Fin l}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) (i : Fin n) :
    (Finset.univ.filter fun j => e j = e i).card = G.numO (G.comp i) := by
  rw [Diagram.numO, Diagram.columns]
  exact congrArg Finset.card (Finset.filter_congr fun j _ => numbering_eq_iff h)

/-- Example: every grid diagram presents a link, for every numbering of its `O`s by `0`, …,
`l - 1` that takes all these values and is constant exactly on the components of the diagram. -/
theorem exists_presentsNumbered (G : Diagram n) (e : Fin n → Fin l)
    (hs : Function.Surjective e) (he : ∀ i j, e i = e j ↔ G.comp i = G.comp j) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      G.PresentsNumbered e K := by
  choose marked hmarked using hs
  have hb : Function.Bijective (G.comp ∘ marked) := by
    refine ⟨fun k k' hkk => ?_, fun c => ?_⟩
    · rw [← hmarked k, ← hmarked k']
      exact (he _ _).2 hkk
    · obtain ⟨i, rfl⟩ := Quotient.exists_rep c
      exact ⟨e i, (he _ _).1 (hmarked (e i))⟩
  obtain ⟨K, hK⟩ := G.exists_presentsAt hb
  exact ⟨K, marked, hK, fun i => ((he _ _).1 (hmarked (e i))).symm⟩

/-! ### The geometric meaning of the numbering -/

/-- Value: the component number `e i` runs through the `O` of column `i`.  A link presented by `G`
with the numbering `e` is isotopic to a link of `ℝ³` whose component number `e i` passes through
the centre `(i + 1/2, O i + 1/2, 0)` of the square that carries the `O` of column `i`, for every
column `i`. -/
theorem presentsNumbered_exists_through_O {G : Diagram n} {e : Fin n → Fin l}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, L.toSphere.IsotopicB K ∧
      ∀ i : Fin n, ∃ s : ℝ, L (e i) s = !₂[((i : ℕ) : ℝ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 0] := by
  obtain ⟨marked, ⟨L, hL, hiso⟩, he⟩ := h
  refine ⟨L, hiso, fun i => ?_⟩
  obtain ⟨q, hq⟩ := G.comp_eq_comp_iff.1 (he i).symm
  have hk := hL.2 (e i)
  have h1 := hk.apply_odd q
  have h2 := hk.apply_two_odd (L.contMDiff' (e i)).continuous q
  rw [hq] at h1
  refine ⟨(2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (marked (e i))), ?_⟩
  ext j
  fin_cases j
  · simpa using h1.1
  · simpa using h1.2
  · simpa using h2

/-- No other component runs through that `O`: if a link of `ℝ³` is in grid position for `G`
through the columns `marked` and its `k`-th component passes through the centre of the square
that carries the `O` of column `i`, then the column `i` lies on the component of the diagram
through the column `marked k`.  So for a link in grid position the numbering is forced. -/
theorem comp_eq_of_isGridLink_through_O {G : Diagram n} {marked : Fin l → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hL : G.IsGridLink L marked)
    {k : Fin l} {i : Fin n} {s : ℝ}
    (hs : L k s = !₂[((i : ℕ) : ℝ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 0]) :
    G.comp i = G.comp (marked k) := by
  obtain ⟨k', hk'⟩ := hL.1.2 (G.comp i)
  obtain ⟨q, hq⟩ := G.comp_eq_comp_iff.1 hk'
  have h1 := (hL.2 k').apply_odd q
  have h2 := (hL.2 k').apply_two_odd (L.contMDiff' k').continuous q
  rw [hq] at h1
  have hs' : L k' ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (marked k'))) =
      !₂[((i : ℕ) : ℝ) + 1 / 2, (G.O i : ℕ) + 1 / 2, 0] := by
    ext j
    fin_cases j
    · simpa using h1.1
    · simpa using h1.2
    · simpa using h2
  have hkk : k = k' := (Diagram.injective_of_isGridCurve hL.1.1 hL.2
    (fun k => (L.contMDiff' k).continuous) (fun k => L.periodic k) (hs.trans hs'.symm)).1
  rw [hkk]
  exact hk'.symm

/-! ### The link is determined -/

/-- The numbered link presented by a grid diagram is unique up to isotopy: two links presented
by the same diagram with the same numbering of the `O`s are isotopic, with no renumbering of
their components. -/
theorem presentsNumbered_isotopic {G : Diagram n} {e : Fin n → Fin l}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) (h' : G.PresentsNumbered e K') : K.IsotopicB K' := by
  obtain ⟨marked, hK, he⟩ := h
  obtain ⟨marked', hK', he'⟩ := h'
  refine hK.isotopic_of_comp_eq hK' fun k => ?_
  rw [he' (marked k), numbering_marked hK.bijective.1 he k]

/-- A link isotopic to a link presented by a grid diagram is presented by it, with the same
numbering. -/
theorem presentsNumbered_of_isotopic {G : Diagram n} {e : Fin n → Fin l}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) (hK : K.IsotopicB K') : G.PresentsNumbered e K' := by
  obtain ⟨marked, h, he⟩ := h
  exact ⟨marked, h.of_isotopic hK, he⟩

/-- Renumbering the components of the link renumbers the `O`s: the `k`-th component of
`K.reindex σ` is the component number `σ k` of `K`, so an `O` on the component number `e i` of
`K` lies on the component number `σ⁻¹ (e i)` of `K.reindex σ`. -/
theorem presentsNumbered_reindex {G : Diagram n} {e : Fin n → Fin l}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) (σ : Equiv.Perm (Fin l)) :
    G.PresentsNumbered (σ.symm ∘ e) (K.reindex σ) := by
  obtain ⟨marked, h, he⟩ := h
  refine ⟨marked ∘ σ, h.reindex σ, fun i => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
  exact he i

/-! ### The other forms of the notion -/

/-- Forgetting the numbering: a link has a grid presentation, its components left unnumbered, if
and only if it has one for some numbering of the `O`s. -/
theorem presents_iff_exists_presentsNumbered {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.Presents K ↔ ∃ e : Fin n → Fin l, G.PresentsNumbered e K := by
  constructor
  · intro h
    obtain ⟨marked, h⟩ := Diagram.presents_iff_exists_presentsAt.1 h
    refine ⟨fun i => (Equiv.ofBijective _ h.bijective).symm (G.comp i), marked, h, fun i => ?_⟩
    exact ((Equiv.ofBijective _ h.bijective).apply_symm_apply (G.comp i)).symm
  · rintro ⟨e, marked, h, -⟩
    exact h.presents

/-- One `O` marked on each component: `G` presents `K` with the `k`-th component of `K` through
the `O` of the column `marked k` if and only if it presents `K` for a numbering of all the `O`s
that gives the number `k` to the `O` of the column `marked k`. -/
theorem presentsAt_iff_exists_presentsNumbered {G : Diagram n} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.PresentsAt marked K ↔
      ∃ e : Fin n → Fin l, G.PresentsNumbered e K ∧ ∀ k, e (marked k) = k := by
  constructor
  · intro h
    have he : ∀ i, G.comp i =
        G.comp (marked ((Equiv.ofBijective _ h.bijective).symm (G.comp i))) := fun i =>
      ((Equiv.ofBijective _ h.bijective).apply_symm_apply (G.comp i)).symm
    exact ⟨_, ⟨marked, h, he⟩, numbering_marked h.bijective.1 he⟩
  · rintro ⟨e, ⟨marked', h, he⟩, hk⟩
    have hc : ∀ k, G.comp (marked k) = G.comp (marked' k) := fun k => by
      rw [he (marked k), hk k]
    have hb : Function.Bijective (G.comp ∘ marked) := by
      have : G.comp ∘ marked = G.comp ∘ marked' := funext hc
      rw [this]
      exact h.bijective
    obtain ⟨K', hK'⟩ := G.exists_presentsAt hb
    exact hK'.of_isotopic (hK'.isotopic_of_comp_eq h hc)

/-- For a knot the numbering says nothing: a grid diagram presents a knot with a numbering of the
`O`s, all of which lie on the knot, if and only if it presents the knot. -/
theorem presentsNumbered_knot_iff {G : Diagram n} {e : Fin n → Fin 1}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    G.PresentsNumbered e K ↔ G.Presents K := by
  refine ⟨fun h => presents_iff_exists_presentsNumbered.2 ⟨e, h⟩, fun h => ?_⟩
  obtain ⟨e', h'⟩ := presents_iff_exists_presentsNumbered.1 h
  rwa [Subsingleton.elim e e']

/-! ### Values -/

/-- Value: the knots presented by the grid diagram of grid number two are exactly the unknots,
for its only numbering. -/
theorem presentsNumbered_unknot_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).PresentsNumbered ![0, 0] K ↔
      K.IsotopicB Knot.unknot.toSphere :=
  ⟨fun h => presentsNumbered_isotopic h presentsNumbered_unknot,
    fun h => presentsNumbered_of_isotopic presentsNumbered_unknot h.symm⟩

/-- Value: in a link presented by the grid diagram of the Hopf link, the circle through the `O`
of column `0` and the circle through the `O` of column `1` have linking number `-1`, whatever the
numbering.  The two squares of the picture cross twice, and at both crossings the vertical
segment passes over the horizontal one; with the vertical segments as underpasses the value would
be `1`. -/
theorem sphereLinkingNumber_of_presentsNumbered_hopf {e : Fin 4 → Fin 2}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsNumbered e K) :
    K.sphereLinkingNumber (e 0) (e 1) = -1 := by
  have h01 : e 0 ≠ e 1 := fun h0 => by
    have := (numbering_eq_iff h).1 h0
    revert this
    decide
  obtain ⟨σ, hσ⟩ := (presents_iff_exists_presentsNumbered.2 ⟨e, h⟩).equivalent
    (presents_iff_exists_presentsNumbered.2 ⟨_, presentsNumbered_hopfLink⟩)
  have h1 := hσ.sphereLinkingNumber_eq (σ.symm (e 0)) (σ.symm (e 1))
  rw [Knot.Link.sphereLinkingNumber_reindex, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_hopfLink fun e' => h01 (σ.symm.injective e')] at h1
  exact h1

/-! ### Non-examples -/

/-- Non-example: the `O`s of the columns `0` and `2` of the grid diagram of the Hopf link lie on
the same circle, so no link is presented with a numbering that separates them. -/
theorem not_presentsNumbered_hopf_split
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsNumbered ![0, 0, 1, 1] K := by
  intro h
  have h1 := (numbering_eq_iff h (i := 0) (j := 1)).1 rfl
  revert h1
  decide

/-- Non-example: a numbering that puts all the `O`s of the grid diagram of the Hopf link on one
circle misses the other circle, so no link with two components is presented with it. -/
theorem not_presentsNumbered_hopf_const
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsNumbered (fun _ => 0) K := by
  intro h
  obtain ⟨i, hi⟩ := numbering_surjective h 1
  exact absurd hi (by simp)

/-- Non-example: the grid diagram of grid number two does not present the trefoil, whatever the
numbering. -/
theorem not_presentsNumbered_leftTrefoil (e : Fin 2 → Fin 1) :
    ¬ (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2).PresentsNumbered e
      Knot.leftTrefoil.toSphere := by
  intro h
  have h1 : Knot.leftTrefoil.toSphere.IsotopicB Knot.unknot.toSphere :=
    presentsNumbered_unknot_iff.1 (by rwa [Subsingleton.elim ![0, 0] e])
  exact Knot.not_isotopic_leftTrefoil_unknot (Knot.Link.isotopic_toSphere_iff.1 h1)

/-- Non-example: the grid diagram of the Hopf link does not present the mirror image of that Hopf
link, whose two circles have linking number `1`, whatever the numbering. -/
theorem not_presentsNumbered_mirror_hopfLink (e : Fin 4 → Fin 2) :
    ¬ (⟨1, finRotate 4 ^ 2, by decide⟩ : Diagram 4).PresentsNumbered e
      Knot.hopfLink.mirror.toSphere := by
  intro h
  have h01 : e 0 ≠ e 1 := fun h0 => by
    have := (numbering_eq_iff h).1 h0
    revert this
    decide
  have h1 := sphereLinkingNumber_of_presentsNumbered_hopf h
  rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_mirror_hopfLink h01] at h1
  norm_num at h1

/-- The empty diagram, of grid number `0`, presents only links without components. -/
theorem eq_zero_of_presentsNumbered_zero {G : Diagram 0} {e : Fin 0 → Fin l}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsNumbered e K) : l = 0 := by
  by_contra hl
  obtain ⟨i, -⟩ := numbering_surjective h ⟨0, Nat.pos_of_ne_zero hl⟩
  exact i.elim0

end NumberedLinkSanity

end Grid
