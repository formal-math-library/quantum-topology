/-
The singular field of a triangulation of the circle.
-/
import Canon.Lemmas.Triangulation.CircleEdge

/-!
# The singular field of a triangulated circle

The singular field of a triangulation is the image, under the derivatives of the triangulation
within the closed simplices, of the vector field with components `y i * (∑ j, y j ^ 2 - y i)` on
the standard simplex.  On an edge of the standard simplex this field vanishes at the two vertices
and at the midpoint, and points from the vertices to the midpoint
(`UnitAddCircle.singularField_edgePoint`).

Let `T` be a triangulation of the circle `ℝ / ℤ` of class `C¹` on every closed simplex, and let
a vector field pointing everywhere in the direction of increasing angles agree with the singular
field of `T` on a set `A`.  Then every point `p` of `A` lies in the first half of an edge: there
are a vertex with a lift `v` in `[0, 1)` and a lift `q` of `p` between `v` and `v + 1` such that
the barycentres of all other simplices lie on the arc from `q` to `v + 1`
(`UnitAddCircle.exists_vertex_gap`).
-/

open Set Topology Metric
open scoped Manifold

namespace UnitAddCircle

open AbstractSimplicialComplex

attribute [local instance] UnitAddCircle.chartedSpace UnitAddCircle.isManifold

/-- The vector field with components `y i * (∑ j, y j ^ 2 - y i)` vanishes at the vertices of the
standard simplex. -/
theorem singularField_single {n : ℕ} (a : Fin n) :
    (fun i => (Pi.single a 1 : Fin n → ℝ) i *
      (∑ j, (Pi.single a 1 : Fin n → ℝ) j ^ 2 - (Pi.single a 1 : Fin n → ℝ) i)) = 0 := by
  funext i
  have hsum : ∑ j, (Pi.single a 1 : Fin n → ℝ) j ^ 2 = 1 := by
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
      norm_num
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      norm_num
    · intro h
      exact absurd (Finset.mem_univ a) h
  show (Pi.single a 1 : Fin n → ℝ) i *
    (∑ j, (Pi.single a 1 : Fin n → ℝ) j ^ 2 - (Pi.single a 1 : Fin n → ℝ) i) = 0
  rw [hsum]
  by_cases hi : i = a
  · subst hi
    rw [Pi.single_eq_same]
    ring
  · rw [Pi.single_eq_of_ne hi]
    ring

/-- The vector field with components `y i * (∑ j, y j ^ 2 - y i)`, at the point with parameter
`r` of an edge of the standard simplex, is `r (1 - r) (1 - 2 r)` times the direction of the
edge. -/
theorem singularField_edgePoint {n : ℕ} {a b : Fin n} (hab : a ≠ b) (r : ℝ) :
    (fun i => edgePoint a b r i * (∑ j, edgePoint a b r j ^ 2 - edgePoint a b r i)) =
      (r * (1 - r) * (1 - 2 * r)) • ((Pi.single b 1 : Fin n → ℝ) - Pi.single a 1) := by
  have hsum : ∑ j, edgePoint a b r j ^ 2 = (1 - r) ^ 2 + r ^ 2 := by
    rw [Fintype.sum_eq_add a b hab]
    · rw [edgePoint_apply, edgePoint_apply, Pi.single_eq_same, Pi.single_eq_same,
        Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm]
      ring
    · intro j hj
      rw [edgePoint_apply, Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2]
      ring
  funext i
  show edgePoint a b r i * (∑ j, edgePoint a b r j ^ 2 - edgePoint a b r i) = _
  rw [hsum, edgePoint_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hia : i = a
  · subst hia
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hab]
    ring
  · by_cases hib : i = b
    · subst hib
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hia]
      ring
    · rw [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
      ring

/-- Let a lift `f` to the line of the edge from `c` to `d` of a triangulation of the circle be
strictly monotone, and let `r` lie strictly between `0` and `1 / 2`.  Then the vertex `c` is the
class of some `v` and the point of the edge with parameter `r` the class of some `q`, with
`v < q < v + 1`, and every barycentre of a simplex other than the vertex `c` lies on the arc from
`q` to `v + 1`. -/
theorem exists_vertex_gap_of_strictMonoOn (T : TriangulationB UnitAddCircle)
    {c d : Fin T.numVertices} (hcd : c ≠ d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfT : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) = edgePoint c d τ ∧
        T.toHomeomorph y = ((f τ : ℝ) : UnitAddCircle))
    (hmono : StrictMonoOn f (Icc 0 1)) (hlt : f 1 - f 0 < 1) {r : ℝ} (hr0 : 0 < r)
    (hr2 : r < 1 / 2) :
    ∃ v q : ℝ, 0 ≤ v ∧ v < 1 ∧ v < q ∧ q < v + 1 ∧
      ((q : ℝ) : UnitAddCircle) = ((f r : ℝ) : UnitAddCircle) ∧
      (∃ y : T.complex.stdRealization,
        (∀ i, (y : Fin T.numVertices → ℝ) i =
          if i ∈ ({c} : Finset (Fin T.numVertices)) then
            ((({c} : Finset (Fin T.numVertices)).card : ℝ))⁻¹ else 0) ∧
          T.toHomeomorph y = ((v : ℝ) : UnitAddCircle)) ∧
      ∀ s ∈ T.complex.faces, ∀ x,
        (∃ y : T.complex.stdRealization,
          (∀ i, (y : Fin T.numVertices → ℝ) i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∧
            T.toHomeomorph y = x) →
        x = ((v : ℝ) : UnitAddCircle) ∨ x ∈ ((↑) : ℝ → UnitAddCircle) '' Ioo q (v + 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, by linarith⟩
  have hfr0 : f 0 < f r := hmono h0 hr hr0
  have hfr1 : f r < f 1 := hmono hr h1 (by linarith)
  have hk0 : ((⌊f 0⌋ : ℤ) : ℝ) ≤ f 0 := Int.floor_le _
  have hk1 : f 0 < ((⌊f 0⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hcoe : ∀ t : ℝ, ((t - ((⌊f 0⌋ : ℤ) : ℝ) : ℝ) : UnitAddCircle) =
      ((t : ℝ) : UnitAddCircle) := by
    intro t
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨⌊f 0⌋, by simp⟩
  refine ⟨f 0 - ((⌊f 0⌋ : ℤ) : ℝ), f r - ((⌊f 0⌋ : ℤ) : ℝ), by linarith, by linarith,
    by linarith, by linarith, hcoe _, ?_, ?_⟩
  · obtain ⟨y, hy, hyT⟩ := hfT 0 h0
    refine ⟨y, fun i => ?_, by rw [hyT, hcoe]⟩
    rw [hy, edgePoint_apply, Finset.card_singleton]
    by_cases hi : i = c
    · subst hi
      rw [if_pos (Finset.mem_singleton_self i), Pi.single_eq_same]
      norm_num
    · rw [if_neg (by rwa [Finset.mem_singleton]), Pi.single_eq_of_ne hi]
      ring
  · rintro s - x ⟨z, hz, rfl⟩
    by_cases hxv : T.toHomeomorph z = ((f 0 - ((⌊f 0⌋ : ℤ) : ℝ) : ℝ) : UnitAddCircle)
    · exact Or.inl hxv
    right
    obtain ⟨θ, hθ, hθz⟩ : ∃ θ ∈ Ico (f 0) (f 0 + 1),
        ((θ : ℝ) : UnitAddCircle) = T.toHomeomorph z := by
      have hmem : T.toHomeomorph z ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (f 0) (f 0 + 1) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ _
      exact hmem
    have hθ0 : f 0 ≠ θ := by
      intro h
      apply hxv
      rw [hcoe, h, hθz]
    have hθ0' : f 0 < θ := lt_of_le_of_ne hθ.1 hθ0
    refine ⟨θ - ((⌊f 0⌋ : ℤ) : ℝ), ⟨?_, by linarith [hθ.2]⟩, by rw [hcoe, hθz]⟩
    by_contra hcon
    have hθr : θ ≤ f r := by linarith
    obtain ⟨τ, hτ, hτθ⟩ : ∃ τ ∈ Icc (0 : ℝ) r, f τ = θ :=
      intermediate_value_Icc hr0.le (hf.mono (Icc_subset_Icc le_rfl hr.2)) ⟨hθ0'.le, hθr⟩
    have hτ0 : 0 < τ := by
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h] at hτθ
        exact absurd hτθ hθ0
      · exact h
    obtain ⟨y, hy, hyT⟩ := hfT τ ⟨hτ.1, by linarith [hτ.2]⟩
    have hyz : y = z := T.toHomeomorph.injective (by rw [hyT, hτθ, hθz])
    subst hyz
    have hzc := hz c
    rw [hy, edgePoint_apply, Pi.single_eq_same, Pi.single_eq_of_ne hcd, mul_one, mul_zero,
      add_zero] at hzc
    split_ifs at hzc with hcs
    · rcases Nat.lt_or_ge s.card 2 with h2 | h2
      · have h3 : s.card = 1 := by
          have := Finset.card_pos.mpr ⟨c, hcs⟩
          omega
        rw [h3] at hzc
        norm_num at hzc
        linarith
      · have h3 : ((s.card : ℝ))⁻¹ ≤ 2⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast h2)
        linarith [hτ.2]
    · linarith [hτ.2]

/-- On a `C¹` triangulation of the circle, let `p` be a point where a vector field pointing in
the direction of increasing angles is the singular field of the triangulation.  Then some vertex
is the class of `v` and `p` the class of `q`, with `v < q < v + 1`, and every barycentre of a
simplex other than this vertex lies on the arc from `q` to `v + 1`. -/
theorem exists_vertex_gap (T : TriangulationB UnitAddCircle)
    (hT : ∀ s ∈ T.complex.faces, ∃ g : (Fin T.numVertices → ℝ) → UnitAddCircle,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) 1 g (closedFace s))
    (u : ∀ x : UnitAddCircle, TangentSpace (𝓡 1) x)
    (hpos : ∀ x, 0 < (show EuclideanSpace ℝ (Fin 1) from u x) 0)
    {A : Set UnitAddCircle}
    (hcan : ∀ s ∈ T.complex.faces, ∀ g : (Fin T.numVertices → ℝ) → UnitAddCircle,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) →
      ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        T.toHomeomorph y ∈ A →
        ∀ L, HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) g (closedFace s) y L →
          u (T.toHomeomorph y) = L (fun i => (y : Fin T.numVertices → ℝ) i *
            (∑ j, (y : Fin T.numVertices → ℝ) j ^ 2 - (y : Fin T.numVertices → ℝ) i)))
    {p : UnitAddCircle} (hp : p ∈ A) :
    ∃ (a : Fin T.numVertices) (v q : ℝ), 0 ≤ v ∧ v < 1 ∧ v < q ∧ q < v + 1 ∧
      ((q : ℝ) : UnitAddCircle) = p ∧
      (∃ y : T.complex.stdRealization,
        (∀ i, (y : Fin T.numVertices → ℝ) i =
          if i ∈ ({a} : Finset (Fin T.numVertices)) then
            ((({a} : Finset (Fin T.numVertices)).card : ℝ))⁻¹ else 0) ∧
          T.toHomeomorph y = ((v : ℝ) : UnitAddCircle)) ∧
      ∀ s ∈ T.complex.faces, ∀ x,
        (∃ y : T.complex.stdRealization,
          (∀ i, (y : Fin T.numVertices → ℝ) i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∧
            T.toHomeomorph y = x) →
        x = ((v : ℝ) : UnitAddCircle) ∨ x ∈ ((↑) : ℝ → UnitAddCircle) '' Ioo q (v + 1) := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective p
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp y.2
  have hcard := card_le_two_of_mem_faces T hs
  obtain ⟨g, hg, hcd⟩ := hT s hs
  obtain ⟨L, hL⟩ : ∃ L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) g (closedFace s)
        (y : Fin T.numVertices → ℝ) L :=
    ⟨_, ((hcd _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt⟩
  have hval : (show EuclideanSpace ℝ (Fin 1) from u (T.toHomeomorph y)) =
      L (fun i => (y : Fin T.numVertices → ℝ) i *
        (∑ j, (y : Fin T.numVertices → ℝ) j ^ 2 - (y : Fin T.numVertices → ℝ) i)) :=
    hcan s hs g hg y hys hp L hL
  have hup := hpos (T.toHomeomorph y)
  rw [hval] at hup
  rcases Nat.lt_or_ge s.card 2 with h2 | h2
  · exfalso
    have h3 : s.card = 1 := by
      have := Finset.card_pos.mpr (T.nonempty_of_mem s hs)
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h3
    have hy : (y : Fin T.numVertices → ℝ) = Pi.single a 1 := by
      funext i
      by_cases hi : i = a
      · subst hi
        rw [Pi.single_eq_same]
        refine Eq.trans (Finset.sum_eq_single i (fun j _ hj => hys.2 j ?_) fun h => ?_).symm
          hys.1.2
        · rwa [Finset.mem_singleton]
        · exact absurd (Finset.mem_univ i) h
      · rw [Pi.single_eq_of_ne hi]
        exact hys.2 i (by rwa [Finset.mem_singleton])
    rw [hy, singularField_single, map_zero] at hup
    exact lt_irrefl _ hup
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (le_antisymm hcard h2)
  obtain ⟨hy, hr⟩ := eq_edgePoint_of_mem_closedFace hab hys
  obtain ⟨f, hf, hfT, hmono, habs⟩ := exists_edge_lift T hab hs
  have hfg : ∀ τ ∈ Icc (0 : ℝ) 1, g (edgePoint a b τ) = ((f τ : ℝ) : UnitAddCircle) := by
    intro τ hτ
    obtain ⟨y', hy', hyT'⟩ := hfT τ hτ
    rw [← hyT', ← hy']
    exact hg y' (hy' ▸ edgePoint_mem_closedFace a b hτ)
  have hpT : T.toHomeomorph y = ((f ((y : Fin T.numVertices → ℝ) b) : ℝ) : UnitAddCircle) := by
    obtain ⟨y', hy', hyT'⟩ := hfT _ hr
    rw [← hyT']
    exact congrArg _ (Subtype.ext (hy.trans hy'.symm))
  generalize (y : Fin T.numVertices → ℝ) b = r at hy hr hpT
  rw [hy] at hL hup
  have hD := hasDerivWithinAt_edge_lift hf hfg hr hL
  have hDeq := hD.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
  rw [singularField_edgePoint hab, map_smul] at hup
  have hup' : 0 < r * (1 - r) * (1 - 2 * r) * derivWithin f (Icc 0 1) r := by
    rw [hDeq]
    exact hup
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hup'
  have hr1 : r ≠ 1 := by
    rintro rfl
    simp at hup'
  have hr0' : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hr1' : r < 1 := lt_of_le_of_ne hr.2 hr1
  have hpos2 : 0 < r * (1 - r) := mul_pos hr0' (by linarith)
  rcases lt_trichotomy r (1 / 2) with hlt | heq | hgt
  · have hDpos : 0 < derivWithin f (Icc 0 1) r := by
      by_contra hneg
      rw [not_lt] at hneg
      have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hpos2.le (by linarith : (0 : ℝ) ≤ 1 - 2 * r)) hneg
      linarith
    have hm : StrictMonoOn f (Icc 0 1) := by
      rcases hmono with h | h
      · exact h
      · exact absurd h.antitoneOn.derivWithin_nonpos (not_le.mpr hDpos)
    obtain ⟨v, q, hv0, hv1, hvq, hqv, hq, hbar, hall⟩ :=
      exists_vertex_gap_of_strictMonoOn T hab hf hfT hm (by linarith [abs_lt.mp habs]) hr0' hlt
    exact ⟨a, v, q, hv0, hv1, hvq, hqv, hq.trans hpT.symm, hbar, hall⟩
  · exfalso
    rw [heq] at hup'
    norm_num at hup'
  · have hDneg : derivWithin f (Icc 0 1) r < 0 := by
      by_contra hneg
      rw [not_lt] at hneg
      have := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpos2.le (by linarith : 1 - 2 * r ≤ (0 : ℝ))) hneg
      linarith
    have hm : StrictAntiOn f (Icc 0 1) := by
      rcases hmono with h | h
      · exact absurd h.monotoneOn.derivWithin_nonneg (not_le.mpr hDneg)
      · exact h
    have hmaps : MapsTo (fun τ : ℝ => 1 - τ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    obtain ⟨v, q, hv0, hv1, hvq, hqv, hq, hbar, hall⟩ :=
      exists_vertex_gap_of_strictMonoOn T hab.symm (f := fun τ => f (1 - τ))
        (hf.comp (by fun_prop) hmaps)
        (fun τ hτ => by
          obtain ⟨y', hy', hyT'⟩ := hfT (1 - τ) (hmaps hτ)
          exact ⟨y', hy'.trans (edgePoint_one_sub a b τ), hyT'⟩)
        (fun τ hτ τ' hτ' h => hm (hmaps hτ') (hmaps hτ) (by linarith))
        (by
          show f (1 - 1) - f (1 - 0) < 1
          rw [sub_self, sub_zero]
          linarith [abs_lt.mp habs])
        (r := 1 - r) (by linarith) (by linarith)
    refine ⟨b, v, q, hv0, hv1, hvq, hqv, ?_, hbar, hall⟩
    rw [hq, hpT]
    show ((f (1 - (1 - r)) : ℝ) : UnitAddCircle) = _
    rw [sub_sub_cancel]

end UnitAddCircle
