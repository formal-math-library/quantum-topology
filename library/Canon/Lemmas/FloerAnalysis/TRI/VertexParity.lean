/-
Configurations of a triangle and a disc at one of its vertices are evenly many.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.TRI.VertexDisjoint

/-!
# Parity of configurations at the three vertices

A broken configuration is a vertex, a triangle and a disc, read in the coordinates that put the
vertex on top.  Two configurations at one vertex whose neighbourhoods meet arbitrarily near have
the same triangle and discs that differ by a translation; at two vertices the neighbourhoods are
apart.  So when each configuration can be glued and every sequence without limit breaks into one,
finitely many configurations, no two alike, are evenly many (Ozsváth and Szabó, proof of
Theorem 8.12).

## Main definitions

* `FloerAnalysis.IsVertexGluable`: gluing of one configuration.

## Main results

* `FloerAnalysis.eq_of_forall_vertexReading`: the coordinates of a vertex determine a map.
* `FloerAnalysis.exists_forall_not_isNearVertex_of_ne`: different triangles are apart.
* `FloerAnalysis.exists_forall_not_isNearVertex_configuration`: configurations that differ are
  apart.
* `FloerAnalysis.natCast_card_eq_zero_of_configurations`: the parity.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

/-- The automorphism that permutes the vertices is onto. -/
theorem surjective_vertexShift : Function.Surjective vertexShift := fun z =>
  ⟨vertexShift (vertexShift z), vertexShift_iterate_three z⟩

/-- The coordinates of a vertex determine a map of the disc. -/
theorem eq_of_forall_vertexReading {X : Type*} [TopologicalSpace X] [T2Space X] {k : Fin 3}
    {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : ∀ s t, u (vertexReading k s t) = u' (vertexReading k s t)) : u = u' := by
  have h' : u.comp ⟨_, vertexShift.continuous.iterate k.val⟩ =
      u'.comp ⟨_, vertexShift.continuous.iterate k.val⟩ := GLUB.eq_of_forall_stripPointIn h
  ext z
  obtain ⟨w, rfl⟩ := surjective_vertexShift.iterate k.val z
  exact DFunLike.congr_fun h' w

variable {σ X : Type*} [MetricSpace X]

/-- Neighbourhoods of configurations with different first pieces are apart. -/
theorem exists_forall_not_isNearVertex_of_ne {f₁ f₂ f₁' f₂' : σ → ℝ → X}
    (h : ∃ s t, f₁ s t ≠ f₁' s t) :
    ∃ ε > 0, ∀ u : σ → ℝ → X, ¬ (IsNearVertex f₁ f₂ ε u ∧ IsNearVertex f₁' f₂' ε u) := by
  obtain ⟨s, t, hne⟩ := h
  have hd : 0 < dist (f₁ s t) (f₁' s t) := dist_pos.2 hne
  set ε := min (dist (f₁ s t) (f₁' s t) / 2) (2 * |t| + 1)⁻¹
  have hε : 0 < ε := by positivity
  have hinv : 2 * |t| + 1 ≤ ε⁻¹ :=
    (inv_inv _).symm.trans_le (inv_anti₀ hε (min_le_right _ _))
  refine ⟨ε, hε, fun u ⟨⟨b, δ, hδ, hb, hu⟩, b', δ', hδ', hb', hu'⟩ => ?_⟩
  have h1 := hu s t
  have h2 := hu' s t
  simp only [GLUB.splice, zero_add, sub_zero] at h1 h2
  rw [if_pos (by linarith [le_abs_self t])] at h1 h2
  linarith [dist_triangle_left (f₁ s t) (f₁' s t) (u s t),
    min_le_left (dist (f₁ s t) (f₁' s t) / 2) (2 * |t| + 1)⁻¹]

variable {A : Type*} [TopologicalSpace A]

/-- The configuration of the triangle `U` and the disc `D` at the vertex `k` can be glued in the
space `A` of maps read by `ev`: there is a centre for the disc, and at every late time there is one
map of the space spliced there with centred disc, and only one. -/
def IsVertexGluable (ev : A → C(Metric.closedBall (0 : ℂ) 1, X)) (k : Fin 3)
    (U D : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ : A → ℝ → ℝ,
    GLUB.IsCentre (fun a s t => ev a (vertexReading k s t)) (fun s t => U (vertexReading k s t))
      (fun s t => D (GLUB.stripPointIn s t)) (fun _ b => b) Φ ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => ev a (vertexReading k s t)) ∧ Φ a T = 0) ∧
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => ev a (vertexReading k s t)) → Φ a T = 0 →
      GLUB.IsSplicedAt (fun s t => U (vertexReading k s t)) (fun s t => D (GLUB.stripPointIn s t))
        ε 0 T (fun s t => ev a' (vertexReading k s t)) → Φ a' T = 0 → a = a'

/-- A map of the disc in the coordinates of the strip. -/
theorem hasLimits_stripPointIn (D : C(Metric.closedBall (0 : ℂ) 1, X)) :
    GLUB.HasLimits (fun s t => D (GLUB.stripPointIn s t)) (D (vertexPoint 2))
      (D (vertexPoint 0)) :=
  hasLimits_vertexReading D 0

/-- **Configurations that differ are apart.**  Two configurations whose discs end where the maps of
the space do, and which do not agree up to a translation of the disc, have neighbourhoods in the
space that are apart. -/
theorem exists_forall_not_isNearVertex_configuration
    {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} {k k' : Fin 3}
    {U U' D D' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hU : ∃ s t, U (vertexReading k s t) ≠ U (vertexPoint (k - 1)))
    (hnode : D (vertexPoint 2) = U (vertexPoint k))
    (hnode' : D' (vertexPoint 2) = U' (vertexPoint k'))
    (hlast : ∀ a, ev a (vertexPoint k) = D (vertexPoint 0))
    (hlast' : ∀ a, ev a (vertexPoint k') = D' (vertexPoint 0))
    (hD : ∃ z z', D z ≠ D z') (hD' : ∃ z z', D' z ≠ D' z')
    (hne : k = k' → U = U' → D (vertexPoint 0) = D' (vertexPoint 0) →
      ¬ ∃ τ : ℝ, ∀ s t, D (GLUB.stripPointIn s t) = D' (GLUB.stripPointIn s (t - τ))) :
    ∃ ε > 0, ∀ a, ¬ (IsNearVertex (fun s t => U (vertexReading k s t))
        (fun s t => D (GLUB.stripPointIn s t)) ε (fun s t => ev a (vertexReading k s t)) ∧
      IsNearVertex (fun s t => U' (vertexReading k' s t))
        (fun s t => D' (GLUB.stripPointIn s t)) ε fun s t => ev a (vertexReading k' s t)) := by
  have hDne : ∀ {D : C(Metric.closedBall (0 : ℂ) 1, X)}, (∃ z z', D z ≠ D z') → ∀ c,
      ∃ s t, D (GLUB.stripPointIn s t) ≠ c := fun h c =>
    GLUB.exists_stripCurve_ne (e := id) Function.injective_id h c
  by_cases hk : k = k'
  swap
  · exact exists_forall_not_isNearVertex_vertexReading (Ne.symm hk) U (hDne hD' _)
  subst hk
  by_cases hsep : ∃ s t, U (vertexReading k s t) ≠ U' (vertexReading k s t)
  · obtain ⟨ε, hε, h⟩ := exists_forall_not_isNearVertex_of_ne
      (f₂ := fun s t => D (GLUB.stripPointIn s t))
      (f₂' := fun s t => D' (GLUB.stripPointIn s t)) hsep
    exact ⟨ε, hε, fun a => h fun s t => ev a (vertexReading k s t)⟩
  push Not at hsep
  obtain rfl : U = U' := eq_of_forall_vertexReading (k := k) hsep
  rcases isEmpty_or_nonempty A with hA' | ⟨⟨a⟩⟩
  · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
  have hends : D (vertexPoint 0) = D' (vertexPoint 0) := (hlast a).symm.trans (hlast' a)
  have hcU : ∀ s, Continuous fun t => U (vertexReading k s t) := fun s =>
    U.continuous.comp (f := fun t => vertexReading k s t) ((continuous_vertexReading k).comp
      (f := fun t : ℝ => (s, t)) (continuous_const.prodMk continuous_id))
  have hcD : ∀ s, Continuous fun t => D' (GLUB.stripPointIn s t) := fun s =>
    D'.continuous.comp (f := fun t => GLUB.stripPointIn s t) (GLUB.continuous_stripPointIn.comp
      (f := fun t : ℝ => (s, t)) (continuous_const.prodMk continuous_id))
  obtain ⟨ε, hε, h⟩ := GLUB.exists_forall_not_isNearBroken
    (f₁ := fun s t => U (vertexReading k s t)) (f₂ := fun s t => D (GLUB.stripPointIn s t))
    (f₁' := fun s t => U (vertexReading k s t)) (f₂' := fun s t => D' (GLUB.stripPointIn s t))
    (hasLimits_vertexReading U k) (hnode ▸ hasLimits_stripPointIn D)
    (hasLimits_vertexReading U k) (hnode' ▸ hends ▸ hasLimits_stripPointIn D')
    hU hU (hDne hD _) (hDne hD' _) hcU hcD fun hτ => hne rfl rfl hends hτ.2
  exact ⟨ε, hε, fun a ha => h ε hε le_rfl _ ⟨ha.1.isNearBroken, ha.2.isNearBroken⟩⟩

/-- **Parity at the vertices.**  Finitely many configurations, no two alike, each of which can be
glued and into one of which every sequence without limit breaks, are evenly many. -/
theorem natCast_card_eq_zero_of_configurations {ι : Type*} [Finite ι] [T2Space A]
    [SecondCountableTopology A] (hA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source)
    {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} (hev : Continuous ev) {k : ι → Fin 3}
    {U D : ι → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hU : ∀ i, ∃ s t, U i (vertexReading (k i) s t) ≠ U i (vertexPoint (k i - 1)))
    (hfirst : ∀ i a, ev a (vertexPoint (k i - 1)) = U i (vertexPoint (k i - 1)))
    (hnode : ∀ i, D i (vertexPoint 2) = U i (vertexPoint (k i)))
    (hlast : ∀ i a, ev a (vertexPoint (k i)) = D i (vertexPoint 0))
    (hD : ∀ i, ∃ z z', D i z ≠ D i z')
    (hinj : ∀ i j, k i = k j → U i = U j → D i (vertexPoint 0) = D j (vertexPoint 0) →
      (∃ τ : ℝ, ∀ s t, D i (GLUB.stripPointIn s t) = D j (GLUB.stripPointIn s (t - τ))) → i = j)
    (hglue : ∀ i, IsVertexGluable ev (k i) (U i) (D i))
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 p)) ∨
      ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => U i (vertexReading (k i) s t))
          (fun s t => D i (GLUB.stripPointIn s t)) ε
          fun s t => ev (w (φ n)) (vertexReading (k i) s t)) :
    (Nat.card ι : ZMod 2) = 0 := by
  choose Φ hΦ hex huniq using hglue
  have hDne : ∀ i c, ∃ s t, D i (GLUB.stripPointIn s t) ≠ c := fun i c =>
    GLUB.exists_stripCurve_ne (e := id) Function.injective_id (hD i) c
  have hcU : ∀ i, Continuous fun p : Icc (0 : ℝ) 1 × ℝ => U i (vertexReading (k i) p.1 p.2) :=
    fun i => (U i).continuous.comp (continuous_vertexReading _)
  have hcD : ∀ i, Continuous fun p : Icc (0 : ℝ) 1 × ℝ => D i (GLUB.stripPointIn p.1 p.2) :=
    fun i => (D i).continuous.comp GLUB.continuous_stripPointIn
  have hlimU : ∀ i, GLUB.HasLimits (fun s t => U i (vertexReading (k i) s t))
      (U i (vertexPoint (k i - 1))) (U i (vertexPoint (k i))) :=
    fun i => hasLimits_vertexReading (U i) (k i)
  have hlimD : ∀ i, GLUB.HasLimits (fun s t => D i (GLUB.stripPointIn s t))
      (U i (vertexPoint (k i))) (D i (vertexPoint 0)) :=
    fun i => hnode i ▸ hasLimits_stripPointIn (D i)
  exact natCast_card_eq_zero_of_vertex_gluing hA hev (π := fun i => vertexReading (k i))
    (f₁ := fun i s t => U i (vertexReading (k i) s t))
    (f₂ := fun i s t => D i (GLUB.stripPointIn s t))
    hlimU hlimD
    (fun i a => by
      rw [← hfirst i a, ← hlast i a]
      exact hasLimits_vertexReading (ev a) (k i))
    hU (fun i => hDne i _) hcU hcD hΦ hex huniq
    (fun i j hij => exists_forall_not_isNearVertex_configuration (hU i) (hnode i) (hnode j)
      (hlast i) (hlast j) (hD i) (hD j) fun hk hUU hends hτ => hij (hinj i j hk hUU hends hτ))
    hbreak

end FloerAnalysis
