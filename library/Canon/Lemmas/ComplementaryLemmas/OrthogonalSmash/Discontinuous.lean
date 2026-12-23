/-
A pairing of suspension spectra that is not continuous on ordinary products.
-/
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Suspension
import Mathlib.Topology.Category.TopCat.Adjunctions

/-!
# Discontinuous pairings of suspension spectra

For the discrete spaces `ℕ` and `ℕ → ℕ`, the pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ (a, b)` of the
suspension spectra is not continuous on the ordinary product of the levels `1`: a neighbourhood of
the basepoint of `S¹ ∧ A₊` may avoid arbitrarily large balls in the circles of the points of `A`.

## Main statements

* `not_continuous_pairing`: the general statement.
* `not_continuous_suspensionPairing`: the case of `ℕ` and `ℕ → ℕ`.
-/

open CategoryTheory OnePoint Topology

namespace ComplementaryLemmas.OrthogonalSmash

variable {A B C X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A neighbourhood of the basepoint `x₀` of `S¹ ∧ A₊` contains, in the circle of each `a ∈ A`, all
points beyond some radius. -/
theorem exists_radius {x₀ : X} {p : OnePoint (Fin 1 → ℝ) → A → X} (hp : ∀ a, Continuous (p · a))
    (hp₀ : ∀ a, p ∞ a = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) (a : A) :
    ∃ r : ℝ, ∀ t : ℝ, r < t → p (fun _ => t : Fin 1 → ℝ) a ∈ U := by
  obtain ⟨K, ⟨-, hK⟩, hKU⟩ := hasBasis_nhds_infty.mem_iff.1
    ((hp a).continuousAt.preimage_mem_nhds ((hp₀ a).symm ▸ hU))
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨r, fun t ht => hKU (Or.inl ⟨_, fun h => ?_, rfl⟩)⟩
  have h1 : ‖(fun _ => t : Fin 1 → ℝ)‖ ≤ r := by simpa using hr h
  exact absurd (((le_abs_self t).trans (norm_le_pi_norm (fun _ => t : Fin 1 → ℝ) 0)).trans h1)
    (not_le.2 ht)

/-- If `C` is discrete, the complement in `Sᵏ ∧ C₊` of the balls of radius `N c` in the spheres of
the points `c ∈ C` is open. -/
theorem isOpen_outside [TopologicalSpace C] [DiscreteTopology C] {k : ℕ} {z₀ : Z}
    {r : OnePoint (Fin k → ℝ) → C → Z} (hr₀ : ∀ c, r ∞ c = z₀)
    (hr : IsQuotientMap fun q : OnePoint (Fin k → ℝ) × (C ⊕ Unit) =>
      Sum.elim (r q.1) (fun _ => z₀) q.2)
    (hr' : Function.Injective fun q : Option ((Fin k → ℝ) × C) => q.elim z₀ fun q => r q.1 q.2)
    (N : C → ℕ) : IsOpen {z | ∀ (u : Fin k → ℝ) c, z = r u c → (N c : ℝ) < ‖u‖} := by
  refine hr.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 ?_)
  have : DiscreteTopology (C ⊕ Unit) := inferInstance
  have h₀ : ∀ (u : Fin k → ℝ) c, z₀ ≠ r u c := fun u c h =>
    Option.some_ne_none (u, c) (hr' (a₁ := Option.some (u, c)) (a₂ := none) h.symm)
  rintro ⟨v, c⟩ h
  rw [nhds_prod_eq, nhds_discrete (C ⊕ Unit), Filter.prod_pure]
  rcases c with c | c
  · have hs : IsOpen
        ((↑) '' Metric.closedBall (0 : Fin k → ℝ) (N c) : Set (OnePoint (Fin k → ℝ)))ᶜ :=
      (isClosed_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
    refine Filter.mem_map.2 (Filter.mem_of_superset (hs.mem_nhds ?_) ?_)
    · rintro ⟨u, hu, rfl⟩
      exact absurd (h u c rfl) (not_lt.2 (by simpa using hu))
    · intro w hw u c' e
      induction w using OnePoint.rec with
      | infty => exact (h₀ u c' ((hr₀ c).symm.trans e)).elim
      | coe w =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr' (a₁ := Option.some (w, c))
          (a₂ := Option.some (u, c')) e))
        exact not_le.1 fun hle => hw ⟨w, by simpa using hle, rfl⟩
  · exact Filter.mem_map.2 (Filter.univ_mem' fun w u c' e => (h₀ u c' e).elim)

/-- Let `X = S¹ ∧ A₊`, `Y = S¹ ∧ B₊` and `Z = S² ∧ C₊`, where `C` is discrete, and let `A`, `B`
contain copies of `ℕ` and `ℕ → ℕ`.  If the points `f a b ∈ C` are different enough, the pairing
`(v ∧ a, w ∧ b) ↦ (v, w) ∧ f a b` is not continuous on the ordinary product. -/
theorem not_continuous_pairing [TopologicalSpace C] [DiscreteTopology C] {x₀ : X} {y₀ : Y} {z₀ : Z}
    {p : OnePoint (Fin 1 → ℝ) → A → X} (hp : ∀ a, Continuous (p · a)) (hp₀ : ∀ a, p ∞ a = x₀)
    {q : OnePoint (Fin 1 → ℝ) → B → Y} (hq : ∀ b, Continuous (q · b)) (hq₀ : ∀ b, q ∞ b = y₀)
    {r : OnePoint (Fin 2 → ℝ) → C → Z} (hr₀ : ∀ c, r ∞ c = z₀)
    (hr : IsQuotientMap fun q : OnePoint (Fin 2 → ℝ) × (C ⊕ Unit) =>
      Sum.elim (r q.1) (fun _ => z₀) q.2)
    (hr' : Function.Injective fun q : Option ((Fin 2 → ℝ) × C) => q.elim z₀ fun q => r q.1 q.2)
    {f : A → B → C} {μ : X → Y → Z} (hμ₀ : μ x₀ y₀ = z₀)
    (hμ : ∀ (v w : Fin 1 → ℝ) a b, μ (p v a) (q w b) = r (Fin.append v w : Fin 2 → ℝ) (f a b))
    (i : ℕ → A) (j : (ℕ → ℕ) → B) {N : C → ℕ} (hN : ∀ a b, b a ≤ N (f (i a) (j b))) :
    ¬ Continuous fun z : X × Y => μ z.1 z.2 := by
  intro hc
  have h₀ : ∀ (u : Fin 2 → ℝ) c, z₀ ≠ r u c := fun u c h =>
    Option.some_ne_none (u, c) (hr' (a₁ := Option.some (u, c)) (a₂ := none) h.symm)
  have hW := (isOpen_outside hr₀ hr hr' N).preimage hc
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds (x := (x₀, y₀))
    fun u c e => (h₀ u c (hμ₀.symm.trans e)).elim)
  choose g hg using exists_radius hp hp₀ hU
  choose g' hg' using exists_radius hq hq₀ hV
  let b : ℕ → ℕ := fun a => ⌈max (g (i a) + 1) 0⌉₊ + a
  let a : ℕ := ⌈max (g' (j b) + 1) 0⌉₊
  have h1 := hg (i a) (max (g (i a) + 1) 0) ((lt_add_one _).trans_le (le_max_left _ _))
  have h2 := hg' (j b) (max (g' (j b) + 1) 0) ((lt_add_one _).trans_le (le_max_left _ _))
  refine absurd ((Nat.cast_le.2 (hN a b)).trans_lt (hUV (Set.mk_mem_prod h1 h2) _ _
    (hμ _ _ _ _))) (not_lt.2 ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun k => ?_))
  have h4 : (max (g (i a) + 1) 0 : ℝ) ≤ (b a : ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
  have h5 : (max (g' (j b) + 1) 0 : ℝ) ≤ (b a : ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _))
  refine Fin.addCases (m := 1) (n := 1) (fun k => ?_) (fun k => ?_) k
  · rw [Fin.append_left, Real.norm_of_nonneg (le_max_right _ _)]
    exact h4
  · rw [Fin.append_right, Real.norm_of_nonneg (le_max_right _ _)]
    exact h5

/-- For the discrete spaces `ℕ` and `ℕ → ℕ`, the pairing of the suspension spectra is not continuous
for the ordinary product topology. -/
theorem not_continuous_suspensionPairing :
    ¬ Continuous fun p : (suspension (TopCat.discrete.obj ℕ)).X 1 ×
      (suspension (TopCat.discrete.obj (ℕ → ℕ))).X 1 =>
        suspensionPairing Prod.mk 1 1 2 rfl p.1 p.2 := by
  have : DiscreteTopology (TopCat.discrete.obj ℕ) := ⟨rfl⟩
  have : DiscreteTopology (TopCat.discrete.obj (ℕ → ℕ)) := ⟨rfl⟩
  have hp : ∀ {A : Type} [TopologicalSpace A] (a : A),
      Continuous fun v : OnePoint (Fin 1 → ℝ) => point v a :=
    fun a => continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  exact not_continuous_pairing (C := TopCat.discrete.obj ℕ × TopCat.discrete.obj (ℕ → ℕ))
    hp (point_infty 1) hp (point_infty 1) (point_infty 2) (isQuotientMap_point 2)
    (bijective_point 2).1 (μ := suspensionPairing Prod.mk 1 1 2 rfl) rfl
    (fun v w a b => congrArg (point · (a, b)) (sphereSmash_coe rfl v w)) id id
    (N := fun c => c.2 c.1) fun _ _ => le_rfl

end ComplementaryLemmas.OrthogonalSmash
