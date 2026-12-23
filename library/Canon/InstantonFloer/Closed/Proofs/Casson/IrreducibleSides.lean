/-
Irreducibility of a critical connection of layers, read on the first side.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CriticalGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample

/-!
# Irreducible critical connections and irreducible tuples

A gauge transformation that fixes a connection, flat on an open set, commutes at a point with the
holonomies of the loops of the set at the point, and its real part is constant on a connected
manifold.  So the connection is irreducible when two of the holonomies do not commute.  Conversely,
if all of them commute, some unit quaternion other than `±1` commutes with all, and an extension of
it to a gauge transformation fixing the connection makes this one reducible.  For a critical
connection of layers the extension exists, as these connections are determined by their tuples on
the first side.

## Main results

* `FarTopology.InstantonClosed.Casson.isIrreducible_of_holonomyHom`: irreducible tuples of
  holonomies give irreducible connections.
* `FarTopology.InstantonClosed.Casson.isIrreducibleTuple_of_forall_exists_fixing`: the converse.
* `CollarLayers.IsLayerCritical.isIrreducible_iff_isIrreducibleTuple`: both for the first side of a
  collar.
-/

noncomputable section

open Set InstantonFloer.Closed
open Canon.CassonHeegaard (IsIrreducibleTuple isIrreducibleTuple_iff)
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : Form M} {X : Type} [TopologicalSpace X] {j : X → M}
  {τ : PathTransport X (unitary ℍ[ℝ])} {x₀ : X} {ι : Type*} {l : ι → FundamentalGroup X x₀}

/-- A gauge transformation fixing a connection, on a set where it is flat, commutes at the base
point with the holonomies. -/
theorem commute_holonomyHom_of_fixing (hA : IsConnection A) (hj : Continuous j) {O : Set M}
    (hO : IsOpen O) (hjO : ∀ x, j x ∈ O) (hflat : ∀ x ∈ O, ∀ b, starCurvature e A b x = 0)
    (hτ : IsFlatTransport e A j τ) {k : M → unitary ℍ[ℝ]}
    (hk : (fun y => (k y : ℍ[ℝ])) ∈ gaugeGroup M)
    (hfix : gaugeTransform e (fun y => (k y : ℍ[ℝ])) A = A) (c : FundamentalGroup X x₀) :
    Commute (k (j x₀)) (τ.holonomyHom x₀ c) := by
  have h := congrArg (fun ρ : PathTransport X (unitary ℍ[ℝ]) => ρ.holonomyHom x₀ c)
    (hτ.eq_gauge hA hA hj hO hjO hflat hflat hk.1.contMDiffOn (fun y _ b => by rw [hfix]) hτ)
  rw [PathTransport.holonomyHom_gauge, Function.comp_apply] at h
  rw [commute_iff_eq]
  conv_lhs => rw [h]
  group

/-- The real part of a gauge transformation fixing a connection is constant. -/
theorem re_eq_re_of_fixing [PreconnectedSpace M] (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hfix : gaugeTransform e g A = A) (x y : M) :
    (g x).re = (g y).re := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => g z + star (g z) :=
    hg.1.add (star_mem_gaugeGroup hg).1
  have hd : ∀ b z, e.deriv b (fun z => g z + star (g z)) z = 0 := fun b z => by
    have hm := mdifferentiableAt_of_mem_gaugeGroup hg z
    have h1 : e.deriv b g z = g z * A b z - A b z * g z := by
      have h := congrArg (g z * ·) (congrFun (congrFun hfix b) z)
      simp only [gaugeTransform, mul_add, inv_eq_star_of_mem_gaugeGroup hg, ← mul_assoc,
        mul_star_of_mem_gaugeGroup hg, one_mul] at h
      rw [← h]
      abel
    rw [e.deriv_fun_add b hm (mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hg) z),
      e.deriv_star b hm, h1, star_sub, star_mul, star_mul,
      show star (A b z) = -A b z from Quaternion.star_eq_neg.2 ((hA b).2 z)]
    have hc : (g z + star (g z)) * A b z = A b z * (g z + star (g z)) := by
      rw [Quaternion.self_add_star']
      exact (Quaternion.coe_commute _ _).eq
    linear_combination (norm := noncomm_ring) hc
  have h2 : (g x + star (g x)).re = (g y + star (g y)).re :=
    congrArg (·.re) (eq_of_forall_deriv_eq_zero hs hd x y)
  simp only [Quaternion.re_add, Quaternion.re_star] at h2
  linarith

/-- **A connection, flat about the loops, with an irreducible tuple of holonomies is
irreducible.** -/
theorem isIrreducible_of_holonomyHom [PreconnectedSpace M] (hA : IsConnection A)
    (hj : Continuous j) {O : Set M} (hO : IsOpen O) (hjO : ∀ x, j x ∈ O)
    (hflat : ∀ x ∈ O, ∀ b, starCurvature e A b x = 0) (hτ : IsFlatTransport e A j τ)
    (hirr : IsIrreducibleTuple fun i => unitaryMatrix (τ.holonomyHom x₀ (l i))) :
    IsIrreducible e A := by
  intro g hg hfix
  obtain ⟨k, hk⟩ := exists_unitary_eq hg.2
  obtain rfl : g = fun y => (k y : ℍ[ℝ]) := funext fun y => (hk y).symm
  obtain ⟨i, i', hne⟩ := (isIrreducibleTuple_iff _).1 hirr
  have hq : ∀ n, unitaryMatrix (k (j x₀)) * unitaryMatrix (τ.holonomyHom x₀ (l n)) =
      unitaryMatrix (τ.holonomyHom x₀ (l n)) * unitaryMatrix (k (j x₀)) := fun n =>
    ((commute_holonomyHom_of_fixing hA hj hO hjO hflat hτ hg hfix (l n)).map unitaryMatrix).eq
  have hsign : (k (j x₀) : ℍ[ℝ]) = 1 ∨ (k (j x₀) : ℍ[ℝ]) = -1 := by
    by_contra! h
    exact hne (SU2Rep.su2_commute_of_commute_noncentral
      (fun h1 => h.1 (Quaternion.toMatrix_injective (h1.trans (map_one _).symm)))
      (fun h1 => h.2 (Quaternion.toMatrix_injective (h1.trans (by rw [map_neg, map_one]))))
      (hq i) (hq i'))
  have hval : ∀ (y : M) (s : ℝ), s = 1 ∨ s = -1 → (k (j x₀) : ℍ[ℝ]) = s → (k y : ℍ[ℝ]) = s :=
    fun y s hs h0 => by
    have hre : (k y : ℍ[ℝ]).re = s := by
      rw [re_eq_re_of_fixing hA hg hfix y (j x₀), h0, Quaternion.re_coe]
    have hn : Quaternion.normSq (k y : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hg.2 y, mul_one]
    rw [Quaternion.normSq_def', hre] at hn
    have h2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    ext <;> simp only [hre, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe] <;>
      nlinarith [sq_nonneg (k y : ℍ[ℝ]).imI, sq_nonneg (k y : ℍ[ℝ]).imJ,
        sq_nonneg (k y : ℍ[ℝ]).imK]
  rcases hsign with h | h
  · exact Or.inl (funext fun y => by simpa using hval y 1 (Or.inl rfl) (by simpa using h))
  · exact Or.inr (funext fun y => by simpa using hval y (-1) (Or.inr rfl) (by simpa using h))

/-- **Conversely**, when every unit quaternion commuting with the holonomies extends to a gauge
transformation fixing the connection, irreducibility makes the tuple irreducible. -/
theorem isIrreducibleTuple_of_forall_exists_fixing
    (hext : ∀ k : unitary ℍ[ℝ], (∀ i, Commute k (τ.holonomyHom x₀ (l i))) →
      ∃ g ∈ gaugeGroup M, gaugeTransform e g A = A ∧ g (j x₀) = k)
    (hA : IsIrreducible e A) :
    IsIrreducibleTuple fun i => unitaryMatrix (τ.holonomyHom x₀ (l i)) := by
  by_contra hne
  simp only [isIrreducibleTuple_iff, not_exists, not_not] at hne
  have hcom : ∀ i i', Commute (τ.holonomyHom x₀ (l i)) (τ.holonomyHom x₀ (l i')) := fun i i' =>
    (hne i i').of_map unitaryMatrix_injective
  obtain ⟨k, hk, hk1⟩ : ∃ k : unitary ℍ[ℝ], (∀ i, Commute k (τ.holonomyHom x₀ (l i))) ∧
      (k : ℍ[ℝ]) ≠ 1 ∧ (k : ℍ[ℝ]) ≠ -1 := by
    by_cases h : ∃ i, (τ.holonomyHom x₀ (l i) : ℍ[ℝ]) ≠ 1 ∧
        (τ.holonomyHom x₀ (l i) : ℍ[ℝ]) ≠ -1
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, hcom i, hi⟩
    · push Not at h
      obtain ⟨u, hre, hI, hJ, hK⟩ : ∃ u : ℍ[ℝ], u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 :=
        ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
      have hu : Quaternion.normSq u = 1 := by simp [Quaternion.normSq_def', hre, hI, hJ, hK]
      refine ⟨⟨u, Unitary.mem_iff.2 ⟨by simp [Quaternion.star_mul_self, hu],
        by simp [Quaternion.self_mul_star, hu]⟩⟩,
        fun i => Subtype.ext ?_, ?_, ?_⟩
      · by_cases h1 : (τ.holonomyHom x₀ (l i) : ℍ[ℝ]) = 1
        · simp [h1]
        · simp [h i h1]
      all_goals intro h1; simpa [hI] using congrArg (·.imI) h1
  obtain ⟨g, hg, hfix, hgk⟩ := hext k hk
  rcases hA g hg hfix with rfl | rfl
  · exact hk1.1 (by simpa using hgk.symm)
  · exact hk1.2 (by simpa using hgk.symm)

end General

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {g : ℕ} {C : CollarLayers o g}
  {e : OrientedFrame o'} {N : ℕ} {T : Fin N → SU2Rep.TwistCurve g} {s : Fin N → ℝ} {A : Form M}
  {τ : PathTransport ↥C.U (unitary ℍ[ℝ])}

/-- A critical connection of layers with irreducible tuple on the first side is irreducible. -/
theorem IsLayerCritical.isIrreducible_of_isIrreducibleTuple (hA : C.IsLayerCritical e T s A)
    (hτ : IsFlatTransport e A Subtype.val τ)
    (hirr : IsIrreducibleTuple (C.leftTuple τ)) : IsIrreducible e A := by
  have := C.preconnectedSpace
  exact isIrreducible_of_holonomyHom hA.1 continuous_subtype_val (C.isOpen_below one_half_pos)
    (fun x => Or.inl x.2) (fun _ hx => hA.starCurvature_eq_zero_below hx) hτ hirr

/-- **Irreducibility of a critical connection of layers** is that of its tuple on the first side,
when the loops of the second side come from the surface. -/
theorem IsLayerCritical.isIrreducible_iff_isIrreducibleTuple (hA : C.IsLayerCritical e T s A)
    (hτ : IsFlatTransport e A Subtype.val τ) (hV : Subgroup.closure (range C.rightWord) = ⊤) :
    IsIrreducible e A ↔ IsIrreducibleTuple (C.leftTuple τ) := by
  refine ⟨isIrreducibleTuple_of_forall_exists_fixing (j := Subtype.val) fun k hk => ?_,
    hA.isIrreducible_of_isIrreducibleTuple hτ⟩
  have hconj : C.leftTuple τ =
      fun i => unitaryMatrix k⁻¹ * C.leftTuple τ i * unitaryMatrix k := funext fun i => by
    simp only [leftTuple, ← map_mul]
    rw [mul_assoc, ← (hk i).eq, inv_mul_cancel_left]
  obtain ⟨G, hG, hGk, hGA⟩ := hA.exists_gaugeTransform_of_leftTuple hA hV hτ hτ k hconj
  exact ⟨_, hG, hGA.symm, congrArg Subtype.val hGk⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
