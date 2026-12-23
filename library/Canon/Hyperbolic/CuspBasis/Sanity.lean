/-
Tests of cusp bases of complete hyperbolic 3-manifolds.
-/
import Canon.Hyperbolic.CuspBasis
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.PicardCuspBasis

/-!
# Cusp bases: tests

* A structure with a cusp basis has finite volume, its cusps have pairwise disjoint cusp
  neighbourhoods with compact complement, and the number of cusps is determined by the structure;
  the structures with a cusp basis without cusps are those on compact spaces.
* The orbit space of the congruence subgroup of level `2 + i` of the Picard group has a cusp basis
  with six cusps, and none with another number of cusps.
* Hyperbolic space itself, the rank one cusp and every structure of infinite volume have no cusp
  basis.
* The meridian and the longitude of a cusp are parabolic, commute and generate a free abelian
  group of rank two; meridians of different cusps are not conjugate in the group; the cusps may
  be renumbered and the basis of a cusp changed by an invertible integer matrix, but a pair that
  generates a proper subgroup of the group of a cusp is not a basis.
* The meridian and the longitude of a cusp generate the stabiliser of a horoball covering the
  cusp; with one cusp, the bases are exactly the pairs of generators of this group.
* The ends of a space with a cusp basis are disjoint closed copies of the product of a torus and
  a ray with compact complement, and the meridian and the longitude of a cusp are the covering
  transformations of the two circle factors of its torus.
-/

namespace Hyperbolic

open Complex Matrix

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-! ### Finite volume, compactness, cusp neighbourhoods, number of cusps -/

/-- A complete hyperbolic structure with a cusp basis has finite volume. -/
theorem CuspBasis.volume_lt_top {S : CompleteStructure X} {k : ℕ} (c : S.CuspBasis k) :
    S.volume < ⊤ := by
  obtain ⟨g, a, b, hab, hm, hl, -, K, hK, hcov⟩ := c.isCuspBasis
  exact S.volume_lt_top_of_cusps g a b c.meridian c.longitude hab hm hl hK hcov

/-- A structure of infinite volume, such as hyperbolic space itself, has no cusp basis, whatever
the number of cusps. -/
theorem isEmpty_cuspBasis_of_volume_eq_top (h : S.volume = ⊤) (k : ℕ) : IsEmpty (S.CuspBasis k) :=
  ⟨fun c => c.volume_lt_top.ne h⟩

/-- The structures with a cusp basis without cusps are the structures on compact spaces. -/
theorem nonempty_cuspBasis_zero_iff : Nonempty (S.CuspBasis 0) ↔ CompactSpace X := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨g, a, b, hab, hm, hl, -, K, hK, hcov⟩ := c.isCuspBasis
    refine S.compactSpace_of_forall_exists_mem hK fun p => ?_
    obtain ⟨γ, hγ, h⟩ := hcov p
    rcases h with h | h
    · exact ⟨γ, hγ, h⟩
    · obtain ⟨i, -⟩ := Set.mem_iUnion.1 h
      exact i.elim0
  · intro _
    obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
    exact ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, K, hK,
      fun p => (hcov p).imp fun γ h => ⟨h.1, Or.inl h.2⟩⟩⟩

/-- The cusps of a cusp basis have pairwise disjoint cusp neighbourhoods, which together with a
compact set cover the space. -/
theorem CuspBasis.exists_isCuspNeighbourhood {S : CompleteStructure X} {k : ℕ}
    (c : S.CuspBasis k) :
    ∃ (C : Fin k → Set X) (L : Set X), (∀ i, S.IsCuspNeighbourhood (C i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ IsCompact L ∧ L ∪ ⋃ i, C i = Set.univ := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  exact S.exists_isCuspNeighbourhood_of_cusps g a b c.meridian c.longitude hab hm hl hsep hK hcov

/-- The number of cusps is determined by the structure: two cusp bases of a complete hyperbolic
structure have the same number of cusps. -/
theorem CuspBasis.eq_of_cuspBasis {S : CompleteStructure X} {k k' : ℕ} (c : S.CuspBasis k)
    (c' : S.CuspBasis k') : k = k' := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  obtain ⟨g', a', b', hab', hm', hl', hsep', K', hK', hcov'⟩ := c'.isCuspBasis
  exact S.eq_of_cusps g a b c.meridian c.longitude hab hm hl hsep hK hcov
    g' a' b' c'.meridian c'.longitude hab' hm' hl' hsep' hK' hcov'

/-- A space with a cusp basis is compact exactly when the basis has no cusps: the cusp bases with
at least one cusp are those of the structures on noncompact spaces. -/
theorem CuspBasis.compactSpace_iff {S : CompleteStructure X} {k : ℕ} (c : S.CuspBasis k) :
    CompactSpace X ↔ k = 0 := by
  constructor
  · intro h
    obtain ⟨c₀⟩ := S.nonempty_cuspBasis_zero_iff.2 h
    exact c.eq_of_cuspBasis c₀
  · rintro rfl
    exact S.nonempty_cuspBasis_zero_iff.1 ⟨c⟩

/-! ### The group of a cusp -/

variable {S} {k : ℕ}

/-- The meridian and the longitude of a cusp commute. -/
theorem CuspBasis.commute (c : S.CuspBasis k) (i : Fin k) :
    Commute (c.meridian i) (c.longitude i) := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := c.isCuspBasis
  have h := commute_conj_translation (moebius (g i)) (a i) (b i)
  rw [← eq_conj_translation (hm i), ← eq_conj_translation (hl i)] at h
  exact Subtype.ext h.eq

/-- The meridian and the longitude of a cusp generate a free abelian group of rank two: a
product of powers of them is trivial only if both exponents vanish. -/
theorem CuspBasis.zpow_mul_zpow_eq_one (c : S.CuspBasis k) (i : Fin k) {x y : ℤ}
    (h : c.meridian i ^ x * c.longitude i ^ y = 1) : x = 0 ∧ y = 0 := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := c.isCuspBasis
  have h' : (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ x *
      (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ y = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  rw [eq_conj_translation (hm i), eq_conj_translation (hl i)] at h'
  exact zpow_mul_zpow_conj_translation_eq_one (hab i) _ x y h'

/-- The meridian of a cusp is not the identity. -/
theorem CuspBasis.meridian_ne_one (c : S.CuspBasis k) (i : Fin k) : c.meridian i ≠ 1 := fun h =>
  one_ne_zero (c.zpow_mul_zpow_eq_one i (x := 1) (y := 0) (by simp [h])).1

/-- The longitude of a cusp is not the identity. -/
theorem CuspBasis.longitude_ne_one (c : S.CuspBasis k) (i : Fin k) : c.longitude i ≠ 1 := fun h =>
  one_ne_zero (c.zpow_mul_zpow_eq_one i (x := 0) (y := 1) (by simp [h])).2

/-- The meridian of a cusp is not a power of its longitude. -/
theorem CuspBasis.meridian_ne_longitude_zpow (c : S.CuspBasis k) (i : Fin k) (n : ℤ) :
    c.meridian i ≠ c.longitude i ^ n := fun h =>
  one_ne_zero (c.zpow_mul_zpow_eq_one i (x := 1) (y := -n) (by simp [h])).1

end CompleteStructure

/-- An isometry that is the translation by `w` in the coordinate `g` moves the points of height
greater than `‖w‖ / ε` of this coordinate by less than `ε`. -/
theorem dist_apply_lt_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) {ε : ℝ} (hε : 0 < ε)
    {q : UpperHalfSpace} (hq : ‖w‖ / ε < q.t) : dist (g • q) (γ (g • q)) < ε := by
  have hq0 := q.t_pos
  have h3 := cosh_dist_smul_apply_of_shift h q
  have h4 : ‖w‖ / q.t < ε := by
    rw [div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hε] at hq
    linarith
  have h5 : Real.cosh (dist (g • q) (γ (g • q))) < Real.cosh ε := by
    rw [h3]
    have h6 : Complex.normSq w / (2 * q.t ^ 2) = (‖w‖ / q.t) ^ 2 / 2 := by
      rw [Complex.normSq_eq_norm_sq]
      field_simp
    rw [h6]
    have h7 : (‖w‖ / q.t) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ h4 (div_nonneg (norm_nonneg _) hq0.le) two_ne_zero
    have h8 : 1 + ε ^ 2 / 2 ≤ Real.cosh ε := one_add_sq_div_two_le_cosh hε.le
    linarith
  rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h5
  exact h5

/-- An isometry that conjugates an isometry which is a nontrivial translation in the coordinate
`g` to one which is a nontrivial translation in the coordinate `g'` maps a point of the horoball
with coordinate `g` into the horoball with coordinate `g'`. -/
theorem image_horoball_inter_horoball_nonempty_of_mul_eq_mul
    {g g' : SpecialLinearGroup (Fin 2) ℂ} {γ γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w w' : ℂ}
    (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h₁ : ∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w p)
    (h₂ : ∀ p, γ₂ (g' • p) = g' • UpperHalfSpace.shift w' p) (h : γ * γ₁ = γ₂ * γ) :
    (γ '' horoball g ∩ horoball g').Nonempty := by
  set ψ : UpperHalfSpace → UpperHalfSpace := fun p => g'⁻¹ • γ (g • p) with hψdef
  have hψ : ∀ p q, dist (ψ p) (ψ q) = dist p q := fun p q => by
    rw [hψdef, dist_smul, γ.dist_eq, dist_smul]
  have hint : ∀ p : UpperHalfSpace, ψ (UpperHalfSpace.mk (p.z + w) p.t p.t_pos) =
      UpperHalfSpace.mk ((ψ p).z + w') (ψ p).t (ψ p).t_pos := fun p => by
    have e : γ (γ₁ (g • p)) = γ₂ (γ (g • p)) := congrFun (congrArg DFunLike.coe h) (g • p)
    show g'⁻¹ • γ (g • UpperHalfSpace.shift w p) = UpperHalfSpace.shift w' (ψ p)
    rw [← h₁ p, e, ← smul_inv_smul g' (γ (g • p)), h₂, inv_smul_smul]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hn' : 0 < ‖w'‖ := norm_pos_iff.2 hw'
  set T : ℝ := 2 + ‖w‖ / ‖w'‖ with hT
  have hT1 : 1 < T := by
    have : 0 ≤ ‖w‖ / ‖w'‖ := div_nonneg hn.le hn'.le
    linarith
  set p : UpperHalfSpace := UpperHalfSpace.mk 0 T (by linarith) with hp
  have hscale := norm_mul_t_eq_of_conj_translation hψ hint p
  have hpt : p.t = T := rfl
  have hψt : 1 < (ψ p).t := by
    rw [hpt] at hscale
    have h1 : ‖w‖ < ‖w'‖ * T := by
      rw [hT, mul_add, mul_div_cancel₀ _ hn'.ne']
      linarith
    nlinarith
  refine ⟨γ (g • p), ⟨g • p, ⟨p, hT1, rfl⟩, rfl⟩, ψ p, hψt, ?_⟩
  show g' • g'⁻¹ • γ (g • p) = γ (g • p)
  exact smul_inv_smul g' _

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- The meridian and the longitude of a cusp are parabolic: they have no fixed point in `H³`,
but there are points that both of them move by less than any given positive distance. -/
theorem CuspBasis.exists_dist_apply_lt (c : S.CuspBasis k) (i : Fin k) :
    (∀ p, (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ≠ p) ∧
    (∀ p, (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ≠ p) ∧
    ∀ ε : ℝ, 0 < ε → ∃ p : UpperHalfSpace,
      dist p ((c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) < ε ∧
        dist p ((c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) < ε := by
  refine ⟨fun p h => c.meridian_ne_one i (Subtype.ext (S.free _ (c.meridian i).2 p h)),
    fun p h => c.longitude_ne_one i (Subtype.ext (S.free _ (c.longitude i).2 p h)),
    fun ε hε => ?_⟩
  obtain ⟨g, a, b, -, hm, hl, -⟩ := c.isCuspBasis
  set T : ℝ := max (‖a i‖ / ε) (‖b i‖ / ε) + 1 with hT
  have hT0 : 0 < T := by
    have : 0 ≤ ‖a i‖ / ε := div_nonneg (norm_nonneg _) hε.le
    have := le_max_left (‖a i‖ / ε) (‖b i‖ / ε)
    linarith
  refine ⟨g i • UpperHalfSpace.mk 0 T hT0, dist_apply_lt_of_shift (hm i) hε ?_,
    dist_apply_lt_of_shift (hl i) hε ?_⟩
  · show ‖a i‖ / ε < T
    have := le_max_left (‖a i‖ / ε) (‖b i‖ / ε)
    linarith
  · show ‖b i‖ / ε < T
    have := le_max_right (‖a i‖ / ε) (‖b i‖ / ε)
    linarith

/-- Different cusps have non-conjugate meridians: if an element of the group conjugates the
meridian of the `i`-th cusp to the meridian of the `j`-th cusp, then `i = j`. So no cusp is
listed twice. -/
theorem CuspBasis.eq_of_conj_meridian (c : S.CuspBasis k) {i j : Fin k} (γ : S.Γ)
    (h : γ * c.meridian i * γ⁻¹ = c.meridian j) : i = j := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, -⟩ := c.isCuspBasis
  have h' : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * c.meridian i = c.meridian j * γ := by
    have := congrArg Subtype.val h
    rw [← this]
    simp
  exact (hsep i j γ γ.2 (image_horoball_inter_horoball_nonempty_of_mul_eq_mul
    ((hab i).ne_zero 0) ((hab j).ne_zero 0) (hm i) (hm j) h')).1

/-- An element of the group that commutes with the meridian of a cusp is a product of powers of
the meridian and the longitude of this cusp: the group of a cusp is the centraliser of each of
its nontrivial elements. -/
theorem CuspBasis.mem_closure_of_commute_meridian (c : S.CuspBasis k) (i : Fin k) (γ : S.Γ)
    (h : Commute γ (c.meridian i)) : γ ∈ Subgroup.closure {c.meridian i, c.longitude i} := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, -⟩ := c.isCuspBasis
  have h' : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * c.meridian i = c.meridian i * γ :=
    congrArg Subtype.val h.eq
  have h2 := (hsep i i γ γ.2 (image_horoball_inter_horoball_nonempty_of_mul_eq_mul
    ((hab i).ne_zero 0) ((hab i).ne_zero 0) (hm i) (hm i) h')).2
  have h3 : Subgroup.closure {(c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} =
      (Subgroup.closure {c.meridian i, c.longitude i}).map S.Γ.subtype := by
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  rw [h3] at h2
  obtain ⟨δ, hδ, hδγ⟩ := h2
  have : δ = γ := Subtype.ext hδγ
  rwa [← this]

end CompleteStructure

/-- The group generated by two isometries that are the translations by `a` and `b` in the
coordinate `g` consists of the isometries that are the translations by `x a + y b`, with `x` and
`y` integers, in this coordinate. -/
theorem mem_closure_pair_iff_of_shift {m l γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ}
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p) :
    γ ∈ Subgroup.closure {m, l} ↔
      ∃ x y : ℤ, ∀ p, γ (g • p) = g • UpperHalfSpace.shift (x * a + y * b) p := by
  constructor
  · intro hγ
    have e1 := eq_conj_translation hm
    have e2 := eq_conj_translation hl
    rw [e1, e2] at hγ
    have key : Subgroup.closure {moebius g * translation a * (moebius g)⁻¹,
        moebius g * translation b * (moebius g)⁻¹} ≤
        (Subgroup.closure {translation a, translation b}).map
          (MulAut.conj (moebius g)).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨translation a, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
      · exact ⟨translation b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
    obtain ⟨τ, hτ, rfl⟩ := key hγ
    obtain ⟨x, y, rfl⟩ := mem_closure_pair_translation.1 hτ
    refine ⟨x, y, fun p => ?_⟩
    show (moebius g) (translation (x * a + y * b) ((moebius g)⁻¹ (moebius g p))) = _
    rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
    rfl
  · rintro ⟨x, y, h⟩
    have e : γ = m ^ x * l ^ y := by
      refine IsometryEquiv.ext fun q => ?_
      have hq : q = g • (g⁻¹ • q) := (smul_inv_smul g q).symm
      rw [hq, h, zpow_mul_zpow_apply_smul hm hl]
    rw [e]
    have h1 : m ∈ Subgroup.closure {m, l} := Subgroup.subset_closure (Set.mem_insert m {l})
    have h2 : l ∈ Subgroup.closure {m, l} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem m rfl)
    exact (Subgroup.closure {m, l}).mul_mem ((Subgroup.closure {m, l}).zpow_mem h1 x)
      ((Subgroup.closure {m, l}).zpow_mem h2 y)

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-! ### The ends of the space -/

/-- The ends of a space with a cusp basis are products of a torus and a ray, and the meridian
and the longitude of a cusp are the two circle factors of its torus. There are closed embeddings
`G i` of `S¹ × S¹ × [1, ∞)` into `X`, with pairwise disjoint images, such that the complement of
the images of `S¹ × S¹ × (1, ∞)` is compact, and continuous maps `P i` from `ℝ × ℝ × [1, ∞)` to
`H³` that lift the maps `G i` along the coverings `x ↦ e^{2πix}` of the circles and the
projection, such that going once around the first circle is the meridian and once around the
second the longitude: `P i (x + 1, y, t) = meridian i (P i (x, y, t))` and
`P i (x, y + 1, t) = longitude i (P i (x, y, t))`. -/
theorem CuspBasis.exists_isClosedEmbedding_ends [T2Space X] (c : S.CuspBasis k) :
    ∃ (G : Fin k → Circle × Circle × Set.Ici (1 : ℝ) → X)
      (P : Fin k → ℝ × ℝ × Set.Ici (1 : ℝ) → UpperHalfSpace),
      (∀ i, Topology.IsClosedEmbedding (G i)) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (G i)) ∧
      IsCompact (⋃ i, G i '' {x | (1 : ℝ) < x.2.2})ᶜ ∧
      (∀ i, Continuous (P i)) ∧
      (∀ i x y t, G i (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y), t) =
        S.proj (P i (x, y, t))) ∧
      (∀ i x y t, P i (x + 1, y, t) =
        (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P i (x, y, t))) ∧
      ∀ i x y t, P i (x, y + 1, t) =
        (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P i (x, y, t)) := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  set g' : Fin k → SpecialLinearGroup (Fin 2) ℂ := fun i => g i * dilationMatrix 2 two_pos
    with hg'
  have hm' : ∀ i p, (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' i • p) =
      g' i • UpperHalfSpace.shift (a i / (2 : ℝ)) p :=
    fun i p => apply_mul_dilationMatrix_smul (hm i) 2 two_pos p
  have hl' : ∀ i p, (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' i • p) =
      g' i • UpperHalfSpace.shift (b i / (2 : ℝ)) p :=
    fun i p => apply_mul_dilationMatrix_smul (hl i) 2 two_pos p
  have hab' : ∀ i, LinearIndependent ℝ ![a i / (2 : ℝ), b i / (2 : ℝ)] :=
    fun i => linearIndependent_pair_div (hab i) two_ne_zero
  have hmem : ∀ i (p : UpperHalfSpace), 1 ≤ p.t → g' i • p ∈ horoball (g i) := fun i p hp =>
    closedHoroball_mul_dilationMatrix_subset (g i) one_lt_two ⟨p, hp, rfl⟩
  have hinj : ∀ i (p q : UpperHalfSpace), 1 ≤ p.t → 1 ≤ q.t →
      S.proj (g' i • p) = S.proj (g' i • q) →
      ∃ m n : ℤ, q.z = p.z + (m * (a i / (2 : ℝ)) + n * (b i / (2 : ℝ))) ∧ q.t = p.t := by
    intro i p q hp hq hpq
    obtain ⟨γ, hγ, hγpq⟩ := S.proj_eq_iff_exists_mem.1 hpq
    have hne : (γ '' horoball (g i) ∩ horoball (g i)).Nonempty :=
      ⟨g' i • q, ⟨g' i • p, hmem i p hp, hγpq⟩, hmem i q hq⟩
    obtain ⟨-, hcl⟩ := hsep i i γ hγ hne
    obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_of_shift (hm' i) (hl' i)).1 hcl
    have h1 := hxy p
    rw [hγpq] at h1
    have h2 : q = UpperHalfSpace.shift (x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ))) p :=
      smul_left_cancel (g' i) h1
    exact ⟨x, y, by rw [h2]; rfl, by rw [h2]; rfl⟩
  choose G hG hrange hformula using fun i =>
    CompleteStructure.exists_isClosedEmbedding_torus_prod_Ici (S := S) (c.meridian i).2
      (c.longitude i).2 (hm' i) (hl' i) (hab' i) (hinj i)
  have hexp : ∀ u : Circle, ∃ x : ℝ, Circle.exp (2 * Real.pi * x) = u := fun u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ / (2 * Real.pi), by congr 1; field_simp⟩
  have himg : ∀ i, G i '' {x | (1 : ℝ) < x.2.2} = S.proj '' horoball (g' i) := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨u, v, t⟩, ht, rfl⟩
      obtain ⟨x, rfl⟩ := hexp u
      obtain ⟨y, rfl⟩ := hexp v
      rw [hformula i x y t]
      exact ⟨_, ⟨_, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp' : (1 : ℝ) < p.t := hp
      have hx : S.proj (g' i • p) ∈ Set.range (G i) := by
        rw [hrange i]
        exact ⟨_, ⟨p, hp'.le, rfl⟩, rfl⟩
      obtain ⟨⟨u, v, t⟩, hx⟩ := hx
      obtain ⟨x, rfl⟩ := hexp u
      obtain ⟨y, rfl⟩ := hexp v
      refine ⟨_, ?_, hx⟩
      rw [hformula i x y t] at hx
      obtain ⟨-, -, -, ht⟩ := hinj i (UpperHalfSpace.mk (x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ)))
        t (lt_of_lt_of_le one_pos t.2)) p t.2 hp'.le hx
      rw [ht] at hp'
      exact hp'
  set E : Fin k → Set UpperHalfSpace :=
    fun i => {p | ‖p.z‖ ≤ ‖a i‖ + ‖b i‖ ∧ p.t ∈ Set.Icc (1 : ℝ) 2} with hE
  have hEc : ∀ i, IsCompact (moebius (g i) '' E i) := fun i =>
    (isCompact_setOf_norm_z_le_and_t_mem_Icc _ one_pos 2).image (moebius (g i)).continuous
  refine ⟨G, fun i x => g' i • UpperHalfSpace.mk (x.1 * (a i / (2 : ℝ)) + x.2.1 * (b i / (2 : ℝ)))
    x.2.2 (lt_of_lt_of_le one_pos x.2.2.2), hG, fun i j hij => ?_, ?_, fun i => ?_, hformula,
    fun i x y t => ?_, fun i x y t => ?_⟩
  · show Disjoint (Set.range (G i)) (Set.range (G j))
    rw [hrange i, hrange j]
    refine (S.disjoint_proj_image fun γ hγ hne => hij (hsep i j γ hγ hne).1).mono
      (Set.image_mono ?_) (Set.image_mono ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem i p hp
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem j p hp
  · rw [Set.iUnion_congr himg]
    refine S.isCompact_compl_iUnion_proj_image (fun i => isOpen_horoball (g' i))
      (hK.union (isCompact_iUnion hEc)) fun p => ?_
    obtain ⟨γ, hγ, hp⟩ := hcov p
    rcases hp with hp | hp
    · exact ⟨γ, hγ, Or.inl (Or.inl hp)⟩
    · obtain ⟨i, q, hq, hqp⟩ := Set.mem_iUnion.1 hp
      have hqp' : γ p = g i • q := hqp.symm
      by_cases h2 : 2 < q.t
      · refine ⟨γ, hγ, Or.inr (Set.mem_iUnion.2 ⟨i, (dilationMatrix 2 two_pos)⁻¹ • q, ?_, ?_⟩)⟩
        · have h3 := dilationMatrix_smul_t 2 two_pos ((dilationMatrix 2 two_pos)⁻¹ • q)
          rw [smul_inv_smul] at h3
          show 1 < ((dilationMatrix 2 two_pos)⁻¹ • q).t
          linarith
        · show (g i * dilationMatrix 2 two_pos) • (dilationMatrix 2 two_pos)⁻¹ • q = γ p
          rw [mul_smul, smul_inv_smul, hqp']
      · rw [not_lt] at h2
        obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hab i) q.z
        have hδ : (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
            (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y) ∈ S.Γ :=
          S.Γ.mul_mem (S.Γ.zpow_mem (c.meridian i).2 _) (S.Γ.zpow_mem (c.longitude i).2 _)
        refine ⟨_, S.Γ.mul_mem hδ hγ, Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, ?_⟩))⟩
        show ((c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
            (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y)) (γ p) ∈ _
        rw [hqp', zpow_mul_zpow_apply_smul (hm i) (hl i)]
        refine ⟨UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q,
          ⟨?_, ⟨le_of_lt hq, h2⟩⟩, rfl⟩
        have e : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q).z =
            q.z - (x * a i + y * b i) := by
          show q.z + _ = _
          push_cast
          ring
        rw [e]
        exact hxy
  · exact (continuous_const_smul (g' i)).comp (Continuous.subtype_mk (by fun_prop) _)
  · show g' i • UpperHalfSpace.mk (((x + 1 : ℝ) : ℂ) * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ))) t _ =
      (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (g' i • UpperHalfSpace.mk (x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ))) t _)
    rw [hm' i]
    congr 1
    apply UpperHalfSpace.ext
    · show ((x + 1 : ℝ) : ℂ) * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ)) =
        x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ)) + a i / (2 : ℝ)
      push_cast
      ring
    · rfl
  · show g' i • UpperHalfSpace.mk (x * (a i / (2 : ℝ)) + ((y + 1 : ℝ) : ℂ) * (b i / (2 : ℝ))) t _ =
      (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (g' i • UpperHalfSpace.mk (x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ))) t _)
    rw [hl' i]
    congr 1
    apply UpperHalfSpace.ext
    · show x * (a i / (2 : ℝ)) + ((y + 1 : ℝ) : ℂ) * (b i / (2 : ℝ)) =
        x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ)) + b i / (2 : ℝ)
      push_cast
      ring
    · rfl

/-! ### Changes of a cusp basis -/

/-- The cusps of a cusp basis may be renumbered. -/
theorem CuspBasis.exists_reindex (c : S.CuspBasis k) (σ : Equiv.Perm (Fin k)) :
    ∃ c' : S.CuspBasis k, ∀ i,
      c'.meridian i = c.meridian (σ i) ∧ c'.longitude i = c.longitude (σ i) := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  refine ⟨⟨fun i => c.meridian (σ i), fun i => c.longitude (σ i), fun i => g (σ i),
    fun i => a (σ i), fun i => b (σ i), fun i => hab _, fun i => hm _, fun i => hl _, ?_, K, hK,
    ?_⟩, fun i => ⟨rfl, rfl⟩⟩
  · intro i j γ hγ h
    obtain ⟨hij, hmem⟩ := hsep (σ i) (σ j) γ hγ h
    exact ⟨σ.injective hij, hmem⟩
  · intro p
    obtain ⟨γ, hγ, h⟩ := hcov p
    refine ⟨γ, hγ, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      refine Or.inr (Set.mem_iUnion.2 ⟨σ.symm i, ?_⟩)
      show γ p ∈ horoball (g (σ (σ.symm i)))
      rw [Equiv.apply_symm_apply]
      exact hi

/-- The basis of each cusp may be changed by an integer matrix of determinant `1` or `-1`: with
`m` and `l` the meridian and the longitude of a cusp, `m ^ p * l ^ q` and `m ^ r * l ^ s` are the
meridian and the longitude of another cusp basis when `p s - q r = ± 1`. -/
theorem CuspBasis.exists_changeOfBasis (c : S.CuspBasis k) (p q r s : Fin k → ℤ)
    (h : ∀ i, p i * s i - q i * r i = 1 ∨ p i * s i - q i * r i = -1) :
    ∃ c' : S.CuspBasis k, ∀ i,
      c'.meridian i = c.meridian i ^ p i * c.longitude i ^ q i ∧
        c'.longitude i = c.meridian i ^ r i * c.longitude i ^ s i := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  have hm' : ∀ i pt, ((c.meridian i ^ p i * c.longitude i ^ q i : S.Γ) :
      UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • pt) =
      g i • UpperHalfSpace.shift (p i * a i + q i * b i) pt := fun i pt =>
    zpow_mul_zpow_apply_smul (hm i) (hl i) (p i) (q i) pt
  have hl' : ∀ i pt, ((c.meridian i ^ r i * c.longitude i ^ s i : S.Γ) :
      UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • pt) =
      g i • UpperHalfSpace.shift (r i * a i + s i * b i) pt := fun i pt =>
    zpow_mul_zpow_apply_smul (hm i) (hl i) (r i) (s i) pt
  refine ⟨⟨fun i => c.meridian i ^ p i * c.longitude i ^ q i,
    fun i => c.meridian i ^ r i * c.longitude i ^ s i, g, fun i => p i * a i + q i * b i,
    fun i => r i * a i + s i * b i, ?_, hm', hl', ?_, K, hK, hcov⟩, fun i => ⟨rfl, rfl⟩⟩
  · intro i
    have hi := hab i
    rw [LinearIndependent.pair_iff] at hi ⊢
    intro u v huv
    obtain ⟨h1, h2⟩ := hi (u * p i + v * r i) (u * q i + v * s i) (by
      simp only [Complex.real_smul] at huv ⊢
      push_cast
      linear_combination huv)
    have hu : u * ((p i : ℝ) * s i - q i * r i) = 0 := by
      linear_combination (s i : ℝ) * h1 - (r i : ℝ) * h2
    have hv : v * ((p i : ℝ) * s i - q i * r i) = 0 := by
      linear_combination (p i : ℝ) * h2 - (q i : ℝ) * h1
    have hd : (p i : ℝ) * s i - q i * r i ≠ 0 := by
      rcases h i with hd | hd
      · have : ((p i * s i - q i * r i : ℤ) : ℝ) = 1 := by rw [hd]; norm_num
        push_cast at this
        rw [this]
        norm_num
      · have : ((p i * s i - q i * r i : ℤ) : ℝ) = -1 := by rw [hd]; norm_num
        push_cast at this
        rw [this]
        norm_num
    exact ⟨(mul_eq_zero.1 hu).resolve_right hd, (mul_eq_zero.1 hv).resolve_right hd⟩
  · intro i j γ hγ hne
    obtain ⟨hij, hmem⟩ := hsep i j γ hγ hne
    refine ⟨hij, ?_⟩
    rw [mem_closure_pair_iff_of_shift (hm i) (hl i)] at hmem
    rw [mem_closure_pair_iff_of_shift (hm' i) (hl' i)]
    obtain ⟨x, y, hxy⟩ := hmem
    rcases h i with hd | hd
    · have hd' : (p i : ℂ) * s i - q i * r i = 1 := by exact_mod_cast hd
      refine ⟨x * s i - y * r i, -(x * q i) + y * p i, fun pt => ?_⟩
      rw [hxy]
      congr 2
      push_cast
      linear_combination (-(x : ℂ) * a i - y * b i) * hd'
    · have hd' : (p i : ℂ) * s i - q i * r i = -1 := by exact_mod_cast hd
      refine ⟨-(x * s i - y * r i), -(-(x * q i) + y * p i), fun pt => ?_⟩
      rw [hxy]
      congr 2
      push_cast
      linear_combination ((x : ℂ) * a i + y * b i) * hd'

/-- A pair that generates a proper subgroup of the group of a cusp is not a basis of it: the
square of the meridian of a cusp and its longitude are not the meridian and the longitude of a
cusp of any cusp basis. -/
theorem CuspBasis.not_exists_meridian_sq (c : S.CuspBasis k) (i : Fin k) :
    ¬ ∃ (k' : ℕ) (c' : S.CuspBasis k') (j : Fin k'),
      c'.meridian j = c.meridian i ^ 2 ∧ c'.longitude j = c.longitude i := by
  rintro ⟨k', c', j, hmj, hlj⟩
  obtain ⟨g, a, b, hab, hm, hl, hsep, -⟩ := c'.isCuspBasis
  have hsq : ∀ q, (c'.meridian j : UpperHalfSpace ≃ᵢ UpperHalfSpace) q =
      (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        ((c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) := fun q => by
    rw [hmj]
    rfl
  have hcomm : (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) * c'.meridian j =
      c'.meridian j * c.meridian i := by
    refine IsometryEquiv.ext fun q => ?_
    show (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        ((c'.meridian j : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) =
      (c'.meridian j : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        ((c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)
    rw [hsq, hsq]
  have hne := image_horoball_inter_horoball_nonempty_of_mul_eq_mul ((hab j).ne_zero 0)
    ((hab j).ne_zero 0) (hm j) (hm j) hcomm
  obtain ⟨-, hmem⟩ := hsep j j (c.meridian i) (c.meridian i).2 hne
  rw [mem_closure_pair_iff_of_shift (hm j) (hl j)] at hmem
  obtain ⟨x, y, hxy⟩ := hmem
  have h2 := hm j (UpperHalfSpace.mk 0 1 one_pos)
  rw [hsq, hxy, hxy] at h2
  have h3 := congrArg UpperHalfSpace.z (smul_left_cancel (g j) h2)
  have h4 : (2 * (x : ℂ) - 1) * a j + 2 * y * b j = 0 := by
    simp only [UpperHalfSpace.shift, UpperHalfSpace.mk_z] at h3
    linear_combination h3
  have hj := hab j
  rw [LinearIndependent.pair_iff] at hj
  obtain ⟨h5, -⟩ := hj (2 * x - 1) (2 * y) (by
    simp only [Complex.real_smul]
    push_cast
    linear_combination h4)
  have h6 : (2 * x - 1 : ℤ) = 0 := by exact_mod_cast h5
  omega

/-- A cusp basis may be conjugated, cusp by cusp, by Möbius transformations that belong to the
group: the conjugates of the meridians and the longitudes form a cusp basis again. -/
theorem CuspBasis.exists_conj (c : S.CuspBasis k) (A : Fin k → SpecialLinearGroup (Fin 2) ℂ)
    (hA : ∀ i, moebius (A i) ∈ S.Γ) :
    ∃ c' : S.CuspBasis k, ∀ i,
      (c'.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
          moebius (A i) * c.meridian i * (moebius (A i))⁻¹ ∧
        (c'.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
          moebius (A i) * c.longitude i * (moebius (A i))⁻¹ := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  have hconj : ∀ (i : Fin k) (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : ℂ),
      (∀ pt, δ (g i • pt) = g i • UpperHalfSpace.shift w pt) → ∀ pt,
      (moebius (A i) * δ * (moebius (A i))⁻¹) ((A i * g i) • pt) =
        (A i * g i) • UpperHalfSpace.shift w pt := fun i δ w hδ pt => by
    show moebius (A i) (δ ((moebius (A i))⁻¹ ((A i * g i) • pt))) = _
    rw [mul_smul, ← moebius_apply (A i) (g i • pt),
      show (moebius (A i))⁻¹ (moebius (A i) (g i • pt)) = g i • pt from
        (moebius (A i)).symm_apply_apply _, hδ, moebius_apply, mul_smul]
  have hball : ∀ i, horoball (A i * g i) = moebius (A i) '' horoball (g i) := fun i => by
    unfold horoball
    rw [Set.image_image]
    refine Set.image_congr fun pt _ => ?_
    rw [mul_smul, moebius_apply]
  refine ⟨⟨fun i => ⟨moebius (A i) * c.meridian i * (moebius (A i))⁻¹,
      S.Γ.mul_mem (S.Γ.mul_mem (hA i) (c.meridian i).2) (S.Γ.inv_mem (hA i))⟩,
    fun i => ⟨moebius (A i) * c.longitude i * (moebius (A i))⁻¹,
      S.Γ.mul_mem (S.Γ.mul_mem (hA i) (c.longitude i).2) (S.Γ.inv_mem (hA i))⟩,
    fun i => A i * g i, a, b, hab, fun i => hconj i _ _ (hm i), fun i => hconj i _ _ (hl i),
    ?_, K, hK, ?_⟩, fun i => ⟨rfl, rfl⟩⟩
  · intro i j γ hγ hne
    rw [hball i, hball j] at hne
    obtain ⟨_, ⟨_, ⟨pt, hpt, rfl⟩, rfl⟩, ⟨qt, hqt, hpq⟩⟩ := hne
    have hδ : (moebius (A j))⁻¹ * γ * moebius (A i) ∈ S.Γ :=
      S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem (hA j)) hγ) (hA i)
    have hδpt : ((moebius (A j))⁻¹ * γ * moebius (A i)) pt = qt := by
      show (moebius (A j))⁻¹ (γ (moebius (A i) pt)) = qt
      rw [← hpq]
      exact (moebius (A j)).symm_apply_apply qt
    obtain ⟨rfl, hmem⟩ := hsep i j _ hδ ⟨qt, ⟨pt, hpt, hδpt⟩, hqt⟩
    refine ⟨rfl, ?_⟩
    have h1 := Subgroup.mem_map_of_mem (MulAut.conj (moebius (A i))).toMonoidHom hmem
    rw [MonoidHom.map_closure, Set.image_pair] at h1
    have h2 : (MulAut.conj (moebius (A i))).toMonoidHom
        ((moebius (A i))⁻¹ * γ * moebius (A i)) = γ := by
      show moebius (A i) * ((moebius (A i))⁻¹ * γ * moebius (A i)) * (moebius (A i))⁻¹ = γ
      group
    rw [h2] at h1
    exact h1
  · intro pt
    obtain ⟨γ, hγ, h⟩ := hcov pt
    rcases h with h | h
    · exact ⟨γ, hγ, Or.inl h⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      refine ⟨moebius (A i) * γ, S.Γ.mul_mem (hA i) hγ, Or.inr (Set.mem_iUnion.2 ⟨i, ?_⟩)⟩
      rw [hball i]
      exact ⟨γ pt, hi, rfl⟩

/-- The meridian and the longitude of each cusp generate the fundamental group of its cusp torus:
there are closed horoballs, one for each cusp, that cover rank two cusps, have these groups as
stabilisers in `Γ` and leave out a compact part of the space. -/
theorem CuspBasis.exists_isCuspHoroball (c : S.CuspBasis k) :
    ∃ g : Fin k → SpecialLinearGroup (Fin 2) ℂ,
      (∀ i, S.IsCuspHoroball (g i) ∧ ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        γ ∈ S.Γ ∧ γ '' closedHoroball (g i) = closedHoroball (g i) ↔
          γ ∈ Subgroup.closure {(c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
            (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
      IsCompact (⋃ i, S.proj '' horoball (g i))ᶜ := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
  refine ⟨fun i => g i * dilationMatrix 2 two_pos, fun i =>
    ⟨S.isCuspHoroball_mul_dilationMatrix_of_cusps (hab i)
      (hm i) (hl i) fun γ hγ hne => (hsep i i γ hγ hne).2,
      fun γ => ⟨fun h => ?_, fun hγ => ?_⟩⟩, ?_⟩
  · have hsub := closedHoroball_mul_dilationMatrix_subset (g i) one_lt_two
    refine (hsep i i γ h.1 ?_).2
    obtain ⟨q, hq⟩ : (closedHoroball (g i * dilationMatrix 2 two_pos)).Nonempty :=
      ⟨_, UpperHalfSpace.mk 0 1 one_pos, le_refl (1 : ℝ), rfl⟩
    have hq' := h.2.symm ▸ hq
    exact ⟨q, Set.image_mono hsub hq', hsub hq⟩
  · refine ⟨(Subgroup.closure_le S.Γ).2 ?_ hγ, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (c.meridian i).2
      · exact (c.longitude i).2
    · rw [closedHoroball_mul_dilationMatrix]
      exact image_smul_setOf_t_mem_of_mem_closure (hm i) (hl i) hγ (Set.Ici 2)
  · obtain ⟨K', hK', hcov'⟩ := S.exists_isCompact_forall_exists_mem_mul_dilationMatrix hab hm
      hl hK hcov (fun _ => 2) fun _ => two_pos
    exact S.isCompact_compl_iUnion_proj_image (fun i => isOpen_horoball _) hK' hcov'

/-- A cusp basis with one cusp is a pair of generators of the fundamental group of the one cusp
torus: two elements of `Γ` are the meridian and the longitude of such a basis exactly when they
generate the stabiliser of a closed horoball covering a rank two cusp whose open horoball has
compact complement in the space. No translation lengths need be given. -/
theorem exists_cuspBasis_one_iff (α β : S.Γ) :
    (∃ c : S.CuspBasis 1, c.meridian 0 = α ∧ c.longitude 0 = β) ↔
      ∃ g : SpecialLinearGroup (Fin 2) ℂ, S.IsCuspHoroball g ∧
        (∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
          γ ∈ S.Γ ∧ γ '' closedHoroball g = closedHoroball g ↔
            γ ∈ Subgroup.closure {(α : UpperHalfSpace ≃ᵢ UpperHalfSpace),
              (β : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
        IsCompact (S.proj '' horoball g)ᶜ := by
  constructor
  · rintro ⟨c, rfl, rfl⟩
    obtain ⟨g, hg, hcompl⟩ := c.exists_isCuspHoroball
    refine ⟨g 0, (hg 0).1, (hg 0).2, ?_⟩
    rwa [Set.iUnion, ciSup_unique, Fin.default_eq_zero] at hcompl
  · rintro ⟨g, ⟨hdisj, γ₁, γ₂, w₁, w₂, h₁, h₂, hw, hstab⟩, hgen, hcompl⟩
    have hclos : ∀ γ, γ ∈ Subgroup.closure {γ₁, γ₂} ↔ γ ∈ Subgroup.closure
        {(α : UpperHalfSpace ≃ᵢ UpperHalfSpace), (β : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
      fun γ => (hstab γ).symm.trans (hgen γ)
    obtain ⟨p₁, q₁, hα⟩ := (mem_closure_pair_iff_of_shift h₁ h₂).1
      ((hclos α).2 (Subgroup.subset_closure (Set.mem_insert _ _)))
    obtain ⟨p₂, q₂, hβ⟩ := (mem_closure_pair_iff_of_shift h₁ h₂).1
      ((hclos β).2 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨x₁, y₁, e₁⟩ := (mem_closure_pair_iff_of_shift hα hβ).1
      ((hclos γ₁).1 (Subgroup.subset_closure (Set.mem_insert _ _)))
    obtain ⟨x₂, y₂, e₂⟩ := (mem_closure_pair_iff_of_shift hα hβ).1
      ((hclos γ₂).1 (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
    have huniq : ∀ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w w' : ℂ},
        (∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) →
        (∀ p, γ (g • p) = g • UpperHalfSpace.shift w' p) → w = w' := by
      intro γ w w' h h'
      have hz : UpperHalfSpace.z (UpperHalfSpace.shift w (UpperHalfSpace.mk 0 1 one_pos)) =
          UpperHalfSpace.z (UpperHalfSpace.shift w' (UpperHalfSpace.mk 0 1 one_pos)) :=
        congrArg UpperHalfSpace.z (smul_left_cancel g
          ((h (UpperHalfSpace.mk 0 1 one_pos)).symm.trans (h' (UpperHalfSpace.mk 0 1 one_pos))))
      simpa [UpperHalfSpace.shift] using hz
    have d₁ := huniq h₁ e₁
    have d₂ := huniq h₂ e₂
    rw [LinearIndependent.pair_iff] at hw
    obtain ⟨m₁₁, m₁₂⟩ := hw (x₁ * p₁ + y₁ * p₂ - 1) (x₁ * q₁ + y₁ * q₂) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination -d₁)
    obtain ⟨m₂₁, m₂₂⟩ := hw (x₂ * p₁ + y₂ * p₂) (x₂ * q₁ + y₂ * q₂ - 1) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination -d₂)
    have hind : LinearIndependent ℝ
        ![(p₁ : ℂ) * w₁ + q₁ * w₂, (p₂ : ℂ) * w₁ + q₂ * w₂] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      obtain ⟨u, v⟩ := hw (s * p₁ + t * p₂) (s * q₁ + t * q₂) (by
        simp only [Complex.real_smul] at hst ⊢
        push_cast
        linear_combination hst)
      have hdet : ((p₁ : ℝ) * q₂ - q₁ * p₂) * (x₁ * y₂ - y₁ * x₂) = 1 := by
        have hprod : ((p₁ : ℝ) * q₂ - q₁ * p₂) * (x₁ * y₂ - y₁ * x₂) =
            ((x₁ : ℝ) * p₁ + y₁ * p₂) * (x₂ * q₁ + y₂ * q₂) -
              ((x₁ : ℝ) * q₁ + y₁ * q₂) * (x₂ * p₁ + y₂ * p₂) := by ring
        rw [hprod, sub_eq_zero.1 m₁₁, sub_eq_zero.1 m₂₂, m₁₂]
        ring
      have hd := left_ne_zero_of_mul_eq_one hdet
      constructor
      · refine (mul_eq_zero.1 ?_).resolve_right hd
        linear_combination (q₂ : ℝ) * u - (p₂ : ℝ) * v
      · refine (mul_eq_zero.1 ?_).resolve_right hd
        linear_combination (p₁ : ℝ) * v - (q₁ : ℝ) * u
    obtain ⟨K, hK, hKsub⟩ := S.exists_isCompact_subset_proj_image hcompl
    refine ⟨⟨fun _ => α, fun _ => β, fun _ => g, fun _ => (p₁ : ℂ) * w₁ + q₁ * w₂,
      fun _ => (p₂ : ℂ) * w₁ + q₂ * w₂, fun _ => hind, fun _ => hα, fun _ => hβ,
      fun i j γ hγ hne => ⟨Subsingleton.elim i j, ?_⟩, K, hK, fun p => ?_⟩, rfl, rfl⟩
    · refine (hgen γ).1 ⟨hγ, (hdisj γ hγ).resolve_right fun hd => ?_⟩
      have hopen : horoball g ⊆ closedHoroball g :=
        Set.image_mono fun q (hq : 1 < q.t) => le_of_lt hq
      obtain ⟨q, hq₁, hq₂⟩ := hne
      exact Set.disjoint_left.1 hd (Set.image_mono hopen hq₁) (hopen hq₂)
    · by_cases hp : S.proj p ∈ S.proj '' horoball g
      · obtain ⟨q, hq, hqp⟩ := hp
        obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
        exact ⟨γ, hγ, Or.inr (Set.mem_iUnion.2 ⟨0, hq⟩)⟩
      · obtain ⟨q, hq, hqp⟩ := hKsub hp
        obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
        exact ⟨γ, hγ, Or.inl hq⟩

end CompleteStructure

/-! ### The six cusps of a congruence subgroup of the Picard group -/

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group has a cusp
basis with six cusps: the meridian and the longitude of the `i`-th cusp are the conjugates, by
the representative `cuspRep i` of the cusp, of the translations by `2 + i` and by `-1 + 2 i`. -/
theorem exists_cuspBasis_picardModel :
    ∃ c : picardModel.CuspBasis 6, ∀ i,
      (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
          moebius (Picard.toSL (Picard.cuspRep i)) * translation (2 + I) *
            (moebius (Picard.toSL (Picard.cuspRep i)))⁻¹ ∧
        (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
          moebius (Picard.toSL (Picard.cuspRep i)) * translation (-1 + 2 * I) *
            (moebius (Picard.toSL (Picard.cuspRep i)))⁻¹ :=
  ⟨⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩, fun i =>
    ⟨eq_conj_translation (Picard.isomMeridian_apply i),
      eq_conj_translation (Picard.isomLongitude_apply i)⟩⟩

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group has exactly
six cusps: it has a cusp basis with `k` cusps only for `k = 6`. -/
theorem nonempty_cuspBasis_picardModel_iff (k : ℕ) :
    Nonempty (picardModel.CuspBasis k) ↔ k = 6 := by
  obtain ⟨c, -⟩ := exists_cuspBasis_picardModel
  exact ⟨fun ⟨c'⟩ => c'.eq_of_cuspBasis c, fun h => h ▸ ⟨c⟩⟩

/-! ### Structures without a cusp basis -/

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- A structure with trivial group, that is, hyperbolic space itself, has no cusp basis, whatever
the number of cusps: it is not compact, and its group contains no meridian. -/
theorem isEmpty_cuspBasis_of_Γ_eq_bot (h : S.Γ = ⊥) (k : ℕ) : IsEmpty (S.CuspBasis k) := by
  refine ⟨fun c => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨g, a, b, -, -, -, -, K, hK, hcov⟩ := c.isCuspBasis
    have hK' : K = Set.univ := by
      refine Set.eq_univ_of_forall fun p => ?_
      obtain ⟨γ, hγ, hmem⟩ := hcov p
      rw [h, Subgroup.mem_bot] at hγ
      subst hγ
      rcases hmem with hmem | hmem
      · exact hmem
      · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hmem
        exact i.elim0
    rw [hK'] at hK
    exact noncompact_univ UpperHalfSpace hK
  · have h1 : (c.meridian ⟨0, hk⟩ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈
        (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) := h ▸ (c.meridian ⟨0, hk⟩).2
    exact c.meridian_ne_one ⟨0, hk⟩ (Subtype.ext (Subgroup.mem_bot.1 h1))

end CompleteStructure

/-- The rank one cusp, the orbit space of the group generated by one translation, has no cusp
basis, whatever the number of cusps: it is not compact, and its group is cyclic, so it contains
no free abelian group of rank two. -/
theorem isEmpty_cuspBasis_rankOneModel (k : ℕ) : IsEmpty (rankOneModel.CuspBasis k) := by
  refine ⟨fun c => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨g, a, b, -, -, -, -, K, hK, hcov⟩ := c.isCuspBasis
    obtain ⟨T, hT⟩ := (hK.image (continuous_snd.comp UpperHalfSpace.continuous_coords)).bddAbove
    obtain ⟨γ, hγ, hmem⟩ := hcov (UpperHalfSpace.mk 0 (|T| + 1) (by positivity))
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    rcases hmem with hmem | hmem
    · have h1 := hT ⟨_, hmem, rfl⟩
      simp only [Function.comp_apply] at h1
      rw [translation_zpow] at h1
      have h2 : (UpperHalfSpace.coords (translation (n * 1)
          (UpperHalfSpace.mk 0 (|T| + 1) (by positivity)))).2 = |T| + 1 :=
        translation_apply_t _ _
      rw [h2] at h1
      have := le_abs_self T
      linarith
    · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hmem
      exact i.elim0
  · obtain ⟨x, hx⟩ := Subgroup.mem_zpowers_iff.1 (c.meridian ⟨0, hk⟩).2
    obtain ⟨y, hy⟩ := Subgroup.mem_zpowers_iff.1 (c.longitude ⟨0, hk⟩).2
    have h1 : c.meridian ⟨0, hk⟩ ^ y * c.longitude ⟨0, hk⟩ ^ (-x) = 1 := by
      apply Subtype.ext
      show (c.meridian ⟨0, hk⟩ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ y *
        (c.longitude ⟨0, hk⟩ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) = 1
      rw [← hx, ← hy, ← zpow_mul, ← zpow_mul, ← zpow_add]
      have : x * y + y * -x = 0 := by ring
      rw [this, zpow_zero]
    obtain ⟨hy0, hx0⟩ := c.zpow_mul_zpow_eq_one ⟨0, hk⟩ h1
    have hx0' : x = 0 := by omega
    rw [hx0', zpow_zero] at hx
    exact c.meridian_ne_one ⟨0, hk⟩ (Subtype.ext hx.symm)

end Hyperbolic
