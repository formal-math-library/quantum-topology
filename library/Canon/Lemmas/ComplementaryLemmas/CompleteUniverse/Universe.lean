import Canon.Lemmas.ComplementaryLemmas.CompleteUniverse.Representative
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Complete universes exist

For a compact group `G`, countably many copies of the representative functions, with the scalar
product `∫ f k` and the left translations, form an orthogonal representation into which every
finite-dimensional orthogonal representation embeds. For a second countable group, so for every
compact Lie group, it has countable dimension.
-/

universe u v

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.CompleteUniverse

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ}

/-- The average of a continuous function over a compact group. -/
def average (f : C(G, ℝ)) : ℝ :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  ∫ g, f g ∂(Measure.haarMeasure ⊤)

theorem average_add (f k : C(G, ℝ)) : average (f + k) = average f + average k := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact integral_add (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f))
    (k.continuous.integrable_of_hasCompactSupport (.of_compactSpace k))

theorem average_smul (c : ℝ) (f : C(G, ℝ)) : average (c • f) = c * average f := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact integral_const_mul c _

theorem average_const (c : ℝ) : average (ContinuousMap.const G c) = c := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have h := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))
  rw [PositiveCompacts.coe_top] at h
  change ∫ _, c ∂(Measure.haarMeasure ⊤) = c
  rw [integral_const, measureReal_def, h, ENNReal.toReal_one, one_smul]

theorem average_nonneg {f : C(G, ℝ)} (hf : ∀ g, 0 ≤ f g) : 0 ≤ average f := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact integral_nonneg hf

theorem eq_zero_of_average_eq_zero {f : C(G, ℝ)} (hf : ∀ g, 0 ≤ f g) (h : average f = 0) :
    f = 0 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have h1 := (integral_eq_zero_iff_of_nonneg hf
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f))).1 h
  exact DFunLike.coe_injective
    ((Continuous.ae_eq_iff_eq (Measure.haarMeasure ⊤) f.continuous continuous_zero).1 h1)

theorem average_translate (h : G) (f : C(G, ℝ)) : average (translate h f) = average f := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact integral_mul_left_eq_self (fun g => f g) h⁻¹

/-- The scalar product `∫ x y` of two representative functions. -/
def pairing (x y : representative G) : ℝ := average (x.1 * y.1)

theorem pairing_comm (x y : representative G) : pairing x y = pairing y x :=
  congrArg average (mul_comm _ _)

theorem pairing_add (x x' y : representative G) :
    pairing (x + x') y = pairing x y + pairing x' y := by
  refine Eq.trans (congrArg average ?_) (average_add _ _)
  exact add_mul x.1 x'.1 y.1

theorem pairing_smul (c : ℝ) (x y : representative G) : pairing (c • x) y = c * pairing x y := by
  refine Eq.trans (congrArg average ?_) (average_smul _ _)
  exact smul_mul_assoc c x.1 y.1

theorem pairing_zero (y : representative G) : pairing 0 y = 0 := by
  have h := pairing_smul (G := G) 0 0 y
  rwa [zero_smul, zero_mul] at h

theorem pairing_self_nonneg (x : representative G) : 0 ≤ pairing x x :=
  average_nonneg fun _ => mul_self_nonneg _

theorem eq_zero_of_pairing_self {x : representative G} (h : pairing x x = 0) : x = 0 := by
  have h2 := eq_zero_of_average_eq_zero (fun g => mul_self_nonneg _) h
  exact Subtype.ext (ContinuousMap.ext fun g => mul_self_eq_zero.1 (DFunLike.congr_fun h2 g))

variable (G) in
/-- The universe: sequences of representative functions, almost all of them zero. -/
def Universe : Type u := ℕ →₀ representative G

instance : AddCommGroup (Universe G) := inferInstanceAs (AddCommGroup (ℕ →₀ representative G))

instance : Module ℝ (Universe G) := inferInstanceAs (Module ℝ (ℕ →₀ representative G))

/-- The scalar product `∑ᵢ ∫ fᵢ kᵢ` of two sequences. -/
def sumPairing (f k : ℕ →₀ representative G) : ℝ := f.sum fun i x => pairing x (k i)

theorem sumPairing_eq (f k : ℕ →₀ representative G) {s : Finset ℕ} (hs : f.support ⊆ s) :
    sumPairing f k = ∑ i ∈ s, pairing (f i) (k i) :=
  Finsupp.sum_of_support_subset f hs _ fun _ _ => pairing_zero _

/-- The scalar product `∑ᵢ ∫ fᵢ kᵢ`. -/
@[instance_reducible]
def universeCore : InnerProductSpace.Core ℝ (Universe G) where
  inner := sumPairing
  conj_inner_symm f k := by
    classical
    change sumPairing k f = sumPairing f k
    rw [sumPairing_eq k f (Finset.subset_union_right (s₁ := Finsupp.support f)),
      sumPairing_eq f k (Finset.subset_union_left (s₂ := Finsupp.support k))]
    exact Finset.sum_congr rfl fun i _ => pairing_comm _ _
  re_inner_nonneg f := Finset.sum_nonneg fun i _ => pairing_self_nonneg _
  add_left f k l := by
    classical
    rw [sumPairing_eq f l (Finset.subset_union_left (s₂ := Finsupp.support k)),
      sumPairing_eq k l (Finset.subset_union_right (s₁ := Finsupp.support f)),
      sumPairing_eq (f + k) l Finsupp.support_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => pairing_add _ _ _
  smul_left f k c := by
    rw [sumPairing_eq (c • f) k Finsupp.support_smul]
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    exact Finset.sum_congr rfl fun i _ => pairing_smul _ _ _
  definite f hf := by
    refine Finsupp.ext fun i => ?_
    by_cases hi : i ∈ Finsupp.support f
    · exact eq_zero_of_pairing_self
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => pairing_self_nonneg _).1 hf i hi)
    · exact Finsupp.notMem_support_iff.1 hi

instance : NormedAddCommGroup (Universe G) :=
  universeCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ (Universe G) :=
  InnerProductSpace.ofCore universeCore.toCore

theorem inner_eq (f k : Universe G) : ⟪f, k⟫_ℝ = sumPairing f k := rfl

/-- Left translation of the representative functions. -/
def translateEquiv (h : G) : representative G ≃ₗ[ℝ] representative G :=
  LinearEquiv.ofLinearMap
    ((translate h).restrict fun _ hf => translate_mem_representative h hf)
    ((translate h⁻¹).restrict fun _ hf => translate_mem_representative h⁻¹ hf)
    (LinearMap.ext fun f => Subtype.ext (ContinuousMap.ext fun g => by
      change f.1 (h⁻¹⁻¹ * (h⁻¹ * g)) = f.1 g
      rw [inv_inv, mul_inv_cancel_left]))
    (LinearMap.ext fun f => Subtype.ext (ContinuousMap.ext fun g => by
      change f.1 (h⁻¹ * (h⁻¹⁻¹ * g)) = f.1 g
      rw [inv_inv, inv_mul_cancel_left]))

omit [CompactSpace G] in
theorem translateEquiv_apply (h : G) (f : representative G) :
    (translateEquiv h f).1 = translate h f.1 := rfl

theorem pairing_translateEquiv (h : G) (x y : representative G) :
    pairing (translateEquiv h x) (translateEquiv h y) = pairing x y :=
  average_translate h (x.1 * y.1)

theorem sumPairing_translate (h : G) (f k : ℕ →₀ representative G) :
    sumPairing (Finsupp.mapRange.linearEquiv (translateEquiv h) f)
      (Finsupp.mapRange.linearEquiv (translateEquiv h) k) = sumPairing f k := by
  have h1 : (Finsupp.mapRange.linearEquiv (translateEquiv h) f).support ⊆ f.support :=
    Finsupp.support_mapRange (hf := map_zero (translateEquiv h))
  rw [sumPairing_eq _ _ h1, sumPairing_eq f k subset_rfl]
  exact Finset.sum_congr rfl fun i _ => pairing_translateEquiv h _ _

/-- The action of `G` on the universe by left translation of each function. -/
def universeAct : G →* (Universe G ≃ₗᵢ[ℝ] Universe G) where
  toFun h :=
    { toLinearEquiv := Finsupp.mapRange.linearEquiv (translateEquiv h)
      norm_map' := fun f => congrArg Real.sqrt (sumPairing_translate h f f) }
  map_one' := by
    refine LinearIsometryEquiv.ext fun f => Finsupp.ext fun i => Subtype.ext <|
      ContinuousMap.ext fun g => ?_
    change (Finsupp.toFun f i).1 (1⁻¹ * g) = (Finsupp.toFun f i).1 g
    rw [inv_one, one_mul]
  map_mul' h k := by
    refine LinearIsometryEquiv.ext fun f => Finsupp.ext fun i => Subtype.ext <|
      ContinuousMap.ext fun g => ?_
    change (Finsupp.toFun f i).1 ((h * k)⁻¹ * g) = (Finsupp.toFun f i).1 (k⁻¹ * (h⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

theorem universeAct_apply (h : G) (f : Universe G) (i : ℕ) :
    (Finsupp.toFun (universeAct h f) i).1 = translate h (Finsupp.toFun f i).1 := rfl

/-- The function `f` at place `i`. -/
def single (i : ℕ) : representative G →ₗ[ℝ] Universe G := Finsupp.lsingle i

theorem universeAct_single (h : G) (i : ℕ) (f : representative G) :
    universeAct h (single i f) = single i (translateEquiv h f) :=
  Finsupp.mapRange_single (hf := map_zero (translateEquiv h))

theorem inner_single_single (i j : ℕ) (f k : representative G) :
    ⟪single i f, single j k⟫_ℝ = if i = j then pairing f k else 0 := by
  have h : sumPairing (Finsupp.single i f) (Finsupp.single j k) =
      pairing f ((Finsupp.single j k : ℕ →₀ representative G) i) :=
    Finsupp.sum_single_index (pairing_zero _)
  refine h.trans ?_
  split_ifs with hij
  · rw [hij, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hij, pairing_comm, pairing_zero]

/-- The matrix coefficient `g ↦ ⟪ρ(g) v, w⟫` at place `i` of the universe, linear in `w`. -/
def OrthogonalRep.toUniverse (ρ : OrthogonalRep G n) (i : ℕ) (v : Coord n) :
    Coord n →ₗ[ℝ] Universe G :=
  (single i).comp ((ρ.coefficientHom v).codRestrict _ fun w =>
    ρ.coefficients_le_representative (ρ.coefficient_mem v w))

theorem universeAct_toUniverse (ρ : OrthogonalRep G n) (i : ℕ) (v w : Coord n) (h : G) :
    universeAct h (ρ.toUniverse i v w) = ρ.toUniverse i v (ρ.act h w) := by
  refine (universeAct_single h i _).trans ?_
  exact congrArg (single i) (Subtype.ext (translate_coefficient ρ h v w))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The matrix coefficients span the universe. -/
theorem eq_top_of_toUniverse_mem (P : Submodule ℝ (Universe G))
    (h : ∀ (n : ℕ) (ρ : OrthogonalRep G n) (i : ℕ) (v w : Coord n), ρ.toUniverse i v w ∈ P) :
    P = ⊤ := by
  have h1 : ∀ i, ∀ f : representative G, single i f ∈ P := fun i f => by
    have h2 : representative G ≤ (P.comap (single i)).map (representative G).subtype := by
      refine iSup_le fun n => iSup_le fun ρ => Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact ⟨⟨_, ρ.coefficients_le_representative (ρ.coefficient_mem _ _)⟩, h n ρ i _ _, rfl⟩
    obtain ⟨f', hf', h3⟩ := h2 f.2
    rwa [← Subtype.ext h3]
  refine Submodule.eq_top_iff'.2 fun u => ?_
  have h4 : ∀ f : ℕ →₀ representative G, (show Universe G from f) ∈ P := fun f => by
    induction f using Finsupp.induction_linear with
    | zero => exact P.zero_mem
    | add f k hf hk => exact P.add_mem hf hk
    | single i f => exact h1 i f
  exact h4 u

/-- The universe is a union of finite-dimensional subrepresentations. -/
theorem exists_invariant (u : Universe G) : ∃ W : Submodule ℝ (Universe G),
    FiniteDimensional ℝ W ∧ u ∈ W ∧ ∀ g, ∀ w ∈ W, universeAct g w ∈ W := by
  let P : Submodule ℝ (Universe G) :=
    { carrier := {u | ∃ W : Submodule ℝ (Universe G),
        FiniteDimensional ℝ W ∧ u ∈ W ∧ ∀ g, ∀ w ∈ W, universeAct g w ∈ W}
      zero_mem' := ⟨⊥, inferInstance, Submodule.zero_mem _, fun g w hw => by
        rw [(Submodule.mem_bot ℝ).1 hw, map_zero]; exact Submodule.zero_mem _⟩
      add_mem' := by
        rintro u u' ⟨W, hW, hu, h⟩ ⟨W', hW', hu', h'⟩
        refine ⟨W ⊔ W', inferInstance, Submodule.add_mem_sup hu hu', fun g w hw => ?_⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
        rw [map_add]
        exact Submodule.add_mem_sup (h g a ha) (h' g b hb)
      smul_mem' := by
        rintro c u ⟨W, hW, hu, h⟩
        exact ⟨W, hW, W.smul_mem c hu, h⟩ }
  have hP : P = ⊤ := eq_top_of_toUniverse_mem P fun n ρ i v w =>
    ⟨LinearMap.range (ρ.toUniverse i v), inferInstance, ⟨w, rfl⟩, by
      rintro g _ ⟨w', rfl⟩
      exact ⟨ρ.act g w', (universeAct_toUniverse ρ i v w' g).symm⟩⟩
  exact (hP ▸ Submodule.mem_top : u ∈ P)

/-- The action on the universe is continuous. -/
theorem continuous_universeAct (u : Universe G) : Continuous fun g => universeAct g u := by
  let P : Submodule ℝ (Universe G) :=
    { carrier := {u | Continuous fun g => universeAct g u}
      zero_mem' := by
        change Continuous fun g => universeAct g (0 : Universe G)
        simp only [map_zero]
        exact continuous_const
      add_mem' := fun {u u'} (hu : Continuous fun g => universeAct g u)
          (hu' : Continuous fun g => universeAct g u') => by
        change Continuous fun g => universeAct g (u + u')
        simp only [map_add]
        exact hu.add hu'
      smul_mem' := fun c u (hu : Continuous fun g => universeAct g u) => by
        change Continuous fun g => universeAct g (c • u)
        simp only [map_smul]
        exact hu.const_smul c }
  have hP : P = ⊤ := eq_top_of_toUniverse_mem P fun n ρ i v w => by
    change Continuous fun g => universeAct g (ρ.toUniverse i v w)
    simp only [universeAct_toUniverse]
    exact (ρ.toUniverse i v).continuous_of_finiteDimensional.comp (ρ.continuous_act w)
  exact (hP ▸ Submodule.mem_top : u ∈ P)

/-- The map `w ↦ (g ↦ ⟪ρ(g) eᵢ, w⟫)ᵢ` of an orthogonal representation to the universe. -/
def OrthogonalRep.embedding (ρ : OrthogonalRep G n) : Coord n →ₗ[ℝ] Universe G :=
  ∑ i : Fin n, ρ.toUniverse i (EuclideanSpace.single i 1)

theorem universeAct_embedding (ρ : OrthogonalRep G n) (h : G) (w : Coord n) :
    universeAct h (ρ.embedding w) = ρ.embedding (ρ.act h w) := by
  simp only [OrthogonalRep.embedding, LinearMap.sum_apply, map_sum, universeAct_toUniverse]

theorem norm_embedding (ρ : OrthogonalRep G n) (w : Coord n) : ‖ρ.embedding w‖ = ‖w‖ := by
  have h1 : ⟪ρ.embedding w, ρ.embedding w⟫_ℝ = ⟪w, w⟫_ℝ := by
    have h2 : ∀ i j : Fin n, ⟪ρ.toUniverse i (EuclideanSpace.single i 1) w,
        ρ.toUniverse j (EuclideanSpace.single j 1) w⟫_ℝ = if i = j then
          average (ρ.coefficient (EuclideanSpace.single i 1) w *
            ρ.coefficient (EuclideanSpace.single j 1) w) else 0 := fun i j => by
      refine (inner_single_single _ _ _ _).trans ?_
      simp only [Fin.val_inj]
      rfl
    have h3 : ∀ s : Finset (Fin n), ∑ i ∈ s, average (ρ.coefficient (EuclideanSpace.single i 1) w *
        ρ.coefficient (EuclideanSpace.single i 1) w) =
        average (∑ i ∈ s, ρ.coefficient (EuclideanSpace.single i 1) w *
          ρ.coefficient (EuclideanSpace.single i 1) w) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => exact (average_const 0).symm
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, average_add, ih]
    have h4 : ⟪ρ.embedding w, ρ.embedding w⟫_ℝ = ∑ i : Fin n,
        average (ρ.coefficient (EuclideanSpace.single i 1) w *
          ρ.coefficient (EuclideanSpace.single i 1) w) := by
      rw [OrthogonalRep.embedding, LinearMap.sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_congr rfl fun j _ => h2 i j, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ i)]
    rw [h4, h3, ← average_const (G := G) ⟪w, w⟫_ℝ]
    refine congrArg average (ContinuousMap.ext fun g => ?_)
    rw [ContinuousMap.sum_apply, ContinuousMap.const_apply,
      ← ((EuclideanSpace.basisFun (Fin n) ℝ).map (ρ.act g)).sum_inner_mul_inner w w]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪ρ.act g _, w⟫_ℝ * ⟪ρ.act g _, w⟫_ℝ = _
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, real_inner_comm w]
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner w, h1]

/-- Every finite-dimensional orthogonal representation embeds in the universe. -/
theorem exists_embedding (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : ∀ v, Continuous fun g => ρ g v) :
    ∃ f : V →ₗᵢ[ℝ] Universe G, ∀ g v, f (ρ g v) = universeAct g (f v) := by
  let b : V ≃ₗᵢ[ℝ] Coord (Module.finrank ℝ V) := (stdOrthonormalBasis ℝ V).repr
  let σ : OrthogonalRep G (Module.finrank ℝ V) :=
    { act :=
        { toFun g := (b.symm.trans (ρ g)).trans b
          map_one' := by
            ext1 v
            change b (ρ 1 (b.symm v)) = v
            rw [map_one]
            exact b.apply_symm_apply v
          map_mul' g h := by
            ext1 v
            change b (ρ (g * h) (b.symm v)) = b (ρ g (b.symm (b (ρ h (b.symm v)))))
            rw [map_mul, b.symm_apply_apply]
            rfl }
      continuous_act v := b.continuous.comp (hρ _) }
  refine ⟨(⟨σ.embedding, norm_embedding σ⟩ : Coord _ →ₗᵢ[ℝ] Universe G).comp b.toLinearIsometry,
    fun g v => ?_⟩
  change σ.embedding (b (ρ g v)) = universeAct g (σ.embedding (b v))
  rw [universeAct_embedding]
  congr 1
  change b (ρ g v) = b (ρ g (b.symm (b v)))
  rw [b.symm_apply_apply]

/-- The universe of a compact second countable group has countably infinite dimension. -/
theorem rank_universe [SecondCountableTopology G] :
    Module.rank ℝ (Universe G) = Cardinal.aleph0 := by
  refine le_antisymm ?_ ?_
  · change Module.rank ℝ (ℕ →₀ representative G) ≤ _
    rw [rank_finsupp, Cardinal.mk_nat, Cardinal.lift_aleph0]
    refine (mul_le_mul_right (Cardinal.lift_le.2 rank_representative_le) _).trans ?_
    rw [Cardinal.lift_aleph0, Cardinal.aleph0_mul_aleph0]
  · refine Cardinal.aleph0_le.2 fun k => ?_
    let ρ : OrthogonalRep G k := ⟨1, fun v => continuous_const⟩
    have h1 := LinearMap.lift_rank_le_of_injective
      (⟨ρ.embedding, norm_embedding ρ⟩ : Coord k →ₗᵢ[ℝ] Universe G).toLinearMap
      (LinearIsometry.injective _)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin] at h1
    simpa using h1

end ComplementaryLemmas.CompleteUniverse
