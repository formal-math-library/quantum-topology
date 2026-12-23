/-
Tests for the cube complex of a cube of resolutions.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.SignFunction
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.InstantonFloer.CubeSum
import Canon.Lemmas.FurtherProofs.SingularCube.SignsOfPairs
import Canon.Lemmas.FurtherProofs.SingularCube.TimeCritical
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `SingularInstanton.ResolutionCubeData.IsCubeComplex`

That every cube of resolutions has a cube complex is part of the theorem on the spectral sequence,
so it is not among the tests.

* Complexes on a cube of chain groups: for all data there is one, and only one up to isomorphism.
  Its filtration decreases from the whole group at the step `-N` to zero at the step `1`, and the
  differential preserves it.  On a cube with one vertex it is the chain complex of the vertex; on
  the interval the mapping cone of the identity of `ℤ/9` with the differential `3` is an example,
  and the zero map is not a differential for the same data.
* The faces: if the differential squares to zero, the two composites of the maps around a face of
  the cube are chain homotopic, and the map of the diagonal is the chain homotopy.
* The signs: the exponent is Kronheimer and Mrowka's `s(v, u)` (`InstantonFloer.signFunction`).
* The orientations of the spaces of metrics exist and are unique on the pairs `v > u`; their values
  on the square.
* The cube complexes of a cube of resolutions: if the differential squares to zero, the spectral
  sequence converges, its first page is the sum of the groups `I♯(K_v)` with the differential
  `∑ (-1)^{δ̃(v, u)} I♯(S_vu)`, and around a face the composites of the chain maps of the cobordisms
  are chain homotopic, by the count over the family of metrics of the diagonal.  For a diagram
  without crossings the cube complexes are the instanton complex of its link.  The filtration is not
  constant on a group that is not zero.
* The choices for the pairs of vertices: edges and longer pairs; the functions that move the pieces
  vanish on the other balls; an example, and constant functions that do not qualify.
* The families of metrics: the cobordisms of every cube of resolutions have them.  Over the family of
  the diagonal of a face, near the broken metrics, the perturbations are those of the two edges.
-/

noncomputable section

namespace SingularInstanton

namespace CubeComplexSanity

open FilteredComplex Function
open GaugeAnalysis.CubePages (apply_eq_sum cubeExponent_update exists_exhibits lt_update part weight
  weight_update)
open scoped ContDiff Quaternion

/-! ### Complexes on a cube of chain groups -/

section General

variable {N : ℕ} {M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
  {D : ∀ v, M v →+ M v} {m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u}
  {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C} {F : ℤ → Submodule ℤ C}

/-- The filtration of a complex on the cube of dimension `N` decreases from the whole group at the
step `-N` to zero at the step `1`, and the differential preserves it. -/
theorem step_properties (h : IsCubeComplexOf D m d F) :
    (∀ q, F (q + 1) ≤ F q) ∧ F (-N) = ⊤ ∧ F 1 = ⊥ ∧ ∀ q, ∀ x ∈ F q, d x ∈ F q :=
  let ⟨_, H⟩ := exists_exhibits h
  ⟨H.succ_le, H.eq_top le_rfl, H.eq_bot_one, fun q _ hx => H.le_comap q hx⟩

/-- An isomorphism of filtered differential groups carries a complex on a cube to a complex on
the cube. -/
theorem isCubeComplexOf_congr (h : IsCubeComplexOf D m d F) {C' : Type} [AddCommGroup C']
    (g : C' ≃ₗ[ℤ] C) :
    IsCubeComplexOf D m (g.symm.toLinearMap ∘ₗ d ∘ₗ g.toLinearMap)
      fun q => (F q).comap g.toLinearMap := by
  obtain ⟨e, hF, htri, hdiag, hoff⟩ := h
  refine ⟨g.toAddEquiv.trans e, fun q x => hF q (g x), fun v u c hu => ?_,
    fun v c => ?_, fun v u hu c => ?_⟩
  · simpa using htri v u c hu
  · simpa using hdiag v c
  · simpa using hoff v u hu c

/-- **The data determine the complex.**  Two complexes on a cube with the same data are
isomorphic by an isomorphism that carries one differential to the other and the steps of one
filtration to those of the other. -/
theorem exists_iso_of_isCubeComplexOf (h : IsCubeComplexOf D m d F) {C' : Type}
    [AddCommGroup C'] {d' : C' →ₗ[ℤ] C'} {F' : ℤ → Submodule ℤ C'}
    (h' : IsCubeComplexOf D m d' F') :
    ∃ g : C ≃+ C', (∀ x, g (d x) = d' (g x)) ∧ ∀ q x, x ∈ F q ↔ g x ∈ F' q := by
  obtain ⟨e, H⟩ := exists_exhibits h
  obtain ⟨e', H'⟩ := exists_exhibits h'
  have hpart (v u : Fin N → Fin 2) (c : M v) : part e d v u c = part e' d' v u c := by
    by_cases hle : u ≤ v
    · rcases hle.eq_or_lt with rfl | hlt
      · rw [H.part_self, H'.part_self]
      · rw [H.part_of_lt _ _ hlt, H'.part_of_lt _ _ hlt]
    · rw [H.part_eq_zero _ _ _ hle, H'.part_eq_zero _ _ _ hle]
  refine ⟨e.trans e'.symm, fun x => e'.injective (DFinsupp.ext fun u => ?_), fun q x => ?_⟩
  · simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    rw [apply_eq_sum, apply_eq_sum]
    simp [hpart]
  · rw [H.mem_iff, H'.mem_iff]
    simp

variable (D m) in
open FurtherProofs.SingularCube in
/-- **Existence.**  For all chain groups, differentials and maps of the pairs there is a complex on
the cube, with a differential that need not square to zero. -/
theorem exists_isCubeComplexOf_data : ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C)
    (F : ℤ → Submodule ℤ C), IsCubeComplexOf D m d F := by
  let δ : DirectSum (Fin N → Fin 2) M →+ DirectSum (Fin N → Fin 2) M :=
    DirectSum.toAddMonoid fun v => ∑ u, (DirectSum.of M u).comp (signedMap D m v u)
  have hδ (v u : Fin N → Fin 2) (c : M v) : δ (DirectSum.of M v c) u = signedMap D m v u c := by
    rw [show δ (DirectSum.of M v c) = _ from DirectSum.toAddMonoid_of _ _ _,
      AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply,
      Finset.sum_eq_single u (fun s _ hs => DirectSum.of_eq_of_ne _ _ _ hs.symm)
        fun h => absurd (Finset.mem_univ u) h]
    exact DirectSum.of_eq_same _ _
  refine ⟨_, inferInstance, δ.toIntLinearMap, fun q => AddSubgroup.toIntSubmodule
    { carrier := {x | ∀ v : Fin N → Fin 2, -q < ∑ k, ((v k : ℕ) : ℤ) → x v = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy v hv => by rw [DirectSum.add_apply, hx v hv, hy v hv, add_zero]
      neg_mem' := fun hx v hv => by rw [DFinsupp.neg_apply, hx v hv, neg_zero] },
    .refl _, fun _ _ => .rfl, fun v u c h => (hδ v u c).trans ?_,
    fun v c => (hδ v v c).trans ?_, fun v u h c => (hδ v u c).trans ?_⟩
  · rw [signedMap_eq_zero h, AddMonoidHom.zero_apply]
  · rw [signedMap_self, AddMonoidHom.smul_apply]
  · rw [signedMap_of_lt h, AddMonoidHom.smul_apply]

/-- **The point.**  A complex on a cube with one vertex is the chain complex of the vertex. -/
theorem exists_equiv_of_eq_zero (hN : N = 0) (h : IsCubeComplexOf D m d F) (v : Fin N → Fin 2) :
    ∃ e : C ≃+ M v, ∀ x, e (d x) = D v (e x) := by
  obtain ⟨e, H⟩ := exists_exhibits h
  subst hN
  let U : Unique (Fin 0 → Fin 2) := ⟨⟨v⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨e.trans (sumUniqueEquiv (Fin 0 → Fin 2) M).symm, fun x => ?_⟩
  show e (d x) v = D v (e x v)
  rw [apply_eq_sum, Fintype.sum_unique]
  refine (H.part_self v _).trans ?_
  rw [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_smul]
  rfl

/-- The two ends of an edge differ in one coordinate. -/
theorem differing_update {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    differing (update u i 1) u = {i} := by
  ext k
  rcases eq_or_ne k i with rfl | hk <;> simp [differing, *]

/-- The vertices between two opposite ones of a face are the four of the face. -/
theorem eq_of_mem_face {u : Fin N → Fin 2} {i j : Fin N} (hi : u i = 0) (hj : u j = 0)
    {s : Fin N → Fin 2} (h₁ : u ≤ s) (h₂ : s ≤ update (update u i 1) j 1) :
    s = u ∨ s = update u i 1 ∨ s = update u j 1 ∨ s = update (update u i 1) j 1 := by
  have h (k : Fin N) (hk : k ≠ i) (hk' : k ≠ j) : s k = u k :=
    le_antisymm (by simpa [hk, hk'] using h₂ k) (h₁ k)
  have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have key (t : Fin N → Fin 2) (ht : ∀ k, k ≠ i → k ≠ j → t k = u k) (hti : s i = t i)
      (htj : s j = t j) : s = t := funext fun k => by
    rcases eq_or_ne k i with rfl | hk
    · exact hti
    rcases eq_or_ne k j with rfl | hk'
    · exact htj
    rw [h k hk hk', ht k hk hk']
  rcases eq_or_ne i j with rfl | hij
  · rcases h01 (s i) with h | h
    · exact Or.inl (key u (fun _ _ _ => rfl) (h.trans hi.symm) (h.trans hi.symm))
    · exact Or.inr (Or.inl (key _ (fun k hk _ => update_of_ne hk ..) (by simpa) (by simpa)))
  rcases h01 (s i) with h | h <;> rcases h01 (s j) with h' | h'
  · exact Or.inl (key u (fun _ _ _ => rfl) (h.trans hi.symm) (h'.trans hj.symm))
  · exact Or.inr (Or.inr (Or.inl (key _ (fun k _ hk => update_of_ne hk ..)
      (by simp [h, hi, hij]) (by simpa))))
  · exact Or.inr (Or.inl (key _ (fun k hk _ => update_of_ne hk ..) (by simpa)
      (by simp [h', hj, hij.symm])))
  · exact Or.inr (Or.inr (Or.inr (key _ (fun k hk hk' => by simp [hk, hk']) (by simp [h, hij])
      (by simpa))))

/-- **The faces.**  Let the maps `g` of the pairs be taken with the orientations `ε` of the spaces
of metrics, and let the differential square to zero.  Then the two composites of the maps of the
edges around a face of the cube are chain homotopic, and the map of the diagonal is the chain
homotopy: `g_vu g_wv - g_v'u g_wv' = d_u g_wu + g_wu d_w`. -/
theorem face_homotopy {ε : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤ} (hε : IsMetricOrientation ε)
    (h : IsCubeComplexOf D (fun v u hu => ε v u • m v u hu) d F) (hd : d ∘ₗ d = 0)
    {w v v' u : Fin N → Fin 2} {i j : Fin N} (hij : i < j) (hi : u i = 0) (hj : u j = 0)
    (hv : v = update u i 1) (hv' : v' = update u j 1) (hw : w = update v j 1)
    (h₁ : u < v) (h₂ : v < w) (h₁' : u < v') (h₂' : v' < w) (h₀ : u < w) (c : M w) :
    m v u h₁ (m w v h₂ c) - m v' u h₁' (m w v' h₂' c) = D u (m w u h₀ c) + m w u h₀ (D w c) := by
  obtain ⟨e, H⟩ := exists_exhibits h
  have h0 : ∑ s, part e d s u (part e d w s c) = 0 := by
    have h1 : e (d (d (e.symm (DirectSum.of M w c)))) u = 0 := by
      rw [show d (d (e.symm (DirectSum.of M w c))) = 0 from LinearMap.congr_fun hd _, map_zero]
      rfl
    exact (apply_eq_sum e _ u).symm.trans h1
  have hne : v ≠ v' := fun h => by
    have := congrFun (hv.symm.trans (h.trans hv')) i
    rw [update_self, update_of_ne hij.ne, hi] at this
    exact absurd this (by decide)
  have hs : ∑ s, part e d s u (part e d w s c) =
      ∑ s ∈ {u, v, v', w}, part e d s u (part e d w s c) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_).symm
    by_cases h1 : u ≤ s
    · by_cases h2 : s ≤ w
      · refine absurd ?_ hs
        subst hw hv hv'
        simpa using eq_of_mem_face hi hj h1 h2
      · rw [H.part_eq_zero _ _ _ h2, map_zero]
    · exact H.part_eq_zero _ _ _ h1
  rw [hs, Finset.sum_insert (by simp [h₁.ne, h₁'.ne, h₀.ne]), Finset.sum_insert
    (by simp [hne, h₂.ne]), Finset.sum_insert (by simp [h₂'.ne]), Finset.sum_singleton,
    H.part_self, H.part_self, H.part_of_lt _ _ h₁, H.part_of_lt _ _ h₁', H.part_of_lt _ _ h₂,
    H.part_of_lt _ _ h₂', H.part_of_lt _ _ h₀, H.part_of_lt _ _ h₀] at h0
  have hvj : v j = 0 := by rw [hv, update_of_ne hij.ne', hj]
  have hvi' : v' i = 0 := by rw [hv', update_of_ne hij.ne, hi]
  have hw' : w = update v' i 1 := by rw [hw, hv, hv', update_comm hij.ne]
  have hsum {s : Fin N → Fin 2} {k : Fin N} (hk : s k = 0) :
      ∑ l, (update s k 1 l : ℕ) = ∑ l, (s l : ℕ) + 1 := by
    have h := weight_update hk
    unfold weight at h
    exact_mod_cast h
  have hdw : differing w v = {j} ∧ differing w v' = {i} ∧ differing v u = {i} ∧
      differing v' u = {j} ∧ (differing w u).card = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hw, differing_update hvj]
    · rw [hw', differing_update hvi']
    · rw [hv, differing_update hi]
    · rw [hv', differing_update hj]
    · have h2 : differing w u = {i, j} := by
        ext k
        rcases eq_or_ne k j with rfl | hk
        · simp [differing, hw, hj]
        rcases eq_or_ne k i with rfl | hk'
        · simp [differing, hw, hv, hk, hi]
        · simp [differing, hw, hv, hk, hk']
      rw [h2, Finset.card_pair hij.ne]
  set σ : ℤ := (-1) ^ (∑ k, (u k : ℕ)) with hσ
  have hσσ : σ * σ = 1 := by rw [hσ, ← mul_pow]; simp
  have e1 : (-1 : ℤ) ^ cubeExponent v u = -σ := by
    rw [hv, cubeExponent_update hi, hsum hi, pow_succ, mul_neg_one]
  have e1' : (-1 : ℤ) ^ cubeExponent v' u = -σ := by
    rw [hv', cubeExponent_update hj, hsum hj, pow_succ, mul_neg_one]
  have e3 : (-1 : ℤ) ^ (∑ k, (w k : ℕ)) = σ := by
    rw [hw, hsum hvj, hv, hsum hi, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
  have e2 : (-1 : ℤ) ^ cubeExponent w v = σ := by rw [← e3, hw, cubeExponent_update hvj]
  have e2' : (-1 : ℤ) ^ cubeExponent w v' = σ := by rw [← e3, hw', cubeExponent_update hvi']
  have e0 : (-1 : ℤ) ^ cubeExponent w u = -σ := by
    rw [cubeExponent, hdw.2.2.2.2, pow_add, e3]
    norm_num
  have hη : ε w v * ε v u = -ε w u := by
    rw [hε.2 w v u h₂ h₁, hdw.1, hdw.2.2.1]
    simp [Finset.filter_eq', hij]
  have hη' : ε w v' * ε v' u = ε w u := by
    rw [hε.2 w v' u h₂' h₁', hdw.2.1, hdw.2.2.2.1]
    simp [Finset.filter_eq', hij.not_gt]
  have hη1 : ε w u * ε w u = 1 := by
    have h1 : ε w v' * ε w v' = 1 := by rw [hw', hε.1 v' i hvi', ← mul_pow]; simp
    have h2 : ε v' u * ε v' u = 1 := by rw [hv', hε.1 u j hj, ← mul_pow]; simp
    rw [← hη', mul_mul_mul_comm, h1, h2, one_mul]
  simp only [AddMonoidHom.smul_apply, map_zsmul, e1, e1', e2, e2', e0, e3, smul_smul] at h0
  have c0 : σ * (-σ * ε w u) = -ε w u := by linear_combination -ε w u * hσσ
  have c1 : -σ * (σ * ε w v * ε v u) = ε w u := by
    linear_combination -(ε w v * ε v u) * hσσ - hη
  have c2 : -σ * (σ * ε w v' * ε v' u) = -ε w u := by
    linear_combination -(ε w v' * ε v' u) * hσσ - hη'
  have c3 : -σ * (σ * ε w u) = -ε w u := by linear_combination -ε w u * hσσ
  rw [c0, c1, c2, c3] at h0
  have h1 : ε w u • (m v u h₁ (m w v h₂ c) - m v' u h₁' (m w v' h₂' c) -
      (D u (m w u h₀ c) + m w u h₀ (D w c))) = 0 := by
    rw [← h0]
    module
  have h2 := congrArg (ε w u • ·) h1
  simp only [smul_smul, hη1, one_smul, smul_zero] at h2
  exact sub_eq_zero.1 h2

/-- **An example on the point.**  For the chain group `ℤ` with the differential zero, the group `ℤ`
with the differential zero and the filtration that is everything up to the step `0` and zero from
the step `1` on is a complex on the cube with one vertex. -/
theorem isCubeComplexOf_point :
    IsCubeComplexOf (M := fun _ : Fin 0 → Fin 2 => ℤ) (fun _ => 0) (fun _ _ _ => 0)
      (0 : ℤ →ₗ[ℤ] ℤ) fun q => if q ≤ 0 then ⊤ else ⊥ := by
  refine ⟨sumUniqueEquiv (Fin 0 → Fin 2) fun _ => ℤ, fun q x => ?_,
    fun v u c hu => absurd (Subsingleton.elim u v).le hu, fun v c => by simp,
    fun v u h => absurd (Subsingleton.elim u v) h.ne⟩
  have he (v : Fin 0 → Fin 2) : sumUniqueEquiv (Fin 0 → Fin 2) (fun _ => ℤ) x v = x := by
    rw [sumUniqueEquiv_apply, of_const_apply, if_pos (Subsingleton.elim _ _)]
  simp only [he, Finset.univ_eq_empty, Finset.sum_empty]
  split_ifs with hq
  · simp [hq]
  · simp [not_le.1 hq]

open FurtherProofs.SingularCube in
/-- **An example on the interval**: the mapping cone of the identity of the group `ℤ/9` with the
differential `3`.  It is a complex with these differentials at both vertices and the identity along
the edge, and its differential squares to zero. -/
theorem exists_isCubeComplexOf_cone :
    ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (F : ℤ → Submodule ℤ C),
      IsCubeComplexOf (M := fun _ : Fin 1 → Fin 2 => ZMod 9) (fun _ => 3 • AddMonoidHom.id _)
        (fun _ _ _ => AddMonoidHom.id _) d F ∧ d ∘ₗ d = 0 := by
  have h : IsComplexOn (signedMap (M := fun _ : Fin 1 → Fin 2 => ZMod 9)
      (fun _ => 3 • AddMonoidHom.id _) fun _ _ _ => AddMonoidHom.id _) Finset.univ := by
    intro v _ w _ c
    have h01 : (![0] : Fin 1 → Fin 2) < ![1] := lt_of_le_of_ne (fun _ => by simp) (by decide)
    have hu : (Finset.univ : Finset (Fin 1 → Fin 2)) = {![0], ![1]} := by decide
    have he : cubeExponent (![1] : Fin 1 → Fin 2) ![0] = 1 := by decide
    rw [hu, Finset.sum_pair h01.ne]
    rcases cube_one_cases v with rfl | rfl <;> rcases cube_one_cases w with rfl | rfl
    all_goals
      simp only [signedMap_self, signedMap_of_lt h01, signedMap_eq_zero h01.not_ge, he,
        Fin.sum_univ_one, Matrix.cons_val_fin_one, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply]
      revert c
      decide
  exact let ⟨C, _, d, hd, F, h, _⟩ := FurtherProofs.SingularCube.exists_isCubeComplexOf h
    ⟨C, _, d, F, h, hd⟩

/-- What fails: the zero map is not the differential of a complex with these data, because the part
of the differential along the edge is minus the identity. -/
theorem not_isCubeComplexOf_cone_zero (F : ℤ → Submodule ℤ C) :
    ¬IsCubeComplexOf (M := fun _ : Fin 1 → Fin 2 => ZMod 9) (fun _ => 3 • AddMonoidHom.id _)
      (fun _ _ _ => AddMonoidHom.id _) (0 : C →ₗ[ℤ] C) F := by
  rintro ⟨e, -, -, -, h⟩
  have h1 := h ![1] ![0] (lt_of_le_of_ne (fun _ => by simp) (by decide)) 1
  rw [LinearMap.zero_apply, map_zero, DirectSum.zero_apply, AddMonoidHom.id_apply] at h1
  exact absurd h1 (by decide)

end General

/-! ### The signs and the orientations of the spaces of metrics -/

section Signs

variable {N : ℕ}

/-- The exponent of the signs is Kronheimer and Mrowka's `s(v, u)`. -/
theorem cubeExponent_eq_signFunction {v u : Fin N → Fin 2} (h : u ≤ v) :
    (cubeExponent v u : ℤ) =
      InstantonFloer.signFunction (fun k => ((v k : ℕ) : ℤ)) fun k => ((u k : ℕ) : ℤ) := by
  have hl : ∑ k, |((v k : ℕ) : ℤ) - ((u k : ℕ) : ℤ)| = (differing v u).card := by
    rw [differing, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ∀ a b : Fin 2, b ≤ a →
        |((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)| = if a ≠ b then 1 else 0 := by decide
    exact hk (v k) (u k) (h k)
  rw [InstantonFloer.signFunction, hl, cubeExponent]
  rcases Nat.eq_zero_or_pos (differing v u).card with h0 | h0
  · simp [h0]
  · push_cast [Nat.cast_sub h0]
    rfl

/-- On the square the exponent `s` of an edge is `2` or `1`, the sum of the coordinates of its upper
vertex, and that of the diagonal is `3`: in a complex on a square of groups the part along the
diagonal is minus the given map. -/
theorem exponents_square :
    (∀ (M : (Fin 2 → Fin 2) → Type) [∀ v, AddCommGroup (M v)] (D : ∀ v, M v →+ M v)
        (m : ∀ v u, u < v → M v →+ M u) (C : Type) [AddCommGroup C] (d : C →ₗ[ℤ] C) F,
      IsCubeComplexOf D m d F → ∃ e : C ≃+ DirectSum (Fin 2 → Fin 2) M, ∀ h c,
        e (d (e.symm (DirectSum.of M ![1, 1] c))) ![0, 0] = -m ![1, 1] ![0, 0] h c) ∧
    cubeExponent (![1, 1] : Fin 2 → Fin 2) ![0, 1] = 2 ∧
      cubeExponent (![1, 1] : Fin 2 → Fin 2) ![1, 0] = 2 ∧
      cubeExponent (![1, 0] : Fin 2 → Fin 2) ![0, 0] = 1 ∧
      cubeExponent (![1, 1] : Fin 2 → Fin 2) ![0, 0] = 3 := by
  refine ⟨fun M _ D m C _ d F ⟨e, _, _, _, he⟩ => ⟨e, fun h c => (he _ _ h c).trans ?_⟩, by decide⟩
  rw [show cubeExponent (![1, 1] : Fin 2 → Fin 2) ![0, 0] = 3 by decide]
  simp

/-- **Lemma 6.2 with formula (41).**  The orientations `(-1)^δ` with
`δ(v, u) = ∑_{i ∈ I} ∑_{l < i} u_l`, relative to the increasing order of the coordinates, compose
along the faces. -/
theorem isMetricOrientation_standard :
    IsMetricOrientation fun v u : Fin N → Fin 2 =>
      (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Finset.Iio i, (u l : ℕ)) :=
  FurtherProofs.SingularCube.isMetricOrientation_sum

/-- Two families of orientations of the spaces of metrics agree. -/
theorem eq_of_isMetricOrientation {ε ε' : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤ}
    (hε : IsMetricOrientation ε) (hε' : IsMetricOrientation ε') {v u : Fin N → Fin 2} (h : u < v) :
    ε v u = ε' v u := by
  induction u using WellFoundedGT.induction with
  | ind u ih =>
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
    have h01 : u i = 0 ∧ v i = 1 := by
      have h : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
      exact h _ _ hi
    have hup : update u i 1 ≤ v := update_le_iff.2 ⟨h01.2.ge, fun k _ => hle k⟩
    rcases hup.eq_or_lt with rfl | hlt
    · rw [hε.1 u i h01.1, hε'.1 u i h01.1]
    · rw [hε.2 v _ u hlt (lt_update h01.1), hε'.2 v _ u hlt (lt_update h01.1),
        ih _ (lt_update h01.1) hlt, hε.1 u i h01.1, hε'.1 u i h01.1]

/-- On the square the orientations of the edges and of the diagonal are `1`, `-1`, `1`, `1` and
`1`. -/
theorem orientations_square {ε : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℤ}
    (hε : IsMetricOrientation ε) :
    ε ![1, 1] ![0, 1] = 1 ∧ ε ![1, 1] ![1, 0] = -1 ∧ ε ![0, 1] ![0, 0] = 1 ∧
      ε ![1, 0] ![0, 0] = 1 ∧ ε ![1, 1] ![0, 0] = 1 := by
  have h (v u : Fin 2 → Fin 2) (h : ∀ i, u i ≤ v i) (h' : u ≠ v) :=
    eq_of_isMetricOrientation hε isMetricOrientation_standard (lt_of_le_of_ne h h')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact (h _ _ (by decide) (by decide)).trans (by decide)

/-- The values at pairs that are not `v > u` do not matter: the standard orientations with the
value `0` at those pairs qualify too. -/
theorem isMetricOrientation_supported :
    IsMetricOrientation fun v u : Fin N → Fin 2 =>
      if (∀ i, u i ≤ v i) ∧ u ≠ v then (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Finset.Iio i, (u l : ℕ))
        else 0 := by
  have h (v u : Fin N → Fin 2) (h : u < v) : (∀ i, u i ≤ v i) ∧ u ≠ v := ⟨fun i => h.le i, h.ne⟩
  obtain ⟨h1, h2⟩ := isMetricOrientation_standard (N := N)
  refine ⟨fun u i hi => (if_pos (h _ _ (lt_update hi))).trans (h1 u i hi), fun w v u hv hu => ?_⟩
  dsimp only
  rw [if_pos (h _ _ hv), if_pos (h _ _ hu), if_pos (h _ _ (hu.trans hv))]
  exact h2 w v u hv hu

end Signs

/-! ### The cube complex of a cube of resolutions -/

section Resolutions

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o} {C : Type}
  [AddCommGroup C] {d : C →ₗ[ℤ] C} {F : ℤ → Submodule ℤ C}

variable (X) in
/-- The balls of the crossings in the 3-sphere. -/
abbrev pieceBall (i : Fin P.numCrossings) : Set ℍ[ℝ] := crossingBalls X.chart {i}

variable (X) in
/-- The data on the cobordism of a pair of vertices of a cube of resolutions. -/
abbrev pairData (v u : Fin P.numCrossings → Fin 2) (h : u < v) :
    CobordismData (hopfSurface (X.surface v u h.le).carrier (X.ball u)) (X.aux v) (X.aux u) :=
  X.cobordism v u h.le

variable (X) in
/-- The instanton chain group of a vertex of a cube of resolutions. -/
abbrev vertexGroup (v : Fin P.numCrossings → Fin 2) : Type := FloerChain (X.aux v) (X.field v)

variable (X) in
/-- The differential of the instanton complex of a vertex of a cube of resolutions. -/
abbrev vertexMap (v : Fin P.numCrossings → Fin 2) : vertexGroup X v →+ vertexGroup X v :=
  floerDifferential (X.aux v) (X.field v)

variable (X) in
/-- The chain map of the cobordism of a pair of vertices of a cube of resolutions. -/
abbrev pairChainMap (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) :
    vertexGroup X v →+ vertexGroup X u :=
  cobordismChainMap (X.cobordism v u h) (X.complex v u h) (X.hasNoClosedComponent v u h)
    (X.isRegular v u h) ⟨X.base v, X.base_isFraming v⟩ ⟨X.base u, X.base_isFraming u⟩

variable (X) in
/-- The count over the family of metrics of a pair of vertices of a cube of resolutions, with the
perturbations `f` and the functions `χ` that move the pieces. -/
abbrev pairFamilyMap (f : PairFunctions P.numCrossings) (χ : Fin P.numCrossings → ℍ[ℝ] → ℝ)
    (v u : Fin P.numCrossings → Fin 2) (h : u < v) : vertexGroup X v →+ vertexGroup X u :=
  TranslationFamily.chainMap (differing v u) (differing_nonempty h)
    (movedSlice (pieceBall X) (differing v u) (hopfSurface (X.surface v u h.le).carrier (X.ball u))
      (pairData X v u h).sheet)
    (movedGram (pieceBall X) (differing v u) (pairData X v u h).metric)
    (staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u
      (f v u))
    (carriedConnection χ (pairData X v u h).model)
    (movedGram (pieceBall X) (differing v u) (X.complex v u h.le).toFun) χ (X.base v) (X.base u)

/-- A cube complex of a cube of resolutions is a complex on the cube of the chain groups.  Along the
edges its maps are those of the cobordisms, and for the longer pairs they are the counts over the
families of metrics, with perturbations for which the moduli spaces are regular. -/
theorem exists_isCubeComplexOf (h : X.IsCubeComplex d F) :
    ∃ ε f χ, ∃ m : ∀ v u, u < v → vertexGroup X v →+ vertexGroup X u,
      (∀ v u h, ((differing v u).card = 1 → m v u h = pairChainMap X v u (le_of_lt h)) ∧
        ((differing v u).card ≠ 1 → m v u h = pairFamilyMap X f χ v u h)) ∧
      IsMetricOrientation ε ∧ IsCubeComplexOf (vertexMap X) (fun v u h => ε v u • m v u h) d F ∧
      IsFamilyPerturbation X.aux (pairData X) (pieceBall X) χ 1 f :=
  let ⟨_, ε, f, χ, hε, _, hf, h⟩ := h
  ⟨ε, f, χ, _, fun _ _ _ => ⟨fun h => if_pos h, fun h => if_neg h⟩, hε, h, hf⟩

/-- The cube complexes are built over families of metrics that move one saddle for each changed
crossing: on the surface of the pair `v > u` the time has `|v - u|₁` critical points. -/
theorem ncard_isTimeCritical (h : X.IsCubeComplex d F) {v u : Fin P.numCrossings → Fin 2}
    (hu : u < v) :
    {p | IsTimeCritical (hopfSurface (X.surface v u hu.le).carrier (X.ball u)) p}.ncard =
      (differing v u).card := by
  obtain ⟨-, ⟨-, hB⟩, -, σ, b, hb, hc⟩ := h.1 v u hu
  have h0 (S : Set (ℝ × ℍ[ℝ])) : movedSurface (pieceBall X) (differing v u) S 0 = S := by
    simp [movedSurface, movedTime]
  have hs : {p | IsTimeCritical (hopfSurface (X.surface v u hu.le).carrier (X.ball u)) p} =
      (fun i => (σ i, b i)) '' (differing v u) := by
    ext p
    have h1 := (hc σ).2 p
    rw [sub_self, h0] at h1
    simpa [eq_comm] using h1
  rw [hs, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro i hi j hj hij
  have hij : b i = b j := congrArg Prod.snd hij
  by_contra hne
  exact (hB hi hj hne).le_bot ⟨(hb i hi).1, hij ▸ (hb j hj).1⟩

/-- Away from the balls of the crossings at which the vertices `v` and `u` differ, the metric of the
cobordism from `K_v` to `K_u` is the product of the line with the metric of `K_v`. -/
theorem metric_eq_productGram (h : X.IsCubeComplex d F) {v u : Fin P.numCrossings → Fin 2}
    (hu : u < v) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hB : ∀ i ∈ differing v u, x ∉ pieceBall X i)
    (hS : (t, x) ∉ hopfSurface (X.surface v u hu.le).carrier (X.ball u)) :
    (pairData X v u hu).metric t x = productGram ((X.aux v).metric x) := by
  obtain ⟨-, -, ⟨g₁, g₀, hg⟩, -⟩ := h.1 v u hu
  have h1 := (hg t x hx).1 (.inr hB)
  have h0 := fun h => hS (h1.1.2 h)
  rw [h1.2 hS, ← ((hg 0 x hx).1 (.inl le_rfl)).2 h0]
  exact (pairData X v u hu).metric_ends.1 0 le_rfl x hx fun i θ e =>
    h0 (((pairData X v u hu).mem_iff_of_nonpos 0 le_rfl x).2 ⟨i, θ, e⟩)

/-- **The first page.**  If the differential of a cube complex squares to zero, its spectral
sequence converges and its first page is the sum of the groups `I♯(K_v)` with the differential
`d₁ = ∑ (-1)^{δ̃(v, u)} I♯(S_vu)`. -/
theorem exists_firstPage (h : X.IsCubeComplex d F) (hd : d ∘ₗ d = 0) :
    Converges d d F F F ∧ ∃ e : (DirectSum ℤ fun q => page d d F F F 1 q) ≃+
        DirectSum (Fin P.numCrossings → Fin 2) fun v =>
          unreducedHomology (X.ball v) (X.aux v) (X.field v),
      ∀ (q : ℤ) (x : page d d F F F 1 q),
        e (DirectSum.of (fun q => page d d F F F 1 q) (q + 1)
            (pageDifferential d d d F F F F hd hd 1 q x)) =
          X.firstDifferential (e (DirectSum.of (fun q => page d d F F F 1 q) q x)) := by
  obtain ⟨ε, _, _, m, hm, hε, hc, -⟩ := exists_isCubeComplexOf h
  obtain ⟨e, H⟩ := exists_exhibits hc
  obtain ⟨φ, hφ⟩ := GaugeAnalysis.CubePages.exists_firstPage H hε hd
  refine ⟨GaugeAnalysis.CubePages.converges H hd, φ, fun q x => (hφ q x).trans ?_⟩
  refine DFunLike.congr_fun ?_ _
  show cubeDifferential _ _ = cubeDifferential _ _
  congr 1
  funext u i hi
  exact congrArg (inducedHom _ _) ((hm _ _ (lt_update hi)).1 (by rw [differing_update hi]; rfl))

/-- **The faces.**  If the differential of a cube complex squares to zero, there are perturbations
over the families of metrics, with regular moduli spaces, such that for every face of the cube the
count over the family of its diagonal is a chain homotopy between the two composites of the chain
maps of the cobordisms around the face. -/
theorem exists_homotopy (h : X.IsCubeComplex d F) (hd : d ∘ₗ d = 0) :
    ∃ f χ, (∀ i j u v v' w, i < j ∧ u i = 0 ∧ u j = 0 ∧ v = update u i 1 ∧ v' = update u j 1 ∧
        w = update v j 1 → ∀ h₁ h₂ h₁' h₂' h₀,
        (pairChainMap X v u h₁).comp (pairChainMap X w v h₂) -
            (pairChainMap X v' u h₁').comp (pairChainMap X w v' h₂') =
          (vertexMap X u).comp (pairFamilyMap X f χ w u h₀) +
            (pairFamilyMap X f χ w u h₀).comp (vertexMap X w)) ∧
      IsFamilyPerturbation X.aux (pairData X) (pieceBall X) χ 1 f := by
  obtain ⟨ε, f, χ, m, hm, hε, hc, hf⟩ := exists_isCubeComplexOf h
  refine ⟨f, χ, fun i j u v v' w ⟨hij, hi, hj, hv, hv', hw⟩ _ _ _ _ h₀ =>
    AddMonoidHom.ext fun c => ?_, hf⟩
  have hvj : v j = 0 := by rw [hv, update_of_ne hij.ne', hj]
  have hvi' : v' i = 0 := by rw [hv', update_of_ne hij.ne, hi]
  have hw' : w = update v' i 1 := by rw [hw, hv, hv', update_comm hij.ne]
  have h1 : u < v := hv ▸ lt_update hi
  have h2 : v < w := hw ▸ lt_update hvj
  have h1' : u < v' := hv' ▸ lt_update hj
  have h2' : v' < w := hw' ▸ lt_update hvi'
  have hcard : (differing w u).card ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h
    have hmem (l : Fin P.numCrossings) (hl : w l ≠ u l) : l = k := by
      simpa [hk] using (show l ∈ differing w u from Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)
    exact hij.ne ((hmem i (by simp [hw, hv, hij.ne, hi])).trans (hmem j (by simp [hw, hj])).symm)
  have key := face_homotopy hε hc hd hij hi hj hv hv' hw h1 h2 h1' h2' h₀ c
  rwa [(hm _ _ h₀).2 hcard, (hm _ _ h1).1 (by rw [hv, differing_update hi]; rfl),
    (hm _ _ h2).1 (by rw [hw, differing_update hvj]; rfl),
    (hm _ _ h1').1 (by rw [hv', differing_update hj]; rfl),
    (hm _ _ h2').1 (by rw [hw', differing_update hvi']; rfl)] at key

/-- For a diagram without crossings the cube complexes are the complexes on the point with the
chain complex of its one link. -/
theorem isCubeComplex_iff_of_eq_zero (hP : P.numCrossings = 0) :
    X.IsCubeComplex d F ↔ IsCubeComplexOf (fun v => floerDifferential (X.aux v) (X.field v))
      (fun v u h => pairChainMap X v u h.le) d F := by
  have : IsEmpty (Fin P.numCrossings) := by rw [hP]; infer_instance
  have h0 {v u : Fin P.numCrossings → Fin 2} : ¬u < v := fun h => h.ne (Subsingleton.elim _ _)
  constructor
  · rintro ⟨-, ε, f, χ, -, -, -, h⟩
    convert h using 4 with v u h
    exact absurd h h0
  · intro h
    refine ⟨fun _ _ h => absurd h h0, _, fun v _ _ _ => (X.aux v).perturbation, fun _ _ => 0,
      isMetricOrientation_standard, ⟨isEmptyElim, fun x => ⟨isEmptyElim, ?_⟩, isEmptyElim⟩,
      ⟨fun _ _ _ => rfl, fun _ _ h => absurd h h0, ⟨0, ?_⟩, fun _ _ h => absurd h h0⟩, ?_⟩
    · simp
    · intro v s u _ _ τ _ t
      obtain rfl := Subsingleton.elim v s
      simp
    · convert h using 4 with v u h
      exact absurd h h0

/-- **A diagram without crossings.**  Its cube complexes are isomorphic to the instanton complex of
its link. -/
theorem exists_equiv_floerChain (h : X.IsCubeComplex d F) (hP : P.numCrossings = 0)
    (v : Fin P.numCrossings → Fin 2) : ∃ e : C ≃+ FloerChain (X.aux v) (X.field v),
      ∀ x, e (d x) = floerDifferential (X.aux v) (X.field v) (e x) :=
  exists_equiv_of_eq_zero hP ((isCubeComplex_iff_of_eq_zero hP).1 h) v

/-- What fails: on a group that is not zero the filtration of a cube complex is not constant. -/
theorem not_isCubeComplex_const [Nontrivial C] (E : Submodule ℤ C) :
    ¬X.IsCubeComplex d fun _ => E := fun h => by
  obtain ⟨_, _, _, _, -, -, hc, -⟩ := exists_isCubeComplexOf h
  obtain ⟨-, h1, h2, -⟩ := step_properties hc
  exact bot_ne_top (h2.symm.trans h1)

end Resolutions

/-! ### The choices for the pairs of vertices -/

/-- A cube complex of a cube of resolutions is a complex on the cube of the chain groups.  Its maps
are chosen by cases: the two vertices of the interval span an edge, the ends of the diagonal of the
square do not. -/
theorem exists_isCubeComplexOf_edgeCase :
    (∀ (P : Diagram.PD) (o : P.Orientation) (X : ResolutionCubeData P o) (C : Type) [AddCommGroup C]
        (d : C →ₗ[ℤ] C) F, X.IsCubeComplex d F → ∃ m,
      IsCubeComplexOf (fun v => floerDifferential (X.aux v) (X.field v)) m d F) ∧
    edgeCase (![1] : Fin 1 → Fin 2) ![0] 5 7 = 5 ∧
      edgeCase (![1, 1] : Fin 2 → Fin 2) ![0, 0] 5 7 = 7 :=
  ⟨fun _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, h⟩ => ⟨_, h⟩, by decide⟩

/-- Every cube complex of a cube of resolutions has functions that move the pieces.  Such functions
vanish on the balls of the other pieces.  For the points `1` and `-1` of the sphere in place of
balls, a smooth step in the real part and in its negative are such functions; what fails: the
constant functions `1`. -/
theorem exists_isPieceFunctions :
    (∀ (P : Diagram.PD) (o : P.Orientation) (X : ResolutionCubeData P o) (C : Type) [AddCommGroup C]
        (d : C →ₗ[ℤ] C) F, X.IsCubeComplex d F → ∃ χ,
      IsPieceFunctions (fun i => crossingBalls X.chart {i}) χ) ∧
    (∀ (B : Fin 2 → Set ℍ[ℝ]) χ, IsPieceFunctions B χ → ∀ x ∈ B 1, χ 0 x = 0) ∧
    IsPieceFunctions (fun i : Fin 2 => if i = 0 then {1} else {-1})
      (fun i x => Real.smoothTransition (if i = 0 then x.re else -x.re)) ∧
    ¬IsPieceFunctions (fun i : Fin 2 => if i = 0 then {1} else {-1}) fun _ _ => 1 := by
  have key (B : Fin 2 → Set ℍ[ℝ]) (χ) (h : IsPieceFunctions B χ) (x) (hx : x ∈ B 1) :
      χ 0 x = 0 := by
    have h1 := h.2.1 x
    rw [Fin.sum_univ_two, h.2.2 1 x hx] at h1
    linarith [h1.1 0]
  refine ⟨fun _ _ _ _ _ _ _ ⟨_, _, _, χ, _, h, _⟩ => ⟨χ, h⟩, key,
    ⟨fun i => ?_, fun x => ⟨fun i => Real.smoothTransition.nonneg _, ?_⟩, fun i x hx => ?_⟩,
    fun h => one_ne_zero (key _ _ h (-1) rfl)⟩
  · intro x hx
    have h0 : ‖x‖ ≠ 0 := fun h => by
      have h' : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := hx
      simp [norm_eq_zero.1 h] at h'
    have h1 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => (‖y‖⁻¹ • y).re) x := by
      have h := ContDiffAt.comp (n := ∞) x (innerSL ℝ (1 : ℍ[ℝ])).contDiff.contDiffAt
        (((contDiffAt_norm ℝ (norm_ne_zero_iff.1 h0)).inv h0).smul contDiffAt_id)
      simpa [Function.comp_def, Quaternion.inner_def] using h
    refine ContDiffAt.contDiffWithinAt (Real.smoothTransition.contDiff.contDiffAt.comp x ?_)
    fin_cases i
    exacts [h1, h1.neg]
  · rw [Fin.sum_univ_two]
    rcases le_total x.re 0 with h | h
    · simpa [Real.smoothTransition.zero_of_nonpos h] using Real.smoothTransition.le_one _
    · simpa [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 h)] using
        Real.smoothTransition.le_one _
  · fin_cases i <;> obtain rfl := hx <;> simp

/-- The functions that move the pieces are smooth: `|re x|` is between zero and one on the sphere
and one at the point `1`, but it has a kink where the real part is zero and does not qualify. -/
theorem not_isPieceFunctions_abs :
    ¬IsPieceFunctions (fun _ : Fin 1 => {1}) fun _ x => min 1 |x.re| := by
  intro h
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℍ[ℝ], u.re = 0 ∧ u.imI = 1 := ⟨imUnit 0, rfl, rfl⟩
  let c : ℝ → ℍ[ℝ] := fun t => t • (1 : ℍ[ℝ]) + u
  have hre (t : ℝ) : (c t).re = t := by simp [c, hu]
  have hne (t : ℝ) : ‖c t‖ ≠ 0 := fun h0 => by
    have h1 : (c t).imI = 0 := by rw [norm_eq_zero.1 h0]; rfl
    simp [c, hu'] at h1
  have hle (x : ℍ[ℝ]) : |x.re| ≤ ‖x‖ := abs_le_of_sq_le_sq (by
    rw [sq ‖x‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]) (norm_nonneg _)
  have h1 (t : ℝ) : ‖‖c t‖⁻¹ • c t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne t)]
  have hd : DifferentiableAt ℝ c 0 := by fun_prop
  have hV : {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ℍ[ℝ]) 1} ∈ nhds (c 0) := by
    filter_upwards [isOpen_ne.mem_nhds (norm_ne_zero_iff.1 (hne 0))] with x hx
    simp [norm_smul, hx]
  have hF := ((h.1 0).differentiableOn (by simp)).differentiableAt hV
  refine not_differentiableAt_abs_zero (((hd.norm ℝ (norm_ne_zero_iff.1 (hne 0))).mul
    (hF.comp (0 : ℝ) hd)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [min_eq_right ((hle _).trans_eq (h1 t)), Quaternion.re_smul, hre, smul_eq_mul, abs_mul,
    abs_inv, abs_norm, mul_inv_cancel_left₀ (hne t)]

end CubeComplexSanity

end SingularInstanton

/-! ### The families of metrics and their broken metrics -/

namespace Supplements.CubeComplexSanity

open SingularInstanton SingularInstanton.CubeComplexSanity
open scoped Quaternion

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}

/-- **The families of metrics.**  The cobordisms of every cube of resolutions have the families of
metrics over which a cube complex counts, so that this condition is no restriction on the cube. -/
theorem isFamilyStructure {v u : Fin P.numCrossings → Fin 2} (h : u < v) :
    IsFamilyStructure v u (pieceBall X)
      (hopfSurface (X.surface v u h.le).carrier (X.ball u)) (pairData X v u h).metric :=
  FurtherProofs.SingularCube.isFamilyStructure X h

/-- The perturbations on two static slices agree when the slices and the functions on them do. -/
theorem staticPerturbation_congr {N : ℕ} {V : (Fin N → Fin 2) → Set ℍ[ℝ]}
    {g : (Fin N → Fin 2) → Gram} {v u v' u' : Fin N → Fin 2} {f f' : (Fin N → ℝ) → ℝ → Form → ℝ}
    {τ τ' : Fin N → ℝ} {t t' : ℝ}
    (h : IsStatic (differing v u) τ t ↔ IsStatic (differing v' u') τ' t')
    (hs : sliceVertex v u τ t = sliceVertex v' u' τ' t') (hf : f τ t = f' τ' t') :
    staticPerturbation V g v u f τ t = staticPerturbation V g v' u' f' τ' t' := by
  funext b
  unfold staticPerturbation
  rw [hs, hf]
  by_cases h' : IsStatic (differing v u) τ t
  · rw [if_pos h', if_pos (h.1 h')]
  · rw [if_neg h', if_neg (h'.imp h.2)]

variable (X) in
/-- The perturbation term over the family of metrics of a pair of vertices. -/
abbrev pairPerturbation (f : PairFunctions P.numCrossings) (v u : Fin P.numCrossings → Fin 2) :
    (Fin P.numCrossings → ℝ) → ℝ → Form → Form :=
  staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u
    (f v u)

variable (X) in
/-- The connections on the slice of an edge at the time `t`. -/
abbrev edgeConnections (v u : Fin P.numCrossings → Fin 2) (t : ℝ) : Set Form :=
  sliceConnections (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) X.model v u
    0 t

/-- **The broken metrics of a face.**  Let the edges `w > v > u` change the crossings `i` and `j`.
Where the piece `i` comes long before the piece `j`, the perturbation over the family of metrics of
the diagonal `w > u` is that of the cobordism from `w` to `v` up to the piece `j`, and that of the
cobordism from `v` to `u` after the piece `i`, with the secondary perturbations of both cobordisms.
So the broken metrics carry the data of the composite of the two edges. -/
theorem perturbation_eq_edges {f : PairFunctions P.numCrossings}
    {χ : Fin P.numCrossings → ℍ[ℝ] → ℝ} {k : WithTop ℤ}
    (hf : IsFamilyPerturbation X.aux (pairData X) (pieceBall X) χ k f) :
    ∃ T, ∀ w v u (hv : v < w) (hu : u < v) i j, differing w v = {i} → differing v u = {j} →
      ∀ τ, τ i + T ≤ τ j → ∀ t b,
        (t + 1 ≤ τ j → b ∈ edgeConnections X w v (t - τ i) →
          pairPerturbation X f w u τ t b = (pairData X w v hv).perturbation (t - τ i) b) ∧
        (τ i + 2 ≤ t → b ∈ edgeConnections X v u (t - τ j) →
          pairPerturbation X f w u τ t b = (pairData X v u hu).perturbation (t - τ j) b) := by
  obtain ⟨-, hm, ⟨T, hT⟩, he⟩ := hf
  refine ⟨T, fun w v u hv hu i j hi hj τ hτ t b => ?_⟩
  have mem {v u : Fin P.numCrossings → Fin 2} {l} (hl : differing v u = {l}) (m) :
      v m ≠ u m ↔ m = l := by
    rw [← Finset.mem_singleton, ← hl, differing, Finset.mem_filter_univ]
  -- the perturbation at `τ` of an edge whose piece is `l` is that of its cobordism
  have edge {v u : Fin P.numCrossings → Fin 2} (h : u < v) {l} (hl : differing v u = {l})
      (hb : b ∈ edgeConnections X v u (t - τ l)) :
      pairPerturbation X f v u τ t b = (pairData X v u h).perturbation (t - τ l) b := by
    rw [← (he v u h).1 (hl ▸ Finset.card_singleton l) _ b hb]
    refine congr_fun (staticPerturbation_congr ?_ (funext fun m => ?_) ?_) b
    · simp only [IsStatic, hl, Finset.mem_singleton, forall_eq, Pi.zero_apply, sub_nonpos, zero_add,
        le_sub_iff_add_le']
    · by_cases hm : m = l
      · simp [sliceVertex, hm]
      · simp [sliceVertex, not_not.1 ((mem hl m).not.2 hm)]
    · rw [← (hm v u h).1 0 τ (τ l) (t - τ l) (by simp [hl]), sub_add_cancel]
  have h0 := hT w v u hv.le hu.le τ (by simpa [hi, hj] using hτ) t
  simp only [hi, hj, Finset.mem_singleton, exists_eq_left] at h0
  have hij : differing w u = {i, j} := by
    ext m
    rw [differing, Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton, ← mem hi,
      ← mem hj]
    have h1 := hv.le m
    have h2 := hu.le m
    grind
  -- between the two pieces the perturbation is that of the link at `v`
  have mid (h : τ i + 2 ≤ t) (h' : t + 1 ≤ τ j) : pairPerturbation X f w u τ t b =
      starTwo (X.aux v).metric
        (variation (X.ball v).arcLink.complement (X.aux v).perturbation b) := by
    have hs : sliceVertex w u τ t = v := by
      funext m
      unfold sliceVertex
      split_ifs with hm
      · exact not_not.1 ((mem hi m).not.2 fun e => by rw [e] at hm; linarith)
      · exact (not_not.1 ((mem hj m).not.2 fun e => hm (by rw [e]; linarith))).symm
    have ht : IsStatic (differing w u) τ t := by
      simp only [IsStatic, hij, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq]
      exact ⟨.inr (by linarith), .inl (by linarith)⟩
    rw [pairPerturbation, staticPerturbation, if_pos ht, hs, h0, if_neg h.not_gt, if_neg h'.not_gt,
      add_zero, add_zero]
  refine ⟨fun ht hb => ?_, fun ht hb => ?_⟩
  · by_cases h : t < τ i + 2
    · have ht' : t ≤ τ j := by linarith
      rw [← edge hv hi hb]
      refine congr_fun (staticPerturbation_congr ?_ (funext fun m => ?_) ?_) b
      · simp [IsStatic, hij, hi, ht']
      · unfold sliceVertex
        by_cases hm : m = j
        · rw [if_pos (hm ▸ ht'), if_pos (hm ▸ ht')]
        · rw [not_not.1 ((mem hj m).not.2 hm)]
      · rw [h0, if_pos h, if_neg ht.not_gt, add_zero, add_sub_cancel]
    · have h' := not_lt.1 h
      rw [mid h' ht, CobordismData.perturbation, endPerturbation, if_neg (by linarith),
        if_pos (by linarith), endCutoff, endBump, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * _) (by linarith), mul_zero, one_smul,
        zero_smul, add_zero]
  · by_cases h : τ j < t + 1
    · have ht' : τ i + 1 ≤ t := by linarith
      rw [← edge hu hj hb]
      refine congr_fun (staticPerturbation_congr ?_ (funext fun m => ?_) ?_) b
      · simp [IsStatic, hij, hj, ht']
      · unfold sliceVertex
        by_cases hm : m = i
        · have ht'' : ¬t ≤ τ m := by rw [hm]; linarith
          rw [if_neg ht'', if_neg ht'']
        · rw [not_not.1 ((mem hi m).not.2 hm)]
      · rw [h0, if_neg ht.not_gt, if_pos h, add_zero, add_sub_cancel]
    · have h' := not_lt.1 h
      rw [mid ht h', CobordismData.perturbation, endPerturbation, if_pos (by linarith), endCutoff,
        endBump, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * _) (by linarith), mul_zero, one_smul,
        zero_smul, add_zero]

end Supplements.CubeComplexSanity

end
