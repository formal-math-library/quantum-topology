/-
Images of subcomplexes under homeomorphisms that are piecewise linear there.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cone
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.SphereCone

/-!
# Images of subcomplexes

A homeomorphism of complexes that is piecewise linear on a subcomplex takes this to a subcomplex of
a subdivision.

## Main results

* `DefectTQFT.StratifiedComplex.exists_image_subcomplex`
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c}

/-- Finitely many affine functionals recognise the points of an embedded complex. -/
theorem exists_affine_tests {q : ℕ → ℕ → ℝ} (hq : Function.Injective (evalAt R q)) {T : Finset ℕ}
    (hT : ∀ i ∈ R.vertices, ∀ k ∉ T, q i k = 0) :
    ∃ Λ : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℝ), ∀ y ∈ range (evalAt R q), ∀ z : ℕ → ℝ, (∀ k ∉ T, z k = 0) →
      (∀ l ∈ Λ, 0 ≤ l y → 0 ≤ l z) → z ∈ range (evalAt R q) := by
  classical
  let a (t : Finset ℕ) : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) :=
    if h : t ∈ R.faces then (exists_affine_inverse hq h).choose else 0
  have ha (x : R.Space) : a (R.support x.1) (evalAt R q x) = x.1 := by
    simp only [a, dif_pos x.2.2.2.1]
    exact (exists_affine_inverse hq x.2.2.2.1).choose_spec x subset_rfl
  let p (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  -- the equations and the inequalities of a simplex
  let σ (t : Finset ℕ) : (ℕ → ℝ) →ᵃ[ℝ] ℝ :=
    (∑ i ∈ t, p i).toAffineMap.comp (a t) - AffineMap.const ℝ _ 1
  let φ (t : Finset ℕ) (k : ℕ) : (ℕ → ℝ) →ᵃ[ℝ] ℝ :=
    (∑ i ∈ t, q i k • p i).toAffineMap.comp (a t) - (p k).toAffineMap
  let E (t : Finset ℕ) := insert (σ t) (T.image (φ t))
  let Λ (t : Finset ℕ) := t.image (fun i => (p i).toAffineMap.comp (a t)) ∪ (E t ∪ (E t).image (-·))
  have hσ (t : Finset ℕ) (y : ℕ → ℝ) : σ t y = ∑ i ∈ t, a t y i - 1 := by simp [σ, p]
  have hφ (t : Finset ℕ) (k : ℕ) (y : ℕ → ℝ) : φ t k y = ∑ i ∈ t, q i k * a t y i - y k := by
    simp [φ, p]
  refine ⟨R.vertexFinset.powerset.biUnion Λ, ?_⟩
  rintro _ ⟨x, rfl⟩ z hz h
  set t := R.support x.1 with ht'
  have ht : t ∈ R.faces := x.2.2.2.1
  have hxq := evalAt_eq_sum R q x (subset_vertexFinset ht) subset_rfl
  replace h (l) (hl : l ∈ Λ t) : 0 ≤ l (evalAt R q x) → 0 ≤ l z :=
    h l (Finset.mem_biUnion.2 ⟨t, Finset.mem_powerset.2 (subset_vertexFinset ht), hl⟩)
  have hE (l) (hl : l ∈ E t) (h0 : l (evalAt R q x) = 0) : l z = 0 := by
    have h1 := h (-l) (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hl))) (by simp [h0])
    exact le_antisymm (by simpa using h1)
      (h l (Finset.mem_union_right _ (Finset.mem_union_left _ hl)) h0.ge)
  have h1 (i : ℕ) (hi : i ∈ t) : 0 ≤ a t z i :=
    h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) (by
      have := x.2.1 i
      rwa [← ha] at this)
  have h2 : ∑ i ∈ t, a t z i = 1 := by
    have := hE (σ t) (Finset.mem_insert_self _ _) (by
      rw [hσ, ht', ha, sum_eq_one R x (subset_vertexFinset ht) subset_rfl, sub_self])
    rwa [hσ, sub_eq_zero] at this
  have h3 : ∑ i ∈ t, a t z i • q i = z := by
    funext k
    rw [Finset.sum_apply]
    by_cases hk : k ∈ T
    · have := hE (φ t k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)) (by
        rw [hφ, ht', ha, hxq, Finset.sum_apply, sub_eq_zero]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      rw [hφ, sub_eq_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [hz k hk]
      exact Finset.sum_eq_zero fun i hi => by
        rw [Pi.smul_apply, hT i (mem_vertices_of_mem ht hi) k hk, smul_zero]
  have hw : (fun i => if i ∈ t then a t z i else 0) ∈ R.points := by
    refine mem_points_of_mem_faces ht (fun i => ?_) (fun i hi => if_neg hi)
      ((Finset.sum_congr rfl fun i hi => if_pos hi).trans h2)
    split_ifs with hi
    exacts [h1 i hi, le_rfl]
  refine ⟨⟨_, hw⟩, (evalAt_eq_sum R q _ (subset_vertexFinset ht) fun i hi => ?_).trans
    ((Finset.sum_congr rfl fun i hi => congrArg (· • q i) (if_pos hi)).trans h3)⟩
  by_contra h'
  exact (mem_support.1 hi).2 (if_neg h')

/-- A complex has a subdivision on whose open simplices the signs of given affine functionals do not
change. -/
theorem exists_sign_subdivision (Q : StratifiedComplex L c) (Λ : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℝ)) :
    ∃ (R : StratifiedComplex L c) (C : R.Space ≃ₜ Q.Space), (∀ x, IsPLAt C x) ∧
      ∀ l ∈ Λ, ∀ x y, R.support x.1 = R.support y.1 → 0 ≤ l (C x).1 → 0 ≤ l (C y).1 := by
  classical
  obtain ⟨K, hK, hKs, -, hsign⟩ := Q.realisation.exists_subdivision_sign_of_finite
    (finite_faces_realisation _) Λ.finite_toSet
  obtain ⟨R, q, C, -, hRK, -, hC, -⟩ :=
    exists_complex_of_triangulation Q K hK (hKs.trans (space_realisation _))
  refine ⟨R, C, isAffineSelectionAt_of_evalAt_eq (g := q) (g' := fun k => Pi.single k 1)
    (fun x y h => Subtype.ext ((evalAt_single x).symm.trans (h.trans (evalAt_single y)))) C
    fun z => (evalAt_single _).trans (hC z), fun l hl x y hxy hx => ?_⟩
  have hs : R.support x.1 ∈ R.faces := x.2.2.2.1
  have hval (z : R.Space) (hz : R.support z.1 = R.support x.1) :
      l (C z).1 = ∑ i ∈ R.support x.1, z.1 i * l (q i) := by
    rw [hC, evalAt_eq_sum R q z (subset_vertexFinset hs) hz.le, congrFun l.decomp _]
    simp only [Pi.add_apply, map_sum, map_smul, smul_eq_mul]
    conv_rhs => enter [2, i]; rw [congrFun l.decomp (q i), Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_eq_one R z (subset_vertexFinset hs) hz.le, one_mul]
  have hmem (i : ℕ) (hi : i ∈ R.support x.1) :
      q i ∈ convexHull ℝ ((R.support x.1).image q : Set (ℕ → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem q hi))
  rw [hval y hxy.symm]
  rcases hsign _ (hRK _ hs) l hl with h | h
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (y.2.1 i) (h _ (hmem i hi))
  · rw [hval x rfl] at hx
    refine (Finset.sum_eq_zero fun i hi => ?_).ge
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (x.2.1 i) (h _ (hmem i hi))).1 (le_antisymm
        (Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (x.2.1 i) (h _ (hmem i hi)))
          hx) i hi
    rw [(mul_eq_zero.1 h0).resolve_left (mem_support.1 hi).2, mul_zero]

/-- **The image of a subcomplex** under a homeomorphism that is piecewise linear on it is a
subcomplex of a subdivision. -/
theorem exists_image_subcomplex (g : P.Space ≃ₜ Q.Space) {A : Set (Finset ℕ)}
    (hsub : ∀ s ∈ A, ∀ t ⊆ s, t.Nonempty → t ∈ A) (hg : IsPLOn g {x | P.support x.1 ∈ A}) :
    ∃ (R : StratifiedComplex L c) (C : R.Space ≃ₜ Q.Space) (B : Set (Finset ℕ)), B ⊆ R.faces ∧
      (∀ x, IsPLAt C x) ∧ (∀ x, IsPLAt C.symm x) ∧
        ∀ x : P.Space, R.support (C.symm (g x)).1 ∈ B ↔ P.support x.1 ∈ A := by
  classical
  let S := P.restrict (· ∈ A) fun s t _ hs hts ht => hsub s hs t hts ht
  have hS : Sub S P := sub_restrict P _ _
  have hSA (z : S.Space) : P.support (hS.point z).1 ∈ A :=
    hS.support_point z ▸ (mem_faces_restrict.1 z.2.2.2.1).2
  -- the map on the subcomplex
  let f (z : S.Space) : ℕ → ℝ := (g (hS.point z)).1
  have hf (z : S.Space) : PL.IsAffineSelectionAt Subtype.val f z :=
    PL.IsAffineSelectionAt.comp
      (f' := fun z : S.Space => (⟨hS.point z, hSA z⟩ : {x : P.Space | P.support x.1 ∈ A})) (hg _)
      (PL.isAffineSelectionAt_of_eventually_eq_affine (.id ℝ _) (.of_forall fun _ => rfl))
      (hS.continuous_point.subtype_mk _).continuousAt
  obtain ⟨G, hG⟩ := exists_global_selection f hf
  obtain ⟨R₁, h, C₁, -, -, -, hpiece, -⟩ := exists_linear_subdivision S f
    (continuous_subtype_val.comp (g.continuous.comp hS.continuous_point)) Q.vertexFinset
    (fun z k hk => (g _).2.2.1 k hk) G hG
  let q (i : ℕ) : ℕ → ℝ := if hi : h i ∈ S.points then f ⟨h i, hi⟩ else 0
  have hq (z : R₁.Space) : evalAt R₁ q z = f (C₁ z) := by
    rw [evalAt_eq_sum R₁ q z (subset_vertexFinset z.2.2.2.1) subset_rfl]
    refine (hpiece _ z.2.2.2.1 z subset_rfl q fun i _ x hx => ?_).symm
    simp only [q, dif_pos (hx ▸ x.2 : h i ∈ S.points)]
    exact congrArg f (Subtype.ext hx)
  have hinj : Function.Injective (evalAt R₁ q) := fun z w hzw => C₁.injective (hS.injective_point
    (g.injective (Subtype.ext ((hq z).symm.trans (hzw.trans (hq w))))))
  have hr (x : P.Space) : (g x).1 ∈ range (evalAt R₁ q) ↔ P.support x.1 ∈ A := by
    refine ⟨fun ⟨z, hz⟩ => ?_, fun hx => ?_⟩
    · rw [← g.injective (Subtype.ext ((hq z).symm.trans hz))]
      exact hSA _
    · let z : S.Space := ⟨x.1, hS.mem_points_of_support x
        (mem_faces_restrict.2 ⟨x.2.2.2.1, hx⟩) subset_rfl⟩
      exact ⟨C₁.symm z, (hq _).trans (congrArg f (C₁.apply_symm_apply z))⟩
  obtain ⟨Λ, hΛ⟩ := exists_affine_tests hinj (T := Q.vertexFinset) fun i _ k hk => by
    simp only [q]
    split_ifs
    exacts [(g _).2.2.1 k hk, rfl]
  obtain ⟨R, C, hC, hR⟩ := exists_sign_subdivision Q Λ
  refine ⟨R, C, {s | ∃ x : R.Space, R.support x.1 = s ∧ (C x).1 ∈ range (evalAt R₁ q)}, ?_, hC,
    isPLAt_symm hC, fun x => (Iff.trans ⟨?_, fun hx => ?_⟩ (hr x))⟩
  · rintro _ ⟨x, rfl, -⟩
    exact x.2.2.2.1
  · rintro ⟨y, hy, hyr⟩
    refine hΛ _ hyr _ (g x).2.2.1 fun l hl h0 => ?_
    have h1 := hR l hl y (C.symm (g x)) hy h0
    rwa [C.apply_symm_apply] at h1
  · exact ⟨C.symm (g x), rfl, by rwa [C.apply_symm_apply]⟩

end DefectTQFT.StratifiedComplex
