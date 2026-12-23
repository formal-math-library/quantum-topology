/-
Lemmas only: the hat grid homology of a knot with a staircase in each bidegree.
-/
import Canon.Lemmas.FloerApplications.LensSpace.StaircaseDegree
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame

/-!
# Knot Floer homology of knots with staircases

The hat grid homology over `ZMod 2` of a knot with a staircase has rank at most one in each
bidegree, and the bidegrees of rank one are fixed by the Alexander polynomial: the coefficients
give the Alexander gradings, and the degrees are fixed by the class of degree zero far up the
column.  So two such knots with one normalised Alexander polynomial have the same groups.

## Main results

* `FarFloer.LensSpace.nontrivial_gridHomology_iff`: a bidegree is read at a point.
* `FarFloer.LensSpace.nonempty_gridHomology_equiv_of_alexander_eq`: two staircases with one
  Alexander polynomial.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module HeegaardFloer KnotFloer FloerAnalysis FloerAnalysis.Surgery GridConcordance

open scoped DirectSum Manifold LaurentPolynomial

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Type} [Fintype G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

omit [Fintype G] in
/-- The boundary of a chain on the line `i = 0` of level `a`, read on that level. -/
theorem apply_mapDomain_level (a : ℤ) (u : {x : G // A x ∈ ({a} : Set ℤ)} →₀ ZMod 2)
    (y : {x : G // A x ∈ ({a} : Set ℤ)}) :
    D (u.mapDomain fun x : {x : G // A x ∈ ({a} : Set ℤ)} => (x.1, (0 : ℤ))) (y.1, 0) =
      levelComponent A A {a} (columnDifferential D) u y := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapDomain_add, map_add, Finsupp.add_apply, hf, hg]
  | single x c =>
    rw [mapDomain_single, ← mul_one c, ← smul_eq_mul, ← smul_single, ← smul_single, map_smul,
      map_smul, Finsupp.smul_apply, Finsupp.smul_apply, levelComponent_single,
      columnDifferential_single]

omit [Fintype G] in
/-- The homology in degree `d` of the line `i = 0` on level `a` is read at the point `(0, a)`. -/
theorem nontrivial_levelHomology_iff
    (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1) (d a : ℤ) :
    Nontrivial (Grid.cyclesModBoundaries (levelComponent A A {a} (columnDifferential D))
        (supported (ZMod 2) (ZMod 2) {x : {x : G // A x ∈ ({a} : Set ℤ)} | M x.1 = d})
        (supported (ZMod 2) (ZMod 2) {x : {x : G // A x ∈ ({a} : Set ℤ)} | M x.1 = d + 1})) ↔
      HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = a} d := by
  classical
  unfold Grid.cyclesModBoundaries
  refine Submodule.Quotient.nontrivial_iff.trans ?_
  rw [Ne, Submodule.eq_top_iff']
  push Not
  let ι : {x : G // A x ∈ ({a} : Set ℤ)} → G × ℤ := fun x => (x.1, (0 : ℤ))
  have hι : Function.Injective ι := fun x y hxy => Subtype.ext (congrArg Prod.fst hxy)
  have hmem : ∀ p, p ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} ↔ ∃ x, ι x = p := fun p => by
    constructor
    · rintro ⟨h1, h2⟩
      dsimp only at h1 h2
      refine ⟨⟨p.1, show A p.1 = a by omega⟩, Prod.ext rfl h1.symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨rfl, (zero_add _).trans x.2⟩
  have hsupp : ∀ (u : {x : G // A x ∈ ({a} : Set ℤ)} →₀ ZMod 2) (k : ℤ) p,
      u ∈ supported (ZMod 2) (ZMod 2) {x : {x : G // A x ∈ ({a} : Set ℤ)} | M x.1 = k} → u.mapDomain ι p ≠ 0 →
        p ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} ∧ M p.1 + 2 * p.2 = k := by
    intro u k p hu hp
    obtain ⟨x, rfl⟩ : ∃ x, ι x = p := by
      by_contra hne
      exact hp (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hne ⟨q, hq⟩)
    rw [mapDomain_apply hι] at hp
    have hx : M x.1 = k := (Finsupp.mem_supported _ _).1 hu (Finsupp.mem_support_iff.2 hp)
    refine ⟨(hmem _).2 ⟨x, rfl⟩, ?_⟩
    change M x.1 + 2 * 0 = k
    omega
  have hback : ∀ (w : G × ℤ →₀ ZMod 2) (k : ℤ),
      (∀ p, w p ≠ 0 → p ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} ∧
        M p.1 + 2 * p.2 = k) →
      w.comapDomain ι hι.injOn ∈ supported (ZMod 2) (ZMod 2) {x : {x : G // A x ∈ ({a} : Set ℤ)} | M x.1 = k} ∧
        (w.comapDomain ι hι.injOn).mapDomain ι = w := by
    intro w k hw
    refine ⟨(Finsupp.mem_supported _ _).2 fun x hx => ?_,
      mapDomain_comapDomain _ hι _ fun p hp => ?_⟩
    · rw [Finset.mem_coe, Finsupp.mem_support_iff, comapDomain_apply] at hx
      have := (hw _ hx).2
      show M x.1 = k
      change M x.1 + 2 * 0 = k at this
      omega
    · exact (hmem p).1 (hw p (Finsupp.mem_support_iff.1 hp)).1
  constructor
  · rintro ⟨⟨u, hu₁, hu₂⟩, hu⟩
    refine ⟨u.mapDomain ι, fun p hp => hsupp u d p hu₂ hp, fun p hp => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := (hmem p).1 hp
      rw [apply_mapDomain_level]
      exact DFunLike.congr_fun (LinearMap.mem_ker.1 hu₁) y
    rintro ⟨w, hwS, hw⟩
    obtain ⟨h1, h2⟩ := hback (w.filter fun p => M p.1 + 2 * p.2 = d + 1) (d + 1) fun p hp => by
      rw [Finsupp.filter_apply] at hp
      split_ifs at hp with h3
      · exact ⟨hwS p hp, h3⟩
      · exact absurd rfl hp
    refine hu ⟨_, h1, Finsupp.ext fun y => ?_⟩
    show levelComponent A A {a} (columnDifferential D) _ y = u y
    rw [← apply_mapDomain_level, h2]
    have hy := hw (ι y) ((hmem _).2 ⟨y, rfl⟩)
    rw [mapDomain_apply hι] at hy
    by_cases hd : M y.1 = d
    · rw [apply_filter_degree hdeg w (by change M y.1 + 2 * 0 = d + 1 - 1; omega)]
      exact hy
    · rw [show u y = 0 by
        by_contra h0
        exact hd ((Finsupp.mem_supported _ _).1 hu₂ (Finsupp.mem_support_iff.2 h0))]
      by_contra h0
      refine hd ?_
      have := degree_of_apply_ne_zero hdeg (k := d + 1) (fun q hq => by
        rw [Finsupp.filter_apply] at hq
        split_ifs at hq with h3
        · exact h3
        · exact absurd rfl hq) h0
      change M y.1 + 2 * 0 = d + 1 - 1 at this
      omega
  · rintro ⟨v, hv, hd, hnb⟩
    obtain ⟨h1, h2⟩ := hback v d hv
    refine ⟨⟨v.comapDomain ι hι.injOn, LinearMap.mem_ker.2 (Finsupp.ext fun y => ?_), h1⟩, ?_⟩
    · show levelComponent A A {a} (columnDifferential D) _ y = 0
      rw [← apply_mapDomain_level, h2]
      exact hd _ ((hmem _).2 ⟨y, rfl⟩)
    rintro ⟨w, hw₁, hw₂⟩
    refine hnb ⟨w.mapDomain ι, fun p hp => (hsupp w _ p hw₁ hp).1, fun p hp => ?_⟩
    obtain ⟨y, rfl⟩ := (hmem p).1 hp
    rw [apply_mapDomain_level]
    exact (DFunLike.congr_fun hw₂ y).trans (comapDomain_apply _ _ _ _)

variable (h : IsStaircaseOf K D A M)
include h

/-- **A bidegree of grid homology is read at a point of the plane.** -/
theorem nontrivial_gridHomology_iff {n : ℕ} {E : Grid.Diagram n} (hE : E.Presents K) (i : Fin n)
    (d a : ℤ) :
    Nontrivial (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ↔
      HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = a} d := by
  obtain ⟨e₁⟩ := nonempty_gridHomology_equiv_gradedPiece
    (C := columnComplex D A M h.sq h.fil h.deg) i hE.comp_eq (h.model.2 n E hE i) d a
  obtain ⟨e₂⟩ := nonempty_gradedPieceHomology_equiv_levelPiece
    (columnComplex D A M h.sq h.fil h.deg) d a
  exact (e₁.trans e₂).toEquiv.nontrivial_congr.trans (nontrivial_levelHomology_iff h.deg d a)

/-- The hat grid homology in one bidegree has rank at most one. -/
theorem finrank_gridHomology_bidegree_le_one {n : ℕ} {E : Grid.Diagram n} (hE : E.Presents K)
    (i : Fin n) (d a : ℤ) :
    Module.Finite (ZMod 2) (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ∧
      finrank (ZMod 2) (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ≤ 1 := by
  classical
  obtain ⟨hfin, hle⟩ := h.finrank_gridHomology_le_one.2 n E hE i a
  have hinj : Function.Injective (DirectSum.lof (ZMod 2) ℤ
      (fun d => E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) d) :=
    DirectSum.of_injective d
  exact ⟨Module.Finite.of_injective _ hinj,
    (LinearMap.finrank_le_finrank_of_injective hinj).trans hle⟩

/-- Far up the column the degree of a staircase is zero. -/
theorem hasStepClass_top {m : ℤ} (hm : ∀ x, A x ≤ m) (k : ℤ) :
    HasStepClass D A M m k ↔ k = 0 := by
  classical
  have := finite_column (A := A) (G := G) 0 (m + 1)
  have hrow : ∀ k, ¬HasRegionClass D A M {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} k :=
    not_hasRegionClass_of_eq_empty (Set.eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨h1, h2⟩ := hp
      dsimp only at h1 h2
      have := hm p.1
      omega)
  let ι : G → G × ℤ := fun x => (x, (0 : ℤ))
  have hι : Function.Injective ι := fun x y hxy => congrArg Prod.fst hxy
  have hmem : ∀ p, p ∈ regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} ↔ ∃ x, ι x = p := by
    refine fun p => ⟨fun hp => ⟨p.1, Prod.ext rfl hp.1.symm⟩, ?_⟩
    rintro ⟨x, rfl⟩
    refine ⟨rfl, ?_⟩
    have := hm x
    show 0 + A x < m + 1
    omega
  have happ : ∀ (u : G →₀ ZMod 2) y, D (u.mapDomain ι) (ι y) = columnDifferential D u y :=
    fun u y => rfl
  have hcls : HasRegionClass D A M {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} 0 := by
    obtain ⟨c, hc, hdc, hnc⟩ : ∃ c : G →₀ ZMod 2,
        c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = 0} ∧ columnDifferential D c = 0 ∧
          c ∉ LinearMap.range (columnDifferential D) :=
      FloerAnalysis.Grid.exists_cycle_grading_zero h.model
    refine ⟨c.mapDomain ι, fun p hp => ?_, fun p hp => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x, ι x = p := by
        by_contra hne
        exact hp (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hne ⟨q, hq⟩)
      rw [mapDomain_apply hι] at hp
      have hx : M x = 0 := (Finsupp.mem_supported _ _).1 hc (Finsupp.mem_support_iff.2 hp)
      exact ⟨(hmem _).2 ⟨x, rfl⟩, by change M x + 2 * 0 = 0; omega⟩
    · obtain ⟨y, rfl⟩ := (hmem p).1 hp
      rw [happ]
      exact DFunLike.congr_fun hdc y
    rintro ⟨w, hwS, hw⟩
    refine hnc ⟨w.comapDomain ι hι.injOn, Finsupp.ext fun y => ?_⟩
    have hwe := mapDomain_comapDomain ι hι w fun p hp =>
      (hmem p).1 (hwS p (Finsupp.mem_support_iff.1 hp))
    exact ((happ _ y).symm.trans (by rw [hwe, hw _ ((hmem _).2 ⟨y, rfl⟩)])).trans
      (mapDomain_apply hι c y)
  have hrank : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} ≤ 1 := by
    have := regionRank_row_add_column_eq_one h.sq h.fil h.shift h.hook m
    omega
  rw [HasStepClass, or_iff_left (hrow k)]
  exact ⟨fun hk => hasRegionClass_unique h.deg hrank hk hcls, fun hk => hk ▸ hcls⟩

variable {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G' : Type} [Fintype G'] {D' : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)}
  {A' M' : G' → ℤ}

/-- **Staircases with one Alexander polynomial have one hat grid homology.** -/
theorem nonempty_gridHomology_equiv_of_alexander_eq (h' : IsStaircaseOf K' D' A' M')
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial ↥K'.complement Δ)
    {n n' : ℕ} {E : Grid.Diagram n} {E' : Grid.Diagram n'} (hE : E.Presents K)
    (hE' : E'.Presents K') (i : Fin n) (j : Fin n') (d a : ℤ) :
    Nonempty (E.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (a : ℚ)) ≃ₗ[ZMod 2]
      E'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (a : ℚ))) := by
  classical
  have he : IsKnotFilteredComplex.eulerSum M A = IsKnotFilteredComplex.eulerSum M' A' :=
    ((Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K).unique
      h.isNormalizedAlexanderPolynomial_eulerSum hΔ).trans
    ((Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K').unique
      h'.isNormalizedAlexanderPolynomial_eulerSum hΔ').symm
  obtain ⟨b, hb⟩ := (Finite.bddBelow_range A).union (Finite.bddBelow_range A')
  obtain ⟨t, ht⟩ := (Finite.bddAbove_range A).union (Finite.bddAbove_range A')
  have hlow : ∀ {H : Type} [Fintype H] (N B : H → ℤ) {m : ℤ}, (∀ x, m < B x) →
      levelSum N B (· ≤ m) = 0 := fun N B m hB =>
    Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (not_le.2 (hB x))
  have hsum : ∀ m, levelSum M A (· ≤ m) = levelSum M' A' (· ≤ m) := fun m => by
    by_cases hm : m < b
    · rw [hlow M A fun x => hm.trans_le (hb (Or.inl ⟨x, rfl⟩)),
        hlow M' A' fun x => hm.trans_le (hb (Or.inr ⟨x, rfl⟩))]
    have hle : b - 1 ≤ m := by omega
    clear hm
    induction m, hle using Int.leInduction with
    | base =>
      rw [hlow M A fun x => (sub_one_lt b).trans_le (hb (Or.inl ⟨x, rfl⟩)),
        hlow M' A' fun x => (sub_one_lt b).trans_le (hb (Or.inr ⟨x, rfl⟩))]
    | succ k hk ih =>
      have h1 := levelSum_eq_sub M A (k + 1)
      have h2 := levelSum_eq_sub M' A' (k + 1)
      rw [add_sub_cancel_right] at h1 h2
      have h3 : levelSum M A (· = k + 1) = levelSum M' A' (· = k + 1) := by
        rw [← coeff_eulerSum, ← coeff_eulerSum, he]
      omega
  have hiff : Nontrivial (E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (a : ℚ)) ↔
      Nontrivial (E'.gridHomology (ZMod 2) (fun _ => 1) {j} d fun _ => (a : ℚ)) := by
    rw [nontrivial_gridHomology_iff h hE i d a, nontrivial_gridHomology_iff h' hE' j d a]
    exact hasRegionClass_point_iff_of_levelSum_eq h.sq h.fil h.shift h.deg h.hook h.sum_negOnePow
      h'.sq h'.fil h'.shift h'.deg h'.hook h'.sum_negOnePow hsum (N := t)
      (fun m hm k => by
        rw [hasStepClass_top h (fun x => (ht (Or.inl ⟨x, rfl⟩)).trans hm),
          hasStepClass_top h' fun x => (ht (Or.inr ⟨x, rfl⟩)).trans hm]) a d
  obtain ⟨hf, hle⟩ := finrank_gridHomology_bidegree_le_one h hE i d a
  obtain ⟨hf', hle'⟩ := finrank_gridHomology_bidegree_le_one h' hE' j d a
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [← Module.finrank_pos_iff (R := ZMod 2), ← Module.finrank_pos_iff (R := ZMod 2)] at hiff
  omega

end FarFloer.LensSpace

end
