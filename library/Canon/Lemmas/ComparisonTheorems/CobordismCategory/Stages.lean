import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Topology.InfiniteGrassmannian

/-!
# Structured submanifolds of finitely many coordinates of `ℝ^∞`

A compact subset of `ℝ^N` with a map to a space `B` is also one of `ℝ^n`, `N ≤ n`, with the same
graph in `ℝ^∞ × B` and the same tangent planes in `ℝ^∞`. Two continuous maps on compact sets that
agree on the intersection have a continuous union. The tangent space of the product of a line with
a submanifold is the sum of the line and the tangent space. These facts make the union of embedded
cobordisms a cobordism.

## Main definitions

* `ComparisonTheorems.CobordismCategory.forgetTime N`: the projection `ℝ × ℝ^N → ℝ^N`.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_lift_of_le`: raising the number of coordinates.
* `ComparisonTheorems.CobordismCategory.exists_union_lift`: the union of two maps.
* `ComparisonTheorems.CobordismCategory.isSubmersiveOnAt_cylinder`: the tangent spaces of `ℝ × M`.
-/

open Set HigherBord Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {B : Type} [TopologicalSpace B]

/-- The space `ℝ^N` of the first `N` coordinates lies in that of the first `n`, `N ≤ n`. -/
theorem exists_inclusion {N n : ℕ} (h : N ≤ n) :
    ∃ A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, TopCat.finiteCoordinates n (A v) = TopCat.finiteCoordinates N v := by
  have hr : ∀ v, TopCat.finiteCoordinates N v ∈ LinearMap.range (TopCat.finiteCoordinates n) :=
    fun v ↦ ⟨WithLp.toLp 2 fun i ↦ if h : i.val < N then v ⟨i, h⟩ else 0, by
      ext i
      rw [TopCat.finiteCoordinates_apply, TopCat.finiteCoordinates_apply]
      by_cases hi : i < N
      · simp [hi, hi.trans_le h]
      · simp [hi]⟩
  let e := LinearEquiv.ofInjective _ (TopCat.finiteCoordinates_injective n)
  exact ⟨LinearMap.toContinuousLinearMap
    (e.symm.toLinearMap ∘ₗ (TopCat.finiteCoordinates N).codRestrict _ hr), fun v ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨_, hr v⟩)⟩

/-- Over an open set `O`, the set `W` is a submanifold of `ℝ^N` of dimension `d` with the tangent
planes `V p` in `ℝ^∞` exactly when this holds near each point. -/
theorem isSubmanifold_and_tangentSpace_iff {N d : ℕ} {W O : Set (EuclideanSpace ℝ (Fin N))}
    {V : W → Submodule ℝ (ℕ →₀ ℝ)} (hO : IsOpen O) :
    (IsSubmanifold d (W ∩ O) ∧ ∀ p : W, p.1 ∈ O →
      V p = (tangentSpace W p.1).map (TopCat.finiteCoordinates N)) ↔
    ∀ p : W, p.1 ∈ O → IsSubmersiveOnAt d W (TopCat.finiteCoordinates N) (V p) p.1 := by
  constructor
  · rintro ⟨h₁, h₂⟩ p hp
    obtain ⟨c, F, hc, hF⟩ := h₁ p ⟨p.2, hp⟩
    refine (isSubmersiveOnAt_iff_map_tangentSpace p.2).2 ⟨⟨c, F, hc, ?_⟩, (h₂ p hp).symm⟩
    exact hF.congr_inter hO hp (by rw [inter_assoc, inter_self])
  · intro h
    refine ⟨fun p hp ↦ ?_, fun p hp ↦
      ((isSubmersiveOnAt_iff_map_tangentSpace p.2).1 (h p hp)).2.symm⟩
    obtain ⟨⟨c, F, hc, hF⟩, -⟩ :=
      (isSubmersiveOnAt_iff_map_tangentSpace hp.1).1 (h ⟨p, hp.1⟩ hp.2)
    exact ⟨c, F, hc, hF.inter_open hO hp.2⟩

/-- **Raising the number of coordinates.** A compact subset of `ℝ^N` with a map to `B` comes from a
compact subset of `ℝ^n`, `N ≤ n`, with a map to `B` that has the same graph in `ℝ^∞ × B` and the
same tangent planes in `ℝ^∞`. -/
theorem exists_lift_of_le {N n : ℕ} (h : N ≤ n) {W : Set (EuclideanSpace ℝ (Fin N))}
    (hW : IsCompact W) (l : C(W, B)) :
    ∃ (W' : Set (EuclideanSpace ℝ (Fin n))) (l' : C(W', B)), IsCompact W' ∧
      (range fun p : W' ↦ (TopCat.finiteCoordinates n p, l' p)) =
        (range fun p : W ↦ (TopCat.finiteCoordinates N p, l p)) ∧
      ∀ (k : ℕ) (V : Submodule ℝ (ℕ →₀ ℝ)) (p : W) (p' : W'),
        TopCat.finiteCoordinates n p' = TopCat.finiteCoordinates N p →
        IsSubmersiveOnAt k W (TopCat.finiteCoordinates N) V p.1 →
        IsSubmersiveOnAt k W' (TopCat.finiteCoordinates n) V p'.1 := by
  obtain ⟨A, hA⟩ := exists_inclusion h
  have hinj : Function.Injective A := fun v w e ↦ TopCat.finiteCoordinates_injective N
    ((hA v).symm.trans ((congrArg _ e).trans (hA w)))
  have hemb : IsClosedEmbedding A :=
    A.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let e : W ≃ₜ A '' W := (hemb.isEmbedding.comp .subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_val]))
  have he : ∀ p, (e p : EuclideanSpace ℝ (Fin n)) = A p := fun _ ↦ rfl
  refine ⟨A '' W, l.comp e.symm, hW.image A.continuous, ?_, fun k V p p' hp hV ↦ ?_⟩
  · rw [← e.surjective.range_comp]
    refine congrArg range (funext fun p ↦ ?_)
    simp [he, hA]
  · rw [show (p' : EuclideanSpace ℝ (Fin n)) = A p from
      TopCat.finiteCoordinates_injective n (hp.trans (hA p).symm)]
    refine hV.image (M' := A '' W) A.contDiff (by rw [A.fderiv]; exact hinj)
      (.of_forall fun z hz ↦ mem_image_of_mem A hz) (fun U hU ↦ ?_) fun v ↦ by
        rw [A.fderiv]; exact hA v
    obtain ⟨U', hU', hU''⟩ := mem_nhds_induced A p.1 U |>.1 (hemb.isEmbedding.eq_induced ▸ hU)
    filter_upwards [hU'] with y hy
    rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz, hU'' hy⟩, rfl⟩

/-- Continuous maps on two compact sets that agree on the intersection have a continuous union. -/
theorem exists_union_lift {X : Type*} [TopologicalSpace X] [T2Space X] {W W' : Set X}
    (hW : IsCompact W) (hW' : IsCompact W') (l : C(W, B)) (l' : C(W', B))
    (h : ∀ p (hp : p ∈ W) (hp' : p ∈ W'), l ⟨p, hp⟩ = l' ⟨p, hp'⟩) :
    ∃ m : C(↥(W ∪ W'), B),
      (∀ p : W, m ⟨p, .inl p.2⟩ = l p) ∧ ∀ p : W', m ⟨p, .inr p.2⟩ = l' p := by
  classical
  have := isCompact_iff_compactSpace.1 hW
  have := isCompact_iff_compactSpace.1 hW'
  let q : W ⊕ W' → ↥(W ∪ W') := Sum.elim (fun p ↦ ⟨p, .inl p.2⟩) fun p ↦ ⟨p, .inr p.2⟩
  have hq : IsQuotientMap q := .of_surjective_continuous
    (fun p ↦ p.2.elim (fun h ↦ ⟨.inl ⟨p, h⟩, rfl⟩) fun h ↦ ⟨.inr ⟨p, h⟩, rfl⟩)
    (continuous_sum_dom.2
      ⟨continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩)
  let m (p : ↥(W ∪ W')) : B := if hp : p.1 ∈ W then l ⟨p, hp⟩ else l' ⟨p, p.2.resolve_left hp⟩
  have h₁ : ∀ p : W, m ⟨p, .inl p.2⟩ = l p := fun p ↦ dif_pos p.2
  have h₂ : ∀ p : W', m ⟨p, .inr p.2⟩ = l' p := fun p ↦ by
    by_cases hp : p.1 ∈ W
    · exact (dif_pos hp).trans (h _ _ _)
    · exact dif_neg hp
  refine ⟨⟨m, hq.continuous_iff.2 ?_⟩, h₁, h₂⟩
  exact continuous_sum_dom.2 ⟨l.continuous.congr fun p ↦ (h₁ p).symm,
    l'.continuous.congr fun p ↦ (h₂ p).symm⟩

/-- The projection `ℝ × ℝ^N → ℝ^N` that forgets the time, coordinate `0`. -/
def forgetTime (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun i ↦ p i.succ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Coordinate `i` after the time is forgotten was coordinate `i + 1` before. -/
theorem forgetTime_apply {N : ℕ} (p : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    forgetTime N p i = p i.succ :=
  rfl

/-- The time of a point of `ℝ^{N+1}` is its coordinate `0` in `ℝ^∞`. -/
theorem finiteCoordinates_succ_zero {N : ℕ} (p : EuclideanSpace ℝ (Fin (N + 1))) :
    TopCat.finiteCoordinates (N + 1) p 0 = p 0 := by
  rw [TopCat.finiteCoordinates_apply, dif_pos N.succ_pos]
  rfl

/-- A point of `ℝ^{N+1}` as the sum of its time and its other coordinates. -/
theorem finiteCoordinates_succ {N : ℕ} (p : EuclideanSpace ℝ (Fin (N + 1))) :
    TopCat.finiteCoordinates (N + 1) p = Finsupp.single 0 (p 0) +
      Finsupp.lmapDomain ℝ ℝ Nat.succ (TopCat.finiteCoordinates N (forgetTime N p)) := by
  ext i
  cases i with
  | zero =>
    have h : Finsupp.mapDomain Nat.succ (TopCat.finiteCoordinates N (forgetTime N p)) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ Nat.succ_ne_zero i hi
    simp [finiteCoordinates_succ_zero, h]
  | succ i =>
    simp only [Finsupp.add_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply Nat.succ_injective, TopCat.finiteCoordinates_apply]
    simp [forgetTime_apply]

/-- **The tangent spaces of `ℝ × M`**, for a submanifold `M` of `ℝ^N` of dimension `d - 1`: they are
the sums of a line and the tangent spaces of `M`. -/
theorem isSubmersiveOnAt_cylinder {N d : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (hM : IsSubmanifold (d - 1) M) (hd : d ≠ 0) {p : EuclideanSpace ℝ (Fin (N + 1))}
    (hp : forgetTime N p ∈ M) :
    IsSubmersiveOnAt d (forgetTime N ⁻¹' M) (TopCat.finiteCoordinates (N + 1))
      (Submodule.span ℝ {Finsupp.single 0 1} ⊔ (tangentSpace M (forgetTime N p)).map
        (Finsupp.lmapDomain ℝ ℝ Nat.succ ∘ₗ TopCat.finiteCoordinates N)) p := by
  obtain ⟨c, F, hc, hF⟩ := hM _ hp
  have h₀ : forgetTime N (EuclideanSpace.single 0 1) = 0 := by ext i; simp [forgetTime_apply]
  have h₁ : ∀ v : EuclideanSpace ℝ (Fin N), forgetTime N (WithLp.toLp 2 (Fin.cons 0 v.ofLp)) = v :=
    fun v ↦ by ext i; simp [forgetTime_apply]
  have hs : ∀ y : Fin c → ℝ, ∃ e, fderiv ℝ F (forgetTime N p) (forgetTime N e) = y := fun y ↦ by
    obtain ⟨v, hv⟩ := hF.2.1 y
    exact ⟨_, (congrArg _ (h₁ v)).trans hv⟩
  rw [finrank_euclideanSpace_fin] at hc
  refine (isSubmersiveOnAt_iff_map_tangentSpace (M := forgetTime N ⁻¹' M) hp).2
    ⟨⟨c, _, by rw [finrank_euclideanSpace_fin]; omega, hF.comp_linear _ hs⟩, ?_⟩
  rw [tangentSpace_preimage_linear _ hp hF hs]
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [finiteCoordinates_succ, ← mul_one (v 0), ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      ⟨_, hv, rfl⟩
  · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      ⟨EuclideanSpace.single 0 1, Submodule.mem_comap.2 (by simp [h₀]), ?_⟩) ?_
    · rw [finiteCoordinates_succ, h₀]
      simp
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨WithLp.toLp 2 (Fin.cons 0 v.ofLp), Submodule.mem_comap.2 ((h₁ v).symm ▸ hv), ?_⟩
      rw [finiteCoordinates_succ, h₁]
      simp

end ComparisonTheorems.CobordismCategory
