import Canon.Geometry.Manifold.Instances.Grassmannian.Stable
import Canon.Geometry.Manifold.Instances.Stiefel.Stable


open Bundle Module

noncomputable section

def RealInfinity.ofEuclidean (k : ℕ) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] RealInfinity :=
  (Finsupp.lmapDomain ℝ ℝ (Fin.val : Fin k → ℕ)).comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap)

theorem RealInfinity.ofEuclidean_injective (k : ℕ) :
    Function.Injective (RealInfinity.ofEuclidean k) :=
  (Finsupp.mapDomain_injective Fin.val_injective).comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.injective.comp
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).injective)

theorem RealInfinity.ofEuclidean_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) (i : ℕ) :
    RealInfinity.ofEuclidean k x i = if h : i < k then x ⟨i, h⟩ else 0 := by
  show Finsupp.mapDomain Fin.val _ i = _
  split_ifs with h
  · exact (Finsupp.mapDomain_apply Fin.val_injective _ ⟨i, h⟩).trans rfl
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => h (hj ▸ j.2)

theorem RealInfinity.range_ofEuclidean (k : ℕ) :
    Set.range (RealInfinity.ofEuclidean k) = RealInfinity.stage k := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [RealInfinity.ofEuclidean_apply, dif_neg (not_lt.2 hi)]
  · intro hx
    refine ⟨WithLp.toLp 2 (fun i : Fin k => x i), Finsupp.ext fun i => ?_⟩
    refine (RealInfinity.ofEuclidean_apply k _ i).trans ?_
    split_ifs with hi
    · rfl
    · exact (hx i (not_lt.1 hi)).symm

theorem RealInfinity.range_ofEuclidean_mono {k m : ℕ} (h : k ≤ m) :
    Set.range (RealInfinity.ofEuclidean k) ⊆ Set.range (RealInfinity.ofEuclidean m) := by
  rw [RealInfinity.range_ofEuclidean, RealInfinity.range_ofEuclidean]
  exact fun _ hx i hi => hx i (h.trans hi)

theorem RealInfinity.ofEuclidean_stageInclusion (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    RealInfinity.ofEuclidean (k + 1) (EuclideanSpace.stageInclusion k x) =
      RealInfinity.ofEuclidean k x := by
  refine Finsupp.ext fun i => ?_
  refine (RealInfinity.ofEuclidean_apply (k + 1) _ i).trans
    (Eq.trans ?_ (RealInfinity.ofEuclidean_apply k x i).symm)
  by_cases hi : i < k
  · rw [dif_pos (hi.trans (Nat.lt_succ_self k)), dif_pos hi]
    show Fin.snoc (α := fun _ => ℝ) (fun j => x j) 0 ⟨i, _⟩ = x ⟨i, hi⟩
    simp [Fin.snoc, hi]
  · rw [dif_neg hi]
    by_cases hk : i = k
    · subst hk
      rw [dif_pos (Nat.lt_succ_self i)]
      show Fin.snoc (α := fun _ => ℝ) (fun j => x j) 0 ⟨i, _⟩ = 0
      simp [Fin.snoc]
    · rw [dif_neg (by omega)]

def Grassmannian.toBO {n k : ℕ} (ℓ : Grassmannian ℝ (EuclideanSpace ℝ (Fin k)) n) : BO n :=
  ⟨ℓ.1.map (RealInfinity.ofEuclidean k),
    (rank_map_eq (RealInfinity.ofEuclidean_injective k) ℓ.1).trans ℓ.2⟩

theorem Grassmannian.toBO_injective (n k : ℕ) :
    Function.Injective (Grassmannian.toBO (n := n) (k := k)) := fun _ _ h =>
  Subtype.ext (Submodule.map_injective_of_injective (RealInfinity.ofEuclidean_injective k)
    (congrArg Subtype.val h))

theorem Grassmannian.mem_range_toBO_iff {n k : ℕ} (L : BO n) :
    L ∈ Set.range (Grassmannian.toBO (n := n) (k := k)) ↔
      L.1 ≤ LinearMap.range (RealInfinity.ofEuclidean k) := by
  constructor
  · rintro ⟨ℓ, rfl⟩
    exact LinearMap.map_le_range
  · intro hle
    have hmap : (L.1.comap (RealInfinity.ofEuclidean k)).map (RealInfinity.ofEuclidean k) = L.1 :=
      Submodule.map_comap_eq_self hle
    exact ⟨⟨L.1.comap (RealInfinity.ofEuclidean k), by
      rw [← rank_map_eq (RealInfinity.ofEuclidean_injective k), hmap]
      exact L.2⟩, Subtype.ext hmap⟩

theorem Grassmannian.exists_le_range_ofEuclidean {n : ℕ} (L : BO n) :
    ∃ k, L.1 ≤ LinearMap.range (RealInfinity.ofEuclidean k) := by
  have mem_stage : ∀ x : RealInfinity,
      x ∈ RealInfinity.stage ((x : ℕ →₀ ℝ).support.sup id + 1) := by
    intro x i hi
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    simp only [id] at this
    omega
  have hfin : FiniteDimensional ℝ L.1 :=
    Module.rank_lt_aleph0_iff.1 (by rw [L.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_finiteDimensional L.1).2 hfin)
  refine ⟨s.sup fun x : RealInfinity => (x : ℕ →₀ ℝ).support.sup id + 1, ?_⟩
  rw [← hs]
  refine Submodule.span_le.2 fun x hx => ?_
  refine RealInfinity.range_ofEuclidean_mono (Finset.le_sup (f := fun x : RealInfinity =>
    (x : ℕ →₀ ℝ).support.sup id + 1) hx) ?_
  rw [RealInfinity.range_ofEuclidean]
  exact mem_stage x

theorem Grassmannian.range_toBO_mono {n k m : ℕ} (h : k ≤ m) :
    Set.range (Grassmannian.toBO (n := n) (k := k)) ⊆
      Set.range (Grassmannian.toBO (n := n) (k := m)) := fun L hL =>
  (Grassmannian.mem_range_toBO_iff L).2 fun _ hx =>
    RealInfinity.range_ofEuclidean_mono h ((Grassmannian.mem_range_toBO_iff L).1 hL hx)

theorem Grassmannian.iUnion_range_toBO (n : ℕ) :
    ⋃ k, Set.range (Grassmannian.toBO (n := n) (k := k)) = Set.univ :=
  Set.eq_univ_of_forall fun L =>
    let ⟨k, hk⟩ := Grassmannian.exists_le_range_ofEuclidean L
    Set.mem_iUnion.2 ⟨k, (Grassmannian.mem_range_toBO_iff L).2 hk⟩
