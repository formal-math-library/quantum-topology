/-
Sides at the tip of a cone.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Sectors
import Canon.Lemmas.DefectTQFT.Polyhedral.Sided

/-!
# Sides at the tip of a cone

The rays of the cone over finitely many points are attached to its tip, and the sectors of the plane
between finitely many rays are attached to these along half planes.

## Main results

* `CutOpen.isSidedAt_cone_zero`: the line with its origin.
* `CutOpen.isSidedAt_cone_one`: the plane with finitely many rays.
-/

open Set Filter Topology OrientedStratified

noncomputable section

namespace CutOpen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}

/-- The rays from the origin are attached to it. -/
theorem isSide_ray (hP : P.Finite) (h1 : ∀ p ∈ P, ‖p‖ = 1) {R : Set V} (hR : R = rays P) {A : Set R}
    (hA : ∀ y, y ∈ A ↔ (y : V) = 0) {σ : Type*} {S : σ → Set R} (hS : ∀ i, S i ⊆ A) {p : V}
    (hp : p ∈ P) {q : ↥(Ici 0 : Set ℝ) → R} (hq : ∀ t, (q t : V) = t.1 • p) :
    IsSide A S {t | t.1 = 0} q := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [h1 p hp])
  have hc : Continuous q := IsInducing.subtypeVal.continuous_iff.2
    ((continuous_subtype_val.smul continuous_const).congr fun t => (hq t).symm)
  have hmem (t : ↥(Ici 0 : Set ℝ)) : q t ∈ A ↔ t.1 = 0 := by rw [hA, hq, smul_eq_zero_iff_left hp0]
  have hinj : Function.Injective q := fun s t h =>
    Subtype.ext (smul_left_injective ℝ hp0 (by simpa only [hq] using congrArg Subtype.val h))
  have hA0 : A.Subsingleton := fun x hx y hy => Subtype.ext (((hA x).1 hx).trans ((hA y).1 hy).symm)
  refine ⟨hc, hmem, ?_, fun x _ => (subsingleton_singleton.preimage hinj).finite, fun i => ?_⟩
  · have hA' : IsOpen Aᶜ := hA0.isClosed.isOpen_compl
    let q' : ↥{t : ↥(Ici 0 : Set ℝ) | t.1 = 0}ᶜ → ↥Aᶜ := fun t => ⟨q t, fun h => t.2 ((hmem _).1 h)⟩
    refine hA'.isOpenEmbedding_subtypeVal.comp (f := q')
      (IsLocalHomeomorph.isOpenEmbedding_of_comp (g := fun y : ↥Aᶜ => ‖(y.1 : V)‖) ?_ ?_ ?_)
    · refine isLocalHomeomorph_norm hP h1 (IsEmbedding.subtypeVal.comp .subtypeVal)
        (fun y h => y.2 ((hA _).2 h)) (fun y => hR ▸ y.1.2) fun y t ht => ?_
      have hy0 : (y.1 : V) ≠ 0 := fun h => y.2 ((hA _).2 h)
      have hy : t • (y.1 : V) ∈ R := hR.superset (smul_mem_rays_of_mem (hR.subset y.1.2) ht)
      exact ⟨⟨⟨_, hy⟩, fun h => smul_ne_zero ht.ne' hy0 ((hA _).1 h)⟩, rfl⟩
    · have h : (fun y : ↥Aᶜ => ‖(y.1 : V)‖) ∘ q' = fun t => t.1.1 := funext fun t => by
        change ‖(q t : V)‖ = _
        rw [hq, norm_smul, h1 p hp, mul_one, Real.norm_of_nonneg t.1.2]
      rw [h]
      refine ⟨IsEmbedding.subtypeVal.comp .subtypeVal, ?_⟩
      convert isOpen_Ioi (a := (0 : ℝ)) using 1
      ext t
      exact ⟨fun ⟨s, hs⟩ => hs ▸ lt_of_le_of_ne s.1.2 fun h => s.2 h.symm,
        fun ht => ⟨⟨⟨t, mem_Ici.2 (le_of_lt ht)⟩, ne_of_gt ht⟩, rfl⟩⟩
    · exact (hc.comp continuous_subtype_val).subtype_mk _
  · have : Subsingleton (S i) := (hA0.anti (hS i)).coe_sort
    have : Subsingleton (q ⁻¹' S i) := ((hA0.anti (hS i)).preimage hinj).coe_sort
    exact isLocalHomeomorph_of_discreteTopology _

variable {n : ℕ} {F : ℕ → Set (UnitSphere n)}

/-- The first step of a cone consists of rays. -/
theorem coneSkeleton_one (hF : (F 0).Nonempty) :
    coneSkeleton F 1 = rays (Subtype.val '' F 0) := by
  ext y
  constructor
  · intro h
    by_cases hy : y = 0
    · rw [hy]
      exact zero_mem_rays (hF.image _)
    · exact ⟨_, mem_image_of_mem _ (h hy), by simp [direction, smul_smul, hy]⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩ h0
    convert hp
    exact Subtype.ext ((inv_smul_eq_iff₀ (norm_ne_zero_iff.2 h0)).2 h)

/-- The half line of dimension one. -/
def halfEucZero : HalfEuc 0 ≃ₜ ↥(Ici 0 : Set ℝ) := Homeomorph.uniqueProd _ _

/-- The rays of a cone are attached to its tip. -/
theorem hasSidesAt_cone_one (hF : (F 0).Finite) (hne : (F 0).Nonempty) (h0 : 0 ∈ coneSkeleton F 1) :
    HasSidesAt (base ∅ (coneSkeleton F) 1) (baseStratum ∅ (coneSkeleton F) 1) (edge 0)
      (⟨0, h0⟩ : coneSkeleton F 1) := by
  have : Finite (F 0) := hF
  have h1 : ∀ p ∈ Subtype.val '' F 0, ‖p‖ = 1 := by
    rintro _ ⟨p, -, rfl⟩
    exact norm_eq_of_mem_sphere p
  have hbase (y : coneSkeleton F 1) : y ∈ base ∅ (coneSkeleton F) 1 ↔ (y : Euc (n + 1)) = 0 :=
    ⟨fun h => h.elim False.elim fun ⟨j, hj, hy⟩ => by rwa [Nat.lt_one_iff.1 hj] at hy,
      fun h => Or.inr ⟨0, one_pos, h⟩⟩
  let q (p : F 0) (t : ↥(Ici 0 : Set ℝ)) : coneSkeleton F 1 :=
    ⟨t.1 • (p.1 : Euc (n + 1)), (coneSkeleton_one hne).superset ⟨_, mem_image_of_mem _ p.2, by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg t.2]⟩⟩
  refine (hasSidesAt_of_finite (q := q) (K := {t | t.1 ≤ 1}) ?_ (fun p => isSide_ray (hF.image _)
    h1 (coneSkeleton_one hne) hbase (fun i y hy => hy.1) (mem_image_of_mem _ p.2) fun t => rfl)
      ?_).comp_homeomorph halfEucZero
  · have hc : IsClosedEmbedding ((↑) : ↥(Ici 0 : Set ℝ) → ℝ) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal
    convert hc.isCompact_preimage (isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
    ext t
    exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩
  · have hn : ∀ᶠ y : coneSkeleton F 1 in 𝓝 ⟨0, h0⟩, ‖(y : Euc (n + 1))‖ < 1 :=
      continuous_subtype_val.norm.continuousAt.eventually_lt_const (by simp)
    filter_upwards [hn] with y hy _
    obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := (coneSkeleton_one hne).subset y.2
    exact ⟨⟨p, hp⟩, ⟨‖(y : Euc (n + 1))‖, norm_nonneg _⟩, hy.le, Subtype.ext h.symm⟩

/-- The half plane. -/
def halfEucOne : HalfEuc 1 ≃ₜ HalfPlane where
  toFun p := ⟨⟨p.2.1, p.1 0⟩, p.2.2⟩
  invFun z := (!₂[z.1.im], ⟨z.1.re, z.2⟩)
  left_inv p := by
    ext i
    · fin_cases i
      rfl
    · rfl
  right_inv z := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have : (fun p : HalfEuc 1 => (⟨p.2.1, p.1 0⟩ : ℂ)) = fun p => p.2.1 + p.1 0 * Complex.I :=
      funext fun p => by apply Complex.ext <;> simp
    rw [this]
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (Continuous.subtype_mk (by fun_prop) _)
    fin_cases i
    exact Complex.continuous_im.comp continuous_subtype_val

/-- The sectors of the plane between the rays of a cone are attached to them. -/
theorem hasSidesAt_cone_two {F : ℕ → Set (UnitSphere 1)} (hF : (F 0).Finite) (hne : (F 0).Nonempty)
    (hF1 : F 1 = univ) (h0 : 0 ∈ coneSkeleton F 2) :
    HasSidesAt (base ∅ (coneSkeleton F) 2) (baseStratum ∅ (coneSkeleton F) 2) (edge 1)
      (⟨0, h0⟩ : coneSkeleton F 2) := by
  let L := Complex.orthonormalBasisOneI.repr
  have h2 : univ = coneSkeleton F 2 := (eq_univ_of_forall fun y h => hF1 ▸ trivial).symm
  let e : ℂ ≃ₜ coneSkeleton F 2 := L.toHomeomorph.trans
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr h2))
  have he (z : ℂ) : (e z : Euc 2) = L z := rfl
  let P : Set ℂ := L ⁻¹' (Subtype.val '' F 0)
  have hP : P.Finite := (hF.image _).preimage L.injective.injOn
  have hPn : P.Nonempty := (hne.image _).preimage L.surjective
  have h1 : ∀ p ∈ P, ‖p‖ = 1 := by
    rintro p ⟨q, -, hq⟩
    rw [← L.norm_map, ← hq]
    exact norm_eq_of_mem_sphere q
  have hrays (z : ℂ) : z ∈ rays P ↔ L z ∈ coneSkeleton F 1 := by
    rw [coneSkeleton_one hne]
    constructor
    · exact fun ⟨p, hp, h⟩ => ⟨L p, hp, by rw [L.norm_map, ← map_smul, ← h]⟩
    · rintro ⟨p, hp, h⟩
      refine ⟨L.symm p, by simpa [P] using hp, L.injective ?_⟩
      rwa [map_smul, L.apply_symm_apply, ← L.norm_map]
  have hbase (z : ℂ) : e z ∈ base ∅ (coneSkeleton F) 2 ↔ z ∈ rays P := by
    refine Iff.trans ⟨fun h => h.elim False.elim ?_, fun h => Or.inr ⟨1, one_lt_two, h⟩⟩
      (hrays z).symm
    rintro ⟨j, hj, h⟩
    interval_cases j
    · exact fun h0 => (h0 h).elim
    · exact h
  have hS : ∀ i, e ⁻¹' baseStratum ∅ (coneSkeleton F) 2 i ⊆ {0} ∨
      e ⁻¹' baseStratum ∅ (coneSkeleton F) 2 i = rays P \ {0} := by
    have h0 (z : ℂ) : L z ∈ coneSkeleton F 0 ↔ z = 0 := L.map_eq_zero_iff
    rintro ⟨b, j⟩
    by_cases h : b = false ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      refine Or.inr (Set.ext fun z => ⟨fun h => ⟨(hbase z).1 h.1, fun hz => ?_⟩, fun h => ?_⟩)
      · exact h.2.2.2 0 one_pos ((h0 z).2 hz)
      · refine ⟨(hbase z).2 h.1, by simp, (hrays z).1 h.1, fun i hi hz => h.2 ((h0 z).1 ?_)⟩
        rwa [Nat.lt_one_iff.1 hi] at hz
    · refine Or.inl fun z hz => (h0 z).1 ?_
      have hb : b = false := by simpa using hz.2.1
      rcases lt_trichotomy j 1 with hj | hj | hj
      · rw [← Nat.lt_one_iff.1 hj]
        exact hz.2.2.1
      · exact (h ⟨hb, hj⟩).elim
      · exact (hz.2.2.2 1 hj ((hrays z).1 ((hbase z).1 hz.1))).elim
  obtain ⟨q, hqn, hcov, hq⟩ := exists_sectors hP hPn h1
  have : Finite P := hP
  have h : HasSidesAt (e ⁻¹' base ∅ (coneSkeleton F) 2)
      (fun i => e ⁻¹' baseStratum ∅ (coneSkeleton F) 2 i) (edge 1) (0 : ℂ) := by
    rw [show e ⁻¹' base ∅ (coneSkeleton F) 2 = rays P from Set.ext hbase]
    refine (hasSidesAt_of_finite (q := q) (K := {z | ‖(z : ℂ)‖ ≤ 1}) ?_
      (fun p => isSide_of_norm_eq hP h1 (hq p).1 (hqn p) (hq p).2.1 (hq p).2.2 hS)
        ?_).comp_homeomorph halfEucOne
    · have hc : IsClosedEmbedding fun z : HalfPlane => (z : ℂ) :=
        (isClosed_le continuous_const Complex.continuous_re).isClosedEmbedding_subtypeVal
      convert hc.isCompact_preimage (isCompact_closedBall (0 : ℂ) 1) using 1
      ext z
      simp
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with y hy hyP
      obtain ⟨p, z, rfl⟩ := hcov y hyP
      exact ⟨p, z, hqn p z ▸ (mem_ball_zero_iff.1 hy).le, rfl⟩
  have h := HasSidesAt.map e.isOpenEmbedding h
  rwa [show e 0 = ⟨0, h0⟩ from Subtype.ext L.map_zero] at h

/-- The tip of a cone is a point of the first step. -/
theorem isSidedAt_cone_of_hasSidesAt (h : ∀ i (h0 : 0 ∈ coneSkeleton F (i + 1)),
    HasSidesAt (base ∅ (coneSkeleton F) (i + 1)) (baseStratum ∅ (coneSkeleton F) (i + 1)) (edge i)
      (⟨0, h0⟩ : coneSkeleton F (i + 1))) : IsSidedAt ∅ (coneSkeleton F) 0 where
  notMem := False.elim
  exists_chart i hx hb := by
    cases i with
    | zero =>
      have : Unique (coneSkeleton F 0) := Set.uniqueSingleton 0
      exact ⟨_, (Homeomorph.homeomorphOfUnique (Euc 0) _).isOpenEmbedding,
        ⟨0, Subsingleton.elim _ _⟩, fun v h => h.elim id fun ⟨j, hj, _⟩ => Nat.not_lt_zero j hj⟩
    | succ i => exact (hb (Or.inr ⟨0, i.succ_pos, rfl⟩)).elim
  hasSidesAt i hx _ := h i hx

/-- Steps that are everything have no sides. -/
theorem hasSidesAt_of_subset {X : Type*} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X} {i : ℕ}
    (h : F (i + 1) ⊆ F i) (x : F (i + 1)) :
    HasSidesAt (base E F (i + 1)) (baseStratum E F (i + 1)) (edge i) x :=
  hasSidesAt_of_mem_nhds (Filter.univ_mem' fun y => Or.inr ⟨i, i.lt_succ_self, h y.2⟩)

/-- The sphere of dimension zero has two points. -/
instance finite_unitSphere_zero : Finite (UnitSphere 0) := by
  have h (x : UnitSphere 0) : (x.1 0 : ℝ) ∈ ({1, -1} : Set ℝ) := by
    have := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at this
    exact eq_or_eq_neg_of_abs_eq this
  refine Finite.of_injective (fun x : UnitSphere 0 => (⟨_, h x⟩ : ({1, -1} : Set ℝ)))
    fun x y hxy => ?_
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact congrArg Subtype.val hxy

/-- The line with a point. -/
theorem isSidedAt_cone_zero {F : ℕ → Set (UnitSphere 0)} (hF : ∀ i, F i = univ) :
    IsSidedAt ∅ (coneSkeleton F) 0 := isSidedAt_cone_of_hasSidesAt fun i h0 => by
  cases i with
  | zero =>
    have : Nonempty (UnitSphere 0) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact hasSidesAt_cone_one (toFinite _) (hF 0 ▸ univ_nonempty) h0
  | succ i => exact hasSidesAt_of_subset (fun y _ _ => hF i ▸ trivial) _

/-- The plane with rays. -/
theorem isSidedAt_cone_one {F : ℕ → Set (UnitSphere 1)} (h0 : (F 0).Finite) (hne : (F 0).Nonempty)
    (hF : ∀ i, F (i + 1) = univ) : IsSidedAt ∅ (coneSkeleton F) 0 :=
  isSidedAt_cone_of_hasSidesAt fun i h => by
  match i with
  | 0 => exact hasSidesAt_cone_one h0 hne h
  | 1 => exact hasSidesAt_cone_two h0 hne (hF 0) h
  | i + 2 => exact hasSidesAt_of_subset (fun y _ _ => hF i ▸ trivial) _

end CutOpen
