import Canon.AlgebraicTopology.IntersectionHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

open CategoryTheory Opposite Simplicial TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u v w

namespace Pseudomanifold.Sanity

/-- Charts on a subset `T` of an `n`-manifold `M` in dimension `k`, with the smoothness law: the
open-subset charts when `k = n`, the one-point chart when `k = 0` and `T` is a point, and the empty
atlas otherwise. -/
def stratumAtlas {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (T : Set M) (k : ℕ)
    (hn : k = n → IsOpen T) (h0 : k ≠ n → k = 0 → T.Subsingleton)
    (hE : k ≠ n → k ≠ 0 → T = ∅) :
    Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k)) T, (letI := c; IsManifold (𝓡 k) ∞ T) :=
  open Classical in
  if hk : k = n then by
    subst hk
    exact ⟨inferInstanceAs (ChartedSpace _ (⟨T, hn rfl⟩ : Opens M)),
      inferInstanceAs (IsManifold (𝓡 k) ∞ (⟨T, hn rfl⟩ : Opens M))⟩
  else if hk0 : k = 0 then
    if hne : T.Nonempty then by
      subst hk0
      haveI : Subsingleton T := (Set.subsingleton_coe T).2 (h0 hk rfl)
      haveI : Unique T := uniqueOfSubsingleton ⟨hne.some, hne.some_mem⟩
      exact ⟨(Homeomorph.homeomorphOfUnique T
          (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.singletonChartedSpace,
        (Homeomorph.homeomorphOfUnique T
          (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.isManifold_singleton⟩
    else
      haveI : IsEmpty T := Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hne)
      letI : ChartedSpace (EuclideanSpace ℝ (Fin k)) T := ChartedSpace.empty _ _
      ⟨inferInstance, IsManifold.empty _⟩
  else
    haveI : IsEmpty T := Set.isEmpty_coe_sort.2 (hE hk hk0)
    letI : ChartedSpace (EuclideanSpace ℝ (Fin k)) T := ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩

/-- A pseudomanifold structure on a filtration of an `n`-manifold whose top stratum is open,
whose `0`-stratum is at most a point, and whose other strata are empty. -/
def ofStrata {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (s : ℕ → Set M) (hc : ∀ i, IsClosed (s i)) (hm : Monotone s)
    (hd : s n = Set.univ) (hn : IsOpen (Set.filtrationStratum s n))
    (h0 : n ≠ 0 → (Set.filtrationStratum s 0).Subsingleton)
    (hE : ∀ k, k ≠ n → k ≠ 0 → Set.filtrationStratum s k = ∅)
    (hcod : ∀ k, k + 1 = n → Set.filtrationStratum s k = ∅)
    (hdense : Dense (Set.filtrationStratum s n))
    (hcone : ∀ S : StratifiedSpace M n, S.skeleton = s → S.IsLocallyConeLike) :
    Pseudomanifold M n where
  skeleton := s
  isClosed_skeleton := hc
  monotone_skeleton := hm
  skeleton_dim := hd
  chartedSpace k := (stratumAtlas _ k (fun h => by subst h; exact hn)
    (fun h h' => by subst h'; exact h0 (Ne.symm h)) (hE k)).1
  isManifold k := (stratumAtlas _ k (fun h => by subst h; exact hn)
    (fun h h' => by subst h'; exact h0 (Ne.symm h)) (hE k)).2
  stratum_codim_one := hcod
  dense_stratum_top := hdense
  isLocallyConeLike := hcone _ rfl

/-- The local cone condition holds vacuously when every stratum below the top is empty. -/
theorem isLocallyConeLike_of_strata_empty {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : StratifiedSpace X n) (h : ∀ k < n, Set.filtrationStratum S.skeleton k = ∅) :
    S.IsLocallyConeLike := by
  rw [StratifiedSpace.IsLocallyConeLike]
  intro k hk hkn x hx
  rw [h (n - k) (by omega)] at hx
  exact absurd hx (Set.notMem_empty x)

/-- The one-stratum filtration `X_i = ∅` for `i < n`, `X_i = M` for `i ≥ n`. -/
def trivialSkeleton (M : Type) (n : ℕ) : ℕ → Set M := fun i => if i < n then ∅ else Set.univ

theorem filtrationStratum_trivialSkeleton (M : Type) (n k : ℕ) :
    Set.filtrationStratum (trivialSkeleton M n) k = if k = n then Set.univ else ∅ := by
  cases k with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [Set.filtrationStratum, trivialSkeleton]
    · simp [Set.filtrationStratum, trivialSkeleton, h, h.ne]
  | succ k =>
    rcases lt_trichotomy (k + 1) n with h | rfl | h
    · simp [Set.filtrationStratum, trivialSkeleton, h, h.ne, show k < n by omega]
    · simp [Set.filtrationStratum, trivialSkeleton]
    · simp [Set.filtrationStratum, trivialSkeleton, show ¬ k + 1 < n by omega,
        show ¬ k < n by omega, show k + 1 ≠ n by omega]

/-- A smooth `n`-manifold with its one-stratum filtration, as an `n`-pseudomanifold. -/
def trivialPseudomanifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Pseudomanifold M n :=
  ofStrata (trivialSkeleton M n)
    (fun i => by unfold trivialSkeleton; split_ifs <;> simp)
    (fun i j hij => by
      unfold trivialSkeleton
      split_ifs <;> first | omega | simp)
    (by simp [trivialSkeleton])
    (by rw [filtrationStratum_trivialSkeleton, if_pos rfl]; exact isOpen_univ)
    (fun h => by
      rw [filtrationStratum_trivialSkeleton, if_neg (Ne.symm h)]; exact Set.subsingleton_empty)
    (fun k hk _ => by rw [filtrationStratum_trivialSkeleton, if_neg hk])
    (fun k hk => by rw [filtrationStratum_trivialSkeleton, if_neg (show k ≠ n by omega)])
    (by rw [filtrationStratum_trivialSkeleton, if_pos rfl]; exact dense_univ)
    (fun S hS => isLocallyConeLike_of_strata_empty S fun k hk => by
      rw [hS, filtrationStratum_trivialSkeleton, if_neg hk.ne])

/-- A smooth `n`-manifold with the one-stratum filtration is an `n`-pseudomanifold with
no strata below the top dimension. -/
theorem exists_pseudomanifold_of_manifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ P : Pseudomanifold M n, ∀ i < n, P.skeleton i = ∅ :=
  ⟨trivialPseudomanifold n M, fun i hi => show trivialSkeleton M n i = ∅ from if_pos hi⟩

/-- A single point with `X_0 = X` is a `0`-dimensional stratified space of compact type. -/
theorem point_stratifiedSpace :
    ∃ S : StratifiedSpace (EuclideanSpace ℝ (Fin 0)) 0,
      S.skeleton 0 = Set.univ ∧ ∀ i, IsCompact (S.skeleton i) :=
  ⟨(trivialPseudomanifold 0 _).toStratifiedSpace, (trivialPseudomanifold 0 _).skeleton_dim,
    fun _ => (Set.toFinite _).isCompact⟩

/-- Non-instance: `ℝ` is not a `0`-dimensional stratified space (its only stratum would be a
`0`-manifold). -/
theorem isEmpty_stratifiedSpace_real : IsEmpty (StratifiedSpace ℝ 0) := by
  refine ⟨fun S => ?_⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Set.filtrationStratum S.skeleton 0) :=
    S.chartedSpace 0
  have hmem : ∀ y : ℝ, y ∈ Set.filtrationStratum S.skeleton 0 := fun y => by
    show y ∈ S.skeleton 0
    rw [S.skeleton_dim]
    trivial
  obtain ⟨x, hx⟩ : ∃ x : Set.filtrationStratum S.skeleton 0, x.1 = 0 := ⟨⟨0, hmem 0⟩, rfl⟩
  apply not_isOpen_singleton (0 : ℝ)
  obtain ⟨t', ht', hts'⟩ := isOpen_induced_iff.1 (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
  convert ht'
  ext y
  constructor
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
    rw [← hts'] at this
    rw [← hx]
    exact this
  · intro hy
    have hy' : (⟨y, hmem y⟩ : Set.filtrationStratum S.skeleton 0) ∈
        (chartAt (EuclideanSpace ℝ (Fin 0)) x).source := by
      rw [← hts']
      exact hy
    have := (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy'
      (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x) (Subsingleton.elim _ _)
    exact (congrArg Subtype.val this).trans hx

/-- From the dimension on the filtration is the whole space. -/
theorem skeleton_eq_univ_of_le {X : Type} [TopologicalSpace X] {n i : ℕ} (S : StratifiedSpace X n)
    (h : n ≤ i) : S.skeleton i = Set.univ :=
  Set.eq_univ_of_forall fun _ => S.monotone_skeleton h (S.skeleton_dim.symm ▸ Set.mem_univ _)

/-- There is no stratum above the dimension. -/
theorem stratum_eq_empty_of_lt {X : Type} [TopologicalSpace X] {n k : ℕ} (S : StratifiedSpace X n)
    (h : n < k) : Set.filtrationStratum S.skeleton k = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  show S.skeleton (k + 1) \ S.skeleton k = ∅
  rw [skeleton_eq_univ_of_le S (show n ≤ k by omega), Set.sdiff_eq_empty]
  exact Set.subset_univ _

/-- In a Hausdorff second countable space the strata are smooth manifolds in the narrow sense,
Hausdorff and second countable. -/
theorem t2Space_secondCountable_stratum {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {n : ℕ} (S : StratifiedSpace X n) (k : ℕ) :
    T2Space (Set.filtrationStratum S.skeleton k) ∧
      SecondCountableTopology (Set.filtrationStratum S.skeleton k) ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) (Set.filtrationStratum S.skeleton k)) :=
  ⟨inferInstance, inferInstance, ⟨S.chartedSpace k⟩⟩

/-- A smooth manifold is a stratified space without strata below its dimension. -/
theorem exists_stratifiedSpace_of_manifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ S : StratifiedSpace M n, ∀ i < n, S.skeleton i = ∅ :=
  ⟨(trivialPseudomanifold n M).toStratifiedSpace,
    fun i hi => show trivialSkeleton M n i = ∅ from if_pos hi⟩

/-- The line with a generic point: an open set is empty or contains the generic point. -/
@[reducible] def genericLine : TopologicalSpace (Option ℝ) where
  IsOpen U := U = ∅ ∨ (none ∈ U ∧ IsOpen (some ⁻¹' U))
  isOpen_univ := Or.inr ⟨Set.mem_univ _, isOpen_univ⟩
  isOpen_inter s t hs ht := by
    rcases hs with rfl | ⟨hs, hs'⟩
    · exact Or.inl (Set.empty_inter t)
    rcases ht with rfl | ⟨ht, ht'⟩
    · exact Or.inl (Set.inter_empty s)
    exact Or.inr ⟨⟨hs, ht⟩, hs'.inter ht'⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, none ∈ U
    · refine Or.inr ⟨Set.mem_sUnion.2 h, ?_⟩
      rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).elim (fun e => by simp [e]) And.right
    · refine Or.inl (Set.sUnion_eq_empty.2 fun U hU => (hS U hU).resolve_right ?_)
      exact fun h' => h ⟨U, hU, h'.1⟩

/-- Non-instance: the generic point of a line, dense and open, is no vertex set, though it is
discrete and its complement is a line. -/
theorem not_exists_stratifiedSpace_generic_vertex :
    letI := genericLine
    ¬ ∃ S : StratifiedSpace (Option ℝ) 1, S.skeleton 0 = {none} := by
  letI := genericLine
  rintro ⟨S, h⟩
  have hc := (S.isClosed_skeleton 0).isOpen_compl
  rw [h] at hc
  rcases hc with he | ⟨hn, -⟩
  · exact (Set.ext_iff.1 he (some 0)).1 (by simp)
  · exact hn rfl

/-- Non-instance: `ℝ` filtered by `{0} ⊆ ℝ` has a codimension-one stratum, so it is not a
`1`-dimensional pseudomanifold. -/
theorem not_exists_pseudomanifold_real_point :
    ¬ ∃ P : Pseudomanifold ℝ 1, P.skeleton 0 = {0} := by
  rintro ⟨P, hP⟩
  have h := P.stratum_codim_one 0 rfl
  have h' : Set.filtrationStratum P.skeleton 0 = {0} := hP
  rw [h'] at h
  exact Set.singleton_ne_empty 0 h

/-- Non-instance: `ℝ² ⊔ {∗}` filtered by `X_0 = X_1 = {∗}` is not a `2`-dimensional
pseudomanifold: its top stratum `ℝ²` is not dense, since `{∗}` is open. -/
theorem not_exists_pseudomanifold_plane_sum_point :
    ¬ ∃ P : Pseudomanifold (EuclideanSpace ℝ (Fin 2) ⊕ Unit) 2,
      P.skeleton 0 = {Sum.inr ()} ∧ P.skeleton 1 = {Sum.inr ()} := by
  rintro ⟨P, -, h1⟩
  have hd : Dense (P.skeleton 2 \ P.skeleton 1) := P.dense_stratum_top
  obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty (Set.range Sum.inr) isOpen_range_inr
    ⟨Sum.inr (), (), rfl⟩
  obtain ⟨⟨⟩, rfl⟩ := hx
  rw [h1] at hx'
  exact hx'.2 rfl

/-- Degenerate: the empty space is an `n`-dimensional pseudomanifold for every `n`. -/
theorem empty_pseudomanifold (n : ℕ) : Nonempty (Pseudomanifold PEmpty.{1} n) :=
  ⟨{ skeleton := fun _ => Set.univ
     isClosed_skeleton := fun _ => isClosed_univ
     monotone_skeleton := fun _ _ _ => le_rfl
     skeleton_dim := rfl
     chartedSpace := fun k => ChartedSpace.empty (EuclideanSpace ℝ (Fin k)) _
     isManifold := fun k => by
       let := ChartedSpace.empty (EuclideanSpace ℝ (Fin k))
         ↥(Set.filtrationStratum (fun _ : ℕ => (Set.univ : Set PEmpty.{1})) k)
       exact IsManifold.empty _
     stratum_codim_one := fun _ _ => Set.eq_empty_of_isEmpty _
     dense_stratum_top := fun x => x.elim
     isLocallyConeLike := by
       rw [StratifiedSpace.IsLocallyConeLike]
       intro _ _ _ x
       exact x.elim }⟩

/-- The model space `ℝ^{m+2}`. -/
abbrev Y (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 2))

/-- The filtration of `ℝ^{m+2}` with the origin as its only singular stratum. -/
def coneSkeleton (m : ℕ) : ℕ → Set (Y m) := fun i => if i < m + 2 then {0} else Set.univ

theorem filtrationStratum_coneSkeleton (m k : ℕ) :
    Set.filtrationStratum (coneSkeleton m) k =
      if k = m + 2 then Set.univ \ {0} else if k = 0 then {0} else ∅ := by
  cases k with
  | zero => simp [Set.filtrationStratum, coneSkeleton]
  | succ k =>
    rcases lt_trichotomy (k + 1) (m + 2) with h | h | h
    · simp [Set.filtrationStratum, coneSkeleton, h, show k < m + 2 by omega,
        show k ≠ m + 1 by omega]
    · obtain rfl : k = m + 1 := by omega
      simp [Set.filtrationStratum, coneSkeleton]
    · simp [Set.filtrationStratum, coneSkeleton, show ¬ k + 1 < m + 2 by omega,
        show ¬ k < m + 2 by omega, show k ≠ m + 1 by omega]

/-- The unit sphere of `ℝ^{m+2}` is an `(m+1)`-manifold. -/
instance (m : ℕ) : Fact (Module.finrank ℝ (Y m) = m + 1 + 1) := ⟨by simp⟩

/-- The map `(v, r) ↦ r • v` from `S^{m+1} × [0, 1)` onto the open unit ball of `ℝ^{m+2}`. -/
def polar (m : ℕ) (a : Metric.sphere (0 : Y m) 1 × Set.Ico (0 : ℝ) 1) : Metric.ball (0 : Y m) 1 :=
  ⟨(a.2 : ℝ) • (a.1 : Y m), by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere a.1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg a.2.2.1]
    exact a.2.2.2⟩

theorem continuous_polar (m : ℕ) : Continuous (polar m) :=
  ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem norm_polar (m : ℕ) (a : Metric.sphere (0 : Y m) 1 × Set.Ico (0 : ℝ) 1) :
    ‖((polar m a : Metric.ball (0 : Y m) 1) : Y m)‖ = a.2 := by
  simp only [polar, norm_smul, norm_eq_of_mem_sphere a.1, mul_one, Real.norm_eq_abs,
    abs_of_nonneg a.2.2.1]

theorem isClosedMap_polar (m : ℕ) : IsClosedMap (polar m) := by
  refine (isProperMap_iff_isCompact_preimage.2 ⟨continuous_polar m, fun K hK => ?_⟩).isClosedMap
  have hK' : IsCompact ((↑) '' K : Set (Y m)) := hK.image continuous_subtype_val
  obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hK'.isClosed (by rintro _ ⟨y, _, rfl⟩; exact y.2)
  have hc : IsCompact (Subtype.val ⁻¹' Set.Iic ρ : Set (Set.Ico (0 : ℝ) 1)) := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (0 : ℝ)) (b := ρ) using 1
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩
    · rintro ⟨h0, hr⟩
      exact ⟨⟨r, h0, by linarith⟩, hr, rfl⟩
  refine (isCompact_univ.prod hc).of_isClosed_subset
    (hK.isClosed.preimage (continuous_polar m)) ?_
  rintro ⟨v, r⟩ hr
  refine ⟨trivial, ?_⟩
  have h := hKρ ⟨_, hr, rfl⟩
  rw [mem_ball_zero_iff, norm_polar] at h
  exact (show (r : ℝ) ≤ ρ from h.le)

/-- The map `c°(S^{m+1}) → B(0, 1)` induced by `polar`. -/
def coneToBall (m : ℕ) : OpenCone (Metric.sphere (0 : Y m) 1) → Metric.ball (0 : Y m) 1 :=
  Quotient.lift (polar m) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · apply Subtype.ext
      simp [polar, ha, hb]

theorem coneToBall_mk (m : ℕ) (a : Metric.sphere (0 : Y m) 1 × Set.Ico (0 : ℝ) 1) :
    coneToBall m (Quotient.mk _ a) = polar m a := rfl

theorem coneToBall_injective (m : ℕ) : Function.Injective (coneToBall m) := by
  intro x y h
  induction x using Quotient.inductionOn with | h a => ?_
  induction y using Quotient.inductionOn with | h b => ?_
  rw [coneToBall_mk, coneToBall_mk] at h
  have hn : (a.2 : ℝ) = b.2 := by rw [← norm_polar, ← norm_polar, h]
  have h' : (a.2 : ℝ) • (a.1 : Y m) = (b.2 : ℝ) • (b.1 : Y m) := congrArg Subtype.val h
  apply Quotient.sound
  by_cases h0 : (a.2 : ℝ) = 0
  · exact Or.inr ⟨h0, hn ▸ h0⟩
  · left
    rw [← hn] at h'
    exact Prod.ext (Subtype.ext (smul_right_injective _ h0 h')) (Subtype.ext hn)

theorem coneToBall_surjective (m : ℕ) : Function.Surjective (coneToBall m) := by
  rintro ⟨y, hy⟩
  rw [mem_ball_zero_iff] at hy
  by_cases h0 : y = 0
  · obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : Y m)) (r := 1)).2 zero_le_one
    refine ⟨Quotient.mk _ (⟨v, hv⟩, ⟨0, le_rfl, one_pos⟩), Subtype.ext ?_⟩
    simp [coneToBall_mk, polar, h0]
  · refine ⟨Quotient.mk _ (⟨‖y‖⁻¹ • y, ?_⟩, ⟨‖y‖, norm_nonneg _, hy⟩), Subtype.ext ?_⟩
    · simp [norm_smul, h0]
    · simp [coneToBall_mk, polar, smul_smul, h0]

theorem continuous_coneToBall (m : ℕ) : Continuous (coneToBall m) :=
  (continuous_polar m).quotient_lift _

theorem isClosedMap_coneToBall (m : ℕ) : IsClosedMap (coneToBall m) := by
  intro C hC
  have hC' : coneToBall m '' C = polar m '' (Quotient.mk (OpenCone.setoid _) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Quotient.inductionOn with | h a => exact ⟨a, hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, rfl⟩
  rw [hC']
  exact isClosedMap_polar m _ (hC.preimage continuous_quotient_mk')

/-- The open cone on `S^{m+1}` is homeomorphic to the open unit ball of `ℝ^{m+2}`. -/
def coneHomeo (m : ℕ) : OpenCone (Metric.sphere (0 : Y m) 1) ≃ₜ Metric.ball (0 : Y m) 1 :=
  (Equiv.ofBijective _ ⟨coneToBall_injective m, coneToBall_surjective m⟩
    ).toHomeomorphOfContinuousClosed (continuous_coneToBall m) (isClosedMap_coneToBall m)

theorem coneHomeo_symm_mem_skeleton (m : ℕ) (t : ℕ → Set (Metric.sphere (0 : Y m) 1)) (j : ℕ)
    (y : Metric.ball (0 : Y m) 1) :
    (coneHomeo m).symm y ∈ OpenCone.skeleton t j ↔
      ∃ a, ((a.2 : ℝ) = 0 ∨ ∃ i, i + 1 = j ∧ a.1 ∈ t i) ∧ polar m a = y := by
  simp only [OpenCone.skeleton]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  exact (coneHomeo m).eq_symm_apply (x := Quotient.mk _ a)

/-- `ℝ^{m+2}` with the origin as its point stratum is locally cone-like: the link of the origin is
the sphere `S^{m+1}` with its one-stratum filtration. -/
theorem isLocallyConeLike_cone (m : ℕ) (S : StratifiedSpace (Y m) (m + 2))
    (hS : S.skeleton = coneSkeleton m) : S.IsLocallyConeLike := by
  rw [StratifiedSpace.IsLocallyConeLike]
  intro k hk hkn x hx
  rw [hS, filtrationStratum_coneSkeleton, if_neg (by omega)] at hx
  split_ifs at hx with h0
  swap
  · exact absurd hx (Set.notMem_empty x)
  obtain rfl : k = m + 2 := by omega
  obtain rfl : x = 0 := hx
  rw [Nat.sub_self, show m + 2 - 1 = m + 1 from rfl]
  let T := trivialPseudomanifold (m + 1) (Metric.sphere (0 : Y m) 1)
  refine ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    Metric.sphere (0 : Y m) 1, inferInstance, inferInstance, T.toStratifiedSpace,
    T.stratum_codim_one, T.dense_stratum_top, T.isLocallyConeLike,
    (coneHomeo m).symm.trans (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) _).symm,
    fun i => ?_⟩
  ext z
  obtain ⟨y, rfl⟩ := ((coneHomeo m).symm.trans
    (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) _).symm).surjective z
  rw [Homeomorph.injective _ |>.mem_set_image]
  simp only [Set.mem_ofPred_eq, zero_le, true_and, Nat.sub_zero, hS]
  change _ ↔ (coneHomeo m).symm y ∈ _
  rw [coneHomeo_symm_mem_skeleton]
  unfold coneSkeleton
  split_ifs with hi
  · constructor
    · intro hy
      obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : Y m)) (r := 1)).2 zero_le_one
      refine ⟨(⟨v, hv⟩, ⟨0, le_rfl, one_pos⟩), Or.inl rfl, Subtype.ext ?_⟩
      rw [Set.mem_singleton_iff.1 hy]
      simp [polar]
    · rintro ⟨a, ha | ⟨i', hi', hmem⟩, rfl⟩
      · simp [polar, ha]
      · have : i' < m + 1 := by omega
        simp [T, trivialPseudomanifold, ofStrata, trivialSkeleton, this] at hmem
  · simp only [Set.mem_univ, true_iff]
    obtain ⟨c, hc⟩ := coneToBall_surjective m y
    induction c using Quotient.inductionOn with | h a => ?_
    refine ⟨a, Or.inr ⟨i - 1, by omega, ?_⟩, hc⟩
    have : ¬ i - 1 < m + 1 := by omega
    simp [T, trivialPseudomanifold, ofStrata, trivialSkeleton, this]

/-- `ℝ^{m+2}` as an `(m+2)`-pseudomanifold with a singular point at the origin. -/
def cone (m : ℕ) : Pseudomanifold (Y m) (m + 2) :=
  ofStrata (coneSkeleton m)
    (fun i => by
      unfold coneSkeleton
      split_ifs
      · exact isClosed_singleton
      · exact isClosed_univ)
    (fun i j hij => by
      unfold coneSkeleton
      split_ifs <;> first | omega | simp)
    (by simp [coneSkeleton])
    (by
      rw [filtrationStratum_coneSkeleton, if_pos rfl]
      exact isOpen_univ.sdiff isClosed_singleton)
    (fun _ => by
      rw [filtrationStratum_coneSkeleton, if_neg (show (0 : ℕ) ≠ m + 2 by omega), if_pos rfl]
      exact Set.subsingleton_singleton)
    (fun k hk hk0 => by rw [filtrationStratum_coneSkeleton, if_neg hk, if_neg hk0])
    (fun k hk => by
      rw [filtrationStratum_coneSkeleton, if_neg (show k ≠ m + 2 by omega),
        if_neg (show k ≠ 0 by omega)])
    (by
      rw [filtrationStratum_coneSkeleton, if_pos rfl]
      exact Dense.mono (fun x hx => ⟨trivial, hx⟩) (dense_compl_singleton 0))
    (isLocallyConeLike_cone m)

theorem cone_skeleton_of_lt (m i : ℕ) (h : i < m + 2) : (cone m).skeleton i = {0} :=
  show coneSkeleton m i = {0} from if_pos h

/-- The origin of `ℝ^{m+2}` is a stratum: the cone pseudomanifold exists. -/
theorem exists_pseudomanifold_cone (m : ℕ) :
    ∃ P : Pseudomanifold (Y m) (m + 2), ∀ i < m + 2, P.skeleton i = {0} :=
  ⟨cone m, cone_skeleton_of_lt m⟩

/-- The zero perversity `p ≡ 0`. -/
def zeroPerversity (n : ℕ) : Perversity n where
  toFun _ := 0
  map_two _ := rfl
  map_succ _ _ _ := Or.inl rfl

/-- The top perversity `t(k) = k - 2`. -/
def topPerversity (n : ℕ) : Perversity n where
  toFun k := k.1 - 2
  map_two _ := rfl
  map_succ i h _ := Or.inr (show i + 1 - 2 = i - 2 + 1 by omega)

/-- The zero perversity and the top perversity `p(k) = k - 2` are perversities. -/
theorem exists_zero_and_top_perversity (n : ℕ) :
    (∃ p : Perversity n, ∀ k, p k = 0) ∧ ∃ p : Perversity n, ∀ k, p k = k.1 - 2 :=
  ⟨⟨zeroPerversity n, fun _ => rfl⟩, ⟨topPerversity n, fun _ => rfl⟩⟩

/-- Non-instance: no perversity in dimension `3` jumps from `p(2) = 0` to `p(3) = 2`. -/
theorem not_exists_perversity_jump :
    ¬ ∃ p : Perversity 3, p ⟨3, by norm_num, le_rfl⟩ = 2 := by
  rintro ⟨p, hp⟩
  have h2 : p.toFun ⟨2, le_rfl, by norm_num⟩ = 0 := p.map_two (by norm_num)
  have h3 : p.toFun ⟨2 + 1, by norm_num, le_rfl⟩ = 2 := hp
  rcases p.map_succ 2 le_rfl (le_refl 3) with h | h <;> rw [h, h2] at h3 <;> simp at h3

/-- Non-instance: no perversity in dimension `2` has `p(2) = 1`. -/
theorem not_exists_perversity_two_eq_one :
    ¬ ∃ p : Perversity 2, p ⟨2, le_rfl, le_rfl⟩ = 1 := by
  rintro ⟨p, hp⟩
  exact one_ne_zero (hp.symm.trans (p.map_two le_rfl))

theorem stdSimplex.notMem_skeleton_of_neg {j : ℕ} (x : stdSimplex ℝ (Fin (j + 1))) {d : ℤ}
    (hd : d < 0) : x ∉ stdSimplex.skeleton j d := by
  rintro ⟨s, hs, hx⟩
  have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
  subst hs0
  have hx' : ∀ v, x.1 v = 0 := fun v => hx v (Finset.notMem_empty v)
  have h1 := x.2.2
  simp [hx'] at h1

theorem stdSimplex.mem_skeleton_zero_of_sum_sq (x : stdSimplex ℝ (Fin 3))
    (hx : ∑ i, (x.1 i) ^ 2 = 1) : x ∈ stdSimplex.skeleton 2 0 := by
  obtain ⟨hnn, hsum⟩ := x.2
  simp only [Fin.sum_univ_three] at hx hsum
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  have hsq : (x.1 0 + x.1 1 + x.1 2) ^ 2 = 1 := by
    rw [hsum]; norm_num
  have hab : x.1 0 * x.1 1 = 0 := by
    nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  have hac : x.1 0 * x.1 2 = 0 := by
    nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  have hbc : x.1 1 * x.1 2 = 0 := by
    nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  by_cases ha : x.1 0 = 0
  · by_cases hb : x.1 1 = 0
    · refine ⟨{2}, by simp, fun v hv => show x.1 v = 0 from ?_⟩
      fin_cases v <;> simp_all
    · have hc : x.1 2 = 0 := (mul_eq_zero.1 hbc).resolve_left hb
      refine ⟨{1}, by simp, fun v hv => show x.1 v = 0 from ?_⟩
      fin_cases v <;> simp_all
  · have hb : x.1 1 = 0 := (mul_eq_zero.1 hab).resolve_left ha
    have hc : x.1 2 = 0 := (mul_eq_zero.1 hac).resolve_left ha
    refine ⟨{0}, by simp, fun v hv => show x.1 v = 0 from ?_⟩
    fin_cases v <;> simp_all

/-- A nonzero vector of `ℝ^{m+2}`. -/
def vec (m : ℕ) : Y m := (exists_ne (0 : Y m)).choose

theorem vec_ne_zero (m : ℕ) : vec m ≠ 0 := (exists_ne (0 : Y m)).choose_spec

/-- The 2-simplex `σ(x) = (1 - Σ xᵢ²) • v` in `ℝ^{m+2}`: it meets the origin exactly at its
three vertices. -/
def coneSimplex (m : ℕ) : C(stdSimplex ℝ (Fin 3), Y m) :=
  ⟨fun x => (1 - ∑ i, (x.1 i) ^ 2) • vec m, by
    first
    | fun_prop
    | exact (continuous_const.sub (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).pow 2)).smul continuous_const⟩

theorem coneSimplex_apply (m : ℕ) (x : stdSimplex ℝ (Fin 3)) :
    coneSimplex m x = (1 - ∑ i, (x.1 i) ^ 2) • vec m := rfl

theorem sum_sq_eq_one_of_coneSimplex (m : ℕ) (x : stdSimplex ℝ (Fin 3))
    (h : coneSimplex m x = 0) : ∑ i, (x.1 i) ^ 2 = 1 := by
  rw [coneSimplex_apply, smul_eq_zero] at h
  rcases h with h | h
  · linarith
  · exact absurd h (vec_ne_zero m)

theorem coneSimplex_vertex (m : ℕ) (v : Fin 3) : coneSimplex m (stdSimplex.vertex v) = 0 := by
  rw [coneSimplex_apply]
  have : ∑ i, ((stdSimplex.vertex (S := ℝ) v : stdSimplex ℝ (Fin 3)).1 i) ^ 2 = 1 := by
    show ∑ i : Fin 3, ((Pi.single v (1 : ℝ) : Fin 3 → ℝ) i) ^ 2 = (1 : ℝ)
    simp [Pi.single_apply]
  rw [this, sub_self, zero_smul]

/-- The 2-simplex through the cone point only at its vertices is allowable for the top
perversity. -/
theorem isAllowable_coneSimplex_top (m : ℕ) :
    (cone m).IsAllowable (topPerversity (m + 2)) (coneSimplex m) := by
  intro k x hx
  have hk1 := k.2.1
  have hk2 := k.2.2
  rw [cone_skeleton_of_lt m (m + 2 - (k : ℕ)) (by omega)] at hx
  have h1 := sum_sq_eq_one_of_coneSimplex m x hx
  show x ∈ stdSimplex.skeleton 2 (((2 : ℕ) : ℤ) - ((k : ℕ) : ℤ) + (((k : ℕ) - 2 : ℕ) : ℤ))
  rw [show (((2 : ℕ) : ℤ) - ((k : ℕ) : ℤ) + (((k : ℕ) - 2 : ℕ) : ℤ)) = 0 by omega]
  exact stdSimplex.mem_skeleton_zero_of_sum_sq x h1

/-- The same 2-simplex is not allowable for the zero perversity in dimension `≥ 3`: it meets the
point stratum (codimension `3` or more) at a vertex. -/
theorem not_isAllowable_coneSimplex_zero (m : ℕ) :
    ¬ (cone (m + 1)).IsAllowable (zeroPerversity (m + 1 + 2)) (coneSimplex (m + 1)) := by
  intro h
  have hv := h ⟨3, by omega, by omega⟩ (stdSimplex.vertex 0) (by
    rw [cone_skeleton_of_lt (m + 1) _ (show m + 1 + 2 - 3 < m + 1 + 2 by omega)]
    exact coneSimplex_vertex (m + 1) 0)
  exact stdSimplex.notMem_skeleton_of_neg _
    (show ((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) < 0 by norm_num) hv

/-- With no singular strata (`X_i = ∅` for `i < n`), every singular chain is an
intersection chain, for every perversity. -/
theorem intersectionChains_eq_top_of_trivial {X : Type} [TopologicalSpace X] {n : ℕ}
    (P : Pseudomanifold X n) (hP : ∀ i < n, P.skeleton i = ∅) (p : Perversity n) (j : ℕ) :
    P.intersectionChains ℤ p j = ⊤ := by
  have hall : ∀ i, P.allowableSimplices p i = Set.univ := fun i =>
    Set.eq_univ_of_forall fun τ => by
      intro k x hx
      have hk1 := k.2.1
      have hk2 := k.2.2
      rw [hP (n - (k : ℕ)) (by omega)] at hx
      simp at hx
  simp [Pseudomanifold.intersectionChains, hall]

/-- The singular simplicial set of `ℝ^{m+2}`. -/
abbrev S (m : ℕ) : SSet := TopCat.toSSet.obj (TopCat.of (Y m))

/-- The constant singular `0`-simplex at the cone point `0 ∈ ℝ^{m+2}`. -/
def constTau (m : ℕ) : (S m) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ (0 : Y m))

/-- Non-instance: the `0`-chain `[0]` at the cone point is not an intersection chain (for the top
perversity, hence for every perversity): a `0`-simplex may not meet a stratum of codimension `≥ 2`. -/
theorem single_constTau_not_mem (m : ℕ) :
    Finsupp.single (constTau m) (1 : ℤ) ∉
      (cone m).intersectionChains ℤ (topPerversity (m + 2)) 0 := by
  intro h
  have hs := (Submodule.mem_inf.1 h).1
  rw [Finsupp.mem_supported] at hs
  have hτ : constTau m ∈ (cone m).allowableSimplices (topPerversity (m + 2)) 0 :=
    hs (by simp)
  have hv := hτ ⟨m + 2, by omega, le_rfl⟩ (stdSimplex.vertex 0) (by
    rw [cone_skeleton_of_lt m _ (show m + 2 - (m + 2) < m + 2 by omega), constTau,
      Equiv.apply_symm_apply]
    exact Set.mem_singleton_iff.2 rfl)
  exact stdSimplex.notMem_skeleton_of_neg _
    (show ((0 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) + ((m + 2 - 2 : ℕ) : ℤ) < 0 by omega) hv

/-- Maps out of the ring `R` are its elements: `coyoneda` at `R` is the forgetful functor. -/
def coyonedaRingIsoForget (R : Type u) [CommRing R] :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
      left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
      right_inv := fun x => by simp }) (fun _ => rfl)

/-- `ModuleCat.free R` and the coproduct functor `S ↦ ∐_S R` are both left adjoint to the
forgetful functor. -/
def freeIsoSigmaConst (R : Type u) [CommRing R] :
    ModuleCat.free R ≅ Limits.sigmaConst.obj (ModuleCat.of R R) :=
  (ModuleCat.adj R).leftAdjointUniq
    ((Limits.sigmaConstAdj (ModuleCat.of R R)).ofNatIsoRight (coyonedaRingIsoForget R))

/-- Agreement with Mathlib: `singularChainComplex R X` is isomorphic to Mathlib's singular chain
complex `singularChainComplexFunctor` with coefficients `ModuleCat.of R R`. -/
theorem nonempty_singularChainComplex_iso (R : Type u) [CommRing R] (X : Type u)
    [TopologicalSpace X] :
    Nonempty (AlgebraicTopology.singularChainComplex R X ≅
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).obj (TopCat.of X)) :=
  ⟨(AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (((SimplicialObject.whiskering _ _).mapIso (freeIsoSigmaConst R)).app
      (TopCat.toSSet.obj (TopCat.of X)))⟩

/-- Characterisation (pins the differential): the degreewise inclusions `IᵖC_j ⊆ C_j` form a chain
map `IᵖC_*(X; R) ⟶ C_*(X; R)`, so the differential of `IᵖC_*` is the restricted singular
boundary. -/
theorem exists_intersectionChainComplex_hom {X : Type w} [TopologicalSpace X] {n : ℕ}
    (R : Type v) [CommRing R] (P : Pseudomanifold X n) (p : Perversity n) :
    ∃ f : P.intersectionChainComplex R p ⟶ AlgebraicTopology.singularChainComplex R X,
      ∀ j, (f.f j).hom = (P.intersectionChains R p j).subtype :=
  ⟨{ f := fun j => ModuleCat.ofHom (P.intersectionChains R p j).subtype
     comm' := by
       rintro i j (rfl : j + 1 = i)
       simp only [Pseudomanifold.intersectionChainComplex, ChainComplex.of_d]
       rfl },
    fun _ => rfl⟩

/-- With no singular strata (`X_i = ∅` for `i < n`), `IᵖC_*(X; R)` is the singular chain
complex `C_*(X; R)`, for every perversity and every coefficient ring. -/
theorem nonempty_intersectionChainComplex_iso {X : Type w} [TopologicalSpace X] {n : ℕ}
    (R : Type v) [CommRing R] (P : Pseudomanifold X n) (hP : ∀ i < n, P.skeleton i = ∅)
    (p : Perversity n) :
    Nonempty (P.intersectionChainComplex R p ≅ AlgebraicTopology.singularChainComplex R X) := by
  obtain ⟨f, hf⟩ := exists_intersectionChainComplex_hom R P p
  have hall : ∀ i, P.allowableSimplices p i = Set.univ := fun i =>
    Set.eq_univ_of_forall fun τ => by
      intro k x hx
      have hk1 := k.2.1
      have hk2 := k.2.2
      rw [hP (n - (k : ℕ)) (by omega)] at hx
      simp at hx
  have htop : ∀ j, P.intersectionChains R p j = ⊤ := fun j => by
    simp [Pseudomanifold.intersectionChains, hall]
  have he : ∀ j, ((LinearEquiv.ofTop _ (htop j)).toModuleIso).hom = f.f j := fun j =>
    ModuleCat.hom_ext (LinearMap.ext fun φ => (LinearMap.congr_fun (hf j) φ).symm)
  exact ⟨HomologicalComplex.Hom.isoOfComponents
    (fun j => (LinearEquiv.ofTop _ (htop j)).toModuleIso)
    (fun i j _ => by rw [he, he]; exact f.comm i j)⟩

/-- With no singular strata, `IᵖH_j(X; R) ≅ H_j(X; R)`. -/
theorem nonempty_intersectionHomology_iso {X : Type w} [TopologicalSpace X] {n : ℕ}
    (R : Type v) [CommRing R] (P : Pseudomanifold X n) (hP : ∀ i < n, P.skeleton i = ∅)
    (p : Perversity n) (j : ℕ) :
    Nonempty (P.intersectionHomology R p j ≅
      (AlgebraicTopology.singularChainComplex R X).homology j) :=
  let ⟨e⟩ := nonempty_intersectionChainComplex_iso R P hP p
  ⟨HomologicalComplex.homologyMapIso e j⟩

end Pseudomanifold.Sanity

namespace Pseudomanifold.Sanity

/-- The filtration `X_0 = {0} ⊆ X_1 = ℝ¹` of the line. -/
def markedLineSkeleton_prepWitness : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun i => if i < 1 then {0} else Set.univ

theorem filtrationStratum_markedLineSkeleton_prepWitness (k : ℕ) :
    Set.filtrationStratum markedLineSkeleton_prepWitness k =
      if k = 1 then Set.univ \ {0} else if k = 0 then {0} else ∅ := by
  rcases k with _ | _ | k
  · simp [Set.filtrationStratum, markedLineSkeleton_prepWitness]
  · simp [Set.filtrationStratum, markedLineSkeleton_prepWitness]
  · simp [Set.filtrationStratum, markedLineSkeleton_prepWitness]

/-- Charts on the strata of the marked line: the open-subset charts on `ℝ¹ ∖ {0}`, the point chart
on `{0}`, the empty atlas in the other dimensions. -/
def markedLineAtlas_prepWitness (k : ℕ) :
    Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k))
        (Set.filtrationStratum markedLineSkeleton_prepWitness k),
      (letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum markedLineSkeleton_prepWitness k)) :=
  stratumAtlas (n := 1) _ k
    (fun h => by
      subst h
      rw [filtrationStratum_markedLineSkeleton_prepWitness, if_pos rfl]
      exact isOpen_univ.sdiff isClosed_singleton)
    (fun h h0 => by
      subst h0
      rw [filtrationStratum_markedLineSkeleton_prepWitness, if_neg h, if_pos rfl]
      exact Set.subsingleton_singleton)
    (fun h h0 => by rw [filtrationStratum_markedLineSkeleton_prepWitness, if_neg h, if_neg h0])

/-- Model: the line `ℝ¹` with a marked point, `X_0 = {0} ⊆ X_1 = ℝ¹`, as a `1`-dimensional
stratified space: the `0`-stratum is the point `{0}` and the `1`-stratum is `ℝ¹ ∖ {0}`, each with
its smooth structure (the stratified `1`-manifolds with marked points of Schommer-Pries §1.4).
Catalogue: qt-def-stratified-space-filtration-by-closed-submanifolds-of-dimens. -/
def markedLine_prepWitness : StratifiedSpace (EuclideanSpace ℝ (Fin 1)) 1 where
  skeleton := markedLineSkeleton_prepWitness
  isClosed_skeleton i := by
    unfold markedLineSkeleton_prepWitness
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_univ
  monotone_skeleton i j hij := by
    unfold markedLineSkeleton_prepWitness
    split_ifs with hi hj hj
    · exact le_rfl
    · exact Set.subset_univ _
    · omega
    · exact le_rfl
  skeleton_dim := by simp [markedLineSkeleton_prepWitness]
  chartedSpace k := (markedLineAtlas_prepWitness k).1
  isManifold k := (markedLineAtlas_prepWitness k).2

/-- The marked line has both strata nonempty: `0` lies in the `0`-stratum, `e₀` in the top one.
Catalogue: qt-def-stratified-space-filtration-by-closed-submanifolds-of-dimens. -/
theorem markedLine_prepWitness_strata_nonempty :
    (Set.filtrationStratum markedLine_prepWitness.skeleton 0).Nonempty ∧
      (Set.filtrationStratum markedLine_prepWitness.skeleton 1).Nonempty := by
  refine ⟨⟨0, ?_⟩, ⟨EuclideanSpace.single 0 1, ?_⟩⟩
  · show (0 : EuclideanSpace ℝ (Fin 1)) ∈
      Set.filtrationStratum markedLineSkeleton_prepWitness 0
    rw [filtrationStratum_markedLineSkeleton_prepWitness]
    simp
  · show _ ∈ Set.filtrationStratum markedLineSkeleton_prepWitness 1
    rw [filtrationStratum_markedLineSkeleton_prepWitness, if_pos rfl]
    refine ⟨trivial, fun h => ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (Set.mem_singleton_iff.1 h)
    simp at this

/-- The constructor of `Pseudomanifold` takes a stratified space together with exactly the three
Goresky–MacPherson conditions — no codimension-one stratum (`X_{n-1} = X_{n-2}`), a dense top
stratum, and the local cone condition — and keeps the stratified space it is given. Catches a
definition that drops or retypes one of the three conditions (e.g. the codimension-one one, which
alone excludes `ℝ` filtered by `{0} ⊆ ℝ`). Catalogue: qt-def-pseudomanifold. -/
theorem mk_toStratifiedSpace {X : Type*} [TopologicalSpace X] {n : ℕ}
    (S : StratifiedSpace X n)
    (hcod : ∀ k, k + 1 = n → Set.filtrationStratum S.skeleton k = ∅)
    (hdense : Dense (Set.filtrationStratum S.skeleton n)) (hcone : S.IsLocallyConeLike) :
    (Pseudomanifold.mk S hcod hdense hcone).toStratifiedSpace = S :=
  rfl

end Pseudomanifold.Sanity

namespace Pseudomanifold.Sanity

/-- The vertex `e₀` of the standard `2`-simplex lies in its `0`-skeleton: the `d`-skeleton allows
`d + 1` nonzero barycentric coordinates. Catches an off-by-one skeleton (at most `d` nonzero
coordinates), under which the `0`-skeleton is empty and the dimension bound of `p`-allowability
drops by one. Catalogue: qt-def-p-allowable-simplex-goresky-macpherson. -/
theorem stdSimplex_vertex_mem_skeleton_zero :
    (stdSimplex.vertex (0 : Fin 3) : stdSimplex ℝ (Fin 3)) ∈ stdSimplex.skeleton 2 0 :=
  ⟨{0}, by simp, fun v hv => show (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) v = 0 from
    Pi.single_eq_of_ne (Finset.notMem_singleton.1 hv) _⟩

/-- In dimension `2` there is a perversity with `p(2) = 0` (the zero perversity). Catches a
perversity normalised by `p(2) = 1` (or any nonzero value) instead of `p(2) = 0`.
Catalogue: qt-def-perversity-goresky-macpherson. -/
theorem exists_perversity_two_apply_two_eq_zero :
    ∃ p : Perversity 2, p ⟨2, le_rfl, le_rfl⟩ = 0 :=
  ⟨zeroPerversity 2, rfl⟩

/-- Instrument (A): membership of `0` in the `1`-stratum of `{0} ⊆ {0, 1}` is decidable. -/
instance : Decidable
    ((0 : Fin 2) ∈ Set.filtrationStratum (fun i => ({x | x.val ≤ i} : Set (Fin 2))) 1) := by
  unfold Set.filtrationStratum; infer_instance

/-- The `1`-stratum of the filtration `X_0 = {0} ⊆ X_1 = {0, 1}` of a two-point set is
`X_1 ∖ X_0 = {1}`, so it omits the point `0` of the lower piece. Catches a stratum that forgets to
remove `X_{k-1}` (the closed piece `X_k` in place of the stratum `X_k ∖ X_{k-1}`), which agrees with
the right one only when the lower piece is empty.
Catalogue: qt-def-stratified-space-filtration-by-closed-submanifolds-of-dimens. -/
theorem zero_notMem_filtrationStratum_one :
    (0 : Fin 2) ∉ Set.filtrationStratum (fun i => ({x | x.val ≤ i} : Set (Fin 2))) 1 := by
  decide

end Pseudomanifold.Sanity
