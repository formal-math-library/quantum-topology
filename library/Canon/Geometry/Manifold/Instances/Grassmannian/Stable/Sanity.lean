import Canon.Lemmas.Topology.RealInfinityStages
import Canon.Geometry.Manifold.Instances.Grassmannian.Stable
import Canon.AlgebraicTopology.CharacteristicClass.Universal
import Canon.Topology.SequentialColimit.Lemmas

noncomputable section

open Bundle Module Set Topology

namespace StableSanity

/-- `eᵢ ≠ 0` in `ℝ^∞`. -/
theorem unitVector_ne_zero (i : ℕ) : RealInfinity.unitVector i ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

/-- The point `{0}` of `G_0(ℝ^∞)`. -/
def zeroPlane : Grassmannian ℝ RealInfinity 0 :=
  ⟨⊥, by rw [rank_bot, Nat.cast_zero]⟩

/-- The line `ℝx` as a point of `G_1(ℝ^∞)`. -/
def line (x : RealInfinity) (hx : x ≠ 0) : Grassmannian ℝ RealInfinity 1 :=
  ⟨ℝ ∙ x, by rw [← Module.finrank_eq_rank, finrank_span_singleton hx]⟩

/-- Every point of `G_0(V)` is `{0}`. -/
theorem eq_bot_of_rank_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (X : Grassmannian ℝ V 0) :
    X.1 = ⊥ :=
  Submodule.rank_eq_zero.1 (X.2.trans Nat.cast_zero)

/-- A plane of rank `0` has one vector. -/
theorem fiber_zero_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (X : Grassmannian ℝ V 0)
    (x y : X.1) : x = y :=
  @Subsingleton.elim _ (rank_zero_iff.1 (X.2.trans Nat.cast_zero)) x y

/-- `G̃_0(V)` has one point. -/
theorem oriented_zero_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P Q : OrientedGrassmannian V 0) : P = Q := by
  induction P using Quot.ind with
  | mk a =>
    induction Q using Quot.ind with
    | mk b => exact congrArg _ (Subsingleton.elim a b)

/-- Coordinates of a sum in `ℝ^∞`. -/
theorem add_apply (x y : RealInfinity) (i : ℕ) : (x + y) i = x i + y i :=
  Finsupp.add_apply x y i

/-- Coordinates of a scalar multiple in `ℝ^∞`. -/
theorem smul_apply (c : ℝ) (x : RealInfinity) (i : ℕ) : (c • x) i = c * x i :=
  Finsupp.smul_apply c x i

/-- Coordinates of `eᵢ`. -/
theorem unitVector_apply (i j : ℕ) : RealInfinity.unitVector i j = if i = j then 1 else 0 :=
  Finsupp.single_apply

/-- `j(x)` has first coordinate `0`. -/
theorem shift_apply_zero (x : RealInfinity) : RealInfinity.shiftUp x 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Nat.succ) x 0 fun ⟨k, hk⟩ => Nat.succ_ne_zero k hk

/-- `j(x)_{m+1} = x_m`. -/
theorem shift_apply_succ (x : RealInfinity) (m : ℕ) : RealInfinity.shiftUp x (m + 1) = x m :=
  Finsupp.mapDomain_apply Nat.succ_injective x m

/-- A total space over a one-point base with one-point fibres has one point. -/
theorem totalSpace_eq {B F : Type*} {E : B → Type*} (hB : ∀ a b : B, a = b)
    (hE : ∀ b (x y : E b), x = y) (p q : TotalSpace F E) : p = q := by
  obtain ⟨b, x⟩ := p
  obtain ⟨b', y⟩ := q
  obtain rfl := hB b b'
  rw [hE b x y]

/-- Adding a point to a one-point type gives two points. -/
theorem card_option_eq_two {α : Type*} (h : ∀ a b : α, a = b) (a : α) :
    Nat.card (Option α) = 2 := by
  have : Unique α := ⟨⟨a⟩, fun b => h b a⟩
  rw [Nat.card_congr (Equiv.optionCongr (Equiv.ofUnique α Unit))]
  simp [Nat.card_eq_fintype_card]

/-- `i(ℓ) ⊂ ℝ^{n+1}` iff `ℓ ⊂ ℝⁿ`, the invariant separating points of `G∞`. -/
theorem stabilize_subset_stage_iff {n : ℕ} (ℓ : Grassmannian ℝ RealInfinity n) :
    ((Grassmannian.stabilize ℓ).1 : Set RealInfinity) ⊆ RealInfinity.stage (n + 1) ↔
      (ℓ.1 : Set RealInfinity) ⊆ RealInfinity.stage n := by
  constructor
  · intro h x hx
    show ∀ i, n ≤ i → x i = 0
    intro m hm
    have h1 := h (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)) (m + 1) (by omega)
    rw [shift_apply_succ] at h1
    exact h1
  · intro h y hy
    show ∀ i, n + 1 ≤ i → y i = 0
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hb
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [add_apply, smul_apply, unitVector_apply, if_neg (by omega), mul_zero, zero_add,
      shift_apply_succ]
    exact h hx m' (by omega)

/-- Finitely many vectors of `ℝ^∞` lie in one stage. -/
theorem exists_forall_mem_stage {ι : Type*} [Fintype ι] (v : ι → RealInfinity) :
    ∃ m, ∀ i, v i ∈ RealInfinity.stage m := by
  classical
  refine ⟨(Finset.univ.biUnion fun i => (v i : ℕ →₀ ℝ).support).sup id + 1, fun i j hj => ?_⟩
  by_contra h
  have hle := Finset.le_sup (f := id)
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.2 h⟩ :
      j ∈ Finset.univ.biUnion fun i => (v i : ℕ →₀ ℝ).support)
  rw [id_eq] at hle
  omega

/-- Every point of `BO(n)` is spanned by a frame. -/
theorem exists_span_eq {n : ℕ} (ℓ : BO n) : ∃ v, StiefelManifold.span v = ℓ := by
  have := FiniteDimensional.of_rank_eq_nat ℓ.2
  let b := Module.finBasisOfFinrankEq ℝ ℓ.1 (finrank_eq_of_rank_eq ℓ.2)
  refine ⟨⟨fun i => (b i : RealInfinity),
    b.linearIndependent.map' ℓ.1.subtype (Submodule.ker_subtype _)⟩, Subtype.ext ?_⟩
  show Submodule.span ℝ (Set.range (⇑ℓ.1.subtype ∘ ⇑b)) = ℓ.1
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- A frame supported below `m` is joined to the frame of the coordinate vectors from `m`
on by straight segments. -/
theorem joined_span_unitVector {n m : ℕ} (v : StiefelManifold ℝ RealInfinity n)
    (hv : ∀ i, v.1 i ∈ RealInfinity.stage m) :
    Joined (StiefelManifold.span v : BO n) (StiefelManifold.span
      ⟨fun i : Fin n => RealInfinity.unitVector (m + i),
        (Finsupp.linearIndependent_single_one ℝ ℕ).comp (fun i : Fin n => m + i)
          fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩) := by
  let γ : ℝ → Fin n → RealInfinity := fun t i =>
    (1 - t) • v.1 i + t • RealInfinity.unitVector (m + i)
  have hγ : ∀ t i k, γ t i k = (1 - t) * v.1 i k + t * RealInfinity.unitVector (m + i) k :=
    fun t i k => by simp only [γ, add_apply, StableSanity.smul_apply]
  have hli : ∀ t, LinearIndependent ℝ (γ t) := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa [γ] using v.2
    refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    let ev : RealInfinity →ₗ[ℝ] ℝ := (Finsupp.lapply (m + j) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
    have h : ev (∑ i, g i • γ t i) = ∑ i, g i * γ t i (m + j) :=
      (map_sum ev (fun i => g i • γ t i) _).trans
        (Finset.sum_congr rfl fun i _ => StableSanity.smul_apply _ _ _)
    rw [hg, map_zero, Finset.sum_eq_single j] at h
    · rw [hγ, hv j _ (Nat.le_add_right _ _), unitVector_apply, if_pos rfl, mul_zero, zero_add,
        mul_one] at h
      exact (mul_eq_zero.1 h.symm).resolve_right ht
    · intro i _ hij
      rw [hγ, hv i _ (Nat.le_add_right _ _), unitVector_apply,
        if_neg (fun e => hij (Fin.ext (Nat.add_left_cancel e))), mul_zero, mul_zero, add_zero,
        mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hmem : ∀ t i, γ t i ∈ RealInfinity.stage (m + n) := fun t i k hk => by
    rw [hγ, hv i k (by omega), unitVector_apply, if_neg (by omega), mul_zero, mul_zero, add_zero]
  have hincl : @Continuous _ _ (RealInfinity.stageTopology (m + n)) _
      ((↑) : RealInfinity.stage (m + n) → RealInfinity) :=
    RealInfinity.continuous_stage_val (m + n)
  have hc : Continuous γ := continuous_pi fun i => by
    let _ := RealInfinity.stageTopology (m + n)
    refine hincl.comp (f := fun t => (⟨γ t i, hmem t i⟩ : RealInfinity.stage (m + n)))
      (continuous_induced_rng.2 (continuous_pi fun k => ?_))
    show Continuous fun t => γ t i k
    simp only [hγ]
    fun_prop
  have hf : Continuous fun t : unitInterval => (⟨γ t, hli t⟩ : StiefelManifold ℝ RealInfinity n) :=
    Continuous.subtype_mk (hc.comp continuous_subtype_val) _
  refine ⟨⟨⟨fun t => StiefelManifold.span ⟨γ t, hli t⟩,
    (continuous_coinduced_rng (f := StiefelManifold.span)).comp hf⟩, ?_, ?_⟩⟩
  · exact congrArg StiefelManifold.span (Subtype.ext (funext fun i => by simp [γ]))
  · exact congrArg StiefelManifold.span (Subtype.ext (funext fun i => by simp [γ]))

/-- A coordinate is a continuous function on `ℝ^∞`. -/
theorem continuous_coord (i : ℕ) : Continuous fun x : RealInfinity => x i :=
  continuous_def.2 fun U hU => (RealInfinity.isOpen_iff_stageTopology _).2 fun k =>
    (@continuous_def _ _ (RealInfinity.stageTopology k) _ _).1
      (@Continuous.comp _ _ _ (RealInfinity.stageTopology k) _ _ _ _ (_root_.continuous_apply i)
        (continuous_induced_dom (f := fun x : RealInfinity.stage k => ⇑(x : RealInfinity)))) U hU

/-- The coordinates of a tuple extended by zeros. -/
theorem incl_apply (k : ℕ) (x : Fin k → ℝ) (i : ℕ) :
    RealInfty.incl k x i = if h : i < k then x ⟨i, h⟩ else 0 := by
  split_ifs with h
  · exact Finsupp.extendByZero_apply k x ⟨i, h⟩
  · exact Finsupp.extendByZero_apply_of_le k x (not_lt.1 h)

theorem incl_injective (k : ℕ) : Function.Injective (RealInfty.incl k) := fun x y h =>
  funext fun i => by simpa [incl_apply] using congrArg (fun z : RealInfty => z i) h

/-- `ℝ^∞` is the direct limit of the `ℝᵏ`. -/
theorem isSeqUnion_incl : IsSeqUnion (fun k => Fin k → ℝ) fun k => ⇑(RealInfty.incl k) where
  injective := incl_injective
  exists_comp k := by
    refine ⟨fun x => Fin.snoc (α := fun _ => ℝ) x 0, ?_, funext fun x => Finsupp.ext fun i => ?_⟩
    · exact Continuous.finSnoc (A := fun _ : Fin (k + 1) => ℝ) continuous_id continuous_const
    · show RealInfty.incl (k + 1) _ i = RealInfty.incl k x i
      rw [incl_apply, incl_apply]
      by_cases h : i < k
      · rw [dif_pos h, dif_pos (by omega)]
        exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ ⟨i, h⟩
      · rw [dif_neg h]
        split_ifs with h'
        · obtain rfl : i = k := by omega
          exact Fin.snoc_last (α := fun _ => ℝ) _ _
        · rfl
  exists_eq x := by
    refine ⟨(x : ℕ →₀ ℝ).support.sup id + 1, fun i => x i, Finsupp.ext fun i => ?_⟩
    show RealInfty.incl _ _ i = x i
    rw [incl_apply]
    split_ifs with h
    · rfl
    · by_contra h0
      have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 (Ne.symm h0))
      rw [id_eq] at this
      omega
  isOpen_iff U := isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- The frames in `ℝ^∞` form an open set. -/
theorem isOpen_linearIndependent (n : ℕ) :
    IsOpen {v : Fin n → RealInfinity | LinearIndependent ℝ v} := by
  refine ((IsSeqUnion.pi fun _ : Fin n => isSeqUnion_incl).isOpen_iff _).2 fun k => ?_
  have h : IsOpen {v : Fin n → Fin k → ℝ | LinearIndependent ℝ v} :=
    isOpen_setOfPred_linearIndependent
  refine (congrArg IsOpen (Set.ext fun v => ?_)).mpr h
  exact (LinearMap.linearIndependent_iff (RealInfty.incl k)
    (LinearMap.ker_eq_bot.2 (incl_injective k)) (v := v))

/-- A frame in the span of another one spans the same plane. -/
theorem span_eq_of_forall_mem {n : ℕ} {v w : StiefelManifold ℝ RealInfinity n}
    (h : ∀ i, v.1 i ∈ Submodule.span ℝ (range w.1)) :
    StiefelManifold.span v = StiefelManifold.span w := by
  have := FiniteDimensional.span_of_finite ℝ (finite_range w.1)
  have h' : Submodule.span ℝ (range v.1) = Submodule.span ℝ (range w.1) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact h i
    · rw [finrank_span_eq_card v.2, finrank_span_eq_card w.2]
  exact Subtype.ext h'

/-- Nearby planes have nearby frames. -/
theorem isOpenMap_span (n : ℕ) :
    IsOpenMap (StiefelManifold.span : StiefelManifold ℝ RealInfinity n → BO n) := by
  intro U hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  refine isOpen_coinduced.2 (isOpen_iff_forall_mem_open.2 ?_)
  rintro w ⟨v, hv, hvw⟩
  have hmem : ∀ j, ∃ c : Fin n → ℝ, ∑ i, c i • w.1 i = v.1 j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((SetLike.ext_iff.1 (congrArg Subtype.val hvw) _).1
        (Submodule.subset_span (mem_range_self j)))
  choose c hc using hmem
  let φ : (Fin n → RealInfinity) → Fin n → RealInfinity := fun w j => ∑ i, c j i • w i
  have hφ : Continuous φ := continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    (continuous_apply i).const_smul (c j i)
  refine ⟨{w | φ w.1 ∈ O ∩ {v | LinearIndependent ℝ v}}, fun w' hw' => ?_,
    (hO.inter (isOpen_linearIndependent n)).preimage (hφ.comp continuous_subtype_val), ?_⟩
  · have h : ∀ j, φ w'.1 j ∈ Submodule.span ℝ (range w'.1) := fun j => Submodule.sum_mem _
      fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    exact ⟨⟨φ w'.1, hw'.2⟩, hw'.1, span_eq_of_forall_mem h⟩
  · have hw : φ w.1 = v.1 := funext hc
    exact ⟨hw ▸ hv, hw ▸ v.2⟩

end StableSanity

open StableSanity

namespace OrientedGrassmannian

/-- Each fibre of the tautological oriented bundle `γ̃ⁿ(V)` is an `n`-dimensional real vector space.
Catalogue: ht-con-the-universal-oriented-bundle-n-r-over-g-n-r. -/
theorem finrank_tautological (V : Type*) [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (P : OrientedGrassmannian V n) : finrank ℝ (Tautological V n P) = n :=
  finrank_eq_of_rank_eq (OrientedGrassmannian.proj P).2

/-- Each fibre of `γ̃^k_p` over `G̃_k(ℝ^{k+p})` is `k`-dimensional.
Catalogue: ht-con-tautological-oriented-k-plane-bundle-over-a-finite-oriented. -/
theorem finrank_universalBundle (k p : ℕ) :
    ∀ P, finrank ℝ (UniversalBundle k p P) = k :=
  fun P => finrank_eq_of_rank_eq (OrientedGrassmannian.proj P).2

/-- The total space of `γ̃^0_p` is a single point: `G̃_0(ℝ^p)` is a point with fibre `{0}`.
Catalogue: ht-con-tautological-oriented-k-plane-bundle-over-a-finite-oriented. -/
theorem totalSpace_universalBundle_zero_eq (p : ℕ) :
    ∀ x y : TotalSpace (EuclideanSpace ℝ (Fin 0)) (UniversalBundle 0 p), x = y :=
  totalSpace_eq oriented_zero_eq fun P x y => fiber_zero_eq (OrientedGrassmannian.proj P) x y

end OrientedGrassmannian

/-- `BO(0) = G_0(ℝ^∞)` is a single point.
Catalogue: ht-not-classifying-space-universal-bundle. -/
theorem BO.natCard_zero : Nat.card (BO 0) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => Subtype.ext ((eq_bot_of_rank_zero a).trans (eq_bot_of_rank_zero b).symm)⟩,
      ⟨zeroPlane⟩⟩

/-- The fibre of the universal bundle `E_n → G_n` over a plane is `n`-dimensional.
Catalogue: ht-not-classifying-space-universal-bundle. -/
theorem BO.finrank_universalBundle (n : ℕ) :
    ∀ ℓ : BO n, finrank ℝ (BO.universalBundle n ℓ) = n :=
  fun ℓ => finrank_eq_of_rank_eq ℓ.2

/-- `BO(1) = ℝP^∞` is infinite: the coordinate axes are different lines. -/
theorem BO.infinite_one : Infinite (BO 1) :=
  Infinite.of_injective (fun i => line (RealInfinity.unitVector i) (unitVector_ne_zero i))
    fun i j h => by
      have hi : RealInfinity.unitVector i ∈ ℝ ∙ RealInfinity.unitVector j :=
        SetLike.ext_iff.1 (congrArg Subtype.val h) _ |>.1 (Submodule.mem_span_singleton_self _)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hi
      by_contra hne
      have := congrArg (fun x : RealInfinity => x i) hc
      simp only [StableSanity.smul_apply, unitVector_apply, if_neg (Ne.symm hne), mul_zero,
        if_true] at this
      exact zero_ne_one this

/-- The first `n` coordinate vectors span an `n`-plane: no `BO(n)` is empty. -/
theorem BO.nonempty (n : ℕ) : Nonempty (BO n) :=
  ⟨StiefelManifold.span ⟨fun i : Fin n => RealInfinity.unitVector i,
    (Finsupp.linearIndependent_single_one ℝ ℕ).comp Fin.val Fin.val_injective⟩⟩

/-- Every finite-dimensional stage contributes: a plane of `ℝ^∞` that avoids the first `m`
coordinates exists in every `BO(n)`. -/
theorem BO.exists_forall_apply_eq_zero (n m : ℕ) :
    ∃ ℓ : BO n, ∀ x ∈ ℓ.1, ∀ i < m, x i = 0 := by
  refine ⟨StiefelManifold.span ⟨fun i : Fin n => RealInfinity.unitVector (m + i),
    (Finsupp.linearIndependent_single_one ℝ ℕ).comp (fun i : Fin n => m + i)
      fun a b h => Fin.ext (Nat.add_left_cancel h)⟩, fun x hx i hi => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; rw [unitVector_apply, if_neg (by omega)]
  | zero => rfl
  | add y z _ _ hy hz => rw [add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [StableSanity.smul_apply, hy, mul_zero]

/-- `BO(1)` has the topology of the frames of `ℝ^∞`: lines follow their spanning vector
continuously. -/
theorem BO.continuous_span (n : ℕ) :
    Continuous (StiefelManifold.span : StiefelManifold ℝ RealInfinity n → BO n) :=
  continuous_coinduced_rng

/-- Every plane of `ℝ^∞` lies in some `ℝᵐ`: `BO(n)` is the union of the `Gₙ(ℝᵐ)`. -/
theorem BO.exists_subset_stage (n : ℕ) (ℓ : BO n) :
    ∃ m, (ℓ.1 : Set RealInfinity) ⊆ RealInfinity.stage m := by
  obtain ⟨v, rfl⟩ := exists_span_eq ℓ
  obtain ⟨m, hm⟩ := exists_forall_mem_stage v.1
  refine ⟨m, fun x hx k hk => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hm j k hk
  | zero => rfl
  | add y z _ _ hy hz => rw [add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [StableSanity.smul_apply, hy, mul_zero]

/-- `BO(n)` is path connected. -/
theorem BO.pathConnectedSpace (n : ℕ) : PathConnectedSpace (BO n) := by
  refine ⟨BO.nonempty n, fun a b => ?_⟩
  obtain ⟨v, rfl⟩ := exists_span_eq a
  obtain ⟨w, rfl⟩ := exists_span_eq b
  obtain ⟨m, hm⟩ := exists_forall_mem_stage (Sum.elim v.1 w.1)
  exact (joined_span_unitVector v fun i => hm (Sum.inl i)).trans
    (joined_span_unitVector w fun i => hm (Sum.inr i)).symm

/-- A set of planes is open in `BO(n)` iff the frames in `ℝ^∞` spanning its planes form an open
set. -/
theorem BO.isOpen_iff_preimage_span (n : ℕ) (U : Set (BO n)) :
    IsOpen U ↔ IsOpen (StiefelManifold.span ⁻¹' U : Set (StiefelManifold ℝ RealInfinity n)) :=
  isOpen_coinduced

/-- `BO(1)` is not indiscrete: the lines on which the first coordinate is not identically zero
form a proper non-empty open set. -/
theorem BO.exists_isOpen_ne_univ :
    ∃ U : Set (BO 1), IsOpen U ∧ U.Nonempty ∧ U ≠ Set.univ := by
  refine ⟨{ℓ | ∃ x ∈ ℓ.1, x 0 ≠ 0}, ?_, ?_, ?_⟩
  · rw [BO.isOpen_iff_preimage_span]
    have hpre : (StiefelManifold.span ⁻¹' {ℓ : BO 1 | ∃ x ∈ ℓ.1, x 0 ≠ 0} :
        Set (StiefelManifold ℝ RealInfinity 1)) = {v | v.1 0 0 ≠ 0} := by
      ext v
      refine ⟨fun ⟨x, hx, hx0⟩ h => hx0 ?_, fun h =>
        ⟨v.1 0, Submodule.subset_span ⟨0, rfl⟩, h⟩⟩
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; rwa [Subsingleton.elim j 0]
      | zero => rfl
      | add y z _ _ hy hz =>
        by_contra hne
        exact hne (by rw [add_apply]; simp_all)
      | smul c y _ hy =>
        by_contra hne
        exact hne (by rw [StableSanity.smul_apply]; simp_all)
    rw [hpre]
    exact isOpen_compl_singleton.preimage ((continuous_coord 0).comp
      ((_root_.continuous_apply (0 : Fin 1)).comp continuous_subtype_val))
  · exact ⟨line _ (unitVector_ne_zero 0), RealInfinity.unitVector 0,
      Submodule.mem_span_singleton_self _, by rw [unitVector_apply, if_pos rfl]; exact one_ne_zero⟩
  · intro h
    obtain ⟨x, hx, hx0⟩ := (Set.ext_iff.1 h (line _ (unitVector_ne_zero 1))).2 trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [StableSanity.smul_apply, unitVector_apply, if_neg one_ne_zero, mul_zero] at hx0
    exact hx0 rfl

/-- `BO(n)` is a Hausdorff space. -/
theorem BO.t2Space (n : ℕ) : T2Space (BO n) := by
  have hq : IsOpenQuotientMap
      (StiefelManifold.span : StiefelManifold ℝ RealInfinity n → BO n) :=
    ⟨exists_span_eq, continuous_coinduced_rng, isOpenMap_span n⟩
  refine (t2Space_iff_of_isOpenQuotientMap hq).2 (isOpen_compl_iff.1 ?_)
  have h : {q : StiefelManifold ℝ RealInfinity n × StiefelManifold ℝ RealInfinity n |
      (StiefelManifold.span q.1 : BO n) = StiefelManifold.span q.2}ᶜ =
      ⋃ i, {q | LinearIndependent ℝ (Fin.cons (q.1.1 i) q.2.1 : Fin (n + 1) → RealInfinity)} := by
    ext q
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, linearIndependent_finCons, q.2.2,
      true_and]
    rw [← not_forall_not, not_iff_not]
    simp only [not_not]
    exact ⟨fun h i => (SetLike.ext_iff.1 (congrArg Subtype.val h) _).1
      (Submodule.subset_span (mem_range_self i)), span_eq_of_forall_mem⟩
  rw [h]
  refine isOpen_iUnion fun i => (isOpen_linearIndependent (n + 1)).preimage ?_
  exact Continuous.finCons (A := fun _ : Fin (n + 1) => RealInfinity)
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    (continuous_subtype_val.comp continuous_snd)

/-- The inclusion `G_n(ℝᵏ) → BO(n)`. -/
def BO.incl (n k : ℕ) (X : Grassmannian ℝ (Fin k → ℝ) n) : BO n :=
  ⟨X.1.map (RealInfty.incl k), (rank_map_eq (incl_injective k) X.1).trans X.2⟩

/-- **The direct limit**: a set of planes is open in `BO(n)` iff its trace on each `G_n(ℝᵏ)` is
open. -/
theorem BO.isOpen_iff_forall_incl (n : ℕ) (U : Set (BO n)) :
    IsOpen U ↔ ∀ k, IsOpen (BO.incl n k ⁻¹' U) := by
  let F (k : ℕ) (v : StiefelManifold ℝ (Fin k → ℝ) n) : StiefelManifold ℝ RealInfinity n :=
    ⟨RealInfty.incl k ∘ v.1, v.2.map' _ (LinearMap.ker_eq_bot.2 (incl_injective k))⟩
  have hF : ∀ k v, BO.incl n k v.span = (F k v).span := fun k v => Subtype.ext (by
    simp only [BO.incl, StiefelManifold.span, F, Submodule.map_span, range_comp])
  have hpre : ∀ k, (StiefelManifold.span ⁻¹' (BO.incl n k ⁻¹' U) : Set _) =
      F k ⁻¹' (StiefelManifold.span ⁻¹' U) := fun k => by
    ext v
    simp only [mem_preimage, hF]
  have hu := IsSeqUnion.pi fun _ : Fin n => isSeqUnion_incl
  refine ⟨fun hU k => isOpen_coinduced.2 ?_, fun hU => isOpen_coinduced.2 ?_⟩
  · rw [hpre]
    refine (isOpen_coinduced.1 hU).preimage (Continuous.subtype_mk ?_ _)
    exact (hu.continuous k).comp continuous_subtype_val
  · refine isOpen_induced_iff.2 ⟨{v | ∃ h : LinearIndependent ℝ v,
      (StiefelManifold.span ⟨v, h⟩ : BO n) ∈ U}, (hu.isOpen_iff _).2 fun k => ?_, ?_⟩
    · have h := (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin k → ℝ)
        (ι := Fin n)).isOpenMap_subtype_val _ (isOpen_coinduced.1 (hU k))
      rw [hpre] at h
      convert h using 1
      ext v
      constructor
      · rintro ⟨hv, hvU⟩
        exact ⟨⟨v, LinearIndependent.of_comp (RealInfty.incl k) hv⟩, hvU, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(F k v).2, hv⟩
    · ext v
      exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨v.2, hv⟩⟩

/-- For nonzero numbers `cₖ` the lines of the vectors `e₀ + cₖ eₖ₊₁` form a closed set of `BO(1)`,
however fast the numbers tend to zero. -/
theorem BO.isClosed_lines {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) : IsClosed {ℓ : BO 1 | ∃ k : ℕ,
    ℓ.1 = ℝ ∙ (RealInfinity.unitVector 0 + c k • RealInfinity.unitVector (k + 1))} := by
  have := BO.t2Space 1
  let A (k : ℕ) : Submodule ℝ RealInfinity :=
    ℝ ∙ (RealInfinity.unitVector 0 + c k • RealInfinity.unitVector (k + 1))
  refine isOpen_compl_iff.1 ((BO.isOpen_iff_forall_incl 1 _).2 fun m => ?_)
  have hfin : {ℓ : BO 1 | ∃ k < m, ℓ.1 = A k}.Finite := by
    refine ((finite_lt_nat m).biUnion fun k _ => Set.Subsingleton.finite
      (s := {ℓ : BO 1 | ℓ.1 = A k}) fun a ha b hb => Subtype.ext (ha.trans hb.symm)).subset ?_
    rintro ℓ ⟨k, hk, h⟩
    exact mem_biUnion (x := k) hk h
  convert (BO.isOpen_iff_forall_incl 1 _).1 hfin.isClosed.isOpen_compl m using 1
  ext X
  refine not_congr ⟨fun ⟨k, hk⟩ => ⟨k, ?_, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  obtain ⟨x, -, hx⟩ := (SetLike.ext_iff.1 hk _).2 (Submodule.mem_span_singleton_self _)
  by_contra hk
  have h1 := congrArg (fun z : RealInfinity => z (k + 1)) hx
  simp only [incl_apply, add_apply, StableSanity.smul_apply, unitVector_apply, if_true, mul_one,
    if_neg (Nat.succ_ne_zero k).symm, zero_add, dif_neg (fun h : k + 1 < m => hk (by omega))] at h1
  exact hc k h1.symm

/-- `BO(1)` is not first countable: its topology comes neither from the norm nor from the
coordinates of `ℝ^∞`. -/
theorem BO.not_firstCountableTopology : ¬ FirstCountableTopology (BO 1) := by
  intro _
  let x (k : ℕ) (t : ℝ) : RealInfinity :=
    RealInfinity.unitVector 0 + t • RealInfinity.unitVector (k + 1)
  have hx : ∀ k t, x k t 0 = 1 := fun k t => by
    simp [x, add_apply, StableSanity.smul_apply, unitVector_apply]
  have hx0 : ∀ k t, x k t ≠ 0 := fun k t h => one_ne_zero ((hx k t).symm.trans (h ▸ rfl))
  let L (k : ℕ) (t : ℝ) : BO 1 := StiefelManifold.span
    ⟨fun _ => x k t, LinearIndependent.of_subsingleton 0 (hx0 k t)⟩
  have hL : ∀ k, Continuous (L k) := fun k => (BO.continuous_span 1).comp
    ((continuous_pi fun _ => continuous_const.add (continuous_id.smul continuous_const)).subtype_mk
      _)
  have hLx : ∀ k t, (L k t).1 = ℝ ∙ x k t := fun k t => congrArg (Submodule.span ℝ) range_const
  obtain ⟨U, hU⟩ := (𝓝 (L 0 0)).exists_antitone_basis
  have ht : ∀ k, ∃ t ≠ 0, L k t ∈ U k := fun k => by
    have h0 : L k 0 = L 0 0 := Subtype.ext (by simp [hLx, x])
    have h : ∀ᶠ t in 𝓝[≠] 0, L k t ∈ U k :=
      ((hL k).tendsto 0).mono_left nhdsWithin_le_nhds (h0 ▸ hU.1.mem_of_mem trivial)
    exact (eventually_mem_nhdsWithin.and h).exists
  choose t ht0 htU using ht
  obtain ⟨k, hk⟩ := (BO.isClosed_lines ht0).mem_of_tendsto (hU.tendsto htU)
    (.of_forall fun k => ⟨k, hLx k (t k)⟩)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hLx 0 0).symm.trans hk ▸
    Submodule.mem_span_singleton_self (x k (t k)))
  refine ht0 k ?_
  have h1 := congrArg (fun z : RealInfinity => z (k + 1)) ha
  simpa [x, add_apply, StableSanity.smul_apply, unitVector_apply, eq_comm] using h1

/-- `BO(1)` is the infinite real projective space. -/
theorem BO.nonempty_homeomorph_projectivization :
    Nonempty (BO 1 ≃ₜ Quotient (projectivizationSetoid ℝ RealInfinity)) := by
  let h : {v : RealInfinity // v ≠ 0} ≃ₜ StiefelManifold ℝ RealInfinity 1 :=
    { toFun v := ⟨fun _ => v.1, LinearIndependent.of_subsingleton 0 v.2⟩
      invFun v := ⟨v.1 0, v.2.ne_zero 0⟩
      left_inv v := rfl
      right_inv v := Subtype.ext (funext fun i => congrArg v.1 (Subsingleton.elim 0 i))
      continuous_toFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ }
  have hr : ∀ v w : {v : RealInfinity // v ≠ 0}, (h v).span = (h w).span ↔
      (projectivizationSetoid ℝ RealInfinity).r v w := fun v w => by
    rw [Subtype.ext_iff]
    show Submodule.span ℝ (range fun _ : Fin 1 => v.1) =
      Submodule.span ℝ (range fun _ : Fin 1 => w.1) ↔ v.1 ∈ MulAction.orbit ℝˣ w.1
    rw [range_const, range_const, eq_comm, Submodule.span_singleton_eq_span_singleton]
    rfl
  let f : Quotient (projectivizationSetoid ℝ RealInfinity) → BO 1 :=
    Quotient.lift (fun v => (h v).span) fun v w hvw => (hr v w).2 hvw
  have hf : f.Bijective := by
    refine ⟨fun a b => ?_, fun ℓ => ?_⟩
    · induction a using Quotient.ind
      induction b using Quotient.ind
      exact fun hab => Quotient.sound ((hr _ _).1 hab)
    · obtain ⟨v, rfl⟩ := exists_span_eq ℓ
      exact ⟨Quotient.mk _ (h.symm v), congrArg StiefelManifold.span (h.apply_symm_apply v)⟩
  refine ⟨((Equiv.ofBijective f hf).toHomeomorph fun s => ?_).symm⟩
  exact (isOpen_coinduced.trans (h.isOpen_preimage (s := StiefelManifold.span ⁻¹' s))).trans
    isOpen_coinduced.symm

namespace Grassmannian

/-- `i(ℝe₀) = ℝe₀ ⊕ ℝe₁`: the new axis is `e₀` and the old coordinates move up by one.
Catalogue: ht-con-stabilization-inclusion-g-g. -/
theorem stabilize_line_unitVector_zero :
    (stabilize (line (RealInfinity.unitVector 0) (unitVector_ne_zero 0))).1 =
      (ℝ ∙ RealInfinity.unitVector 0) ⊔ (ℝ ∙ RealInfinity.unitVector 1) := by
  have h : RealInfinity.shiftUp (RealInfinity.unitVector 0) = RealInfinity.unitVector 1 :=
    Finsupp.mapDomain_single (f := Nat.succ) (a := 0) (b := (1 : ℝ))
  show (ℝ ∙ RealInfinity.unitVector 0) ⊔
    (ℝ ∙ RealInfinity.unitVector 0).map RealInfinity.shiftUp = _
  rw [Submodule.map_span, Set.image_singleton, h]

/-- The stabilization `i : Gₙ(ℝ^∞) → Gₙ₊₁(ℝ^∞)` is injective.
Catalogue: ht-con-stabilization-inclusion-g-g. -/
theorem stabilize_injective (n : ℕ) : Function.Injective (stabilize (n := n)) := by
  have key : ∀ ℓ : Grassmannian ℝ RealInfinity n,
      (stabilize ℓ).1.comap RealInfinity.shiftUp = ℓ.1 := by
    intro ℓ
    ext x
    rw [Submodule.mem_comap]
    show RealInfinity.shiftUp x ∈ (ℝ ∙ RealInfinity.unitVector 0) ⊔ ℓ.1.map RealInfinity.shiftUp ↔
      x ∈ ℓ.1
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
      have h : (c • RealInfinity.unitVector 0 + RealInfinity.shiftUp y) 0 =
          RealInfinity.shiftUp x 0 := congrArg (fun z : RealInfinity => z 0) hab
      rw [add_apply, smul_apply, unitVector_apply, if_pos rfl, mul_one, shift_apply_zero,
        shift_apply_zero, add_zero] at h
      have hc : c = 0 := h
      subst hc
      rw [zero_smul, zero_add] at hab
      have hyx : y = x := Finsupp.mapDomain_injective Nat.succ_injective hab
      exact hyx ▸ hy
    · intro hx
      exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
  intro ℓ ℓ' h
  exact Subtype.ext ((key ℓ).symm.trans
    ((congrArg (fun m => m.1.comap RealInfinity.shiftUp) h).trans (key ℓ')))

/-- Every `i(ℓ)` contains the first coordinate axis `e₀` (the Schubert symbol of `i(ℓ)` starts
with `1`).
Catalogue: ht-con-stabilization-inclusion-g-g. -/
theorem unitVector_zero_mem_stabilize {n : ℕ} (ℓ : Grassmannian ℝ RealInfinity n) :
    RealInfinity.unitVector 0 ∈ (stabilize ℓ).1 :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

end Grassmannian

namespace StableGrassmannian

/-- In `G∞` the point `{0} ∈ G₀` is identified with the line `ℝe₀ ∈ G₁`: `G∞` is not the
disjoint union of the `Gₙ`.
Catalogue: ht-con-infinite-grassmannian. -/
theorem mk_zeroPlane_eq_mk_line :
    (Quot.mk _ ⟨0, zeroPlane⟩ : StableGrassmannian) =
      Quot.mk _ ⟨1, line (RealInfinity.unitVector 0) (unitVector_ne_zero 0)⟩ :=
  Quot.sound ⟨0, zeroPlane, rfl, congrArg (Sigma.mk 1) (Subtype.ext (by
    show ℝ ∙ RealInfinity.unitVector 0 =
      (ℝ ∙ RealInfinity.unitVector 0) ⊔ (⊥ : Submodule ℝ RealInfinity).map RealInfinity.shiftUp
    rw [Submodule.map_bot, sup_bot_eq]))⟩

/-- In `G∞` the lines `ℝe₀` and `ℝe₁` of `G₁` remain distinct: `G∞` is not collapsed.
Catalogue: ht-con-infinite-grassmannian. -/
theorem mk_line_zero_ne_mk_line_one :
    (Quot.mk _ ⟨1, line (RealInfinity.unitVector 0) (unitVector_ne_zero 0)⟩ : StableGrassmannian) ≠
      Quot.mk _ ⟨1, line (RealInfinity.unitVector 1) (unitVector_ne_zero 1)⟩ := by
  intro h
  have hf := congrArg (Quot.lift (r := Grassmannian.StabilizationRel)
    (fun a : Σ n, Grassmannian ℝ RealInfinity n =>
      ((a.2.1 : Set RealInfinity) ⊆ RealInfinity.stage a.1))
    (by rintro _ _ ⟨n, ℓ, rfl, rfl⟩; exact propext (stabilize_subset_stage_iff ℓ).symm)) h
  have h0 : ((line (RealInfinity.unitVector 0) (unitVector_ne_zero 0)).1 : Set RealInfinity) ⊆
      RealInfinity.stage 1 := by
    intro x hx
    have hx' : x ∈ ℝ ∙ RealInfinity.unitVector 0 := hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    show ∀ i, 1 ≤ i → (c • RealInfinity.unitVector 0) i = 0
    intro i hi
    rw [smul_apply, unitVector_apply, if_neg (by omega), mul_zero]
  have h1 : ((line (RealInfinity.unitVector 1) (unitVector_ne_zero 1)).1 : Set RealInfinity) ⊆
      RealInfinity.stage 1 := cast hf h0
  have h2 : RealInfinity.unitVector 1 1 = 0 :=
    h1 (Submodule.mem_span_singleton_self (RealInfinity.unitVector 1)) 1 le_rfl
  rw [unitVector_apply, if_pos rfl] at h2
  exact one_ne_zero h2

end StableGrassmannian

end
