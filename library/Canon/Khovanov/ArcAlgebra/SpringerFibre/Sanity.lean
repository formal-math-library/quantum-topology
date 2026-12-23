import Canon.Khovanov.ArcAlgebra.SpringerFibre
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the Springer fibre

The flags are the complete flags stabilised by a nilpotent operator, the space is compact and
Hausdorff, it depends only on the conjugacy class of the operator, and for two blocks of size `1`
it is the complex projective line.
-/

namespace Khovanov.SpringerFibre.Sanity

open Module InnerProductSpace

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {z : E →ₗ[ℂ] E}

/-! ### Flags -/

/-- The zeroth member of a flag is `0`. -/
theorem space_zero (V : SpringerFibre z) : V.space 0 = ⊥ :=
  Submodule.finrank_eq_zero.mp (by simpa using V.finrank_space 0)

/-- From the dimension of `E` on, the members are all of `E`. -/
theorem space_of_finrank_le (V : SpringerFibre z) {i : ℕ} (hi : finrank ℂ E ≤ i) :
    V.space i = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((V.finrank_space i).trans (min_eq_right hi))

/-- Below the dimension of `E` the inclusions are strict. -/
theorem space_lt_succ (V : SpringerFibre z) {i : ℕ} (hi : i < finrank ℂ E) :
    V.space i < V.space (i + 1) :=
  Submodule.lt_of_le_of_finrank_lt_finrank (V.monotone_space i.le_succ) (by
    rw [V.finrank_space, V.finrank_space]; omega)

/-- Each member of a flag is contained in the following one. -/
theorem space_le_succ (V : SpringerFibre z) (i : ℕ) : V.space i ≤ V.space (i + 1) :=
  V.monotone_space i.le_succ

/-- The power `z^i` kills the member `Vᵢ`. -/
theorem space_le_ker_pow (V : SpringerFibre z) (i : ℕ) :
    V.space i ≤ LinearMap.ker (z ^ i) := by
  induction i with
  | zero => rw [space_zero V]; exact bot_le
  | succ i ih =>
    intro x hx
    rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
    exact ih (V.map_space_succ_le i ⟨x, hx, rfl⟩)

/-- Only a nilpotent endomorphism has a non-empty Springer fibre. -/
theorem pow_finrank_eq_zero (V : SpringerFibre z) : z ^ finrank ℂ E = 0 := by
  have h := space_le_ker_pow V (finrank ℂ E)
  rw [space_of_finrank_le V le_rfl] at h
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp h)

/-- The identity of a non-zero space has an empty Springer fibre. -/
theorem isEmpty_id [Nontrivial E] : IsEmpty (SpringerFibre (LinearMap.id : E →ₗ[ℂ] E)) := by
  refine ⟨fun V => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h := LinearMap.congr_fun (pow_finrank_eq_zero V) x
  rw [← Module.End.one_eq_id, one_pow] at h
  exact hx (by simpa using h)

/-- A complete flag stabilised by a nilpotent endomorphism is a point of its Springer fibre. -/
theorem exists_of_stabilised (hz : IsNilpotent z) (W : ℕ → Submodule ℂ E)
    (hrank : ∀ i, finrank ℂ (W i) = min i (finrank ℂ E)) (hmono : Monotone W)
    (hstab : ∀ i, (W i).map z ≤ W i) : ∃ V : SpringerFibre z, V.space = W := by
  refine ⟨⟨W, hrank, hmono, fun i => ?_⟩, rfl⟩
  by_contra hnot
  have hle : W i ≤ W i ⊔ (W (i + 1)).map z := le_sup_left
  have heq : W i ⊔ (W (i + 1)).map z = W (i + 1) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (hmono i.le_succ) (hstab (i + 1))) ?_
    have hlt : finrank ℂ (W i) < finrank ℂ ↥(W i ⊔ (W (i + 1)).map z) :=
      Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge hle fun h => hnot (le_trans le_sup_right h))
    rw [hrank] at hlt ⊢
    omega
  have key : ∀ m, W (i + 1) ≤ W i ⊔ (W (i + 1)).map (z ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]; exact le_sup_right
    | succ m ih =>
      refine heq.symm.le.trans (sup_le le_sup_left ?_)
      refine (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_sup, pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      exact sup_le_sup_right (hstab i) _
  obtain ⟨m, hm⟩ := hz
  have h := key m
  rw [hm, Submodule.map_zero, sup_bot_eq] at h
  exact hnot (((Submodule.map_mono h).trans (hstab i)))

/-- Conversely a point of the Springer fibre is a flag stabilised by the endomorphism. -/
theorem map_space_le (V : SpringerFibre z) (i : ℕ) : (V.space i).map z ≤ V.space i :=
  (Submodule.map_mono (space_le_succ V i)).trans (V.map_space_succ_le i)

/-! ### The topology -/

/-- A map into the Springer fibre is continuous exactly when the projection onto each member
varies continuously. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → SpringerFibre z} :
    Continuous f ↔ ∀ i, Continuous fun x => ((f x).space i).starProjection := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

/-- A flag is determined by the projections onto its members. -/
theorem injective_starProjection :
    Function.Injective fun (U : SpringerFibre z) i => (U.space i).starProjection := fun _ _ h =>
  SpringerFlag.ext (funext fun i => Submodule.starProjection_inj.mp (congr_fun h i))

/-- The Springer fibre is Hausdorff. -/
theorem t2Space : T2Space (SpringerFibre z) :=
  Topology.IsEmbedding.t2Space
    (f := fun (V : SpringerFibre z) i => (V.space i).starProjection)
    ⟨⟨rfl⟩, injective_starProjection⟩

/-- The trace of an orthogonal projection is the dimension of its range. -/
theorem trace_eq_finrank_range [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    LinearMap.trace ℂ E (P : E →ₗ[ℂ] E) = finrank ℂ P.range := by
  have h : LinearMap.IsProj P.range (P : E →ₗ[ℂ] E) := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa using congrArg (fun f : E →L[ℂ] E => f y) hP.isIdempotentElem.eq
  exact h.trace

/-- The tuples of projections coming from the Springer fibre are exactly those cut out by the
rank, inclusion and operator conditions. -/
theorem range_starProjection_eq [CompleteSpace E] :
    Set.range (fun (V : SpringerFibre z) i => (V.space i).starProjection) =
      {P : ℕ → E →L[ℂ] E | ∀ i,
        (IsStarProjection (P i) ∧
          LinearMap.trace ℂ E (P i : E →ₗ[ℂ] E) = ((min i (finrank ℂ E) : ℕ) : ℂ)) ∧
        P (i + 1) * P i = P i ∧
        P i * (z.toContinuousLinearMap * P (i + 1)) = z.toContinuousLinearMap * P (i + 1)} := by
  ext P
  constructor
  · rintro ⟨V, rfl⟩ i
    refine ⟨⟨isStarProjection_starProjection, ?_⟩, ?_, ?_⟩
    · rw [trace_eq_finrank_range isStarProjection_starProjection,
        Submodule.range_starProjection, V.finrank_space]
    · ext x
      exact Submodule.starProjection_eq_self_iff.mpr
        (space_le_succ V i (Submodule.starProjection_apply_mem _ x))
    · ext x
      exact Submodule.starProjection_eq_self_iff.mpr
        (V.map_space_succ_le i ⟨_, Submodule.starProjection_apply_mem _ x, rfl⟩)
  · intro hP
    have hproj : ∀ i, P i = (P i).range.starProjection := fun i =>
      (isStarProjection_iff_eq_starProjection_range.mp (hP i).1.1).2
    refine ⟨⟨fun i => (P i).range, fun i => ?_, monotone_nat_of_le_succ fun i => ?_, fun i => ?_⟩,
      funext fun i => (hproj i).symm⟩
    · exact_mod_cast (trace_eq_finrank_range (hP i).1.1).symm.trans (hP i).1.2
    · rintro _ ⟨x, rfl⟩
      exact ⟨P i x, congrArg (fun f : E →L[ℂ] E => f x) (hP i).2.1⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨z (P (i + 1) x), congrArg (fun f : E →L[ℂ] E => f x) (hP i).2.2⟩

/-- The Springer fibre is compact. -/
theorem compactSpace : CompactSpace (SpringerFibre z) := by
  have := FiniteDimensional.complete ℂ E
  have hT : Continuous fun P : E →L[ℂ] E => LinearMap.trace ℂ E (P : E →ₗ[ℂ] E) :=
    ((LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ)).continuous_of_finiteDimensional
  have : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper_rclike ℂ _
  have hball : IsCompact {P : ℕ → E →L[ℂ] E | ∀ i, P i ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall 0 1
  have hclosed : IsClosed (Set.range fun (V : SpringerFibre z) i => (V.space i).starProjection) :=
    by
    rw [range_starProjection_eq, Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have e : ∀ j, Continuous fun P : ℕ → E →L[ℂ] E => P j := fun j => continuous_apply j
    simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
    exact ((((isClosed_eq ((e i).mul (e i)) (e i)).inter
      (isClosed_eq (continuous_star.comp (e i)) (e i))).inter
        (isClosed_eq (hT.comp (e i)) continuous_const)).inter
      ((isClosed_eq ((e (i + 1)).mul (e i)) (e i)).inter
        (isClosed_eq ((e i).mul (continuous_const.mul (e (i + 1))))
          (continuous_const.mul (e (i + 1))))))
  refine ⟨(Topology.IsEmbedding.isCompact_iff
    (f := fun (V : SpringerFibre z) i => (V.space i).starProjection)
    ⟨⟨rfl⟩, injective_starProjection⟩).mpr ?_⟩
  rw [Set.image_univ]
  refine hball.of_isClosed_subset hclosed ?_
  rintro _ ⟨V, rfl⟩ i
  simpa [mem_closedBall_zero_iff] using Submodule.starProjection_norm_le (V.space i)

/-- An invertible linear map that intertwines two endomorphisms identifies their Springer fibres
topologically. In particular the space depends on neither the inner product nor the choice of
operator in its conjugacy class. -/
theorem exists_homeomorph {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {w : F →ₗ[ℂ] F} (g : E ≃ₗ[ℂ] F) (hg : ∀ x, g (z x) = w (g x)) :
    ∃ φ : SpringerFibre z ≃ₜ SpringerFibre w,
      ∀ V i, (φ V).space i = (V.space i).map (g : E →ₗ[ℂ] F) := by
  have := compactSpace (z := z)
  have := compactSpace (z := w)
  have := t2Space (z := z)
  have := t2Space (z := w)
  have hgs : ∀ y, g.symm (w y) = z (g.symm y) := fun y => by
    rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply]
  let φ : SpringerFibre z ≃ SpringerFibre w :=
    { toFun := fun V =>
        ⟨fun i => (V.space i).map (g : E →ₗ[ℂ] F),
          fun i => (LinearEquiv.finrank_map_eq g _).trans
            (by rw [V.finrank_space, g.finrank_eq]),
          fun i j h => Submodule.map_mono (V.monotone_space h),
          fun i => by
            rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨z x, V.map_space_succ_le i ⟨x, hx, rfl⟩, hg x⟩⟩
      invFun := fun W =>
        ⟨fun i => (W.space i).map (g.symm : F →ₗ[ℂ] E),
          fun i => (LinearEquiv.finrank_map_eq g.symm _).trans
            (by rw [W.finrank_space, g.finrank_eq]),
          fun i j h => Submodule.map_mono (W.monotone_space h),
          fun i => by
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨w y, W.map_space_succ_le i ⟨y, hy, rfl⟩, hgs y⟩⟩
      left_inv := fun V => SpringerFlag.ext (funext fun i => by simp [← Submodule.map_comp])
      right_inv := fun W => SpringerFlag.ext (funext fun i => by simp [← Submodule.map_comp]) }
  have hpp : ∀ (i : ℕ) (V : SpringerFibre z) (W : SpringerFibre w),
      (∀ x, (W.space i).starProjection (g ((V.space i).starProjection x)) =
        g ((V.space i).starProjection x)) ↔ (V.space i).map (g : E →ₗ[ℂ] F) ≤ W.space i := by
    intro i V W
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      have := h x
      rw [Submodule.starProjection_eq_self_iff.mpr hx] at this
      exact Submodule.starProjection_eq_self_iff.mp this
    · exact fun h x => Submodule.starProjection_eq_self_iff.mpr
        (h ⟨_, Submodule.starProjection_apply_mem _ x, rfl⟩)
  let G : Set (SpringerFibre z × SpringerFibre w) := {p | p.2 = φ p.1}
  have hG : IsClosed G := by
    have : G = {p | ∀ i x, (p.2.space i).starProjection (g ((p.1.space i).starProjection x)) =
        g ((p.1.space i).starProjection x)} := by
      ext ⟨V, W⟩
      simp only [G, Set.mem_ofPred_eq]
      constructor
      · rintro rfl i
        exact (hpp i V _).mpr le_rfl
      · intro h
        refine SpringerFlag.ext (funext fun i => Eq.symm ?_)
        refine Submodule.eq_of_le_of_finrank_eq ((hpp i V W).mp (h i)) ?_
        exact ((φ V).finrank_space i).trans (W.finrank_space i).symm
    rw [this, Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    have hV : Continuous fun p : SpringerFibre z × SpringerFibre w =>
        (p.1.space i).starProjection :=
      (continuous_iff.mp continuous_id i).comp continuous_fst
    have hW : Continuous fun p : SpringerFibre z × SpringerFibre w =>
        (p.2.space i).starProjection :=
      (continuous_iff.mp continuous_id i).comp continuous_snd
    have hgV := (g : E →ₗ[ℂ] F).continuous_of_finiteDimensional.comp
      (hV.clm_apply (continuous_const (y := x)))
    exact isClosed_eq (hW.clm_apply hgV) hgV
  have : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let e : G ≃ SpringerFibre z :=
    { toFun := fun p => p.1.1
      invFun := fun V => ⟨(V, φ V), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm)
      right_inv := fun V => rfl }
  have he : Continuous e := continuous_fst.comp continuous_subtype_val
  have hφ : Continuous φ :=
    (continuous_snd.comp continuous_subtype_val).comp
      (Continuous.continuous_symm_of_equiv_compact_to_t2 he)
  exact ⟨Continuous.homeoOfEquivCompactToT2 hφ, fun V i => rfl⟩

/-! ### The two-block operator -/

/-- The powers of the two-block operator shift the second index. -/
theorem twoBlockNilpotent_pow_apply (n k : ℕ) (v : EuclideanSpace ℂ (Fin 2 × Fin n))
    (b : Fin 2) (j : Fin n) :
    (twoBlockNilpotent n ^ k) v (b, j) =
      if h : (j : ℕ) + k < n then v (b, ⟨j + k, h⟩) else 0 := by
  induction k generalizing v with
  | zero => simp [j.isLt]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h : (j : ℕ) + k < n
    · by_cases h' : (j : ℕ) + (k + 1) < n
      · simp [twoBlockNilpotent, h, h', add_assoc]
      · simp [twoBlockNilpotent, h, h', add_assoc]
    · rw [dif_neg h, dif_neg (by omega)]

/-- The operator sends a basis vector to the preceding one in its block, the first to `0`. -/
theorem twoBlockNilpotent_single (n : ℕ) (b : Fin 2) (j : Fin n) :
    twoBlockNilpotent n (EuclideanSpace.single (b, j) 1) =
      if h : 0 < (j : ℕ) then EuclideanSpace.single (b, ⟨j - 1, by omega⟩) 1 else 0 := by
  ext ⟨b', j'⟩
  rw [← pow_one (twoBlockNilpotent n), twoBlockNilpotent_pow_apply]
  by_cases hj : 0 < (j : ℕ)
  · rw [dif_pos hj]
    by_cases h : (j' : ℕ) + 1 < n
    · rw [dif_pos h]
      by_cases hb : b' = b <;> simp [Fin.ext_iff, hb]
      split_ifs <;> first | rfl | omega
    · rw [dif_neg h]; simp [Fin.ext_iff, Prod.ext_iff]; omega
  · rw [dif_neg hj]
    by_cases h : (j' : ℕ) + 1 < n
    · rw [dif_pos h]; simp [Fin.ext_iff, Prod.ext_iff]; omega
    · rw [dif_neg h]; simp

/-- The `n`th power of the operator vanishes. -/
theorem twoBlockNilpotent_pow_eq_zero (n : ℕ) : twoBlockNilpotent n ^ n = 0 := by
  ext v ⟨b, j⟩
  simp [twoBlockNilpotent_pow_apply]

/-- The kernels of the powers have the dimensions of two Jordan blocks of size `n`. -/
theorem finrank_ker_twoBlockNilpotent_pow (n k : ℕ) :
    finrank ℂ (LinearMap.ker (twoBlockNilpotent n ^ k)) = 2 * min k n := by
  let S := {p : Fin 2 × Fin n // (p.2 : ℕ) < k}
  let f : LinearMap.ker (twoBlockNilpotent n ^ k) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v p => v.1 p.1
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl
      invFun := fun c => ⟨WithLp.toLp 2 fun p => if h : (p.2 : ℕ) < k then c ⟨p, h⟩ else 0, by
        rw [LinearMap.mem_ker]
        ext ⟨b, j⟩
        rw [twoBlockNilpotent_pow_apply]
        split_ifs <;> simp⟩
      left_inv := fun v => by
        ext ⟨b, j⟩
        by_cases hjk : (j : ℕ) < k
        · simp [hjk]
        · have hv := congrArg (fun x : EuclideanSpace ℂ (Fin 2 × Fin n) =>
            x (b, ⟨j - k, by omega⟩)) (LinearMap.mem_ker.mp v.2)
          simp only [twoBlockNilpotent_pow_apply] at hv
          rw [dif_pos (by omega)] at hv
          simp only [Nat.sub_add_cancel (not_lt.mp hjk)] at hv
          simpa [hjk] using hv.symm
      right_inv := fun c => by
        ext ⟨p, hp⟩
        simp [hp] }
  rw [f.finrank_eq, Module.finrank_fintype_fun_eq_card]
  let e : S ≃ Fin 2 × Fin (min k n) :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, lt_min p.2 p.1.2.isLt⟩)
      invFun := fun p =>
        ⟨(p.1, ⟨p.2, lt_of_lt_of_le p.2.isLt (min_le_right k n)⟩),
          lt_of_lt_of_le p.2.isLt (min_le_left k n)⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  simp [Fintype.card_congr e]

/-- Any operator with two Jordan blocks of size `n`, in any inner product, has the same Springer
fibre up to homeomorphism. -/
theorem nonempty_homeomorph_of_jordanBasis {n : ℕ} (b : Basis (Fin 2 × Fin n) ℂ E)
    (h0 : ∀ (c : Fin 2) (j : Fin n), (j : ℕ) = 0 → z (b (c, j)) = 0)
    (hs : ∀ (c : Fin 2) (j : Fin n) (hj : (j : ℕ) + 1 < n),
      z (b (c, ⟨j + 1, hj⟩)) = b (c, j)) :
    Nonempty (SpringerFibre (twoBlockNilpotent n) ≃ₜ SpringerFibre z) := by
  let g := (EuclideanSpace.basisFun (Fin 2 × Fin n) ℂ).toBasis.equiv b (Equiv.refl _)
  have hg1 : ∀ p, g (EuclideanSpace.single p 1) = b p := fun p => by
    have := (EuclideanSpace.basisFun (Fin 2 × Fin n) ℂ).toBasis.equiv_apply p b (Equiv.refl _)
    simpa [g] using this
  have key : (g : _ →ₗ[ℂ] E).comp (twoBlockNilpotent n) = z.comp (g : _ →ₗ[ℂ] E) := by
    refine (EuclideanSpace.basisFun (Fin 2 × Fin n) ℂ).toBasis.ext fun p => ?_
    obtain ⟨c, j⟩ := p
    simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      LinearEquiv.coe_coe, hg1, twoBlockNilpotent_single]
    by_cases hj : 0 < (j : ℕ)
    · rw [dif_pos hj, hg1]
      have := hs c ⟨j - 1, by omega⟩ (by simp only; omega)
      simp only [Nat.sub_add_cancel hj, Fin.eta] at this
      exact this.symm
    · rw [dif_neg hj, map_zero, h0 c j (by omega)]
  obtain ⟨φ, -⟩ := exists_homeomorph g fun x => LinearMap.congr_fun key x
  exact ⟨φ⟩

/-! ### Examples -/

/-- Every `(n,n)` Springer fibre has a point: the flag through the first block, then the second. -/
theorem nonempty_twoBlock (n : ℕ) : Nonempty (SpringerFibre (twoBlockNilpotent n)) := by
  let W : ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin 2 × Fin n)) := fun i =>
    Submodule.span ℂ (Set.range fun p : {p : Fin 2 × Fin n // (p.1 : ℕ) * n + p.2 < i} =>
      EuclideanSpace.single p.1 (1 : ℂ))
  refine ⟨⟨W, fun i => ?_, fun i j h => ?_, fun i => ?_⟩⟩
  · have hli := ((EuclideanSpace.basisFun (Fin 2 × Fin n) ℂ).toBasis.linearIndependent.comp
      (fun p : {p : Fin 2 × Fin n // (p.1 : ℕ) * n + p.2 < i} => p.1) Subtype.val_injective)
    simp only [OrthonormalBasis.coe_toBasis, Function.comp_def,
      EuclideanSpace.basisFun_apply] at hli
    rw [finrank_span_eq_card hli, finrank_euclideanSpace]
    let e : {p : Fin 2 × Fin n // (p.1 : ℕ) * n + p.2 < i} ≃ Fin (min i (2 * n)) :=
      (finProdFinEquiv.subtypeEquiv (q := fun m : Fin (2 * n) => (m : ℕ) < i) fun p => by
        simp [finProdFinEquiv, mul_comm n, add_comm]).trans
      { toFun := fun m => ⟨m.1, lt_min m.2 m.1.isLt⟩
        invFun := fun m => ⟨⟨m, lt_of_lt_of_le m.isLt (min_le_right _ _)⟩,
          lt_of_lt_of_le m.isLt (min_le_left _ _)⟩
        left_inv := fun m => rfl
        right_inv := fun m => rfl }
    simp [Fintype.card_congr e]
  · refine Submodule.span_mono ?_
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact ⟨⟨p, lt_of_lt_of_le hp h⟩, rfl⟩
  · rw [Submodule.map_span_le]
    rintro _ ⟨⟨⟨b, j⟩, hp⟩, rfl⟩
    rw [twoBlockNilpotent_single]
    split_ifs with hj
    · exact Submodule.subset_span ⟨⟨(b, ⟨j - 1, by omega⟩), by simp only at hp ⊢; omega⟩, rfl⟩
    · exact zero_mem _

/-- For `n = 0` the space is a point. -/
theorem nonempty_unique_zero : Nonempty (Unique (SpringerFibre (twoBlockNilpotent 0))) := by
  have : Subsingleton (EuclideanSpace ℂ (Fin 2 × Fin 0)) :=
    ⟨fun v w => PiLp.ext fun p => p.2.elim0⟩
  obtain ⟨V⟩ := nonempty_twoBlock 0
  exact ⟨⟨⟨V⟩, fun W => SpringerFlag.ext (funext fun i => Subsingleton.elim _ _)⟩⟩

/-- For `n = 2` no flag starts with the line of a vector outside the kernel. -/
theorem space_one_ne (V : SpringerFibre (twoBlockNilpotent 2)) (b : Fin 2) :
    V.space 1 ≠ ℂ ∙ EuclideanSpace.single (b, (1 : Fin 2)) (1 : ℂ) := by
  intro h
  have hz := space_le_ker_pow V 1 (h ▸ Submodule.mem_span_singleton_self _)
  rw [pow_one, LinearMap.mem_ker, twoBlockNilpotent_single] at hz
  simp at hz

/-- For `n = 1` the space is the complex projective line: a flag is a line, and taking the line
through a unit vector is a continuous quotient map from the sphere. -/
theorem exists_isQuotientMap_one :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 1)) 1 →
        SpringerFibre (twoBlockNilpotent 1),
      (∀ x, (f x).space 1 = ℂ ∙ (x : EuclideanSpace ℂ (Fin 2 × Fin 1))) ∧
        Topology.IsQuotientMap f ∧
        ∀ x y, f x = f y ↔ ∃ c : ℂ, (y : EuclideanSpace ℂ (Fin 2 × Fin 1)) = c • x.1 := by
  have hz : twoBlockNilpotent 1 = 0 := by simpa using twoBlockNilpotent_pow_eq_zero 1
  have hN : finrank ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1)) = 2 := by simp
  let W (x : EuclideanSpace ℂ (Fin 2 × Fin 1)) : ℕ → Submodule ℂ _ := fun i =>
    if i = 0 then ⊥ else if i = 1 then ℂ ∙ x else ⊤
  let f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 1)) 1 →
      SpringerFibre (twoBlockNilpotent 1) := fun x =>
    ⟨W x, fun i => by
      rcases i with _ | _ | i
      · simp [W]
      · simp [W, hN, finrank_span_singleton (ne_zero_of_mem_unit_sphere x)]
      · simp [W, hN]
        exact Submodule.topEquiv.finrank_eq.trans hN,
      monotone_nat_of_le_succ fun i => by rcases i with _ | _ | i <;> simp [W],
      fun i => by simp [hz]⟩
  have h1 : ∀ x, (f x).space 1 = ℂ ∙ (x : EuclideanSpace ℂ (Fin 2 × Fin 1)) := fun x => by
    simp [f, W]
  have heq : ∀ V V' : SpringerFibre (twoBlockNilpotent 1), V.space 1 = V'.space 1 → V = V' := by
    intro V V' h
    refine SpringerFlag.ext (funext fun i => ?_)
    rcases i with _ | _ | i
    · rw [space_zero V, space_zero V']
    · exact h
    · rw [space_of_finrank_le V (by omega), space_of_finrank_le V' (by omega)]
  have hsurj : Function.Surjective f := by
    intro V
    have hr : finrank ℂ (V.space 1) = 1 := by rw [V.finrank_space, hN]; rfl
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := V.space 1) (fun h => by rw [h] at hr; simp at hr)
    let u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 1)) 1 :=
      ⟨(‖v‖ : ℂ)⁻¹ • v, by simp [norm_smul, hv0]⟩
    refine ⟨u, heq _ _ ?_⟩
    rw [h1]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ hv
    · rw [hr, finrank_span_singleton (ne_zero_of_mem_unit_sphere u)]
  have hcont : Continuous f := by
    rw [continuous_iff]
    intro i
    rcases i with _ | _ | i
    · simpa [f, W] using continuous_const
    · have he : ∀ x, ((f x).space 1).starProjection =
          rankOne ℂ (x : EuclideanSpace ℂ (Fin 2 × Fin 1)) x.1 := fun x => by
        ext1 w
        simp only [h1]
        rw [Submodule.starProjection_unit_singleton ℂ (mem_sphere_zero_iff_norm.mp x.2)]
        rfl
      simp only [he]
      rw [continuous_clm_apply]
      intro w
      simp only [rankOne_apply]
      fun_prop
    · simp [f, W]
      exact continuous_const (y := ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1))).starProjection))
  have := t2Space (z := twoBlockNilpotent 1)
  refine ⟨f, h1, hcont.isClosedMap.isQuotientMap hcont hsurj, fun x y => ?_⟩
  constructor
  · intro h
    have hy : y.1 ∈ (f x).space 1 := by rw [h, h1]; exact Submodule.mem_span_singleton_self _
    rw [h1, Submodule.mem_span_singleton] at hy
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    refine (heq _ _ ?_)
    rw [h1, h1, hc, Submodule.span_singleton_smul_eq]
    refine isUnit_iff_ne_zero.mpr ?_
    rintro rfl
    exact ne_zero_of_mem_unit_sphere y (by simpa using hc)

/-- The `(1,1)` Springer fibre has more than one point. -/
theorem nontrivial_one : Nontrivial (SpringerFibre (twoBlockNilpotent 1)) := by
  obtain ⟨f, h1, -, -⟩ := exists_isQuotientMap_one
  refine ⟨f ⟨EuclideanSpace.single (0, 0) 1, by simp⟩,
    f ⟨EuclideanSpace.single (1, 0) 1, by simp⟩, fun h => ?_⟩
  have h' := (h1 _).symm.trans ((congrArg (fun V => V.space 1) h).trans (h1 _))
  have hm := h'.le (Submodule.mem_span_singleton_self _)
  rw [Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 1) => v (0, 0)) hc

end Khovanov.SpringerFibre.Sanity
