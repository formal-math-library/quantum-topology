/-
A connected linear algebraic group is reductive exactly when its closed connected solvable normal
subgroups are central tori.
-/
import Mathlib.Algebra.Lie.Engel
import Canon.Lemmas.Checks.AlgebraicGroup.NormalSubgroup
import Canon.Lemmas.LinearAlgebraicGroup.ReductiveLie

/-!
# Reductive groups and their radical

The library defines a reductive group by the absence of closed connected normal subgroups of
unipotent elements.  For a connected group this is compared with the description by the radical,
the largest closed connected solvable normal subgroup: the group is reductive exactly when the
radical is a torus in the centre.

## Main results

* `Checks.AlgebraicGroup.mem_lieAlgebra_of_hasDerivAt`: the Lie algebra of a closed subgroup is
  its tangent space at the unit element.
* `Checks.AlgebraicGroup.isSolvable_lieAlgebra`: the Lie algebra of a solvable group is solvable.
* `Checks.AlgebraicGroup.isReductive_iff_forall_isTorus`: the description by the radical.
-/

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Checks.AlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G H K : Subgroup (GL n ℂ)}

/-! ### Tangent vectors and commutators -/

/-- The velocity at the unit element of a curve in a closed subgroup lies in its Lie algebra. -/
theorem mem_lieAlgebra_of_hasDerivAt (hK : IsClosed[zariskiTopology n ℂ] (K : Set (GL n ℂ)))
    {c : ℂ → GL n ℂ} (hc : ∀ z, c z ∈ K) (h1 : c 0 = 1) {X : Matrix n n ℂ}
    (hd : HasDerivAt (fun z => (c z : Matrix n n ℂ)) X 0) : X ∈ lieAlgebra K := by
  refine mem_lieAlgebra_of_forall_deriv hK X fun f hf hf0 => ?_
  obtain ⟨F, hF, hfF⟩ := exists_differentiableAt_isUnit_of_mem_regularFunctions hf
  have hF1 := (hF 1 isUnit_one).hasFDerivAt
  have hd1 : HasDerivAt (fun z => F (c z)) (fderiv ℂ F 1 X) 0 := by
    have h := hF1
    rw [← Units.val_one, ← h1] at h
    rw [← Units.val_one, ← h1]
    exact h.comp_hasDerivAt 0 hd
  have hd2 : HasDerivAt (fun z : ℂ => F (NormedSpace.exp (z • X))) (fderiv ℂ F 1 X) 0 := by
    have h := hF1
    have he : NormedSpace.exp ((0 : ℂ) • X) = 1 := by simp
    have h3 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
    rw [he, one_mul] at h3
    rw [← he] at h
    have h4 := h.comp_hasDerivAt 0 h3
    rw [he] at h4
    exact h4
  have h0 : (fun z => F (c z)) = fun _ => 0 := funext fun z => by rw [← hfF, hf0 _ (hc z)]
  rw [h0] at hd1
  have h5 := hd1.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  simp only [hfF, val_expUnit]
  rw [hd2.deriv, h5]

/-- If the commutators of the elements of `H` lie in the closed subgroup `K`, the commutators of the
elements of the Lie algebra of `H` lie in the Lie algebra of `K`. -/
theorem commutator_mem_lieAlgebra (hH : IsClosed[zariskiTopology n ℂ] (H : Set (GL n ℂ)))
    (hK : IsClosed[zariskiTopology n ℂ] (K : Set (GL n ℂ)))
    (h : ∀ x ∈ H, ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ K) {X Y : Matrix n n ℂ} (hX : X ∈ lieAlgebra H)
    (hY : Y ∈ lieAlgebra H) : X * Y - Y * X ∈ lieAlgebra K := by
  refine commutator_mem_of_conj_exp_sub_mem (S := (lieAlgebra K).toSubmodule) fun z => ?_
  have hx : expUnit (z • X) ∈ H :=
    expUnit_mem_of_mem_lieAlgebra hH ((lieAlgebra H).smul_mem _ hX)
  have hy : ∀ w : ℂ, expUnit (w • Y) ∈ H := fun w =>
    expUnit_mem_of_mem_lieAlgebra hH ((lieAlgebra H).smul_mem _ hY)
  refine mem_lieAlgebra_of_hasDerivAt hK (fun w => h _ hx _ (hy w)) (by simp) ?_
  have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) Y (0 : ℂ)).const_mul
    (NormedSpace.exp (z • X))).mul_const (NormedSpace.exp (z • (-X)))
  have h2 := h1.mul (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-Y) (0 : ℂ))
  have e : (fun w : ℂ => ((expUnit (z • X) * expUnit (w • Y) * (expUnit (z • X))⁻¹ *
      (expUnit (w • Y))⁻¹ : GL n ℂ) : Matrix n n ℂ)) = fun w : ℂ =>
        NormedSpace.exp (z • X) * NormedSpace.exp (w • Y) * NormedSpace.exp (z • (-X)) *
          NormedSpace.exp (w • (-Y)) := by
    funext w
    simp only [inv_expUnit, Units.val_mul, val_expUnit, smul_neg]
  have hinv : NormedSpace.exp (z • X) * NormedSpace.exp (z • (-X)) = 1 := by
    have h3 := congrArg Units.val (mul_inv_cancel (expUnit (z • X)))
    rwa [inv_expUnit, ← smul_neg] at h3
  have e' : NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X)) - Y =
      NormedSpace.exp (z • X) * (NormedSpace.exp ((0 : ℂ) • Y) * Y) * NormedSpace.exp (z • (-X)) *
        NormedSpace.exp ((0 : ℂ) • (-Y)) + NormedSpace.exp (z • X) * NormedSpace.exp ((0 : ℂ) • Y) *
          NormedSpace.exp (z • (-X)) * (NormedSpace.exp ((0 : ℂ) • (-Y)) * -Y) := by
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, hinv, sub_eq_add_neg]
  rw [e, e']
  exact h2

/-! ### Solvable groups -/

/-- The product of two regular maps is a regular map. -/
theorem comp_mul_mem_regularFunctions {φ ψ : GL n ℂ → GL n ℂ}
    (hφ : ∀ f ∈ regularFunctions n ℂ, (fun g => f (φ g)) ∈ regularFunctions n ℂ)
    (hψ : ∀ f ∈ regularFunctions n ℂ, (fun g => f (ψ g)) ∈ regularFunctions n ℂ)
    {f : GL n ℂ → ℂ} (hf : f ∈ regularFunctions n ℂ) :
    (fun g => f (φ g * ψ g)) ∈ regularFunctions n ℂ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ | rfl := hf
    · have e : (fun g => ((φ g * ψ g : GL n ℂ) : Matrix n n ℂ) i j) =
          ∑ k, (fun g => (φ g : Matrix n n ℂ) i k) * fun g => (ψ g : Matrix n n ℂ) k j := by
        funext g
        simp [Matrix.mul_apply]
      exact e ▸ sum_mem fun k _ => mul_mem (hφ _ (entry_mem_regularFunctions ℂ i k))
        (hψ _ (entry_mem_regularFunctions ℂ k j))
    · have e : (fun g => ((φ g * ψ g : GL n ℂ) : Matrix n n ℂ).det⁻¹) =
          (fun g => (φ g : Matrix n n ℂ).det⁻¹) * fun g => (ψ g : Matrix n n ℂ).det⁻¹ := by
        funext g
        simp [mul_comm]
      exact e ▸ mul_mem (hφ _ (det_inv_mem_regularFunctions ℂ))
        (hψ _ (det_inv_mem_regularFunctions ℂ))
  | algebraMap c => exact const_mem_regularFunctions ℂ c
  | add f f' _ _ h h' => exact add_mem h h'
  | mul f f' _ _ h h' => exact mul_mem h h'

/-- If the commutators of a group lie in a closed subgroup, so do those of its closure. -/
theorem commutator_mem_of_mem_zariskiClosure
    (hK : IsClosed[zariskiTopology n ℂ] (K : Set (GL n ℂ)))
    (h : ∀ x ∈ H, ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ K) :
    ∀ x ∈ zariskiClosure H, ∀ y ∈ zariskiClosure H, x * y * x⁻¹ * y⁻¹ ∈ K := by
  have hid : ∀ f ∈ regularFunctions n ℂ, (fun g => f g) ∈ regularFunctions n ℂ := fun f hf => hf
  have hcst : ∀ a : GL n ℂ, ∀ f ∈ regularFunctions n ℂ, (fun _ => f a) ∈ regularFunctions n ℂ :=
    fun a f _ => const_mem_regularFunctions ℂ (f a)
  have hinv : ∀ f ∈ regularFunctions n ℂ, (fun g => f g⁻¹) ∈ regularFunctions n ℂ :=
    fun f hf => inverse_mem_regularFunctions hf
  have hmul := fun φ ψ hφ hψ f hf =>
    comp_mul_mem_regularFunctions (n := n) (φ := φ) (ψ := ψ) hφ hψ (f := f) hf
  let _ := zariskiTopology n ℂ
  have h1 : ∀ x ∈ H, ∀ y ∈ zariskiClosure H, x * y * x⁻¹ * y⁻¹ ∈ K := fun x hx y hy =>
    zariskiClosure_subset (hK.preimage (continuous_zariski_of_comp_mem
      (hmul _ _ (hmul _ _ (hmul _ _ (hcst x) hid) (hcst x⁻¹)) hinv))) (fun z hz => h x hx z hz) hy
  exact fun x hx y hy =>
    zariskiClosure_subset (hK.preimage (continuous_zariski_of_comp_mem
      (hmul _ _ (hmul _ _ (hmul _ _ hid (hcst y)) hinv) (hcst y⁻¹)))) (fun z hz => h1 z hz y hy) hx

/-- **The Lie algebra of a solvable group is solvable.** -/
theorem isSolvable_lieAlgebra (hs : Group.IsSolvable H) : LieAlgebra.IsSolvable (lieAlgebra H) := by
  let D : ℕ → Subgroup (GL n ℂ) := fun i => zariskiClosure ((derivedSeries H i).map H.subtype)
  have hD : ∀ i, ∀ X ∈ LieAlgebra.derivedSeries ℂ (lieAlgebra H) i,
      (X : Matrix n n ℂ) ∈ lieAlgebra (D i) := by
    intro i
    induction i with
    | zero =>
      intro X _
      refine lieAlgebra_le ?_ X.2
      refine le_trans (fun x hx => ?_) (le_zariskiClosure _)
      exact ⟨⟨x, hx⟩, by simp, rfl⟩
    | succ i ih =>
      intro X hX
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hX
      induction hX using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨A, B, rfl⟩ := hY
        refine commutator_mem_lieAlgebra (isClosed_zariskiClosure _) (isClosed_zariskiClosure _)
          (commutator_mem_of_mem_zariskiClosure (isClosed_zariskiClosure _) ?_)
          (ih A A.2) (ih B B.2)
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        refine le_zariskiClosure _ ⟨x * y * x⁻¹ * y⁻¹, ?_, rfl⟩
        exact Subgroup.commutator_mem_commutator hx hy
      | zero => exact zero_mem _
      | add A B _ _ hA hB => exact add_mem hA hB
      | smul c A _ hA => exact (lieAlgebra (D (i + 1))).smul_mem c hA
  obtain ⟨k, hk⟩ := hs.solvable
  refine (LieAlgebra.isSolvable_iff ℂ _).2 ⟨k, (LieSubmodule.eq_bot_iff _).2 fun X hX => ?_⟩
  have hbot : D k ≤ ⊥ := by
    refine zariskiClosure_subset (by
      rw [Subgroup.coe_bot]
      exact isClosed_zariski_singleton 1) ?_
    rw [hk, Subgroup.map_bot]
  have h1 := lieAlgebra_le hbot (hD k X hX)
  rw [lieAlgebra_eq_bot_of_finite] at h1
  exact Subtype.ext h1

/-! ### Density of the exponentials -/

/-- A closed subgroup that contains the exponentials of the Lie algebra of a connected group
contains the group. -/
theorem le_of_forall_expUnit_mem (hH : IsClosed[zariskiTopology n ℂ] (H : Set (GL n ℂ)))
    (hHc : @IsConnected _ (zariskiTopology n ℂ) (H : Set (GL n ℂ)))
    (hK : IsClosed[zariskiTopology n ℂ] (K : Set (GL n ℂ)))
    (h : ∀ X ∈ lieAlgebra H, expUnit X ∈ K) : H ≤ K := by
  intro g hg
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) (K : Set (GL n ℂ))).mp hK
  change g ∈ (K : Set (GL n ℂ))
  rw [hS]
  intro f hf
  refine eq_zero_of_forall_mem_closure_exp hH hHc f.2 (fun x hx => ?_) hg
  have hx' : x ∈ (K : Set (GL n ℂ)) := (Subgroup.closure_le K).2 (by
    rintro _ ⟨X, hX, rfl⟩
    exact h X hX) hx
  rw [hS] at hx'
  exact hx' f hf

/-- The centraliser of a matrix is Zariski closed. -/
theorem isClosed_centralizer (h : GL n ℂ) :
    IsClosed[zariskiTopology n ℂ] (Subgroup.centralizer {h} : Set (GL n ℂ)) := by
  have h1 := isClosed_zariski_setOf_forall_eq_zero (n := n)
    (fun (p : n × n) (g : GL n ℂ) => ((g * h : GL n ℂ) : Matrix n n ℂ) p.1 p.2 -
      ((h * g : GL n ℂ) : Matrix n n ℂ) p.1 p.2)
    (fun p => sub_mem (translate_right_mem_regularFunctions h (entry_mem_regularFunctions ℂ _ _))
      (translate_left_mem_regularFunctions h (entry_mem_regularFunctions ℂ _ _)))
  convert h1 using 1
  ext g
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun e p => by rw [e, sub_self], fun e => Units.ext (Matrix.ext fun i j =>
    sub_eq_zero.1 (e (i, j)))⟩

/-- Two closed connected groups whose Lie algebras commute commute. -/
theorem commute_of_lieAlgebra (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hGc : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hH : IsClosed[zariskiTopology n ℂ] (H : Set (GL n ℂ)))
    (hHc : @IsConnected _ (zariskiTopology n ℂ) (H : Set (GL n ℂ)))
    (h : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra H, Commute X Y) :
    ∀ g ∈ G, ∀ u ∈ H, g * u = u * g := by
  have h1 : ∀ Y ∈ lieAlgebra H, G ≤ Subgroup.centralizer {expUnit Y} := fun Y hY =>
    le_of_forall_expUnit_mem hG hGc (isClosed_centralizer _) fun X hX => by
      rw [Subgroup.mem_centralizer_singleton_iff, ← expUnit_add_of_commute (h X hX Y hY),
        ← expUnit_add_of_commute (h X hX Y hY).symm, add_comm]
  intro g hg u hu
  have h2 : H ≤ Subgroup.centralizer {g} :=
    le_of_forall_expUnit_mem hH hHc (isClosed_centralizer _) fun Y hY => by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (Subgroup.mem_centralizer_singleton_iff.1 (h1 Y hY hg)).symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h2 hu)).symm

/-! ### The radical of a reductive group -/

/-- A closed connected solvable normal subgroup of a connected reductive group is a torus in the
centre. -/
theorem isTorus_of_isSolvable (hG : IsReductive G)
    (hGc : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hH : IsClosed[zariskiTopology n ℂ] (H : Set (GL n ℂ)))
    (hHc : @IsConnected _ (zariskiTopology n ℂ) (H : Set (GL n ℂ))) (hle : H ≤ G)
    (hN : ∀ g ∈ G, ∀ u ∈ H, g * u * g⁻¹ ∈ H) (hs : Group.IsSolvable H) :
    IsTorus H ∧ ∀ g ∈ G, ∀ u ∈ H, g * u = u * g := by
  have hideal := (normal_iff_lie_mem hG.1 hGc hH hHc hle).1 hN
  let I : LieIdeal ℂ (lieAlgebra G) :=
    { (lieSubalgebra G H).toSubmodule with lie_mem := fun {X Y} hY => hideal X Y hY }
  have hI : LieAlgebra.IsSolvable I := by
    let f : I →ₗ⁅ℂ⁆ lieAlgebra H :=
      { toFun := fun X => ⟨X, X.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    have := isSolvable_lieAlgebra hs
    exact Function.Injective.lieAlgebra_isSolvable (f := f) fun X Y h =>
      Subtype.ext (Subtype.ext (congrArg (fun Z : lieAlgebra H => (Z : Matrix n n ℂ)) h))
  have hc : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra H, Commute X Y := by
    intro X hX Y hY
    have h1 : (⟨Y, lieAlgebra_le hle hY⟩ : lieAlgebra G) ∈ LieAlgebra.center ℂ (lieAlgebra G) :=
      hG.radical_eq_center ▸ (LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ _ I).1 hI hY
    have h2 := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 h1 ⟨X, hX⟩)
    exact sub_eq_zero.1 h2
  refine ⟨?_, commute_of_lieAlgebra hG.1 hGc hH hHc hc⟩
  have ha : ∀ X ∈ (lieAlgebra H).toSubmodule, ∀ Y ∈ (lieAlgebra H).toSubmodule, Commute X Y :=
    fun X hX Y hY => hc X (lieAlgebra_le hle hX) Y hY
  obtain ⟨P, hP⟩ := exists_conj_isDiag (fun X : lieAlgebra H => (X : Matrix n n ℂ))
    (fun X Y => ha X X.2 Y Y.2) fun X => hG.iSup_eigenspace_of_central (lieAlgebra_le hle X.2)
      fun Y hY => (hc Y hY X X.2).symm
  have e : zariskiClosure (expSubgroup _ ha) = H :=
    le_antisymm (zariskiClosure_expSubgroup_le hH le_rfl) (le_of_forall_expUnit_mem hH hHc
      (isClosed_zariskiClosure _) fun X hX => le_zariskiClosure _ (expUnit_mem_expSubgroup hX))
  exact e ▸ isTorus_zariskiClosure_expSubgroup P fun X hX => hP ⟨X, hX⟩

/-- The Lie algebra of a closed group of unipotent matrices consists of nilpotent matrices. -/
theorem isNilpotent_of_unipotent (hH : IsClosed[zariskiTopology n ℂ] (H : Set (GL n ℂ)))
    (hu : ∀ u ∈ H, IsNilpotent ((u : Matrix n n ℂ) - 1)) {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra H) : IsNilpotent X := by
  have h1 : ∀ z : ℂ, (NormedSpace.exp (z • X) - 1) ^ Fintype.card n = 0 := fun z => by
    have hc := sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (hu _ (expUnit_mem_of_mem_lieAlgebra hH ((lieAlgebra H).smul_mem z hX)))).eq_zero
    have h0 := Matrix.aeval_self_charpoly ((expUnit (z • X) : Matrix n n ℂ) - 1)
    rwa [hc, map_pow, Polynomial.aeval_X] at h0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul, hasDerivAt_iff_tendsto_slope] at h2
  refine ⟨Fintype.card n, tendsto_nhds_unique (h2.pow (Fintype.card n)) ?_⟩
  refine tendsto_const_nhds.congr fun z => ?_
  rw [slope_def_module, zero_smul, NormedSpace.exp_zero, smul_pow, h1, smul_zero]

/-- **Reductive groups and the radical.**  A connected linear algebraic group is reductive when and
only when its closed connected solvable normal subgroups are tori in the centre. -/
theorem isReductive_iff_forall_isTorus (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hGc : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) :
    IsReductive G ↔ ∀ N : Subgroup (GL n ℂ), N ≤ G → (∀ g ∈ G, ∀ u ∈ N, g * u * g⁻¹ ∈ N) →
      IsClosed[zariskiTopology n ℂ] (N : Set (GL n ℂ)) →
        @IsConnected _ (zariskiTopology n ℂ) (N : Set (GL n ℂ)) → Group.IsSolvable N →
          IsTorus N ∧ ∀ g ∈ G, ∀ u ∈ N, g * u = u * g := by
  refine ⟨fun h N hle hN hcl hc hs => isTorus_of_isSolvable h hGc hcl hc hle hN hs,
    fun h => ⟨hG, fun N hle hN hcl hc hu => ?_⟩⟩
  have hnil : ∀ X ∈ lieAlgebra N, IsNilpotent X := fun X hX => isNilpotent_of_unipotent hcl hu hX
  have hL : LieRing.IsNilpotent (lieAlgebra N) :=
    (LieAlgebra.isNilpotent_iff_forall (R := ℂ)).2 fun X =>
      LieAlgebra.isNilpotent_ad_of_isNilpotent (hnil X X.2)
  by_contra hne
  have hnt : Nontrivial (lieAlgebra N) := by
    by_contra h0
    have := not_nontrivial_iff_subsingleton.1 h0
    refine hne (le_bot_iff.1 (le_of_forall_expUnit_mem hcl hc (by
      rw [Subgroup.coe_bot]
      exact isClosed_zariski_singleton 1) fun X hX => ?_))
    have hX0 : X = 0 := congrArg Subtype.val (Subsingleton.elim (⟨X, hX⟩ : lieAlgebra N) 0)
    rw [hX0, expUnit_zero]
    exact one_mem _
  have := LieModule.nontrivial_max_triv_of_isNilpotent ℂ (lieAlgebra N) (lieAlgebra N)
  obtain ⟨⟨X, hX⟩, hX0⟩ :=
    exists_ne (0 : LieModule.maxTrivSubmodule ℂ (lieAlgebra N) (lieAlgebra N))
  -- the centre of the Lie algebra of `N`, as a space of matrices
  let a : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {Y | Y ∈ lieAlgebra N ∧ ∀ Z ∈ lieAlgebra N, Commute Y Z}
      zero_mem' := ⟨zero_mem _, fun Z _ => Commute.zero_left Z⟩
      add_mem' := fun {Y Z} hY hZ => ⟨add_mem hY.1 hZ.1,
        fun W hW => (hY.2 W hW).add_left (hZ.2 W hW)⟩
      smul_mem' := fun c Y hY => ⟨(lieAlgebra N).smul_mem c hY.1,
        fun W hW => (hY.2 W hW).smul_left c⟩ }
  have ha : ∀ Y ∈ a, ∀ Z ∈ a, Commute Y Z := fun Y hY Z hZ => hY.2 Z hZ.1
  have hXa : (X : Matrix n n ℂ) ∈ a := ⟨X.2, fun Z hZ => by
    have h2 := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 hX ⟨Z, hZ⟩)
    exact (sub_eq_zero.1 h2).symm⟩
  have hCN : zariskiClosure (expSubgroup a ha) ≤ N :=
    zariskiClosure_expSubgroup_le hcl fun Y hY => hY.1
  have hstab : ∀ g ∈ G, ∀ Y ∈ a,
      (g : Matrix n n ℂ) * Y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈ a := fun g hg Y hY => by
    refine ⟨conj_mem_lieAlgebra_of_normalizes hcl (hN g hg) hY.1, fun Z hZ => ?_⟩
    have hZ' := hY.2 _ (conj_mem_lieAlgebra_of_normalizes hcl (hN g⁻¹ (inv_mem hg)) hZ)
    have e := congrArg (fun M => (g : Matrix n n ℂ) * M * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) hZ'.eq
    change _ * _ = _ * _
    simpa [mul_assoc] using e
  have hcomm : ∀ x ∈ zariskiClosure (expSubgroup a ha), ∀ y ∈ zariskiClosure (expSubgroup a ha),
      x * y = y * x := fun x hx y hy => by
    have h1 := commutator_mem_of_mem_zariskiClosure (K := ⊥) (by
      rw [Subgroup.coe_bot]
      exact isClosed_zariski_singleton 1) (fun u hu v hv => by
        obtain ⟨Y, hY, rfl⟩ := hu
        obtain ⟨Z, hZ, rfl⟩ := hv
        rw [← expUnit_add_of_commute (ha Y hY Z hZ), add_comm,
          expUnit_add_of_commute (ha Z hZ Y hY)]
        simp) x hx y hy
    rwa [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  obtain ⟨⟨-, -, P, hP⟩, -⟩ := h (zariskiClosure (expSubgroup a ha)) (hCN.trans hle)
    (fun g hg u hu => conj_mem_zariskiClosure (fun v hv => by
      obtain ⟨Y, hY, rfl⟩ := hv
      exact ⟨_, hstab g hg Y hY, expUnit_conj g Y⟩) hu)
    (isClosed_zariskiClosure _) (isConnected_zariskiClosure (isConnected_expSubgroup a ha))
    (Group.isSolvable_of_comm fun x y => Subtype.ext (hcomm x x.2 y y.2))
  have h1 : ∀ z : ℂ, NormedSpace.exp (z • (X : Matrix n n ℂ)) = 1 := fun z => by
    have h2 := le_zariskiClosure _ (expUnit_mem_expSubgroup (ha := ha) (a.smul_mem z hXa))
    exact congrArg Units.val (eq_one_of_isDiag_conj_of_isNilpotent P _ (hP _ h2) (hu _ (hCN h2)))
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (X : Matrix n n ℂ) (0 : ℂ)
  simp only [h1, one_mul] at h2
  exact hX0 (Subtype.ext (Subtype.ext (h2.unique (hasDerivAt_const _ _))))

end Checks.AlgebraicGroup
