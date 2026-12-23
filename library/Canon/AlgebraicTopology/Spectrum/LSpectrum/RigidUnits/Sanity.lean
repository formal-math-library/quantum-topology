import Canon.AlgebraicTopology.Spectrum.LSpectrum.RigidUnits
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeLSpectrum
import Canon.Lemmas.LSpace.OrbitPower
import Canon.Lemmas.LSpace.Realization
import Canon.Lemmas.Topology.MonoidBar
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Separation.Lemmas

universe u v

open CategoryTheory Opposite Simplicial WithLp
open CoordinateFree CoordinateFree.LSpace

noncomputable section

namespace CoordinateFree.RigidUnitsSanity

section Helpers

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem joined_discrete {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {a b : α}
    (h : Joined a b) : a = b := by
  simpa using PreconnectedSpace.constant inferInstance h.somePath.continuous (x := 0) (y := 1)

theorem joined_of_eq {α : Type*} [TopologicalSpace α] {a b : α} (h : a = b) : Joined a b :=
  h ▸ Joined.refl a

/-- `{0} ∪ {1/(n+1) | n ∈ ℕ} ⊆ ℝ`. -/
def invNatSet : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

theorem invNatSet_countable : Set.Countable invNatSet :=
  ((Set.countable_range fun n : ℕ => 1 / ((n : ℝ) + 1)).insert 0).mono <| by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨n, rfl⟩

theorem foldr_max_mem_invNatSet (l : List ℝ) (hl : ∀ x ∈ l, x ∈ invNatSet) :
    l.foldr max 0 ∈ invNatSet := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have ih := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    rcases le_total x (l.foldr max 0) with h | h
    · rw [List.foldr_cons, max_eq_right h]; exact ih
    · rw [List.foldr_cons, max_eq_left h]; exact hl x List.mem_cons_self

/-- The space `{0} ∪ {1/n}`. -/
abbrev InvNat : Type := invNatSet

end Helpers

namespace Hopkins
/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension: it is a universe. -/
instance isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

open WithLp

/-- The Hamel basis `eₙ` of `ℝ^∞`. -/
def basisInfty : Module.Basis ℕ ℝ realInfty :=
  Module.Basis.span orthonormal_single.linearIndependent

theorem basisInfty_coe (n : ℕ) : (basisInfty n : lp (fun _ : ℕ => ℝ) 2) = lp.single 2 n 1 := by
  simp [basisInfty, Module.Basis.span_apply]

theorem orthonormal_basisInfty : Orthonormal ℝ basisInfty := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Submodule.coe_inner, basisInfty_coe, basisInfty_coe]
  exact orthonormal_iff_ite.1 orthonormal_single i j

/-- The isometry `ℝ^∞ → ℝ^∞`, `eₙ ↦ vₙ`, of an orthonormal sequence. -/
def isoOfSeq (v : ℕ → realInfty) (hv : Orthonormal ℝ v) : realInfty →ₗᵢ[ℝ] realInfty :=
  (basisInfty.constr ℝ v).isometryOfOrthonormal orthonormal_basisInfty
    (by simpa [Function.comp_def, Module.Basis.constr_basis] using hv)

theorem isoOfSeq_basis (v : ℕ → realInfty) (hv : Orthonormal ℝ v) (n : ℕ) :
    isoOfSeq v hv (basisInfty n) = v n := by
  simp [isoOfSeq, LinearMap.coe_isometryOfOrthonormal, Module.Basis.constr_basis]

/-- Every isometry of `ℝ^∞` has a unit vector in its range orthogonal to finitely many given
vectors. -/
theorem exists_unit_perp (x : realInfty →ₗᵢ[ℝ] realInfty) (S : List realInfty) :
    ∃ w : realInfty, ‖w‖ = 1 ∧ ∀ s ∈ S, inner ℝ s (x w) = 0 := by
  classical
  set N := S.length
  let c : (Fin (N + 1) → ℝ) →ₗ[ℝ] realInfty :=
    Fintype.linearCombination ℝ fun k : Fin (N + 1) => basisInfty k
  let φ : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    LinearMap.pi fun i => (innerₛₗ ℝ (S.get i)).comp (x.toLinearMap.comp c)
  have hker : LinearMap.ker φ ≠ ⊥ := φ.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hw : c a ≠ 0 := by
    intro h
    refine ha0 (funext fun k => ?_)
    have hli := basisInfty.linearIndependent.comp (fun k : Fin (N + 1) => (k : ℕ)) Fin.val_injective
    exact Fintype.linearIndependent_iff.1 hli a (by simpa [c, Fintype.linearCombination_apply]
      using h) k
  refine ⟨‖c a‖⁻¹ • c a, norm_smul_inv_norm hw, fun s hs => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hs
  have := congrFun ha i
  have h' : inner ℝ (S.get i) (x (c a)) = 0 := this
  rw [map_smul]
  have h'' := real_inner_smul_right (S.get i) (x (c a)) ‖c a‖⁻¹
  rw [h', mul_zero] at h''
  exact h''

section Sequence

variable (x : ℕ → (realInfty →ₗᵢ[ℝ] realInfty))

/-- A unit vector `w` with `x w` orthogonal to `S`. -/
def pickPerp (y : realInfty →ₗᵢ[ℝ] realInfty) (S : List realInfty) : realInfty :=
  (exists_unit_perp y S).choose

/-- The first `n` vectors `x₀ w₀, …, x_{n-1} w_{n-1}` of the Gram–Schmidt-type sequence. -/
def perpPrefix (n : ℕ) : List realInfty :=
  Nat.rec [] (fun n S => S ++ [x n (pickPerp (x n) S)]) n

/-- `wₙ`, a unit vector with `xₙ wₙ ⊥ x_m w_m` for `m < n`. -/
def perpW (n : ℕ) : realInfty := pickPerp (x n) (perpPrefix x n)

/-- `vₙ = xₙ wₙ`. -/
def perpV (n : ℕ) : realInfty := x n (perpW x n)

theorem perpV_mem_prefix {m n : ℕ} (h : m < n) : perpV x m ∈ perpPrefix x n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    change perpV x m ∈ perpPrefix x n ++ [perpV x n]
    rw [List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact Or.inl (ih h)
    · exact Or.inr (List.mem_singleton.2 rfl)

theorem norm_perpW (n : ℕ) : ‖perpW x n‖ = 1 := (exists_unit_perp (x n) _).choose_spec.1

theorem orthonormal_perpV : Orthonormal ℝ (perpV x) := by
  have key : ∀ m n, m < n → inner ℝ (perpV x m) (perpV x n) = 0 := fun m n h =>
    (exists_unit_perp (x n) _).choose_spec.2 _ (perpV_mem_prefix x h)
  refine ⟨fun n => by rw [perpV, LinearIsometry.norm_map, norm_perpW], fun m n hmn => ?_⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h
  · rw [real_inner_comm]; exact key n m h

theorem orthonormal_perpW {ι : Type*} (e : ι → ℕ) (he : Function.Injective e)
    (y : realInfty →ₗᵢ[ℝ] realInfty) (hy : ∀ i, x (e i) = y) :
    Orthonormal ℝ fun i => perpW x (e i) := by
  refine ⟨fun i => norm_perpW x _, fun i j hij => ?_⟩
  have h := (orthonormal_perpV x).2 (he.ne hij)
  simp only [perpV, hy] at h
  rwa [y.inner_map_map] at h

end Sequence

/-- `Uⁿ` for `U = ℝ^∞`. -/
abbrev PInfty (n : ℕ) := PiLp 2 fun _ : Fin n => realInfty

/-- The inner product of `(ℝ^∞)ⁿ` (instance shortcut). -/
instance (n : ℕ) : InnerProductSpace ℝ (PInfty n) := PiLp.innerProductSpace _

/-- The basis `(0, …, eᵢ, …, 0)` (slot `j`) of `(ℝ^∞)ⁿ`. -/
def basisP (n : ℕ) : Module.Basis (Σ _ : Fin n, ℕ) ℝ (PInfty n) :=
  (Pi.basis fun _ : Fin n => basisInfty).map (WithLp.linearEquiv 2 ℝ (Fin n → realInfty)).symm

theorem basisP_apply (n : ℕ) (p : Σ _ : Fin n, ℕ) :
    basisP n p = PiLp.single 2 p.1 (basisInfty p.2) := by
  ext l
  simp [basisP, Pi.basis_apply]

theorem inner_single_single (n : ℕ) (j k : Fin n) (a b : realInfty) :
    inner ℝ (PiLp.single 2 j a : PInfty n) (PiLp.single 2 k b) =
      if j = k then inner ℝ a b else 0 := by
  rw [PiLp.inner_apply]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = j
    · subst hl; simp [Ne.symm h]
    · simp [hl]

theorem orthonormal_basisP (n : ℕ) : Orthonormal ℝ (basisP n) := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, i⟩ ⟨k, l⟩
  rw [basisP_apply, basisP_apply, inner_single_single]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, orthonormal_iff_ite.1 orthonormal_basisInfty]
    simp
  · rw [if_neg h, if_neg fun h' => h (congrArg Sigma.fst h')]

/-- The point of `ℒ(n)` sending the basis vector `(0, …, eᵢ, …, 0)` (slot `j`) to `v(j, i)`, for an
orthonormal family `v`. -/
def isoP {n : ℕ} (v : (Σ _ : Fin n, ℕ) → realInfty) (hv : Orthonormal ℝ v) :
    PInfty n →ₗᵢ[ℝ] realInfty :=
  ((basisP n).constr ℝ v).isometryOfOrthonormal (orthonormal_basisP n)
    (by simpa [Function.comp_def, Module.Basis.constr_basis] using hv)

theorem isoP_single {n : ℕ} (v : (Σ _ : Fin n, ℕ) → realInfty) (hv : Orthonormal ℝ v)
    (j : Fin n) (i : ℕ) :
    isoP v hv (PiLp.single 2 j (basisInfty i)) = v ⟨j, i⟩ := by
  rw [show (PiLp.single 2 j (basisInfty i) : PInfty n) = basisP n ⟨j, i⟩ from
    (basisP_apply n ⟨j, i⟩).symm]
  simp [isoP, LinearMap.coe_isometryOfOrthonormal, Module.Basis.constr_basis]

/-- The inclusion of slot `j`, `U → Uⁿ`. -/
def slot {n : ℕ} (j : Fin n) : realInfty →ₗᵢ[ℝ] PInfty n where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin n → realInfty)).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : Fin n => realInfty) j
  norm_map' u := by
    change ‖PiLp.single (β := fun _ : Fin n => realInfty) 2 j u‖ = ‖u‖
    exact PiLp.norm_single 2 (fun _ : Fin n => realInfty) j u

theorem slot_apply {n : ℕ} (j : Fin n) (u : realInfty) :
    slot j u = PiLp.single (β := fun _ : Fin n => realInfty) 2 j u := rfl

end Hopkins

section Inhabitants

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The isometry `U → U¹`, `u ↦ (u)`. -/
def diagOne : U →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 1 => U where
  toFun u := toLp 2 fun _ => u
  map_add' _ _ := PiLp.ext fun _ => by simp only [PiLp.add_apply]
  map_smul' _ _ := PiLp.ext fun _ => by simp only [RingHom.id_apply, PiLp.smul_apply]
  norm_map' u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_eq_of_L2, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul,
      norm_nonneg, Real.sqrt_sq]

end Inhabitants

end CoordinateFree.RigidUnitsSanity
