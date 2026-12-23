import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Momentum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The irreducible representations of the chiral algebra of a lattice

Every irreducible representation with a highest weight vector and finite-dimensional weight spaces
is isomorphic to a sector.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable {N : ℕ}

/-- A property of vectors of a sector may be checked on the momenta and the oscillators. -/
theorem sector_le_of_single_one_mem {k : ZMod (2 * N)} {U : Submodule ℂ FockSum}
    (h1 : ∀ j : ℤ, (j : ZMod (2 * N)) = k → Finsupp.single j 1 ∈ U)
    (hU : ∀ n, ∀ x ∈ sector N k, x ∈ U → currentMode (root N) n x ∈ U) : sector N k ≤ U :=
  sector_le N fun j hj g => by
    have h := eq_top_of_mode_mem (j / root N) (W := U.comap (Finsupp.lsingle j)) (h1 j hj)
      fun n g hg => by
        rw [Submodule.mem_comap, Finsupp.lsingle_apply, ← currentMode_single]
        exact hU n _ (hj ▸ single_mem_sector N j g) hg
    have h' : g ∈ U.comap (Finsupp.lsingle j) := h ▸ Submodule.mem_top
    exact h'

variable [NeZero N] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {YM : sector N 0 →ₗ[ℂ] VertexOperator ℂ M}

/-- The map from a sector to a representation given by a vector of the right momentum. -/
theorem HasMomentum.exists_intertwiner (hM : (latticeAlgebra N).IsRepresentation YM) {s : ℤ} {v : M}
    (hv : HasMomentum YM (s / root N) v) : ∃ f : FockSum →ₗ[ℂ] M, f (Finsupp.single s 1) = v ∧
      ∀ (a : sector N 0) n, ∀ x ∈ sector N s,
        f (ncoeff (stateField N a) n x) = ncoeff (YM a) n (f x) := by
  obtain ⟨φ, hφ⟩ := exists_algHom (fun j : ℕ => ncoeff (YM (currentState N)) (-1 - j)) fun i j =>
    LinearMap.ext fun x => by
      rw [Module.End.mul_apply, Module.End.mul_apply, current_commutator hM, if_neg (by omega),
        add_zero]
  let w : ℤ → M := fun j =>
    ncoeff (YM (vertexState N ((j - s) / (2 * N)))) (-((j - s) / (2 * N)) * s - 1) v
  let f : FockSum →ₗ[ℂ] M := Finsupp.lsum ℂ fun j => LinearMap.applyₗ (w j) ∘ₗ φ.toLinearMap
  have hf : ∀ j g, f (Finsupp.single j g) = φ g (w j) := fun j g => by
    rw [Finsupp.lsum_single]
    rfl
  have hw : ∀ i : ℤ, w (s + 2 * N * i) = ncoeff (YM (vertexState N i)) (-i * s - 1) v := fun i => by
    simp only [w]
    rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (two_mul_ne_zero' N)]
  have hj : ∀ j : ℤ, (j : ZMod (2 * N)) = s → ∃ i, j = s + 2 * N * i := fun j hj => by
    obtain ⟨i, hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub s j (2 * N)).1 hj.symm
    exact ⟨i, by push_cast at hi; linarith⟩
  have hJ : ∀ n, ∀ x ∈ sector N s,
      f (currentMode (root N) n x) = ncoeff (YM (currentState N)) n (f x) := fun n =>
    sector_le N (U := LinearMap.eqLocus (f ∘ₗ currentMode (root N) n)
      (ncoeff (YM (currentState N)) n ∘ₗ f)) fun j hjs g => by
        obtain ⟨i, rfl⟩ := hj j hjs
        rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, currentMode_single,
          hf, hf, hw, (hv.vertex hM i).map_mode hM hφ]
  have hN := two_mul_ne_zero' N
  have hE_mem : ∀ k n : ℤ, ∀ x ∈ sector N s,
      vertexMode (root N) (2 * N) (2 * N * k) n x ∈ sector N s := fun k n x hx => by
    have h := ncoeff_stateField_mem_of_mem_zero N (vertexState N k).2 n x hx
    rwa [vertexState, stateField_single_one, ncoeff_vertexField] at h
  have hE : ∀ k n : ℤ, ∀ x ∈ sector N s, f (vertexMode (root N) (2 * N) (2 * N * k) n x) =
      ncoeff (YM (vertexState N k)) n (f x) := fun k n x hx => by
    have h := sector_le_of_single_one_mem (U := ⨅ n : ℤ, LinearMap.eqLocus
      (f ∘ₗ vertexMode (root N) (2 * N) (2 * N * k) n) (ncoeff (YM (vertexState N k)) n ∘ₗ f))
      (fun j hjs => ?_) (fun m x hx hxU => ?_) hx
    · exact (Submodule.mem_iInf _).1 h n
    · obtain ⟨i, rfl⟩ := hj j hjs
      refine (Submodule.mem_iInf _).2 fun n => ?_
      rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, vertexMode_single,
        cocycle, if_pos (dvd_mul_right _ _), one_smul, hf, hf, hw, map_one φ, Module.End.one_apply,
        intCast_div_root, mul_assoc _ k (s + 2 * N * i), Int.mul_ediv_cancel_left _ hN]
      rcases le_or_gt (-k * (s + 2 * N * i)) n with hn | hn
      · rw [expMode_one_of_neg _ (by linarith), map_zero, LinearMap.zero_apply,
          (hv.vertex hM i).vertex_eq_zero hM hn]
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, -n - 1 - k * (s + 2 * N * i) = p :=
          Int.eq_ofNat_of_zero_le (by linarith)
        rw [hp, expMode_one, show n = -k * (s + 2 * N * i) - 1 - p by linarith,
          (hv.vertex hM i).vertex_eq hM hφ, hv.vertex_vertex hM, ← hw]
        congr 2
        ring
    · refine (Submodule.mem_iInf _).2 fun n => ?_
      have hx' := fun n => (Submodule.mem_iInf _).1 hxU n
      simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply] at hx' ⊢
      rw [vertexMode_currentMode, map_sub, map_smul, hJ _ _ (hE_mem k n x hx), hx', hx', hJ _ _ hx,
        vertex_current hM, intCast_div_root]
  refine ⟨f, ?_, fun a => ?_⟩
  · have h := hw 0
    rw [mul_zero, add_zero, neg_zero, zero_mul, zero_sub, vertexState_zero, hM.1, if_pos rfl] at h
    rw [hf, map_one φ, h]
    rfl
  let U : Submodule ℂ (sector N 0) :=
    { carrier := {a | ∀ n, ∀ x ∈ sector N s,
        f (ncoeff (stateField N a) n x) = ncoeff (YM a) n (f x)}
      add_mem' := fun {a b} ha hb n x hx => by
        rw [Submodule.coe_add, map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply,
          LinearMap.add_apply, LinearMap.add_apply, map_add, ha n x hx, hb n x hx]
      zero_mem' := fun n x hx => by simp
      smul_mem' := fun c a ha n x hx => by
        rw [Submodule.coe_smul, map_smul, map_smul, map_smul, map_smul, Pi.smul_apply,
          Pi.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ha n x hx] }
  have hU : sector N 0 ≤ U.map (sector N 0).subtype := by
    refine sector_le_of_single_one_mem (fun j hj => ?_) fun m x _ hx => ?_
    · obtain ⟨i, rfl⟩ := exists_eq_of_cast_eq_zero N hj
      refine ⟨vertexState N i, fun n x hx => ?_, rfl⟩
      rw [← hE i n x hx, vertexState, stateField_single_one, ncoeff_vertexField]
    · obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨ncoeff (action N 0 (currentState N)) m a, fun n x hx => ?_,
        coe_ncoeff_action_currentState N 0 m a⟩
      rw [coe_ncoeff_action, stateField_ncoeff, ← field_latticeAlgebra, field_ncoeff hM.2,
        ncoeff_product, ncoeff_product]
      refine map_commutatorExpansion (ncoeff_stateField_mem_of_mem_zero N (currentState N).2)
        (ncoeff_stateField_mem_of_mem_zero N a.2) (fun n x hx => ?_) ha _ _ _ hx
      rw [← hJ n x hx, currentState, stateField_current, ncoeff_currentField]
  obtain ⟨b, hb, hba⟩ := hU a.2
  rw [← Subtype.ext hba]
  exact hb

theorem ncoeff_currentState_conformalVector : ncoeff ((latticeAlgebra N).field (currentState N)) 0
    (latticeAlgebra N).conformalVector = 0 := by
  refine Subtype.ext ?_
  rw [field_latticeAlgebra, coe_ncoeff_action_currentState, ← Nat.cast_zero]
  exact (currentMode_conformal N 0).trans (if_neg zero_ne_one)

theorem ncoeff_conformalVector_currentState :
    ncoeff ((latticeAlgebra N).field (latticeAlgebra N).conformalVector) 1 (currentState N) =
      ((1 : ℕ) : ℂ) • currentState N := by
  have h : Finsupp.single 0 (X 0) = currentMode (root N) (-1) vacuum := by
    rw [currentMode_vacuum, mode_neg_one_one]
  refine Subtype.ext ?_
  rw [field_latticeAlgebra, coe_ncoeff_action_conformalVector, Nat.cast_one, one_smul]
  change ncoeff (stateField N conformal) 1 (Finsupp.single 0 (X 0)) = Finsupp.single 0 (X 0)
  rw [h, ncoeff_conformal_currentMode, ncoeff_stateField_vacuum N _ zero_le_one, map_zero, zero_sub,
    neg_smul, neg_neg, one_smul]
  rfl

/-- A representation with a highest weight vector and finite-dimensional weight spaces has a vector
of definite momentum. -/
theorem exists_hasMomentum (hM : (latticeAlgebra N).IsRepresentation YM)
    (hfin : ∀ μ : ℂ, FiniteDimensional ℂ
      (Module.End.eigenspace (ncoeff (YM (latticeAlgebra N).conformalVector) 1) μ))
    (hhw : ∃ x h, (latticeAlgebra N).IsHighestWeightVector YM x h) :
    ∃ x, ∃ v ≠ 0, HasMomentum YM x v := by
  obtain ⟨u, h, hu0, hu, hpos⟩ := hhw
  let W : Submodule ℂ M :=
    Module.End.eigenspace (ncoeff (YM (latticeAlgebra N).conformalVector) 1) h ⊓
      ⨅ n : {n : ℤ // 0 < n}, LinearMap.ker (ncoeff (YM (currentState N)) n)
  have hW : ∀ v, v ∈ W ↔ ncoeff (YM (latticeAlgebra N).conformalVector) 1 v = h • v ∧
      ∀ n : ℤ, 0 < n → ncoeff (YM (currentState N)) n v = 0 := fun v => by
    simp [W]
  have hJ : ∀ v ∈ W, ncoeff (YM (currentState N)) 0 v ∈ W := fun v hv => by
    rw [hW] at hv ⊢
    refine ⟨?_, fun n hn => ?_⟩
    · have h1 := ncoeff_ncoeff hM.2 (currentState N) (latticeAlgebra N).conformalVector 0 1 v
      rw [finsum_eq_single _ 0 fun j hj => by
          rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul],
        Nat.cast_zero, ncoeff_currentState_conformalVector, map_zero, map_zero, Pi.zero_apply,
        LinearMap.zero_apply, smul_zero, add_zero, hv.1, map_smul] at h1
      exact h1.symm
    · rw [current_commutator hM, hv.2 n hn, map_zero, add_zero, if_neg hn.ne', add_zero]
  have huW : u ∈ W := (hW u).2 ⟨hu, fun n hn => by
    have h1 := hpos (currentState N) 1 ?_ n hn
    · rwa [Nat.cast_one, add_sub_cancel_right] at h1
    · exact ncoeff_conformalVector_currentState⟩
  have := hfin h
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le inf_le_left
  have : Nontrivial W := ⟨⟨u, huW⟩, 0, fun h => hu0 (congrArg Subtype.val h)⟩
  obtain ⟨x, hx⟩ := Module.End.exists_eigenvalue ((ncoeff (YM (currentState N)) 0).restrict hJ)
  obtain ⟨v, hv, hv0⟩ := hx.exists_hasEigenvector
  refine ⟨x, v, fun h => hv0 (Subtype.ext h), ?_, ((hW v).1 v.2).2⟩
  exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv)

/-- Every irreducible representation with a highest weight vector and finite-dimensional weight
spaces is isomorphic to a sector. -/
theorem exists_equiv_sector (hM : (latticeAlgebra N).IsRepresentation YM)
    (hirr : ChiralAlgebra.IsIrreducible YM)
    (hfin : ∀ μ : ℂ, FiniteDimensional ℂ
      (Module.End.eigenspace (ncoeff (YM (latticeAlgebra N).conformalVector) 1) μ))
    (hhw : ∃ x h, (latticeAlgebra N).IsHighestWeightVector YM x h) :
    ∃ (k : ZMod (2 * N)) (f : M ≃ₗ[ℂ] sector N k), ∀ (a : sector N 0) (n : ℤ),
      f.toLinearMap ∘ₗ ncoeff (YM a) n = ncoeff (action N k a) n ∘ₗ f.toLinearMap := by
  obtain ⟨x, v, hv0, hv⟩ := exists_hasMomentum hM hfin hhw
  obtain ⟨s, rfl⟩ := hv.exists_int hM hv0
  obtain ⟨f, hfv, hf⟩ := hv.exists_intertwiner hM
  let g : sector N s →ₗ[ℂ] M := f ∘ₗ (sector N s).subtype
  have hg : ∀ a n x, g (ncoeff (action N s a) n x) = ncoeff (YM a) n (g x) := fun a n x => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_ncoeff_action, hf a n x x.2]
    rfl
  have hgv : g ⟨_, single_mem_sector N s 1⟩ = v := hfv
  have hker : LinearMap.ker g = ⊥ :=
    ((isIrreducible_action N s).2 (LinearMap.ker g) fun a n x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hg, hx, map_zero]).resolve_right fun h => hv0 (by
        rw [← hgv, ← LinearMap.mem_ker, h]
        exact Submodule.mem_top)
  have hrange : LinearMap.range g = ⊤ :=
    (hirr.2 (LinearMap.range g) fun a n x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨_, hg a n y⟩).resolve_left fun h => hv0 (by
        rw [← Submodule.mem_bot ℂ, ← h, ← hgv]
        exact ⟨_, rfl⟩)
  let e := LinearEquiv.ofBijective g ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩
  refine ⟨s, e.symm, fun a n => LinearMap.ext fun y => e.injective ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]
  exact (hg a n x).symm

end ComplementaryLemmas.LatticeBoson
