import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Lemmas.Lie.PresentationLift
import Canon.Lemmas.Virasoro.BosonVertex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.ValMinAbs

/-!
# The chiral boson with half-integral momenta

The sum of the Fock spaces of one free boson for the momenta `j / 2`, with `j` an integer, is a
space of states of central charge `1`. It splits into four sectors, by the class of `j` modulo `4`,
and the vertex operator of charge `k / 2` is a primary field of weight `k² / 8` that leads from the
sector of `j` to that of `j + k`.
-/

open Finsupp MvPolynomial Virasoro.Oscillator

noncomputable section

namespace ComplementaryLemmas.BulkEdge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The states of a chiral boson with the momenta `j / 2`. -/
abbrev States : Type := ℤ →₀ Fock

/-- The representation of the Virasoro algebra on the Fock space of the momentum `μ`. -/
def fockRep (μ : ℂ) : VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Fock :=
  FreeLieAlgebra.liftQuot VirasoroAlgebra.relations (fun o : Option ℤ => o.elim 1 (L μ)) <| by
    rintro _ (⟨p, rfl⟩ | ⟨n, rfl⟩)
    · exact freeRep_relator μ p.1 p.2
    · exact freeRep_central μ n

theorem fockRep_L (μ : ℂ) (n : ℤ) : fockRep μ (VirasoroAlgebra.L n) = L μ n :=
  FreeLieAlgebra.liftQuot_mk_of _ _ _ _

theorem fockRep_C (μ : ℂ) : fockRep μ VirasoroAlgebra.C = 1 :=
  FreeLieAlgebra.liftQuot_mk_of _ _ _ _

/-- The operators on the summands give an operator on the sum. -/
def onSummands (T : ℤ → Module.End ℂ Fock) : Module.End ℂ States :=
  lsum ℂ fun j => lsingle j ∘ₗ T j

theorem onSummands_single (T : ℤ → Module.End ℂ Fock) (j : ℤ) (f : Fock) :
    onSummands T (single j f) = single j (T j f) := by
  rw [onSummands, lsum_single]
  rfl

theorem end_ext {S T : Module.End ℂ States} (h : ∀ j f, S (single j f) = T (single j f)) :
    S = T :=
  lhom_ext h

/-- The representation of the Virasoro algebra on the states. -/
def virasoro : VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ States where
  toFun x := onSummands fun j => fockRep (j / 2) x
  map_add' x y := end_ext fun j f => by simp [onSummands_single]
  map_smul' c x := end_ext fun j f => by simp [onSummands_single]
  map_lie' {x y} := end_ext fun j f => by
    simp only [onSummands_single, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_apply, single_sub]

theorem virasoro_C : virasoro VirasoroAlgebra.C = 1 :=
  end_ext fun j f => (onSummands_single _ j f).trans (by rw [fockRep_C]; rfl)

theorem virasoro_single (x : VirasoroAlgebra) (j : ℤ) (f : Fock) :
    virasoro x (single j f) = single j (fockRep (j / 2) x f) :=
  onSummands_single _ j f

theorem virasoro_apply (x : VirasoroAlgebra) (v : States) (j : ℤ) :
    virasoro x v j = fockRep (j / 2) x (v j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, map_add]
  | single i f =>
    rw [virasoro_single]
    rcases eq_or_ne i j with rfl | h
    · rw [single_eq_same, single_eq_same]
    · rw [single_eq_of_ne' h, single_eq_of_ne' h, map_zero]

/-- The sector of a class modulo `4`. -/
def sector (a : ZMod 4) : Submodule ℂ States := supported Fock ℂ {j : ℤ | (j : ZMod 4) = a}

theorem mem_sector {a : ZMod 4} {v : States} :
    v ∈ sector a ↔ ∀ j, v j ≠ 0 → (j : ZMod 4) = a := by
  simp [sector, mem_supported, Set.subset_def]

theorem single_mem_sector (j : ℤ) (f : Fock) : single j f ∈ sector j :=
  single_mem_supported ℂ f rfl

theorem virasoro_mem_sector {a : ZMod 4} (x : VirasoroAlgebra) {v : States} (hv : v ∈ sector a) :
    virasoro x v ∈ sector a :=
  mem_sector.2 fun j hj => mem_sector.1 hv j fun h => hj (by rw [virasoro_apply, h, map_zero])

section Sum

variable {ι : Type*} [DecidableEq ι] (e : ι ≃ ZMod 4)

/-- The states are the direct sum of the sectors. -/
theorem isInternal_sector : DirectSum.IsInternal fun i => sector (e i) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun i => ?_, ?_⟩
  · have h : ⨆ k, ⨆ _ : k ≠ i, sector (e k) ≤ supported Fock ℂ {j : ℤ | (j : ZMod 4) = e i}ᶜ :=
      iSup₂_le fun k hk => supported_mono fun j hj h => hk (e.injective (hj.symm.trans h))
    exact (disjoint_supported_supported disjoint_compl_right).mono_right h
  · refine (Submodule.eq_top_iff').2 fun v => ?_
    induction v using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add v w hv hw => exact Submodule.add_mem _ hv hw
    | single j f =>
      refine Submodule.mem_iSup_of_mem (e.symm j) ?_
      rw [Equiv.apply_symm_apply]
      exact single_mem_sector j f

/-- The components of a state of one sector. -/
theorem component_eq (h : DirectSum.IsInternal fun i => sector (e i)) {i : ι} {v : States}
    (hv : v ∈ sector (e i)) : (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun i => sector (e i)) h).symm v =
        DirectSum.of (fun i => sector (e i)) i ⟨v, hv⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_of (fun i => sector (e i)) i ⟨v, hv⟩).symm

end Sum

/-- The vertex operator of charge `k / 2`: the coefficient of `z ^ s`. -/
def vertex (k : ℤ) (s : ℝ) : Module.End ℂ States :=
  lsum ℂ fun j => if Int.fract (s - k * j / 4) = 0 then
    lsingle (j + k) ∘ₗ vertexCoeff (k / 2) ⌊s - k * j / 4⌋ else 0

theorem vertex_single_of_eq {k j i : ℤ} {s : ℝ} (h : s = i + k * j / 4) (f : Fock) :
    vertex k s (single j f) = single (j + k) (vertexCoeff (k / 2) i f) := by
  rw [vertex, lsum_single, h, add_sub_cancel_right, Int.fract_intCast, if_pos rfl,
    Int.floor_intCast]
  rfl

theorem vertex_single_of_ne {k j : ℤ} {s : ℝ} (h : ∀ i : ℤ, s ≠ i + k * j / 4) (f : Fock) :
    vertex k s (single j f) = 0 := by
  rw [vertex, lsum_single, if_neg fun h0 => ?_, LinearMap.zero_apply]
  obtain ⟨i, hi⟩ := Int.fract_eq_zero_iff.1 h0
  exact h i (by rw [hi, sub_add_cancel])

/-- The vertex operator of charge `k / 2` is a primary field of weight `k ^ 2 / 8`. -/
theorem isPrimary_vertex (k m : ℤ) (s : ℝ) :
    virasoro (VirasoroAlgebra.L m) * vertex k s - vertex k s * virasoro (VirasoroAlgebra.L m) =
      ((s - m + (k : ℝ) ^ 2 / 8 * (m + 1) : ℝ) : ℂ) • vertex k (s - m) := by
  refine end_ext fun j f => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    virasoro_single, fockRep_L]
  by_cases h : ∃ i : ℤ, s = i + k * j / 4
  · obtain ⟨i, h⟩ := h
    have h' : s - m = (i - m : ℤ) + k * j / 4 := by
      rw [h]
      push_cast
      ring
    rw [vertex_single_of_eq h, vertex_single_of_eq h, vertex_single_of_eq h', virasoro_single,
      fockRep_L, ← single_sub, smul_single, h]
    have hL := L_vertexCoeff (k / 2) (j / 2) m i f
    rw [← add_div, ← Int.cast_add] at hL
    rw [hL]
    congr 2
    push_cast
    ring
  · rw [not_exists] at h
    have h' : ∀ i : ℤ, s - m ≠ i + k * j / 4 := fun i hi => h (i + m) (by
      push_cast
      linarith)
    rw [vertex_single_of_ne h, vertex_single_of_ne h, vertex_single_of_ne h', map_zero, sub_zero,
      smul_zero]

/-- The vertex operator of charge `k / 2` on the lowest states. -/
theorem vertex_single_one (k j : ℤ) : vertex k (k * j / 4) (single j 1) = single (j + k) 1 := by
  rw [vertex_single_of_eq (i := 0) (by rw [Int.cast_zero, zero_add]), vertexCoeff_one,
    creationCoeff_zero]

/-- The vertex operator of charge `k / 2` moves the sectors by `k`. -/
theorem vertex_mem_sector {b : ZMod 4} (k : ℤ) (s : ℝ) {v : States} (hv : v ∈ sector b) :
    vertex k s v ∈ sector (b + k) := by
  rw [← v.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun j hj => ?_
  dsimp only
  rw [← mem_sector.1 hv j (Finsupp.mem_support_iff.1 hj), ← Int.cast_add]
  by_cases h : ∃ i : ℤ, s = i + k * j / 4
  · obtain ⟨i, h⟩ := h
    rw [vertex_single_of_eq h]
    exact single_mem_sector _ _
  · rw [vertex_single_of_ne (not_exists.1 h)]
    exact Submodule.zero_mem _

/-- In the sector of `b` the energies lie in `b ^ 2 / 8 + ℤ`. -/
theorem exists_int_of_apply_eq {b : ZMod 4} {v : States} (hv : v ∈ sector b) (h0 : v ≠ 0) {μ : ℂ}
    (h : virasoro (VirasoroAlgebra.L 0) v = μ • v) :
    ∃ k : ℤ, μ = ((b.valMinAbs : ℝ) ^ 2 / 8 : ℝ) + k := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hj
  have h1 := congrArg (coeff s) (DFunLike.congr_fun h j)
  rw [virasoro_apply, fockRep_L, L_zero, LinearMap.add_apply, coeff_add, Derivation.coeFn_coe,
    coeff_D_zero, LinearMap.smul_apply, Module.End.one_apply, coeff_smul, Finsupp.smul_apply,
    coeff_smul, smul_eq_mul, smul_eq_mul, ← add_mul] at h1
  obtain ⟨t, ht⟩ : ∃ t : ℤ, j = b.valMinAbs + 4 * t := by
    have h2 : ((j - b.valMinAbs : ℤ) : ZMod 4) = 0 := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs, mem_sector.1 hv j hj, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h2
    exact ⟨t, by linear_combination ht⟩
  refine ⟨level s + b.valMinAbs * t + 2 * t ^ 2, ?_⟩
  rw [← mul_right_cancel₀ hs h1, ht]
  push_cast
  ring

/-- The energies are not negative and the states with a definite energy span. -/
theorem iSup_eigenspace_eq_top : ⨆ μ : NNReal,
    Module.End.eigenspace (virasoro (VirasoroAlgebra.L 0)) ((μ : ℝ) : ℂ) = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add v w hv hw => exact Submodule.add_mem _ hv hw
  | single j f =>
    induction f using MvPolynomial.induction_on' with
    | monomial s c =>
      refine Submodule.mem_iSup_of_mem ⟨(level s : ℝ) + (j : ℝ) ^ 2 / 8, by positivity⟩
        (Module.End.mem_eigenspace_iff.2 ?_)
      rw [virasoro_single, fockRep_L, show monomial s c = c • monomial s (1 : ℂ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, L_zero_monomial, smul_comm, smul_single]
      refine congrArg (fun x : ℂ => single j (x • c • monomial s (1 : ℂ))) ?_
      change _ = (((level s : ℝ) + (j : ℝ) ^ 2 / 8 : ℝ) : ℂ)
      push_cast
      ring
    | add f g hf hg => rw [single_add]; exact Submodule.add_mem _ hf hg

/-- The lowest state of momentum zero is a vacuum. -/
theorem virasoro_vacuum {n : ℤ} (hn : -1 ≤ n) :
    virasoro (VirasoroAlgebra.L n) (single 0 1) = 0 := by
  rw [virasoro_single, fockRep_L, Int.cast_zero, zero_div]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [show n = -1 by omega, L_neg_one_apply_one, zero_smul, single_zero]
  · rw [L_zero_apply_one, zero_pow two_ne_zero, zero_div, zero_smul, single_zero]
  · rw [L_apply_one_of_pos 0 h, single_zero]

theorem vertex_zero_single (k : ℤ) : vertex k 0 (single 0 1) = single k 1 := by
  have h := vertex_single_one k 0
  rwa [Int.cast_zero, mul_zero, zero_div, zero_add] at h

theorem vertex_ne_zero (k : ℤ) : vertex k ≠ 0 := fun h => by
  have h1 := vertex_zero_single k
  rw [h, Pi.zero_apply, LinearMap.zero_apply, eq_comm, single_eq_zero] at h1
  exact one_ne_zero h1

/-- The vertex operators of different charges are different. -/
theorem vertex_injective : Function.Injective vertex := fun k l h => by
  have h1 := vertex_zero_single k
  rw [h, vertex_zero_single, single_left_inj one_ne_zero] at h1
  exact h1.symm

/-- The vertex operator of charge `a` leads from the sector of `b` to that of `a + b` alone. -/
theorem exists_component_ne_zero_iff {ι : Type*} [DecidableEq ι] (e : ι ≃ ZMod 4)
    (h : DirectSum.IsInternal fun i => sector (e i)) (a b c : ι) :
    (∃ s : ℝ, ∃ v ∈ sector (e b), (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun i => sector (e i)) h).symm
        (vertex (e a).valMinAbs s v) c ≠ 0) ↔ e c = e a + e b := by
  have hk : e b + ((e a).valMinAbs : ℤ) = e (e.symm (e a + e b)) := by
    rw [ZMod.coe_valMinAbs, Equiv.apply_symm_apply, add_comm]
  constructor
  · rintro ⟨s, v, hv, hc⟩
    have h1 := vertex_mem_sector (e a).valMinAbs s hv
    rw [hk] at h1
    rw [component_eq e h h1] at hc
    by_contra hne
    exact hc (DirectSum.of_eq_of_ne _ _ _ fun h2 => hne (by rw [h2, Equiv.apply_symm_apply]))
  · intro hc
    have h1 := single_mem_sector (e b).valMinAbs 1
    rw [ZMod.coe_valMinAbs] at h1
    have h2 := vertex_mem_sector (e a).valMinAbs ((e a).valMinAbs * (e b).valMinAbs / 4) h1
    rw [hk, ← hc, Equiv.symm_apply_apply] at h2
    refine ⟨(e a).valMinAbs * (e b).valMinAbs / 4, _, h1, ?_⟩
    rw [component_eq e h h2, DirectSum.of_eq_same, Ne, Submodule.mk_eq_zero, vertex_single_one,
      single_eq_zero]
    exact one_ne_zero

end ComplementaryLemmas.BulkEdge
