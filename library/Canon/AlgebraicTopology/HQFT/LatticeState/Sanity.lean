import Canon.AlgebraicTopology.HQFT.LatticeState
import Canon.Lemmas.ComplementaryLemmas.HQFT.BlockSum
import Canon.RingTheory.GradedAlgebra.NonDegenerate.Sanity
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

open Set Topology
open Topology.CWComplex HQFT
open scoped Manifold
open scoped TensorProduct DirectSum

universe u v

namespace LatticeStateSanity

variable {π K L : Type*} [Group π]
  [CommRing K] [Ring L] [Algebra K L]
  {𝒜 : π → Submodule K L}

/-- Characterisation: `ψα (1) = Σᵢ pᵢ 1 qᵢ = b̂α`. -/
theorem conjHom_one_eq_canonicalTrace [Finite π]
    (nd : IsNonDegenerateAlgebra 𝒜) (γ : π) : nd.conjHom γ 1 = nd.canonicalTrace γ := by
  unfold IsNonDegenerateAlgebra.canonicalTrace IsNonDegenerateAlgebra.conjHom
  generalize nd.canonicalElement γ = b
  induction b using TensorProduct.induction_on with
  | zero => simp only [LinearMap.zero_apply, map_zero]
  | tmul l m =>
    simp only [LinearMap.compl₁₂_apply, LinearMap.llcomp_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', TensorProduct.lift.tmul, TensorProduct.map_tmul, one_mul]
  | add b₁ b₂ ih₁ ih₂ =>
    simp only [LinearMap.add_apply, map_add]
    rw [ih₁, ih₂]

/-- Characterisation: `b̂α = Σᵢ pᵢ qᵢ` lies in `L₁` (`pᵢ ∈ Lα`, `qᵢ ∈ L_{α⁻¹}`). -/
theorem canonicalTrace_mem [Finite π]
    (nd : IsNonDegenerateAlgebra 𝒜) (γ : π) : nd.canonicalTrace γ ∈ 𝒜 1 := by
  rw [IsNonDegenerateAlgebra.canonicalTrace]
  generalize nd.canonicalElement γ = b
  induction b using TensorProduct.induction_on with
  | zero => simp only [Submodule.zero_mem, map_zero]
  | tmul l m =>
    have hlm := nd.toIsGroupGradedAlgebra.mul_mem l.2 m.2
    simp only [mul_inv_cancel] at hlm
    simpa only [LinearMap.mul_apply', Submodule.coe_subtype, TensorProduct.lift.tmul,
      TensorProduct.map_tmul] using hlm
  | add b₁ b₂ ih₁ ih₂ =>
    simp only [map_add]
    exact Submodule.add_mem _ ih₁ ih₂

section Enriched

variable {X : Type*} [TopologicalSpace X]
  {C : Set X} [CWComplex C]
  {G : Type*} [Group G] {B : BaseVertices C}

/-- The induced assignment at an oriented edge. -/
theorem induced_apply (p : EnrichedPiSystem C G B) (e : OrientedEdge C) :
    p.induced e =
      (p.extension : vertices C → G) e.src * p.system e *
        ((p.extension : vertices C → G) e.tgt)⁻¹ :=
  rfl

open scoped Classical in
/-- The extension of `ω` by `1`. -/
theorem extension_apply (p : EnrichedPiSystem C G B) (x : vertices C) :
    (p.extension : vertices C → G) x =
      if hx : x ∈ B then p.ω ⟨x, hx⟩ else 1 :=
  rfl

/-- For `ω = 1`, `ωg = g`. -/
theorem induced_of_ω_eq_one (p : EnrichedPiSystem C G B) (hp : p.ω = 1) :
    p.induced = ⇑p.system := by
  have hext : ∀ x : vertices C, (p.extension : vertices C → G) x = 1 := by
    intro x
    rw [extension_apply]
    simp only [hp, Pi.one_apply, dite_eq_ite, ite_self]
  funext e
  rw [induced_apply, hext, hext, one_mul, inv_one, mul_one]

/-- Characterisation: if only the initial vertex `z = i_e` is a base vertex,
`(ωg)_e = ω(z) g_e` (`ω` enters on the left, at the initial vertex). -/
theorem induced_of_src_mem (p : EnrichedPiSystem C G B) (e : OrientedEdge C)
    (hin : e.src ∈ B) (hout : e.tgt ∉ B) :
    p.induced e = p.ω ⟨e.src, hin⟩ * p.system e := by
  refine (induced_apply p e).trans ?_
  rw [extension_apply, extension_apply, dif_pos hin, dif_neg hout, inv_one, mul_one]

/-- Characterisation: `(ωg)_{e⁻¹} = ((ωg)_e)⁻¹`, as for a π-system. -/
theorem induced_rev (p : EnrichedPiSystem C G B) (e : OrientedEdge C) :
    p.induced e.rev = (p.induced e)⁻¹ := by
  have hinv : p.system e.rev = (p.system e)⁻¹ := p.system.map_rev e
  have hstart : e.rev.src = e.tgt := rfl
  have hend : e.rev.tgt = e.src := by
    rcases e with ⟨c, d⟩
    simp only [OrientedEdge.rev, OrientedEdge.tgt, Bool.not_not]
  rw [induced_apply, induced_apply, hstart, hend, hinv]
  simp only [inv_inv, mul_inv_rev, mul_assoc]

/-- The traversal of an oriented edge at an interior time lies in the open edge. -/
theorem path_mem_openCell (e : OrientedEdge C) {t : unitInterval}
    (hlo : (0 : ℝ) < t) (hhi : (t : ℝ) < 1) :
    (e.path t : X) ∈ openCell 1 e.1 := by
  have hin : ∀ a : ℝ, 0 < a → a < 1 →
      (fun _ => 2 * a - 1 : Fin 1 → ℝ) ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
    intro a ha0 ha1
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro _
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  obtain ⟨c, d⟩ := e
  cases d
  · refine ⟨fun _ => 2 * ((unitInterval.symm t : unitInterval) : ℝ) - 1,
      hin ((unitInterval.symm t : unitInterval) : ℝ) ?_ ?_, rfl⟩
    · rw [unitInterval.coe_symm_eq]
      linarith
    · rw [unitInterval.coe_symm_eq]
      linarith
  · exact ⟨fun _ => 2 * (t : ℝ) - 1, hin (t : ℝ) hlo hhi, rfl⟩

/-- An oriented edge that is the image of `ε₀` under a map fixing every point has the
edge of `ε₀` (the reparametrised traversals meet in the open edge of both). -/
theorem fst_eq_of_isEdgeImage {f : X → X} (hf : ∀ x, f x = x)
    {e e' : OrientedEdge C} (him : IsEdgeImage f e e') :
    e.1 = e'.1 := by
  obtain ⟨ρ, -, hρ0, hρ1, hρ⟩ := him
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem : mid ∈ Icc (ρ 0) (ρ 1) := by
    rw [hρ0, hρ1]
    exact ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩
  -- a time at which the reparametrisation passes through the midpoint
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 ρ.continuous hmem
  have ht0 : t ≠ 0 := by
    intro heq
    rw [heq, hρ0] at ht
    have hreal := congrArg Subtype.val ht
    norm_num [mid] at hreal
  have ht1 : t ≠ 1 := by
    intro heq
    rw [heq, hρ1] at ht
    have hreal := congrArg Subtype.val ht
    norm_num [mid] at hreal
  have hlo : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun heq => ht0 (Subtype.ext heq.symm)
  have hhi : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun heq => ht1 (Subtype.ext heq)
  have hfst : (e.path t : X) ∈ openCell 1 e.1 := path_mem_openCell e hlo hhi
  have hsnd : (e.path t : X) ∈ openCell 1 e'.1 := by
    rw [hρ t, hf, ht]
    exact path_mem_openCell e' (by norm_num [mid]) (by norm_num [mid])
  -- distinct open edges are disjoint
  by_contra hdiff
  refine Set.disjoint_left.1
    (disjoint_openCell_of_ne (C := C) (n := 1) (m := 1) ?_) hfst hsnd
  simpa only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and] using hdiff

/-- An enriched π-system is determined by `ω` and `ωg`. -/
theorem enrichedPiSystem_eq_of_induced_eq {p q : EnrichedPiSystem C G B}
    (hbase : p.ω = q.ω) (hind : p.induced = q.induced) :
    p = q := by
  rcases p with ⟨a, m⟩
  rcases q with ⟨a', m'⟩
  obtain rfl : a = a' := hbase
  have hm : m = m' := by
    refine PiSystem.ext fun e => ?_
    have he := congrFun hind e
    simp only [EnrichedPiSystem.induced, HSMul.hSMul, SMul.smul] at he
    exact mul_left_cancel (mul_right_cancel he)
  rw [hm]

end Enriched

section GroupRingCenter

open NonDegenerateSanity

variable {k Γ : Type*} [Field k]
  [Group Γ] [Fintype Γ]

/-- The copairing of `k[Γ]` (`|Γ| ≠ 0` in `k`) is `Σ_g g ⊗ |Γ|⁻¹ g⁻¹`. -/
theorem groupRing_copairing (hcard : (Fintype.card Γ : k) ≠ 0)
    (nd : IsNonDegenerateAlgebra (MonoidAlgebra.grade k (A := k) Γ)) :
    nd.copairing =
      ∑ x : Γ, MonoidAlgebra.single x (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single x⁻¹ (1 / Fintype.card Γ : k) := by
  classical
  have := nd.isPerfPair
  let coord : Γ → Module.Dual k (MonoidAlgebra k Γ) :=
    fun x => (MonoidAlgebra.basis Γ k).coord x
  -- the dual basis, transported along the trace form
  have htransport : ∀ x : Γ, (LinearMap.flip
      nd.toIsGroupGradedAlgebra.regularTraceForm).toPerfPair.symm (coord x) =
        MonoidAlgebra.single x⁻¹ (1 / Fintype.card Γ : k) := by
    intro x
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply,
      show nd.toIsGroupGradedAlgebra = groupRing_isGroupGradedAlgebra Γ k from rfl,
      groupRing_regularTraceForm,
      MonoidAlgebra.coeff_mul_single_apply,
      one_mul, inv_inv]
    simp only [coord, Module.Basis.coord_apply, basis_repr]
    field_simp
  -- the identity as a tensor
  have hid : (dualTensorHomEquiv k (MonoidAlgebra k Γ) (MonoidAlgebra k Γ)).symm LinearMap.id =
      ∑ x : Γ, coord x ⊗ₜ[k] MonoidAlgebra.single x (1 : k) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun z => ?_
    have hz := (MonoidAlgebra.basis Γ k).sum_repr z
    simp only [MonoidAlgebra.basis_apply] at hz
    simp only [coord, dualTensorHomEquiv, dualTensorHom_apply, map_sum,
      LinearEquiv.ofBijective_apply, LinearMap.sum_apply, LinearMap.id_apply,
      Module.Basis.coord_apply]
    exact hz.symm
  rw [IsNonDegenerateAlgebra.copairing, hid]
  simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe, htransport,
    LinearMap.id_coe, id_eq, TensorProduct.comm_tmul]

/-- In `k[Γ]`, `ψα (a) = α a (|Γ|⁻¹ α⁻¹)`. -/
theorem groupRing_conjHom (hcard : (Fintype.card Γ : k) ≠ 0)
    (nd : IsNonDegenerateAlgebra (MonoidAlgebra.grade k (A := k) Γ))
    (γ : Γ) (z : MonoidAlgebra k Γ) :
    nd.conjHom γ z =
      MonoidAlgebra.single γ (1 : k) * z *
        MonoidAlgebra.single γ⁻¹ (1 / Fintype.card Γ : k) := by
  classical
  have hmem : ∀ (x : Γ) (t : k),
      MonoidAlgebra.single x t ∈ MonoidAlgebra.grade k (A := k) Γ x :=
    fun _ t => LinearMap.mem_range.2 ⟨t, rfl⟩
  have hpart : ∀ (y x : Γ) (t : k),
      (nd.toIsGroupGradedAlgebra.decompose y (MonoidAlgebra.single x t) :
        MonoidAlgebra k Γ) = if x = y then MonoidAlgebra.single x t else 0 := by
    intro y x t
    split_ifs with hxy
    · subst hxy
      rw [decompose_of_mem _ (hmem x t)]
    · rw [decompose_of_mem_ne _ hxy (hmem x t), Submodule.coe_zero]
  rw [IsNonDegenerateAlgebra.conjHom,
    IsNonDegenerateAlgebra.canonicalElement, groupRing_copairing hcard]
  simp only [hpart, inv_inj, map_sum, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.llcomp_apply, LinearMap.flip_apply, Submodule.subtype_apply,
    LinearMap.mul_apply', TensorProduct.map_tmul, TensorProduct.lift.tmul]
  -- only the summand at `γ` survives
  rw [Finset.sum_eq_single γ (fun x _ hx => by simp only [hx, ↓reduceIte, mul_zero])
    (fun hγ => absurd (Finset.mem_univ γ) hγ)]
  simp only [if_true, mul_assoc]

/-- In `k[Γ]`, `Ψβ` sends the family `g r` at `ω` (zero elsewhere) to the family
`ω' ↦ (ω'βω⁻¹) g (ω'βω⁻¹)⁻¹ (r / |Γ|)`. -/
theorem groupRing_centerMap_single [DecidableEq Γ]
    (hcard : (Fintype.card Γ : k) ≠ 0)
    (nd : IsNonDegenerateAlgebra (MonoidAlgebra.grade k (A := k) Γ))
    (β w w' x : Γ) (t : k) :
    nd.centerMap β (Pi.single w (MonoidAlgebra.single x t)) w' =
      MonoidAlgebra.single (w' * β * w⁻¹ * x * (w' * β * w⁻¹)⁻¹) (t / Fintype.card Γ) := by
  change (∑ y : Γ, nd.conjHom (w' * β * y⁻¹) ∘ₗ LinearMap.proj y) _ = _
  simp only [LinearMap.proj_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_single w (fun y _ hy => by rw [Pi.single_eq_of_ne hy, map_zero])
    (fun hw => absurd (Finset.mem_univ w) hw)]
  rw [Pi.single_eq_same, groupRing_conjHom hcard,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, mul_one_div]

omit [Fintype Γ] in
/-- `g r ∉ k[Γ]_α` for `g ≠ α`, `r ≠ 0`. -/
theorem single_notMem_grade {x γ : Γ} (hx : x ≠ γ) {t : k} (ht : t ≠ 0) :
    MonoidAlgebra.single x t ∉ MonoidAlgebra.grade k (A := k) Γ γ := by
  classical
  rintro ⟨a, ha⟩
  have hval := congrArg (fun z : MonoidAlgebra k Γ => z.coeff x) ha
  simp only [Finsupp.single_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.lsingle_apply,
    if_neg (Ne.symm hx)] at hval
  exact ht hval.symm

local notation "S₃" =>
  Equiv.Perm (Fin 3)
local notation "𝒢" =>
  MonoidAlgebra.grade ℚ (A := ℚ) S₃

/-- `ℚ[S₃]`, graded by degree singles, is a non-degenerate `S₃`-algebra. -/
theorem groupRing_perm3_nonDeg : IsNonDegenerateAlgebra 𝒢 := by
  refine groupRing_isNonDegenerateAlgebra ℚ S₃ ?_
  rw [show Fintype.card S₃ = 6 by decide]
  norm_num

/-- Non-abelian π (`ℚ[S₃]`, `c = (0 1 2)`, `τ = (0 1)`, `c τ c⁻¹ = (1 2)`): the family with
`(1 2)` at `c` and `0` elsewhere lies in `P_τ = ⊕ω L_{ωτω⁻¹}` but not in `⊕ω L_τ`, and the family
with `c⁻¹ τ c = (0 2)` at `c` does not lie in `P_τ`: `Pα` conjugates by `ω`, on the left. -/
theorem conjugatePiece_perm3 :
    (Pi.single (finRotate 3)
        (MonoidAlgebra.single (Equiv.swap 1 2) 1) : S₃ → MonoidAlgebra ℚ S₃) ∈
      GroupGrading.conjugatePiece 𝒢 (Equiv.swap 0 1) ∧
    (Pi.single (finRotate 3)
        (MonoidAlgebra.single (Equiv.swap 1 2) 1) : S₃ → MonoidAlgebra ℚ S₃) ∉
      Submodule.pi Set.univ (fun _ => 𝒢 (Equiv.swap 0 1)) ∧
    (Pi.single (finRotate 3)
        (MonoidAlgebra.single (Equiv.swap 0 2) 1) : S₃ → MonoidAlgebra ℚ S₃) ∉
      GroupGrading.conjugatePiece 𝒢 (Equiv.swap 0 1) := by
  have hrot : (finRotate 3 : S₃) * Equiv.swap 0 1 * (finRotate 3)⁻¹ = Equiv.swap 1 2 := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.mem_pi.2 fun σ _ => ?_
    obtain rfl | hσ := eq_or_ne σ (finRotate 3)
    · rw [Pi.single_eq_same, hrot]
      exact LinearMap.mem_range.2 ⟨1, rfl⟩
    · rw [Pi.single_eq_of_ne hσ]
      exact Submodule.zero_mem _
  · intro hfam
    have hrotate := Submodule.mem_pi.1 hfam (finRotate 3) (Set.mem_univ _)
    rw [Pi.single_eq_same] at hrotate
    exact single_notMem_grade (by decide) one_ne_zero hrotate
  · intro hfam
    have hrotate := Submodule.mem_pi.1 hfam (finRotate 3) (Set.mem_univ _)
    rw [Pi.single_eq_same, hrot] at hrotate
    exact single_notMem_grade (by decide) one_ne_zero hrotate

/-- Degenerate case (π trivial): `Pα = ⊕ω L_{ωαω⁻¹}` is the plain product `⊕ω Lα`. -/
theorem conjugatePiece_unit (F : Unit → Submodule K L) (x : Unit) :
    GroupGrading.conjugatePiece F x =
      Submodule.pi Set.univ fun _ => F x :=
  rfl

/-- Explicit value (`ℚ[S₃]`, `β = c = (0 1 2)` of order 3, `ψα (a) = ⅙ α a α⁻¹`): `Ψ_c` sends
`τ = (0 1)` at `c` to `ω' ↦ ⅙ ω' τ ω'⁻¹` (block `ψ_{ω' c c⁻¹}`), and `τ` at `1` to `⅙ (1 2)` at
`1` (block `ψ_c`, `c τ c⁻¹ = (1 2)`). -/
theorem centerMap_perm3 :
    groupRing_perm3_nonDeg.centerMap
        (finRotate 3) (Pi.single (finRotate 3) (MonoidAlgebra.single (Equiv.swap 0 1) 1)) =
      (fun σ => MonoidAlgebra.single (σ * Equiv.swap 0 1 * σ⁻¹) (1 / 6 : ℚ)) ∧
    groupRing_perm3_nonDeg.centerMap
        (finRotate 3) (Pi.single 1 (MonoidAlgebra.single (Equiv.swap 0 1) 1)) 1 =
      MonoidAlgebra.single (Equiv.swap 1 2)
        (1 / 6 : ℚ) := by
  have hrot : (finRotate 3 : S₃) * Equiv.swap 0 1 * (finRotate 3)⁻¹ = Equiv.swap 1 2 := by
    decide
  have hsix : (Fintype.card S₃ : ℚ) = 6 := by
    rw [show Fintype.card S₃ = 6 by decide]
    norm_num
  have hnz : (Fintype.card S₃ : ℚ) ≠ 0 := by
    rw [hsix]
    norm_num
  constructor
  · funext σ
    rw [groupRing_centerMap_single hnz, mul_inv_cancel_right, hsix]
  · rw [groupRing_centerMap_single hnz, hsix, one_mul, inv_one, mul_one, hrot]

/-- Characterisation (`Ψβ (Pα) ⊆ P_{βαβ⁻¹}`, `ℚ[S₃]`, `β = c = (0 1 2)`, `α = τ = (0 1)`): `Ψ_c`
sends the element `(1 2)` at `c` of `P_τ` into `P_{cτc⁻¹}`, and not into `P_τ`. -/
theorem centerMap_mem_conjugatePiece_perm3 : groupRing_perm3_nonDeg.centerMap
      (finRotate 3) (Pi.single (finRotate 3)
        (MonoidAlgebra.single (Equiv.swap 1 2) 1)) ∈ GroupGrading.conjugatePiece 𝒢
          (finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹) ∧
    groupRing_perm3_nonDeg.centerMap (finRotate 3) (Pi.single
      (finRotate 3) (MonoidAlgebra.single (Equiv.swap 1 2) 1)) ∉ GroupGrading.conjugatePiece
        𝒢 (Equiv.swap 0 1) := by
  have hcard : (Fintype.card S₃ : ℚ) ≠ 0 := by
    rw [show Fintype.card S₃ = 6 by decide]
    norm_num
  have key : ∀ ν, groupRing_perm3_nonDeg.centerMap (finRotate 3) (Pi.single
      (finRotate 3) (MonoidAlgebra.single (Equiv.swap 1 2) 1)) ν =
        MonoidAlgebra.single (ν * Equiv.swap 1 2 * ν⁻¹) (1 / Fintype.card S₃ : ℚ) := by
    intro ν
    rw [groupRing_centerMap_single hcard, mul_inv_cancel_right, one_div]
  constructor
  · have hconj : (finRotate 3 : S₃) * Equiv.swap 0 1 * (finRotate 3)⁻¹ = Equiv.swap 1 2 := by
      decide
    refine Submodule.mem_pi.2 fun ν _ => ?_
    rw [key, hconj]
    exact LinearMap.mem_range.2 ⟨_, rfl⟩
  · intro hmem
    have hone := Submodule.mem_pi.1 hmem 1 (Set.mem_univ _)
    rw [key, one_mul, inv_one, mul_one] at hone
    exact single_notMem_grade (by decide) (one_div_ne_zero hcard) hone

end GroupRingCenter

section StateModule

variable {Y : Type v} [TopologicalSpace Y] {pt : Y} {N : XManifold.{u} Y pt 1}
  [CWComplex (univ : Set N.M)]

/-- Agreement (§7.4): for `ω = 1` and the system and edge orientation of a trivialization `t`,
`A(M, ωg)` is the module `A(M, t) = ⨂_e L_{g_e}` of §7.4. -/
theorem stateModule_eq_latticeModule (D : N.OrientedCWDecomposition)
    (triv : N.Trivialization) (hsign : D.positive = triv.positive)
    (E : EnrichedPiSystem (univ : Set N.M) (FundamentalGroup Y pt)ᵐᵒᵖ N.baseVertices)
    (hE : E.ω = 1) (hsys : E.system = triv.system)
    (ρ : (FundamentalGroup Y pt)ᵐᵒᵖ →* π) :
    D.stateModule 𝒜 ρ E = triv.latticeModule 𝒜 ρ := by
  have hind : E.induced = ⇑triv.system := by rw [induced_of_ω_eq_one E hE, hsys]
  unfold XManifold.OrientedCWDecomposition.stateModule
  unfold XManifold.Trivialization.latticeModule
  rw [hind, hsign]

/-- Degenerate case (`M = ∅`): there is exactly one characteristic enriched π-system. -/
theorem nonempty_unique_of_isEmpty (hN : IsEmpty N.M) :
    Nonempty (Unique N.CharacteristicEnrichedSystem) := by
  let g₀ : PiSystem (univ : Set N.M) (FundamentalGroup Y pt)ᵐᵒᵖ :=
    { toFun := fun a => hN.elim (map 1 a.1 0)
      map_rev := fun a => hN.elim (map 1 a.1 0)
      prod_boundary := fun F _ _ => hN.elim (map 2 F 0) }
  let s₀ : N.CharacteristicEnrichedSystem :=
    ⟨⟨fun v => hN.elim v.1.1, g₀⟩, ⟨N.charMap,
      ⟨fun v => hN.elim v.1, fun a => hN.elim (map 1 a.1 0)⟩,
      ContinuousMap.HomotopicRel.refl _⟩⟩
  refine ⟨⟨⟨s₀⟩, fun s => ?_⟩⟩
  obtain ⟨⟨ω, g⟩, _⟩ := s
  refine Subtype.ext ?_
  show EnrichedPiSystem.mk ω g = EnrichedPiSystem.mk _ g₀
  congr 1
  · exact funext fun v => hN.elim v.1.1
  · exact PiSystem.ext fun a => hN.elim (map 1 a.1 0)

/-- Degenerate case (`A(∅) = K`): the lattice state module of the empty 1-manifold is `K`. -/
theorem nonempty_latticeStateModule_equiv_of_isEmpty (D : N.OrientedCWDecomposition)
    (ρ : (FundamentalGroup Y pt)ᵐᵒᵖ →* π) (hN : IsEmpty N.M) :
    Nonempty (D.latticeStateModule 𝒜 ρ ≃ₗ[K] K) := by
  have hcell : IsEmpty (cell (univ : Set N.M) 1) := ⟨fun a => hN.elim (map 1 a 0)⟩
  obtain ⟨huniq⟩ := nonempty_unique_of_isEmpty hN
  exact ⟨(DFinsupp.mapRange.linearEquiv fun _ =>
    PiTensorProduct.isEmptyEquiv _) ≪≫ₗ
      DirectSum.lid (R := K) K N.CharacteristicEnrichedSystem⟩

/-- Characterisation (satisfiability): an X-homeomorphism fixing every point carries every
oriented CW-decomposition to itself. -/
theorem isXHomeomorphImage_of_apply_eq_self (F : N.XHomeomorph N)
    (hfix : ∀ y, F.toDiffeomorph y = y) (D : N.OrientedCWDecomposition) :
    XManifold.OrientedCWDecomposition.IsXHomeomorphImage F D D := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, ?_, fun _ _ => rfl⟩
  · exact fun a => ⟨ContinuousMap.id _, monotone_id, rfl, rfl, fun t => (hfix _).symm⟩
  · intro s v w hw
    rw [hfix] at hw
    have hwv : w = v := Subtype.ext (Subtype.ext hw)
    subst hwv
    rfl

/-- `latticeStateEquiv` along identity bijections of edges and of enriched systems. -/
theorem latticeStateEquiv_aux (D : N.OrientedCWDecomposition)
    (ρ : (FundamentalGroup Y pt)ᵐᵒᵖ →* π)
    (κ : cell (univ : Set N.M) 1 ≃ cell (univ : Set N.M) 1)
    (θ : N.CharacteristicEnrichedSystem ≃ N.CharacteristicEnrichedSystem)
    (hcomp : ∀ r a, (θ r).1.induced (κ a, D.positive (κ a)) = r.1.induced (a, D.positive a))
    (hκ : κ = Equiv.refl _) (hθ : θ = Equiv.refl _) :
    (DirectSum.lequivCongrLeft K θ ≪≫ₗ
      DFinsupp.mapRange.linearEquiv fun r =>
        PiTensorProduct.reindex K _ κ ≪≫ₗ PiTensorProduct.congr fun c =>
          LinearEquiv.ofEq _ _ (by
            have hc := hcomp (θ.symm r) (κ.symm c)
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc
            rw [hc]) : D.latticeStateModule 𝒜 ρ ≃ₗ[K] D.latticeStateModule 𝒜 ρ) =
      LinearEquiv.refl K _ := by
  subst hκ
  subst hθ
  refine LinearEquiv.ext fun y => DFinsupp.ext fun s => ?_
  rw [LinearEquiv.trans_apply,
    DFinsupp.mapRange.linearEquiv_apply,
    DFinsupp.mapRange_apply, DirectSum.lequivCongrLeft_apply,
    LinearEquiv.refl_apply]
  show _ = y ((Equiv.refl _).symm s)
  generalize y ((Equiv.refl _).symm s) = w
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c u =>
    rw [map_smul, LinearEquiv.trans_apply,
      PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
    rfl
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂]
    rfl

/-- Characterisation (values): the identification `A(M) ≅ A(M)` induced by an X-homeomorphism
fixing every point is the identity. The edge bijection and the bijection of enriched systems
chosen in `latticeStateEquiv` are forced: an edge whose traversal is a reparametrised traversal
of another meets it in its open cell, and `ω` with `ωg` determine `(ω, g)`. -/
theorem latticeStateEquiv_of_apply_eq_self (F : N.XHomeomorph N)
    (hfix : ∀ y, F.toDiffeomorph y = y) (D : N.OrientedCWDecomposition)
    (himg : XManifold.OrientedCWDecomposition.IsXHomeomorphImage F D D)
    (ρ : (FundamentalGroup Y pt)ᵐᵒᵖ →* π) :
    himg.latticeStateEquiv 𝒜 ρ = LinearEquiv.refl K _ := by
  have hedge : ∀ a, himg.choose a = a := by
    intro a
    exact fst_eq_of_isEdgeImage hfix (himg.choose_spec.choose_spec.1 a)
  have hpos : ∀ r a, (himg.choose_spec.choose r).1.induced (a, D.positive a) =
      r.1.induced (a, D.positive a) := by
    intro r a
    have hra := himg.choose_spec.choose_spec.2.2 r a
    rwa [hedge] at hra
  have hsys : himg.choose_spec.choose = Equiv.refl _ := by
    refine Equiv.ext fun r => Subtype.ext (enrichedPiSystem_eq_of_induced_eq ?_ ?_)
    · exact funext fun v => himg.choose_spec.choose_spec.2.1 r v v (hfix _).symm
    · funext ε
      obtain ⟨a, b⟩ := ε
      rcases eq_or_ne b (D.positive a) with hb | hb
      · subst hb
        exact hpos r a
      · have hrev := fun (t : N.CharacteristicEnrichedSystem) =>
          induced_rev t.1 (a, D.positive a)
        rw [Bool.eq_not.2 hb]
        exact (hrev _).trans ((congrArg _ (hpos r a)).trans (hrev r).symm)
  exact latticeStateEquiv_aux D ρ _ _ himg.choose_spec.choose_spec.2.2 (Equiv.ext hedge) hsys

end StateModule

/-- Flag data of the sphere with one face and no edge. -/
def sphereData : FlagData 0 0 0 :=
  { Cell := Unit
    sides := fun _ => 0
    flag := @Equiv.equivOfIsEmpty _ _
      ⟨fun q => q.2.elim0⟩
      ⟨fun z => Sum.elim (fun j => j.elim0)
        (Sum.elim (fun q => q.1.elim0) (fun j => j.elim0)) z⟩ }

/-- Characterisation (`⟨S²⟩ = η (1, 1) = Dim L`): the one-face sphere has amplitude
`η (1_L, 1_L) = Tr (id | L)`, the trace on all of `L`, as §9 prescribes. -/
theorem amplitude_sphere [Finite π] (nd : IsNonDegenerateAlgebra 𝒜) :
    (TensorPower.algebraMap₀ (R := K) (M := L)).symm (nd.amplitude
      sphereData Fin.elim0 Fin.elim0 (TensorPower.algebraMap₀ 1)) =
      nd.toIsGroupGradedAlgebra.regularTrace LinearMap.id := by
  have huniq : Unique sphereData.Cell := inferInstanceAs (Unique Unit)
  have hsides : sphereData.sides default = 0 := rfl
  delta IsNonDegenerateAlgebra.amplitude
  simp only [TensorPower.algebraMap₀, LinearEquiv.symm_symm,
    List.ofFn_zero, List.prod_nil, mul_one, LinearMap.mulRight_one,
    LinearMap.id_comp, DirectSum.component_comp_lof_same,
    LinearMap.comp_id, PiTensorProduct.isEmptyEquiv_symm_apply, one_smul,
    PiTensorProduct.lift.tprod, LinearMap.compMultilinearMap_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul]
  rw [MultilinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_unique]
  simp only [LinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [List.ofFn_eq_nil_iff.2 hsides, List.prod_nil, map_one]
  rfl

section Cobordism

variable {Y : Type v} [TopologicalSpace Y] {pt : Y} {V : XSurface.{u} Y pt}
  [CWComplex (univ : Set V.W)] [CWComplex (univ : Set V.xBase₀.M)]
  [CWComplex (univ : Set V.xBase₁.M)] {D₀ : V.xBase₀.OrientedCWDecomposition}
  {D₁ : V.xBase₁.OrientedCWDecomposition} {n : ℕ}

/-- Degenerate case: with no characteristic extension of `(ω₀, g₀) ∪ (ω₁, g₁)` (`G = ∅`), the
block `τ(W; (ω₀, g₀), (ω₁, g₁))` is `0`. -/
theorem latticeBlock_eq_zero [Finite π] (nd : IsNonDegenerateAlgebra 𝒜)
    (Q : V.FlagPresentation D₀.k n D₁.k) (ρ : (FundamentalGroup Y pt)ᵐᵒᵖ →* π)
    (E₀ : V.xBase₀.CharacteristicEnrichedSystem) (E₁ : V.xBase₁.CharacteristicEnrichedSystem)
    (hnone : ∀ E, ¬ Q.ExtendsEnriched E₀ E₁ E) :
    XSurface.latticeBlock nd Q ρ E₀ E₁ = 0 := by
  have hempty : IsEmpty {E // Q.ExtendsEnriched E₀ E₁ E} := by
    constructor
    rintro ⟨E, hE⟩
    exact hnone E hE
  rw [XSurface.latticeBlock, finsum_of_isEmpty, nsmul_zero]

section BlockSum

variable {X : Type v} [TopologicalSpace X] {x : X} {W : XSurface.{u} X x}
  [CWComplex (univ : Set W.W)] [CWComplex (univ : Set W.xBase₀.M)]
  [CWComplex (univ : Set W.xBase₁.M)] {d₀ : W.xBase₀.OrientedCWDecomposition}
  {d₁ : W.xBase₁.OrientedCWDecomposition} {m : ℕ}

/-- **The factor of the block**: the block is the sum, over the group `F` of maps `γ : Vert(T) → π`
equal to `1` on `∂W`, of the amplitudes `⟨ω (γ g)⟩`, for any one characteristic extension `(ω, g)`
(the form of the sum in the proof of Lemma 9.4.1). So a system that is fixed by some `γ ≠ 1` is
counted several times. -/
theorem latticeBlock_eq_sum_gauge [Finite π] (h : IsNonDegenerateAlgebra 𝒜)
    (P : W.FlagPresentation d₀.k m d₁.k) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (s₀ : W.xBase₀.CharacteristicEnrichedSystem) (s₁ : W.xBase₁.CharacteristicEnrichedSystem)
    (s : EnrichedPiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ W.baseVertices)
    (hs : P.ExtendsEnriched s₀ s₁ s)
    [Finite (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁)))] :
    XSurface.latticeBlock h P φ s₀ s₁ =
      ∑ᶠ γ : gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
          (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁)),
        ComplementaryLemmas.enrichedAmplitude h P φ s₀ s₁
          ⟨s.ω, ComplementaryLemmas.GaugeOrbit.transform γ s.system⟩ :=
  ComplementaryLemmas.latticeBlock_eq_finsum_smulEnriched h φ hs

/-- **The source's block**: if every component of `W` has boundary, the block is the sum of the
amplitudes `⟨ωg⟩` over all characteristic extensions `(ω, g)`. -/
theorem latticeBlock_eq_sum [Finite π] (h : IsNonDegenerateAlgebra 𝒜)
    (P : W.FlagPresentation d₀.k m d₁.k) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (s₀ : W.xBase₀.CharacteristicEnrichedSystem) (s₁ : W.xBase₁.CharacteristicEnrichedSystem)
    (hW : ∀ w : W.W, ∃ b ∈ range W.incl₀ ∪ range W.incl₁, w ∈ connectedComponent b)
    [Finite (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' (range W.incl₀ ∪ range W.incl₁)))] :
    XSurface.latticeBlock h P φ s₀ s₁ =
      ∑ᶠ s : {s // P.ExtendsEnriched s₀ s₁ s}, ComplementaryLemmas.enrichedAmplitude h P φ s₀ s₁ s.1 :=
  ComplementaryLemmas.latticeBlock_eq_finsum h φ hW

open scoped Classical in
/-- Characterisation (block matrix): with finitely many characteristic enriched systems on `M₁`,
`τ(W)` sends `v` in the summand `(ω₀, g₀)` to `τ(W; (ω₀, g₀), (ω₁, g₁)) v` in the summand
`(ω₁, g₁)`. -/
theorem component_latticeCobordismMap_lof [Finite π] (h : IsNonDegenerateAlgebra 𝒜)
    (P : W.FlagPresentation d₀.k m d₁.k) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    [Finite W.xBase₁.CharacteristicEnrichedSystem]
    (s₀ : W.xBase₀.CharacteristicEnrichedSystem) (s₁ : W.xBase₁.CharacteristicEnrichedSystem)
    (v : d₀.stateModule 𝒜 φ s₀.1) :
    DirectSum.component K _ (fun s : W.xBase₁.CharacteristicEnrichedSystem =>
        d₁.stateModule 𝒜 φ s.1) s₁ (XSurface.latticeCobordismMap h P φ
          (DirectSum.lof K _ (fun s : W.xBase₀.CharacteristicEnrichedSystem =>
            d₀.stateModule 𝒜 φ s.1) s₀ v)) =
      XSurface.latticeBlock h P φ s₀ s₁ v := by
  obtain ⟨hfin⟩ := nonempty_fintype W.xBase₁.CharacteristicEnrichedSystem
  simp only [XSurface.latticeCobordismMap, finsum_eq_sum_of_fintype,
    DirectSum.toModule_lof, LinearMap.sum_apply, LinearMap.coe_comp,
    Function.comp_apply, map_sum, DirectSum.component.of, ne_eq,
    Finset.sum_dite_eq', Finset.mem_univ, ↓reduceIte]

end BlockSum

/-- Characterisation (the `ω`-clauses): an enriched system on `W` whose `ω` differs from `ω₀` at
the image of a base point of `M₀`, or from `ω₁` at the image of a base point of `M₁`, does not
extend `(ω₀, g₀) ∪ (ω₁, g₁)`. -/
theorem not_extendsEnriched_of_ω_ne (Q : V.FlagPresentation D₀.k n D₁.k)
    (E₀ : V.xBase₀.CharacteristicEnrichedSystem) (E₁ : V.xBase₁.CharacteristicEnrichedSystem)
    (E : EnrichedPiSystem (univ : Set V.W) (FundamentalGroup Y pt)ᵐᵒᵖ V.baseVertices) :
    (∀ p q, (q.1.1 : V.W) = V.incl₀ p.1.1 → E.ω q ≠ E₀.1.ω p →
      ¬ Q.ExtendsEnriched E₀ E₁ E) ∧
    ∀ p q, (q.1.1 : V.W) = V.incl₁ p.1.1 → E.ω q ≠ E₁.1.ω p →
      ¬ Q.ExtendsEnriched E₀ E₁ E := by
  constructor
  · intro p q hpq hdiff hext
    exact hdiff (hext.2.2.2.1 p q hpq)
  · intro p q hpq hdiff hext
    exact hdiff (hext.2.2.2.2.1 p q hpq)

end Cobordism

/-- Agreement (§9.1): `x ∈ Pα = ⊕ω L_{ωαω⁻¹}` iff its `ω`-component lies in `L_{ωαω⁻¹}` for
every `ω`, i.e. `Pα` is the `α`-piece of the sum over `ω` of the pushforwards `Lω`.
Catalogue: qt-con-l-pushforward-of-l-along-conjugation-by-and-p-l. -/
theorem conjugatePiece_agreement (γ : π) (y : π → L) :
    y ∈ GroupGrading.conjugatePiece 𝒜 γ ↔ ∀ s, y s ∈ 𝒜 (s * γ * s⁻¹) := by
  unfold GroupGrading.conjugatePiece
  rw [Submodule.mem_pi]
  exact ⟨fun hy s => hy s (Set.mem_univ s), fun hy s _ => hy s⟩

/-- Agreement (§9.1): `Ψβ` is the block matrix `[ψ_{ω'βω⁻¹}]`, `(Ψβ x)_{ω'} = Σω ψ_{ω'βω⁻¹}(x_ω)`,
and `Cα = Ψ₁(Pα)`: `x ∈ Cα` iff `x = Ψ₁ y` for some `y` with `y_ω ∈ L_{ωαω⁻¹}` for all `ω`.
Catalogue: qt-con-p-p-and-1-as-an-orthogonal-projection-onto-a-submodule-c-of. -/
theorem centerMap_agreement [Fintype π] (nd : IsNonDegenerateAlgebra 𝒜)
    (γ δ : π) (y : π → L) :
    (∀ r, nd.centerMap δ y r = ∑ s, nd.conjHom (r * δ * s⁻¹) (y s)) ∧
      (y ∈ nd.centerPiece γ ↔
        ∃ z : π → L, (∀ s, z s ∈ 𝒜 (s * γ * s⁻¹)) ∧ nd.centerMap 1 z = y) := by
  constructor
  · intro r
    change (∑ s, nd.conjHom (r * δ * s⁻¹) ∘ₗ LinearMap.proj s) y = _
    simp only [LinearMap.proj_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  · simp only [IsNonDegenerateAlgebra.centerPiece, Submodule.mem_map]
    exact exists_congr fun z => and_congr (conjugatePiece_agreement γ z) Iff.rfl

section OrientationLaw

variable {Y : Type v} [TopologicalSpace Y] {pt : Y} {N : XManifold.{u} Y pt 1}
  [CWComplex (univ : Set N.M)]

/-- Characterisation (the canonical orientation, §9.4 Step 1): any orientation of the edges
along which the preferred charts, times the sign of the orientation of `M`, increase is the
canonical orientation of an oriented CW-decomposition with the given enumeration of edges. Catches
a decomposition whose orientation law is dropped or changed (then this data no longer builds one).
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
theorem positive_mk (hdec : N.IsCWDecomposition) (m : ℕ)
    (enum : Fin m ≃ cell (univ : Set N.M) 1) (dir : cell (univ : Set N.M) 1 → Bool)
    (hdir : ∀ (c : cell (univ : Set N.M) 1) (a : unitInterval), (0 : ℝ) < a → (a : ℝ) < 1 →
      ∀ᶠ b in 𝓝[>] a,
        0 < (((N.orientation.sign (OrientedEdge.path (c, dir c) a) : ℤˣ) : ℤ) : ℝ) *
          (extChartAt (𝓡 1) (OrientedEdge.path (c, dir c) a)
              (OrientedEdge.path (c, dir c) b) 0 -
            extChartAt (𝓡 1) (OrientedEdge.path (c, dir c) a)
              (OrientedEdge.path (c, dir c) a) 0)) :
    (XManifold.OrientedCWDecomposition.mk hdec m enum dir hdir).positive = dir :=
  rfl

end OrientationLaw

namespace S1

open Metric Filter Manifold
open scoped ContDiff

scoped instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

/-- The circle `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The lift of a point of `ℝ/ℤ` to `[0, 1)`. -/
def lift (z : Circ) : ℝ :=
  (AddCircle.equivIco 1 0 z : ℝ)

lemma lift_mem (z : Circ) : lift z ∈ Ico (0 : ℝ) 1 := by
  have h : lift z ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 z).2
  rwa [zero_add] at h

lemma coe_lift (z : Circ) :
    ((lift z : ℝ) : Circ) = z :=
  AddCircle.coe_equivIco

lemma lift_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : lift t = t :=
  AddCircle.equivIco_coe_of_mem (by rwa [zero_add])

lemma lift_pos {z : Circ} (hz : z ≠ 0) : 0 < lift z := by
  refine lt_of_le_of_ne (lift_mem z).1 fun h ↦ hz ?_
  rw [← coe_lift z, ← h]
  simp

lemma continuousAt_lift {x : Circ} (hx : x ≠ 0) : ContinuousAt lift x := by
  have hx' : x ≠ ((0 : ℝ) : Circ) := by simpa using hx
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hx')

lemma coe_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (t : Circ) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ht.1.le, ht.2⟩] at h
  exact ht.1.ne' h

/-- The arc `[-1, 1] → ℝ/ℤ`, `r ↦ (r + 1)/2 + θ`, closing up at `θ`. -/
def arc (c : Circ) : PartialEquiv ℝ Circ where
  toFun t := (((t + 1) / 2 : ℝ) : Circ) + c
  invFun z := 2 * lift (z - c) - 1
  source := Ioo (-1) 1
  target := {c}ᶜ
  map_source' t ht := by
    have hne : (((t + 1) / 2 : ℝ) : Circ) ≠ 0 :=
      coe_ne_zero ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [mem_singleton_iff, mem_compl_iff, add_eq_right]
    exact hne
  map_target' z hz := by
    have hlow := lift_pos (sub_ne_zero.2 hz)
    have hupp := (lift_mem (z - c)).2
    constructor <;> linarith
  left_inv' t ht := by
    have hI : (t + 1) / 2 ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [add_sub_cancel_right]
    rw [lift_coe hI]
    ring
  right_inv' z hz := by
    change ((((2 * lift (z - c) - 1 + 1) / 2 : ℝ)) : Circ) + c = z
    have hhalf : (2 * lift (z - c) - 1 + 1) / 2 = lift (z - c) := by ring
    rw [hhalf, coe_lift]
    abel

lemma arc_apply (c : Circ) (t : ℝ) :
    arc c t = (((t + 1) / 2 : ℝ) : Circ) + c :=
  rfl

lemma arc_neg_one (c : Circ) : arc c (-1) = c := by
  simp [arc_apply]

lemma arc_one (c : Circ) : arc c 1 = c := by
  simp [AddCircle.coe_period, arc_apply]

lemma continuous_arc (c : Circ) : Continuous (arc c) := by
  have h : Continuous fun r : ℝ ↦ (r + 1) / 2 := by fun_prop
  exact ((AddCircle.continuous_mk' 1).comp h).add continuous_const

lemma continuousOn_arc_symm (c : Circ) :
    ContinuousOn (arc c).symm {c}ᶜ := by
  intro x hx
  have hlift : ContinuousAt lift (x - c) := continuousAt_lift (sub_ne_zero.2 hx)
  have hcomp : ContinuousAt (fun y : Circ ↦ lift (y - c)) x :=
    ContinuousAt.comp (f := fun y ↦ y - c) hlift (continuous_sub_right c).continuousAt
  have key : ContinuousAt (fun y : Circ ↦ 2 * lift (y - c) - 1) x :=
    (continuousAt_const.mul hcomp).sub continuousAt_const
  exact key.continuousWithinAt

lemma image_arc_Ioo (c : Circ) : arc c '' Ioo (-1) 1 = {c}ᶜ :=
  (arc c).image_source_eq_target

lemma image_arc_Icc (c : Circ) : arc c '' Icc (-1) 1 = univ := by
  apply eq_univ_of_forall
  intro z
  rcases eq_or_ne z c with rfl | hz
  · exact ⟨-1, ⟨le_rfl, by norm_num⟩, arc_neg_one _⟩
  · have hmem : z ∈ arc c '' Ioo (-1) 1 := by
      rw [image_arc_Ioo]
      exact hz
    obtain ⟨t, ht, htz⟩ := hmem
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, htz⟩

lemma mem_ball_one {y : Fin 1 → ℝ} :
    y ∈ ball (0 : Fin 1 → ℝ) 1 ↔ y 0 ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  rw [Fin.forall_fin_one, Real.norm_eq_abs, abs_lt]
  exact Iff.rfl

lemma mem_closedBall_one {y : Fin 1 → ℝ} :
    y ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ y 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [Fin.forall_fin_one, Real.norm_eq_abs, abs_le]
  exact Iff.rfl

lemma mem_sphere_iff' {n : ℕ} {y : Fin n → ℝ} :
    y ∈ sphere (0 : Fin n → ℝ) 1 ↔
      y ∈ closedBall (0 : Fin n → ℝ) 1 ∧ y ∉ ball (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  exact le_antisymm_iff

lemma mem_sphere_one {y : Fin 1 → ℝ} :
    y ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ y 0 = -1 ∨ y 0 = 1 := by
  rw [mem_sphere_iff', mem_ball_one, mem_closedBall_one]
  constructor
  · rintro ⟨hc, ho⟩
    rcases hc.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases hc.2.eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact (ho ⟨h, h'⟩).elim
  · intro hy
    rcases hy with hy | hy
    · rw [hy]
      norm_num
    · rw [hy]
      norm_num

lemma sphere_zero_eq :
    sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
  refine subset_empty_iff.1 fun s hs ↦ ?_
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim s 0, norm_zero] at hs
  exact absurd hs zero_ne_one

/-- The lift of `x ∈ ℝ/ℤ` to `[a, a + 1)`. -/
def liftIco (b : ℝ) (z : Circ) : ℝ :=
  (AddCircle.equivIco 1 b z : ℝ)

lemma liftIco_mem (b : ℝ) (z : Circ) : liftIco b z ∈ Ico b (b + 1) :=
  (AddCircle.equivIco 1 b z).2

lemma coe_liftIco (b : ℝ) (z : Circ) :
    ((liftIco b z : ℝ) : Circ) = z :=
  AddCircle.coe_equivIco

lemma liftIco_coe {b t : ℝ} (ht : t ∈ Ico b (b + 1)) : liftIco b t = t :=
  AddCircle.equivIco_coe_of_mem ht

lemma liftIco_coe_eq (b t : ℝ) : liftIco b t = toIcoMod one_pos b t := by
  simp [AddCircle.equivIco, liftIco, QuotientAddGroup.equivIcoMod_coe]

lemma liftIco_ne {b : ℝ} {z : Circ} (hz : z ≠ b) : liftIco b z ≠ b := by
  intro h
  apply hz
  rw [← coe_liftIco b z, h]

lemma continuousAt_liftIco {b : ℝ} {z : Circ} (hz : z ≠ b) :
    ContinuousAt (liftIco b) z := by
  have hequiv := AddCircle.continuousAt_equivIco (1 : ℝ) b hz
  exact continuous_subtype_val.continuousAt.comp hequiv

lemma coe_ne_of_mem {b t : ℝ} (ht : t ∈ Ioo b (b + 1)) : (t : Circ) ≠ b := by
  have hb : b ∈ Ico b (b + 1) := left_mem_Ico.2 (lt_add_one b)
  intro h
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self ht) hb] at h
  exact ht.1.ne' h

/-- The base parameter of the preferred chart at `x ∈ ℝ/ℤ`: the antipode of `x`. -/
def base (z : Circ) : ℝ := liftIco 0 z + 1 / 2

lemma ne_base (z : Circ) : z ≠ ((base z : ℝ) : Circ) := by
  intro h
  have hadd : ((liftIco 0 z : ℝ) : Circ) + ((1 / 2 : ℝ) : Circ) = (liftIco 0 z : ℝ) := by
    rw [← AddCircle.coe_add]
    exact h.symm.trans (coe_liftIco 0 z).symm
  have hhalf : ((1 / 2 : ℝ) : Circ) = 0 := by simpa using hadd
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩] at hhalf
  norm_num at hhalf

lemma liftIco_coe_eq' (b t : ℝ) : liftIco b t = t - toIcoDiv one_pos b t := by
  refine (liftIco_coe_eq b t).trans ?_
  rw [← self_sub_toIcoDiv_zsmul, zsmul_one]

/-- The translation chart of the circle with values in `(a, a + 1)`, inverse to `s ↦ s mod ℤ`. -/
def cchart (b : ℝ) :
    OpenPartialHomeomorph Circ (EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2 fun _ ↦ liftIco b z
  invFun y := ((y 0 : ℝ) : Circ)
  source := {z | z ≠ b}
  target := {y | y 0 ∈ Ioo b (b + 1)}
  map_source' z hz :=
    ⟨lt_of_le_of_ne (liftIco_mem b z).1 (Ne.symm (liftIco_ne hz)), (liftIco_mem b z).2⟩
  map_target' _ hy := coe_ne_of_mem hy
  left_inv' z _ := coe_liftIco b z
  right_inv' y hy := by
    have hmem : y 0 ∈ Ico b (b + 1) := Ioo_subset_Ico_self hy
    ext j
    rw [Subsingleton.elim j 0]
    exact liftIco_coe hmem
  open_source := isOpen_ne
  open_target := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 :=
      PiLp.continuous_apply 2 _ 0
    exact isOpen_Ioo.preimage hcont
  continuousOn_toFun z hz := ((PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 fun _ ↦ continuousAt_liftIco hz)).continuousWithinAt
  continuousOn_invFun := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 :=
      PiLp.continuous_apply 2 _ 0
    exact ((AddCircle.continuous_mk' 1).comp hcont).continuousOn

scoped instance circCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ where
  atlas := range cchart
  chartAt p := cchart (base p)
  mem_chart_source p := ne_base p
  chart_mem_atlas p := ⟨base p, rfl⟩

/-- Transition maps of the circle atlas are locally translations. -/
lemma ctrans_eventuallyEq (b₁ b₂ : ℝ)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : ((v 0 : ℝ) : Circ) ≠ b₂) :
    ∃ d, (fun y ↦ cchart b₂ ((cchart b₁).symm y)) =ᶠ[𝓝 v] fun y ↦ y + d := by
  have hcoord : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (𝓝 v) (𝓝 (v 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto v
  have hdiv := (eventuallyEq_toIcoDiv_nhds one_pos b₂
    ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 hv)).comp_tendsto hcoord
  refine ⟨WithLp.toLp 2 (fun _ ↦ -(toIcoDiv one_pos b₂ (v 0) : ℝ)), ?_⟩
  filter_upwards [hdiv] with y hy
  have hy' : toIcoDiv one_pos b₂ (y 0) = toIcoDiv one_pos b₂ (v 0) := hy
  ext j
  rw [Subsingleton.elim j 0]
  change liftIco b₂ ((y 0 : ℝ) : Circ) = y 0 + -(toIcoDiv one_pos b₂ (v 0) : ℝ)
  rw [liftIco_coe_eq', hy', sub_eq_add_neg]

scoped instance circManifold :
    IsManifold (𝓡 1) ∞ Circ := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ w ⟨hw, -⟩
  rw [OpenPartialHomeomorph.trans_source] at hw
  obtain ⟨c, htrans⟩ := ctrans_eventuallyEq a b (v := w) hw.2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq htrans).contDiffWithinAt

/-- The orientation of the circle: every chart is positive, as all transitions are
translations. -/
def circOrientation :
    HQFT.ManifoldOrientation (𝓡 1) Circ where
  sign _ := 1
  eventually_coherent p := by
    refine Eventually.of_forall fun q ↦ ?_
    obtain ⟨c, htrans⟩ := ctrans_eventuallyEq (base p) (base q)
      (v := extChartAt (𝓡 1) p q)
      (by
        show ((liftIco (base p) q : ℝ) : Circ) ≠ _
        rw [coe_liftIco]
        exact ne_base q)
    have hderiv : tangentCoordChange (𝓡 1) p q q = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def]
      rw [fderivWithin_of_mem_nhds (by
        rw [ModelWithCorners.range_eq_univ]
        exact univ_mem)]
      change fderiv ℝ (fun w ↦ cchart (base q) ((cchart (base p)).symm w)) _ = _
      rw [htrans.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rw [hderiv, ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

lemma isPreconnected_univ_circ :
    IsPreconnected (univ : Set Circ) := by
  have h : IsPreconnected (arc 0 '' Icc (-1) 1) :=
    isPreconnected_Icc.image _ (continuous_arc 0).continuousOn
  rwa [image_arc_Icc] at h

/-- The circle `ℝ/ℤ` as an X-manifold over `(ℝ/ℤ, 0)`, with base point `0` and the identity as
characteristic map. -/
def circleX :
    HQFT.XManifold.{0} Circ 0 1 where
  M := Circ
  orientation := circOrientation
  basepoints := {0}
  existsUnique_basepoint p :=
    ⟨0, ⟨rfl, isPreconnected_univ_circ.subset_connectedComponent (mem_univ p) (mem_univ 0)⟩,
      fun _ hq ↦ hq.1⟩
  charMap := ContinuousMap.id Circ
  charMap_basepoint _ hp := hp

/-- The 0-cell `0` of the circle. -/
def d0 :
    PartialEquiv (Fin 0 → ℝ) Circ where
  toFun _ := 0
  invFun _ := 0
  source := ball 0 1
  target := {0}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' r _ := Subsingleton.elim _ r
  right_inv' _ hp := hp.symm

/-- The 1-cell `ℝ/ℤ ∖ 0` of the circle. -/
def d1 :
    PartialEquiv (Fin 1 → ℝ) Circ where
  toFun r := arc 0 (r 0)
  invFun p := fun _ ↦ (arc 0).symm p
  source := ball 0 1
  target := {0}ᶜ
  map_source' r hr := (arc 0).map_source (mem_ball_one.1 hr)
  map_target' p hp := mem_ball_one.2 ((arc 0).map_target hp)
  left_inv' r hr := by
    funext j
    rw [Subsingleton.elim j 0]
    exact (arc 0).left_inv (mem_ball_one.1 hr)
  right_inv' p hp := (arc 0).right_inv hp

/-- Cells of the circle: one vertex, one edge. -/
def CCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- Characteristic maps of the cells of the circle. -/
def CMap : (m : ℕ) → CCell m → PartialEquiv (Fin m → ℝ) Circ
  | 0, _ => d0
  | 1, _ => d1
  | _ + 2, c => Empty.elim c

lemma d0_closedBall : d0 '' closedBall 0 1 = {0} := by
  have hne : (closedBall (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  exact hne.image_const _

lemma d1_sphere :
    d1 '' sphere 0 1 = {0} := by
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    change arc 0 (r 0) = 0
    rcases mem_sphere_one.1 hr with h | h
    · rw [h, arc_neg_one]
    · rw [h, arc_one]
  · rintro rfl
    exact ⟨fun _ ↦ 1, mem_sphere_one.2 (Or.inr rfl), arc_one 0⟩

lemma d1_closedBall :
    d1 '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  have hp : p ∈ arc 0 '' Icc (-1) 1 := by
    rw [image_arc_Icc]
    exact mem_univ p
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨fun _ ↦ a, mem_closedBall_one.2 ha, rfl⟩

/-- The CW structure on the circle: vertex `0`, one edge. -/
scoped instance cwC :
    CWComplex (univ : Set Circ) :=
  CWComplex.mkFinite univ CCell CMap
    (Filter.eventually_atTop.2 ⟨2, fun m hm ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun
      | 0 => inferInstanceAs (Finite Unit)
      | 1 => inferInstanceAs (Finite Unit)
      | _ + 2 =>
        inferInstanceAs (Finite Empty))
    (fun
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, c => c.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, _ => ((continuous_arc 0).comp <| continuous_apply 0).continuousOn
      | _ + 2, c => c.elim)
    (fun
      | 0, _ => continuousOn_const
      | 1, _ => continuousOn_pi.mpr fun _ ↦ continuousOn_arc_symm 0
      | _ + 2, c => c.elim)
    (by
      have hdisj : Disjoint (d0 '' d0.source) (d1 '' d1.source) := by
        rw [d0.image_source_eq_target, d1.image_source_eq_target]
        exact (disjoint_compl_right : Disjoint ({0} : Set Circ) {0}ᶜ)
      intro σ _ τ _ hστ
      match σ, τ with
      | ⟨0, ()⟩, ⟨0, ()⟩ => exact False.elim (hστ rfl)
      | ⟨1, ()⟩, ⟨1, ()⟩ => exact False.elim (hστ rfl)
      | ⟨0, ()⟩, ⟨1, ()⟩ => exact hdisj
      | ⟨1, ()⟩, ⟨0, ()⟩ => exact hdisj.symm
      | ⟨_ + 2, c⟩, _ => exact c.elim
      | _, ⟨_ + 2, c⟩ => exact c.elim)
    (fun
      | 0, _ => by
        rw [sphere_zero_eq]
        exact mapsTo_empty _ _
      | 1, _ => fun r hr ↦ by
        have hend : d1 r ∈ ({0} : Set Circ) :=
          d1_sphere.subset (mem_image_of_mem _ hr)
        exact mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨(), by
          change d1 r ∈ d0 '' closedBall 0 1
          rw [d0_closedBall]
          exact hend⟩⟩
      | _ + 2, c => c.elim)
    (eq_univ_of_forall fun p ↦
      mem_iUnion₂.2 ⟨1, (), by
        change p ∈ d1 '' closedBall 0 1
        rw [d1_closedBall]
        exact mem_univ p⟩)

scoped instance cwCircleX :
    CWComplex (univ : Set circleX.M) :=
  cwC

lemma vertices_circleX :
    vertices (univ : Set circleX.M) = {(0 : Circ)} := by
  ext q
  simp only [vertices, mem_iUnion]
  constructor
  · rintro ⟨c, hc⟩
    have hq : q ∈ d0 '' closedBall 0 1 := hc
    rwa [d0_closedBall] at hq
  · rintro rfl
    refine ⟨(() : CCell 0), ?_⟩
    change (0 : Circ) ∈ d0 '' closedBall 0 1
    rw [d0_closedBall]
    rfl

/-- The identity of the circle sends every vertex to the base point `0`. -/
lemma id_vertex (z : vertices (univ : Set circleX.M)) :
    circleX.charMap z = (0 : Circ) := by
  have hz := (Set.ext_iff.1 vertices_circleX z.1).1 z.2
  exact hz

/-- The holonomy `g_ε` of the identity map along an oriented edge of the circle. -/
def circHol (e : OrientedEdge (univ : Set circleX.M)) :
    (FundamentalGroup Circ 0)ᵐᵒᵖ :=
  MulOpposite.op <| FundamentalGroup.fromPath <| Path.Homotopic.Quotient.mk <|
    (e.path.map circleX.charMap.continuous).cast
      (id_vertex e.src).symm (id_vertex e.tgt).symm

lemma circHol_false (c : cell (univ : Set circleX.M) 1) :
    circHol (c, false) = (circHol (c, true))⁻¹ :=
  rfl

/-- The π-system of the identity map of the circle (no faces, so no face relation). -/
def circSystem :
    PiSystem (univ : Set circleX.M) (FundamentalGroup Circ 0)ᵐᵒᵖ where
  toFun := circHol
  map_rev := by
    rintro ⟨c, (_ | _)⟩
    · change circHol (c, true) = (circHol (c, false))⁻¹
      rw [circHol_false, inv_inv]
    · exact circHol_false c
  prod_boundary D := (show Empty from D).elim

lemma circPath_apply (c : cell (univ : Set circleX.M) 1) (a : unitInterval) :
    ((OrientedEdge.path ((c, true) : OrientedEdge (univ : Set circleX.M))) a : Circ) =
      ((a : ℝ) : Circ) := by
  have ha : (2 * (a : ℝ) - 1 + 1) / 2 = (a : ℝ) := by ring
  show arc 0 (2 * (a : ℝ) - 1) = _
  rw [arc_apply, add_zero, ha]

/-- The one edge of the circle, in its canonical orientation. -/
def circEdge : OrientedEdge (univ : Set circleX.M) :=
  ((() : CCell 1), true)

end S1

section CircleWitness

open S1 Filter

/-- The distinguished CW-decomposition of the circle `ℝ/ℤ` (§9.4, Step 1): the base point `0` is
the only vertex, the one edge `ℝ/ℤ ∖ 0` is enumerated as edge `0` and canonically oriented along
the orientation of the circle (the preferred charts increase along it). A genuine decomposition of
a non-empty 1-manifold with one edge, not the empty one.
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
def circleDecomp_prepWitness :
    XManifold.OrientedCWDecomposition circleX where
  isCWDecomposition :=
    { hasRegularFaces := fun D ↦ (show Empty from D).elim
      basepoints_subset := fun q hq ↦ by
        rw [vertices_circleX]
        exact hq }
  k := 1
  edge := ⟨fun _ ↦ (() : CCell 1), fun _ ↦ 0, fun j ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
  positive := fun _ ↦ true
  isPositive := fun _ a ha₀ ha₁ ↦ by
    have hopen : IsOpen {b : unitInterval | (b : ℝ) < a + 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hself : (a : ℝ) < a + 1 / 2 := by linarith
    have hnear : ∀ᶠ b : unitInterval in 𝓝 a, (b : ℝ) < a + 1 / 2 :=
      hopen.mem_nhds hself
    have hIco : (a : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨ha₀.le, by linarith⟩
    have hbase : base ((a : ℝ) : Circ) = a + 1 / 2 := by
      rw [base, liftIco_coe hIco]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with b hb hb'
    have hab : (a : ℝ) < b := hb
    have hbmem : (b : ℝ) + 1 ∈ Ico ((a : ℝ) + 1 / 2) ((a : ℝ) + 1 / 2 + 1) :=
      ⟨by linarith, by linarith⟩
    have hamem : (a : ℝ) + 1 ∈ Ico ((a : ℝ) + 1 / 2) ((a : ℝ) + 1 / 2 + 1) :=
      ⟨by linarith, by linarith⟩
    iterate 2 rw [circPath_apply]
    change 0 < (((1 : ℤˣ) : ℤ) : ℝ) *
      (liftIco (base ((a : ℝ) : Circ)) ((b : ℝ) : Circ) -
        liftIco (base ((a : ℝ) : Circ)) ((a : ℝ) : Circ))
    rw [hbase, ← AddCircle.coe_add_period 1 (b : ℝ), ← AddCircle.coe_add_period 1 (a : ℝ)]
    rw [liftIco_coe hbmem, liftIco_coe hamem]
    simp only [Units.val_one, Int.cast_one, one_mul]
    linarith

/-- The enriched π-system `(ω, g)` of §9.2 on the circle `ℝ/ℤ`, `π = π₁(ℝ/ℤ, 0)ᵐᵒᵖ`: `g` is the
π-system of the identity map (holonomy the generator `[S¹]` along the edge) and `ω` takes the
value `[S¹]` at the base vertex `0`, so that `(ωg)_e = [S¹] [S¹] [S¹]⁻¹`.
Catalogue: qt-def-enriched-system-g-on-t-and-the-induced-system-g. -/
def circleEnrichedSystem_prepWitness : EnrichedPiSystem (univ : Set circleX.M)
    (FundamentalGroup Circ 0)ᵐᵒᵖ circleX.baseVertices :=
  ⟨fun _ ↦ circHol circEdge,
    circSystem⟩

/-- The enriched π-system `circleEnrichedSystem_prepWitness` is characteristic: its π-system is
that of the characteristic map (the identity) of the circle. -/
def circleCharSystem_prepWitness :
    circleX.CharacteristicEnrichedSystem :=
  ⟨circleEnrichedSystem_prepWitness, circleX.charMap,
    ⟨id_vertex, fun _ ↦ rfl⟩,
    ContinuousMap.HomotopicRel.refl _⟩

end CircleWitness

section CanonicalOrientation

variable {Y : Type v} [TopologicalSpace Y] {y : Y}
  {N : XManifold.{u} Y y 1} [CWComplex (univ : Set N.M)]

/-- Characterisation (§9.4 Step 1 against §7.4): the edge orientation of a trivialization `t`
(the preferred charts, times their sign, increase along it) is a canonical orientation, so the
CW-decomposition, enumeration and orientation of `t` form an oriented CW-decomposition, and for
`ω = 1` and the system of `t` its module `A(M, ωg)` is the module `A(M, t) = ⨂_e L_{g_e}` of
§7.4. Catches a decomposition whose canonical orientation runs against the orientation of `M`
(then `t`'s orientation law builds no decomposition, and `A(M, ωg)` would be `⨂_e L_{g_e⁻¹}`).
Catalogue: qt-con-a-m-the-lattice-state-module-of-a-1-dimensional-x-manifold. -/
theorem stateModule_mk_trivialization (τ : N.Trivialization)
    (p : EnrichedPiSystem (univ : Set N.M) (FundamentalGroup Y y)ᵐᵒᵖ N.baseVertices)
    (hp : p.ω = 1) (hτ : p.system = τ.system) (f : (FundamentalGroup Y y)ᵐᵒᵖ →* π) :
    (XManifold.OrientedCWDecomposition.mk τ.isCWDecomposition τ.k τ.edge τ.positive
      τ.isPositive).stateModule 𝒜 f p = τ.latticeModule 𝒜 f :=
  stateModule_eq_latticeModule _ τ rfl p hp hτ f

end CanonicalOrientation

end LatticeStateSanity

end
