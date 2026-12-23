import Canon.Algebra.Vertex.Virasoro.Minimal
import Canon.Lemmas.ComplementaryLemmas.SectorSum
import Canon.Lemmas.ComplementaryLemmas.TrivialChiralAlgebra
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.FeiginFuchs
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.NullVector
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.StateSpace

/-!
# Tests for the Virasoro minimal models

* Every finite list of pairs of irreducible highest-weight representations of a chiral algebra, with
  integral spins, is the list of sectors of a state space; a representation may occur with several
  partners, and a pair several times.
* The trivial theory `ℂ`, at `c = 0`, is a minimal model, and a sum of copies of it is none, since
  the vacuum of a minimal model is unique.
* A free boson, with `c = 1`, is the chiral algebra of no minimal model.
* There are minimal models of the central charges `1/2` and `-22/5`. They have the chiral algebras of
  the Ising model and of the Lee–Yang model, but only the sector of the identity. In every minimal
  model of central charge `c₃ = 1/2` the weights of the primary fields lie in the Kac table
  `{0, 1/16, 1/2}`.
-/

noncomputable section

open VertexOperator ChiralAlgebra
open scoped TensorProduct DirectSum ComplexConjugate

universe u v

namespace ComplementaryLemmas.Minimal

section Sectors

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : ChiralAlgebra V}

/-- Any list of pairs of irreducible highest-weight representations with integral spins is the list
of sectors of a state space, whatever the repetitions in the list. -/
theorem exists_primaryDecomposition {ι : Type u} {L R : ι → Type v} [∀ i, AddCommGroup (L i)]
    [∀ i, Module ℂ (L i)] [∀ i, AddCommGroup (R i)] [∀ i, Module ℂ (R i)]
    {YL : ∀ i, V →ₗ[ℂ] VertexOperator ℂ (L i)} {YR : ∀ i, V →ₗ[ℂ] VertexOperator ℂ (R i)}
    {h hbar : ι → ℂ} (hL : ∀ i, IsHighestWeightSector A (YL i) (h i))
    (hR : ∀ i, IsHighestWeightSector A (YR i) (hbar i)) (hs : ∀ i, ∃ s : ℤ, h i - hbar i = s) :
    ∃ (Y Ybar : V →ₗ[ℂ] VertexOperator ℂ (⨁ i, L i ⊗[ℂ] R i))
      (D : PrimaryDecomposition.{u, v} A Y Ybar) (e : D.Label ≃ ι),
        ∀ φ, D.weight φ = h (e φ) ∧ D.weightBar φ = hbar (e φ) := by
  classical
  let D : PrimaryDecomposition.{u, v} A (leftField (N := R) YL) (rightField (M := L) YR) :=
    { Label := ι
      Left := L
      Right := R
      actionLeft := YL
      actionRight := YR
      weight := h
      weightBar := hbar
      isHighestWeightSector_left := hL
      isHighestWeightSector_right := hR
      exists_weight_sub_weightBar := hs
      equiv := LinearEquiv.refl ℂ _
      ncoeff_left := ncoeff_leftField YL
      ncoeff_right := ncoeff_rightField YR }
  exact ⟨_, _, D, Equiv.refl ι, fun _ => ⟨rfl, rfl⟩⟩

end Sectors

section Trivial

open TrivialChiralAlgebra

theorem isHighestWeightSector_field :
    IsHighestWeightSector TrivialChiralAlgebra.chiralAlgebra field 0 :=
  ⟨isRepresentation_field, isIrreducible_field, ⟨1, isHighestWeightVector_one⟩,
    fun _ => inferInstance⟩

/-- The state space `ℂ` has one sector, that of the identity. -/
def trivialDecomposition :
    PrimaryDecomposition.{0, 0} TrivialChiralAlgebra.chiralAlgebra field field where
  Label := Unit
  Left _ := ℂ
  Right _ := ℂ
  actionLeft _ := field
  actionRight _ := field
  weight _ := 0
  weightBar _ := 0
  isHighestWeightSector_left _ := isHighestWeightSector_field
  isHighestWeightSector_right _ := isHighestWeightSector_field
  exists_weight_sub_weightBar _ := ⟨0, by simp⟩
  equiv := lineEquiv
  ncoeff_left a n i x y := decomposition.ncoeff_left a n i x y
  ncoeff_right a n i x y := decomposition.ncoeff_right a n i x y

/-- The three-point vertex `(x, y, w) ↦ conj x * y * w`. -/
def trivialVertex : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ _ _ (fun x y => (conj x * y) • LinearMap.id)
    (by intros; simp [add_mul, add_smul]) (by intros; simp [mul_assoc, mul_smul])
    (by intros; simp [mul_add, add_smul]) (by intros; simp [mul_left_comm, mul_smul])

theorem trivialVertex_apply (x y w : ℂ) : trivialVertex x y w = conj x * y * w := rfl

/-- The trivial theory, at `c = 0`. -/
def trivialModel : VirasoroAlgebra.MinimalModel.{0, 0} ℂ ℂ where
  chiralAlgebra := TrivialChiralAlgebra.chiralAlgebra
  centralCharge_im := rfl
  centralCharge_re_lt_one := zero_lt_one
  eq_top_of_vacuum_mem N hN _ := (eq_bot_or_eq_top N).resolve_left fun h =>
    one_ne_zero ((Submodule.mem_bot ℂ).1 (h ▸ hN) : (1 : ℂ) = 0)
  isIrreducible_field := isIrreducible_field
  finite_highestWeights := by
    refine (Set.finite_singleton 0).subset ?_
    rintro h ⟨N, _, _, YN, -, -, ⟨x, hx, hh, -⟩, -⟩
    have h0 : ncoeff (YN 0) 1 x = h • x := hh
    rw [map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, eq_comm] at h0
    exact (smul_eq_zero.1 h0).resolve_right hx
  Y := field
  Ybar := field
  decomposition := trivialDecomposition
  finite_label := inferInstanceAs (Finite Unit)
  vacuum := 1
  mem_span_vacuum_iff x := by
    refine iff_of_true (Submodule.mem_span_singleton.2 ⟨x, mul_one x⟩) fun a n hn => ?_
    rw [ncoeff_field_apply, if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  vertex := trivialVertex
  isInvariantVertex := by
    refine ⟨(starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap, star_star, star_one ℂ, star_zero ℂ,
      fun a b n => ?_, ?_⟩
    · change star (ncoeff (field a) n b) = ncoeff (field (star a)) n (star b)
      rw [ncoeff_field_apply, ncoeff_field_apply]
      split_ifs
      · exact star_mul' a b
      · exact star_zero ℂ
    · rintro Z hZ a h h0 - m x y w
      obtain rfl : Z = field := by simpa using hZ
      have h0 : ncoeff (field 0) 1 a = (h : ℂ) • a := h0
      rw [ncoeff_field_apply, if_neg (by norm_num), eq_comm, smul_eq_zero,
        Nat.cast_eq_zero] at h0
      rw [finsum_eq_zero_of_forall_eq_zero fun i => by
        rw [ncoeff_field_apply, if_neg (by omega), map_zero, LinearMap.zero_apply, mul_zero],
        add_zero]
      change trivialVertex x y (ncoeff (field a) m w) =
        (-1) ^ h * trivialVertex (ncoeff (field (star a)) (2 * h - 2 - m) x) y w
      simp only [trivialVertex_apply, ncoeff_field_apply]
      rcases h0 with rfl | rfl
      · by_cases hm : m = -1
        · subst hm
          simp
          ring
        · rw [if_neg hm, if_neg (by push_cast; omega)]
          simp
      · simp
  vertex_ne_zero h := by
    simpa [trivialVertex_apply] using LinearMap.congr_fun₂ (LinearMap.congr_fun h 1) 1 1
  eq_zero_of_vertex_vacuum_left x h := by simpa [trivialVertex_apply] using h 1
  eq_zero_of_vertex_vacuum_right w h := by simpa [trivialVertex_apply] using h 1
  vertex_vacuum_right x y _ _ := by rw [trivialVertex_apply, trivialVertex_apply, mul_right_comm]

end Trivial

section Vacuum

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

theorem vacuum_ne_zero (M : VirasoroAlgebra.MinimalModel V H) : M.vacuum ≠ 0 := by
  intro h
  refine M.vertex_ne_zero (LinearMap.ext fun x => ?_)
  rw [M.eq_zero_of_vertex_vacuum_left x fun w => by rw [h, map_zero, LinearMap.zero_apply],
    map_zero, LinearMap.zero_apply]

/-- The modes of a chiral algebra on a line vanish on every representation, but for the one of index
`-1`. -/
theorem ncoeff_eq_zero {A : ChiralAlgebra ℂ} {YH : ℂ →ₗ[ℂ] VertexOperator ℂ H}
    (h : A.IsRepresentation YH) (a : ℂ) {n : ℤ} (hn : 0 ≤ n) : ncoeff (YH a) n = 0 := by
  have ha : (a / A.vacuum) • A.vacuum = a := div_mul_cancel₀ _ A.vacuum_ne_zero
  rw [← ha, map_smul, map_smul, Pi.smul_apply, h.1, if_neg (by omega), smul_zero]

/-- A minimal model with a line as its chiral algebra has a line as its state space: the vacuum is
unique, so that a sum of copies of the trivial theory is no minimal model. -/
theorem exists_smul_vacuum_eq (M : VirasoroAlgebra.MinimalModel ℂ H) (x : H) :
    ∃ r : ℂ, r • M.vacuum = x := by
  refine Submodule.mem_span_singleton.1 ((M.mem_span_vacuum_iff x).2 fun a n hn => ?_)
  obtain ⟨x, rfl⟩ := M.decomposition.equiv.surjective x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of φ x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul x y =>
      have hl := M.decomposition.ncoeff_left a n φ x y
      have hr := M.decomposition.ncoeff_right a n φ x y
      rw [ncoeff_eq_zero (M.decomposition.isHighestWeightSector_left φ).isRepresentation a hn,
        LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero, map_zero] at hl
      rw [ncoeff_eq_zero (M.decomposition.isHighestWeightSector_right φ).isRepresentation a hn,
        LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero, map_zero] at hr
      exact ⟨hl, hr⟩

/-- A free boson has central charge `1` and is not the chiral algebra of a minimal model. -/
theorem chiralAlgebra_ne_boson (M : VirasoroAlgebra.MinimalModel BosonFock.Fock H) :
    M.chiralAlgebra ≠ BosonFock.chiralAlgebra := fun h =>
  (h ▸ M.centralCharge_re_lt_one).ne rfl

end Vacuum

section KacTable

open VirasoroAlgebra

theorem unitaryCentralCharge_three : unitaryCentralCharge 3 = 1 / 2 := by
  norm_num [unitaryCentralCharge]

/-- The weights of the Ising model. -/
theorem kacTable_three : kacTable 3 = {0, 1 / 16, 1 / 2} := by
  ext h
  constructor
  · rintro ⟨r, s, hs, hsr, hr, rfl⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (r = 1 ∧ s = 1) ∨ (r = 2 ∧ s = 1) ∨ (r = 2 ∧ s = 2) := by
      push_cast at hr
      omega
    all_goals norm_num [kacWeight]
  · rintro (rfl | rfl | rfl)
    exacts [⟨1, 1, by norm_num [kacWeight]⟩, ⟨2, 2, by norm_num [kacWeight]⟩,
      ⟨2, 1, by norm_num [kacWeight]⟩]

variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

/-- The highest weights of the representations of the chiral algebra of a minimal model of central
charge `1/2` lie in the Kac table. -/
theorem exists_mem_kacTable (M : MinimalModel V H)
    (hc : M.chiralAlgebra.centralCharge = unitaryCentralCharge 3) {N : Type*} [AddCommGroup N]
    [Module ℂ N] {YN : V →ₗ[ℂ] VertexOperator ℂ N} {h : ℂ}
    (hN : IsHighestWeightSector M.chiralAlgebra YN h) : ∃ q ∈ kacTable 3, h = q := by
  obtain ⟨x, hx⟩ := hN.exists_isHighestWeightVector
  rw [unitaryCentralCharge_three, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hc
  rw [kacTable_three]
  rcases VirasoroVacuum.highestWeight_ising M.eq_top_of_vacuum_mem M.isIrreducible_field
    hN.isRepresentation hx hc with rfl | rfl | rfl
  exacts [⟨0, by simp⟩, ⟨1 / 2, by simp⟩, ⟨1 / 16, by simp⟩]

/-- The weights of the primary fields of a minimal model of central charge `1/2`. -/
theorem exists_weight_mem_kacTable (M : MinimalModel V H)
    (hc : M.chiralAlgebra.centralCharge = unitaryCentralCharge 3) (φ : M.decomposition.Label) :
    (∃ q ∈ kacTable 3, M.decomposition.weight φ = q) ∧
      ∃ q ∈ kacTable 3, M.decomposition.weightBar φ = q :=
  ⟨exists_mem_kacTable M hc (M.decomposition.isHighestWeightSector_left φ),
    exists_mem_kacTable M hc (M.decomposition.isHighestWeightSector_right φ)⟩

end KacTable

section Examples

open VirasoroVacuum

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}
  (H : IsVacuum L c Ω) {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : IsContravariant L Ω B)
  (hB' : ∀ v, B v = 0 → v = 0)

include hB hB'

omit hB hB' in
theorem eq_top_of_vacuum_mem (N : Submodule ℂ V) (hN : H.chiralAlgebra.vacuum ∈ N)
    (h : ∀ n : ℤ, ∀ x ∈ N,
      ncoeff (H.chiralAlgebra.field H.chiralAlgebra.conformalVector) n x ∈ N) : N = ⊤ :=
  H.eq_top N hN fun n v hv => by
    have h' := H.ncoeff_stateField_conformal (n + 1)
    rw [add_sub_cancel_right] at h'
    exact h' ▸ h (n + 1) v hv

/-- The chiral algebra itself is its representation of highest weight zero. -/
theorem isHighestWeightSector_stateField :
    IsHighestWeightSector H.chiralAlgebra H.stateField 0 where
  isRepresentation := ⟨H.chiralAlgebra.ncoeff_field_vacuum, H.chiralAlgebra.borcherds⟩
  isIrreducible := H.isIrreducible_field hB hB'
  exists_isHighestWeightVector := by
    refine ⟨Ω, H.ne_zero, ?_, fun a h _ n hn => ?_⟩
    · exact (H.chiralAlgebra.ncoeff_vacuum_of_nonneg _ 1 zero_le_one).trans (zero_smul ℂ Ω).symm
    · exact H.chiralAlgebra.ncoeff_vacuum_of_nonneg a _ (by omega)
  finiteDimensional_eigenspace μ := by
    have h := H.finiteDimensional_eigenspace μ
    have h' := H.ncoeff_stateField_conformal 1
    rw [sub_self] at h'
    rwa [← h'] at h

/-- The state space has one sector, that of the identity. -/
def vacuumDecomposition :
    PrimaryDecomposition.{0, u} H.chiralAlgebra (actionLeft H) (actionRight H) where
  Label := Unit
  Left _ := V
  Right _ := V
  actionLeft _ := H.stateField
  actionRight _ := H.stateField
  weight _ := 0
  weightBar _ := 0
  isHighestWeightSector_left _ := isHighestWeightSector_stateField H hB hB'
  isHighestWeightSector_right _ := isHighestWeightSector_stateField H hB hB'
  exists_weight_sub_weightBar _ := ⟨0, by simp⟩
  equiv := LinearEquiv.refl ℂ _
  ncoeff_left a n _ x y := ncoeff_actionLeft H a n x y
  ncoeff_right a n _ x y := ncoeff_actionRight H a n x y

/-- If the simple Virasoro vertex algebra of a real central charge `c < 1` has only finitely many
highest weights, then the sector of the identity is the state space of a minimal model. -/
theorem exists_minimalModel {r : ℝ} (hr : c = r) (hr1 : r < 1) {S : Set ℂ} (hS : S.Finite)
    (hw : ∀ {N : Type u} [AddCommGroup N] [Module ℂ N] {YN : V →ₗ[ℂ] VertexOperator ℂ N} {x : N}
      {h : ℂ}, H.chiralAlgebra.IsRepresentation YN → H.chiralAlgebra.IsHighestWeightVector YN x h →
        h ∈ S) :
    ∃ M : VirasoroAlgebra.MinimalModel.{0, u} V (StateSpace V),
      M.chiralAlgebra = H.chiralAlgebra := by
  obtain ⟨θ, hθ, hΩ, hL⟩ := H.exists_conjugation hB ⟨_, hr.symm⟩ hB'
  have ht (u : V) : H.vertex hB u Ω = B u := LinearMap.ext (H.vertex_vacuum hB u)
  exact ⟨
    { chiralAlgebra := H.chiralAlgebra
      centralCharge_im := (congrArg Complex.im hr).trans (Complex.ofReal_im _)
      centralCharge_re_lt_one := ((congrArg Complex.re hr).trans (Complex.ofReal_re _)).trans_lt hr1
      eq_top_of_vacuum_mem := eq_top_of_vacuum_mem H
      isIrreducible_field := H.isIrreducible_field hB hB'
      finite_highestWeights := by
        refine hS.subset ?_
        rintro h ⟨N, _, _, YN, hN⟩
        obtain ⟨x, hx⟩ := hN.exists_isHighestWeightVector
        exact hw hN.isRepresentation hx
      Y := actionLeft H
      Ybar := actionRight H
      decomposition := vacuumDecomposition H hB hB'
      finite_label := inferInstanceAs (Finite Unit)
      vacuum := state Ω Ω
      mem_span_vacuum_iff := mem_span_vacuum_iff H
      vertex := productVertex (H.vertex hB) θ
      isInvariantVertex := isInvariantVertex H hB hθ hΩ hL
      vertex_ne_zero := fun h => by
        have h1 := productVertex_state (H.vertex hB) θ Ω Ω Ω Ω Ω Ω
        rw [h, hΩ, H.vertex_vacuum, hB.apply_vacuum, mul_one] at h1
        exact zero_ne_one h1
      eq_zero_of_vertex_vacuum_left := fun x hx => eq_zero_of_productVertex_left hθ hB' ht hx
      eq_zero_of_vertex_vacuum_right := fun x hx =>
        eq_zero_of_productVertex_right hθ hB' ht hB.symm hx
      vertex_vacuum_right := fun _ y hx hx' => productVertex_vacuum_right H hB hL hx hx' y }, rfl⟩

omit H hB hB'

/-- There is a minimal model of central charge `1/2`: the sector of the identity of the Ising
model. -/
theorem exists_ising : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (K : Type)
    (_ : AddCommGroup K) (_ : Module ℂ K) (M : VirasoroAlgebra.MinimalModel.{0, 0} V K),
      M.chiralAlgebra.centralCharge = 1 / 2 := by
  obtain ⟨V, _, _, L, Ω, B, H, hB, hB'⟩ := exists_isVacuum (1 / 2)
  obtain ⟨M, hM⟩ := exists_minimalModel H hB hB' (r := 1 / 2) (by norm_num) (by norm_num)
    (Set.toFinite {0, 1 / 2, 1 / 16}) fun hN hx => highestWeight_ising (eq_top_of_vacuum_mem H)
      (H.isIrreducible_field hB hB') hN hx rfl
  exact ⟨V, _, _, StateSpace V, _, _, M, congrArg ChiralAlgebra.centralCharge hM⟩

/-- There is a minimal model of central charge `-22/5`: the sector of the identity of the Lee–Yang
model. -/
theorem exists_leeYang : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (K : Type)
    (_ : AddCommGroup K) (_ : Module ℂ K) (M : VirasoroAlgebra.MinimalModel.{0, 0} V K),
      M.chiralAlgebra.centralCharge = -22 / 5 := by
  obtain ⟨V, _, _, L, Ω, B, H, hB, hB'⟩ := exists_isVacuum (-22 / 5)
  obtain ⟨M, hM⟩ := exists_minimalModel H hB hB' (r := -22 / 5) (by norm_num) (by norm_num)
    (Set.toFinite {0, -1 / 5}) fun hN hx => highestWeight_leeYang (eq_top_of_vacuum_mem H)
      (H.isIrreducible_field hB hB') hN hx rfl
  exact ⟨V, _, _, StateSpace V, _, _, M, congrArg ChiralAlgebra.centralCharge hM⟩

end Examples

end ComplementaryLemmas.Minimal

end
