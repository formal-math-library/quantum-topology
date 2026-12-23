import Canon.AlgebraicTopology.TQFT.Equivariant.OpenClosed
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.CategoryTheory.Enriched.Basic

open TensorProduct

noncomputable section

namespace EquivariantOpenClosedTFTSanity

/-- `ρ_g` fixes the unit, `ρ_g(1_a) = 1_a` (forced by multiplicativity). -/
lemma ρ_one {K G B₀ : Type} [Field K] [Group G] (X : EquivariantOpenClosedAlgebra.{0} K G B₀)
    (a : B₀) (g : G) : X.ρ a a g (X.one a) = X.one a := by
  have e : X.ρ a a g (X.ρ a a g⁻¹ (X.one a)) = X.one a := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h := X.ρ_mul a a a g (X.one a) (X.ρ a a g⁻¹ (X.one a))
  rw [X.one_mul, e, X.mul_one] at h
  exact h.symm

/-- `ι` is compatible with transporting an element of `L` between equal degrees. -/
lemma ι_symm_congr {K G B₀ L : Type} [Field K] [Group G] [Ring L] [Algebra K L]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) {𝒜 : G → Submodule K L}
    (e : ∀ g, X.C g ≃ₗ[K] 𝒜 g) {g g' : G} (h : g = g') (a : B₀) (v : L) (hv : v ∈ 𝒜 g)
    (hv' : v ∈ 𝒜 g') : X.ι g a ((e g).symm ⟨v, hv⟩) = X.ι g' a ((e g').symm ⟨v, hv'⟩) := by
  subst h
  rfl

/-- The character `g ↦ gⁿ` of `ℤˣ` acting on `ℚ`. -/
def charRep (n : ℤ) : Representation ℚ ℤˣ ℚ where
  toFun g := (((g : ℤ) : ℚ) ^ n) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_zpow]; ring

/-- The defining property (7.25) of `ι^{g,a} = boundaryToBulk g a`,
`⟨φ, ι^{g,a}(ψ)⟩_C = θ_a(ι_{g⁻¹,a}(φ) ψ)`. -/
lemma closedPairing_boundaryToBulk {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (g : G) (a : B₀) (y : X.C g⁻¹)
    (ψ : X.O a a) :
    X.closedPairing g y (X.boundaryToBulk g a ψ) = X.trace a (X.mul a a a (X.ι g⁻¹ a y) ψ) := by
  have := X.closedPairing_isPerfPair g
  simp [EquivariantOpenClosedAlgebra.boundaryToBulk, OpenSectorAlgebra.pairing]

/-- `θ_b(ψ_i ψ^i) = 1` for the dual basis `ψ^i = dualVec b d i`. -/
lemma pairing_dualVec {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (b d : B₀) (i) :
    X.pairing b d (Module.finBasis K (X.O b d) i) (X.dualVec b d i) = 1 := by
  have := X.hasPerfectPairing.isPerfPair b d
  simp [EquivariantOpenClosedAlgebra.dualVec]

/-- `(x, y) ↦ x y` on `ℚ` is a perfect pairing. -/
lemma mul_isPerfPair : (LinearMap.mul ℚ ℚ).IsPerfPair :=
  .of_injective (fun x y h => by simpa using LinearMap.congr_fun h 1)
    (fun x y h => by simpa using LinearMap.congr_fun h 1)

/-- `(x, y) ↦ id (x y)` on `ℚ` is a perfect pairing. -/
lemma mul_id_isPerfPair : ((LinearMap.mul ℚ ℚ).compr₂ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).IsPerfPair :=
  .of_injective (fun x y h => by simpa using LinearMap.congr_fun h 1)
    (fun x y h => by simpa using LinearMap.congr_fun h 1)

/-- The one-dimensional brane model over `ℤˣ` described in the module docstring. -/
abbrev unitsModel : EquivariantOpenClosedAlgebra.{0} ℚ ℤˣ ℤ where
  O _ _ := ℚ
  mul _ _ _ := LinearMap.mul ℚ ℚ
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [_root_.mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace _ := LinearMap.id
  finite _ := inferInstance
  nondegenerate _ := ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩
  hasPerfectPairing :=
    ⟨fun _ _ => mul_id_isPerfPair, fun _ _ x y => by simp [OpenSectorAlgebra.pairing, mul_comm]⟩
  ρ a b := charRep (b - a)
  ρ_mul a b c g x y := by
    have hg : ((g : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero g)
    simp only [charRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.mul_apply', smul_eq_mul]
    rw [show c - a = (b - a) + (c - b) by ring, zpow_add₀ hg]
    ring
  trace_ρ a g x := by simp [charRep]
  C _ := ℚ
  closedPairing _ := LinearMap.mul ℚ ℚ
  closedPairing_isPerfPair _ := mul_isPerfPair
  ι g a := (((g : ℤ) : ℚ) ^ a) • LinearMap.id

/-- `ℤˣ` is abelian, so conjugation is trivial. -/
lemma units_conj (h g : ℤˣ) : h * g * h⁻¹ = g := by rw [mul_comm h g, mul_inv_cancel_right]

/-- `g ∈ ℤˣ` is nonzero in `ℚ`. -/
lemma units_cast_ne_zero (g : ℤˣ) : ((g : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero g)

/-- The cast of `g⁻¹ ∈ ℤˣ` to `ℚ` is the inverse of the cast of `g`. -/
lemma units_cast_inv (g : ℤˣ) : (((g⁻¹ : ℤˣ) : ℤ) : ℚ) = ((g : ℤ) : ℚ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Int.cast_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Int.cast_one])

/-- The line `ℚ [g]` of the group algebra `ℚ[ℤˣ]`. -/
def unitsPiece (g : ℤˣ) : Submodule ℚ (MonoidAlgebra ℚ ℤˣ) := ℚ ∙ MonoidAlgebra.single g 1

/-- The form `η(x, y)` = coefficient of `1` in `x y` on `ℚ[ℤˣ]`. -/
def unitsForm : LinearMap.BilinForm ℚ (MonoidAlgebra ℚ ℤˣ) :=
  (LinearMap.mul ℚ (MonoidAlgebra ℚ ℤˣ)).compr₂
    (Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)

/-- `η(x, y)` is the coefficient of `1` in `x y`. -/
lemma unitsForm_apply (x y : MonoidAlgebra ℚ ℤˣ) : unitsForm x y = (x * y).coeff 1 := rfl

/-- `η(r [α], s [β]) = r s` if `α β = 1` and `0` otherwise. -/
lemma unitsForm_single (α β : ℤˣ) (r s : ℚ) :
    unitsForm (MonoidAlgebra.single α r) (MonoidAlgebra.single β s) =
      if α * β = 1 then r * s else 0 := by
  classical
  rw [unitsForm_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- The elements of `ℚ [g]` are the `r [g]`. -/
lemma mem_unitsPiece {g : ℤˣ} {x : MonoidAlgebra ℚ ℤˣ} :
    x ∈ unitsPiece g ↔ ∃ r : ℚ, MonoidAlgebra.single g r = x := by
  simp [unitsPiece, Submodule.mem_span_singleton]

/-- `[g] ≠ 0` in `ℚ[ℤˣ]`. -/
lemma single_ne_zero' (g : ℤˣ) : MonoidAlgebra.single g (1 : ℚ) ≠ 0 := by simp

/-- `e_g : C_g = ℚ ≃ ℚ [g]`, `x ↦ x [g]`. -/
def unitsE (g : ℤˣ) : unitsModel.C g ≃ₗ[ℚ] unitsPiece g :=
  LinearEquiv.toSpanNonzeroSingleton ℚ _ _ (single_ne_zero' g)

/-- `e_g(x) = x [g]`. -/
lemma unitsE_apply (g : ℤˣ) (x : ℚ) :
    (unitsE g x : MonoidAlgebra ℚ ℤˣ) = MonoidAlgebra.single g x := by
  change x • MonoidAlgebra.single g (1 : ℚ) = _
  rw [MonoidAlgebra.smul_single', mul_one]

/-- `e_g⁻¹(r [g]) = r`. -/
lemma unitsE_symm (g : ℤˣ) (v : MonoidAlgebra ℚ ℤˣ) (hv : v ∈ unitsPiece g) (r : ℚ)
    (h : MonoidAlgebra.single g r = v) : (unitsE g).symm ⟨v, hv⟩ = r := by
  subst h
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (unitsE_apply g r).symm

/-- The projective trace of `r • id` is `r` times the rank. -/
lemma projectiveTrace_smul_id (M : Submodule ℚ (MonoidAlgebra ℚ ℤˣ)) [Module.Finite ℚ M]
    [Module.Projective ℚ M] (r : ℚ) :
    LinearMap.projectiveTrace ℚ M (r • LinearMap.id) = r * Module.finrank ℚ M := by
  have : LinearMap.projectiveTrace ℚ M = LinearMap.trace ℚ M := by
    rw [LinearMap.trace_eq_contract']
    rfl
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- A restriction of a map acting as `r •` is `r • id`. -/
lemma restrict_eq_smul_id {M : Submodule ℚ (MonoidAlgebra ℚ ℤˣ)}
    (f : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] MonoidAlgebra ℚ ℤˣ) (hf : ∀ a ∈ M, f a ∈ M) (r : ℚ)
    (h : ∀ a, f a = r • a) : f.restrict hf = r • LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (h x)

/-- Every piece `ℚ [g]` is a line. -/
lemma finrank_unitsPiece (g : ℤˣ) : Module.finrank ℚ (unitsPiece g) = 1 :=
  finrank_span_singleton (single_ne_zero' g)

/-- `ℚ[ℤˣ]`, graded by the lines `ℚ [g]`, with `η` the coefficient of `1` in the
product and the trivial action, is a crossed `ℤˣ`-algebra (Turaev (3.2.1)-(3.2.4)). -/
theorem unitsPiece_isCrossed : IsCrossedGroupAlgebra unitsPiece unitsForm 1 := by
  have hbasis : ⇑(MonoidAlgebra.basis ℤˣ ℚ) = fun g => MonoidAlgebra.single g 1 :=
    funext fun g => MonoidAlgebra.basis_apply ℚ g
  have hb : LinearIndependent ℚ (fun g : ℤˣ => MonoidAlgebra.single g (1 : ℚ)) :=
    hbasis ▸ (MonoidAlgebra.basis ℤˣ ℚ).linearIndependent
  refine
    { independent := hb.iSupIndep_span_singleton
      iSup_eq_top := ?_
      one_mem := mem_unitsPiece.2 ⟨1, rfl⟩
      mul_mem := fun α β a b ha hb => ?_
      projective := fun _ => inferInstance
      finite := fun _ => inferInstance
      isSymm := ⟨fun x y => by rw [unitsForm_apply, unitsForm_apply, mul_comm]⟩
      orthogonal := fun α β h a ha b hb => ?_
      isPerfPair := fun α => ?_
      assoc := fun a b c => by rw [unitsForm_apply, unitsForm_apply, mul_assoc]
      map_mem := fun β α a ha => by rw [units_conj]; simpa using ha
      form_map := fun _ _ _ => by simp
      map_eq_self := fun _ _ _ => by simp
      map_mul_eq := fun _ _ a b _ _ => by simp [mul_comm]
      trace_eq := fun α β c hc _ _ _ _ h₁ h₂ => ?_ }
  · change ⨆ g, (ℚ ∙ MonoidAlgebra.single g (1 : ℚ)) = ⊤
    rw [← Submodule.span_range_eq_iSup]
    exact hbasis ▸ (MonoidAlgebra.basis ℤˣ ℚ).span_eq
  · obtain ⟨r, rfl⟩ := mem_unitsPiece.1 ha
    obtain ⟨s, rfl⟩ := mem_unitsPiece.1 hb
    exact mem_unitsPiece.2 ⟨r * s, (MonoidAlgebra.single_mul_single _ _ _ _).symm⟩
  · obtain ⟨r, rfl⟩ := mem_unitsPiece.1 ha
    obtain ⟨s, rfl⟩ := mem_unitsPiece.1 hb
    rw [unitsForm_single, if_neg h]
  · refine .of_injective (fun x y h => ?_) (fun x y h => ?_)
    · obtain ⟨r, hr⟩ := mem_unitsPiece.1 x.2
      obtain ⟨s, hs⟩ := mem_unitsPiece.1 y.2
      have := LinearMap.congr_fun h ⟨MonoidAlgebra.single α⁻¹ 1, mem_unitsPiece.2 ⟨1, rfl⟩⟩
      simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, ← hr, ← hs,
        unitsForm_single, mul_inv_cancel, if_true, mul_one] at this
      exact Subtype.ext (by rw [← hr, ← hs, this])
    · obtain ⟨r, hr⟩ := mem_unitsPiece.1 x.2
      obtain ⟨s, hs⟩ := mem_unitsPiece.1 y.2
      have := LinearMap.congr_fun h ⟨MonoidAlgebra.single α 1, mem_unitsPiece.2 ⟨1, rfl⟩⟩
      simp only [LinearMap.flip_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply, ← hr,
        ← hs, unitsForm_single, mul_inv_cancel, if_true, one_mul] at this
      exact Subtype.ext (by rw [← hr, ← hs, this])
  · have hαβ : α * β * α⁻¹ * β⁻¹ = 1 := by
      rw [mul_right_comm α β, mul_inv_cancel, one_mul, mul_inv_cancel]
    obtain ⟨r, rfl⟩ := mem_unitsPiece.1 (hαβ ▸ hc)
    have hc' : ∀ x : MonoidAlgebra ℚ ℤˣ, MonoidAlgebra.single 1 r * x = r • x := fun x => by
      rw [← mul_one r, ← MonoidAlgebra.smul_single', ← MonoidAlgebra.one_def, smul_one_mul,
        mul_one]
    rw [restrict_eq_smul_id _ h₁ r (fun a => by simp [hc']),
      restrict_eq_smul_id _ h₂ r (fun b => by simp [hc']), projectiveTrace_smul_id,
      projectiveTrace_smul_id, finrank_unitsPiece, finrank_unitsPiece]

/-- Agreement: for the trivial bundle, whose trivialisations form the regular `G`-torsor `G`,
reading in the trivialisation `1` identifies the states with `O_ab`.
Catalogue: qt-con-the-g-action-rho-g-on-the-open-string-space-o-ab-from-bundle. -/
theorem trivializationEval_one_bijective {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b : B₀) :
    Function.Bijective (X.trivializationEval a b (T := G) 1) := by
  refine ⟨fun f f' h => ?_, fun x => ?_⟩
  · apply Subtype.ext
    funext g
    have h1 : (f : G → X.O a b) (g • 1) = X.ρ a b g ((f : G → X.O a b) 1) := f.2 g 1
    have h2 : (f' : G → X.O a b) (g • 1) = X.ρ a b g ((f' : G → X.O a b) 1) := f'.2 g 1
    have h3 : (f : G → X.O a b) 1 = (f' : G → X.O a b) 1 := h
    rw [smul_eq_mul, mul_one] at h1 h2
    rw [h1, h2, h3]
  · refine ⟨⟨fun g => X.ρ a b g x, fun g t => ?_⟩, ?_⟩
    · simp [smul_eq_mul, map_mul, Module.End.mul_apply]
    · simp [EquivariantOpenClosedAlgebra.trivializationEval]

/-- Agreement: for the regular torsor `T = G` the states are Mathlib's coinduced space
`coindV (id) ρ_ab = {f : G → O_ab | f (g h) = ρ_g (f h)}`.
Catalogue: qt-con-the-g-action-rho-g-on-the-open-string-space-o-ab-from-bundle. -/
theorem openStringStates_eq_coindV {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b : B₀) :
    X.openStringStates a b G = Representation.coindV (MonoidHom.id G) (X.ρ a b) := by
  ext f
  exact Iff.rfl

/-- Degenerate: for the one-point `G`-set (a trivialisation fixed by every `g`) the states are
the `ρ`-invariants of `O_ab`.
Catalogue: qt-con-the-g-action-rho-g-on-the-open-string-space-o-ab-from-bundle. -/
theorem mem_openStringStates_unit_iff {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b : B₀) (f : Unit → X.O a b) :
    f ∈ X.openStringStates a b Unit ↔ f () ∈ (X.ρ a b).invariants := by
  rw [Representation.mem_invariants]
  constructor
  · intro h g
    exact (h g ()).symm
  · intro h g t
    exact (h g).symm

/-- Characterisation: for every `G`-torsor `T` (free and transitive), reading in any trivialisation
`t` identifies the states with `O_ab`.
Catalogue: qt-con-the-g-action-rho-g-on-the-open-string-space-o-ab-from-bundle. -/
theorem trivializationEval_bijective {K G B₀ T : Type} [Field K] [Group G] [MulAction G T]
    [MulAction.IsPretransitive G T] (hfree : ∀ (g : G) (s : T), g • s = s → g = 1)
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b : B₀) (t : T) :
    Function.Bijective (X.trivializationEval a b t) := by
  choose γ hγ using fun s : T => MulAction.exists_smul_eq G t s
  have hγmul : ∀ (h : G) (s : T), γ (h • s) = h * γ s := fun h s => by
    refine inv_mul_eq_one.mp (hfree _ t ?_)
    rw [mul_smul, mul_smul, hγ, inv_smul_eq_iff, hγ]
  have hγt : γ t = 1 := hfree _ t (hγ t)
  refine ⟨fun f f' h => Subtype.ext (funext fun s => ?_), fun x => ?_⟩
  · have h1 : (f : T → X.O a b) (γ s • t) = X.ρ a b (γ s) ((f : T → X.O a b) t) := f.2 (γ s) t
    have h2 : (f' : T → X.O a b) (γ s • t) = X.ρ a b (γ s) ((f' : T → X.O a b) t) := f'.2 (γ s) t
    have h3 : (f : T → X.O a b) t = (f' : T → X.O a b) t := h
    rw [hγ] at h1 h2
    rw [h1, h2, h3]
  · refine ⟨⟨fun s => X.ρ a b (γ s) x, fun g s => ?_⟩, ?_⟩
    · simp only [hγmul, map_mul, Module.End.mul_apply]
    · change X.ρ a b (γ t) x = x
      rw [hγt, map_one, Module.End.one_apply]

/-- Characterisation: joining with the unit of `O_bb` applies the holonomy `g_a` of the brane `a`
to the first string, `ψ ⊗ 1_b ↦ ρ_{g_a}(ψ)`.
Catalogue: qt-con-the-equivariant-open-string-joining-map-o-ab-tensor-o-bc-o-a. -/
theorem openJoining_tmul_one {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (ga gb : G) (a b : B₀) (ψ : X.O a b) :
    X.openJoining ga gb a b b (ψ ⊗ₜ X.one b) = X.ρ a b ga ψ := by
  simp [EquivariantOpenClosedAlgebra.openJoining, ρ_one, X.mul_one]

/-- Agreement: with trivial holonomies the joining map is the product `O_ab ⊗ O_bc → O_ac` of the
non-equivariant theory.
Catalogue: qt-con-the-equivariant-open-string-joining-map-o-ab-tensor-o-bc-o-a. -/
theorem openJoining_one_one {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a b c : B₀) :
    X.openJoining 1 1 a b c = TensorProduct.lift (X.mul a b c) :=
  TensorProduct.ext' fun x y => by simp [EquivariantOpenClosedAlgebra.openJoining]

/-- Characterisation: the joining map is `G`-equivariant; translating both holonomies by `h` is
`ρ_h` on `O_ac`.
Catalogue: qt-con-the-equivariant-open-string-joining-map-o-ab-tensor-o-bc-o-a. -/
theorem openJoining_mul_left {K G B₀ : Type} [Field K] [Group G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (h ga gb : G) (a b c : B₀) (x : X.O a b)
    (y : X.O b c) :
    X.openJoining (h * ga) (h * gb) a b c (x ⊗ₜ y) =
      X.ρ a c h (X.openJoining ga gb a b c (x ⊗ₜ y)) := by
  simp [EquivariantOpenClosedAlgebra.openJoining, map_mul, Module.End.mul_apply, X.ρ_mul]

/-- Degenerate: absorbing the identity closed string `1 ∈ C` is the identity of `O_ab`.
Catalogue: qt-con-algebraic-maps-assigned-to-the-open-string-index-1-interior. -/
theorem closedAbsorption_tmul_one {K B₀ : Type} [Field K] {C : ClosedStringAlgebra.{0} K}
    {A : OpenSectorAlgebra.{0} K B₀} (T : OpenClosedTransition C A) (a b : B₀) (ψ : A.O a b) :
    T.closedAbsorption a b (ψ ⊗ₜ 1) = ψ := by
  simp [OpenClosedTransition.closedAbsorption, T.map_one, A.one_mul]

/-- Characterisation: the closed string may be absorbed at either end, `ι_a(φ) ψ = ψ ι_b(φ)`.
Catalogue: qt-con-algebraic-maps-assigned-to-the-open-string-index-1-interior. -/
theorem closedAbsorption_tmul {K B₀ : Type} [Field K] {C : ClosedStringAlgebra.{0} K}
    {A : OpenSectorAlgebra.{0} K B₀} (T : OpenClosedTransition C A) (a b : B₀) (ψ : A.O a b)
    (φ : C.carrier) : T.closedAbsorption a b (ψ ⊗ₜ φ) = A.mul a b b ψ (T.closedToOpen b φ) := by
  simp [OpenClosedTransition.closedAbsorption, T.central]

/-- Characterisation: contracting the reorganised pair against `χ ∈ O_da`, `χ' ∈ O_bc` gives
`θ_b(χ' ψ' χ ψ)`: the basis sum `Σᵢ ψ_i ⊗ ψ^i` is the copairing of `O_bd` and `O_db`.
Catalogue: qt-con-algebraic-maps-assigned-to-the-open-string-index-1-interior. -/
theorem reorganization_contract {K B₀ : Type} [Field K] (A : OpenSectorAlgebra.{0} K B₀)
    (hA : A.HasPerfectPairing) (a b c d : B₀) (ψ : A.O a b) (ψ' : A.O c d) (χ : A.O d a)
    (χ' : A.O b c) :
    TensorProduct.lid K K (TensorProduct.map (A.pairing d a χ) (A.pairing b c χ')
      (A.reorganization hA a b c d (ψ ⊗ₜ ψ'))) =
      A.pairing b d (A.mul b c d χ' ψ') (A.mul d a b χ ψ) := by
  have := hA.isPerfPair b d
  have := Module.IsReflexive.of_isPerfPair (A.pairing b d)
  have : Module.Finite K (A.O b d) := Module.instFiniteDimensionalOfIsReflexive K _
  have h1 : ∀ x : A.O b d,
      A.pairing d a χ (A.mul a b d ψ x) = A.pairing b d x (A.mul d a b χ ψ) := fun x => by
    rw [hA.symm b d]
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, A.mul_assoc]
  have h2 : ∀ y : A.O d b,
      A.pairing b c χ' (A.mul c d b ψ' y) = A.pairing b d (A.mul b c d χ' ψ') y := fun y => by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, A.mul_assoc]
  rw [OpenSectorAlgebra.reorganization, LinearMap.sum_apply, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.flip_apply, smul_eq_mul,
    h1, h2, LinearMap.apply_toPerfPair_flip, Module.Basis.coord_apply]
  conv_rhs => rw [← (Module.finBasis K (A.O b d)).sum_repr (A.mul b c d χ' ψ')]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Degenerate: with no open strings from `b` to `d` (`O_bd = 0`) the copairing is empty and the
reorganisation `O_ab ⊗ O_cd → O_ad ⊗ O_cb` vanishes.
Catalogue: qt-con-algebraic-maps-assigned-to-the-open-string-index-1-interior. -/
theorem reorganization_eq_zero_of_subsingleton {K B₀ : Type} [Field K]
    (A : OpenSectorAlgebra.{0} K B₀) (hA : A.HasPerfectPairing) (a b c d : B₀)
    [Subsingleton (A.O b d)] : A.reorganization hA a b c d = 0 := by
  rw [OpenSectorAlgebra.reorganization]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Subsingleton.elim (Module.finBasis K (A.O b d) i) 0, map_zero, TensorProduct.map_zero_left]

/-- In the untwisted sector the twisted centrality (7.24) is the non-equivariant
centrality (2.9), `ι_{1,a}(φ) ψ = ψ ι_{1,b}(φ)`. -/
lemma IsTwistedSewing.central_one {K G B₀ L : Type} [Field K] [Group G] [Ring L] [Algebra K L]
    {X : EquivariantOpenClosedAlgebra.{0} K G B₀} {𝒜 : G → Submodule K L}
    {η : LinearMap.BilinForm K L} {φ : G →* L ≃ₐ[K] L} {e : ∀ g, X.C g ≃ₗ[K] 𝒜 g}
    (hS : X.IsTwistedSewing 𝒜 η φ e) (a b : B₀) (x : X.C 1) (ψ : X.O a b) :
    X.mul a a b (X.ι 1 a x) ψ = X.mul a b b ψ (X.ι 1 b x) := by
  simpa using hS.central 1 a b x ψ

/-- Characterisation: `ι_{g,a}` lands in the `ρ_g`-invariants, `ρ_g(ι_{g,a}(φ)) = ι_{g,a}(φ)`
(from (7.21) and Turaev's condition (3.2.2) that `φ_g` fixes `C_g`).
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem IsTwistedSewing.ρ_ι_self {K G B₀ L : Type} [Field K] [Group G] [Ring L] [Algebra K L]
    {X : EquivariantOpenClosedAlgebra.{0} K G B₀} {𝒜 : G → Submodule K L}
    {η : LinearMap.BilinForm K L} {φ : G →* L ≃ₐ[K] L} {e : ∀ g, X.C g ≃ₗ[K] 𝒜 g}
    (hS : X.IsTwistedSewing 𝒜 η φ e) (g : G) (a : B₀) (x : X.C g) :
    X.ρ a a g (X.ι g a x) = X.ι g a x := by
  have hv : φ g (e g x : L) = e g x := hS.isCrossed.map_eq_self (e g x).2
  have hmem : φ g (e g x : L) ∈ 𝒜 g := by rw [hv]; exact (e g x).2
  rw [← hS.ι_equivariant g g a x, ι_symm_congr X e (mul_inv_cancel_right g g) a _ _ hmem]
  have : (⟨φ g (e g x : L), hmem⟩ : 𝒜 g) = e g x := Subtype.ext hv
  rw [this, LinearEquiv.symm_apply_apply]

/-- Test (`G` trivial), forward direction: a twisted sewing structure over the trivial group is
an `OpenClosedTransition` with `ι_a = ι_{1,a}` and `ι^a = ι^{1,a}` (through `f : C ≃ C_1` carrying
`θ_C(x y)` to the closed pairing and the product to that of the Turaev algebra), satisfying the
non-equivariant Cardy condition `ι_b ∘ ι^a = π^a_b = doubleTwist 1`.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem IsTwistedSewing.exists_openClosedTransition {K B₀ L : Type} [Field K] [Ring L]
    [Algebra K L] {X : EquivariantOpenClosedAlgebra.{0} K Unit B₀} {𝒜 : Unit → Submodule K L}
    {η : LinearMap.BilinForm K L} {φ : Unit →* L ≃ₐ[K] L} {e : ∀ g, X.C g ≃ₗ[K] 𝒜 g}
    (hS : X.IsTwistedSewing 𝒜 η φ e) (C : ClosedStringAlgebra.{0} K) (f : C.carrier ≃ₗ[K] X.C 1)
    (hform : ∀ x y : C.carrier, X.closedPairing 1 (f x) (f y) = C.form (x * y))
    (hmul : ∀ x y : C.carrier, (e 1 (f (x * y)) : L) = e 1 (f y) * e 1 (f x)) :
    ∃ T : OpenClosedTransition C X.toOpenSectorAlgebra,
      (∀ a, T.closedToOpen a = X.ι 1 a ∘ₗ f.toLinearMap) ∧
      (∀ a b, T.closedToOpen b ∘ₗ T.openToClosed a = X.doubleTwist 1 a b) := by
  have hone : (e 1 (f 1) : L) = 1 := by
    have hy₀ : (e 1 (f (f.symm ((e 1).symm ⟨1, hS.isCrossed.one_mem⟩))) : L) = 1 := by simp
    have h := hmul 1 (f.symm ((e 1).symm ⟨1, hS.isCrossed.one_mem⟩))
    rwa [one_mul, hy₀, one_mul, eq_comm] at h
  refine ⟨{ closedToOpen := fun a => X.ι 1 a ∘ₗ f.toLinearMap
            openToClosed := fun a => f.symm.toLinearMap ∘ₗ X.boundaryToBulk 1 a
            map_mul := fun a x y => ?_
            map_one := fun a => ?_
            central := fun a b x ψ => ?_
            adjoint := fun a ψ x => ?_ }, fun _ => rfl, fun a b => ?_⟩
  · have hv : (e 1 (f y) : L) * e 1 (f x) ∈ 𝒜 1 := by rw [← hmul]; exact (e 1 (f (x * y))).2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hS.ι_mul 1 1 a (f x) (f y), ι_symm_congr X e (mul_one 1) a _ _ hv]
    congr 1
    rw [LinearEquiv.eq_symm_apply]
    exact Subtype.ext (hmul x y)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← hS.ι_one a]
    congr 1
    rw [LinearEquiv.eq_symm_apply]
    exact Subtype.ext hone
  · exact IsTwistedSewing.central_one hS a b (f x) ψ
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [mul_comm, ← hform, LinearEquiv.apply_symm_apply]
    erw [closedPairing_boundaryToBulk]
    exact X.hasPerfectPairing.symm a a _ _
  · rw [← hS.cardy 1 a b]
    ext ψ
    simp

/-- Non-instance: if `ι_{1,a} = 0` while `1_a ≠ 0` the unit condition fails, so no Turaev algebra
makes `X` a twisted sewing structure.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem not_isTwistedSewing_of_ι_eq_zero {K G B₀ L : Type} [Field K] [Group G] [Ring L]
    [Algebra K L] (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (𝒜 : G → Submodule K L)
    (η : LinearMap.BilinForm K L) (φ : G →* L ≃ₐ[K] L) (e : ∀ g, X.C g ≃ₗ[K] 𝒜 g) (a : B₀)
    (hι : X.ι 1 a = 0) (ha : X.one a ≠ 0) : ¬ X.IsTwistedSewing 𝒜 η φ e := fun hS =>
  ha (by rw [← hS.ι_one a, hι, LinearMap.zero_apply])

/-- In the `ℤˣ` brane model `π_{g,ba} = g^{b-a} · id`; in particular `π_{1,ba} = id`.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem unitsModel_doubleTwist (g : ℤˣ) (a b : ℤ) :
    unitsModel.doubleTwist g a b = (((g : ℤ) : ℚ) ^ (b - a)) • LinearMap.id := by
  have hd : ∀ i, unitsModel.dualVec a b i * Module.finBasis ℚ (unitsModel.O a b) i = 1 :=
    fun i => by
      have := pairing_dualVec unitsModel a b i
      simpa [OpenSectorAlgebra.pairing, mul_comm] using this
  refine LinearMap.ext fun ψ => ?_
  rw [EquivariantOpenClosedAlgebra.doubleTwist, LinearMap.sum_apply]
  calc _ = ∑ i, ((g : ℤ) : ℚ) ^ (b - a) * ψ *
          (unitsModel.dualVec a b i * Module.finBasis ℚ (unitsModel.O a b) i) :=
        Finset.sum_congr rfl fun i _ => by
          simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', charRep,
            MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
            smul_eq_mul]
          ring
    _ = ((g : ℤ) : ℚ) ^ (b - a) * ψ := by
        simp only [hd, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [Module.finrank_self]

/-- Instance: the `ℤˣ` brane model satisfies the twisted sewing conditions with the Turaev algebra
`ℚ[ℤˣ]`, so `IsTwistedSewing` is satisfiable.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem unitsModel_isTwistedSewing :
    unitsModel.IsTwistedSewing unitsPiece unitsForm 1 unitsE where
  isCrossed := unitsPiece_isCrossed
  closedPairing_eq g x y := by
    rw [unitsE_apply, unitsE_apply, unitsForm_single, if_pos (inv_mul_cancel g)]
    rfl
  ι_equivariant h g a x := by
    rw [unitsE_symm _ _ _ x (by rw [MonoidHom.one_apply, AlgEquiv.one_apply, unitsE_apply,
      units_conj])]
    change (((h * g * h⁻¹ : ℤˣ) : ℤ) : ℚ) ^ a * x = charRep (a - a) h ((((g : ℤ) : ℚ) ^ a) * x)
    rw [units_conj]
    simp [charRep]
  ι_mul g₁ g₂ a x₁ x₂ := by
    rw [unitsE_symm _ _ _ (x₂ * x₁) (by rw [unitsE_apply, unitsE_apply,
      MonoidAlgebra.single_mul_single])]
    simp only [LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Units.val_mul, Int.cast_mul, mul_zpow]
    ring
  ι_one a := by
    rw [unitsE_symm 1 (1 : MonoidAlgebra ℚ ℤˣ) _ 1 rfl]
    simp
  central g a b x ψ := by
    simp only [charRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mul_apply',
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [show b = a + (b - a) by ring, zpow_add₀ (units_cast_ne_zero g), add_sub_cancel_left]
    ring
  cardy g a b := by
    refine LinearMap.ext fun ψ => ?_
    have hB : unitsModel.boundaryToBulk g a ψ = (((g : ℤ) : ℚ) ^ a)⁻¹ * ψ := by
      have h := closedPairing_boundaryToBulk unitsModel g a 1 ψ
      change 1 * unitsModel.boundaryToBulk g a ψ =
        ((((g⁻¹ : ℤˣ) : ℤ) : ℚ) ^ a * 1) * ψ at h
      rwa [one_mul, mul_one, units_cast_inv, inv_zpow] at h
    rw [LinearMap.comp_apply, hB, unitsModel_doubleTwist]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [zpow_sub₀ (units_cast_ne_zero g)]
    ring

/-- The twisting is visible in the model: `ι_{-1,1} = -id ≠ id = ι_{1,1}` on the brane
`a = 1` (the sign representation of `ℤˣ`), so the twisted sector `g = -1` acts non-trivially.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem unitsModel_ι_neg_one_ne : unitsModel.ι (-1) 1 ≠ unitsModel.ι 1 1 := by
  intro h
  have h1 := LinearMap.congr_fun h 1
  change (((-1 : ℤˣ) : ℤ) : ℚ) ^ (1 : ℤ) * 1 = (((1 : ℤˣ) : ℤ) : ℚ) ^ (1 : ℤ) * 1 at h1
  norm_num at h1

/-- `π_{-1,10} = -id` on `O_00 = ℚ`: the twisted double twist from the trivial brane `0`
to the sign brane `1` is multiplication by `(-1)^{1-0} = -1`, not the identity.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem unitsModel_doubleTwist_neg_one :
    unitsModel.doubleTwist (-1) 0 1 = (-1 : ℚ) • LinearMap.id := by
  rw [unitsModel_doubleTwist]
  norm_num

/-- Instance: the `ℤˣ` brane model, `G = ℤˣ`
non-trivial, with the sign brane twisting (`unitsModel_ι_neg_one_ne`), satisfies the twisted
sewing conditions with the Turaev algebra `ℚ[ℤˣ]`.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
theorem unitsModel_sewing : unitsModel.IsTwistedSewing unitsPiece unitsForm 1 unitsE :=
  unitsModel_isTwistedSewing

/-- Characterisation (§7.6): the disc with boundary condition `a` and an insertion `φ ∈ C_{k⁻¹}`
equals the capped disc with `B_a` inserted, `⟨φ, B_a⟩_C = θ_a(ι_{k⁻¹,a}(φ))`.
Catalogue: qt-def-boundary-state-3. -/
theorem closedPairing_boundaryState {K G B₀ : Type} [Field K] [Group G] [Fintype G]
    (X : EquivariantOpenClosedAlgebra.{0} K G B₀) (a : B₀) (k : G) (y : X.C k⁻¹) :
    X.closedPairing k y (X.boundaryState a k) = X.trace a (X.ι k⁻¹ a y) := by
  have := X.closedPairing_isPerfPair k
  change X.closedPairing k y (X.boundaryToBulk k a (X.one a)) = _
  simp [EquivariantOpenClosedAlgebra.boundaryToBulk, OpenSectorAlgebra.pairing, X.mul_one]

/-- In the `ℤˣ` brane model the boundary state of the brane `a` has component `(-1)ᵃ` in
the twisted sector `g = -1` (and `1` in the untwisted one): `B_a = Σ_g ι^{g,a}(1)` sees every
sector.
Catalogue: qt-def-boundary-state-3. -/
theorem unitsModel_boundaryState (a : ℤ) :
    unitsModel.boundaryState a (-1) = (-1 : ℚ) ^ a ∧ unitsModel.boundaryState a 1 = 1 := by
  have h₁ := closedPairing_boundaryState unitsModel a (-1) 1
  have h₂ := closedPairing_boundaryState unitsModel a 1 1
  simp at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Test (`G` trivial): `B_a` is the non-equivariant boundary state `ι^a(1_a)` of an
`OpenClosedTransition` whose closed algebra is identified with `C_1` by `f`.
Catalogue: qt-def-boundary-state-3. -/
theorem boundaryState_unit {K B₀ : Type} [Field K] (X : EquivariantOpenClosedAlgebra.{0} K Unit B₀)
    (C : ClosedStringAlgebra.{0} K) (T : OpenClosedTransition C X.toOpenSectorAlgebra)
    (f : C.carrier ≃ₗ[K] X.C 1)
    (hι : ∀ (a : B₀) (x : C.carrier), X.ι 1 a (f x) = T.closedToOpen a x)
    (hform : ∀ x y : C.carrier, X.closedPairing 1 (f x) (f y) = C.form (x * y)) (a : B₀) :
    X.boundaryState a 1 = f (T.openToClosed a (X.one a)) := by
  apply (X.closedPairing_isPerfPair 1).bijective_right.1
  refine LinearMap.ext fun (y : X.C 1) => ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  simp only [LinearMap.flip_apply]
  change X.closedPairing 1 (f x) (X.boundaryToBulk 1 a (X.one a)) = _
  erw [closedPairing_boundaryToBulk]
  rw [hform, mul_comm, T.adjoint, X.mul_one, X.one_mul]
  erw [hι]

open CategoryTheory MonoidalCategory in
/-- Agreement (§7.5): for a category enriched in `G`-representations (`Vect_G`), Mathlib's
`EnrichedCategory` is the source's notion: the composition `O_ab ⊗ O_bc → O_ac` is a map of
`G`-vector spaces, and the morphisms `b → a` of the associated ordinary category
(`ForgetEnrichment`, `Hom(𝟙, O_ab)`) are `F(O_ab) = O_ab^G`, read off by evaluation at `1`.
Catalogue: qt-def-enriched-category-2. -/
theorem enrichedCategory_vectG_agreement {k G C : Type} [Field k] [Group G]
    [EnrichedCategory (Rep.{0} k G) C] (a b c : C) :
    (∀ (g : G) (x : (a ⟶[Rep.{0} k G] b).V) (y : (b ⟶[Rep.{0} k G] c).V),
      (eComp (Rep.{0} k G) a b c).hom ((a ⟶[Rep.{0} k G] b).ρ g x ⊗ₜ
        (b ⟶[Rep.{0} k G] c).ρ g y) =
        (a ⟶[Rep.{0} k G] c).ρ g ((eComp (Rep.{0} k G) a b c).hom (x ⊗ₜ y))) ∧
    (∀ v : (a ⟶[Rep.{0} k G] b).V, v ∈ (a ⟶[Rep.{0} k G] b).ρ.invariants ↔
      ∃ f : ForgetEnrichment.of (Rep.{0} k G) a ⟶ ForgetEnrichment.of (Rep.{0} k G) b,
        (ForgetEnrichment.homTo (Rep.{0} k G) f).hom (1 : k) = v) ∧
    Function.Injective fun f : ForgetEnrichment.of (Rep.{0} k G) a ⟶
        ForgetEnrichment.of (Rep.{0} k G) b =>
      (ForgetEnrichment.homTo (Rep.{0} k G) f).hom (1 : k) := by
  refine ⟨fun g x y => ?_, fun v => ⟨fun hv => ?_, ?_⟩, fun f₁ f₂ h => ?_⟩
  · have := Rep.hom_comm_apply (eComp (Rep.{0} k G) a b c) g (x ⊗ₜ y)
    simpa [Representation.tprod_apply] using this
  · let φ : (Representation.trivial k G k).IntertwiningMap (a ⟶[Rep.{0} k G] b).ρ :=
      ⟨LinearMap.toSpanSingleton k _ v, fun g => by
        ext
        simpa using (hv g).symm⟩
    exact ⟨ForgetEnrichment.homOf (Rep.{0} k G)
      (ConcreteCategory.ofHom (C := Rep.{0} k G) (X := 𝟙_ _) φ), by simp [φ]⟩
  · rintro ⟨f, rfl⟩ g
    have := Rep.hom_comm_apply (ForgetEnrichment.homTo (Rep.{0} k G) f) g (1 : k)
    simpa using this.symm
  · rw [← ForgetEnrichment.homOf_homTo (Rep.{0} k G) f₁,
      ← ForgetEnrichment.homOf_homTo (Rep.{0} k G) f₂]
    congr 1
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
    exact h

end EquivariantOpenClosedTFTSanity
