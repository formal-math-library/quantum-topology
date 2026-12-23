import Canon.AlgebraicTopology.KTheory.Equivariant
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace EquivariantKTheorySanity

/-- `ℂ²`. -/
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)

/-- `U(2)` with the discrete topology. -/
def UnitaryDiscrete : Type := E2 ≃ₗᵢ[ℂ] E2

instance : Group UnitaryDiscrete := inferInstanceAs (Group (E2 ≃ₗᵢ[ℂ] E2))
instance : TopologicalSpace UnitaryDiscrete := ⊥
instance : DiscreteTopology UnitaryDiscrete := ⟨rfl⟩

/-- `U(2)` with the indiscrete topology. -/
def UnitaryIndiscrete : Type := E2 ≃ₗᵢ[ℂ] E2

instance : Group UnitaryIndiscrete := inferInstanceAs (Group (E2 ≃ₗᵢ[ℂ] E2))
instance : TopologicalSpace UnitaryIndiscrete := ⊤

/-- The coordinate swap `(z₀, z₁) ↦ (z₁, z₀)` of `ℂ²`. -/
def swap : E2 ≃ₗᵢ[ℂ] E2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 1)

/-- The defining representation of the discrete `U(2)` on `ℂ²`. -/
def repD : Representation ℂ UnitaryDiscrete E2 where
  toFun g := LinearIsometryEquiv.toLinearEquiv (E := E2) g |>.toLinearMap
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

/-- The defining representation of the indiscrete `U(2)` on `ℂ²`. -/
def repI : Representation ℂ UnitaryIndiscrete E2 where
  toFun g := LinearIsometryEquiv.toLinearEquiv (E := E2) g |>.toLinearMap
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

/-- The defining representation of the discrete `U(2)` as a unitary representation. -/
abbrev defining : UnitaryRepresentation UnitaryDiscrete where
  carrier := E2
  act := { toFun g := g, map_one' := rfl, map_mul' _ _ := rfl }
  continuous_act _ := continuous_of_discreteTopology

/-- The symmetric group `S₂ = Perm (Fin 2)` with the discrete topology, a compact group. -/
def Perm2 : Type := Equiv.Perm (Fin 2)

instance : Group Perm2 := inferInstanceAs (Group (Equiv.Perm (Fin 2)))
instance : TopologicalSpace Perm2 := ⊥
instance : DiscreteTopology Perm2 := ⟨rfl⟩
instance : Finite Perm2 := inferInstanceAs (Finite (Equiv.Perm (Fin 2)))

/-- The transposition of `S₂`. -/
def swapS : Perm2 := Equiv.swap (0 : Fin 2) 1

/-- The permutation representation of `S₂` on `ℂ²`, `σ ↦ (z ↦ z ∘ σ⁻¹)`. -/
abbrev permutation : UnitaryRepresentation Perm2 where
  carrier := E2
  act :=
    { toFun σ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (σ : Equiv.Perm (Fin 2))
      map_one' := LinearIsometryEquiv.ext fun _ => PiLp.ext fun _ => rfl
      map_mul' _ _ := LinearIsometryEquiv.ext fun _ => PiLp.ext fun _ => rfl }
  continuous_act _ := continuous_of_discreteTopology

/-- The point of `F_U(1₊)` carrying the single finite-dimensional subspace `W`. -/
def single1 {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (W : Submodule ℂ U)
    [FiniteDimensional ℂ W] : GammaSpace.SubspaceTuple U (FinBasedSet.plus 1) where
  space a := @Option.elim (Fin 1) (Submodule ℂ U) a ⊥ (fun _ => W)
  space_basepoint := rfl
  pairwise_isOrtho := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_right
    · obtain rfl : i = j := Subsingleton.elim i j
      exact (h rfl).elim
  finiteDimensional_iSup := by
    refine Submodule.finiteDimensional_of_le (?_ : _ ≤ W)
    refine iSup_le ?_
    rintro (_ | _)
    · exact (bot_le : (⊥ : Submodule ℂ U) ≤ W)
    · exact le_refl W

/-- Invariance, unfolded from `Representation.invtSubmodule`: every `g` maps `W` into itself. -/
theorem isInvariant_iff {G : Type} [Group G] [TopologicalSpace G] (𝒰 : UnitaryRepresentation G)
    (W : Submodule ℂ 𝒰.carrier) :
    𝒰.IsInvariant W ↔ ∀ g : G, W ≤ W.comap (𝒰.act g).toLinearEquiv.toLinearMap :=
  (Representation.mem_invtSubmodule _).trans Iff.rfl

/-- The defining representation of `U(2)` with the discrete topology is an object of `Rep_G`.
Catalogue: ht-con-equivariant-k-theory. -/
theorem isContinuous_repD : FDRep.IsContinuousComplex (FDRep.of repD) :=
  fun _ _ => continuous_of_discreteTopology

/-- The defining representation of `U(2)` with the indiscrete topology is not continuous.
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_isContinuous_repI : ¬ FDRep.IsContinuousComplex (FDRep.of repI) := by
  intro h
  have hc : Continuous fun g : UnitaryIndiscrete => repI g (EuclideanSpace.single 0 1) 0 :=
    h (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : E2) (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  rcases (TopologicalSpace.isOpen_top_iff _).1
    (hc.isOpen_preimage {(1 : ℂ)}ᶜ isOpen_compl_singleton) with h0 | h1
  · have hm : (LinearIsometryEquiv.neg ℂ : UnitaryIndiscrete) ∈
        (fun g : UnitaryIndiscrete => repI g (EuclideanSpace.single 0 1) 0) ⁻¹' {(1 : ℂ)}ᶜ := by
      change (-(EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) 0 ≠ 1
      norm_num
    rw [h0] at hm
    exact hm
  · have hm : (1 : UnitaryIndiscrete) ∈
        (fun g : UnitaryIndiscrete => repI g (EuclideanSpace.single 0 1) 0) ⁻¹' {(1 : ℂ)}ᶜ := by
      rw [h1]; exact Set.mem_univ _
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hm
    refine hm ?_
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 = 1
    simp only [Fin.isValue, PiLp.single_eq_same]

/-- The defining representation of `U(2)` with the indiscrete topology is not an object of `Rep_G`.
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_exists_continuousFDRep_repI :
    ¬ ∃ X : ContinuousFDRep UnitaryIndiscrete, X.obj = FDRep.of repI := by
  rintro ⟨X, hX⟩
  exact not_isContinuous_repI (hX ▸ X.property)

/-- There is a unitary representation of the discrete `U(2)` on which the group acts nontrivially.
Catalogue: ht-con-equivariant-k-theory. -/
theorem exists_unitaryRepresentation_act_ne :
    ∃ (𝒰 : UnitaryRepresentation UnitaryDiscrete) (g : UnitaryDiscrete) (v : 𝒰.carrier),
      𝒰.act g v ≠ v :=
  ⟨{ carrier := E2
     act := { toFun g := g, map_one' := rfl, map_mul' _ _ := rfl }
     continuous_act _ := continuous_of_discreteTopology },
    LinearIsometryEquiv.neg ℂ, EuclideanSpace.single 0 1, fun h => by
      have := congrArg (fun v : E2 => v 0) h
      change (-(EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) 0 =
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 at this
      norm_num at this⟩

/-- `ℂ²`, invariant but not fixed under `U(2)`, is a point of `F_G(1₊)` for the defining
representation.
Catalogue: ht-con-equivariant-k-theory. -/
theorem exists_invariantSubspaces_top :
    ∃ E : (GammaSpace.invariantSubspaces defining).obj.obj (FinBasedSet.plus 1),
      E.1.space (some 0) = ⊤ :=
  ⟨⟨single1 (⊤ : Submodule ℂ E2), fun a => (isInvariant_iff _ _).2 fun g => by
      rcases a with _ | _
      · exact bot_le
      · intro v _
        exact Submodule.mem_top⟩, rfl⟩

/-- The line `ℂ·e₀`, not invariant under the swap, is not a point of `F_G(1₊)` for the defining
representation.
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_exists_invariantSubspaces_line :
    ¬ ∃ E : (GammaSpace.invariantSubspaces defining).obj.obj (FinBasedSet.plus 1),
      E.1.space (some 0) = ℂ ∙ (EuclideanSpace.single 0 1 : E2) := by
  rintro ⟨E, hE⟩
  have hmem : (EuclideanSpace.single 0 1 : E2) ∈ E.1.space (some 0) := by
    rw [hE]; exact Submodule.mem_span_singleton_self _
  have h := (Representation.mem_invtSubmodule _).1 (E.2 (some 0)) (swap : UnitaryDiscrete) hmem
  rw [hE, Submodule.mem_comap] at h
  change swap (EuclideanSpace.single 0 1) ∈ _ at h
  simp only [swap, LinearIsometryEquiv.piLpCongrLeft_single, Equiv.swap_apply_left] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have := congrArg (fun v : E2 => v 1) hc
  simp only [Fin.isValue, PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true,
    PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, zero_ne_one] at this

/-- A unitary representation with trivial action is never a complete `U(2)`-universe: the defining
representation does not embed equivariantly.
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_isCompleteUniverse_trivial (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    ¬ ({ carrier := U, act := 1, continuous_act := fun _ => continuous_const } :
      UnitaryRepresentation UnitaryDiscrete).IsCompleteUniverse := by
  intro h
  obtain ⟨f, hf⟩ := h defining inferInstance
  have h2 : f (-(EuclideanSpace.single 0 1 : E2)) = f (EuclideanSpace.single 0 1) :=
    hf (LinearIsometryEquiv.neg ℂ : UnitaryDiscrete) (EuclideanSpace.single 0 1)
  rw [map_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · have := f.norm_map (EuclideanSpace.single 0 1 : E2)
    rw [h2, norm_zero] at this
    simp only [Fin.isValue, PiLp.norm_single, norm_one, zero_ne_one] at this

/-- The finite-dimensional defining representation `ℂ²` is not a complete `U(2)`-universe (the
trivial representation `ℂ³` does not embed).
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_isCompleteUniverse_defining : ¬ defining.IsCompleteUniverse := by
  intro h
  obtain ⟨f, -⟩ := h
    { carrier := EuclideanSpace ℂ (Fin 3), act := 1, continuous_act := fun _ => continuous_const }
    (inferInstance : FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 3)))
  have := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) ≤ Module.finrank ℂ E2 at this
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
  omega

/-- In `ku^{BG}(1₊)` for a complete `S₂`-universe, the image of the permutation representation is
a point with a 2-dimensional subspace.
Catalogue: ht-con-equivariant-k-theory. -/
theorem exists_equivariantKTheory_finrank_two
    (𝒰 : {𝒰 : UnitaryRepresentation Perm2 // 𝒰.IsCompleteUniverse}) :
    ∃ E : (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1),
      Module.finrank ℂ (E.1.space (some 0)) = 2 := by
  obtain ⟨f, hf⟩ := 𝒰.2 permutation inferInstance
  refine ⟨⟨single1 (LinearMap.range f.toLinearMap), fun a => (isInvariant_iff _ _).2 fun g => ?_⟩,
    ?_⟩
  · rcases a with _ | _
    · exact bot_le
    · intro x hx
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨permutation.act g v, hf g v⟩)
  · change Module.finrank ℂ (LinearMap.range f.toLinearMap) = 2
    rw [LinearMap.finrank_range_of_inj f.injective, finrank_euclideanSpace_fin]

/-- In `ku^{BG}(1₊)` for a complete `S₂`-universe, the line through the image of `e₀` under an
equivariant embedding of the permutation representation is not a point.
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_exists_equivariantKTheory_line
    (𝒰 : {𝒰 : UnitaryRepresentation Perm2 // 𝒰.IsCompleteUniverse})
    (f : E2 →ₗᵢ[ℂ] 𝒰.1.carrier)
    (hf : ∀ (g : Perm2) (v : E2), f (permutation.act g v) = 𝒰.1.act g (f v)) :
    ¬ ∃ E : (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1),
      E.1.space (some 0) = ℂ ∙ f (EuclideanSpace.single 0 1) := by
  rintro ⟨E, hE⟩
  have hmem : f (EuclideanSpace.single 0 1) ∈ E.1.space (some 0) := by
    rw [hE]; exact Submodule.mem_span_singleton_self _
  have h := (Representation.mem_invtSubmodule _).1 (E.2 (some 0)) swapS hmem
  rw [hE, Submodule.mem_comap] at h
  change 𝒰.1.act swapS (f (EuclideanSpace.single 0 1)) ∈ _ at h
  rw [← hf swapS] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  rw [← map_smul] at hc
  have := congrArg (fun v : E2 => v 1) (f.injective hc)
  change (c • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 =
    swap (EuclideanSpace.single 0 1) 1 at this
  simp only [Fin.isValue, PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true,
    PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, swap, LinearIsometryEquiv.piLpCongrLeft_single,
    Equiv.swap_apply_left, PiLp.single_eq_same, zero_ne_one] at this

/-- The unit vectors of `ℂ^∞` are orthonormal. -/
theorem orthonormal_unitVector : Orthonormal ℂ GammaSpace.unitVector := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [Submodule.coe_inner, GammaSpace.unitVector, lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_one, Complex.coe_algebraMap,
      Complex.ofReal_one, one_pow, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, RCLike.inner_apply, map_one,
      mul_one, ↓reduceIte]

/-- `ℂ^∞` with the trivial action of the trivial group. -/
abbrev trivialInfinity : UnitaryRepresentation Unit :=
  UnitaryRepresentation.mk (↥GammaSpace.complexInfinity)
    (1 : Unit →* (GammaSpace.complexInfinity ≃ₗᵢ[ℂ] GammaSpace.complexInfinity))
    (fun _ => continuous_const)

/-- `ℂ^∞` is a complete universe for the trivial group.
Catalogue: ht-con-equivariant-k-theory. -/
theorem trivialInfinity_isCompleteUniverse : trivialInfinity.IsCompleteUniverse := by
  intro V hV
  let b := stdOrthonormalBasis ℂ V.carrier
  let f : V.carrier →ₗ[ℂ] GammaSpace.complexInfinity :=
    b.toBasis.constr ℂ (fun i => GammaSpace.unitVector (i : ℕ))
  have hf : Orthonormal ℂ (f ∘ b.toBasis) := by
    have : ⇑f ∘ ⇑b.toBasis = fun i : Fin (Module.finrank ℂ V.carrier) =>
        GammaSpace.unitVector (i : ℕ) := by
      ext1 i
      simp only [OrthonormalBasis.coe_toBasis, Function.comp_apply,
        Module.Basis.constr_apply_fintype, OrthonormalBasis.coe_toBasis_repr,
        LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv, OrthonormalBasis.repr_self,
        WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
        WithLp.addEquiv_apply, PiLp.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, f]
    rw [this]
    exact orthonormal_unitVector.comp (fun i : Fin _ => (i : ℕ)) Fin.val_injective
  have hb : Orthonormal ℂ b.toBasis := by
    simpa only [OrthonormalBasis.coe_toBasis] using b.orthonormal
  refine ⟨f.isometryOfOrthonormal (v := b.toBasis) hb hf, ?_⟩
  intro g v
  have h1 : V.act g = 1 := by rw [Subsingleton.elim g 1, map_one]
  rw [h1]
  rfl

/-- For a trivial action, the invariant-subspace Γ-space is the non-equivariant one. -/
def invariantSubspacesIsoOfTrivial {G : Type} [Group G] [TopologicalSpace G]
    (𝒰 : UnitaryRepresentation G) (h : ∀ g, 𝒰.act g = 1) :
    GammaSpace.invariantSubspaces 𝒰 ≅ GammaSpace.orthogonalSubspaces 𝒰.carrier := by
  have hinv : ∀ W : Submodule ℂ 𝒰.carrier, 𝒰.IsInvariant W := fun W =>
      (isInvariant_iff _ _).2 fun g w hw => by
    change 𝒰.act g w ∈ W
    rw [h g]
    exact hw
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun A => TopCat.isoOfHomeo
    { toEquiv := Equiv.subtypeUnivEquiv (fun E a => hinv (E.space a))
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }) ?_)
  intro A B f
  ext x
  rfl

/-- For the trivial group and the universe `ℂ^∞` (trivial action), `ku^{BG}` is the
library's Γ-space `GammaSpace.kTheory` of `ku`.
Catalogue: ht-con-equivariant-k-theory. -/
theorem equivariantKTheory_trivialInfinity :
    Nonempty (GammaSpace.equivariantKTheory ⟨trivialInfinity, trivialInfinity_isCompleteUniverse⟩
      ≅ GammaSpace.kTheory) :=
  ⟨invariantSubspacesIsoOfTrivial trivialInfinity fun g => by rw [Subsingleton.elim g 1, map_one]⟩

section SignUniverse

open GammaSpace
open scoped InnerProductSpace

/-- `ℂ^∞`. -/
abbrev Cinf : Type := ↥GammaSpace.complexInfinity

/-- The vectors `lp.single 2 i 1` of `ℓ²` are orthonormal. -/
theorem orthonormal_lpSingle :
    Orthonormal ℂ fun i : ℕ => (lp.single 2 i (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) :=
  orthonormal_unitVector.comp_linearIsometry complexInfinity.subtypeₗᵢ

/-- The standard basis `(eᵢ)` of `ℂ^∞`. -/
def basisInf : Module.Basis ℕ ℂ Cinf := Module.Basis.span orthonormal_lpSingle.linearIndependent

/-- The standard basis of `ℂ^∞` is the family of unit vectors. -/
theorem basisInf_apply (i : ℕ) : basisInf i = unitVector i :=
  (Module.Basis.span_apply orthonormal_lpSingle.linearIndependent i).trans rfl

/-- The standard basis of `ℂ^∞` is orthonormal. -/
theorem orthonormal_basisInf : Orthonormal ℂ basisInf := by
  convert orthonormal_unitVector using 1
  exact funext basisInf_apply

/-- The linear isometry `eᵢ ↦ φ i` of `ℂ^∞`, for an orthonormal family `φ`. -/
def ofOrthonormal (φ : ℕ → Cinf) (hφ : Orthonormal ℂ φ) : Cinf →ₗᵢ[ℂ] Cinf :=
  (basisInf.constr ℂ φ).isometryOfOrthonormal orthonormal_basisInf (by
    convert hφ using 1
    exact funext fun i => basisInf.constr_basis ℂ _ i)

/-- `ofOrthonormal φ` sends `eᵢ` to `φ i`. -/
theorem ofOrthonormal_unitVector (φ : ℕ → Cinf) (hφ : Orthonormal ℂ φ) (i : ℕ) :
    ofOrthonormal φ hφ (unitVector i) = φ i := by
  rw [← basisInf_apply]
  exact basisInf.constr_basis ℂ _ i

/-- `eₖ ↦ e₂ₖ`. -/
def ev : Cinf →ₗᵢ[ℂ] Cinf :=
  ofOrthonormal (fun k => unitVector (2 * k))
    (orthonormal_unitVector.comp _ fun _ _ h => Nat.eq_of_mul_eq_mul_left two_pos h)

/-- `eₖ ↦ e₂ₖ₊₁`. -/
def od : Cinf →ₗᵢ[ℂ] Cinf :=
  ofOrthonormal (fun k => unitVector (2 * k + 1))
    (orthonormal_unitVector.comp _ fun _ _ h => by omega)

/-- The family `(-1)ᵏ eₖ` is orthonormal. -/
theorem orthonormal_sign : Orthonormal ℂ fun k : ℕ => ((-1 : ℂ) ^ k) • unitVector k := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
    inner_smul_right, ← Submodule.coe_inner, orthonormal_iff_ite.1 orthonormal_unitVector]
  split_ifs with h
  · subst h
    simp only [map_pow, map_neg, map_one, mul_one, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow]
  · simp only [mul_zero]

/-- The sign involution `eₖ ↦ (-1)ᵏ eₖ`. -/
def sgn : Cinf →ₗᵢ[ℂ] Cinf :=
  ofOrthonormal (fun k => ((-1 : ℂ) ^ k) • unitVector k) orthonormal_sign

/-- Linear maps out of `ℂ^∞` agreeing on the unit vectors are equal. -/
theorem linearMap_ext {M : Type} [AddCommGroup M] [Module ℂ M] {f₁ f₂ : Cinf →ₗ[ℂ] M}
    (h : ∀ i, f₁ (unitVector i) = f₂ (unitVector i)) : f₁ = f₂ :=
  basisInf.ext fun i => by rw [basisInf_apply]; exact h i

/-- `sgn` is an involution. -/
theorem sgn_sgn (x : Cinf) : sgn (sgn x) = x := by
  have : sgn.toLinearMap ∘ₗ sgn.toLinearMap = LinearMap.id := linearMap_ext fun i => by
    simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
      LinearMap.id_coe, id_eq, sgn, ofOrthonormal_unitVector, map_smul, smul_smul, ← mul_pow,
      neg_mul, one_mul, neg_neg, one_pow, one_smul]
  exact congrArg (fun f : Cinf →ₗ[ℂ] Cinf => f x) this

/-- `sgn` fixes the image of `ev`. -/
theorem sgn_ev (x : Cinf) : sgn (ev x) = ev x := by
  have : sgn.toLinearMap ∘ₗ ev.toLinearMap = ev.toLinearMap := linearMap_ext fun i => by
    simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply, sgn, ev,
      ofOrthonormal_unitVector, pow_mul, neg_one_sq, one_pow, one_smul]
  exact congrArg (fun f : Cinf →ₗ[ℂ] Cinf => f x) this

/-- `sgn` negates the image of `od`. -/
theorem sgn_od (x : Cinf) : sgn (od x) = -od x := by
  have : sgn.toLinearMap ∘ₗ od.toLinearMap = -od.toLinearMap := linearMap_ext fun i => by
    have h : (-1 : ℂ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply, sgn, od,
      ofOrthonormal_unitVector, h, neg_smul, one_smul, LinearMap.neg_apply]
  exact congrArg (fun f : Cinf →ₗ[ℂ] Cinf => f x) this

/-- The range of `ofOrthonormal φ` is the span of `φ`. -/
theorem range_ofOrthonormal (φ : ℕ → Cinf) (hφ : Orthonormal ℂ φ) :
    LinearMap.range (ofOrthonormal φ hφ).toLinearMap = Submodule.span ℂ (Set.range φ) := by
  rw [LinearMap.range_eq_map, ← basisInf.span_eq, Submodule.map_span, ← Set.range_comp]
  congr 2
  exact funext fun i => by
    rw [Function.comp_apply, basisInf_apply]
    exact ofOrthonormal_unitVector φ hφ i

/-- The images of `ev` and `od` are orthogonal. -/
theorem inner_ev_od (x y : Cinf) : ⟪ev x, od y⟫_ℂ = 0 := by
  have h : LinearMap.range ev.toLinearMap ⟂ LinearMap.range od.toLinearMap := by
    rw [ev, od, range_ofOrthonormal, range_ofOrthonormal, Submodule.isOrtho_span]
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact orthonormal_unitVector.2 (by omega)
  exact h.inner_eq (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ y)

/-- The sign involution as a linear isometric equivalence. -/
def sgnEquiv : Cinf ≃ₗᵢ[ℂ] Cinf :=
  LinearIsometryEquiv.ofSurjective sgn fun x => ⟨sgn x, sgn_sgn x⟩

instance : DecidableEq Perm2 := inferInstanceAs (DecidableEq (Equiv.Perm (Fin 2)))

/-- `S₂ = {1, swapS}`. -/
theorem perm2_cases (σ : Perm2) : σ = 1 ∨ σ = swapS := by
  revert σ
  show ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1
  decide

/-- The transposition is not the identity. -/
theorem swapS_ne_one : swapS ≠ 1 := by
  show Equiv.swap (0 : Fin 2) 1 ≠ 1
  decide

/-- The transposition is an involution. -/
theorem swapS_mul_swapS : swapS * swapS = 1 := by
  show Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1
  decide

/-- The action of `S₂` on `ℂ^∞`: the transposition acts by `eₖ ↦ (-1)ᵏ eₖ`. -/
def signAct : Perm2 →* (Cinf ≃ₗᵢ[ℂ] Cinf) where
  toFun σ := if σ = 1 then LinearIsometryEquiv.refl ℂ Cinf else sgnEquiv
  map_one' := if_pos rfl
  map_mul' σ τ := by
    rcases perm2_cases σ with rfl | rfl <;> rcases perm2_cases τ with rfl | rfl
    · simp only [mul_one, ↓reduceIte]; rfl
    · simp only [one_mul, swapS_ne_one, ↓reduceIte]; rfl
    · simp only [mul_one, swapS_ne_one, ↓reduceIte]; rfl
    · simp only [swapS_mul_swapS, swapS_ne_one, ↓reduceIte]
      exact LinearIsometryEquiv.ext fun x => (sgn_sgn x).symm

/-- The `S₂`-universe `ℂ^∞` with the sign action of the transposition. -/
abbrev signUniverse : UnitaryRepresentation Perm2 where
  carrier := Cinf
  act := signAct
  continuous_act _ := continuous_of_discreteTopology

/-- The transposition acts on `ℂ^∞` by `sgn`. -/
theorem signAct_swapS (x : Cinf) : signAct swapS x = sgn x := by
  simp only [signAct, MonoidHom.coe_mk, OneHom.coe_mk, swapS_ne_one, ↓reduceIte]; rfl

/-- `ℂ^∞` with the sign action is a complete `S₂`-universe: a finite-dimensional unitary
`S₂`-representation `V` (swap `T`) embeds by `v ↦ ev (g (P₊ v)) + od (g (P₋ v))`, where
`P± = (1 ± T)/2` and `g : V → ℂ^∞` is any isometry.
Catalogue: ht-con-equivariant-k-theory. -/
theorem signUniverse_isCompleteUniverse : signUniverse.IsCompleteUniverse := by
  intro V hV
  obtain ⟨g, -⟩ := trivialInfinity_isCompleteUniverse
    ⟨V.carrier, 1, fun _ => continuous_const⟩ hV
  let T := V.act swapS
  have hT : ∀ v, T (T v) = v := fun v => by
    have := congrArg (fun e : V.carrier ≃ₗᵢ[ℂ] V.carrier => e v)
      ((V.act.map_mul swapS swapS).symm.trans (by rw [swapS_mul_swapS, map_one]))
    exact this
  let Pp : V.carrier →ₗ[ℂ] V.carrier := (1 / 2 : ℂ) • (LinearMap.id + T.toLinearMap)
  let Pm : V.carrier →ₗ[ℂ] V.carrier := (1 / 2 : ℂ) • (LinearMap.id - T.toLinearMap)
  have hPp : ∀ v, Pp v = (1 / 2 : ℂ) • (v + T v) := fun _ => rfl
  have hPm : ∀ v, Pm v = (1 / 2 : ℂ) • (v - T v) := fun _ => rfl
  let F : V.carrier →ₗ[ℂ] Cinf := ev.toLinearMap ∘ₗ g.toLinearMap ∘ₗ Pp +
    od.toLinearMap ∘ₗ g.toLinearMap ∘ₗ Pm
  have hF : ∀ v, F v = ev (g (Pp v)) + od (g (Pm v)) := fun _ => rfl
  have hTv : ∀ v, ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := fun v => by
    calc ⟪T v, v⟫_ℂ = ⟪T v, T (T v)⟫_ℂ := by rw [hT]
      _ = ⟪v, T v⟫_ℂ := T.inner_map_map _ _
  have horth : ∀ v, ⟪Pp v, Pm v⟫_ℂ = 0 := fun v => by
    rw [hPp, hPm, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, hTv, T.inner_map_map]
    ring
  have hsum : ∀ v, Pp v + Pm v = v := fun v => by
    rw [hPp, hPm, ← smul_add]
    rw [show v + T v + (v - T v) = (2 : ℂ) • v by rw [two_smul]; abel, smul_smul]
    norm_num
  have hnorm : ∀ v, ‖F v‖ = ‖v‖ := fun v => by
    have h2 : ‖F v‖ * ‖F v‖ = ‖v‖ * ‖v‖ := by
      rw [hF, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_ev_od _ _),
        LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometry.norm_map,
        LinearIsometry.norm_map, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (horth v), hsum]
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h2
  refine ⟨{ toLinearMap := F, norm_map' := hnorm }, fun σ v => ?_⟩
  rcases perm2_cases σ with rfl | rfl
  · simp only [map_one, LinearIsometryEquiv.coe_one, id_eq]
  · change F (T v) = signAct swapS (F v)
    have hp : Pp (T v) = Pp v := by rw [hPp, hPp, hT, add_comm]
    have hm : Pm (T v) = -Pm v := by rw [hPm, hPm, hT, ← smul_neg, neg_sub]
    rw [signAct_swapS, hF, hF, hp, hm, map_neg, map_neg, map_add, sgn_ev, sgn_od]

/-- The complete `S₂`-universe, as the parameter of `ku^{BG}`. -/
abbrev signUniverse' : {𝒰 : UnitaryRepresentation Perm2 // 𝒰.IsCompleteUniverse} :=
  ⟨signUniverse, signUniverse_isCompleteUniverse⟩

/-- In `ku^{S₂}(1₊)` for the sign universe, the image of the permutation representation is a point
with a 2-dimensional subspace.
Catalogue: ht-con-equivariant-k-theory. -/
theorem exists_equivariantKTheory_signUniverse_finrank_two :
    ∃ E : (GammaSpace.equivariantKTheory signUniverse').obj.obj (FinBasedSet.plus 1),
      Module.finrank ℂ (E.1.space (some 0)) = 2 :=
  exists_equivariantKTheory_finrank_two signUniverse'

/-- The permutation representation embeds `S₂`-isometrically in the sign universe, and in
`ku^{S₂}(1₊)` the line through the image of `e₀` under such an embedding is not a point.
Catalogue: ht-con-equivariant-k-theory. -/
theorem not_exists_equivariantKTheory_signUniverse_line :
    ∃ (f : E2 →ₗᵢ[ℂ] Cinf) (_ : ∀ (g : Perm2) (v : E2), f (permutation.act g v) = signAct g (f v)),
      ¬ ∃ E : (GammaSpace.equivariantKTheory signUniverse').obj.obj (FinBasedSet.plus 1),
        E.1.space (some 0) = ℂ ∙ f (EuclideanSpace.single 0 1) := by
  obtain ⟨f, hf⟩ := signUniverse_isCompleteUniverse permutation inferInstance
  exact ⟨f, hf, not_exists_equivariantKTheory_line signUniverse' f hf⟩

end SignUniverse

/-- In `ku^{S₂}(1₊)` for a complete `S₂`-universe, the image of the permutation representation is
a 2-dimensional point on whose representation in `Rep_G` the transposition acts nontrivially.
Catalogue: ht-con-equivariant-k-theory. -/
theorem exists_equivariantKTheory_toContinuousFDRep_swapS_ne_one
    (𝒰 : {𝒰 : UnitaryRepresentation Perm2 // 𝒰.IsCompleteUniverse}) :
    ∃ E : (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1),
      Module.finrank ℂ (E.1.space (some 0)) = 2 ∧
        (GammaSpace.invariantSubspaces.toContinuousFDRep E).obj.ρ swapS ≠ 1 := by
  obtain ⟨f, hf⟩ := 𝒰.2 permutation inferInstance
  refine ⟨⟨single1 (LinearMap.range f.toLinearMap), fun a => (isInvariant_iff _ _).2 fun g => ?_⟩,
    ?_, fun h => ?_⟩
  · rcases a with _ | _
    · exact bot_le
    · intro x hx
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨permutation.act g v, hf g v⟩)
  · change Module.finrank ℂ (LinearMap.range f.toLinearMap) = 2
    rw [LinearMap.finrank_range_of_inj f.injective, finrank_euclideanSpace_fin]
  · have h1 := congrArg (fun φ => (φ ⟨f (EuclideanSpace.single 0 1),
      LinearMap.mem_range_self f.toLinearMap _⟩ : _).1) h
    change 𝒰.1.act swapS (f (EuclideanSpace.single 0 1)) = f (EuclideanSpace.single 0 1) at h1
    rw [← hf swapS] at h1
    have := congrArg (fun v : E2 => v 1) (f.injective h1)
    change swap (EuclideanSpace.single 0 1) 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1
      at this
    simp only [Fin.isValue, swap, LinearIsometryEquiv.piLpCongrLeft_single, Equiv.swap_apply_left,
      PiLp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne] at this

/-- In `ku^{S₂}(1₊)` for the sign universe, the transposition acts nontrivially on the
representation of the 2-dimensional point.
Catalogue: ht-con-equivariant-k-theory. -/
theorem exists_equivariantKTheory_signUniverse_toContinuousFDRep_swapS_ne_one :
    ∃ E : (GammaSpace.equivariantKTheory signUniverse').obj.obj (FinBasedSet.plus 1),
      Module.finrank ℂ (E.1.space (some 0)) = 2 ∧
        (GammaSpace.invariantSubspaces.toContinuousFDRep E).obj.ρ swapS ≠ 1 :=
  exists_equivariantKTheory_toContinuousFDRep_swapS_ne_one signUniverse'

end EquivariantKTheorySanity
