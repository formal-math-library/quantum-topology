import Canon.Lemmas.ComplementaryLemmas.Automorphic.NormGrowth
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple

/-!
# The sum of two linear representations and its norm

Let `σ : G → GL_m(ℂ)` and `τ : G → GL_n(ℂ)` be continuous homomorphisms of a `σ`-compact group. If
`σ` has compact kernel and its image is closed among all matrices, then so does `σ ⊕ τ`. The square
of the norm `tr(σ(g)ᴴ σ(g))^{1/2}` of a sum is the sum of the squares. So two norms of this kind are
dominated by a third one, which is at least `1`.

## Main results

* `ComplementaryLemmas.isSemisimpleRepresentation_of_span`: a representation spanned by the images of two
  semisimple representations is semisimple.
* `ComplementaryLemmas.blockSum`: the representation `σ ⊕ τ` in matrices.
* `ComplementaryLemmas.isClosed_range_blockSum`: its image is closed among all matrices.
* `ComplementaryLemmas.isSemisimpleRepresentation_blockSum`: it is semisimple if both summands are.
* `ComplementaryLemmas.re_trace_blockSum`: the square of its norm.
-/

open Function Set Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

section Semisimple

variable {k G V V₁ V₂ : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] {ρ : Representation k G V}
  {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}

/-- A representation spanned by the images of two semisimple representations is semisimple. -/
theorem isSemisimpleRepresentation_of_span (h₁ : ρ₁.IsSemisimpleRepresentation)
    (h₂ : ρ₂.IsSemisimpleRepresentation) (f₁ : ρ₁.IntertwiningMap ρ) (f₂ : ρ₂.IntertwiningMap ρ)
    (h : ∀ v, ∃ v₁ v₂, f₁ v₁ + f₂ v₂ = v) : ρ.IsSemisimpleRepresentation := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at h₁ h₂ ⊢
  let F₁ := Representation.IntertwiningMap.equivLinearMapAsModule ρ₁ ρ f₁
  let F₂ := Representation.IntertwiningMap.equivLinearMapAsModule ρ₂ ρ f₂
  have hF : LinearMap.range F₁ ⊔ LinearMap.range F₂ = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨v₁, v₂, hv⟩ := h v
    exact Submodule.mem_sup.2 ⟨F₁ v₁, ⟨v₁, rfl⟩, F₂ v₂, ⟨v₂, rfl⟩, hv⟩
  have h3 := IsSemisimpleModule.sup (IsSemisimpleModule.range F₁) (IsSemisimpleModule.range F₂)
  rw [hF] at h3
  exact Submodule.topEquiv.isSemisimpleModule_iff.1 h3

end Semisimple

section Block

variable (m n : ℕ)

/-- The homomorphism `(A, B) ↦ diag(A, B)` of matrix algebras. -/
def blockDiag : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ →*
    Matrix (Fin (m + n)) (Fin (m + n)) ℂ where
  toFun p := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2)
  map_one' := by
    rw [Prod.fst_one, Prod.snd_one, Matrix.fromBlocks_one, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv]
  map_mul' p q := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
      Prod.fst_mul, Prod.snd_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

variable {m n}

/-- The matrix `diag(A, B)`, with its indices split. -/
theorem blockDiag_apply (p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    blockDiag m n p = (Matrix.fromBlocks p.1 0 0 p.2).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm := rfl

/-- The first block of `diag(A, B)`. -/
theorem toBlocks₁₁_blockDiag (p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    ((blockDiag m n p).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ = p.1 := by
  rw [blockDiag_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
    Matrix.toBlocks_fromBlocks₁₁]

/-- The map `(A, B) ↦ diag(A, B)` is injective. -/
theorem blockDiag_injective : Injective (blockDiag m n) := fun p q h => by
  rw [blockDiag_apply, blockDiag_apply] at h
  have h1 := congrArg (fun M => M.submatrix finSumFinEquiv finSumFinEquiv) h
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
    Matrix.fromBlocks_inj] at h1
  exact Prod.ext h1.1 h1.2.2.2

/-- The map `(A, B) ↦ diag(A, B)` is continuous. -/
theorem continuous_blockDiag : Continuous (blockDiag m n) :=
  (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const
    continuous_snd).matrix_reindex _ _

variable {G : Type*} [Group G] (σ : G →* GL (Fin m) ℂ) (τ : G →* GL (Fin n) ℂ)

/-- The representation `σ ⊕ τ` in matrices. -/
def blockSum : G →* GL (Fin (m + n)) ℂ :=
  (Units.map (blockDiag m n)).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (σ.prod τ))

/-- The matrix of `(σ ⊕ τ)(g)` is `diag(σ(g), τ(g))`. -/
theorem coe_blockSum (g : G) :
    (blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ) = blockDiag m n (σ g, τ g) := rfl

/-- The kernel of `σ ⊕ τ`. -/
theorem ker_blockSum : (blockSum σ τ).ker = σ.ker ⊓ τ.ker := by
  ext g
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.mem_ker, ← Units.val_inj,
    ← Units.val_inj, ← Units.val_inj, coe_blockSum, Units.val_one, Units.val_one, Units.val_one]
  rw [← map_one (blockDiag m n), blockDiag_injective.eq_iff, Prod.mk_eq_one]

variable {σ τ}

/-- `σ ⊕ τ` is unitary where both summands are. -/
theorem blockSum_mem_unitaryGroup {g : G}
    (hσ : (σ g : Matrix (Fin m) (Fin m) ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hτ : (τ g : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (m + n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hσ hτ ⊢
  rw [coe_blockSum, blockDiag_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [hσ, hτ, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

variable (σ τ) in
/-- The square of the norm of `σ ⊕ τ` is the sum of the squares of the norms of `σ` and `τ`. -/
theorem re_trace_blockSum (g : G) :
    (Matrix.trace ((blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ)ᴴ *
        (blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ))).re =
      (Matrix.trace ((σ g : Matrix (Fin m) (Fin m) ℂ)ᴴ * (σ g : Matrix (Fin m) (Fin m) ℂ))).re +
        (Matrix.trace ((τ g : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (τ g : Matrix (Fin n) (Fin n) ℂ))).re := by
  simp only [re_trace_conjTranspose_mul_self, coe_blockSum, blockDiag_apply,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add]

/-- The representation of `G` on `ℂⁿ` given by a homomorphism to `GL_n(ℂ)`. -/
abbrev matrixRep (σ : G →* GL (Fin n) ℂ) : Representation ℂ G (Fin n → ℂ) :=
  (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := ℂ))).comp
    ((Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp σ)

/-- The representation given by matrices acts by multiplication of a matrix and a vector. -/
theorem matrixRep_apply (σ : G →* GL (Fin n) ℂ) (g : G) (v : Fin n → ℂ) :
    matrixRep σ g v = (σ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := rfl

/-- The matrix `diag(A, B)` acts on the two parts of a vector. -/
theorem blockDiag_mulVec (p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (v : Fin m → ℂ) (w : Fin n → ℂ) :
    blockDiag m n p *ᵥ (Sum.elim v w ∘ finSumFinEquiv.symm) =
      Sum.elim (p.1 *ᵥ v) (p.2 *ᵥ w) ∘ finSumFinEquiv.symm := by
  rw [blockDiag_apply, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm,
    Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]

/-- `σ ⊕ τ` is semisimple if `σ` and `τ` are. -/
theorem isSemisimpleRepresentation_blockSum (hσ : (matrixRep σ).IsSemisimpleRepresentation)
    (hτ : (matrixRep τ).IsSemisimpleRepresentation) :
    (matrixRep (blockSum σ τ)).IsSemisimpleRepresentation := by
  let e : ((Fin m → ℂ) × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (m + n) → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℂ ℂ).symm ≪≫ₗ
      LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm
  have hes : ∀ v w, e (v, w) = Sum.elim v w ∘ finSumFinEquiv.symm := fun _ _ => rfl
  have he : ∀ g v w, e (matrixRep σ g v, matrixRep τ g w) =
      matrixRep (blockSum σ τ) g (e (v, w)) := fun g v w => by
    rw [hes, hes, matrixRep_apply, matrixRep_apply, matrixRep_apply, coe_blockSum, blockDiag_mulVec]
  refine isSemisimpleRepresentation_of_span hσ hτ
    ((e.toLinearMap ∘ₗ LinearMap.inl ℂ _ _).intertwiningMap_of_isIntertwiningMap _ _ fun g v => ?_)
    ((e.toLinearMap ∘ₗ LinearMap.inr ℂ _ _).intertwiningMap_of_isIntertwiningMap _ _ fun g w => ?_)
    fun v => ⟨(e.symm v).1, (e.symm v).2, ?_⟩
  · have := he g v 0
    rwa [map_zero] at this
  · have := he g 0 w
    rwa [map_zero] at this
  · change e ((e.symm v).1, 0) + e (0, (e.symm v).2) = v
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, e.apply_symm_apply]

/-- The trivial representation is semisimple. -/
theorem isSemisimpleRepresentation_matrixRep_one :
    (matrixRep (1 : G →* GL (Fin n) ℂ)).IsSemisimpleRepresentation where
  exists_isCompl U := by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U.toSubmodule
    refine ⟨⟨W, fun g v hv => ?_⟩, disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rwa [matrixRep_apply, MonoidHom.one_apply, Units.val_one, Matrix.one_mulVec]
    · exact Subrepresentation.toSubmodule_injective hW.inf_eq_bot
    · exact Subrepresentation.toSubmodule_injective hW.sup_eq_top

variable [TopologicalSpace G]

/-- `σ ⊕ τ` is continuous if `σ` and `τ` are. -/
theorem continuous_blockSum (hσ : Continuous σ) (hτ : Continuous τ) :
    Continuous (blockSum σ τ) := by
  have h : ∀ {σ' : G → GL (Fin m) ℂ} {τ' : G → GL (Fin n) ℂ}, Continuous σ' → Continuous τ' →
      Continuous fun g => blockDiag m n (σ' g, τ' g) := fun h₁ h₂ => continuous_blockDiag.comp
    ((Units.continuous_val.comp h₁).prodMk (Units.continuous_val.comp h₂))
  exact Units.continuous_iff.2 ⟨h hσ hτ, h hσ.inv hτ.inv⟩

/-- If `σ` has compact kernel and its image is closed among all matrices, then the image of `σ ⊕ τ`
is closed among all matrices. -/
theorem isClosed_range_blockSum [IsTopologicalGroup G] [SigmaCompactSpace G] (hσ : Continuous σ)
    (hτ : Continuous τ) (hk : IsCompact (σ.ker : Set G))
    (hc : IsClosed (range fun g => (σ g : Matrix (Fin m) (Fin m) ℂ))) :
    IsClosed (range fun g => (blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ)) := by
  have : WeaklyLocallyCompactSpace (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (WeaklyLocallyCompactSpace (Fin m → Fin m → ℂ))
  let r : Matrix (Fin (m + n)) (Fin (m + n)) ℂ → Matrix (Fin m) (Fin m) ℂ := fun M =>
    (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁
  have hr : Continuous r := continuous_matrix fun i j => by
    simp only [r, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply]
    fun_prop
  have h1 : IsProperMap (r ∘ fun g => (blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ)) := by
    have h2 : (r ∘ fun g => (blockSum σ τ g : Matrix (Fin (m + n)) (Fin (m + n)) ℂ)) =
        fun g => (σ g : Matrix (Fin m) (Fin m) ℂ) := funext fun g => toBlocks₁₁_blockDiag _
    rw [h2]
    exact isProperMap_iff_isCompact_preimage.2 ⟨Units.continuous_val.comp hσ, fun {K} hK =>
      isCompact_preimage_of_isClosed_range σ hσ hk hc hK⟩
  exact (isProperMap_of_comp_of_t2 (Units.continuous_val.comp (continuous_blockSum hσ hτ)) hr
    h1).isClosedMap.isClosed_range

end Block

end ComplementaryLemmas
