import Canon.Lemmas.ComplementaryLemmas.GLTwo.ModulusPair
import Canon.Lemmas.ComplementaryLemmas.GLTwo.TotallyDisconnected
import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.Discrete
import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.TensorSpace
import Canon.NumberTheory.Automorphic.ArthurClassification.Local
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.PiTensorProduct

/-!
# The representation of `GL(2)` attached to `1 ⊠ ν₂`

Over a non-archimedean local field the representation induced from the Borel subgroup with exponents
`(1/2, -1/2)` has the trivial representation as its top quotient.
-/

open ValuativeRel Matrix GeneralLinearGroup IsNonarchimedeanLocalField
  IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

/-- If `J` is a non-zero invariant linear form on a discrete space whose kernel contains every
proper subrepresentation, then its kernel is the radical. -/
theorem radical_eq_ker {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [DiscreteTopology V] (ρ : Representation ℂ G V) {J : V →ₗ[ℂ] ℂ} (h0 : J ≠ 0)
    (hJ : ∀ g v, J (ρ g v) = J v)
    (hW : ∀ W : Subrepresentation ρ, W.toSubmodule ≠ ⊤ → W.toSubmodule ≤ LinearMap.ker J) :
    ρ.radical = LinearMap.ker J := by
  let K : Subrepresentation ρ := ⟨LinearMap.ker J, fun g v hv => by
    rw [LinearMap.mem_ker, hJ]
    exact hv⟩
  have hK : IsCoatom K := by
    refine ⟨fun h => h0 (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h)), ?_⟩
    intro W hKW
    by_contra hW'
    have h1 : W.toSubmodule ≠ ⊤ := fun h => hW' (Subrepresentation.toSubmodule_injective h)
    exact hKW.not_ge (hW W h1)
  refine Submodule.ext fun v => mem_radical_iff.trans ⟨fun h => h K hK, fun h W hW' => ?_⟩
  have h1 : W.toSubmodule ≠ ⊤ := fun h => hW'.1 (Subrepresentation.toSubmodule_injective h)
  have h2 : W ≤ K := hW W h1
  rcases h2.eq_or_lt with h3 | h3
  · exact h3 ▸ h
  · exact (hK.1 (hW'.2 _ h3)).elim

/-- If the radical is the kernel of a non-zero invariant linear form, then the top quotient is the
trivial representation. -/
theorem nonempty_topQuotient_equiv_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {ρ : Representation ℂ G V} {J : V →ₗ[ℂ] ℂ} (h0 : J ≠ 0)
    (hJ : ∀ g v, J (ρ g v) = J v)
    (hr : ρ.radical = LinearMap.ker J) :
    Nonempty (ρ.topQuotient.Equiv (1 : Representation ℂ G ℂ)) := by
  refine ⟨Representation.Equiv.mk ((Submodule.quotEquivOfEq _ _ hr).trans
    (J.quotKerEquivOfSurjective (LinearMap.surjective h0))) fun g => ?_⟩
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  exact hJ g v

/-- The tensor product of two trivial representations is trivial. -/
theorem piTensor_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (g : Fin 2 → G)
    (v : TensorSpace fun _ : Fin 2 => V) :
    Representation.piTensor (fun _ : Fin 2 => (1 : Representation ℂ G V)) g v = v := by
  change PiTensorProduct.map (fun i => (1 : Module.End ℂ V)) v = v
  rw [PiTensorProduct.map_one]
  rfl

section Reindex

variable (R : Type*) [CommRing R]

/-- The groups `GL(2)` with rows and columns indexed by `Σ i : Fin 2, Fin 1` and by `Fin 2`. -/
def reindexTwo : GL (Σ _ : Fin 2, Fin 1) R ≃* GL (Fin 2) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R
    (Equiv.sigmaUnique (Fin 2) fun _ => Fin 1)).toRingEquiv.toMulEquiv

variable {R}

/-- The entries of a reindexed matrix. -/
theorem coe_reindexTwo (g : GL (Σ _ : Fin 2, Fin 1) R) (i j : Fin 2) :
    (reindexTwo R g : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) R) ⟨i, 0⟩ ⟨j, 0⟩ := rfl

/-- The entries of a reindexed matrix. -/
theorem coe_reindexTwo_symm (g : GL (Fin 2) R) (i j : Σ _ : Fin 2, Fin 1) :
    ((reindexTwo R).symm g : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i.1 j.1 := rfl

/-- Reindexing is continuous. -/
theorem continuous_reindexTwo [TopologicalSpace R] : Continuous (reindexTwo R) :=
  Continuous.units_map (Matrix.reindexAlgEquiv R R
    (Equiv.sigmaUnique (Fin 2) fun _ => Fin 1)).toRingEquiv.toMulEquiv.toMonoidHom
      (continuous_id.matrix_reindex _ _)

/-- The inverse of reindexing is continuous. -/
theorem continuous_reindexTwo_symm [TopologicalSpace R] : Continuous (reindexTwo R).symm :=
  Continuous.units_map (Matrix.reindexAlgEquiv R R
    (Equiv.sigmaUnique (Fin 2) fun _ => Fin 1)).toRingEquiv.toMulEquiv.symm.toMonoidHom
      (continuous_id.matrix_reindex (Equiv.sigmaUnique (Fin 2) fun _ => Fin 1).symm
        (Equiv.sigmaUnique (Fin 2) fun _ => Fin 1).symm)

end Reindex

section Field

variable {F : Type*} [Field F]

/-- The diagonal matrices of the Levi subgroup. -/
theorem reindexTwo_blockDiagonalHom (m : Fin 2 → GL (Fin 1) F) :
    reindexTwo F (blockDiagonalHom (κ := fun _ : Fin 2 => Fin 1) F m) =
      borelMk F (det (m 0)) (det (m 1)) 0 := by
  ext i j
  rw [coe_reindexTwo]
  change Matrix.blockDiagonal' (fun i => (m i : Matrix (Fin 1) (Fin 1) F)) ⟨i, 0⟩ ⟨j, 0⟩ = _
  rw [coe_borelMk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.blockDiagonal'_apply]

/-- The elements of the unipotent radical are the `n(x)`. -/
theorem reindexTwo_unipotent {u : GL (Σ _ : Fin 2, Fin 1) F}
    (hu : u ∈ sigmaBlockUnipotent (κ := fun _ : Fin 2 => Fin 1) F) :
    reindexTwo F u = mirabolicMk F 1
      ((u : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) F) ⟨0, 0⟩ ⟨1, 0⟩) := by
  ext i j
  rw [coe_reindexTwo, coe_mirabolicMk]
  fin_cases i <;> fin_cases j
  · exact (hu.2 ⟨0, 0⟩ ⟨0, 0⟩ rfl).trans (by simp)
  · rfl
  · exact hu.1 (show (0 : Fin 2) < 1 by decide)
  · exact (hu.2 ⟨1, 0⟩ ⟨1, 0⟩ rfl).trans (by simp)

/-- `n(x)` lies in the unipotent radical. -/
theorem reindexTwo_symm_unipotent_mem (x : F) :
    (reindexTwo F).symm (mirabolicMk F 1 x) ∈
      sigmaBlockUnipotent (κ := fun _ : Fin 2 => Fin 1) F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hij
    rw [coe_reindexTwo_symm, coe_mirabolicMk]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rintro ⟨i, a⟩ ⟨j, b⟩ hij
    obtain rfl : i = j := hij
    obtain rfl := Subsingleton.elim a b
    rw [coe_reindexTwo_symm, coe_mirabolicMk, Matrix.one_apply_eq]
    fin_cases i <;> simp

end Field

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- `|·|` on `Fˣ`. -/
def absUnits : Fˣ →* ℝ≥0 := (normalizedAbsValue F : F →* ℝ≥0).comp (Units.coeHom F)

variable {F}

/-- The twist with exponents `(1/2, -1/2)`, together with the square root of the modulus, is the
modulus. -/
theorem blockTwist_speh_two (m : Fin 2 → GL (Fin 1) F) :
    blockTwist (κ := fun _ : Fin 2 => Fin 1) (absUnits F) (spehExponent 2) m =
      ((normalizedAbsValue F ((det (m 0) / det (m 1) : Fˣ) : F) : ℝ) : ℂ) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have h2 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have h3 : Finset.Iio (1 : Fin 2) = {0} := by decide
  simp only [blockTwist, spehExponent, Fin.prod_univ_two, h0, h1, h2, h3, Finset.sum_singleton,
    Finset.sum_empty, Fintype.card_fin]
  norm_num
  change ((normalizedAbsValue F (det (m 0) : F) : ℝ) : ℂ) *
    (((normalizedAbsValue F (det (m 1) : F) ^ (-1 : ℝ) : ℝ≥0) : ℝ) : ℂ) = _
  rw [NNReal.rpow_neg_one, val_det_apply, val_det_apply, det_fin_one, det_fin_one, NNReal.coe_inv,
    Complex.ofReal_inv, div_eq_mul_inv]

variable (F) (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The representation of `GL(2, F)` induced from `|·|^{1/2} ⊗ |·|^{-1/2}`, the standard module of
`1 ⊠ ν₂`, for a line `V` with the trivial action. -/
abbrev spehTwo := Representation.induced (blockDiagonalHom (κ := fun _ : Fin 2 => Fin 1) F)
  (sigmaBlockUnipotent (κ := fun _ : Fin 2 => Fin 1) F) (blockTwist (absUnits F) (spehExponent 2))
    (Representation.piTensor fun _ : Fin 2 => (1 : Representation ℂ (GL (Fin 1) F) V))

/-- The space of `spehTwo`. -/
abbrev spehSpace := Representation.inducedSpace
  (blockDiagonalHom (κ := fun _ : Fin 2 => Fin 1) F)
  (sigmaBlockUnipotent (κ := fun _ : Fin 2 => Fin 1) F) (blockTwist (absUnits F) (spehExponent 2))
    (Representation.piTensor fun _ : Fin 2 => (1 : Representation ℂ (GL (Fin 1) F) V))

/-- If `V` is discrete, then so is the space of `spehTwo`. -/
theorem discreteTopology_spehSpace [DiscreteTopology V] : DiscreteTopology (spehSpace F V) := by
  have := TensorSpace.discreteTopology (W := fun _ : Fin 2 => V)
  have hb := isCompact_ball (1 : Fˣ)
  have key : ∀ (a₁ a₂ : Fˣ) (x : F) (c : GL (Fin 2) F),
      (reindexTwo F).symm (borelMk F a₁ a₂ x * c) =
        blockDiagonalHom F ![scalar (Fin 1) a₁, scalar (Fin 1) a₂] *
          (reindexTwo F).symm (mirabolicMk F 1 ((a₁ : F)⁻¹ * x)) * (reindexTwo F).symm c := by
    intro a₁ a₂ x c
    rw [borelMk_eq_mul, map_mul (reindexTwo F).symm, map_mul (reindexTwo F).symm]
    congr 2
    rw [MulEquiv.symm_apply_eq, reindexTwo_blockDiagonalHom]
    congr 1 <;> ext <;> simp
  refine discreteTopology_inducedSpace (((hb.image continuous_lower).union (hb.image
    (continuous_unipotent.const_mul (weylElement F)))).image continuous_reindexTwo_symm) fun g => ?_
  obtain ⟨g, rfl⟩ := (reindexTwo F).symm.surjective g
  suffices h : ∃ a₁ a₂ x, ∃ c ∈ _, g = borelMk F a₁ a₂ x * c by
    obtain ⟨a₁, a₂, x, c, hc, rfl⟩ := h
    exact ⟨_, _, reindexTwo_symm_unipotent_mem _, _, ⟨c, hc, rfl⟩, key a₁ a₂ x c⟩
  rcases exists_eq_borelMk_or g with ⟨a₁, a₂, x, rfl⟩ | ⟨a₁, a₂, y, x, rfl⟩
  · exact ⟨a₁, a₂, x, 1, .inl ⟨0, zero_mem _, lower_zero⟩, (mul_one _).symm⟩
  by_cases hx : x ∈ ball (1 : Fˣ)
  · exact ⟨a₁, a₂, y, _, .inr ⟨x, hx, rfl⟩, rfl⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have hx1 : x⁻¹ ∈ ball (1 : Fˣ) := by
    rw [mem_ball, Units.val_one, map_one, not_le] at hx
    rw [mem_ball, Units.val_one, map_one, map_inv₀]
    exact inv_le_one_of_one_le₀ hx.le
  refine ⟨a₁ * (-(Units.mk0 x hx0)⁻¹), a₂ * -Units.mk0 x hx0, a₁ + y * -x, _,
    .inl ⟨_, hx1, rfl⟩, ?_⟩
  have := weyl_mul_unipotent (Units.mk0 x hx0)
  rw [Units.val_mk0] at this
  rw [this, ← mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_borelMk, Matrix.mul_apply]

variable {F V} (e : V ≃ₗ[ℂ] ℂ)

/-- `V ⊗ V = ℂ` for a line `V`. -/
def tensorEquiv : TensorSpace (fun _ : Fin 2 => V) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr fun _ => e).trans (TensorSpace.lineEquiv (Fin 2))

/-- An element of `spehTwo` as an element of the principal series. -/
theorem toPrincipal_mem (f : spehSpace F V) :
    (fun g => tensorEquiv e (f.1 ((reindexTwo F).symm g))) ∈
      principalSeries F (sqrtAbs F) (sqrtAbs F)⁻¹ := by
  refine ⟨fun a₁ a₂ x g => ?_, ?_⟩
  · let m : Fin 2 → GL (Fin 1) F := ![scalar (Fin 1) a₁, scalar (Fin 1) a₂]
    have h0 : det (m 0) = a₁ := by
      ext
      rw [val_det_apply, det_fin_one]
      simp [m]
    have h1 : det (m 1) = a₂ := by
      ext
      rw [val_det_apply, det_fin_one]
      simp [m]
    have hm : (reindexTwo F).symm (borelMk F a₁ a₂ 0) =
        blockDiagonalHom (κ := fun _ : Fin 2 => Fin 1) F m := by
      rw [MulEquiv.symm_apply_eq, reindexTwo_blockDiagonalHom, h0, h1]
    beta_reduce
    rw [borelMk_eq_mul, map_mul (reindexTwo F).symm, map_mul (reindexTwo F).symm, hm,
      f.2.1 m _ (reindexTwo_symm_unipotent_mem _),
      blockTwist_speh_two, piTensor_one, map_smul, h0, h1, isModulusPair_sqrtAbs, smul_eq_mul]
  · obtain ⟨K, hK, hf⟩ := isSmoothFunction_iff.1 f.2.2
    refine ⟨K.comap (reindexTwo F).symm.toMonoidHom, hK.preimage continuous_reindexTwo_symm,
      fun g u hu => ?_⟩
    beta_reduce
    rw [map_mul]
    exact congrArg _ (hf _ _ hu)

/-- An element of the principal series as an element of `spehTwo`. -/
def ofPrincipal (h : principalSeries F (sqrtAbs F) (sqrtAbs F)⁻¹) : spehSpace F V := by
  have hK : ∃ K : Subgroup (GL (Σ _ : Fin 2, Fin 1) F),
      IsOpen (K : Set (GL (Σ _ : Fin 2, Fin 1) F)) ∧ ∀ g, ∀ k ∈ K,
        (tensorEquiv e).symm (h.1 (reindexTwo F (g * k))) =
        (tensorEquiv e).symm (h.1 (reindexTwo F g)) := by
    obtain ⟨K, hK, hf⟩ := h.2.2
    refine ⟨K.comap (reindexTwo F).toMonoidHom, hK.preimage continuous_reindexTwo,
      fun g u hu => ?_⟩
    rw [map_mul]
    exact congrArg _ (hf _ _ hu)
  refine ⟨⟨fun g => (tensorEquiv e).symm (h.1 (reindexTwo F g)), continuous_of_isOpen hK⟩,
    fun m u hu g => ?_, isSmoothFunction_iff.2 hK⟩
  change (tensorEquiv e).symm _ = _ • Representation.piTensor _ _ ((tensorEquiv e).symm _)
  rw [map_mul (reindexTwo F), map_mul (reindexTwo F), reindexTwo_blockDiagonalHom,
    reindexTwo_unipotent hu, mul_assoc, apply_borel_mul h.2, isModulusPair_sqrtAbs, piTensor_one,
    blockTwist_speh_two, ← map_smul, smul_eq_mul, ← borelMk_one_one, apply_borel_mul h.2]
  simp

/-- The space of `spehTwo` is the principal series. -/
def toPrincipal : spehSpace F V ≃ₗ[ℂ] principalSeries F (sqrtAbs F) (sqrtAbs F)⁻¹ where
  toFun f := ⟨_, toPrincipal_mem e f⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (tensorEquiv e) _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul (tensorEquiv e) _ _)
  invFun := ofPrincipal e
  left_inv f := Subtype.ext (ContinuousMap.ext fun g =>
    ((tensorEquiv e).symm_apply_apply _).trans (congrArg f.1 ((reindexTwo F).symm_apply_apply g)))
  right_inv h := Subtype.ext (funext fun g =>
    ((tensorEquiv e).apply_symm_apply _).trans (congrArg h.1 ((reindexTwo F).apply_symm_apply g)))

/-- The identification of the two spaces respects the actions. -/
theorem toPrincipal_rep (g : GL (Σ _ : Fin 2, Fin 1) F) (f : spehSpace F V) :
    toPrincipal e (spehTwo F V g f) =
      principalSeriesRep F (sqrtAbs F) (sqrtAbs F)⁻¹ (reindexTwo F g) (toPrincipal e f) := by
  refine Subtype.ext (funext fun x => ?_)
  change tensorEquiv e (f.1 ((reindexTwo F).symm x * g)) =
    tensorEquiv e (f.1 ((reindexTwo F).symm (x * reindexTwo F g)))
  rw [map_mul (reindexTwo F).symm, MulEquiv.symm_apply_apply]

variable [DiscreteTopology V]

include e in
/-- The radical of `spehTwo` is the kernel of a non-zero invariant linear form. -/
theorem exists_radical_spehTwo :
    ∃ J : spehSpace F V →ₗ[ℂ] ℂ, J ≠ 0 ∧ (∀ g f, J (spehTwo F V g f) = J f) ∧
      (spehTwo F V).radical = LinearMap.ker J := by
  have := discreteTopology_spehSpace F V
  obtain ⟨J, h0, hJ, hW⟩ := exists_trivialQuotient (isModulusPair_sqrtAbs F)
  have hJ' : ∀ g f, (J ∘ₗ (toPrincipal (F := F) e : _ →ₗ[ℂ] _)) (spehTwo F V g f) =
      (J ∘ₗ (toPrincipal (F := F) e : _ →ₗ[ℂ] _)) f := fun g f => by
    change J (toPrincipal e _) = J (toPrincipal e f)
    rw [toPrincipal_rep, hJ]
  have h0' : J ∘ₗ (toPrincipal (F := F) e : _ →ₗ[ℂ] _) ≠ 0 := fun h => h0 (LinearMap.ext fun f => by
    have := LinearMap.congr_fun h ((toPrincipal e).symm f)
    change J (toPrincipal e ((toPrincipal e).symm f)) = 0 at this
    rwa [LinearEquiv.apply_symm_apply] at this)
  refine ⟨_, h0', hJ', radical_eq_ker _ h0' hJ' fun W hWt f hf => ?_⟩
  let W' : Subrepresentation (principalSeriesRep F (sqrtAbs F) (sqrtAbs F)⁻¹) :=
    ⟨W.toSubmodule.map (toPrincipal (F := F) e : _ →ₗ[ℂ] _), by
      rintro g _ ⟨v, hv, rfl⟩
      refine ⟨spehTwo F V ((reindexTwo F).symm g) v, W.apply_mem_toSubmodule _ hv, ?_⟩
      change toPrincipal e _ = principalSeriesRep F _ _ g (toPrincipal e v)
      rw [toPrincipal_rep, MulEquiv.apply_symm_apply]⟩
  refine hW W' (fun h => hWt ?_) ⟨f, hf, rfl⟩
  rw [eq_top_iff]
  intro v _
  have hv : toPrincipal e v ∈ W'.toSubmodule := h ▸ Submodule.mem_top
  obtain ⟨w, hw, hwv⟩ := hv
  rwa [← (toPrincipal e).injective hwv]

variable (F)

include e in
/-- The top quotient of the standard module of `1 ⊠ ν₂` is the trivial representation of `GL(2)`. -/
theorem nonempty_equiv_topQuotient : Nonempty ((spehTwo F V).topQuotient.Equiv
    (1 : Representation ℂ (GL (Σ _ : Fin 2, Fin 1) F) ℂ)) := by
  obtain ⟨J, h0, hJ, hr⟩ := exists_radical_spehTwo (F := F) e
  exact nonempty_topQuotient_equiv_one h0 hJ hr

/-- The data with one block, the trivial representation of `GL(1)`. -/
abbrev trivialBlock : ArthurGLData.{0} :=
  ⟨Unit, fun _ => 1, fun _ => one_pos, id, fun _ => rfl, fun _ => rfl⟩

include e in
/-- `π_ψ` for `ψ = 1 ⊠ ν₂` is the trivial representation of `GL(2)`. -/
theorem nonempty_discreteRep_equiv :
    Nonempty ((trivialBlock.discreteRep (absUnits F) (V := fun _ => V) (fun _ => 1) ((), 2)).Equiv
      (1 : Representation ℂ (GL (Σ _ : Fin 2, Fin 1) F) ℂ)) :=
  nonempty_equiv_topQuotient F e

end ComplementaryLemmas.GLTwo
