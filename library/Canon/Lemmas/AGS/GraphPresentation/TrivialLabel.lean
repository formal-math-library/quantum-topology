import Canon.Lemmas.AGS.GraphPresentation.Symmetry

/-!
# The trivial representation of the symmetry

## Main results

* `AGS.GraphPresentation.IsSymmetry.root_eq_one`: the root `κ` of the ribbon element is `1` on the
  trivial representation.
* `AGS.GraphPresentation.entries_of_trivial`: the matrix of a map of algebras out of the coend
  algebra on the trivial representation is the unit.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory MonObj BraidedCategory
open scoped Kronecker Matrix

noncomputable section

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n}

/-- The map of the trivial representation to an invariant vector. -/
def invariantHom {V : FDRep ℂ H} (w : V.V) (h : ∀ ξ, V.ρ ξ w = Coalgebra.counit (R := ℂ) ξ • w) :
    𝟙_ (FDRep ℂ H) ⟶ V :=
  ⟨LinearMap.toSpanSingleton ℂ V.V w, fun ξ => LinearMap.ext_ring <| by
    have e : ((𝟙_ (FDRep ℂ H)).ρ ξ) (1 : ℂ) = (Coalgebra.counit (R := ℂ) ξ * 1 : ℂ) := rfl
    refine (congrArg (LinearMap.toSpanSingleton ℂ V.V w) e).trans ?_
    rw [_root_.mul_one, LinearMap.toSpanSingleton_apply, ← h]
    exact congrArg (V.ρ ξ) (one_smul ℂ w).symm⟩

/-- An irreducible representation with an invariant vector is the trivial one. -/
theorem nonempty_iso_of_invariant {V : FDRep ℂ H} [Simple V] {w : V.V} (hw : w ≠ 0)
    (h : ∀ ξ, V.ρ ξ w = Coalgebra.counit (R := ℂ) ξ • w) : Nonempty (𝟙_ (FDRep ℂ H) ≅ V) := by
  have : Mono (invariantHom w h) := ⟨fun f g hfg => FDRep.hom_ext <| LinearMap.ext fun x =>
    LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton ℂ hw)
      (LinearMap.congr_fun (congrArg Subtype.val hfg) x)⟩
  have := isIso_of_mono_of_nonzero (f := invariantHom w h) fun h0 => hw <|
    (one_smul ℂ w).symm.trans (LinearMap.congr_fun (congrArg Subtype.val h0) (1 : ℂ))
  exact ⟨asIso (invariantHom w h)⟩

/-- A representation by scalars, on vectors. -/
theorem object_apply_of_trivial {I : ι}
    (hI : ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) (ξ : H)
    (w : (object D I).V) : (object D I).ρ ξ w = Coalgebra.counit (R := ℂ) ξ • w :=
  LinearMap.congr_fun ((congrArg Matrix.toLinAlgEquiv' (hI ξ)).trans (AlgEquiv.commutes _ _)) w

/-- Two-tensors act on two copies of the trivial representation by scalars. -/
theorem tensorMatrix_of_trivial {I : ι}
    (hI : ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) (u : H ⊗[ℂ] H) :
    tensorMatrix (D.rep () I) (D.rep () I) u =
      algebraMap ℂ _ (Coalgebra.counit (R := ℂ) (counitLeft ℂ H u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [tensorMatrix_tmul, hI, hI, counitLeft_tmul, map_smul, smul_eq_mul, map_mul]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul]
    exact smul_comm _ _ _

variable {v κ : H} (h : IsSymmetry D v κ) {c : ι → ℂ}
  (hp : ∀ I J, ∀ K ∈ (D.mult I J).support, (D.phase I J K : ℂ) = c I * c J / c K)

include h hp in
/-- The root `κ` is `1` on the trivial representation. -/
theorem IsSymmetry.root_eq_one {I : ι}
    (hI : ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) : c I = 1 := by
  have := h.simple I
  obtain ⟨x⟩ : Nonempty (n I) := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    exact id_nonzero (object D I) (FDRep.hom_ext (LinearMap.ext fun x => funext fun i =>
      isEmptyElim i))
  let e : n I × n I → ℂ := Pi.single (x, x) 1
  have he : e ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  obtain ⟨⟨K, a, y⟩, hy⟩ := Function.ne_iff.1 (fun h0 => he ((D.cg_decompose () I I).1
    (h0.trans (funext fun q => (congrFun (Matrix.mulVec_zero _) _).symm))))
  have hs : ∀ {m : Type} [Fintype m] [DecidableEq m] (r : ℂ) (w : m → ℂ),
      (algebraMap ℂ (Matrix m m ℂ) r).mulVec w = r • w := fun r w => by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have := h.simple K
  obtain rfl : I = K := by
    have h1 : ∀ {V : FDRep ℂ H} [Simple V] {w : V.V}, w ≠ 0 → (∀ ξ, V.ρ ξ w =
      Coalgebra.counit (R := ℂ) ξ • w) → Nonempty (𝟙_ (FDRep ℂ H) ≅ V) := nonempty_iso_of_invariant
    obtain ⟨i⟩ := h1 (V := object D I) ((basis D I).ne_zero x) fun ξ =>
      object_apply_of_trivial hI ξ _
    obtain ⟨j⟩ := h1 (V := object D K) (w := (D.cg () I I K a).mulVec e)
      (fun h0 => hy (congrFun h0 y)) fun ξ => by
        have h2 := congrArg (fun M => M.mulVec e) (D.cg_intertwine () I I K a ξ)
        simp only [← Matrix.mulVec_mulVec] at h2
        refine h2.trans ?_
        rw [tensorMatrix_of_trivial hI, counitLeft_comul, hs, Matrix.mulVec_smul]
        rfl
    exact h.inequivalent _ _ ⟨i.symm ≪≫ j⟩
  have hI' : I ∈ (D.mult I I).support := Finsupp.mem_support_iff.2 fun h0 => (h0 ▸ a).elim0
  have h2 := (D.cg_normalised () I I ⟨I, a, y⟩ ⟨I, a, y⟩).1 rfl
  have h3 : ∀ u : H ⊗[ℂ] H, counitLeft ℂ H (TensorProduct.comm ℂ H H u) = counitRight ℂ H u :=
    fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b => rfl
  rw [tensorMatrix_of_trivial hI, h3, (D.isUniversal ()).counitRight_eq_one, Bialgebra.counit_one,
    map_one, Matrix.mul_one, Matrix.mul_apply] at h2
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj] at h2
  rw [← Complex.ofReal_sum] at h2
  have h4 := congrArg norm h2
  rw [Complex.norm_real, Circle.norm_coe, Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at h4
  rw [h4, hp I I I hI', mul_self_div_self, Complex.ofReal_one] at h2
  exact h2.symm

variable [BraidedCategory (FDRep ℂ H)] {F : CoendAlgebra (FDRep ℂ H)} {L : FDRep ℂ H} [MonObj L]
  {f : F.X ⟶ L}

/-- The matrix of a map of algebras on the trivial representation is the unit. -/
theorem entries_of_trivial (hf : F.one ≫ f = η) {I : ι}
    (hI : ∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit (R := ℂ) ξ)) :
    entries f (object D I) (basis D I) = 1 := by
  refine HasMatrix.unique (hasMatrix_operator f (object D I) (basis D I)) fun p x => ?_
  have h2 := operator_naturality (f := f)
    (invariantHom (basis D I p) fun ξ => object_apply_of_trivial hI ξ _)
  rw [operator_coact_unit (i := RightRigidCategory.rightDual _) hf, Category.id_comp] at h2
  have h3 := LinearMap.congr_fun (congrArg Subtype.val h2) ((1 : ℂ) ⊗ₜ[ℂ] x)
  have h4 : ∀ w : (object D I).V, LinearMap.toSpanSingleton ℂ _ w (1 : ℂ) = w := one_smul ℂ
  have h5 : ∑ q, basis D I q ⊗ₜ[ℂ] ((1 : Matrix (n I) (n I) (Carrier L)) q p * x) =
      basis D I p ⊗ₜ[ℂ] x := by
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) fun hp => absurd (Finset.mem_univ _) hp]
    simp
  rw [h5]
  have h6 := h3.symm
  change (FurtherNotions.ModuliAlgebra.operator (FurtherNotions.ModuliAlgebra.coact F (object D I)) f).1
    (LinearMap.toSpanSingleton ℂ _ (basis D I p) (1 : ℂ) ⊗ₜ[ℂ] x) =
      LinearMap.toSpanSingleton ℂ _ (basis D I p) (1 : ℂ) ⊗ₜ[ℂ] x at h6
  rwa [h4] at h6

end AGS.GraphPresentation

end
