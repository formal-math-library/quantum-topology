import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.ConjugateInvariants
import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Transfer
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Coassociative
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Existence
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.Coassociativity
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.HopfAlgebra
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularBlocks
import Canon.FurtherTheorems.FreeOrthogonal
import Canon.QuantumGroup.CompactMatrix.Isomorphism.Sanity
import Canon.QuantumGroup.Corepresentation.Sanity

/-!
# Tests of monoidal equivalence and isomorphism of compact quantum groups
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix TensorCat CStarMinTensor
open CompactMatrixQuantumGroup (IsUnitaryCorepMatrix IsIrreducibleMatrix freeOrthogonal SUq
  matrixCoefficients cyclicFour kleinFour ofFiniteAbelian)
open StandardForms.CompactQuantumGroup (IsCompactQuantumGroup)
open scoped TensorProduct

universe u v

namespace FurtherTheorems.CompactQuantumGroupSanity

open CompactQuantumGroup

/-! ## Compact matrix quantum groups

For a compact matrix quantum group the notions are those that the library has for it. -/

section Link

/-- Identity matrices around the matrix of an associator. -/
theorem castMat_assoc_one (a b c : ℕ) : castMat (R := ℂ) (mul_assoc a b c) *
    (1 : Matrix (Fin (a * b * c)) (Fin (a * b * c)) ℂ) *
      finKron (1 : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (1 : Matrix (Fin c) (Fin c) ℂ) =
    (1 : Matrix (Fin (a * (b * c))) (Fin (a * (b * c))) ℂ) *
      finKron (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin (b * c)) (Fin (b * c)) ℂ) *
      castMat (mul_assoc a b c) := by
  rw [finKron_one_one, finKron_one_one, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul]

/-- Identity matrices after the matrix of a left unitor. -/
theorem castMat_left_one (a : ℕ) : castMat (R := ℂ) (one_mul a) = castMat (one_mul a) *
    (1 : Matrix (Fin (1 * a)) (Fin (1 * a)) ℂ) *
      finKron (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin a) (Fin a) ℂ) := by
  rw [finKron_one_one, Matrix.mul_one, Matrix.mul_one]

/-- Identity matrices after the matrix of a right unitor. -/
theorem castMat_right_one (a : ℕ) : castMat (R := ℂ) (mul_one a) = castMat (mul_one a) *
    (1 : Matrix (Fin (a * 1)) (Fin (a * 1)) ℂ) *
      finKron (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [finKron_one_one, Matrix.mul_one, Matrix.mul_one]

variable {n m : ℕ} (G : CompactMatrixQuantumGroup.{u} n) {H : CompactMatrixQuantumGroup.{u} m}

/-- A corepresentation of a compact matrix quantum group, as one of its comultiplication. -/
def toFd : UnitaryCorep G ⥤ FdCorep G.comul where
  obj V := ⟨V.dim, V.mat, V.mat_mem_unitary, V.comul_mat⟩
  map f := ⟨f.1, f.2⟩

/-- A corepresentation of the comultiplication, as one of the compact matrix quantum group. -/
def ofFd : FdCorep G.comul ⥤ UnitaryCorep G where
  obj V := ⟨V.dim, V.mat, V.isUnitaryCorepMatrix.1, V.isUnitaryCorepMatrix.2⟩
  map f := ⟨f.1, f.2⟩

instance : (toFd G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        Subtype.ext ((Matrix.one_mul _).trans (Matrix.mul_one _).symm)
      μIso_hom_natural_right := fun _ _ =>
        Subtype.ext ((Matrix.one_mul _).trans (Matrix.mul_one _).symm)
      associativity := fun X Y Z => Subtype.ext (castMat_assoc_one X.dim Y.dim Z.dim)
      left_unitality := fun X => Subtype.ext (castMat_left_one X.dim)
      right_unitality := fun X => Subtype.ext (castMat_right_one X.dim) }

instance : (ofFd G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        Subtype.ext ((Matrix.one_mul _).trans (Matrix.mul_one _).symm)
      μIso_hom_natural_right := fun _ _ =>
        Subtype.ext ((Matrix.one_mul _).trans (Matrix.mul_one _).symm)
      associativity := fun X Y Z => Subtype.ext (castMat_assoc_one X.dim Y.dim Z.dim)
      left_unitality := fun X => Subtype.ext (castMat_left_one X.dim)
      right_unitality := fun X => Subtype.ext (castMat_right_one X.dim) }

instance : (toFd G).Additive := ⟨rfl⟩
instance : (ofFd G).Additive := ⟨rfl⟩
instance : (toFd G).Linear ℂ := ⟨fun _ _ => rfl⟩
instance : (ofFd G).Linear ℂ := ⟨fun _ _ => rfl⟩

instance : (toFd G).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨(ofFd G).obj V, ⟨Iso.refl V⟩⟩⟩

instance : (ofFd G).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨(toFd G).obj V, ⟨Iso.refl V⟩⟩⟩

/-- The functor to the corepresentations of the comultiplication is unitary. -/
theorem isUnitaryMonoidalFunctor_toFd : IsUnitaryMonoidalFunctor (toFd G) :=
  ⟨fun _ _ _ => rfl, fun _ _ => Subtype.ext Matrix.conjTranspose_one,
    Subtype.ext Matrix.conjTranspose_one⟩

/-- The functor from the corepresentations of the comultiplication is unitary. -/
theorem isUnitaryMonoidalFunctor_ofFd : IsUnitaryMonoidalFunctor (ofFd G) :=
  ⟨fun _ _ _ => rfl, fun _ _ => Subtype.ext Matrix.conjTranspose_one,
    Subtype.ext Matrix.conjTranspose_one⟩

/-- Composites of unitary monoidal functors are unitary. -/
theorem isUnitaryMonoidalFunctor_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear ℂ C] [Linear ℂ D] [Linear ℂ E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalCategory E] {F : C ⥤ D} {F' : D ⥤ E} [F.Monoidal] [F'.Monoidal]
    (h : IsUnitaryMonoidalFunctor F) (h' : IsUnitaryMonoidalFunctor F') :
    IsUnitaryMonoidalFunctor (F ⋙ F') := by
  obtain ⟨hd, hμ, hε⟩ := h
  obtain ⟨hd', hμ', hε'⟩ := h'
  refine ⟨fun X Y f => ?_, fun X Y => ?_, ?_⟩
  · rw [Functor.comp_map, hd, hd', Functor.comp_map]
  · rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, DaggerCategory.dagger_comp,
      ← hd', hμ, hμ']
  · rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, DaggerCategory.dagger_comp,
      ← hd', hε, hε']

/-- For compact matrix quantum groups monoidal equivalence is the notion of the library. -/
theorem isMonoidallyEquivalent_comul_iff :
    IsMonoidallyEquivalent G.comul H.comul ↔
      CompactMatrixQuantumGroup.IsMonoidallyEquivalent G H := by
  constructor
  · rintro ⟨F, _, _, _, _, hF⟩
    exact ⟨toFd G ⋙ F ⋙ ofFd H, inferInstance, inferInstance, inferInstance, inferInstance,
      isUnitaryMonoidalFunctor_comp (isUnitaryMonoidalFunctor_toFd G)
        (isUnitaryMonoidalFunctor_comp hF (isUnitaryMonoidalFunctor_ofFd H))⟩
  · rintro ⟨F, _, _, _, _, hF⟩
    exact ⟨ofFd G ⋙ F ⋙ toFd H, inferInstance, inferInstance, inferInstance, inferInstance,
      isUnitaryMonoidalFunctor_comp (isUnitaryMonoidalFunctor_ofFd G)
        (isUnitaryMonoidalFunctor_comp hF (isUnitaryMonoidalFunctor_toFd H))⟩

/-- The matrix coefficients of a compact matrix quantum group generate the `*`-algebra that the
entries of its fundamental matrix generate. -/
theorem adjoin_matrixCoefficients {n : ℕ} (G : CompactMatrixQuantumGroup.{0} n) :
    StarAlgebra.adjoin ℂ (matrixCoefficients G.comul : Set G.carrier) = G.coefficientAlgebra := by
  refine le_antisymm (StarAlgebra.adjoin_le ?_) (StarAlgebra.adjoin_le ?_)
  · refine (Submodule.span_le (p := G.coefficientAlgebra.toSubalgebra.toSubmodule)).2 ?_
    rintro _ ⟨k, v, hv, -, i, j, rfl⟩
    exact CompactMatrixQuantumGroup.mem_coefficientAlgebra_of_isCorepMat
      (.of_comul hv.mem_unitary hv.comul_apply) i j
  · rintro _ ⟨p, rfl⟩
    exact StarAlgebra.subset_adjoin ℂ _
      ((CompactMatrixQuantumGroupIsomorphismSanity.coefficientAlgebra_subset_matrixCoefficients
        (Fin.pos p.1) G).1 (G.fund_mem_coefficientAlgebra p.1 p.2))

/-- For compact matrix quantum groups isomorphy is the notion of the library. -/
theorem isIsomorphic_comul_iff {n m : ℕ} (G : CompactMatrixQuantumGroup.{0} n)
    (H : CompactMatrixQuantumGroup.{0} m) :
    IsIsomorphic G.comul H.comul ↔ CompactMatrixQuantumGroup.IsIsomorphic G H := by
  rw [CompactQuantumGroup.IsIsomorphic, adjoin_matrixCoefficients, adjoin_matrixCoefficients]
  rfl

end Link

/-! ## Corepresentations and their tensor product -/

section Corepresentations

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The morphisms are the complex matrices `T` with `T v = w T`, entry by entry. -/
theorem exists_hom_iff (V W : FdCorep Δ) (T : Matrix (Fin W.dim) (Fin V.dim) ℂ) :
    (∃ f : V ⟶ W, f.1 = T) ↔
      ∀ i j, ∑ k, T i k • V.mat k j = ∑ k, T k j • W.mat i k := by
  have h : T ∈ FreeOrth.intertwiners V.mat W.mat ↔
      ∀ i j, ∑ k, T i k • V.mat k j = ∑ k, T k j • W.mat i k := by
    rw [FreeOrth.mem_intertwiners, ← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    simp only [Matrix.mul_apply, FreeOrth.scalarMat_apply, Algebra.smul_def,
      Algebra.commutes (T _ j)]
  exact ⟨fun ⟨f, hf⟩ => h.1 (hf ▸ f.2), fun hT => ⟨⟨T, h.2 hT⟩, rfl⟩⟩

/-- The corepresentations of dimension one are the group-like unitaries. -/
theorem exists_dim_one_iff (a : A) :
    (∃ V : FdCorep Δ, V.dim = 1 ∧ ∀ i j, V.mat i j = a) ↔ a ∈ unitary A ∧ Δ a = tmul a a := by
  constructor
  · rintro ⟨⟨d, v, hv, hc⟩, rfl, ha⟩
    replace ha : ∀ i j, v i j = a := ha
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hv
    refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_⟩
    · simpa [Matrix.mul_apply, Matrix.star_apply, ha] using congrFun (congrFun h₁ 0) 0
    · simpa [Matrix.mul_apply, Matrix.star_apply, ha] using congrFun (congrFun h₂ 0) 0
    · simpa [ha] using hc 0 0
  · rintro ⟨hu, hc⟩
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hu
    refine ⟨⟨1, Matrix.of fun _ _ => a, Unitary.mem_iff.2 ⟨?_, ?_⟩, fun _ _ => by simpa using hc⟩,
      rfl, fun _ _ => rfl⟩
    · ext i j
      rw [Subsingleton.elim i j]
      simp [Matrix.mul_apply, Matrix.star_apply, h₁]
    · ext i j
      rw [Subsingleton.elim i j]
      simp [Matrix.mul_apply, Matrix.star_apply, h₂]

/-- Non-example: a unitary matrix of scalars is a corepresentation only if it is the identity. -/
theorem mat_eq_one_of_scalar [Nontrivial A] (V : FdCorep Δ)
    (h : ∀ i j, ∃ c : ℂ, V.mat i j = algebraMap ℂ A c) : V.mat = 1 := by
  choose C hC using h
  have hsq : V.mat * V.mat = V.mat := by
    refine Matrix.ext fun i j => ?_
    have h : algebraMap ℂ (CStarMinTensor A A) (C i j) =
        algebraMap ℂ (CStarMinTensor A A) (∑ k, C i k * C k j) := by
      rw [← AlgHomClass.commutes Δ, ← hC, V.isUnitaryCorepMatrix.comul_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hC i k, hC k j, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_tmul, tmul_smul, tmul_one_one, smul_smul, ← Algebra.algebraMap_eq_smul_one]
    have : Nontrivial (A ⊗[ℂ] A) := ⟨1, 0, fun e => one_ne_zero (α := A)
      (by simpa [Algebra.TensorProduct.one_def] using congrArg (LinearMap.mul' ℂ A) e)⟩
    have : Nontrivial (CStarMinTensor A A) := (ofAlgTensor_injective (A := A) (B := A)).nontrivial
    rw [Matrix.mul_apply, hC i j, (algebraMap ℂ _).injective h, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hC i k, hC k j, map_mul]
  have hu := (Unitary.mem_iff.1 V.isUnitaryCorepMatrix.mem_unitary).1
  calc V.mat = star V.mat * V.mat * V.mat := by rw [hu, one_mul]
    _ = 1 := by rw [mul_assoc, hsq, hu]

/-- The entries of a tensor product, in this order of the factors. -/
theorem tensor_spec (V W : FdCorep Δ) : (V.tensor W).dim = V.dim * W.dim ∧
    ∀ (i : Fin V.dim) (k : Fin W.dim) (j : Fin V.dim) (l : Fin W.dim),
      (V.tensor W).mat (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
        V.mat i j * W.mat k l :=
  ⟨rfl, fun i k j l => finKron_apply _ _ i k j l⟩

/-- The invariant vectors of a tensor product: `∑ i, eᵢ ⊗ F eᵢ` is a morphism from the trivial
corepresentation to `v ⊗ w` exactly if `w F = F v̄`, where `v̄` has the entries `v_ij*`. -/
theorem exists_hom_trivial_tensor_iff {n : ℕ} {v w : Matrix (Fin n) (Fin n) A}
    (hv : IsUnitaryCorepMatrix Δ v) (hw : IsUnitaryCorepMatrix Δ w)
    (F : Matrix (Fin n) (Fin n) ℂ) :
    (∃ f : FdCorep.trivial Δ ⟶ (FdCorep.mk n v hv).tensor (FdCorep.mk n w hw),
        ∀ (i k : Fin n) (j : Fin 1), f.1 (finProdFinEquiv (i, k)) j = F k i) ↔
      w * F.map (algebraMap ℂ A) = F.map (algebraMap ℂ A) * v.map star := by
  set E : Matrix (Fin n) (Fin n) A := F.map (algebraMap ℂ A)
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hv.mem_unitary
  -- the equations of a morphism, entry by entry
  have h3 (T : Matrix (Fin (n * n)) (Fin 1) ℂ)
      (hT : ∀ (i k : Fin n) (j : Fin 1), T (finProdFinEquiv (i, k)) j = F k i) :
      T ∈ FreeOrth.intertwiners (1 : Matrix (Fin 1) (Fin 1) A) (finKron v w) ↔
        v * (w * E)ᵀ = Eᵀ := by
    rw [FreeOrth.mem_intertwiners, Matrix.mul_one, eq_comm, ← Matrix.ext_iff, ← Matrix.ext_iff,
      ← finProdFinEquiv.forall_congr_right, Prod.forall]
    refine forall_congr' fun i => forall_congr' fun k => ?_
    rw [Fin.forall_fin_one, FreeOrth.scalarMat_apply, hT]
    refine Eq.congr ?_ rfl
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, finKron_apply,
      FreeOrth.scalarMat_apply, hT, mul_assoc]
    rfl
  have h4 : (E * v.map star)ᵀ = star v * Eᵀ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, E]
    exact Finset.sum_congr rfl fun c _ => Algebra.commutes _ _
  have h5 : v * (w * E)ᵀ = Eᵀ ↔ w * E = E * v.map star := by
    rw [← transpose_inj (A := w * E), h4]
    constructor
    · intro h
      rw [← h, ← mul_assoc, h₁, one_mul]
    · intro h
      rw [h, ← mul_assoc, h₂, one_mul]
  rw [← h5]
  constructor
  · rintro ⟨f, hf⟩
    exact (h3 f.1 hf).1 f.2
  · intro h
    have hT : ∀ (i k : Fin n) (j : Fin 1), (Matrix.of fun (p : Fin (n * n)) (_ : Fin 1) =>
        F (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1) (finProdFinEquiv (i, k)) j =
          F k i := fun i k j => by
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
    exact ⟨⟨_, (h3 _ hT).2 h⟩, hT⟩

/-- If `v` is irreducible and `w = F v̄ F⁻¹`, then the morphisms from the trivial corepresentation to
`v ⊗ w` are the multiples of `∑ i, eᵢ ⊗ F eᵢ`. -/
theorem exists_hom_trivial_tensor_span {n : ℕ} {v w : Matrix (Fin n) (Fin n) A}
    (hv : IsUnitaryCorepMatrix Δ v) (hw : IsUnitaryCorepMatrix Δ w)
    (hirr : ∀ f : FdCorep.mk n v hv ⟶ FdCorep.mk n v hv, ∃ c : ℂ, f = c • 𝟙 (FdCorep.mk n v hv))
    (F : GL (Fin n) ℂ)
    (hF : w * F.1.map (algebraMap ℂ A) = F.1.map (algebraMap ℂ A) * v.map star) :
    ∃ t : FdCorep.trivial Δ ⟶ (FdCorep.mk n v hv).tensor (FdCorep.mk n w hw),
      (∀ (i k : Fin n) (j : Fin 1), t.1 (finProdFinEquiv (i, k)) j = F.1 k i) ∧
        ∀ f : FdCorep.trivial Δ ⟶ (FdCorep.mk n v hv).tensor (FdCorep.mk n w hw),
          ∃ c : ℂ, f = c • t := by
  obtain ⟨t, ht⟩ := (exists_hom_trivial_tensor_iff hv hw F.1).2 hF
  refine ⟨t, ht, fun f => ?_⟩
  -- the morphism as a matrix `G` with `w G = G v̄`, so that `F⁻¹ G` commutes with `v̄`
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin n) (Fin n) ℂ,
      ∀ (i k : Fin n) (j : Fin 1), f.1 (finProdFinEquiv (i, k)) j = G k i :=
    ⟨Matrix.of fun k i => f.1 (finProdFinEquiv (i, k)) (0 : Fin 1), fun i k j =>
      congrArg (f.1 (finProdFinEquiv (i, k))) (Subsingleton.elim j (0 : Fin 1))⟩
  have h1 := (exists_hom_trivial_tensor_iff hv hw G).1 ⟨f, hG⟩
  set e : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) A := (algebraMap ℂ A).mapMatrix
  have h2 : v.map star * e (F⁻¹.1 * G) = e (F⁻¹.1 * G) * v.map star := by
    have h3 : e F⁻¹.1 * e F.1 = 1 := by rw [← map_mul, F.inv_mul, map_one]
    calc v.map star * e (F⁻¹.1 * G) = e F⁻¹.1 * (e F.1 * v.map star) * e (F⁻¹.1 * G) := by
          rw [← mul_assoc, h3, one_mul]
      _ = e F⁻¹.1 * (w * e F.1) * e (F⁻¹.1 * G) := by rw [show w * e F.1 = _ from hF]; rfl
      _ = e F⁻¹.1 * (w * e G) := by
          rw [mul_assoc, mul_assoc w, ← map_mul, ← mul_assoc F.1, F.mul_inv, one_mul]
      _ = e (F⁻¹.1 * G) * v.map star := by rw [show w * e G = _ from h1, map_mul, mul_assoc]; rfl
  obtain ⟨c, hc⟩ := hirr ⟨(F⁻¹.1 * G).map star, by
    refine Matrix.ext fun i j => ?_
    have h4 := congrArg star (congrFun (congrFun h2 i) j)
    simp only [Matrix.mul_apply, star_sum, star_mul, Matrix.map_apply, star_star] at h4
    have h5 (a : ℂ) (x : A) : algebraMap ℂ A (star a) * x = x * star (algebraMap ℂ A a) := by
      rw [Algebra.commutes, algebraMap_star_comm]
    have h6 (a : ℂ) (x : A) : star (algebraMap ℂ A a) * x = x * algebraMap ℂ A (star a) := by
      rw [← algebraMap_star_comm, Algebra.commutes]
    change ∑ x, algebraMap ℂ A (star ((F⁻¹.1 * G) i x)) * v x j =
      ∑ x, v i x * algebraMap ℂ A (star ((F⁻¹.1 * G) x j))
    exact (Finset.sum_congr rfl fun x _ => h5 _ _).trans
      (h4.symm.trans (Finset.sum_congr rfl fun x _ => h6 _ _))⟩
  refine ⟨star c, Subtype.ext (Matrix.ext fun p j => ?_)⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective p
  have h5 : F⁻¹.1 * G = star c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have h7 : (F⁻¹.1 * G).map star = c • (1 : Matrix (Fin n) (Fin n) ℂ) := congrArg Subtype.val hc
    ext a b
    have h8 := congrArg star (congrFun (congrFun h7 a) b)
    simpa [Matrix.one_apply, apply_ite] using h8
  have h6 : G = star c • F.1 := by
    rw [← one_mul G, ← F.mul_inv, mul_assoc, h5, Matrix.mul_smul, mul_one]
  refine (hG i k j).trans ?_
  rw [h6]
  exact congrArg (star c * ·) (ht i k j).symm

/-- The source's value: for the free orthogonal quantum group with parameter `F` the morphisms from
the trivial corepresentation to the square of the fundamental one are the multiples of
`t_F = ∑ i, eᵢ ⊗ F eᵢ`. -/
theorem exists_hom_trivial_fundamental_sq {n : ℕ} (hn : 2 ≤ n) {F : GL (Fin n) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    ∃ (hu : IsUnitaryCorepMatrix (freeOrthogonal F).comul (freeOrthogonal F).fund)
      (t : FdCorep.trivial (freeOrthogonal F).comul ⟶
        (FdCorep.mk n _ hu).tensor (FdCorep.mk n _ hu)),
      (∀ (i k : Fin n) (j : Fin 1), t.1 (finProdFinEquiv (i, k)) j = F.1 k i) ∧
        ∀ f : FdCorep.trivial (freeOrthogonal F).comul ⟶
          (FdCorep.mk n _ hu).tensor (FdCorep.mk n _ hu), ∃ z : ℂ, f = z • t := by
  have hu : IsUnitaryCorepMatrix (freeOrthogonal F).comul (freeOrthogonal F).fund :=
    ⟨(freeOrthogonal F).fund_mem_unitary, (freeOrthogonal F).comul_fund⟩
  refine ⟨hu, exists_hom_trivial_tensor_span hu hu (fun f => ?_) F
    (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).2⟩
  obtain ⟨g, rfl⟩ := (toFd (freeOrthogonal F)).map_surjective
    (X := UnitaryCorep.fundamental (freeOrthogonal F))
    (Y := UnitaryCorep.fundamental (freeOrthogonal F)) f
  obtain ⟨z, rfl⟩ := (CorepresentationSanity.isIrreducible_fundamental hn hF).2.2 g
  exact ⟨z, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]; rfl⟩

/-- Example: the fundamental matrix of a compact matrix quantum group. -/
theorem exists_mat_eq_fund {n : ℕ} (G : CompactMatrixQuantumGroup.{0} n) :
    ∃ (V : FdCorep G.comul) (h : V.dim = n),
      ∀ i j, V.mat i j = G.fund (Fin.cast h i) (Fin.cast h j) :=
  ⟨(toFd G).obj (UnitaryCorep.fundamental G), rfl, fun _ _ => rfl⟩

/-- Example: the fundamental corepresentation of `SU_q(2)`, of dimension two and irreducible. -/
theorem exists_fundamental_SUq (q : ℝ) (hq : q ≠ 0) :
    ∃ V : FdCorep (SUq q hq).comul, V.dim = 2 ∧ ∀ f : V ⟶ V, ∃ c : ℂ, f = c • 𝟙 V := by
  refine ⟨(toFd _).obj (UnitaryCorep.fundamental (SUq q hq)), rfl,
    fun f => ?_⟩
  obtain ⟨g, rfl⟩ := (toFd _).map_surjective f
  obtain ⟨c, rfl⟩ := (CorepresentationSanity.isIrreducible_fundamental_SUq q hq).2.2 g
  exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

/-- The tensor product is not commutative up to isomorphism: on the dual of a free group two
generators do not commute. -/
theorem exists_tensor_not_comm : ∃ (G : CompactMatrixQuantumGroup.{0} 2) (V W : FdCorep G.comul),
    IsEmpty (V.tensor W ≅ W.tensor V) := by
  obtain ⟨G, V, W, h⟩ := CorepresentationSanity.exists_tensor_not_comm
  exact ⟨G, (toFd G).obj V, (toFd G).obj W, ⟨fun e => h.false ((toFd G).preimageIso e)⟩⟩

/-- Value. The one-dimensional spaces of the source: let `v` be an irreducible corepresentation and
`F` an invertible complex matrix for which `w = F v̄ F⁻¹` is a corepresentation, where `v̄` has the
adjoints of the entries of `v` as entries.  The morphisms from the trivial corepresentation to
`v ⊗ w` are the multiples of `∑ i, e_i ⊗ F e_i`, and those to `w ⊗ v` are the multiples of
`∑ i, e_i ⊗ F̄⁻¹ e_i`. -/
theorem exists_hom_trivial_iff {n : ℕ} {v w : Matrix (Fin n) (Fin n) A}
    (hv : IsUnitaryCorepMatrix Δ v) (hw : IsUnitaryCorepMatrix Δ w)
    (hi : 0 < n ∧ ∀ T ∈ FreeOrth.intertwiners v v, ∃ c : ℂ, T = c • 1)
    (F : GL (Fin n) ℂ)
    (h : w = F.1.map (algebraMap ℂ A) * v.map star * F⁻¹.1.map (algebraMap ℂ A))
    (t : Fin n → Fin n → ℂ) :
    ((∃ f : FdCorep.trivial Δ ⟶ FdCorep.tensor ⟨n, v, hv⟩ ⟨n, w, hw⟩,
        ∀ i k, f.1 (finProdFinEquiv (i, k)) (0 : Fin 1) = t i k) ↔
      ∃ c : ℂ, ∀ i k, t i k = c * F.1 k i) ∧
    ((∃ f : FdCorep.trivial Δ ⟶ FdCorep.tensor ⟨n, w, hw⟩ ⟨n, v, hv⟩,
        ∀ i k, f.1 (finProdFinEquiv (i, k)) (0 : Fin 1) = t i k) ↔
      ∃ c : ℂ, ∀ i k, t i k = c * star (F⁻¹.1 k i)) := by
  subst h
  let T : Matrix (Fin (n * n)) (Fin 1) ℂ :=
    Matrix.of fun p _ => t (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hT : ∀ i k, T (finProdFinEquiv (i, k)) 0 = t i k := fun i k =>
    congrArg (fun q : Fin n × Fin n => t q.1 q.2) (finProdFinEquiv.symm_apply_apply (i, k))
  have h₁ := mem_intertwiners_conjugateMat_right F hv.mem_unitary fun T hT => hi.2 T hT
  have h₂ := mem_intertwiners_conjugateMat_left F hw.mem_unitary fun T hT => hi.2 T hT
  constructor
  · constructor
    · rintro ⟨f, hf⟩
      obtain ⟨c, hc⟩ := (h₁ f.1).1 f.2
      exact ⟨c, fun i k => (hf i k).symm.trans (hc i k)⟩
    · rintro ⟨c, hc⟩
      exact ⟨⟨T, (h₁ T).2 ⟨c, fun i k => (hT i k).trans (hc i k)⟩⟩, hT⟩
  · constructor
    · rintro ⟨f, hf⟩
      obtain ⟨c, hc⟩ := (h₂ f.1).1 f.2
      exact ⟨c, fun i k => (hf i k).symm.trans (hc i k)⟩
    · rintro ⟨c, hc⟩
      exact ⟨⟨T, (h₂ T).2 ⟨c, fun i k => (hT i k).trans (hc i k)⟩⟩, hT⟩

end Corepresentations

/-! ## Monoidal equivalence -/

section Equivalence

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {B : Type v} [CStarAlgebra B] {Δ' : B →⋆ₐ[ℂ] CStarMinTensor B B}

/-- Monoidal equivalence is reflexive. -/
theorem isMonoidallyEquivalent_refl (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) :
    IsMonoidallyEquivalent Δ Δ :=
  ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance, fun _ _ _ => rfl,
    fun _ _ => Subtype.ext Matrix.conjTranspose_one, Subtype.ext Matrix.conjTranspose_one⟩

/-- Monoidal equivalence is transitive. -/
theorem isMonoidallyEquivalent_trans {C : Type*} [CStarAlgebra C]
    {Δ'' : C →⋆ₐ[ℂ] CStarMinTensor C C} (h : IsMonoidallyEquivalent Δ Δ')
    (h' : IsMonoidallyEquivalent Δ' Δ'') : IsMonoidallyEquivalent Δ Δ'' := by
  obtain ⟨F, _, _, _, _, hF⟩ := h
  obtain ⟨F', _, _, _, _, hF'⟩ := h'
  exact ⟨F ⋙ F', inferInstance, inferInstance, inferInstance, inferInstance,
    isUnitaryMonoidalFunctor_comp hF hF'⟩

/-- The source's form of the definition: an equivalence gives a bijection of the classes of
corepresentations, which fixes the trivial one and keeps irreducibility, with linear bijections of
the spaces of intertwiners from a tensor product. -/
theorem exists_bijection_of_isMonoidallyEquivalent (h : IsMonoidallyEquivalent Δ Δ') :
    ∃ φ : FdCorep Δ → FdCorep Δ',
      Nonempty (φ (FdCorep.trivial Δ) ≅ FdCorep.trivial Δ') ∧
      (∀ V W, Nonempty (φ V ≅ φ W) → Nonempty (V ≅ W)) ∧
      (∀ V, (∀ f : V ⟶ V, ∃ c : ℂ, f = c • 𝟙 V) → ∀ f : φ V ⟶ φ V, ∃ c : ℂ, f = c • 𝟙 (φ V)) ∧
      (∀ W, ∃ V, Nonempty (φ V ≅ W)) ∧
      ∀ U V W, Nonempty ((U.tensor V ⟶ W) ≃ₗ[ℂ] ((φ U).tensor (φ V) ⟶ φ W)) := by
  obtain ⟨F, _, _, _, _, -⟩ := h
  refine ⟨F.obj, ⟨(Functor.Monoidal.εIso F).symm⟩, fun V W ⟨e⟩ => ⟨F.preimageIso e⟩,
    fun V hV g => ?_, fun W => ⟨F.objPreimage W, ⟨F.objObjPreimageIso W⟩⟩, fun U V W => ?_⟩
  · obtain ⟨f, rfl⟩ := F.map_surjective g
    obtain ⟨c, rfl⟩ := hV f
    exact ⟨c, by rw [F.map_smul, F.map_id]⟩
  · exact ⟨(LinearEquiv.ofBijective (F.mapLinearMap ℂ)
      ⟨fun a b hab => F.map_injective hab, fun g => F.map_surjective g⟩).trans
      (Linear.homCongr ℂ (Functor.Monoidal.μIso F U V).symm (Iso.refl (F.obj W)))⟩

/-- Example of the source: the free orthogonal quantum group of size three is monoidally equivalent
to some `SU_q(2)`. -/
theorem exists_isMonoidallyEquivalent_SUq : ∃ (q : ℝ) (hq : q ≠ 0),
    IsMonoidallyEquivalent (freeOrthogonal (1 : GL (Fin 3) ℂ)).comul (SUq q hq).comul := by
  obtain ⟨q, hq, h⟩ := CorepresentationSanity.exists_equivalent_size_three
  exact ⟨q, hq, (isMonoidallyEquivalent_comul_iff _).2 h⟩

/-- Non-example: the orthogonal quantum groups of sizes two and three. -/
theorem not_isMonoidallyEquivalent_two_three :
    ¬IsMonoidallyEquivalent (freeOrthogonal (1 : GL (Fin 2) ℂ)).comul
      (freeOrthogonal (1 : GL (Fin 3) ℂ)).comul := fun h =>
  CorepresentationSanity.not_isMonoidallyEquivalent_two_three
    ((isMonoidallyEquivalent_comul_iff _).1 h)

/-- Non-example: the trivial corepresentations, which are all those of the trivial group, are
corepresentations of every quantum group, but the trivial group is not equivalent to every other. -/
theorem not_forall_isMonoidallyEquivalent_point :
    ¬∀ G : CompactMatrixQuantumGroup.{0} 1,
      IsMonoidallyEquivalent (StarAlgHom.ofId ℂ (CStarMinTensor ℂ ℂ)) G.comul := fun h =>
  CorepresentationSanity.not_isMonoidallyEquivalent_trivial_sign
    ((isMonoidallyEquivalent_comul_iff CompactMatrixQuantumGroup.Witnesses.trivialGroup).1
      (h CompactMatrixQuantumGroup.Witnesses.signGroup))

/-- Non-example: the corepresentations of the cyclic group of order four and of Klein's four-group
form equivalent categories, but not with their tensor products. -/
theorem not_isMonoidallyEquivalent_cyclicFour_kleinFour :
    ¬IsMonoidallyEquivalent cyclicFour.comul kleinFour.comul := fun h =>
  CorepresentationSanity.not_isMonoidallyEquivalent_cyclicFour_kleinFour
    ((isMonoidallyEquivalent_comul_iff _).1 h)

end Equivalence

/-! ## Isomorphism -/

section Isomorphism

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {B : Type v} [CStarAlgebra B] {Δ' : B →⋆ₐ[ℂ] CStarMinTensor B B}

open CStarAlgebra QuantumHaar StandardForms.CompactQuantumGroup in
/-- The `*`-algebra that the matrix coefficients of a compact quantum group generate consists of
matrix coefficients, is dense and is a Hopf `*`-algebra. -/
theorem isHopfStarSubalgebra_adjoin (hΔ : IsCompactQuantumGroup Δ) :
    (StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A) : Set A) = matrixCoefficients Δ ∧
      Dense (StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A) : Set A) ∧
      CompactMatrixQuantumGroup.IsHopfStarSubalgebra Δ
        (StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A)) := by
  have := hΔ.nontrivial
  have hirr : matrixCoefficients Δ = irredSpan Δ := by
    refine congrArg (Submodule.span ℂ) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨m, v, hv, hi, i, j, rfl⟩
      exact ⟨m, v, hv.comul_apply, hv.mem_unitary, ⟨⟨⟨0, hi.1⟩⟩, fun T hT => hi.2 T hT⟩, i, j, rfl⟩
    · rintro ⟨m, v, hv, hvu, hi, i, j, rfl⟩
      exact ⟨m, v, ⟨hvu, hv⟩, ⟨Fin.pos_iff_nonempty.2 hi.nonempty,
        fun T hT => hi.eq_smul_one T hT⟩, i, j, rfl⟩
  obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
  have hassoc := fun φ ψ χ => conv_assoc_of_coassoc (Δ := Δ) (L := homCLM Γ) hΓ hco
    (φ := φ) (ψ := ψ) (χ := χ)
  have hL := dense_span_mul_comul_of_comul_mul (inl A A) hΔ.dense_left
  have hR := dense_span_mul_comul_of_comul_mul (inr A A) hΔ.dense_right
  obtain ⟨h, hh, hr, hl⟩ := exists_invariant_of_conv_assoc hassoc hL hR
  obtain ⟨S, hS, hd, hH⟩ := exists_hopfStarSubalgebra_of_dense hh hr hl
    (dense_span_rows_nondegenerate_entries hh hl hΓ hco hL hR)
  rw [hirr, ← hS, show StarAlgebra.adjoin ℂ (S : Set A) = S from
    le_antisymm (StarAlgebra.adjoin_le le_rfl) (StarAlgebra.subset_adjoin ℂ _)]
  exact ⟨rfl, hd, hH⟩

/-- Every quantum group is isomorphic to itself. -/
theorem isIsomorphic_refl (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : IsIsomorphic Δ Δ :=
  ⟨StarAlgEquiv.refl ℂ _, fun _ _ _ _ h => h⟩

/-- Isomorphy is transitive. -/
theorem isIsomorphic_trans {C : Type*} [CStarAlgebra C] {Δ'' : C →⋆ₐ[ℂ] CStarMinTensor C C}
    (h : IsIsomorphic Δ Δ') (h' : IsIsomorphic Δ' Δ'') : IsIsomorphic Δ Δ'' := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, fun a k b c hab => hψ _ k _ _ (hφ a k b c hab)⟩

/-- Isomorphy is symmetric. -/
theorem isIsomorphic_symm (h : IsIsomorphic Δ Δ') : IsIsomorphic Δ' Δ := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, comul_symm hφ⟩

/-- Isomorphic quantum groups are monoidally equivalent. -/
theorem isMonoidallyEquivalent_of_isIsomorphic (h : IsIsomorphic Δ Δ') :
    IsMonoidallyEquivalent Δ Δ' :=
  h.isMonoidallyEquivalent

/-- Isomorphic corepresentations have the same dimension. -/
theorem dim_eq_of_iso {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n} {V W : UnitaryCorep G}
    (e : V ≅ W) : V.dim = W.dim := by
  have h₁ := congrArg (fun f => UnitaryCorep.Hom.matrix f) e.hom_inv_id
  have h₂ := congrArg (fun f => UnitaryCorep.Hom.matrix f) e.inv_hom_id
  simp only [UnitaryCorep.matrix_comp, UnitaryCorep.matrix_id] at h₁ h₂
  simpa using Matrix.square_of_invertible _ _ h₁ h₂

/-- No irreducible corepresentation of the free orthogonal quantum group of size three has
dimension two: the dimensions are `1, 3, 8, 21, …`. -/
theorem dim_ne_two (V : UnitaryCorep (freeOrthogonal (1 : GL (Fin 3) ℂ)))
    (hV : V.IsIrreducible) : V.dim ≠ 2 := by
  have hF : IsAdmissibleParameter (1 : GL (Fin 3) ℂ) 1 := by simp [IsAdmissibleParameter]
  obtain ⟨u, -, -, hall, h0, h1, hfus⟩ :=
    CorepresentationSanity.exists_fusion (m := 3) (by norm_num) hF
  have hd0 : (u 0).dim = 1 := by rw [h0]; rfl
  have hd1 : (u 1).dim = 3 := by rw [h1]; rfl
  have hstep : ∀ k, 3 * (u (k + 1)).dim = (u (k + 2)).dim + (u k).dim := fun k => by
    have h : (u 1).dim * (u (k + 1)).dim =
        ∑ j : Fin (min 1 (k + 1) + 1), (u (1 + (k + 1) - 2 * (j : ℕ))).dim :=
      dim_eq_of_iso (hfus 1 (k + 1)).some
    rw [hd1, Fin.sum_univ_eq_sum_range (fun j => (u (1 + (k + 1) - 2 * j)).dim),
      show min 1 (k + 1) + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [h, show 1 + (k + 1) - 2 * 0 = k + 2 by omega, show 1 + (k + 1) - 2 * 1 = k by omega]
  have hmono : ∀ k, (u k).dim < (u (k + 1)).dim := fun k => by
    induction k with
    | zero => exact (hd0.trans_lt (by norm_num)).trans_eq hd1.symm
    | succ k ih => exact (show (u (k + 1)).dim < (u (k + 2)).dim by have := hstep k; omega)
  obtain ⟨k, ⟨e⟩⟩ := hall V hV
  rw [dim_eq_of_iso e]
  have hle : ∀ k, 3 ≤ (u (k + 1)).dim := fun k => by
    induction k with
    | zero => exact hd1.ge
    | succ k ih => exact ih.trans (hmono _).le
  cases k with
  | zero => omega
  | succ k => have := hle k; omega

/-- The converse fails: the free orthogonal quantum group of size three is monoidally equivalent to
some `SU_q(2)`, whose fundamental corepresentation has dimension two, and not isomorphic to it. -/
theorem exists_isMonoidallyEquivalent_not_isIsomorphic : ∃ (q : ℝ) (hq : q ≠ 0),
    IsMonoidallyEquivalent (freeOrthogonal (1 : GL (Fin 3) ℂ)).comul (SUq q hq).comul ∧
      ¬IsIsomorphic (freeOrthogonal (1 : GL (Fin 3) ℂ)).comul (SUq q hq).comul := by
  obtain ⟨q, hq, h⟩ := exists_isMonoidallyEquivalent_SUq
  refine ⟨q, hq, h, fun h' => ?_⟩
  obtain ⟨V, hdim, hV⟩ := exists_fundamental_SUq q hq
  obtain ⟨e, he⟩ := isIsomorphic_symm h'
  let φ : CoefficientMap (SUq q hq).comul (freeOrthogonal (1 : GL (Fin 3) ℂ)).comul :=
    ⟨e.toStarAlgHom, he⟩
  have := φ.functor_isEquivalence ⟨e.symm.toStarAlgHom, comul_symm he⟩ e.symm_apply_apply
    e.apply_symm_apply
  let F := φ.functor ⋙ ofFd (freeOrthogonal (1 : GL (Fin 3) ℂ))
  have hF : (F.obj V).dim = 2 := hdim
  refine dim_ne_two (F.obj V) ⟨by omega, fun f => ?_⟩ hF
  obtain ⟨g, rfl⟩ := F.map_surjective f
  obtain ⟨c, rfl⟩ := hV g
  exact ⟨c, by rw [F.map_smul, F.map_id]⟩

/-- Non-example: the functions on the cyclic group of order four and on Klein's four-group form
isomorphic `*`-algebras, with different comultiplications. -/
theorem not_isIsomorphic_cyclicFour_kleinFour :
    ¬IsIsomorphic cyclicFour.comul kleinFour.comul := fun h =>
  CompactMatrixQuantumGroupIsomorphismSanity.not_isIsomorphic_cyclicFour_kleinFour
    ((isIsomorphic_comul_iff _ _).1 h)

/-- Non-example: the scalars map into every algebra, but the trivial group is not isomorphic to the
cyclic group of order four. -/
theorem not_isIsomorphic_trivial_cyclicFour : ¬IsIsomorphic
    (ofFiniteAbelian (H := Unit) (fun _ : Fin 1 => (1 : AddChar Unit ℂ))
      fun g h hgh => absurd (Subsingleton.elim g h) hgh).comul
    cyclicFour.comul := fun h =>
  CompactMatrixQuantumGroupIsomorphismSanity.not_isIsomorphic_trivial_cyclicFour
    ((isIsomorphic_comul_iff _ _).1 h)

/-- Isomorphic quantum groups may have different C*-algebras. -/
theorem exists_isIsomorphic_not_equiv : ∃ G H : CompactMatrixQuantumGroup.{0} 2,
    IsIsomorphic G.comul H.comul ∧ IsEmpty (G.carrier ≃⋆ₐ[ℂ] H.carrier) := by
  obtain ⟨G, H, h, he⟩ :=
    CompactMatrixQuantumGroupIsomorphismSanity.exists_isIsomorphic_carrier_not_equiv
  exact ⟨G, H, (isIsomorphic_comul_iff G H).2 h, he⟩

end Isomorphism

end FurtherTheorems.CompactQuantumGroupSanity

end
