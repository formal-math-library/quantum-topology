import Canon.Lemmas.Checks.Pseudounitary.PositiveDimension
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.PositiveSphericalTwist
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.TensorCat.Pseudounitary

/-!
# The canonical spherical structure of a pseudounitary fusion category

A fusion category over `ℂ` is pseudounitary when its global dimension is its Frobenius–Perron
dimension.  It is so exactly when it has a spherical structure for which the dimension of every
object is its Frobenius–Perron dimension, and this structure is unique (Etingof, Nikshych and
Ostrik, *On fusion categories*, Proposition 8.23).  The same holds over any algebraically closed
field of characteristic zero, for an embedding of its real cyclotomic numbers into `ℝ` (Drinfeld,
Gelaki, Nikshych and Ostrik, *On braided fusion categories I*, subsection 2.6).

* `Checks.Pseudounitary.map_squaredNorm_le_FPdim_sq`: the squared norm of a simple object is at most
  the square of its Frobenius–Perron dimension.
* `Checks.Pseudounitary.existsUnique_isPositiveSpherical`: a fusion category that is pseudounitary
  for an embedding has exactly one positive spherical structure.
* `Checks.Pseudounitary.isPseudounitary_iff_existsUnique`: the case of `ℂ`.
* `Checks.Pseudounitary.map_globalDim_eq_FPdimCat_iff_existsUnique`,
  `Checks.Pseudounitary.isPseudounitary_iff_existsUnique_isPositiveTwist`: in a braided fusion
  category the same for ribbon structures.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

universe w v u

namespace Checks.Pseudounitary

section Embedding

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (ϕ : maxCyclotomicReal k →+* ℝ)
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion k C]

/-- The positive dimension of the representative of a class of simple objects is its norm. -/
theorem positiveDim_out (c : SimpleClass C) : positiveDim ϕ c.out = simpleNorm ϕ c.out :=
  (positiveDim_eq_sum ϕ (outDecomposition c)).trans (Fin.sum_univ_one _)

/-- **The squared norm of a simple object is at most the square of its Frobenius–Perron dimension**,
for every embedding of the real cyclotomic numbers. -/
theorem map_squaredNorm_le_FPdim_sq (X : C) [Simple X] {z : maxCyclotomicReal k}
    (hz : (z : k) = squaredNorm k X) : ϕ z ≤ FPdim X ^ 2 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have hsq : z = simpleNorm ϕ (SimpleClass.mk X).out ^ 2 := by
    refine Subtype.ext (hz.trans ?_)
    rw [SubmonoidClass.coe_pow, simpleNorm_sq, squaredNorm_eq_of_iso k e]
  rw [hsq, map_pow, ← FrobeniusPerron.FPdim_eq_of_iso e, ← positiveDim_out]
  exact pow_le_pow_left₀ (positiveDim_nonneg ϕ _) (positiveDim_le_FPdim ϕ _) 2

/-- The global dimension as a real cyclotomic number: the sum of the squares of the positive
dimensions. -/
theorem globalDim_eq_sum_positiveDim_sq [Fintype (SimpleClass C)] :
    ((∑ c : SimpleClass C, positiveDim ϕ c.out ^ 2 : maxCyclotomicReal k) : k) =
      globalDim k C := by
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [SubmonoidClass.coe_pow, positiveDim_out, simpleNorm_sq]

/-- In a fusion category that is pseudounitary for the embedding `ϕ`, the positive dimension is the
Frobenius–Perron dimension. -/
theorem positiveDim_eq_FPdim {z : maxCyclotomicReal k} (hz : (z : k) = globalDim k C)
    (h : ϕ z = FPdimCat k C) (X : C) : ϕ (positiveDim ϕ X) = FPdim X := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [← globalDim_eq_sum_positiveDim_sq ϕ, Subtype.coe_inj] at hz
  rw [hz, map_sum, FPdimCat, finsum_eq_sum_of_fintype] at h
  have hle : ∀ c ∈ Finset.univ, ϕ (positiveDim ϕ (c : SimpleClass C).out ^ 2) ≤ FPdim c.out ^ 2 :=
    fun c _ => by
      rw [map_pow]
      exact pow_le_pow_left₀ (positiveDim_nonneg ϕ _) (positiveDim_le_FPdim ϕ _) 2
  have hc : ∀ c : SimpleClass C, ϕ (positiveDim ϕ c.out) = FPdim c.out := fun c => by
    have h1 := (Finset.sum_eq_sum_iff_of_le hle).1 h c (Finset.mem_univ c)
    rw [map_pow] at h1
    exact (pow_left_inj₀ (positiveDim_nonneg ϕ _) (FrobeniusPerron.FPdim_nonneg _)
      two_ne_zero).1 h1
  rw [positiveDim, finsum_eq_sum_of_fintype, map_sum, FPdim_eq_sum_finrank_mul k X]
  exact Finset.sum_congr rfl fun c _ => by
    rw [map_nsmul, nsmul_eq_mul, ← positiveDim_out, hc]

/-- Where positive dimensions are multiplicative, the positive isomorphisms are a pivotal
structure. -/
@[instance_reducible]
noncomputable def positivePivotal (h : ∀ X Y : C,
    ϕ (positiveDim ϕ (X ⊗ Y)) = ϕ (positiveDim ϕ X) * ϕ (positiveDim ϕ Y)) :
    PivotalCategoryB C where
  pivotalIso := positiveIso ϕ
  pivotalIso_naturality := comp_positiveIso ϕ
  pivotalIso_tensor X Y := (positiveDim_tensor ϕ X Y).2 (h X Y)

section Multiplicative

variable (h : ∀ X Y : C,
  ϕ (positiveDim ϕ (X ⊗ Y)) = ϕ (positiveDim ϕ X) * ϕ (positiveDim ϕ Y))

/-- The pivotal structure of the positive isomorphisms is spherical. -/
theorem isSpherical_positivePivotal :
    letI := positivePivotal ϕ h
    IsSpherical C :=
  letI := positivePivotal ϕ h
  ⟨fun {X} f => (quantumTrace_mate_eq_loop _).symm.trans (isBalancedIso_positiveIso ϕ X f).symm⟩

/-- The dimensions of the pivotal structure of the positive isomorphisms are the positive
dimensions. -/
theorem scalarDim_positivePivotal (X : C) :
    letI := positivePivotal ϕ h
    PivotalCategoryB.scalarDim k X = (positiveDim ϕ X : k) := by
  let _ := positivePivotal ϕ h
  unfold PivotalCategoryB.scalarDim PivotalCategoryB.dim
  rw [(isSpherical_positivePivotal ϕ h).leftTrace_eq_rightTrace, ← quantumTrace_pivotalIso_hom]
  change endScalar k (quantumTraceB (positiveIso ϕ X).hom) = _
  rw [quantumTrace_positiveIso,
    endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C)))]

/-- The pivotal structure of the positive isomorphisms is a positive spherical structure. -/
theorem isPositiveSpherical_positivePivotal :
    letI := positivePivotal ϕ h
    IsPositiveSpherical ϕ C := by
  let _ := positivePivotal ϕ h
  refine ⟨inferInstance, isSpherical_positivePivotal ϕ h, fun c =>
    ⟨positiveDim ϕ c.out, (scalarDim_positivePivotal ϕ h c.out).symm, ?_⟩⟩
  rw [positiveDim_out]
  exact simpleNorm_pos ϕ c.out

end Multiplicative

/-- **The canonical spherical structure** (Drinfeld, Gelaki, Nikshych and Ostrik, Proposition 2.16).
A fusion category whose global dimension an embedding `ϕ` of the real cyclotomic numbers maps to the
Frobenius–Perron dimension has exactly one `ϕ`-positive spherical structure. -/
theorem existsUnique_isPositiveSpherical {z : maxCyclotomicReal k} (hz : (z : k) = globalDim k C)
    (h : ϕ z = FPdimCat k C) : ∃! _ : PivotalCategoryB C, IsPositiveSpherical ϕ C := by
  have hX := positiveDim_eq_FPdim ϕ hz h
  have hmul : ∀ X Y : C, ϕ (positiveDim ϕ (X ⊗ Y)) =
      ϕ (positiveDim ϕ X) * ϕ (positiveDim ϕ Y) := fun X Y => by
    rw [hX, hX, hX, FrobeniusPerron.FPdim_tensor k]
  exact ⟨positivePivotal ϕ hmul, isPositiveSpherical_positivePivotal ϕ hmul, fun P h' =>
    IsPositiveSpherical.pivotalCategory_eq P _ h' (isPositiveSpherical_positivePivotal ϕ hmul)⟩

end Embedding

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion ℂ C]

/-- **The canonical spherical structure of a pseudounitary fusion category** (Etingof, Nikshych and
Ostrik, Proposition 8.23).  A fusion category over `ℂ` is pseudounitary exactly when it has a
spherical structure for which the dimension of every object is its Frobenius–Perron dimension, and
there is only one such structure. -/
theorem isPseudounitary_iff_existsUnique :
    IsPseudounitary C ↔ ∃! _ : PivotalCategoryB C, IsSpherical C ∧
      ∀ X : C, PivotalCategoryB.scalarDim ℂ X = (FPdim X : ℂ) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  constructor
  · rintro ⟨_, h⟩
    have hz := globalDim_eq_sum_positiveDim_sq maxCyclotomicReal.toReal (C := C)
    have hX := positiveDim_eq_FPdim maxCyclotomicReal.toReal hz (by
      change Complex.re _ = _
      rw [hz, h, Complex.ofReal_re])
    have hX' : ∀ X : C, (positiveDim maxCyclotomicReal.toReal X : ℂ) = (FPdim X : ℂ) := fun X => by
      rw [← hX X]
      exact (RealCyclotomic.ofReal_re (positiveDim maxCyclotomicReal.toReal X).2).symm
    have hmul : ∀ X Y : C, maxCyclotomicReal.toReal (positiveDim maxCyclotomicReal.toReal (X ⊗ Y)) =
        maxCyclotomicReal.toReal (positiveDim maxCyclotomicReal.toReal X) *
          maxCyclotomicReal.toReal (positiveDim maxCyclotomicReal.toReal Y) := fun X Y => by
      rw [hX, hX, hX, FrobeniusPerron.FPdim_tensor ℂ]
    refine ⟨positivePivotal _ hmul, ⟨isSpherical_positivePivotal _ hmul, fun X => ?_⟩,
      fun P ⟨h1, h2⟩ => ?_⟩
    · rw [scalarDim_positivePivotal, hX']
    · refine IsPositiveSpherical.pivotalCategory_eq P _ ⟨inferInstance, h1, fun c =>
        ⟨positiveDim maxCyclotomicReal.toReal c.out, (hX' c.out).trans (h2 c.out).symm, ?_⟩⟩
        (isPositiveSpherical_positivePivotal _ hmul)
      rw [positiveDim_out]
      exact simpleNorm_pos _ c.out
  · rintro ⟨P, ⟨h1, h2⟩, -⟩
    refine ⟨inferInstance, ?_⟩
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype, FPdimCat, finsum_eq_sum_of_fintype,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [squaredNorm_eq_scalarDim_sq, h2, Complex.ofReal_pow]

end Complex

section Braided

variable {k : Type w} [Field k] [CharZero k] (φ : k →+* ℂ)

/-- A homomorphism from `k` to `ℂ` restricts to an embedding of the real cyclotomic numbers of `k`
into the real numbers. -/
theorem exists_restrict_maxCyclotomicReal :
    ∃ ϕ : maxCyclotomicReal k →+* ℝ, ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ) := by
  have him : ∀ z : maxCyclotomicReal k, (φ z).im = 0 := fun z =>
    RealCyclotomic.im_map_eq_zero (φ.comp (maxCyclotomic k).subtype)
      (z := ⟨z, RealCyclotomic.le_maxCyclotomic k z.2⟩) z.2
  exact ⟨{ toFun := fun z => (φ z).re
           map_one' := by simp
           map_mul' := fun z w => by simp [him]
           map_zero' := by simp
           map_add' := fun z w => by simp }, fun z => Complex.ext rfl (him z)⟩

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- **The canonical ribbon structure.**  A braided fusion category has a positive ribbon structure
for a homomorphism `φ` from the field to `ℂ` exactly when `φ` maps its global dimension to its
Frobenius–Perron dimension, and there is only one. -/
theorem map_globalDim_eq_FPdimCat_iff_existsUnique :
    φ (globalDim k C) = (FPdimCat k C : ℂ) ↔ ∃! θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist φ θ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  constructor
  · intro h
    obtain ⟨ϕ, hϕ⟩ := exists_restrict_maxCyclotomicReal φ
    have hz := globalDim_eq_sum_positiveDim_sq ϕ (C := C)
    obtain ⟨P, hP, hu⟩ := existsUnique_isPositiveSpherical ϕ hz (by
      rw [← hz, hϕ] at h
      exact_mod_cast h)
    refine ⟨_, (isPositiveSpherical_iff_isPositiveTwist_pivotalTwist hϕ).1 hP, fun θ hθ => ?_⟩
    have h1 := hu _ ((isPositiveSpherical_twistPivotal_iff hϕ hθ.1).2 hθ)
    rw [← hθ.1.2.1.pivotalTwist_twistPivotal]
    subst h1
    rfl
  · rintro ⟨θ, hθ, -⟩
    rw [hθ.1.2.globalDim_eq_sum k, FPdimCat, finsum_eq_sum_of_fintype, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_pow, hθ.map_ribbonScalarDim_eq_FPdim c, Complex.ofReal_pow]

/-- A braided fusion category over `ℂ` is pseudounitary exactly when it has a ribbon structure for
which every simple object has a positive dimension, and there is only one. -/
theorem isPseudounitary_iff_existsUnique_isPositiveTwist {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] : IsPseudounitary C ↔ ∃! θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ := by
  rw [← map_globalDim_eq_FPdimCat_iff_existsUnique]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

end Braided

end Checks.Pseudounitary
