/-
Families of nested pairs of ideals in coordinates.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Canon.Lemmas.AlgebraicGeometry.NestedHilbert.Functor

/-!
# Nested pairs of ideals in coordinates

Let `p : R → k^ι` be a surjective linear map with kernel `𝔪^N`.  Multiplication by the elements of
`R` is then given by matrices, and the families over `A` of nested pairs of ideals of `R` are the
pairs of points of Grassmannians of `A^ι` that are nested and stable under these matrices.  An ideal
of `A` decides when a pair becomes one of these.

## Main definitions and results

* `NestedHilbert.image p I`: the submodule of `A^ι` of an ideal of `A ⊗ R`.
* `NestedHilbert.IsPair`: the pairs of submodules of `A^ι` that come from families.
* `NestedHilbert.IsFamily.isPair`, `NestedHilbert.IsPair.exists_isFamily`: families in coordinates.
* `NestedHilbert.exists_ideal_isPair`: the condition is closed.
-/

open TensorProduct AlgebraTensorModule Grassmannian
open scoped Matrix

universe u

namespace NestedHilbert

/-- A submodule that contains the kernel of a surjective map to `A^ι` has a finite projective
quotient of rank `d` exactly when its image is locally presented. -/
theorem exists_toSubmodule_eq_iff {A : Type u} [CommRing A] {M : Type*} [AddCommGroup M]
    [Module A M] {ι : Type*} [Fintype ι] {d : ℕ} (π : M →ₗ[A] ι → A) (hπ : Function.Surjective π)
    {W : Submodule A M} (hW : LinearMap.ker π ≤ W) :
    (∃ Q : Module.Grassmannian A M d, Q.toSubmodule = W) ↔ IsLocallyPresented d (W.map π) := by
  let e : (M ⧸ W) ≃ₗ[A] (ι → A) ⧸ W.map π := Submodule.quotEquivOfEq _ _ (by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq, sup_eq_left.2 hW]) ≪≫ₗ
    ((W.map π).mkQ ∘ₗ π).quotKerEquivOfSurjective ((W.map π).mkQ_surjective.comp hπ)
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Q, rfl⟩
    exact (grassmannianEquiv d ⟨Q.toSubmodule.map π, Module.Finite.equiv e,
      Module.Projective.of_equiv e, fun p ↦
        (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (Q.rankAtStalk_eq p)⟩).2
  · obtain ⟨h₁, h₂, h₃⟩ := h.quotient_properties
    exact ⟨⟨W, Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm,
      fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans (h₃ p)⟩, rfl⟩

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {R : Type u} [CommRing R]
  {A : Type u} [CommRing A] [Algebra k A] {M : R → Matrix ι ι k} {𝔪 : Ideal R} {N a b : ℕ}

/-- The submodules `N₁` and `N₂` of `A^ι` are those of two nested ideals, the multiplication being
given by the matrices `M r`. -/
def IsPair (M : R → Matrix ι ι k) (𝔪 : Ideal R) (N₁ N₂ : Submodule A (ι → A)) : Prop :=
  N₂ ≤ N₁ ∧ (∀ t ∈ 𝔪, ∀ v ∈ N₁, (M t).map (algebraMap k A) *ᵥ v ∈ N₂) ∧
    (∀ r, ∀ v ∈ N₁, (M r).map (algebraMap k A) *ᵥ v ∈ N₁) ∧
    ∀ r, ∀ v ∈ N₂, (M r).map (algebraMap k A) *ᵥ v ∈ N₂

/-- An ideal decides when given matrices take one submodule to another. -/
theorem exists_ideal_mulVec_mem (Φ : Set (Matrix ι ι k)) (N₁ N₂ : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N₂)] :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
      (∀ φ ∈ Φ, ∀ x ∈ extendSubmodule B N₁, φ.map (algebraMap k B) *ᵥ x ∈ extendSubmodule B N₂) ↔
        I ≤ RingHom.ker (algebraMap A B) := by
  obtain ⟨I, hI⟩ := exists_ideal_mem_extendSubmodule.{u, u} N₂
    {w | ∃ φ ∈ Φ, ∃ v ∈ N₁, w = φ.map (algebraMap k A) *ᵥ v}
  refine ⟨I, fun B _ _ _ _ ↦ Iff.trans ?_ (hI B)⟩
  have hv (φ : Matrix ι ι k) (v : ι → A) :
      φ.map (algebraMap k B) *ᵥ vectorMap B v = vectorMap B (φ.map (algebraMap k A) *ᵥ v) := by
    funext i
    rw [vectorMap_apply, RingHom.map_mulVec, Matrix.map_map, IsScalarTower.algebraMap_eq k A B]
    rfl
  constructor
  · rintro h _ ⟨φ, hφ, v, hvN, rfl⟩
    rw [← hv]
    exact h φ hφ _ (vectorMap_mem_extendSubmodule hvN)
  · intro h φ hφ x hx
    have hle : extendSubmodule B N₁ ≤
        (extendSubmodule B N₂).comap (φ.map (algebraMap k B)).mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨v, hvN, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hv]
      exact h _ ⟨φ, hφ, v, hvN, rfl⟩
    exact hle hx

variable [DecidableEq ι]

/-- An ideal decides when two submodules become those of nested ideals. -/
theorem exists_ideal_isPair (M : R → Matrix ι ι k) (𝔪 : Ideal R) (N₁ N₂ : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N₁)] [Module.Projective A ((ι → A) ⧸ N₂)] :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
      IsPair M 𝔪 (extendSubmodule B N₁) (extendSubmodule B N₂) ↔
        I ≤ RingHom.ker (algebraMap A B) := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_mulVec_mem {(1 : Matrix ι ι k)} N₂ N₁
  obtain ⟨I₂, h₂⟩ := exists_ideal_mulVec_mem (M '' 𝔪) N₁ N₂
  obtain ⟨I₃, h₃⟩ := exists_ideal_mulVec_mem (Set.range M) N₁ N₁
  obtain ⟨I₄, h₄⟩ := exists_ideal_mulVec_mem (Set.range M) N₂ N₂
  refine ⟨I₁ ⊔ (I₂ ⊔ (I₃ ⊔ I₄)), fun B _ _ _ _ ↦ ?_⟩
  rw [sup_le_iff, sup_le_iff, sup_le_iff, ← h₁, ← h₂, ← h₃, ← h₄, IsPair]
  simp only [Set.forall_mem_range, Set.forall_mem_image, Set.mem_singleton_iff, forall_eq,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rfl

variable [Algebra k R]

section Coordinates

/-- The linear map `A ⊗ R → A^ι` of a linear map `R → k^ι`. -/
noncomputable def coordinates (p : R →ₗ[k] ι → k) (A : Type u) [CommRing A] [Algebra k A] :
    A ⊗[k] R →ₗ[A] ι → A :=
  (piScalarRight k A A ι).toLinearMap ∘ₗ p.baseChange A

variable (p : R →ₗ[k] ι → k)

theorem coordinates_tmul (a : A) (x : R) (i : ι) : coordinates p A (a ⊗ₜ x) i = p x i • a := by
  simp [coordinates]

theorem coordinates_rTensor {B : Type u} [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (x : A ⊗[k] R) :
    coordinates p B ((IsScalarTower.toAlgHom k A B).toLinearMap.rTensor R x) =
      vectorMap B (coordinates p A x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    ext i
    rw [LinearMap.rTensor_tmul, coordinates_tmul, vectorMap_apply, coordinates_tmul]
    exact (map_smul (IsScalarTower.toAlgHom k A B) _ _).symm

variable {p}

theorem coordinates_surjective (hp : Function.Surjective p) :
    Function.Surjective (coordinates p A) :=
  (piScalarRight k A A ι).surjective.comp (LinearMap.baseChange_surjective A hp)

/-- The kernel of the coordinates is generated by that of the given map. -/
theorem ker_coordinates_le {W : Submodule A (A ⊗[k] R)} (hp : Function.Surjective p)
    (h : ∀ x, p x = 0 → 1 ⊗ₜ x ∈ W) : LinearMap.ker (coordinates p A) ≤ W := by
  intro z hz
  have hz' : p.lTensor A z = 0 := (piScalarRight k A A ι).injective (hz.trans (map_zero _).symm)
  obtain ⟨t, rfl⟩ := (lTensor_exact A (LinearMap.exact_subtype_ker_map p) hp z).1 hz'
  clear hz hz'
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a x =>
    rw [LinearMap.lTensor_tmul, ← mul_one a, ← smul_eq_mul, ← smul_tmul']
    exact W.smul_mem a (h _ x.2)

/-- Multiplication is given by matrices if the kernel of `p` is an ideal. -/
theorem exists_matrix_mul (hp : Function.Surjective p) {𝔞 : Ideal R} (h : ∀ x, p x = 0 ↔ x ∈ 𝔞) :
    ∃ M : R → Matrix ι ι k, ∀ r x, p (r * x) = M r *ᵥ p x := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  refine ⟨fun r ↦ LinearMap.toMatrix' (p ∘ₗ LinearMap.mulLeft k r ∘ₗ s), fun r x ↦ ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ← sub_eq_zero, ← map_sub, ← mul_sub, h]
  refine 𝔞.mul_mem_left r ((h _).1 ?_)
  rw [map_sub, sub_eq_zero]
  exact (LinearMap.congr_fun hs (p x)).symm

theorem coordinates_mul (hM : ∀ r x, p (r * x) = M r *ᵥ p x) (r : R) (w : A ⊗[k] R) :
    coordinates p A (1 ⊗ₜ r * w) = (M r).map (algebraMap k A) *ᵥ coordinates p A w := by
  induction w with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, Matrix.mulVec_add]
  | tmul a x =>
    ext i
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, coordinates_tmul, hM]
    simp only [Matrix.mulVec, dotProduct, coordinates_tmul, Matrix.map_apply, Algebra.smul_def,
      map_mul, mul_assoc, map_sum, Finset.sum_mul]

end Coordinates

variable (p : R →ₗ[k] ι → k)

/-- The submodule of `A^ι` of an ideal of `A ⊗ R`. -/
noncomputable abbrev image (I : Ideal (A ⊗[k] R)) : Submodule A (ι → A) :=
  (I.restrictScalars A).map (coordinates p A)

/-- The submodules of ideals are compatible with changes of ring. -/
theorem image_map {B : Type u} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (I : Ideal (A ⊗[k] R)) :
    image p (I.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (.id k R))) =
      extendSubmodule B (image p I) := by
  rw [image, restrictScalars_map_eq_span, Submodule.map_span, Set.image_image, extendSubmodule]
  simp only [coordinates_rTensor]
  rw [image, Submodule.map_coe, Set.image_image]

variable {p}

theorem coordinates_mem_image_iff {I : Ideal (A ⊗[k] R)}
    (hI : LinearMap.ker (coordinates p A) ≤ I.restrictScalars A) {w : A ⊗[k] R} :
    coordinates p A w ∈ image p I ↔ w ∈ I := by
  refine ⟨?_, fun h ↦ ⟨w, h, rfl⟩⟩
  rintro ⟨w', hw', h⟩
  have := I.sub_mem hw' (hI (x := w' - w) (by rw [LinearMap.mem_ker, map_sub, h, sub_self]))
  simpa using this

/-- A submodule of `A^ι` that is stable under multiplication is that of an ideal. -/
theorem exists_image_eq (hp : Function.Surjective p) (hM : ∀ r x, p (r * x) = M r *ᵥ p x)
    {W : Submodule A (ι → A)} (hW : ∀ r, ∀ v ∈ W, (M r).map (algebraMap k A) *ᵥ v ∈ W) :
    ∃ I : Ideal (A ⊗[k] R), LinearMap.ker (coordinates p A) ≤ I.restrictScalars A ∧
      image p I = W := by
  let I : Ideal (A ⊗[k] R) :=
  { (W.comap (coordinates p A)).toAddSubmonoid with
    smul_mem' := fun y w (hw : coordinates p A w ∈ W) ↦ by
      show coordinates p A (y * w) ∈ W
      induction y with
      | zero => simp
      | add y y' hy hy' => rw [add_mul, map_add]; exact add_mem hy hy'
      | tmul a r =>
        rw [show a ⊗ₜ[k] r = a • 1 ⊗ₜ[k] r by rw [smul_tmul', smul_eq_mul, mul_one],
          smul_mul_assoc, map_smul, coordinates_mul hM]
        exact W.smul_mem a (hW r _ hw) }
  refine ⟨I, fun w hw ↦ ?_, ?_⟩
  · show coordinates p A w ∈ W
    rw [LinearMap.mem_ker.1 hw]
    exact zero_mem _
  · exact Submodule.map_comap_eq_of_surjective (coordinates_surjective hp) W

variable {q : Ideal (A ⊗[k] R) × Ideal (A ⊗[k] R)}

theorem IsFamily.ker_le (hq : IsFamily 𝔪 N a b A q) (hp : Function.Surjective p)
    (hN : ∀ x, p x = 0 ↔ x ∈ 𝔪 ^ N) :
    LinearMap.ker (coordinates p A) ≤ q.1.restrictScalars A ∧
      LinearMap.ker (coordinates p A) ≤ q.2.restrictScalars A := by
  have h : LinearMap.ker (coordinates p A) ≤ q.2.restrictScalars A :=
    ker_coordinates_le hp fun x hx ↦ hq.2.2.1 (Ideal.mem_map_of_mem _ ((hN x).1 hx))
  exact ⟨h.trans hq.1, h⟩

/-- The submodules of a family are points of Grassmannians that are nested. -/
theorem IsFamily.isPair (hq : IsFamily 𝔪 N a b A q) (hp : Function.Surjective p)
    (hN : ∀ x, p x = 0 ↔ x ∈ 𝔪 ^ N) (hM : ∀ r x, p (r * x) = M r *ᵥ p x) :
    IsLocallyPresented a (image p q.1) ∧ IsLocallyPresented b (image p q.2) ∧
      IsPair M 𝔪 (image p q.1) (image p q.2) := by
  obtain ⟨h₁, h₂⟩ := hq.ker_le hp hN
  obtain ⟨hle, hmul, -, hQ₁, hQ₂⟩ := hq
  have hP := coordinates_surjective (A := A) hp
  refine ⟨(exists_toSubmodule_eq_iff _ hP h₁).1 hQ₁, (exists_toSubmodule_eq_iff _ hP h₂).1 hQ₂,
    Submodule.map_mono hle, ?_, ?_, ?_⟩
  · rintro t ht _ ⟨w, hw, rfl⟩
    rw [← coordinates_mul hM]
    exact ⟨_, hmul (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ht) hw), rfl⟩
  · rintro r _ ⟨w, hw, rfl⟩
    rw [← coordinates_mul hM]
    exact ⟨_, q.1.mul_mem_left _ hw, rfl⟩
  · rintro r _ ⟨w, hw, rfl⟩
    rw [← coordinates_mul hM]
    exact ⟨_, q.2.mul_mem_left _ hw, rfl⟩

/-- A family is determined by its submodules. -/
theorem IsFamily.ext {q' : Ideal (A ⊗[k] R) × Ideal (A ⊗[k] R)} (hq : IsFamily 𝔪 N a b A q)
    (hq' : IsFamily 𝔪 N a b A q') (hp : Function.Surjective p) (hN : ∀ x, p x = 0 ↔ x ∈ 𝔪 ^ N)
    (h₁ : image p q.1 = image p q'.1) (h₂ : image p q.2 = image p q'.2) : q = q' := by
  refine Prod.ext (Ideal.ext fun w ↦ ?_) (Ideal.ext fun w ↦ ?_)
  · rw [← coordinates_mem_image_iff (hq.ker_le hp hN).1, h₁,
      coordinates_mem_image_iff (hq'.ker_le hp hN).1]
  · rw [← coordinates_mem_image_iff (hq.ker_le hp hN).2, h₂,
      coordinates_mem_image_iff (hq'.ker_le hp hN).2]

/-- Every nested pair of points of Grassmannians comes from a family. -/
theorem IsPair.exists_isFamily {N₁ N₂ : Submodule A (ι → A)} (h : IsPair M 𝔪 N₁ N₂)
    (ha : IsLocallyPresented a N₁) (hb : IsLocallyPresented b N₂) (hp : Function.Surjective p)
    (hN : ∀ x, p x = 0 ↔ x ∈ 𝔪 ^ N) (hM : ∀ r x, p (r * x) = M r *ᵥ p x) :
    ∃ q, IsFamily 𝔪 N a b A q ∧ image p q.1 = N₁ ∧ image p q.2 = N₂ := by
  obtain ⟨hle, hmul, h₁, h₂⟩ := h
  have hP := coordinates_surjective (A := A) hp
  obtain ⟨I, hI, rfl⟩ := exists_image_eq hp hM h₁
  obtain ⟨J, hJ, rfl⟩ := exists_image_eq hp hM h₂
  refine ⟨(I, J), ⟨fun w hw ↦ ?_, Ideal.mul_le.2 fun y hy w hw ↦ ?_, Ideal.map_le_iff_le_comap.2
    fun x hx ↦ ?_, (exists_toSubmodule_eq_iff _ hP hI).2 ha,
    (exists_toSubmodule_eq_iff _ hP hJ).2 hb⟩, rfl, rfl⟩
  · exact (coordinates_mem_image_iff hI).1 (hle ⟨w, hw, rfl⟩)
  · refine Submodule.span_induction (p := fun y _ ↦ y * w ∈ J) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨t, ht, rfl⟩
      rw [← coordinates_mem_image_iff hJ]
      exact (coordinates_mul hM t w).symm ▸ hmul t ht _ ⟨w, hw, rfl⟩
    · simp
    · intro y y' _ _ hy hy'
      rw [add_mul]
      exact add_mem hy hy'
    · intro z y _ hy
      rw [smul_eq_mul, mul_assoc]
      exact J.mul_mem_left z hy
  · refine hJ (LinearMap.mem_ker.2 (funext fun i ↦ ?_))
    show coordinates p A (1 ⊗ₜ x) i = 0
    rw [coordinates_tmul, (hN x).2 hx, Pi.zero_apply, zero_smul]

end NestedHilbert
