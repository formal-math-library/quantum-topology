/-
Tests for the relative singular cochain complex.
-/
import Canon.AlgebraicTopology.RelativeCochainComplex
import Canon.Lemmas.SingularCohomology.Constant
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Tests for `AlgebraicTopology.relativeCochainComplex`

* The cochains of degree `q` are the singular cochains vanishing on the simplices in the subset
  (`exists_relativeCochainComplex_iff`), and the differential is the alternating sum over the
  faces (`relativeCochainComplex_d_apply`).
* The cocycles and coboundaries of the complex are the relative cocycles and the relative
  coboundaries, of which relative cohomology is the quotient
  (`relativeCochainComplex_d_eq_zero_iff`, `exists_relativeCochainComplex_d_eq_iff`).
* Modulo the empty set the complex consists of all singular cochains
  (`exists_relativeCochainComplex_empty`); modulo the whole space it is zero
  (`subsingleton_relativeCochainComplex_univ`); a larger subset gives fewer cochains
  (`exists_relativeCochainComplex_of_subset`).
* For a point modulo the empty set, the cochains of degree `0` are the coefficients
  (`nonempty_relativeCochainComplex_unit_empty_equiv`), the differential out of degree `0` is zero
  and the one out of degree `1` is not (`relativeCochainComplex_unit_d_zero`,
  `relativeCochainComplex_unit_d_one_ne_zero`).
* The cochains of degree `q` are the linear maps from the relative chains, the free module on
  the singular simplices of the space modulo the span of those lying in the subset, to the
  coefficients (`exists_relativeCochainComplex_equiv_hom`).
* For a point modulo the empty set, the differential out of degree `1` takes the constant cochain
  `1` to the constant cochain `1`, the three faces of a triangle carrying the signs `+`, `-`, `+`
  (`relativeCochainComplex_unit_d_one_apply`).
* Modulo the two end points of the real line, a cochain of the complex can be non-zero on the
  segment joining them: it is the whole simplex, not its vertices, that has to lie in the subset
  (`exists_relativeCochainComplex_real_endpoints`).
-/

namespace AlgebraicTopology.RelativeCochainComplexSanity

universe u v w

open CategoryTheory Simplicial Opposite

section General

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (M : Type v)
  [AddCommGroup M] [Module R M] (S : Set X)

/-- The cochains of degree `q` are the singular cochains of `X` that vanish on every singular
simplex lying in `S`: every element is such a cochain, and every such cochain occurs. -/
theorem exists_relativeCochainComplex_iff (q : ℕ) (φ : singularCochain X M q) :
    (∃ ψ : (relativeCochainComplex R X M S).X q, ψ.1 = φ) ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌,
        (∀ s, SingularSimplex.toMap σ s ∈ S) → φ σ = 0 := by
  rw [← mem_relativeCochains_iff_forall (R := R)]
  exact ⟨fun ⟨ψ, h⟩ => h ▸ ψ.2, fun h => ⟨⟨φ, h⟩, rfl⟩⟩

/-- The coboundary is the dual of the boundary: on a singular simplex `σ` of dimension `q + 1`
the value of `δ φ` is the alternating sum of the values of `φ` on the faces of `σ`. -/
theorem relativeCochainComplex_d_apply (q : ℕ) (φ : (relativeCochainComplex R X M S).X q)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q + 1⦌) :
    (((relativeCochainComplex R X M S).d q (q + 1)).hom φ).1 σ =
      ∑ i : Fin (q + 2), ((-1) ^ (i : ℕ) : ℤ) •
        φ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  simp only [relativeCochainComplex, CochainComplex.of_d]
  rfl

/-- The cocycles of the complex are the relative cocycles, of which relative cohomology is a
quotient. -/
theorem relativeCochainComplex_d_eq_zero_iff (q : ℕ)
    (φ : (relativeCochainComplex R X M S).X q) :
    ((relativeCochainComplex R X M S).d q (q + 1)).hom φ = 0 ↔
      φ.1 ∈ relativeCocycles R X M S q := by
  simp only [relativeCochainComplex, CochainComplex.of_d]
  rw [mem_relativeCocycles_iff]
  constructor
  · intro h
    exact ⟨φ.2, congrArg Subtype.val h⟩
  · rintro ⟨-, h⟩
    exact Subtype.ext h

/-- The coboundaries of the complex are the relative coboundaries, by which relative cohomology
is the quotient. -/
theorem exists_relativeCochainComplex_d_eq_iff (q : ℕ) (φ : singularCochain X M (q + 1)) :
    (∃ ψ : (relativeCochainComplex R X M S).X q,
        (((relativeCochainComplex R X M S).d q (q + 1)).hom ψ).1 = φ) ↔
      φ ∈ relativeCoboundaries R X M S (q + 1) := by
  simp only [relativeCochainComplex, CochainComplex.of_d]
  rw [mem_relativeCoboundaries_succ_iff]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.1, ψ.2, rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨⟨ψ, hψ⟩, rfl⟩

/-- Modulo the empty set, every singular cochain belongs to the complex: the complex of the
pair `(X, ∅)` is the singular cochain complex of `X`. -/
theorem exists_relativeCochainComplex_empty (q : ℕ) (φ : singularCochain X M q) :
    ∃ ψ : (relativeCochainComplex R X M ∅).X q, ψ.1 = φ := by
  rw [exists_relativeCochainComplex_iff]
  intro σ hσ
  exact absurd (hσ (Classical.arbitrary _)) (Set.notMem_empty _)

/-- Modulo the whole space, the complex is zero. -/
theorem subsingleton_relativeCochainComplex_univ (q : ℕ) :
    Subsingleton ((relativeCochainComplex R X M Set.univ).X q) := by
  refine ⟨fun φ ψ => Subtype.ext (funext fun σ => ?_)⟩
  rw [mem_relativeCochains_iff_forall.1 φ.2 σ fun _ => Set.mem_univ _,
    mem_relativeCochains_iff_forall.1 ψ.2 σ fun _ => Set.mem_univ _]

/-- A cochain of the complex of `(X, T)` is a cochain of the complex of `(X, S)` for every
smaller subset `S`. -/
theorem exists_relativeCochainComplex_of_subset {T : Set X} (h : S ⊆ T) (q : ℕ)
    (φ : (relativeCochainComplex R X M T).X q) :
    ∃ ψ : (relativeCochainComplex R X M S).X q, ψ.1 = φ.1 :=
  ⟨⟨φ.1, relativeCochains_le_of_subset h q φ.2⟩, rfl⟩

/-- The cochains of degree `q` are the `R`-linear maps from the relative chains
`S_q(X; R) / S_q(S; R)` to `M`, the relative chains being the free module on the singular
`q`-simplices of `X` modulo the span of the simplices lying in `S`: a cochain corresponds to the
linear map with the same values on the simplices. -/
theorem exists_relativeCochainComplex_equiv_hom (q : ℕ) :
    ∃ e : (relativeCochainComplex R X M S).X q ≃ₗ[R]
        ((((TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ →₀ R) ⧸
          Submodule.span R {c | ∃ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌,
            (∀ s, SingularSimplex.toMap σ s ∈ S) ∧ c = Finsupp.single σ 1}) →ₗ[R] M),
      ∀ (φ : (relativeCochainComplex R X M S).X q) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌),
        e φ (Submodule.Quotient.mk (Finsupp.single σ 1)) = φ.1 σ := by
  classical
  set N : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ →₀ R) :=
    Submodule.span R {c | ∃ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌,
      (∀ s, SingularSimplex.toMap σ s ∈ S) ∧ c = Finsupp.single σ 1} with hN
  let F : ((((TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ →₀ R) ⧸ N) →ₗ[R] M) →ₗ[R]
      (relativeCochainComplex R X M S).X q :=
    { toFun := fun g => ⟨fun σ => g (Submodule.Quotient.mk (Finsupp.single σ 1)),
        mem_relativeCochains_iff_forall.2 fun σ hσ => by
          have h0 : (Submodule.Quotient.mk (Finsupp.single σ (1 : R)) :
              ((TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ →₀ R) ⧸ N) = 0 :=
            (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨σ, hσ, rfl⟩)
          rw [h0, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective F := by
    intro g g' h
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_)
    exact congrFun (congrArg Subtype.val h) σ
  have hsurj : Function.Surjective F := by
    intro φ
    refine ⟨N.liftQ (Finsupp.lift M R _ φ.1) (Submodule.span_le.2 ?_), Subtype.ext (funext fun σ => ?_)⟩
    · rintro c ⟨σ, hσ, rfl⟩
      simp [mem_relativeCochains_iff_forall.1 φ.2 σ hσ]
    · change N.liftQ (Finsupp.lift M R _ φ.1) _ (Submodule.Quotient.mk (Finsupp.single σ 1)) = _
      simp
  refine ⟨(LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).symm, fun φ σ => ?_⟩
  have h := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).apply_symm_apply φ
  exact congrFun (congrArg Subtype.val h) σ

end General

section Point

/-- The cochains of degree `0` of a point modulo the empty set are the coefficients: a non-zero
example. -/
theorem nonempty_relativeCochainComplex_unit_empty_equiv :
    Nonempty ((relativeCochainComplex ℤ PUnit.{1} ℤ ∅).X 0 ≃ₗ[ℤ] ℤ) := by
  have hmem : ∀ φ : singularCochain PUnit.{1} ℤ 0, φ ∈ relativeCochains ℤ PUnit.{1} ℤ ∅ 0 :=
    fun φ => mem_relativeCochains_iff_forall.2 fun σ hσ =>
      absurd (hσ (Classical.arbitrary _)) (Set.notMem_empty _)
  have := TopCat.subsingleton_toSSet_obj (X := PUnit.{1}) (op ⦋0⦌)
  refine ⟨LinearEquiv.ofBijective
    { toFun := fun φ => φ.1 (SingularSimplex.vertexAt PUnit.unit)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ⟨fun φ ψ h => ?_, fun a => ⟨⟨fun _ => a, hmem _⟩, rfl⟩⟩⟩
  refine Subtype.ext (funext fun σ => ?_)
  rw [Subsingleton.elim σ (SingularSimplex.vertexAt PUnit.unit)]
  exact h

/-- For a point modulo the empty set, the differential out of degree `0` is zero: the two faces
of a singular `1`-simplex of a point coincide. -/
theorem relativeCochainComplex_unit_d_zero :
    (relativeCochainComplex ℤ PUnit.{1} ℤ ∅).d 0 1 = 0 := by
  ext φ
  refine Subtype.ext (funext fun σ => ?_)
  rw [relativeCochainComplex_d_apply, ← singularCoboundary_apply_eq_sum ℤ,
    singularCoboundary_apply_of_subsingleton, if_pos Even.zero]
  rfl

/-- For a point modulo the empty set, the differential out of degree `1` is not zero: it takes
the constant cochain with value `1` to the constant cochain with value `1`. -/
theorem relativeCochainComplex_unit_d_one_ne_zero :
    (relativeCochainComplex ℤ PUnit.{1} ℤ ∅).d 1 2 ≠ 0 := by
  intro h
  have hmem : (fun _ => 1 : singularCochain PUnit.{1} ℤ 1) ∈ relativeCochains ℤ PUnit.{1} ℤ ∅ 1 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ =>
      absurd (hσ (Classical.arbitrary _)) (Set.notMem_empty _)
  have h1 := relativeCochainComplex_d_apply ℤ PUnit.{1} ℤ ∅ 1 ⟨_, hmem⟩
    (SingularSimplex.ofMap (ContinuousMap.const _ PUnit.unit))
  rw [h, ← singularCoboundary_apply_eq_sum ℤ, singularCoboundary_apply_of_subsingleton,
    if_neg (by decide)] at h1
  exact zero_ne_one h1

/-- For a point modulo the empty set, the differential out of degree `1` takes a cochain with
constant value `1` to a cochain with constant value `1`: the three faces of a singular
`2`-simplex carry the signs `+`, `-`, `+`. -/
theorem relativeCochainComplex_unit_d_one_apply
    (φ : (relativeCochainComplex ℤ PUnit.{1} ℤ ∅).X 1) (h : ∀ τ, φ.1 τ = 1)
    (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋2⦌) :
    (((relativeCochainComplex ℤ PUnit.{1} ℤ ∅).d 1 2).hom φ).1 σ = 1 := by
  rw [relativeCochainComplex_d_apply, Fin.sum_univ_three]
  simp [h]

end Point

section Line

/-- A relative cochain need not vanish on a simplex whose vertices alone lie in the subset:
modulo the two end points of the real line, some cochain of degree `1` of the complex takes the
value `1` on the segment from `0` to `1`. -/
theorem exists_relativeCochainComplex_real_endpoints :
    ∃ φ : (relativeCochainComplex ℤ ℝ ℤ {0, 1}).X 1,
      relativeCochainComplex.toCochain ℤ ℝ ℤ {0, 1} 1 φ
        (SingularSimplex.seg (ContinuousMap.id ℝ) 0 1) = 1 := by
  classical
  refine ⟨⟨fun σ => if ∀ s, SingularSimplex.toMap σ s ∈ ({0, 1} : Set ℝ) then 0 else 1,
    mem_relativeCochains_iff_forall.2 fun σ hσ => if_pos hσ⟩, if_neg fun h => ?_⟩
  have h2 := h ⟨![1 / 2, 1 / 2], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num⟩
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    ContinuousMap.comp_apply, SingularSimplex.affine_zero_one] at h2
  have h3 : (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 := h2
  norm_num at h3

end Line

end AlgebraicTopology.RelativeCochainComplexSanity
