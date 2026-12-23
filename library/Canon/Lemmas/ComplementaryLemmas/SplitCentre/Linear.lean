/-
The central cocharacters of a linear group over the rational numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.SplitCentre.Weights
import Canon.NumberTheory.Automorphic.LocallySymmetric.Neat

/-!
# The central cocharacters of a linear group

* `exists_weights_central`: a central cocharacter of `G ⊆ GL_N` is `a ↦ ∑ aⁱ Pᵢ` for complete
  orthogonal rational idempotents `Pᵢ` that commute with `G`.
* `exists_central_of_weights`: the converse.
* `mem_splitComponent`: the values at positive numbers lie in the split component of `G`.
-/

open CategoryTheory AlgebraicGroup LaurentPolynomial Matrix
open scoped TensorProduct

namespace ComplementaryLemmas.SplitCentre

variable {N : ℕ} {G : LinearAlgebraicGroup N}

/-- **Central cocharacters of a linear group.** A central cocharacter of `G ⊆ GL_N` is
`a ↦ ∑ aⁱ Pᵢ` for orthogonal rational idempotents `Pᵢ` with sum one that commute with `G`. -/
theorem exists_weights_central (c : CentralCocharacter (F := ℚ) G.toGroupFunctor) :
    ∃ (s : Finset ℤ) (P : s → Matrix (Fin N) (Fin N) ℚ), CompleteOrthogonalIdempotents P ∧
      (∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A) (i : s),
        Commute ((P i).map (algebraMap ℚ A)) (g : GL (Fin N) A).val) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Aˣ),
        (G.pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] A)) (Algebra.TensorProduct.lid ℚ A).toAlgHom
          (c.app (.of ℚ A) a) : GL (Fin N) A).val =
            ∑ i : s, ((a ^ (i : ℤ) : Aˣ) : A) • (P i).map (algebraMap ℚ A) := by
  let v (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ →* GL (Fin N) A :=
    (G.points A).subtype.comp ((G.pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] A))
      (Algebra.TensorProduct.lid ℚ A).toAlgHom).comp (c.app (.of ℚ A)))
  obtain ⟨s, P, hP, h⟩ := exists_weights v fun A B _ _ _ _ φ a => by
    refine Eq.trans ?_ (congrArg (fun g => ((G.pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] B))
      (Algebra.TensorProduct.lid ℚ B).toAlgHom g : G.points B) : GL (Fin N) B))
        (c.naturality (R := .of ℚ A) (S := .of ℚ B) (CommAlgCat.ofHom φ) a))
    ext x y
    exact DFunLike.congr_fun (show φ.comp (Algebra.TensorProduct.lid ℚ A).toAlgHom =
      (Algebra.TensorProduct.lid ℚ B).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) φ)
        from Algebra.TensorProduct.ext' fun q r => by simp) _
  refine ⟨s, P, hP, fun A _ _ g i => ?_, h⟩
  let z : Multiplicative ℤ →* (A[T;T⁻¹])ˣ :=
    (Units.map (AddMonoidAlgebra.of A ℤ)).comp toUnits.toMonoidHom
  have hz (i : ℤ) : ((z (.ofAdd 1) ^ i : (A[T;T⁻¹])ˣ) : A[T;T⁻¹]) = T i := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  have e : Commute (v A[T;T⁻¹] (z (.ofAdd 1))).val ((g : GL (Fin N) A).val.map C) :=
    congrArg (fun g : G.points A[T;T⁻¹] => (g : GL (Fin N) A[T;T⁻¹]).val)
      ((c.app_mem_center (.of ℚ A[T;T⁻¹]) (z (.ofAdd 1))).2 (.of ℚ A[T;T⁻¹])
        (CommAlgCat.ofHom (Algebra.TensorProduct.lid ℚ A[T;T⁻¹]).toAlgHom)
        (G.pointsMap (IsScalarTower.toAlgHom ℚ A A[T;T⁻¹]) g) trivial)
  have hC (i : s) : ((P i).map (algebraMap ℚ A)).map C = (P i).map (algebraMap ℚ A[T;T⁻¹]) :=
    Matrix.ext fun x y => (IsScalarTower.algebraMap_apply ℚ A A[T;T⁻¹] (P i x y)).symm
  exact commute_weight (P := fun i => (P i).map (algebraMap ℚ A))
    (by simpa only [h, hz, hC] using e) i

/-- Conversely, orthogonal rational idempotents `Pᵢ` that commute with `G` and integers `wᵢ` such
that `∑ a^wᵢ Pᵢ` lies in `G` for every unit `a` belong to a central cocharacter of `G`. -/
theorem exists_central_of_weights {ι : Type*} [Fintype ι] {w : ι → ℤ}
    {P : ι → Matrix (Fin N) (Fin N) ℚ} (hP : OrthogonalIdempotents P)
    (hc : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A) (i : ι),
      Commute ((P i).map (algebraMap ℚ A)) (g : GL (Fin N) A).val)
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Aˣ), ∃ g : G.points A,
      (g : GL (Fin N) A).val = ∑ i, ((a ^ w i : Aˣ) : A) • (P i).map (algebraMap ℚ A)) :
    ∃ c : CentralCocharacter (F := ℚ) G.toGroupFunctor,
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Aˣ),
        (G.pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] A)) (Algebra.TensorProduct.lid ℚ A).toAlgHom
          (c.app (.of ℚ A) a) : GL (Fin N) A).val =
            ∑ i, ((a ^ w i : Aˣ) : A) • (P i).map (algebraMap ℚ A) := by
  classical
  choose v hv using hG
  let u (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ →* G.points A := MonoidHom.mk' (v A)
    fun a b => Subtype.ext (Units.ext (by
      rw [Subgroup.coe_mul, Units.val_mul, hv, hv, hv, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, ← Matrix.map_mul, hP.mul_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i] <;> simp +contextual [mul_zpow, eq_comm]))
  have hu {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (a : Aˣ) : G.pointsMap φ (u A a) = u B (Units.map (φ : A →* B) a) := by
    refine Subtype.ext (Units.ext ?_)
    change φ.mapMatrix (v A a : GL (Fin N) A).val =
      (v B (Units.map (φ : A →* B) a) : GL (Fin N) B).val
    rw [hv, hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => Matrix.ext fun x y => ?_
    rw [← map_zpow (Units.map (φ : A →* B)), Units.coe_map]
    simp
  refine ⟨⟨fun R => (u (ℚ ⊗[ℚ] R)).comp (Units.map
    (Algebra.TensorProduct.includeRight : (R : Type) →ₐ[ℚ] ℚ ⊗[ℚ] R).toMonoidHom), ?_, ?_⟩, ?_⟩
  · intro R S f t
    refine (hu _ _).trans (congrArg (u (ℚ ⊗[ℚ] S)) (Units.ext ?_))
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  · refine fun R t => ⟨trivial, fun S f h _ => ?_⟩
    have e := hu f.hom (Units.map (Algebra.TensorProduct.includeRight :
      (R : Type) →ₐ[ℚ] ℚ ⊗[ℚ] R).toMonoidHom t)
    refine (congrArg (fun g : G.points S => Commute g (h : G.points S)) e).mpr
      (Subtype.ext (Units.ext ?_))
    change (v S _ : GL (Fin N) S).val * _ = _ * (v S _ : GL (Fin N) S).val
    rw [hv]
    exact Commute.sum_left _ _ _ fun i _ => (hc S h i).smul_left _
  · intro A _ _ a
    refine Eq.trans (congrArg (fun g : G.points A => (g : GL (Fin N) A).val)
      ((hu _ _).trans (congrArg (u A) (Units.ext ?_)))) (hv A a)
    exact (Algebra.TensorProduct.lid_tmul _ _).trans (one_smul _ _)

/-- The positive values of a central cocharacter with given weights lie in the split component. -/
theorem mem_splitComponent {ι : Type*} [Fintype ι] {w : ι → ℤ}
    {P : ι → Matrix (Fin N) (Fin N) ℚ} (hP : OrthogonalIdempotents P)
    (hc : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : G.points A) (i : ι),
      Commute ((P i).map (algebraMap ℚ A)) (g : GL (Fin N) A).val)
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Aˣ), ∃ g : G.points A,
      (g : GL (Fin N) A).val = ∑ i, ((a ^ w i : Aˣ) : A) • (P i).map (algebraMap ℚ A))
    {t : ℝˣ} (ht : 0 < (t : ℝ)) {g : G.points ℝ} (hg : (g : GL (Fin N) ℝ).val =
      ∑ i, ((t ^ w i : ℝˣ) : ℝ) • (P i).map (algebraMap ℚ ℝ)) : g ∈ G.splitComponent := by
  obtain ⟨c, hv⟩ := exists_central_of_weights hP hc hG
  exact ⟨c.app (.of ℚ ℝ) t, Subgroup.subset_closure ⟨c, t, ht, rfl⟩,
    Subtype.ext (Units.ext ((hv ℝ t).trans hg.symm))⟩

end ComplementaryLemmas.SplitCentre
