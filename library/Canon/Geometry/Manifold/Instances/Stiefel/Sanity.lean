import Canon.Geometry.Manifold.Instances.Stiefel

open Matrix ContinuousMap Topology
open scoped InnerProductSpace

noncomputable section

namespace ContinuousMap.HomotopyClasses

/-- For a discrete group `G`, sending `g` to the class of the constant map at `g` is an injective
homomorphism `G → [pt, G]`: distinct points of a discrete space are not homotopic, and the product
of classes is the class of the pointwise product `x ↦ f(x) g(x)`, in this order.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem const_injective_of_discrete (G : Type*) [TopologicalSpace G] [DiscreteTopology G]
    [Group G] :
    Function.Injective
        (fun a : G => Quotient.mk (homotopicSetoid Unit G) (ContinuousMap.const Unit a)) ∧
      ∀ a b : G, Quotient.mk (homotopicSetoid Unit G) (ContinuousMap.const Unit (a * b)) =
        Quotient.mk _ (ContinuousMap.const Unit a) *
          Quotient.mk _ (ContinuousMap.const Unit b) := by
  refine ⟨fun a b h => ?_, fun _ _ => rfl⟩
  obtain ⟨F⟩ := Quotient.exact h
  have hc : Continuous fun t : unitInterval => F (t, ()) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simpa using this

/-- The additive group `ℝ` is contractible, so `[X, ℝ]` is the trivial group for every space `X`:
every continuous map `f : X → ℝ` is homotopic to the constant map `0` by `(t, x) ↦ (1 - t) f(x)`.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem subsingleton_multiplicative_real (X : Type*) [TopologicalSpace X] :
    Subsingleton (HomotopyClasses X (Multiplicative ℝ)) := by
  have key : ∀ f : C(X, Multiplicative ℝ), Quotient.mk (homotopicSetoid X _) f = 1 := fun f =>
    Quotient.sound ⟨{ toFun := fun p => Multiplicative.ofAdd ((1 - (p.1 : ℝ)) * (f p.2).toAdd)
                      continuous_toFun := continuous_ofAdd.comp (by fun_prop)
                      map_zero_left := fun x => by simp
                      map_one_left := fun x => by simp }⟩
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun f g => (key f).trans (key g).symm⟩

end ContinuousMap.HomotopyClasses

namespace OrthonormalStiefelManifold

/-- `V_{n,1} = S^{n-1}`: the orthonormal `1`-frames of `E` are the unit sphere of `E`, by
the homeomorphism `(v) ↦ v`.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem exists_homeomorph_sphere (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    ∃ h : OrthonormalStiefelManifold 𝕜 E 1 ≃ₜ Metric.sphere (0 : E) 1, ∀ v, (h v : E) = v.1 0 :=
  ⟨{ toFun := fun v => ⟨v.1 0, mem_sphere_zero_iff_norm.2 (v.2.1 0)⟩
     invFun := fun x => ⟨fun _ => x.1, fun _ => mem_sphere_zero_iff_norm.1 x.2,
       fun i j hij => absurd (Subsingleton.elim i j) hij⟩
     left_inv := fun v => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
     right_inv := fun _ => rfl
     continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
     continuous_invFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _ },
    fun _ => rfl⟩

/-- A family `v` of `n` vectors of `ℝⁿ` is orthonormal iff the matrix with columns `v j` is
orthogonal.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem orthonormal_iff_mem_orthogonalGroup {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Orthonormal ℝ v ↔ Matrix.of (fun i j => v j i) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [orthonormal_iff_ite, mem_orthogonalGroup_iff', ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply, PiLp.inner_apply,
    Real.inner_apply]

/-- `V_{n,n} = O(n)`: an orthonormal `n`-frame of `ℝⁿ` is the same as an orthogonal
`n × n` matrix, by the homeomorphism taking a frame to the matrix with those columns.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem exists_homeomorph_orthogonalGroup (n : ℕ) :
    ∃ h : OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin n)) n ≃ₜ orthogonalGroup (Fin n) ℝ,
      ∀ v i j, (h v : Matrix (Fin n) (Fin n) ℝ) i j = v.1 j i :=
  ⟨{ toFun := fun v => ⟨Matrix.of fun i j => v.1 j i,
       (orthonormal_iff_mem_orthogonalGroup v.1).1 v.2⟩
     invFun := fun A => ⟨fun j => WithLp.toLp 2 fun i => A.1 i j,
       (orthonormal_iff_mem_orthogonalGroup _).2 A.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_induced_rng.2 <| continuous_matrix fun i j =>
       (PiLp.continuous_apply 2 _ i).comp ((continuous_apply j).comp continuous_subtype_val)
     continuous_invFun := (continuous_pi fun j => (PiLp.continuous_toLp 2 _).comp <|
       continuous_pi fun i =>
         (continuous_id.matrix_elem i j).comp continuous_subtype_val).subtype_mk _ },
    fun _ _ _ => rfl⟩

/-- `V_n(ℝᵏ)` is empty when `n > k`: there are no orthonormal `n`-frames in `ℝᵏ`.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem isEmpty_of_lt {n k : ℕ} (h : k < n) :
    IsEmpty (OrthonormalStiefelManifold ℝ (EuclideanSpace ℝ (Fin k)) n) :=
  ⟨fun v => by
    have := v.toStiefelManifold.2.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at this
    omega⟩

end OrthonormalStiefelManifold

namespace ContinuousMap.HomotopyClasses

/-- In `[pt, ℝ]` the constant maps at `0` and at `1` are one class, joined by `(t, x) ↦ t`:
homotopic maps are identified. Fails if the relation is equality of maps.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem const_zero_eq_const_one_real :
    Quotient.mk (homotopicSetoid Unit ℝ) (ContinuousMap.const Unit (0 : ℝ)) =
      Quotient.mk (homotopicSetoid Unit ℝ) (ContinuousMap.const Unit (1 : ℝ)) :=
  Quotient.sound ⟨{ toFun := fun p => (p.1 : ℝ)
                    continuous_toFun := by fun_prop
                    map_zero_left := fun _ => by simp
                    map_one_left := fun _ => by simp }⟩

/-- In `[pt, ℤ]` (`ℤ` discrete) the constant maps at `0` and at `1` are different classes: a
homotopy between them is a path in a discrete space. Fails if the relation relates all maps.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem const_zero_ne_const_one_int :
    Quotient.mk (homotopicSetoid Unit ℤ) (ContinuousMap.const Unit (0 : ℤ)) ≠
      Quotient.mk (homotopicSetoid Unit ℤ) (ContinuousMap.const Unit (1 : ℤ)) := by
  intro h
  obtain ⟨F⟩ := Quotient.exact h
  have hc : Continuous fun t : unitInterval => F (t, ()) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp at this

end ContinuousMap.HomotopyClasses

namespace OrthonormalStiefelManifold

/-- Every orthonormal `1`-frame of `ℝ` is a unit vector. Fails if the frames are only orthogonal
and nonzero, not normalised.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem norm_eq_one_real (v : OrthonormalStiefelManifold ℝ ℝ 1) : ‖v.1 0‖ = 1 :=
  v.2.1 0

/-- The two vectors of an orthonormal `2`-frame of `ℂ`, as a real inner-product space, are
orthogonal. Fails if the frames are only linearly independent unit vectors.
Catalogue: ht-def-stiefel-manifold-of-orthonormal-frames. -/
theorem inner_eq_zero_complex (v : OrthonormalStiefelManifold ℝ ℂ 2) :
    inner ℝ (v.1 0) (v.1 1) = 0 :=
  v.2.2 (show (0 : Fin 2) ≠ 1 by decide)

end OrthonormalStiefelManifold
