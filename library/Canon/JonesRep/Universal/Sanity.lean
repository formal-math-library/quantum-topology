import Canon.JonesRep.Universal
import Canon.Lemmas.JonesRep.DefiningRep
import Canon.Lemmas.JonesRep.Density
import Canon.Lemmas.JonesRep.Universal

/-!
# Tests for the density notions

`JonesRep.ClosureContainsSU`: the special unitary group `SU(m)` acting on `ℂ^m` and a free
group acting on `ℂ²` through two rotations (a finitely generated group with dense image in
`SU(2)`) satisfy it; the trivial representation on a space of dimension at least two, every
representation with finite image on such a space, and the nonzero complex numbers acting on
`ℂ` by multiplication fail it; it forces determinants of modulus one and irreducibility, does
not depend on the basis, passes along equivalences, and on an inner product space it is the
density of the image among the operators that preserve the inner product and have determinant
one.

`JonesRep.ClosureContainsSUTensor`: two independent special unitary groups satisfy it, and so
do two groups with dense images acting independently, such as two free groups acting on two
copies of `ℂ²` through rotations; one representation of dimension at least two acting on both
factors fails it, with the trivial representation on `ℂ` as second factor it is
`JonesRep.ClosureContainsSU`, it does not depend on the bases, passes along equivalences, its
Kronecker products are the matrices of the tensor product of the two representations, and it
follows from the joint density of the pairs of matrices of the two representations.
-/

namespace JonesRep.Sanity

open Matrix
open scoped InnerProductSpace

section ClosureContainsSU

/-- The special unitary group `SU(m)` acting on `ℂ^m` by multiplication of column vectors
satisfies the condition: the image is the whole group. -/
theorem exists_closureContainsSU_specialUnitaryGroup (m : ℕ) :
    ∃ ρ : Representation ℂ (specialUnitaryGroup (Fin m) ℂ) (Fin m → ℂ),
      (∀ g v, ρ g v = g.1 *ᵥ v) ∧ ClosureContainsSU ρ :=
  ⟨definingRep m, fun _ _ => rfl, m, Pi.basisFun ℂ (Fin m),
    fun g => by
      rw [toMatrix_definingRep]
      exact specialUnitaryGroup_le_unitaryGroup g.2,
    fun u hu => subset_closure ⟨⟨u, hu⟩, toMatrix_definingRep m _⟩⟩

/-- A finitely generated group with dense image: the free group on two generators acting on
`ℂ²` through the rotations by one radian about two axes, the diagonal matrix with the entries
`e^i`, `e^{-i}` and the matrix with the entries `cos 1` on the diagonal and `i sin 1` off it,
satisfies the condition. -/
theorem exists_closureContainsSU_freeGroup :
    ∃ ρ : Representation ℂ (FreeGroup (Fin 2)) (Fin 2 → ℂ),
      (∀ v, ρ (FreeGroup.of 0) v =
        !![Complex.exp Complex.I, 0; 0, Complex.exp (-Complex.I)] *ᵥ v) ∧
      (∀ v, ρ (FreeGroup.of 1) v =
        !![Complex.cos 1, Complex.I * Complex.sin 1;
          Complex.I * Complex.sin 1, Complex.cos 1] *ᵥ v) ∧
      ClosureContainsSU ρ :=
  ⟨rotationRep, rotationRep_of_zero, rotationRep_of_one, 2, Pi.basisFun ℂ (Fin 2),
    fun g => by
      rw [toMatrix_rotationRep]
      exact specialUnitaryGroup_le_unitaryGroup (FreeGroup.lift rotationGen g).2,
    fun _ hu => mem_closure_range_rotationRep hu⟩

/-- The trivial representation on a space of dimension at least two fails the condition. -/
theorem not_closureContainsSU_trivial {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (h2 : 2 ≤ Module.finrank ℂ V) :
    ¬ ClosureContainsSU (Representation.trivial ℂ G V) :=
  JonesRep.not_closureContainsSU_trivial h2

/-- The trivial representation on `ℂ` satisfies the condition: in dimension one the special
unitary group is trivial. -/
theorem closureContainsSU_trivial_complex (G : Type*) [Monoid G] :
    ClosureContainsSU (Representation.trivial ℂ G ℂ) :=
  closureContainsSU_of_unitary_of_le_one _ (Module.Basis.singleton (Fin 1) ℂ)
    (fun g => by
      rw [show Representation.trivial ℂ G ℂ g = LinearMap.id from rfl, LinearMap.toMatrix_id]
      exact one_mem _) le_rfl

/-- A representation with finite image on a space of dimension at least two fails the
condition. -/
theorem not_closureContainsSU_of_finite_range {G : Type*} [Monoid G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (hfin : (Set.range ρ).Finite)
    (h2 : 2 ≤ Module.finrank ℂ V) : ¬ ClosureContainsSU ρ :=
  JonesRep.not_closureContainsSU_of_finite_range hfin h2

/-- The condition asks for a basis in which the representation is unitary, so that every
operator of the representation has a determinant of modulus one. -/
theorem norm_det_eq_one_of_closureContainsSU {G : Type*} [Monoid G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (h : ClosureContainsSU ρ) (g : G) :
    ‖LinearMap.det (ρ g)‖ = 1 :=
  h.norm_det_eq_one g

/-- The nonzero complex numbers acting on `ℂ` by multiplication fail the condition: the number
`2` acts with determinant `2`, so the representation is unitary in no basis. -/
theorem not_closureContainsSU_units :
    ¬ ClosureContainsSU
      ((algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp (Units.coeHom ℂ)) := by
  intro h
  have h2 := h.norm_det_eq_one (Units.mk0 2 two_ne_zero)
  have hdet : LinearMap.det (((algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
      (Units.coeHom ℂ)) (Units.mk0 2 two_ne_zero)) = 2 := by
    have : ((algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp (Units.coeHom ℂ))
        (Units.mk0 2 two_ne_zero) = (2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
      ext
      simp
    rw [this, LinearMap.det_smul, LinearMap.det_id]
    simp
  rw [hdet] at h2
  norm_num at h2

/-- The condition forces a representation of dimension at least two to be irreducible. -/
theorem isIrreducible_of_closureContainsSU {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} (h : ClosureContainsSU ρ)
    (h2 : 2 ≤ Module.finrank ℂ V) : ρ.IsIrreducible :=
  h.isIrreducible h2

/-- The basis is a harmless choice: in every basis in which the representation is unitary, the
condition says that the closure of the set of its matrices contains the special unitary
group. -/
theorem closureContainsSU_iff_of_unitary {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) {m : ℕ} (b : Module.Basis (Fin m) ℂ V)
    (hb : ∀ g, LinearMap.toMatrix b b (ρ g) ∈ unitaryGroup (Fin m) ℂ) :
    ClosureContainsSU ρ ↔ ∀ u ∈ specialUnitaryGroup (Fin m) ℂ,
      u ∈ closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) :=
  JonesRep.closureContainsSU_iff_of_unitary ρ b hb

/-- Equivalent representations satisfy the condition together. -/
theorem closureContainsSU_congr {G : Type*} [Monoid G] {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (φ : ρ.Equiv σ) : ClosureContainsSU ρ ↔ ClosureContainsSU σ :=
  JonesRep.closureContainsSU_congr φ

/-- The Hilbert space form: for a representation on a finite-dimensional complex inner product
space that preserves the inner product, the condition says that every operator preserving the
inner product, of determinant one, is a limit in the norm topology of operators of the
representation. -/
theorem closureContainsSU_iff_inner {G : Type*} [Monoid G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ClosureContainsSU ρ ↔ ∀ u : V →L[ℂ] V, (∀ x y, ⟪u x, u y⟫_ℂ = ⟪x, y⟫_ℂ) →
      LinearMap.det (u : V →ₗ[ℂ] V) = 1 →
        u ∈ closure (Set.range fun g : G => LinearMap.toContinuousLinearMap (ρ g)) :=
  JonesRep.closureContainsSU_iff_inner ρ hρ

end ClosureContainsSU

section ClosureContainsSUTensor

/-- Two independent special unitary groups: the product `SU(m₁) × SU(m₂)`, acting on `ℂ^{m₁}`
through the first factor and on `ℂ^{m₂}` through the second, both by multiplication of column
vectors, satisfies the condition. -/
theorem exists_closureContainsSUTensor_prod (m₁ m₂ : ℕ) :
    ∃ (ρ₁ : Representation ℂ
        (specialUnitaryGroup (Fin m₁) ℂ × specialUnitaryGroup (Fin m₂) ℂ) (Fin m₁ → ℂ))
      (ρ₂ : Representation ℂ
        (specialUnitaryGroup (Fin m₁) ℂ × specialUnitaryGroup (Fin m₂) ℂ) (Fin m₂ → ℂ)),
      (∀ g v, ρ₁ g v = g.1.1 *ᵥ v) ∧ (∀ g v, ρ₂ g v = g.2.1 *ᵥ v) ∧
        ClosureContainsSUTensor ρ₁ ρ₂ :=
  ⟨(definingRep m₁).comp (MonoidHom.fst _ _), (definingRep m₂).comp (MonoidHom.snd _ _),
    fun _ _ => rfl, fun _ _ => rfl, m₁, m₂, Pi.basisFun ℂ (Fin m₁), Pi.basisFun ℂ (Fin m₂),
    fun g => by
      rw [MonoidHom.comp_apply, toMatrix_definingRep]
      exact specialUnitaryGroup_le_unitaryGroup (MonoidHom.fst _ _ g).2,
    fun g => by
      rw [MonoidHom.comp_apply, toMatrix_definingRep]
      exact specialUnitaryGroup_le_unitaryGroup (MonoidHom.snd _ _ g).2,
    fun u₁ hu₁ u₂ hu₂ => subset_closure ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), by
      simp only [MonoidHom.comp_apply, toMatrix_definingRep, MonoidHom.coe_fst,
        MonoidHom.coe_snd]⟩⟩

/-- Independent factors: two representations whose closed images contain the special unitary
groups, of two groups acting independently, satisfy the condition for the product group. -/
theorem closureContainsSUTensor_comp_fst_snd {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G₁ V₁} {ρ₂ : Representation ℂ G₂ V₂} (h₁ : ClosureContainsSU ρ₁)
    (h₂ : ClosureContainsSU ρ₂) :
    ClosureContainsSUTensor (ρ₁.comp (MonoidHom.fst G₁ G₂)) (ρ₂.comp (MonoidHom.snd G₁ G₂)) :=
  JonesRep.closureContainsSUTensor_comp_fst_snd h₁ h₂

/-- A finitely generated group whose image is dense and not closed: the product of two free
groups on two generators, each acting on its own copy of `ℂ²` through the rotations by one
radian about two axes, satisfies the condition. The image is countable, and its closure
contains all the operators `u₁ ⊗ u₂` with `u₁`, `u₂` in `SU(2)`. -/
theorem exists_closureContainsSUTensor_freeGroup_prod :
    ∃ ρ : Representation ℂ (FreeGroup (Fin 2)) (Fin 2 → ℂ),
      (∀ v, ρ (FreeGroup.of 0) v =
        !![Complex.exp Complex.I, 0; 0, Complex.exp (-Complex.I)] *ᵥ v) ∧
      (∀ v, ρ (FreeGroup.of 1) v =
        !![Complex.cos 1, Complex.I * Complex.sin 1;
          Complex.I * Complex.sin 1, Complex.cos 1] *ᵥ v) ∧
      ClosureContainsSUTensor
        (ρ.comp (MonoidHom.fst (FreeGroup (Fin 2)) (FreeGroup (Fin 2))))
        (ρ.comp (MonoidHom.snd (FreeGroup (Fin 2)) (FreeGroup (Fin 2)))) := by
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_closureContainsSU_freeGroup
  exact ⟨ρ, h0, h1, JonesRep.closureContainsSUTensor_comp_fst_snd hρ hρ⟩

/-- One representation acting on both factors fails the condition as soon as its dimension is
at least two, whatever the group: the same element acts on the two factors, so that the
matrices of the diagonal action do not change when the factors are exchanged, and `1 ⊗ u`
does for a special unitary matrix `u` that is not a scalar. -/
theorem not_closureContainsSUTensor_self {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (h2 : 2 ≤ Module.finrank ℂ V) :
    ¬ ClosureContainsSUTensor ρ ρ :=
  JonesRep.not_closureContainsSUTensor_self ρ h2

/-- The two conditions are linked: with the trivial representation on `ℂ` as second factor the
tensor condition is the condition on the first factor. -/
theorem closureContainsSUTensor_trivial_iff {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) :
    ClosureContainsSUTensor ρ (Representation.trivial ℂ G ℂ) ↔ ClosureContainsSU ρ :=
  JonesRep.closureContainsSUTensor_trivial_iff ρ

/-- The tensor condition does not depend on the choice of the bases: in any bases in which the
two representations are unitary it says that the closure of the set of the Kronecker products
of their matrices contains every Kronecker product of two special unitary matrices. -/
theorem closureContainsSUTensor_iff_of_unitary {G : Type*} [Monoid G] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) {m₁ m₂ : ℕ}
    (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂)
    (hb₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ)
    (hb₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ) :
    ClosureContainsSUTensor ρ₁ ρ₂ ↔
      ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
        Matrix.kronecker u₁ u₂ ∈ closure (Set.range fun g : G =>
          Matrix.kronecker (LinearMap.toMatrix b₁ b₁ (ρ₁ g))
            (LinearMap.toMatrix b₂ b₂ (ρ₂ g))) :=
  JonesRep.closureContainsSUTensor_iff_of_unitary ρ₁ ρ₂ b₁ b₂ hb₁ hb₂

/-- Equivalent pairs of representations satisfy the tensor condition together. -/
theorem closureContainsSUTensor_congr {G : Type*} [Monoid G] {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] {ρ₁ : Representation ℂ G V₁}
    {ρ₂ : Representation ℂ G V₂} {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂}
    (φ₁ : ρ₁.Equiv σ₁) (φ₂ : ρ₂.Equiv σ₂) :
    ClosureContainsSUTensor ρ₁ ρ₂ ↔ ClosureContainsSUTensor σ₁ σ₂ :=
  JonesRep.closureContainsSUTensor_congr φ₁ φ₂

/-- The link with Mathlib's tensor product of representations: the condition says that, in
bases in which the two representations are unitary, the closure of the set of the matrices of
the diagonal action `ρ₁.tprod ρ₂` in the product basis contains every Kronecker product of two
special unitary matrices. -/
theorem closureContainsSUTensor_iff_tprod {G : Type*} [Monoid G] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    ClosureContainsSUTensor ρ₁ ρ₂ ↔
      ∃ (m₁ m₂ : ℕ) (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂),
        (∀ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ) ∧
        (∀ g : G, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ) ∧
          ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
            Matrix.kronecker u₁ u₂ ∈ closure (Set.range fun g : G =>
              LinearMap.toMatrix (b₁.tensorProduct b₂) (b₁.tensorProduct b₂)
                ((ρ₁.tprod ρ₂) g)) :=
  JonesRep.closureContainsSUTensor_iff_tprod ρ₁ ρ₂

/-- Independent density gives the tensor condition: if, in bases in which the two
representations are unitary, every pair of special unitary matrices is a limit of pairs of
matrices of `ρ₁ g` and `ρ₂ g`, the same `g` in both, then the closure of the image of the
diagonal action contains the tensor products of the two special unitary groups. -/
theorem closureContainsSUTensor_of_prod {G : Type*} [Monoid G] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) {m₁ m₂ : ℕ}
    (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂)
    (hb₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ)
    (hb₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ)
    (h : ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
      (u₁, u₂) ∈ closure (Set.range fun g : G =>
        (LinearMap.toMatrix b₁ b₁ (ρ₁ g), LinearMap.toMatrix b₂ b₂ (ρ₂ g)))) :
    ClosureContainsSUTensor ρ₁ ρ₂ := by
  refine ⟨m₁, m₂, b₁, b₂, hb₁, hb₂, fun u₁ hu₁ u₂ hu₂ => ?_⟩
  have hc : Continuous fun p : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ =>
      Matrix.kronecker p.1 p.2 :=
    continuous_matrix fun i j =>
      (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
  refine map_mem_closure (f := fun p : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ =>
    Matrix.kronecker p.1 p.2) hc (h u₁ hu₁ u₂ hu₂) ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g, rfl⟩

end ClosureContainsSUTensor

end JonesRep.Sanity
