import Canon.Geometry.Manifold.Topological.DiskCategory
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Tests for the symmetric monoidal category `Disk_n`

The tests are about `DiskCat.instSymmetricCategory`: the values of the symmetry on the two
summands, the summand inclusions that it exchanges, the failure of the fold map `ℝⁿ ⊔ ℝⁿ → ℝⁿ` to be
a morphism, the objects of `Disk_0`, and the properties of the underlying spaces. Spaces that are
not objects: a point for `n > 0`, the closed interval for `n = 1`, and the disjoint union of
infinitely many points for `n = 0`.
-/

namespace DiskCat.Sanity

open CategoryTheory MonoidalCategory Topology

variable {n : ℕ}

/-- One copy of a space is the disjoint union of the family of its copies indexed by `Unit`. -/
def sigmaUnitHomeomorph (E : Type) [TopologicalSpace E] : E ≃ₜ Σ _ : Unit, E where
  toFun x := ⟨(), x⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigmaMk (σ := fun _ : Unit => E) (i := ())
  continuous_invFun := continuous_sigma fun _ => continuous_id

/-- `ℝⁿ` is the disjoint union of one copy of `ℝⁿ`. -/
theorem isDiskUnion_euclidean (n : ℕ) : IsDiskUnion n (EuclideanSpace ℝ (Fin n)) :=
  ⟨Unit, inferInstance, ⟨sigmaUnitHomeomorph _⟩⟩

/-- The object `ℝⁿ` of `Disk_n`. -/
def euclidean (n : ℕ) : DiskCat n :=
  .of (EuclideanSpace ℝ (Fin n)) (isDiskUnion_euclidean n)

/-- The inclusion of the first summand, a morphism `M ⟶ M ⊔ N` of `Disk_n`. -/
def inl (M N : DiskCat n) : M ⟶ M ⊗ N :=
  homMk Sum.inl IsOpenEmbedding.inl

/-- The inclusion of the second summand, a morphism `N ⟶ M ⊔ N` of `Disk_n`. -/
def inr (M N : DiskCat n) : N ⟶ M ⊗ N :=
  homMk Sum.inr IsOpenEmbedding.inr

/-- The symmetry sends a point of the first summand of `M ⊔ N` to the same point of the second
summand of `N ⊔ M`. -/
theorem braiding_hom_inl (M N : DiskCat n) (x : M) :
    (β_ M N).hom (inl M N x) = inr N M x :=
  rfl

/-- The symmetry sends a point of the second summand of `M ⊔ N` to the same point of the first
summand of `N ⊔ M`. -/
theorem braiding_hom_inr (M N : DiskCat n) (y : N) :
    (β_ M N).hom (inr M N y) = inl N M y :=
  rfl

/-- The symmetry exchanges the two summand inclusions. -/
theorem inl_comp_braiding (M N : DiskCat n) : inl M N ≫ (β_ M N).hom = inr N M :=
  rfl

/-- The two summand inclusions of `M ⊔ M` differ as soon as `M` has a point. -/
theorem inl_ne_inr (M : DiskCat n) [Nonempty M] : inl M M ≠ inr M M := fun h =>
  Sum.inl_ne_inr (congrArg (fun f : M ⟶ M ⊗ M => f (Classical.arbitrary M)) h)

/-- The symmetry of `M ⊔ M` is the identity only if `M` is empty. -/
theorem braiding_hom_eq_id_iff (M : DiskCat n) : (β_ M M).hom = 𝟙 (M ⊗ M) ↔ IsEmpty M := by
  constructor
  · intro h
    by_contra hM
    rw [not_isEmpty_iff] at hM
    refine inl_ne_inr M ?_
    rw [← inl_comp_braiding M M, h, Category.comp_id]
  · intro hM
    ext (x | x) <;> exact hM.elim x

/-- The summand inclusions of `M ⊔ N` are morphisms of `Disk_n`, and the symmetry carries the
inclusion of `M` into `M ⊔ N` to its inclusion into `N ⊔ M`. -/
theorem exists_inl_comp_braiding (M N : DiskCat n) :
    ∃ (i : M ⟶ M ⊗ N) (j : M ⟶ N ⊗ M), i ≫ (β_ M N).hom = j ∧
      (∀ x, i x = Sum.inl x) ∧ ∀ x, j x = Sum.inr x :=
  ⟨inl M N, inr N M, rfl, fun _ => rfl, fun _ => rfl⟩

/-- No morphism out of `M ⊔ M` is unchanged by the symmetry, when `M` has a point: a morphism is
injective, so it separates the two copies of a point. -/
theorem braiding_comp_ne (M N : DiskCat n) [Nonempty M] (μ : M ⊗ M ⟶ N) :
    (β_ M M).hom ≫ μ ≠ μ := fun h =>
  Sum.inl_ne_inr <| (show IsOpenEmbedding μ from μ.2).injective <| by
    have := congrArg (fun f : M ⊗ M ⟶ N => f (inl M M (Classical.arbitrary M))) h
    exact this.symm

/-- The fold map `ℝⁿ ⊔ ℝⁿ → ℝⁿ` is not a morphism of `Disk_n`: no morphism `ℝⁿ ⊔ ℝⁿ ⟶ ℝⁿ` is
unchanged by the symmetry, so `ℝⁿ` carries no commutative multiplication. -/
theorem not_exists_braiding_comp_eq (n : ℕ) :
    ¬ ∃ μ : euclidean n ⊗ euclidean n ⟶ euclidean n,
      (β_ (euclidean n) (euclidean n)).hom ≫ μ = μ := by
  rintro ⟨μ, h⟩
  have : Nonempty (euclidean n) := ⟨(0 : EuclideanSpace ℝ (Fin n))⟩
  exact braiding_comp_ne _ _ μ h

/-- `Disk_0` contains the one-point space: an object `M` with a point such that `M ⊔ M` is a
single orbit of the symmetry. -/
theorem exists_braiding_orbit_eq_univ :
    ∃ M : DiskCat 0, Nonempty M ∧
      ∀ x y : (M ⊗ M : DiskCat 0), x = y ∨ (β_ M M).hom x = y := by
  refine ⟨euclidean 0, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩, ?_⟩
  rintro (a | a) (b | b)
  · exact .inl (congrArg Sum.inl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b))
  · exact .inr (congrArg Sum.inr (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b))
  · exact .inr (congrArg Sum.inl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b))
  · exact .inl (congrArg Sum.inr (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b))

/-- The self-symmetry of `M ⊔ M` is trivial exactly when `M` is isomorphic to the unit object. -/
theorem braiding_hom_eq_id_iff_nonempty_iso_tensorUnit (M : DiskCat n) :
    (β_ M M).hom = 𝟙 (M ⊗ M) ↔ Nonempty (M ≅ 𝟙_ (DiskCat n)) := by
  rw [braiding_hom_eq_id_iff]
  constructor
  · intro hM
    exact ⟨isoMk (Homeomorph.empty (X := M) (Y := PEmpty))⟩
  · rintro ⟨f⟩
    exact ⟨fun x => (f.hom x : PEmpty).elim⟩

/-- The symmetry of `ℝⁿ ⊔ ℝⁿ` is not the disjoint union of two morphisms: these preserve the
summands, and the symmetry exchanges them. -/
theorem tensorHom_ne_braiding (n : ℕ) (f g : euclidean n ⟶ euclidean n) :
    f ⊗ₘ g ≠ (β_ (euclidean n) (euclidean n)).hom := fun h =>
  Sum.inl_ne_inr (congrArg
    (fun φ : euclidean n ⊗ euclidean n ⟶ euclidean n ⊗ euclidean n =>
      φ (inl (euclidean n) (euclidean n) (0 : EuclideanSpace ℝ (Fin n)))) h)

/-- In `Disk_0` the object `ℝ⁰ ⊔ ℝ⁰` is a two-point space, and its automorphisms are the identity
and the symmetry. -/
theorem iso_eq_refl_or_eq_braiding (f : euclidean 0 ⊗ euclidean 0 ≅ euclidean 0 ⊗ euclidean 0) :
    f = Iso.refl _ ∨ f = β_ (euclidean 0) (euclidean 0) := by
  have hinj : Function.Injective f.hom := (show IsOpenEmbedding f.hom from f.hom.2).injective
  have key : ∀ x : (euclidean 0 ⊗ euclidean 0 : DiskCat 0),
      x = Sum.inl (0 : EuclideanSpace ℝ (Fin 0)) ∨ x = Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) := by
    rintro (a | a)
    · exact .inl (congrArg Sum.inl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a 0))
    · exact .inr (congrArg Sum.inr (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a 0))
  rcases key (f.hom (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)))) with h | h
  · refine .inl (Iso.ext (hom_ext fun x => ?_))
    rcases key x with rfl | rfl
    · exact h
    · rcases key (f.hom (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))) with h' | h'
      · exact (Sum.inr_ne_inl (hinj (h'.trans h.symm))).elim
      · exact h'
  · refine .inr (Iso.ext (hom_ext fun x => ?_))
    rcases key x with rfl | rfl
    · exact h
    · rcases key (f.hom (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))) with h' | h'
      · exact h'
      · exact (Sum.inr_ne_inl (hinj (h'.trans h.symm))).elim

/-- The objects of `Disk_0` are finite sets. -/
theorem finite_of_dimension_zero (M : DiskCat 0) : Finite M := by
  obtain ⟨ι, _, ⟨e⟩⟩ := M.isDiskUnion
  have : Finite (Σ _ : ι, EuclideanSpace ℝ (Fin 0)) :=
    Finite.of_injective Sigma.fst fun p q h => by
      obtain ⟨i, x⟩ := p
      obtain ⟨j, y⟩ := q
      obtain rfl : i = j := h
      exact congrArg _ (Subsingleton.elim x y)
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Every object of `Disk_n` is a topological `n`-manifold: it is Hausdorff and second countable,
and each of its points lies in the domain of a chart onto `ℝⁿ`. -/
theorem isTopologicalManifold (M : DiskCat n) :
    T2Space M ∧ SecondCountableTopology M ∧
      ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        x ∈ φ.source ∧ φ.target = Set.univ := by
  obtain ⟨ι, _, ⟨e⟩⟩ := M.isDiskUnion
  refine ⟨e.symm.t2Space, e.secondCountableTopology, fun x => ?_⟩
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (Σ _ : ι, EuclideanSpace ℝ (Fin n)) :=
    (IsOpenEmbedding.sigmaMk (σ := fun _ : ι => EuclideanSpace ℝ (Fin n))
      (i := (e x).1)).toOpenPartialHomeomorph _
  refine ⟨e.toOpenPartialHomeomorph.trans ψ.symm, ?_, ?_⟩
  · simp [ψ]
  · simp [ψ]

/-- The isomorphisms of `Disk_n` are the homeomorphisms. -/
theorem nonempty_iso_iff (M N : DiskCat n) : Nonempty (M ≅ N) ↔ Nonempty (M ≃ₜ N) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨{ toFun := f.hom
             invFun := f.inv
             left_inv := fun x => congrArg (fun g : M ⟶ M => g x) f.hom_inv_id
             right_inv := fun x => congrArg (fun g : N ⟶ N => g x) f.inv_hom_id
             continuous_toFun := (show IsOpenEmbedding f.hom from f.hom.2).continuous
             continuous_invFun := (show IsOpenEmbedding f.inv from f.inv.2).continuous }⟩
  · rintro ⟨e⟩
    exact ⟨isoMk e⟩

/-- The unit object of `Disk_n` is the empty space. -/
theorem isEmpty_tensorUnit (n : ℕ) : IsEmpty (𝟙_ (DiskCat n)) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- A nonempty object of `Disk_n`, `n > 0`, is not compact: the objects are unions of open discs,
not of closed ones. -/
theorem not_compactSpace (hn : 0 < n) (M : DiskCat n) [Nonempty M] : ¬ CompactSpace M := by
  intro hM
  obtain ⟨ι, _, ⟨e⟩⟩ := M.isDiskUnion
  have : CompactSpace (Σ _ : ι, EuclideanSpace ℝ (Fin n)) := e.compactSpace
  have hc : CompactSpace (EuclideanSpace ℝ (Fin n)) :=
    (IsClosedEmbedding.sigmaMk (σ := fun _ : ι => EuclideanSpace ℝ (Fin n))
      (i := (e (Classical.arbitrary M)).1)).compactSpace
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ
    (isCompact_univ)

/-- In `Disk_0` the symmetry `M ⊔ N ≅ N ⊔ M` is a bijection between finite sets. -/
theorem finite_and_bijective_braiding_of_dimension_zero (M N : DiskCat 0) :
    Finite (M ⊗ N : DiskCat 0) ∧ Function.Bijective (β_ M N).hom :=
  ⟨finite_of_dimension_zero (M ⊗ N), Function.bijective_iff_has_inverse.2
    ⟨(β_ M N).inv, fun x => congrArg (fun g : M ⊗ N ⟶ M ⊗ N => g x) (β_ M N).hom_inv_id,
      fun x => congrArg (fun g : N ⊗ M ⟶ N ⊗ M => g x) (β_ M N).inv_hom_id⟩⟩

/-- For `n > 0` the copy of a nonempty object `M` in `N ⊔ M`, the image of the first summand of
`M ⊔ N` under the symmetry, is not compact: the objects are unions of open discs, not of closed
ones. -/
theorem not_isCompact_range_braiding_inl (hn : 0 < n) (M N : DiskCat n) [Nonempty M] :
    ¬ IsCompact (Set.range fun x : M => (β_ M N).hom (Sum.inl x : (M ⊗ N : DiskCat n))) := by
  intro hc
  have h1 : IsCompact ((Sum.inr : M → N ⊕ M) ⁻¹' Set.range (Sum.inr : M → N ⊕ M)) :=
    IsClosedEmbedding.inr.isCompact_preimage hc
  rw [Set.preimage_range] at h1
  exact not_compactSpace hn M (isCompact_univ_iff.1 h1)

/-- `ℝⁿ` is an object of `Disk_n`, and its symmetry is the exchange of the two copies of `ℝⁿ`. -/
theorem exists_braiding_euclidean (n : ℕ) :
    ∃ (M : DiskCat n) (e : M ≃ₜ EuclideanSpace ℝ (Fin n)),
      ∀ x : (M ⊗ M : DiskCat n), Sum.map e e ((β_ M M).hom x) = Sum.swap (Sum.map e e x) :=
  ⟨euclidean n, Homeomorph.refl _, by rintro (x | x) <;> rfl⟩

/-- A point is not an object of `Disk_n` for `n > 0`: the exchange of two points is not the
symmetry of an object, as no object of `Disk_n` is a one-point space. -/
theorem not_exists_braiding_unit (hn : 0 < n) :
    ¬ ∃ (M : DiskCat n) (e : M ≃ₜ Unit),
      ∀ x : (M ⊗ M : DiskCat n), Sum.map e e ((β_ M M).hom x) = Sum.swap (Sum.map e e x) := by
  rintro ⟨M, e, -⟩
  have : Nonempty M := ⟨e.symm ()⟩
  exact not_compactSpace hn M e.symm.compactSpace

/-- The closed interval is not an object of `Disk_1`: the exchange of the two copies of the closed
interval is not the symmetry of an object, as no object of `Disk_1` is homeomorphic to the closed
interval. -/
theorem not_exists_braiding_closedBall :
    ¬ ∃ (M : DiskCat 1) (e : M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1),
      ∀ x : (M ⊗ M : DiskCat 1), Sum.map e e ((β_ M M).hom x) = Sum.swap (Sum.map e e x) := by
  rintro ⟨M, e, -⟩
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : Nonempty M := ⟨e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact not_compactSpace Nat.one_pos M e.symm.compactSpace

/-- A disjoint union of infinitely many points is not an object of `Disk_0`: the exchange of the
two copies of the discrete space `ℕ` is not the symmetry of an object, as no object of `Disk_0` is
homeomorphic to `ℕ`. -/
theorem not_exists_braiding_nat :
    ¬ ∃ (M : DiskCat 0) (e : M ≃ₜ ℕ),
      ∀ x : (M ⊗ M : DiskCat 0), Sum.map e e ((β_ M M).hom x) = Sum.swap (Sum.map e e x) := by
  rintro ⟨M, e, -⟩
  have := finite_of_dimension_zero M
  have : Finite ℕ := Finite.of_equiv M e.toEquiv
  exact not_finite ℕ

end DiskCat.Sanity
