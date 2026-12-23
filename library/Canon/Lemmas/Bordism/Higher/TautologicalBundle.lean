import Canon.Lemmas.Analysis.StarProjection
import Canon.Topology.Grassmannian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.VectorBundle.Basic

/-!
# The tautological bundle over the Grassmannian

The tautological bundle over the Grassmannian of `d`-planes of a Euclidean space `E` has the plane
itself as its fibre over a plane; its total space is a subspace of the product of the
Grassmannian and of `E`.  It is a vector bundle of rank `d`: it is locally trivial, and the
changes of trivialisation are continuous families of linear maps.

The trivialisation at a plane `P` is defined over the open set of the planes `Q` for which the
operator `P Q + (1 - P) (1 - Q)`, written with the orthogonal projections, is invertible.  This
operator is the identity for `Q = P`; it maps the plane of `Q` into the plane of `P`, where it is
the orthogonal projection, and its inverse maps the plane of `P` into the plane of `Q`.  The
trivialisation sends a vector of the plane of `Q` to the coordinates of its orthogonal projection
to the plane of `P` in a fixed orthonormal basis.

## Main definitions

* `RealGrassmannian.ofSubmodule K hK`: the point of the Grassmannian with plane `K`.
* `RealGrassmannian.Tautological d E`: the tautological bundle over `Gr_d(E)`, with the topology
  of its total space as a subspace of `Gr_d(E) × E`.
* `RealGrassmannian.transfer P Q`: the operator `P Q + (1 - P) (1 - Q)`.
* `RealGrassmannian.Tautological.trivialization P`: the local trivialisation at `P`.

## Main results

* `RealGrassmannian.Tautological.fiberBundle`, `RealGrassmannian.Tautological.vectorBundle`: the
  tautological bundle is a fibre bundle and a vector bundle with fibre `ℝ^d`.
-/

open Bundle Module Set Topology

namespace RealGrassmannian

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The point of the Grassmannian `Gr_d(E)` whose plane is a given subspace `K` of dimension
`d`: the orthogonal projection onto `K`. -/
noncomputable def ofSubmodule (K : Submodule ℝ E) (hK : finrank ℝ K = d) : RealGrassmannian d E :=
  ⟨K.starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact hK⟩

/-- The plane of the point of the Grassmannian given by a subspace is that subspace. -/
theorem toSubmodule_ofSubmodule (K : Submodule ℝ E) (hK : finrank ℝ K = d) :
    (ofSubmodule K hK).toSubmodule = K :=
  Submodule.range_starProjection K

/-- The values of the projection of a point of the Grassmannian lie in its plane. -/
theorem val_apply_mem (P : RealGrassmannian d E) (w : E) : P.1 w ∈ P.toSubmodule :=
  ⟨w, rfl⟩

/-- Two points of `Gr_d(E)` are equal as soon as the plane of one lies in the plane of the
other: the planes have the same dimension. -/
theorem eq_of_toSubmodule_le {P Q : RealGrassmannian d E} (h : P.toSubmodule ≤ Q.toSubmodule) :
    P = Q :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 Q.2.1).mpr
    (Submodule.eq_of_le_of_finrank_eq h (P.2.2.trans Q.2.2.symm)))

/-- A point of the Grassmannian is the orthogonal projection onto its plane. -/
theorem val_eq_starProjection (P : RealGrassmannian d E) : P.1 = P.toSubmodule.starProjection :=
  (ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 isStarProjection_starProjection).mpr
    (Submodule.range_starProjection P.toSubmodule).symm

/-- In a space of dimension `d` the Grassmannian of `d`-planes has at most one point: a
`d`-plane is the whole space. -/
theorem subsingleton_of_finrank_eq (h : finrank ℝ E = d) : Subsingleton (RealGrassmannian d E) :=
  ⟨fun P Q => eq_of_toSubmodule_le (by
    have hQ : Q.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (Q.2.2.trans h.symm)
    rw [hQ]
    exact le_top)⟩

/-- An orthonormal basis of the plane of a point of the Grassmannian, indexed by `Fin d`. -/
noncomputable def orthonormalBasis (P : RealGrassmannian d E) :
    OrthonormalBasis (Fin d) ℝ P.toSubmodule :=
  (stdOrthonormalBasis ℝ P.toSubmodule).reindex (finCongr P.2.2)

/-- The tautological bundle over the Grassmannian `Gr_d(E)`: the fibre over a plane is the plane
itself, with its structure of a vector space. -/
def Tautological (d : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : RealGrassmannian d E) : Type :=
  P.toSubmodule

noncomputable instance Tautological.addCommGroup (P : RealGrassmannian d E) :
    AddCommGroup (Tautological d E P) :=
  inferInstanceAs (AddCommGroup P.toSubmodule)

noncomputable instance Tautological.module (P : RealGrassmannian d E) :
    Module ℝ (Tautological d E P) :=
  inferInstanceAs (Module ℝ P.toSubmodule)

/-- A vector of the tautological bundle, as a vector of the ambient space. -/
def Tautological.val {P : RealGrassmannian d E} (v : Tautological d E P) : E :=
  (show P.toSubmodule from v : E)

/-- A vector of the tautological bundle lies in the plane over which it sits. -/
theorem Tautological.val_mem {P : RealGrassmannian d E} (v : Tautological d E P) :
    v.val ∈ P.toSubmodule :=
  Subtype.property (show P.toSubmodule from v)

/-- Two points of the total space of the tautological bundle over the same plane and with the
same vector of the ambient space are equal. -/
theorem Tautological.ext (F : Type) {p q : TotalSpace F (Tautological d E)}
    (h₁ : p.proj = q.proj) (h₂ : p.snd.val = q.snd.val) : p = q := by
  obtain ⟨P, v⟩ := p
  obtain ⟨Q, w⟩ := q
  dsimp only at h₁
  subst h₁
  congr 1
  exact Subtype.ext h₂

/-- The topology of the total space of the tautological bundle: the pairs of a plane and of a
vector of that plane form a subspace of the product of the Grassmannian and of the ambient
space. -/
noncomputable instance Tautological.topologicalSpace (F : Type) :
    TopologicalSpace (TotalSpace F (Tautological d E)) :=
  TopologicalSpace.induced (fun p => (p.proj, p.snd.val)) inferInstance

/-- A map to the total space of the tautological bundle is continuous exactly when the plane and
the vector, seen in the ambient space, depend continuously on the point. -/
theorem Tautological.continuous_iff (F : Type) {α : Type*} [TopologicalSpace α]
    {f : α → TotalSpace F (Tautological d E)} :
    Continuous f ↔ Continuous fun a => ((f a).proj, (f a).snd.val) :=
  continuous_induced_rng

/-- The orthogonal projection onto a plane is idempotent. -/
theorem val_mul_val (P : RealGrassmannian d E) : P.1 * P.1 = P.1 :=
  P.2.1.isIdempotentElem

/-- The operator `P Q + (1 - P) (1 - Q)` of two planes, written with their orthogonal
projections: on the plane of `Q` it is the orthogonal projection to the plane of `P`, and on the
orthogonal complement of the plane of `Q` it is the orthogonal projection to the orthogonal
complement of the plane of `P`. -/
noncomputable def transfer (P Q : RealGrassmannian d E) : E →L[ℝ] E :=
  P.1 * Q.1 + (1 - P.1) * (1 - Q.1)

/-- For equal planes the operator is the identity. -/
theorem transfer_self (P : RealGrassmannian d E) : transfer P P = 1 := by
  unfold transfer
  have h := P.val_mul_val
  calc P.1 * P.1 + (1 - P.1) * (1 - P.1) = P.1 * P.1 + (1 - P.1 - P.1 + P.1 * P.1) := by
        noncomm_ring
    _ = 1 := by rw [h]; abel

/-- The operator followed by the projection onto the first plane is the composite of the two
projections. -/
theorem val_mul_transfer (P Q : RealGrassmannian d E) : P.1 * transfer P Q = P.1 * Q.1 := by
  unfold transfer
  have h := P.val_mul_val
  calc P.1 * (P.1 * Q.1 + (1 - P.1) * (1 - Q.1))
      = P.1 * P.1 * Q.1 + (P.1 - P.1 * P.1) * (1 - Q.1) := by noncomm_ring
    _ = P.1 * Q.1 := by rw [h]; simp

/-- The projection onto the second plane followed by the operator is the composite of the two
projections. -/
theorem transfer_mul_val (P Q : RealGrassmannian d E) : transfer P Q * Q.1 = P.1 * Q.1 := by
  unfold transfer
  have h := Q.val_mul_val
  calc (P.1 * Q.1 + (1 - P.1) * (1 - Q.1)) * Q.1
      = P.1 * (Q.1 * Q.1) + (1 - P.1) * (Q.1 - Q.1 * Q.1) := by noncomm_ring
    _ = P.1 * Q.1 := by rw [h]; simp

/-- The operator depends continuously on the second plane. -/
theorem continuous_transfer (P : RealGrassmannian d E) :
    Continuous fun Q : RealGrassmannian d E => transfer P Q := by
  unfold transfer
  fun_prop

/-- The set of the planes `Q` for which the operator `P Q + (1 - P) (1 - Q)` is invertible: the
planes that the orthogonal projection maps isomorphically onto the plane `P`. -/
def transferSet (P : RealGrassmannian d E) : Set (RealGrassmannian d E) :=
  {Q | IsUnit (transfer P Q)}

/-- The set of the planes over which the trivialisation at `P` is defined is open. -/
theorem isOpen_transferSet (P : RealGrassmannian d E) : IsOpen (transferSet P) :=
  Units.isOpen.preimage P.continuous_transfer

/-- A plane lies in the set over which its trivialisation is defined. -/
theorem mem_transferSet_self (P : RealGrassmannian d E) : P ∈ transferSet P := by
  change IsUnit (transfer P P)
  rw [transfer_self]
  exact isUnit_one

/-- The inverse of the operator intertwines the two projections, so that it maps the plane of
`P` into the plane of `Q`. -/
theorem inverse_mul_val {P Q : RealGrassmannian d E} (h : Q ∈ transferSet P) :
    Ring.inverse (transfer P Q) * P.1 = Q.1 * Ring.inverse (transfer P Q) := by
  have h1 : Ring.inverse (transfer P Q) * transfer P Q = 1 := Ring.inverse_mul_cancel _ h
  have h2 : transfer P Q * Ring.inverse (transfer P Q) = 1 := Ring.mul_inverse_cancel _ h
  have h3 : P.1 * transfer P Q = transfer P Q * Q.1 :=
    (val_mul_transfer P Q).trans (transfer_mul_val P Q).symm
  calc Ring.inverse (transfer P Q) * P.1
      = Ring.inverse (transfer P Q) * (P.1 * (transfer P Q * Ring.inverse (transfer P Q))) := by
        rw [h2, mul_one]
    _ = Ring.inverse (transfer P Q) * (P.1 * transfer P Q) * Ring.inverse (transfer P Q) := by
        noncomm_ring
    _ = Ring.inverse (transfer P Q) * transfer P Q * Q.1 * Ring.inverse (transfer P Q) := by
        rw [h3]; noncomm_ring
    _ = Q.1 * Ring.inverse (transfer P Q) := by rw [h1, one_mul]

/-- The coordinates, in the chosen orthonormal basis of the plane `P`, of the orthogonal
projection of a vector to the plane. -/
noncomputable def coord (P : RealGrassmannian d E) : E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (P.orthonormalBasis.repr.toContinuousLinearEquiv :
      P.toSubmodule →L[ℝ] EuclideanSpace ℝ (Fin d)) ∘L
    P.toSubmodule.orthogonalProjectionOnto

/-- The vector of the plane `P` with given coordinates in the chosen orthonormal basis. -/
noncomputable def vec (P : RealGrassmannian d E) : EuclideanSpace ℝ (Fin d) →L[ℝ] E :=
  P.toSubmodule.subtypeL ∘L
    (P.orthonormalBasis.repr.symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin d) →L[ℝ] P.toSubmodule)

/-- The coordinates of the vector with coordinates `w` are `w`. -/
theorem coord_vec (P : RealGrassmannian d E) (w : EuclideanSpace ℝ (Fin d)) :
    P.coord (P.vec w) = w := by
  simp [coord, vec]

/-- The vector whose coordinates are those of `x` is the orthogonal projection of `x` to the
plane. -/
theorem vec_coord (P : RealGrassmannian d E) (x : E) : P.vec (P.coord x) = P.1 x := by
  rw [val_eq_starProjection]
  simp [coord, vec]

/-- A vector with given coordinates lies in the plane. -/
theorem val_vec (P : RealGrassmannian d E) (w : EuclideanSpace ℝ (Fin d)) :
    P.1 (P.vec w) = P.vec w := by
  rw [← vec_coord, coord_vec]

/-- A vector and its orthogonal projection to the plane have the same coordinates. -/
theorem coord_val (P : RealGrassmannian d E) (x : E) : P.coord (P.1 x) = P.coord x := by
  rw [← vec_coord, coord_vec]

namespace Tautological

/-- The topology of a fibre of the tautological bundle: that of the plane, a subspace of the
ambient space. -/
instance topologicalSpaceFibre (P : RealGrassmannian d E) :
    TopologicalSpace (Tautological d E P) :=
  inferInstanceAs (TopologicalSpace P.toSubmodule)

/-- A vector of the plane `Q`, as a vector of the tautological bundle over `Q`. -/
def mk (Q : RealGrassmannian d E) (x : E) (hx : x ∈ Q.toSubmodule) : Tautological d E Q :=
  (⟨x, hx⟩ : Q.toSubmodule)

/-- The vector of the ambient space under a vector of the tautological bundle given by a vector
of the plane is that vector. -/
@[simp]
theorem val_mk (Q : RealGrassmannian d E) (x : E) (hx : x ∈ Q.toSubmodule) :
    (mk Q x hx).val = x :=
  rfl

/-- The projection onto the plane fixes the vectors of the tautological bundle over it. -/
theorem val_val {Q : RealGrassmannian d E} (v : Tautological d E Q) : Q.1 v.val = v.val := by
  rw [val_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr v.val_mem

/-- The projection of the tautological bundle to the Grassmannian is continuous. -/
theorem continuous_proj (F : Type) :
    Continuous (TotalSpace.proj : TotalSpace F (Tautological d E) → RealGrassmannian d E) :=
  continuous_fst.comp ((continuous_iff F (f := id)).1 continuous_id)

/-- The vector of the ambient space under a point of the total space of the tautological bundle
depends continuously on the point. -/
theorem continuous_val (F : Type) :
    Continuous fun p : TotalSpace F (Tautological d E) => p.snd.val :=
  continuous_snd.comp ((continuous_iff F (f := id)).1 continuous_id)

/-- The local trivialisation of the tautological bundle at a plane `P`, over the open set of the
planes `Q` for which the operator `P Q + (1 - P) (1 - Q)` is invertible: a vector of the plane of
`Q` goes to the coordinates of its orthogonal projection to the plane of `P`, and the inverse
sends coordinates `w` over `Q` to the image of the vector of `P` with coordinates `w` under the
inverse of the operator, which lies in the plane of `Q`. -/
noncomputable def trivialization (P : RealGrassmannian d E) :
    Trivialization (EuclideanSpace ℝ (Fin d))
      (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin d)) (Tautological d E) → _) where
  toFun p := (p.proj, P.coord p.snd.val)
  invFun q := ⟨q.1, mk q.1 (q.1.1 (Ring.inverse (transfer P q.1) (P.vec q.2))) (val_apply_mem _ _)⟩
  source := TotalSpace.proj ⁻¹' transferSet P
  target := transferSet P ×ˢ univ
  map_source' p hp := ⟨hp, trivial⟩
  map_target' q hq := hq.1
  left_inv' p hp := by
    refine Tautological.ext _ rfl ?_
    change p.proj.1 (Ring.inverse (transfer P p.proj) (P.vec (P.coord p.snd.val))) = p.snd.val
    have h1 : P.1 p.snd.val = transfer P p.proj p.snd.val := by
      have := congrArg (fun A : E →L[ℝ] E => A p.snd.val) (transfer_mul_val P p.proj)
      simp only [mul_apply_eq_comp, val_val] at this
      exact this.symm
    have h2 : Ring.inverse (transfer P p.proj) (transfer P p.proj p.snd.val) = p.snd.val := by
      have := congrArg (fun A : E →L[ℝ] E => A p.snd.val) (Ring.inverse_mul_cancel _ hp)
      simpa using this
    rw [vec_coord, h1, h2, val_val]
  right_inv' q hq := by
    obtain ⟨Q, w⟩ := q
    have hQ : Q ∈ transferSet P := hq.1
    refine Prod.ext rfl ?_
    change P.coord (Q.1 (Ring.inverse (transfer P Q) (P.vec w))) = w
    set u := P.vec w with hu
    set x := Ring.inverse (transfer P Q) u with hx
    have h1 : Q.1 x = x := by
      have := congrArg (fun A : E →L[ℝ] E => A u) (inverse_mul_val hQ)
      simp only [mul_apply_eq_comp] at this
      rw [hu, val_vec] at this
      exact this.symm
    have h2 : transfer P Q x = u := by
      have := congrArg (fun A : E →L[ℝ] E => A u) (Ring.mul_inverse_cancel _ hQ)
      simpa using this
    have h3 : P.1 x = u := by
      have := congrArg (fun A : E →L[ℝ] E => A x) (transfer_mul_val P Q)
      simp only [mul_apply_eq_comp, h1, h2] at this
      exact this.symm
    rw [h1, ← coord_val, h3, hu, coord_vec]
  open_source := (isOpen_transferSet P).preimage (continuous_proj _)
  open_target := (isOpen_transferSet P).prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_proj _).prodMk (P.coord.continuous.comp (continuous_val _))).continuousOn
  continuousOn_invFun := by
    rw [(IsInducing.mk rfl :
      IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (Tautological d E) =>
        (p.proj, p.snd.val)).continuousOn_iff]
    refine continuousOn_fst.prodMk ?_
    have hinv : ContinuousOn
        (fun q : RealGrassmannian d E × EuclideanSpace ℝ (Fin d) =>
          Ring.inverse (transfer P q.1)) (transferSet P ×ˢ univ) := by
      intro q hq
      obtain ⟨U, hU⟩ : IsUnit (transfer P q.1) := hq.1
      have h := NormedRing.inverse_continuousAt U
      rw [hU] at h
      have h2 : ContinuousAt
          (fun q : RealGrassmannian d E × EuclideanSpace ℝ (Fin d) => transfer P q.1) q :=
        (P.continuous_transfer.comp continuous_fst).continuousAt
      exact (ContinuousAt.comp
        (f := fun q : RealGrassmannian d E × EuclideanSpace ℝ (Fin d) => transfer P q.1)
        h h2).continuousWithinAt
    have hval : ContinuousOn
        (fun q : RealGrassmannian d E × EuclideanSpace ℝ (Fin d) => (q.1.1 : E →L[ℝ] E))
        (transferSet P ×ˢ univ) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn
    exact hval.clm_apply (hinv.clm_apply (P.vec.continuous.comp continuous_snd).continuousOn)
  baseSet := transferSet P
  open_baseSet := isOpen_transferSet P
  source_eq := rfl
  target_eq := rfl
  proj_toFun p _ := rfl

/-- The tautological bundle over the Grassmannian of `d`-planes is a fibre bundle with fibre
`ℝ^d`: the topology of a fibre is induced from the total space, and the trivialisations at the
planes cover the Grassmannian. -/
noncomputable instance fiberBundle :
    FiberBundle (EuclideanSpace ℝ (Fin d)) (Tautological d E) where
  totalSpaceMk_isInducing' Q := by
    have h : IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (Tautological d E) =>
        (p.proj, p.snd.val) := IsInducing.mk rfl
    rw [← h.of_comp_iff]
    exact (isInducing_prodMkRight Q).comp IsInducing.subtypeVal
  trivializationAtlas' := range trivialization
  trivializationAt' := trivialization
  mem_baseSet_trivializationAt' := mem_transferSet_self
  trivialization_mem_atlas' := mem_range_self

/-- The trivialisation at a plane is linear on the fibres. -/
instance trivialization_isLinear (P : RealGrassmannian d E) :
    (trivialization P).IsLinear ℝ where
  linear _ _ := ⟨fun _ _ => map_add P.coord _ _, fun _ _ => map_smul P.coord _ _⟩

/-- The tautological bundle over the Grassmannian of `d`-planes is a vector bundle of rank `d`:
the trivialisations are linear on the fibres, and the change between the trivialisations at `P`
and at `P'` over a plane `Q` is the linear map that sends coordinates `w` to the coordinates, for
`P'`, of the image of the vector of `P` with coordinates `w` under the inverse of the operator
`P Q + (1 - P) (1 - Q)`, which depends continuously on `Q`. -/
instance vectorBundle :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin d)) (Tautological d E) where
  trivialization_linear' e he := by
    obtain ⟨P, rfl⟩ := he.out
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨P, rfl⟩ := he.out
    obtain ⟨P', rfl⟩ := he'.out
    have hcont : ContinuousOn
        (fun Q : RealGrassmannian d E =>
          P'.coord ∘L (Q.1 ∘L (Ring.inverse (transfer P Q) ∘L P.vec)))
        ((trivialization P).baseSet ∩ (trivialization P').baseSet) := by
      have hinv : ContinuousOn (fun Q : RealGrassmannian d E => Ring.inverse (transfer P Q))
          ((trivialization P).baseSet ∩ (trivialization P').baseSet) := by
        intro Q hQ
        obtain ⟨U, hU⟩ : IsUnit (transfer P Q) := hQ.1
        have h := NormedRing.inverse_continuousAt U
        rw [hU] at h
        exact (ContinuousAt.comp (f := fun Q : RealGrassmannian d E => transfer P Q) h
          P.continuous_transfer.continuousAt).continuousWithinAt
      exact continuousOn_const.clm_comp
        (continuous_subtype_val.continuousOn.clm_comp (hinv.clm_comp continuousOn_const))
    refine hcont.congr fun Q hQ => ContinuousLinearMap.ext fun w => ?_
    exact Trivialization.coordChangeL_apply' _ _ hQ w

end Tautological

end RealGrassmannian
