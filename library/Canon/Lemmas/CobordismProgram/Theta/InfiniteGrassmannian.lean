import Canon.Topology.InfiniteGrassmannian
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# Continuity and coordinates on `BO(d) = G_d(ℝ^∞)`

A tangential structure is a map to the infinite Grassmannian, and a structure on a manifold is
given fibre by fibre by vectors of `ℝ^∞`, recorded by their coordinates.  This file provides what
is needed to pass between the two: a map out of an open set of `BO(d)` is continuous when it is
continuous on orthonormal frames, it is a Hausdorff space whose compact sets lie over one `ℝ^q`,
and near every plane the tautological bundle has continuous linear coordinates.

## Main results

* `CobordismProgram.Theta.continuousOn_of_frames`: continuity on an open set of `BO(d)`.
* `CobordismProgram.Theta.t2Space`, `exists_le_finiteCoordinates`: separation, and compact sets
  of planes lie over one `ℝ^q`.
* `CobordismProgram.Theta.isOpen_chartSet`, `continuousOn_chartLift`: the chart of the
  tautological bundle around the plane of an orthonormal frame.
-/

open TopCat Set Topology

noncomputable section

namespace CobordismProgram.Theta

variable {d : ℕ}

/-- The plane spanned by an orthonormal frame of `ℝ^q`, as a point of `BO(d)`. -/
abbrev plane (d q : ℕ) (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    infiniteGrassmannian d :=
  infiniteGrassmannianSpan v

/-- A set of planes is open when the orthonormal frames spanning its members form open sets. -/
theorem isOpen_iff (U : Set (infiniteGrassmannian d)) :
    IsOpen U ↔ ∀ q, IsOpen (plane d q ⁻¹' U) :=
  isOpen_iSup_iff (t := fun q => TopologicalSpace.coinduced
    (infiniteGrassmannianSpan (n := d) (q := q)) instTopologicalSpaceSubtype)

/-- The span of an orthonormal frame depends continuously on it. -/
theorem continuous_plane (q : ℕ) : Continuous (plane d q) :=
  continuous_def.2 fun U hU => (isOpen_iff U).1 hU q

/-- A map out of `BO(d)` is continuous when it is so on the frames of every `ℝ^q`. -/
theorem continuous_iff_frames {Y : Type*} [TopologicalSpace Y] (f : infiniteGrassmannian d → Y) :
    Continuous f ↔ ∀ q, Continuous fun v => f (plane d q v) :=
  ⟨fun hf q => hf.comp (continuous_plane q), fun h => continuous_def.2 fun U hU =>
    (isOpen_iff _).2 fun q => (h q).isOpen_preimage U hU⟩

/-- The points of `BO(d)` are finite dimensional. -/
theorem finiteDimensional (W : infiniteGrassmannian d) : FiniteDimensional ℝ W.1 :=
  have : Module.Free ℝ W.1 := Module.Free.of_divisionRing ℝ W.1
  Module.finite_of_rank_eq_nat W.2

/-- The points of `BO(d)` have dimension `d`. -/
theorem finrank_eq (W : infiniteGrassmannian d) : Module.finrank ℝ W.1 = d :=
  Module.finrank_eq_of_rank_eq W.2

/-- A subspace of dimension `d` of `ℝ^∞` is spanned by an orthonormal frame of some `ℝ^q`. -/
theorem exists_orthonormal_span_eq (W : Submodule ℝ (ℕ →₀ ℝ)) [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ W = d) :
    ∃ (q : ℕ) (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}),
      Submodule.span ℝ (range fun i => finiteCoordinates q (v.1 i)) = W := by
  classical
  obtain ⟨c⟩ : Nonempty (Module.Basis (Fin d) ℝ W) := by
    have : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
    exact ⟨(Module.finBasis ℝ W).reindex (finCongr h)⟩
  obtain ⟨q, hq⟩ : ∃ q, ∀ i m, q ≤ m → (c i : ℕ →₀ ℝ) m = 0 := by
    refine ⟨((Finset.univ.biUnion fun i => (c i : ℕ →₀ ℝ).support).sup id) + 1,
      fun i m hm => ?_⟩
    by_contra h
    have h1 : m ≤ (Finset.univ.biUnion fun i => (c i : ℕ →₀ ℝ).support).sup id :=
      Finset.le_sup (f := id)
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
    omega
  let f : Fin d → EuclideanSpace ℝ (Fin q) := fun i =>
    WithLp.toLp 2 fun m : Fin q => (c i : ℕ →₀ ℝ) m
  have hf : ∀ i, finiteCoordinates q (f i) = c i := fun i => Finsupp.ext fun m => by
    rw [finiteCoordinates_apply]
    split
    · rfl
    · next h => exact (hq i m (not_lt.1 h)).symm
  have hli : LinearIndependent ℝ f := LinearIndependent.of_comp (finiteCoordinates q) (by
    rw [show finiteCoordinates q ∘ f = fun i => (c i : ℕ →₀ ℝ) from funext hf,
      Fintype.linearIndependent_iff]
    intro a ha
    have h0 : ∑ i, a i • c i = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using ha
    intro j
    have h1 := congrArg (fun w => c.repr w j) h0
    simpa [Finsupp.single_apply] using h1)
  refine ⟨q, ⟨InnerProductSpace.gramSchmidtNormed ℝ f,
    InnerProductSpace.gramSchmidtNormed_orthonormal hli⟩, ?_⟩
  change Submodule.span ℝ
    (range (finiteCoordinates q ∘ InnerProductSpace.gramSchmidtNormed ℝ f)) = W
  rw [range_comp, ← Submodule.map_span,
    InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
    Submodule.map_span, ← range_comp,
    show finiteCoordinates q ∘ f = fun i => (c i : ℕ →₀ ℝ) from funext hf]
  have := congrArg (Submodule.map W.subtype) c.span_eq
  rwa [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype] at this

/-- Every point of `BO(d)` is spanned by an orthonormal frame of some `ℝ^q`. -/
theorem exists_plane_eq (W : infiniteGrassmannian d) :
    ∃ (q : ℕ) (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}),
      plane d q v = W :=
  have := finiteDimensional W
  let ⟨q, v, h⟩ := exists_orthonormal_span_eq W.1 (finrank_eq W)
  ⟨q, v, Subtype.ext h⟩

/-- A function on an open set of `BO(d)` is continuous when its composites with the spans of the
orthonormal frames of every `ℝ^q` are continuous. -/
theorem continuousOn_of_frames {Y : Type*} [TopologicalSpace Y]
    {U : Set (infiniteGrassmannian d)} (hU : IsOpen U) {f : infiniteGrassmannian d → Y}
    (hf : ∀ q, ContinuousOn (fun v => f (plane d q v)) (plane d q ⁻¹' U)) :
    ContinuousOn f U :=
  (continuousOn_open_iff hU).2 fun V hV =>
    (isOpen_iff _).2 fun q =>
      (continuousOn_open_iff (hU.preimage (continuous_plane q))).1 (hf q) V hV

/-- The plane of `ℝ^∞` spanned by `d` linearly independent vectors of `ℝ^q`. -/
def frameSpan {q : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin q)) (hv : LinearIndependent ℝ v) :
    infiniteGrassmannian d :=
  ⟨Submodule.span ℝ (range fun i => finiteCoordinates q (v i)),
    have h := hv.map' (finiteCoordinates q)
      (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q))
    (rank_span h).trans ((Cardinal.mk_range_eq _ h.injective).trans (Cardinal.mk_fin d))⟩

/-- An orthonormal frame spans the same plane, read as a linearly independent frame. -/
theorem plane_eq_frameSpan {q : ℕ}
    (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    plane d q v = frameSpan v.1 v.2.linearIndependent :=
  rfl

/-- The pairing of two finitely supported sequences. -/
def dot (w u : ℕ →₀ ℝ) : ℝ :=
  w.sum fun m x => x * u m

/-- The pairing with a vector of `ℝ^q` is a sum over its coordinates. -/
theorem dot_finiteCoordinates (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) (u : ℕ →₀ ℝ) :
    dot (finiteCoordinates q x) u = ∑ m : Fin q, x m * u m := by
  rw [dot, Finsupp.sum_of_support_subset _ (s := Finset.range q)
    (fun m hm => ?_) _ (fun m _ => zero_mul _), Finset.sum_range]
  · exact Finset.sum_congr rfl fun m _ => by
      rw [finiteCoordinates_apply, dif_pos m.2, Fin.eta]
  · by_contra h
    rw [Finsupp.mem_support_iff, finiteCoordinates_apply,
      dif_neg (Finset.mem_range.not.1 h)] at hm
    exact hm rfl

/-- The vectors of a plane that pair with every vector of the plane as a coordinate does are
unique. -/
theorem eq_of_dot_eq {W : Submodule ℝ (ℕ →₀ ℝ)} {p p' : ℕ →₀ ℝ} (hp : p ∈ W) (hp' : p' ∈ W)
    (h : ∀ w ∈ W, dot p w = dot p' w) : p = p' := by
  have hsub : ∀ u, dot (p - p') u = dot p u - dot p' u := fun u =>
    Finsupp.sum_sub_index fun a b₁ b₂ => sub_mul b₁ b₂ (u a)
  have h0 : dot (p - p') (p - p') = 0 := by
    rw [hsub, h _ (W.sub_mem hp hp'), sub_self]
  refine sub_eq_zero.1 (Finsupp.ext fun m => ?_)
  by_contra hm
  have hpos : 0 < dot (p - p') (p - p') :=
    Finset.sum_pos' (fun n _ => mul_self_nonneg _)
      ⟨m, Finsupp.mem_support_iff.2 hm, mul_self_pos.2 hm⟩
  linarith

/-- The `m`-th column of the orthogonal projection onto the span of an orthonormal frame. -/
def frameColumn {q : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin q)) (m : ℕ) : ℕ →₀ ℝ :=
  ∑ j, (finiteCoordinates q (v j) m) • finiteCoordinates q (v j)

/-- The column lies in the span of the frame and pairs with every vector of the span as the
coordinate does. -/
theorem frameColumn_spec {q : ℕ}
    (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) (m : ℕ) :
    frameColumn v.1 m ∈ (plane d q v).1 ∧
      ∀ w ∈ (plane d q v).1, dot (frameColumn v.1 m) w = w m := by
  refine ⟨Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)), fun w hw => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  have horth : ∀ i j, ∑ n : Fin q, v.1 i n * v.1 j n = if i = j then 1 else 0 := fun i j => by
    rw [← orthonormal_iff_ite.1 v.2 i j, PiLp.inner_apply]
    simp [mul_comm]
  have hcol : frameColumn v.1 m =
      finiteCoordinates q (∑ j, finiteCoordinates q (v.1 j) m • v.1 j) := by
    simp [frameColumn, map_sum, map_smul]
  rw [hcol, dot_finiteCoordinates, Finsupp.finsetSum_apply]
  calc ∑ n : Fin q, (∑ j, finiteCoordinates q (v.1 j) m • v.1 j) n *
        (∑ i, a i • finiteCoordinates q (v.1 i)) (n : ℕ)
      = ∑ n : Fin q, ∑ j, ∑ i,
          finiteCoordinates q (v.1 j) m * a i * (v.1 j n * v.1 i n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show (∑ j, finiteCoordinates q (v.1 j) m • v.1 j) n =
            ∑ j, finiteCoordinates q (v.1 j) m * v.1 j n by simp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.finsetSum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hn : finiteCoordinates q (v.1 i) (n : ℕ) = v.1 i n := by
          rw [finiteCoordinates_apply, dif_pos n.2, Fin.eta]
        rw [Finsupp.smul_apply, smul_eq_mul, hn]
        ring
    _ = ∑ j, ∑ i, finiteCoordinates q (v.1 j) m * a i * (if j = i then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, horth]
    _ = ∑ i, (a i • finiteCoordinates q (v.1 i)) m := by
        simp [mul_comm]

/-- The `m`-th column of the orthogonal projection of `ℝ^∞` onto a plane. -/
def projColumn (W : infiniteGrassmannian d) (m : ℕ) : ℕ →₀ ℝ :=
  frameColumn
    (exists_plane_eq W).choose_spec.choose.1 m

/-- The column of the projection lies in the plane and represents the coordinate. -/
theorem projColumn_spec (W : infiniteGrassmannian d) (m : ℕ) :
    projColumn W m ∈ W.1 ∧ ∀ w ∈ W.1, dot (projColumn W m) w = w m := by
  have h := (exists_plane_eq W).choose_spec
  have h' := frameColumn_spec h.choose m
  exact (congrArg (fun U : infiniteGrassmannian d =>
    frameColumn h.choose.1 m ∈ U.1 ∧ ∀ w ∈ U.1, dot (frameColumn h.choose.1 m) w = w m)
      h.choose_spec).mp h'

/-- The columns of the projection onto the plane of a frame. -/
theorem projColumn_plane {q : ℕ}
    (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) (m : ℕ) :
    projColumn (plane d q v) m = frameColumn v.1 m :=
  eq_of_dot_eq (projColumn_spec _ m).1 (frameColumn_spec v m).1 fun w hw =>
    ((projColumn_spec _ m).2 w hw).trans ((frameColumn_spec v m).2 w hw).symm

/-- The entries of the orthogonal projection onto a plane depend continuously on the plane. -/
theorem continuous_projColumn (m n : ℕ) :
    Continuous fun W : infiniteGrassmannian d => projColumn W m n :=
  (continuous_iff_frames _).2 fun q => by
    simp only [projColumn_plane, frameColumn, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      finiteCoordinates_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_ <;>
    · split
      · exact (PiLp.continuous_apply 2 _ _).comp
          ((continuous_apply j).comp continuous_subtype_val)
      · exact continuous_const

/-- A plane is spanned by the columns of the projection onto it. -/
theorem span_projColumn (W : infiniteGrassmannian d) :
    Submodule.span ℝ (range (projColumn W)) = W.1 := by
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun m =>
    (projColumn_spec W m).1)) fun w hw => ?_
  have hmem : (w.sum fun m x => x • projColumn W m) ∈ Submodule.span ℝ (range (projColumn W)) :=
    Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self m))
  convert hmem using 1
  refine eq_of_dot_eq hw (Submodule.sum_mem _ fun m _ =>
    W.1.smul_mem _ (projColumn_spec W m).1) fun u hu => ?_
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ ℝ),
      dot (∑ i ∈ s, g i) u = ∑ i ∈ s, dot (g i) u := fun s g => by
    unfold dot
    exact (Finsupp.sum_finsetSum_index (h := fun a x => x * u a) (fun a => zero_mul _)
      fun a b₁ b₂ => add_mul b₁ b₂ _).symm
  rw [Finsupp.sum, hlin]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsmul : dot (w m • projColumn W m) u = w m * dot (projColumn W m) u := by
    simp only [dot]
    rw [Finsupp.sum_smul_index (fun a => zero_mul _), Finsupp.mul_sum]
    simp [mul_assoc]
  rw [hsmul, (projColumn_spec W m).2 u hu]

/-- The infinite Grassmannian is a Hausdorff space. -/
theorem t2Space : T2Space (infiniteGrassmannian d) :=
  T2Space.of_injective_continuous
    (f := fun (W : infiniteGrassmannian d) (m n : ℕ) => projColumn W m n)
    (fun W W' h => Subtype.ext (by
      rw [← span_projColumn W, ← span_projColumn W']
      exact congrArg (fun f => Submodule.span ℝ (range f))
        (funext fun m => Finsupp.ext fun n => congrFun (congrFun h m) n)))
    (continuous_pi fun m => continuous_pi fun n => continuous_projColumn m n)

/-- A compact set of planes lies over one `ℝ^q`. -/
theorem exists_le_finiteCoordinates {K : Set (infiniteGrassmannian d)} (hK : IsCompact K) :
    ∃ q, ∀ W ∈ K, W.1 ≤ LinearMap.range (finiteCoordinates q) := by
  by_contra! h
  choose w hwK hw using h
  have := t2Space (d := d)
  have hmono : ∀ {a b : ℕ}, a ≤ b →
      LinearMap.range (finiteCoordinates a) ≤ LinearMap.range (finiteCoordinates b) := by
    rintro a b hab _ ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 fun m : Fin b => finiteCoordinates a x m, Finsupp.ext fun m => ?_⟩
    rw [finiteCoordinates_apply]
    split
    · rfl
    · next h => rw [finiteCoordinates_apply, dif_neg (by omega)]
  have hclosed : ∀ S ⊆ range w, IsClosed S := fun S hS => by
    refine isOpen_compl_iff.1 ((isOpen_iff _).2 fun q => ?_)
    have hfin : (S ∩ w '' {j | j < q}).Finite := ((finite_lt_nat q).image w).inter_of_right S
    have heq : plane d q ⁻¹' Sᶜ = (plane d q ⁻¹' (S ∩ w '' {j | j < q}))ᶜ := by
      ext v
      refine not_congr ⟨fun hv => ⟨hv, ?_⟩, fun hv => hv.1⟩
      obtain ⟨j, hj⟩ := hS hv
      refine ⟨j, show j < q from lt_of_not_ge fun hqj => hw j ?_, hj⟩
      rw [hj]
      exact Submodule.span_le.2 (range_subset_iff.2 fun i => hmono hqj
          (LinearMap.mem_range_self _ _))
    rw [heq]
    exact (hfin.isClosed.preimage (continuous_plane q)).isOpen_compl
  have hfin : (range w).Finite := by
    have hcpt : IsCompact (range w) :=
      hK.of_isClosed_subset (hclosed _ subset_rfl) (range_subset_iff.2 hwK)
    have : DiscreteTopology (range w) := discreteTopology_iff_forall_isClosed.2 fun S =>
      isClosed_induced_iff.2
        ⟨Subtype.val '' S, hclosed _ (by rintro _ ⟨x, -, rfl⟩; exact x.2),
          preimage_image_eq S Subtype.val_injective⟩
    exact hcpt.finite ⟨this⟩
  choose level v hlevel using fun W : infiniteGrassmannian d => exists_plane_eq W
  obtain ⟨B, hB⟩ := (hfin.image level).bddAbove
  refine hw B ?_
  rw [← hlevel (w B)]
  exact Submodule.span_le.2 (range_subset_iff.2 fun i =>
    hmono (hB ⟨_, mem_range_self B, rfl⟩) (LinearMap.mem_range_self _ _))

/-! ### The charts of the tautological bundle -/

variable {q₀ : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q₀))

/-- The linear map that pairs a sequence with the vectors of a frame of `ℝ^q₀`. -/
def pairing : (ℕ → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ m : Fin q₀, b i m • ContinuousLinearMap.proj (m : ℕ)

/-- The pairing with a frame, evaluated. -/
theorem pairing_apply (w : ℕ → ℝ) (i : Fin d) : pairing b w i = ∑ m : Fin q₀, b i m * w m := by
  simp [pairing]

/-- The pairing on finitely supported sequences. -/
def pairingFinsupp : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun w := pairing b w
  map_add' v w := by rw [Finsupp.coe_add, map_add]
  map_smul' c w := by rw [Finsupp.coe_smul, map_smul, RingHom.id_apply]

/-- The pairing on finitely supported vectors. -/
theorem pairingFinsupp_apply (w : ℕ →₀ ℝ) : pairingFinsupp b w = pairing b w :=
  rfl

/-- The planes that project isomorphically onto the span of the frame `b`. -/
def chartSet : Set (infiniteGrassmannian d) :=
  {W | Function.Bijective ((pairingFinsupp b).domRestrict W.1)}

/-- The matrix of the pairing of `b` with an orthonormal frame of `ℝ^q`. -/
def pairingMatrix {q : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin q)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => pairing b (finiteCoordinates q (v j)) i

/-- The matrix of pairings is continuous. -/
theorem continuous_pairingMatrix (q : ℕ) :
    Continuous (pairingMatrix b : (Fin d → EuclideanSpace ℝ (Fin q)) → _) := by
  refine continuous_matrix fun i j => ?_
  simp only [pairingMatrix, Matrix.of_apply, pairing_apply, finiteCoordinates_apply]
  refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
  split
  · exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply j)
  · exact continuous_const

/-- On the span of a frame, the pairing is multiplication by the pairing matrix. -/
theorem pairingFinsupp_sum {q : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin q)) (a : Fin d → ℝ) :
    pairingFinsupp b (∑ j, a j • finiteCoordinates q (v j)) = (pairingMatrix b v).mulVec a := by
  ext i
  simp [pairingMatrix, Matrix.mulVec, dotProduct, pairingFinsupp_apply, map_sum, map_smul,
    mul_comm]

/-- The vectors of the span of a frame are the combinations of the frame. -/
theorem mem_frameSpan_iff {q : ℕ} {v : Fin d → EuclideanSpace ℝ (Fin q)}
    {hv : LinearIndependent ℝ v} {w : ℕ →₀ ℝ} :
    w ∈ (frameSpan v hv).1 ↔ ∃ a : Fin d → ℝ, ∑ j, a j • finiteCoordinates q (v j) = w :=
  Submodule.mem_span_range_iff_exists_fun ℝ

/-- A span of a frame lies in the chart when the pairings are invertible. -/
theorem frameSpan_mem_chartSet_iff {q : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin q))
    (hv : LinearIndependent ℝ v) :
    frameSpan v hv ∈ chartSet b ↔ (pairingMatrix b v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro h c
    obtain ⟨⟨w, hw⟩, hwc⟩ := h.2 c
    obtain ⟨a, rfl⟩ := mem_frameSpan_iff.1 hw
    exact ⟨a, (pairingFinsupp_sum b v a).symm.trans hwc⟩
  · intro h
    have hsurj : Function.Surjective ((pairingFinsupp b).domRestrict (frameSpan v hv).1) := by
      intro c
      obtain ⟨a, ha⟩ := h c
      exact ⟨⟨_, mem_frameSpan_iff.2 ⟨a, rfl⟩⟩, (pairingFinsupp_sum b v a).trans ha⟩
    have := finiteDimensional (frameSpan v hv)
    have hrank : Module.finrank ℝ (frameSpan v hv).1 = Module.finrank ℝ (Fin d → ℝ) := by
      rw [finrank_eq, Module.finrank_pi ℝ, Fintype.card_fin]
    have key : Function.Injective ((pairingFinsupp b).domRestrict (frameSpan v hv).1) := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
        (V := ↥(frameSpan v hv).1) (V₂ := Fin d → ℝ) ?_).2 hsurj
      exact hrank
    exact ⟨key, hsurj⟩

/-- The chart domains are open. -/
theorem isOpen_chartSet : IsOpen (chartSet b) :=
  (isOpen_iff _).2 fun q => by
    have : plane d q ⁻¹' chartSet b =
        (fun v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} =>
          (pairingMatrix b v.1).det) ⁻¹' {0}ᶜ :=
      Set.ext fun v => frameSpan_mem_chartSet_iff b v.1 v.2.linearIndependent
    rw [this]
    exact isOpen_compl_singleton.preimage
      (((continuous_pairingMatrix b q).comp continuous_subtype_val).matrix_det)

/-- The vector of the plane `W` of the chart domain with given coordinates. -/
def chartLiftLinear (W : infiniteGrassmannian d) (hW : W ∈ chartSet b) :
    (Fin d → ℝ) ≃ₗ[ℝ] W.1 :=
  (LinearEquiv.ofBijective _ hW).symm

open scoped Classical in
/-- The coordinates in `ℝ^∞` of the vector of the plane `W` whose coordinates in the chart are
`c`, extended by zero outside the chart domain. -/
def chartLift (W : infiniteGrassmannian d) (c : Fin d → ℝ) : ℕ → ℝ :=
  if hW : W ∈ chartSet b then ⇑(chartLiftLinear b W hW c : ℕ →₀ ℝ) else 0

/-- The lift in a chart has the given pairings. -/
theorem pairing_chartLift {W : infiniteGrassmannian d} (hW : W ∈ chartSet b) (c : Fin d → ℝ) :
    pairing b (chartLift b W c) = c := by
  rw [chartLift, dif_pos hW]
  exact (LinearEquiv.ofBijective _ hW).apply_symm_apply c

/-- The lift inverts the pairing on the plane. -/
theorem chartLift_pairing {W : infiniteGrassmannian d} (hW : W ∈ chartSet b) {w : ℕ →₀ ℝ}
    (hw : w ∈ W.1) : chartLift b W (pairing b w) = w := by
  rw [chartLift, dif_pos hW]
  exact congrArg (fun u : W.1 => ⇑(u : ℕ →₀ ℝ))
    ((LinearEquiv.ofBijective _ hW).symm_apply_apply ⟨w, hw⟩)

/-- The lift is linear in the pairings. -/
theorem chartLift_eq_sum (W : infiniteGrassmannian d) (c : Fin d → ℝ) :
    chartLift b W c = ∑ i, c i • chartLift b W (Pi.single i 1) := by
  by_cases hW : W ∈ chartSet b
  · simp only [chartLift, dif_pos hW]
    have hc : c = ∑ i, c i • (Pi.single i 1 : Fin d → ℝ) := by
      simpa using (Pi.basisFun ℝ (Fin d)).sum_repr c |>.symm
    conv_lhs => rw [hc]
    rw [map_sum]
    ext m
    simp [map_smul]
  · simp [chartLift, dif_neg hW]

/-- On orthonormal frames the chart is inverted by the inverse of the pairing matrix. -/
theorem chartLift_frameSpan {q : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin q))
    (hv : LinearIndependent ℝ v) (h : (pairingMatrix b v).det ≠ 0) (c : Fin d → ℝ) :
    chartLift b (frameSpan v hv) c =
      ⇑(∑ j, ((pairingMatrix b v)⁻¹.mulVec c) j • finiteCoordinates q (v j)) := by
  have hW := (frameSpan_mem_chartSet_iff b v hv).2 h
  have hmem : ∑ j, ((pairingMatrix b v)⁻¹.mulVec c) j • finiteCoordinates q (v j) ∈
      (frameSpan v hv).1 := mem_frameSpan_iff.2 ⟨_, rfl⟩
  conv_lhs => rw [← Matrix.one_mulVec c, ← Matrix.mul_nonsing_inv _ (Ne.isUnit h),
    ← Matrix.mulVec_mulVec, ← pairingFinsupp_sum, pairingFinsupp_apply]
  exact chartLift_pairing b hW hmem

/-- The inverse of the chart is continuous in the plane and the coordinates together. -/
theorem continuousOn_chartLift :
    ContinuousOn (fun p : infiniteGrassmannian d × (Fin d → ℝ) => chartLift b p.1 p.2)
      (chartSet b ×ˢ univ) := by
  have hbasis : ∀ i, ContinuousOn (fun W => chartLift b W (Pi.single i 1)) (chartSet b) :=
    fun i => continuousOn_of_frames (isOpen_chartSet b) fun q => by
      refine continuousOn_pi.2 fun m => ?_
      have key : EqOn
          (fun v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} =>
            chartLift b (plane d q v) (Pi.single i 1) m)
          (fun v => ∑ j, ((pairingMatrix b v.1)⁻¹.mulVec (Pi.single i 1)) j *
            if h : m < q then v.1 j ⟨m, h⟩ else 0)
          (plane d q ⁻¹' chartSet b) := by
        intro v hv
        have hdet := (frameSpan_mem_chartSet_iff b v.1 v.2.linearIndependent).1 hv
        dsimp only
        rw [plane_eq_frameSpan, chartLift_frameSpan b v.1 _ hdet]
        simp [finiteCoordinates_apply]
      refine ContinuousOn.congr ?_ key
      intro v hv
      have hdet := (frameSpan_mem_chartSet_iff b v.1 v.2.linearIndependent).1 hv
      refine ContinuousAt.continuousWithinAt ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      have hM : ContinuousAt (fun v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} =>
          (pairingMatrix b v.1)⁻¹) v :=
        (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _ hdet))).comp
          (f := fun w : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} =>
            pairingMatrix b w.1)
          ((continuous_pairingMatrix b q).comp continuous_subtype_val).continuousAt
      have h1 : ContinuousAt (fun v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} =>
          ((pairingMatrix b v.1)⁻¹.mulVec (Pi.single i 1)) j) v :=
        (((continuous_apply j).comp
          (continuous_id.matrix_mulVec continuous_const)).continuousAt).comp hM
      refine h1.mul ?_
      split
      · exact ((PiLp.continuous_apply 2 _ _).comp
          ((continuous_apply j).comp continuous_subtype_val)).continuousAt
      · exact continuousAt_const
  have heq : (fun p : infiniteGrassmannian d × (Fin d → ℝ) => chartLift b p.1 p.2) =
      fun p => ∑ i, p.2 i • chartLift b p.1 (Pi.single i 1) :=
    funext fun p => chartLift_eq_sum b p.1 p.2
  rw [heq]
  exact continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).continuousOn.smul
      ((hbasis i).comp continuous_fst.continuousOn fun p hp => hp.1)

/-- Every plane lies in the chart domain of an orthonormal frame. -/
theorem exists_mem_chartSet (W : infiniteGrassmannian d) :
    ∃ (q : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin q)), W ∈ chartSet b := by
  obtain ⟨q, v, hv⟩ := exists_plane_eq W
  refine ⟨q, v.1, ?_⟩
  rw [← hv]
  refine (frameSpan_mem_chartSet_iff v.1 v.1 v.2.linearIndependent).2 ?_
  have : pairingMatrix v.1 v.1 = 1 := by
    ext i j
    simp only [pairingMatrix, Matrix.of_apply, pairing_apply, finiteCoordinates_apply, Fin.is_lt,
      dite_true, Fin.eta]
    rw [Matrix.one_apply, ← orthonormal_iff_ite.1 v.2 i j, PiLp.inner_apply]
    simp [mul_comm]
  rw [this]
  simp

end CobordismProgram.Theta
