import Canon.CobordismProgram.TangentialFibre
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.VectorBundle.Basic

/-!
# The bundle of a tangential structure

A tangential structure of rank `d` is a map `θ : X → BO(d)`, into the infinite Grassmannian of
`d`-planes of `ℝ^∞`; its bundle is the pullback `θ^*γ_d` of the tautological bundle, whose fibre
at `x` is the plane `θ x`. A `θ`-structure on a vector bundle is a map of bundles into `θ^*γ_d`.

## Main definitions

* the inner product of `ℝ^∞` on the fibres `CobordismProgram.TangentialFibre θ x = θ x`.
* the structures of a fibre bundle and of a vector bundle on `θ^*γ_d`, whose total space is the
  subspace of the pairs `(x, v)` with `v ∈ θ x` of `X × ℝ^∞`.
-/

open Bundle Topology Set

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

namespace TangentialFibre

variable {θ}

/-- The dot product of `ℝ^∞` on a fibre. -/
@[implicit_reducible]
noncomputable def innerCore (x : X) : InnerProductSpace.Core ℝ (TangentialFibre θ x) where
  inner v w := (vec v).sum fun m a => a * vec w m
  conj_inner_symm v w := by
    simp only [starRingEnd_apply, star_trivial]
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun m _ => zero_mul _,
      Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun m _ => zero_mul _]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  re_inner_nonneg v := Finset.sum_nonneg fun m _ => mul_self_nonneg _
  add_left u v w := by
    rw [vec_add]
    exact Finsupp.sum_add_index' (fun m => zero_mul _) fun m a b => add_mul a b _
  smul_left v w r := by
    simp only [starRingEnd_apply, star_trivial, vec_smul]
    rw [Finsupp.sum_smul_index fun m => zero_mul _, Finsupp.mul_sum]
    simp only [mul_assoc]
  definite v h := by
    refine vec_injective (Finsupp.ext fun m => ?_)
    by_contra hm
    have hpos : 0 < (vec v).sum fun m a => a * vec v m :=
      Finset.sum_pos' (fun n _ => mul_self_nonneg _)
        ⟨m, Finsupp.mem_support_iff.2 hm, mul_self_pos.2 hm⟩
    exact hpos.ne' h

noncomputable instance (x : X) : NormedAddCommGroup (TangentialFibre θ x) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (innerCore x)

noncomputable instance (x : X) : InnerProductSpace ℝ (TangentialFibre θ x) :=
  InnerProductSpace.ofCore (innerCore x).toCore

instance (x : X) : FiniteDimensional ℝ (TangentialFibre θ x) :=
  Module.finite_of_rank_eq_nat (θ x).2

/-- The point of `X × ℝ^∞` of a point of the total space. -/
def incl (p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) : X × (ℕ → ℝ) :=
  (p.proj, vec p.snd)

noncomputable instance totalSpaceTopology :
    TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) :=
  TopologicalSpace.induced incl inferInstance

/-- The coordinates of the vectors of a fibre, as a linear map. -/
def coords (x : X) : TangentialFibre θ x →ₗ[ℝ] ℕ → ℝ where
  toFun v := vec v
  map_add' v w := by rw [vec_add, Finsupp.coe_add]
  map_smul' c v := by rw [vec_smul, Finsupp.coe_smul, RingHom.id_apply]

theorem isInducing_totalSpaceMk (x : X) :
    IsInducing (TotalSpace.mk x :
      TangentialFibre θ x → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) := by
  have h : IsClosedEmbedding (coords x : TangentialFibre θ x → ℕ → ℝ) :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 fun _ _ h => vec_injective (DFunLike.coe_injective h))
  rw [(IsInducing.induced incl).of_comp_iff.symm]
  exact (isEmbedding_prodMkRight x).isInducing.comp h.isInducing

variable (θ) {q : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q))

open Classical in
/-- The point of the fibre at `x` with given coordinates in the chart of a frame. -/
noncomputable def ofCoords (x : X) (c : EuclideanSpace ℝ (Fin d)) : TangentialFibre θ x :=
  if h : θ x ∈ Theta.chartSet b then Theta.chartLiftLinear b (θ x) h (WithLp.ofLp c) else 0

theorem coe_vec_ofCoords (x : X) (c : EuclideanSpace ℝ (Fin d)) :
    ⇑(vec (ofCoords θ b x c)) = Theta.chartLift b (θ x) (WithLp.ofLp c) := by
  by_cases h : θ x ∈ Theta.chartSet b
  · have e : ofCoords θ b x c = Theta.chartLiftLinear b (θ x) h (WithLp.ofLp c) := dif_pos h
    rw [e, Theta.chartLift]
    symm
    exact dif_pos (c := θ x ∈ Theta.chartSet b) h
  · have e : ofCoords θ b x c = 0 := dif_neg h
    rw [e, Theta.chartLift]
    symm
    exact (dif_neg (c := θ x ∈ Theta.chartSet b) h).trans rfl

theorem continuous_vec :
    Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) =>
      (⇑(vec p.snd) : ℕ → ℝ) :=
  continuous_snd.comp (continuous_induced_dom (f := incl))

theorem continuous_chartCoords :
    Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) =>
      WithLp.toLp 2 (Theta.pairing b (vec p.snd)) := by
  have h : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) =>
      Theta.pairing b (vec p.snd) := (Theta.pairing b).continuous.comp (continuous_vec θ)
  exact (PiLp.continuous_toLp 2 _).comp h

theorem continuousOn_chartLift_comp :
    ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin d) =>
      Theta.chartLift b (θ p.1) p.2.ofLp) ((θ ⁻¹' Theta.chartSet b) ×ˢ univ) := by
  have hc : Continuous fun p : X × EuclideanSpace ℝ (Fin d) => (θ p.1, (p.2.ofLp : Fin d → ℝ)) :=
    (θ.continuous.comp continuous_fst).prodMk
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hm : MapsTo (fun p : X × EuclideanSpace ℝ (Fin d) => (θ p.1, (p.2.ofLp : Fin d → ℝ)))
      ((θ ⁻¹' Theta.chartSet b) ×ˢ univ) (Theta.chartSet b ×ˢ univ) :=
    fun p hp => Set.mk_mem_prod hp.1 (mem_univ p.2.ofLp)
  have h := (Theta.continuousOn_chartLift b).comp hc.continuousOn hm
  exact h

theorem continuousOn_ofCoords :
    ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin d) =>
      (⟨p.1, ofCoords θ b p.1 p.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)))
      ((θ ⁻¹' Theta.chartSet b) ×ˢ univ) := by
  have h := continuousOn_chartLift_comp θ b
  refine ((IsInducing.induced incl).continuousOn_iff).2
    ((continuousOn_fst.prodMk h).congr fun p _ => ?_)
  exact Prod.ext rfl (coe_vec_ofCoords θ b p.1 p.2)

/-- The trivialisation of `θ^*γ_d` over the points whose planes project isomorphically onto the
span of a frame. -/
noncomputable def triv :
    Trivialization (EuclideanSpace ℝ (Fin d))
      (π (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) where
  toFun p := (p.proj, WithLp.toLp 2 (Theta.pairing b (vec p.snd)))
  invFun p := ⟨p.1, ofCoords θ b p.1 p.2⟩
  source := π _ _ ⁻¹' (θ ⁻¹' Theta.chartSet b)
  target := (θ ⁻¹' Theta.chartSet b) ×ˢ univ
  map_source' p hp := ⟨hp, mem_univ _⟩
  map_target' p hp := hp.1
  left_inv' := by
    rintro ⟨x, v⟩ hx
    refine congrArg (TotalSpace.mk x) (vec_injective (DFunLike.coe_injective ?_))
    rw [coe_vec_ofCoords]
    exact Theta.chartLift_pairing b hx (vec_mem v)
  right_inv' := by
    rintro ⟨x, c⟩ ⟨hx, -⟩
    refine Prod.ext rfl ?_
    change WithLp.toLp 2 (Theta.pairing b (vec (ofCoords θ b x c))) = c
    rw [coe_vec_ofCoords, Theta.pairing_chartLift b hx]
  open_source := ((Theta.isOpen_chartSet b).preimage θ.continuous).preimage
    (continuous_fst.comp (continuous_induced_dom (f := incl)))
  open_target := ((Theta.isOpen_chartSet b).preimage θ.continuous).prod isOpen_univ
  continuousOn_toFun := Continuous.continuousOn
    ((continuous_fst.comp (continuous_induced_dom (f := incl))).prodMk
      (continuous_chartCoords θ b))
  continuousOn_invFun := continuousOn_ofCoords θ b
  baseSet := θ ⁻¹' Theta.chartSet b
  open_baseSet := (Theta.isOpen_chartSet b).preimage θ.continuous
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem isLinear_triv : (triv θ b).IsLinear ℝ where
  linear x _ :=
    ⟨fun v w => by
      change WithLp.toLp 2 (Theta.pairing b (coords x (v + w))) = _
      rw [map_add, map_add, WithLp.toLp_add]
      rfl,
    fun c v => by
      change WithLp.toLp 2 (Theta.pairing b (coords x (c • v))) = _
      rw [map_smul, map_smul, WithLp.toLp_smul]
      rfl⟩

theorem continuousOn_chartLift_section {q' : ℕ} (b' : Fin d → EuclideanSpace ℝ (Fin q'))
    (c : Fin d → ℝ) : ContinuousOn (fun x : X => Theta.chartLift b (θ x) c)
    (θ ⁻¹' Theta.chartSet b ∩ θ ⁻¹' Theta.chartSet b') :=
  ContinuousOn.comp (g := fun p : TopCat.infiniteGrassmannian d × (Fin d → ℝ) =>
      Theta.chartLift b p.1 p.2) (f := fun x : X => (θ x, c)) (Theta.continuousOn_chartLift b)
    (θ.continuous.prodMk continuous_const).continuousOn
    fun _ hx => Set.mk_mem_prod hx.1 (mem_univ _)

end TangentialFibre

open TangentialFibre

/-- The **bundle `θ^*γ_d`** over `X`: the fibre bundle with model fibre `ℝ^d` whose total space is
the subspace of the pairs `(x, v)` with `v ∈ θ x` of `X × ℝ^∞`. Its trivialisations are given by
the frames: over the points whose planes project isomorphically onto the span of a frame, a
vector goes to its inner products with the vectors of the frame. These are linear on the fibres,
so it is a vector bundle; as in Mathlib, that law is an instance of its own, the one below. The
bundle is Mathlib's pullback along `θ` of the tautological bundle, the bundle of the identity of
`BO(d)`: `CobordismProgram.TangentialFibre.exists_homeomorph_pullback`. That bundle is the union of
the tautological bundles over the Grassmannians of the spaces `ℝ^q`, with the weak topology, as
`BO(d)` itself is (`CobordismProgram.TangentialFibre.isOpen_iff_stages`,
`CobordismProgram.TangentialFibre.isEmbedding_stage`), so that the topology of the coordinates gives
the usual one. Its charts are the charts of the tautological bundle, pulled back along `θ`
(`CobordismProgram.TangentialFibre.atlas_fiberBundle`).

See more: schommer-pries-invertible-tft p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: γ_d is the tautological bundle over BO(d) = G_d(ℝ^∞); the vectors of ℝ^∞ carry the topology of their coordinates, the fibres its dot product; the atlas consists of the charts of all frames, of which the preferred one at a point is any one around it; that the charts are linear is a separate instance. -/
noncomputable instance TangentialFibre.fiberBundle :
    FiberBundle (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) where
  totalSpaceMk_isInducing' := isInducing_totalSpaceMk
  trivializationAtlas' := {e | ∃ (q : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin q)), e = triv θ b}
  trivializationAt' x := triv θ (Theta.exists_mem_chartSet (θ x)).choose_spec.choose
  mem_baseSet_trivializationAt' x := (Theta.exists_mem_chartSet (θ x)).choose_spec.choose_spec
  trivialization_mem_atlas' _ := ⟨_, _, rfl⟩

/-- The vector bundle structure of `θ^*γ_d`. -/
instance : VectorBundle ℝ (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) where
  trivialization_linear' := by
    rintro e ⟨q, b, rfl⟩
    exact isLinear_triv θ b
  continuousOn_coordChange' := by
    rintro _ _ ⟨q, b, rfl⟩ ⟨q', b', rfl⟩
    refine continuousOn_clm_apply.2 fun c => ?_
    have h := continuousOn_chartLift_section θ b b' (WithLp.ofLp c)
    have hp : Continuous fun w : ℕ → ℝ => WithLp.toLp 2 (Theta.pairing b' w) :=
      (PiLp.continuous_toLp 2 _).comp (Theta.pairing b').continuous
    refine (hp.comp_continuousOn h).congr fun x hx => ?_
    have := isLinear_triv θ b
    have := isLinear_triv θ b'
    change Trivialization.coordChangeL ℝ (triv θ b) (triv θ b') x c = _
    rw [Trivialization.coordChangeL_apply' _ _ hx]
    change WithLp.toLp 2 (Theta.pairing b' (vec (ofCoords θ b x c))) = _
    rw [coe_vec_ofCoords]
    rfl

end CobordismProgram
