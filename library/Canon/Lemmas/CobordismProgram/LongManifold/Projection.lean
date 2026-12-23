import Canon.Lemmas.Bordism.Higher.GaussStructure

/-!
# Orthogonal projections onto the vertical tangent spaces of a family of submanifolds

For a family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` of `n`-dimensional manifolds, submersed onto the extended
simplex, the orthogonal projection of `ℝ^r × ℝ^d` onto the vertical tangent space depends
continuously on the point of the family.  It is used to carry tangential structures along maps
that move the vertical tangent spaces without turning them upright.

## Main definitions

* `CobordismProgram.LongManifold.verticalProjection M x`: the orthogonal projection.

## Main results

* `CobordismProgram.LongManifold.finrank_verticalSpace`: vertical tangent spaces have dimension
  `n`.
* `CobordismProgram.LongManifold.continuous_verticalProjection`: the projection is continuous.
-/

open Filter Module Topology HigherBord

namespace CobordismProgram.LongManifold

variable {r n d l : ℕ} {M : Set (Total r d l)}

/-- A family of `n`-manifolds submersed onto the extended simplex: at each point the family is a
submanifold of dimension `n + l` submersed onto the directions of the simplex. -/
def IsSubmersed (n : ℕ) (M : Set (Total r d l)) : Prop :=
  ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
    (simplexDirection l) x.toAmbient

/-- A vector is vertical at `x` when, with no component along the simplex, it is tangent to the
family at `x`. -/
theorem mem_verticalSpace_iff {x : Total r d l} {v : (Fin r → ℝ) × (Fin d → ℝ)} :
    v ∈ verticalSpace M x ↔
      ((v.1, v.2, 0) : Ambient r d l) ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient :=
  Iff.rfl

/-- The vertical tangent spaces of a family of `n`-manifolds have dimension `n`. -/
theorem finrank_verticalSpace (hM : IsSubmersed n M) {x : Total r d l} (hx : x ∈ M) :
    finrank ℝ (verticalSpace M x) = n := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
  obtain ⟨⟨c, F, hc, hF⟩, hrange⟩ :=
    (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (hM x hx)
  set T := tangentSpace (Total.toAmbient '' M) x.toAmbient with hT
  have hfin : finrank ℝ T = n + l := by
    rw [hT, tangentSpace_eq_ker hF hx']
    have h1 := hF.finrank_ker_add
    rw [finrank_ambient] at h1 hc
    omega
  let q := (simplexProj r d l).domRestrict T
  let e : verticalSpace M x ≃ₗ[ℝ] LinearMap.ker q :=
    { toFun := fun v => ⟨⟨(v.1.1, v.1.2, 0), v.2⟩, by rw [LinearMap.mem_ker]; rfl⟩
      invFun := fun w => ⟨(w.1.1.1, w.1.1.2.1), by
        have h : w.1.1.2.2 = 0 := LinearMap.mem_ker.1 w.2
        have hw := w.1.2
        rw [mem_verticalSpace_iff, ← hT]
        have e0 : ((w.1.1.1, w.1.1.2.1, 0) : Ambient r d l) = w.1.1 :=
          Prod.ext rfl (Prod.ext rfl h.symm)
        rwa [e0]⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        have h : w.1.1.2.2 = 0 := LinearMap.mem_ker.1 w.2
        exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl h.symm)))
      map_add' := fun v w => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl
        (add_zero 0).symm)))
      map_smul' := fun a v =>
        Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (smul_zero a).symm))) }
  have h := LinearMap.finrank_range_add_finrank_ker q
  have hr : finrank ℝ (LinearMap.range q) = l := by
    rw [LinearMap.range_domRestrict, hrange, finrank_simplexDirection_eq]
  rw [← e.finrank_eq] at h
  omega

/-- The vertical tangent spaces of a family form a closed family. -/
theorem mem_verticalSpace_of_tendsto (hM : IsSubmersed n M) {x : Total r d l} (hx : x ∈ M)
    {α : Type*} {f : Filter α} [f.NeBot] {y : α → Total r d l}
    {v : α → (Fin r → ℝ) × (Fin d → ℝ)} {w : (Fin r → ℝ) × (Fin d → ℝ)}
    (hy : Tendsto y f (𝓝 x)) (hyM : ∀ᶠ a in f, y a ∈ M)
    (hv : ∀ᶠ a in f, v a ∈ verticalSpace M (y a)) (hvw : Tendsto v f (𝓝 w)) :
    w ∈ verticalSpace M x := by
  rw [mem_verticalSpace_iff]
  have hL : Continuous fun a : (Fin r → ℝ) × (Fin d → ℝ) => ((a.1, a.2, 0) : Ambient r d l) := by
    fun_prop
  refine mem_tangentSpace_of_tendsto (M := Total.toAmbient '' M) ?_ ⟨x, hx, rfl⟩
    (y := fun a => (y a).toAmbient) ((Total.continuous_toAmbient.tendsto x).comp hy) ?_ ?_
    ((hL.tendsto w).comp hvw)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, c, F, -, hF, -⟩ := hM z hz
    exact ⟨c, F, hF⟩
  · filter_upwards [hyM] with a ha using ⟨_, ha, rfl⟩
  · filter_upwards [hv] with a ha using ha

/-- The orthogonal projection of `ℝ^r × ℝ^d`, with its Euclidean inner product, onto the vertical
tangent space of `M` at `x`. -/
noncomputable def verticalProjection (M : Set (Total r d l)) (x : Total r d l) :
    (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
  (euclid r d).symm.toContinuousLinearMap ∘L (verticalPlane M x).starProjection ∘L
    (euclid r d).toContinuousLinearMap

/-- The projection takes its values in the vertical tangent space. -/
theorem verticalProjection_mem (x : Total r d l) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    verticalProjection M x v ∈ verticalSpace M x :=
  mem_verticalPlane_iff.1 (Submodule.starProjection_apply_mem _ _)

/-- The projection fixes the vertical tangent vectors. -/
theorem verticalProjection_eq_self {x : Total r d l} {v : (Fin r → ℝ) × (Fin d → ℝ)}
    (hv : v ∈ verticalSpace M x) : verticalProjection M x v = v := by
  have h : euclid r d v ∈ verticalPlane M x := by
    rw [mem_verticalPlane_iff]
    simpa using hv
  simp [verticalProjection, Submodule.starProjection_eq_self_iff.2 h]

/-- A vector killed by the projection is orthogonal to every vertical tangent vector. -/
theorem sum_mul_eq_zero_of_verticalProjection_eq_zero {x : Total r d l}
    {v w : (Fin r → ℝ) × (Fin d → ℝ)} (hv : verticalProjection M x v = 0)
    (hw : w ∈ verticalSpace M x) : ∑ i, v.1 i * w.1 i + ∑ i, v.2 i * w.2 i = 0 := by
  have hv' : (verticalPlane M x).starProjection (euclid r d v) = 0 := by
    have h := congrArg (euclid r d) hv
    simpa [verticalProjection] using h
  have hmem : euclid r d v ∈ (verticalPlane M x)ᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff _).1 hv'
  have hw' : euclid r d w ∈ verticalPlane M x := by
    rw [mem_verticalPlane_iff]
    simpa using hw
  have h0 := Submodule.inner_left_of_mem_orthogonal hw' hmem
  rw [PiLp.inner_apply, Fintype.sum_sum_type] at h0
  have hcomm : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b => by simp [mul_comm]
  simp only [hcomm] at h0
  exact h0

/-- A vertical tangent vector whose difference from `v` is orthogonal to all vertical tangent
vectors is the projection of `v`. -/
theorem verticalProjection_eq_of_orthogonal {x : Total r d l}
    {v w : (Fin r → ℝ) × (Fin d → ℝ)} (hw : w ∈ verticalSpace M x)
    (h : ∀ u ∈ verticalSpace M x,
      ∑ i, (v.1 i - w.1 i) * u.1 i + ∑ i, (v.2 i - w.2 i) * u.2 i = 0) :
    verticalProjection M x v = w := by
  have hw' : euclid r d w ∈ verticalPlane M x := by
    rw [mem_verticalPlane_iff]
    simpa using hw
  have hp : (verticalPlane M x).starProjection (euclid r d v) = euclid r d w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw' fun u hu => ?_
    have h0 := h _ (mem_verticalPlane_iff.1 hu)
    have hcomm : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b => by simp [mul_comm]
    rw [← map_sub, PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [hcomm]
    exact h0
  simp [verticalProjection, hp]

/-- The orthogonal projection onto the vertical tangent spaces of a family depends continuously
on the point: the projections of a given rank form a compact set, and a limit of vertical
tangent planes lies in the vertical tangent plane at the limit point. -/
theorem continuous_verticalProjection (hM : IsSubmersed n M) :
    Continuous fun x : M => verticalProjection M x := by
  let P : M → EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
    fun x => (verticalPlane M x).starProjection
  suffices hP : Continuous P by
    exact (continuous_const.clm_comp (hP.clm_comp continuous_const))
  have hrank : ∀ x : M, finrank ℝ (verticalPlane M (x : Total r d l)) = n := fun x => by
    unfold verticalPlane
    rw [LinearEquiv.finrank_map_eq]
    exact finrank_verticalSpace hM x.2
  have hmem : ∀ x, P x ∈ {Q | IsStarProjection Q ∧ finrank ℝ Q.range = n} := fun x =>
    ⟨isStarProjection_starProjection, by rw [Submodule.range_starProjection]; exact hrank x⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨Q, hQmem, hQ⟩ := (StarProjection.isCompact_setOf_finrank_range_eq (E :=
    EuclideanSpace ℝ (Fin r ⊕ Fin d)) n).ultrafilter_le_nhds (𝒰.map P) (by
      rw [le_principal_iff]
      exact Ultrafilter.mem_map.2 (Filter.univ_mem' hmem))
  have hQ' : Tendsto P 𝒰 (𝓝 Q) := hQ
  suffices h : Q = P x₀ by
    rw [← h]
    exact hQ'
  have hle : Q.range ≤ verticalPlane M x₀ := by
    rintro _ ⟨w, rfl⟩
    rw [mem_verticalPlane_iff]
    refine mem_verticalSpace_of_tendsto hM x₀.2 (f := (𝒰 : Filter M))
      (y := fun y : M => (y : Total r d l))
      (v := fun y : M => (euclid r d).symm (P y w))
      ((continuous_subtype_val.tendsto x₀).mono_left h𝒰)
      (Eventually.of_forall fun y => y.2)
      (Eventually.of_forall fun y => mem_verticalPlane_iff.1
        (Submodule.starProjection_apply_mem _ _)) ?_
    have h1 : Tendsto (fun y : M => P y w) 𝒰 (𝓝 (Q w)) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin d)) w).continuous.tendsto
        Q).comp hQ'
    exact ((euclid r d).symm.continuous.tendsto (Q w)).comp h1
  have heq : Q.range = verticalPlane M x₀ :=
    Submodule.eq_of_le_of_finrank_eq hle (hQmem.2.trans (hrank x₀).symm)
  refine (ContinuousLinearMap.IsStarProjection.ext_iff hQmem.1
    isStarProjection_starProjection).2 ?_
  rw [heq, Submodule.range_starProjection]

end CobordismProgram.LongManifold
