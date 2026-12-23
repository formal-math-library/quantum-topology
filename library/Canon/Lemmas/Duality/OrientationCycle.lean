/-
Chains which represent the orientation of a chart at a point.
-/
import Canon.Lemmas.AlgebraicTopology.AffineSimplexOn
import Canon.Lemmas.Manifold.LocalCycleConstancy

/-!
# Chains which represent the orientation pulled back along a map to `ℝⁿ`

Let `π : M → ℝⁿ` be a function which agrees near a point `x` with a chart, for instance a local
homeomorphism, or a chart itself.  A chain `z` of degree `n` *represents at `x` the orientation
pulled back along `π`* when it is homologous, relative to the complement of `x`, to an affine
simplex of `ℝⁿ` around `π x` with a positive frame of edge vectors, read through a local inverse
of `π`.  This is the local notion on which the orientations on chains
(`Canon.Lemmas.Duality.Orientation`) are built.

## Main definitions

* `AlgebraicTopology.IsOrientationCycleAt π z x`: the chain `z` represents at `x` the orientation
  pulled back along `π`.

## Main results

* `AlgebraicTopology.IsOrientationCycleAt.homologousRel`: two chains which represent the
  orientation at `x` are homologous relative to the complement of `x`.
* `AlgebraicTopology.exists_nhds_isOrientationCycleAt_of_eqOn`: near every point of a chart, one
  affine simplex represents the orientation at all points.
* `AlgebraicTopology.isOrientationCycleAt_iff_of_eqOn`: the notion depends only on a chart which
  agrees with `π`.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ} {π : M → EuclideanSpace ℝ (Fin n)}

/-- The chain `z` **represents at the point `x` the orientation pulled back along `π`**: there
are a local inverse of `π` near `x` (the inverse of a partial homeomorphism `e` which agrees with
`π` on its source) and an affine simplex in the target of `e` whose open interior contains `π x`
and whose edge vectors `a 1 - a 0, …, a n - a 0` form a basis of positive determinant, such that
the simplex, read through the local inverse, is homologous to `z` relative to the complement of
`x`. -/
def IsOrientationCycleAt (π : M → EuclideanSpace ℝ (Fin n)) (z : singularChain M n) (x : M) :
    Prop :=
  ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ e.target)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
    x ∈ e.source ∧ Set.EqOn e π e.source ∧ (∀ k, 0 < t₀ k) ∧
      SingularSimplex.affine a t₀ = π x ∧ (∀ i, b i = a i.succ - a 0) ∧
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b ∧
      HomologousRel {x}ᶜ (Finsupp.single (affineSimplexOn e.continuousOn_symm a ha) (1 : ℤ)) z

/-- A chain which is homologous, relative to the complement of `x`, to a chain that represents
the orientation at `x` represents the orientation at `x`. -/
theorem IsOrientationCycleAt.of_homologousRel {z z' : singularChain M n} {x : M}
    (hz : IsOrientationCycleAt π z x) (h : HomologousRel {x}ᶜ z z') :
    IsOrientationCycleAt π z' x := by
  obtain ⟨e, a, ha, t₀, b, hx, he, ht₀, h₀, hb, hdet, hh⟩ := hz
  exact ⟨e, a, ha, t₀, b, hx, he, ht₀, h₀, hb, hdet, hh.trans h⟩

/-- Two bases of positive determinant in the standard basis have the same orientation. -/
theorem orientation_eq_of_det_pos {b b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hb : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b)
    (hb' : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b') :
    b.orientation = b'.orientation :=
  ((Basis.orientation_eq_iff_det_pos _ b).2 hb).symm.trans
    ((Basis.orientation_eq_iff_det_pos _ b').2 hb')

/-- **Small positive simplices.**  Every neighbourhood `D` of a point `p` of `ℝⁿ` contains an
affine simplex with a frame of edge vectors of positive determinant whose open interior contains
a neighbourhood `N` of `p`: every point of `N` has positive barycentric coordinates in the
simplex, and only positive ones. -/
theorem exists_affine_simplex_mem_nhds {p : EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : D ∈ 𝓝 p) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
      (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (N : Set (EuclideanSpace ℝ (Fin n))),
      (∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D) ∧
        (∀ i, b i = a i.succ - a 0) ∧ 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b ∧
        IsOpen N ∧ p ∈ N ∧
        (∀ q ∈ N, ∃ t₀ : stdSimplex ℝ (Fin (n + 1)), (∀ k, 0 < t₀ k) ∧
          SingularSimplex.affine a t₀ = q) ∧
        ∀ q ∈ N, ∀ s : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a s = q →
          ∀ k, 0 < s k := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hD
  have hε : 0 < r / ((n : ℝ) + 1) := by positivity
  -- the standard basis, scaled
  let w : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.isUnitSMul
      fun _ : Fin n => hε.ne'.isUnit
  have hw : ∀ i, w i = (r / ((n : ℝ) + 1)) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i :=
    fun i => Basis.isUnitSMul_apply _ i
  have hsum : ∑ i, ‖w i‖ < r := by
    have h1 : ∀ i, ‖w i‖ = r / ((n : ℝ) + 1) := fun i => by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos hε, OrthonormalBasis.coe_toBasis,
        (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hdet : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w := by
    rw [Basis.det_isUnitSMul]
    exact Finset.prod_pos fun _ _ => hε
  refine ⟨frameSimplex w p, w,
    {q | ∀ i, |w.repr (q - p) i| < (((n : ℝ) + 1)⁻¹) ^ 2}, fun t => ?_,
    fun i => (frameSimplex_succ_sub_zero w p i).symm, hdet, ?_, ?_, fun q hq => ?_,
    fun q hq s hs => ?_⟩
  · exact hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le w p t).trans_lt hsum))
  · have : {q | ∀ i, |w.repr (q - p) i| < (((n : ℝ) + 1)⁻¹) ^ 2} =
        ⋂ i, {q | |w.coord i (q - p)| < (((n : ℝ) + 1)⁻¹) ^ 2} := by
      ext q
      simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    have hcont : Continuous fun q : EuclideanSpace ℝ (Fin n) => |w.coord i (q - p)| :=
      continuous_abs.comp
        ((w.coord i).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact isOpen_lt hcont continuous_const
  · intro i
    simp only [sub_self, map_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]
    positivity
  · exact exists_pos_affine_frameSimplex_eq w hq
  · exact pos_of_affine_frameSimplex_eq w hq hs

/-- A local homeomorphism agrees near every point with a partial homeomorphism. -/
theorem exists_chart_of_isLocalHomeomorph (hπ : IsLocalHomeomorph π) (x : M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ Set.EqOn e π e.source := by
  obtain ⟨e, hx, he⟩ := hπ x
  exact ⟨e, hx, fun y _ => (congrFun he y).symm⟩

section Charts

variable {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M}

/-- Two local inverses of `π` agree near the image of a common point of their ranges. -/
theorem symm_eq_symm_of_eqOn (he : Set.EqOn e π e.source) (he' : Set.EqOn e' π e'.source)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ e.target) (hq' : e.symm q ∈ e'.source) :
    q ∈ e'.target ∧ e'.symm q = e.symm q := by
  have h1 : e' (e.symm q) = q := by
    rw [he' hq', ← he (e.map_target hq), e.right_inv hq]
  exact ⟨h1 ▸ e'.map_source hq', by rw [← h1, e'.left_inv hq', h1]⟩

/-- **Independence of the chart and of the simplex.**  A chain which represents the orientation
at `x` is homologous, relative to the complement of `x`, to every affine simplex around `π x`
with a frame of positive determinant, read through any local inverse of `π` near `x`. -/
theorem IsOrientationCycleAt.homologousRel_single {z : singularChain M n}
    (hz : IsOrientationCycleAt π z x) (hx' : x ∈ e'.source) (he' : Set.EqOn e' π e'.source)
    (a' : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a' t ∈ e'.target)
    (t₀' : stdSimplex ℝ (Fin (n + 1))) (ht₀' : ∀ k, 0 < t₀' k)
    (h₀' : SingularSimplex.affine a' t₀' = π x)
    (b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (hb' : ∀ i, b' i = a' i.succ - a' 0)
    (hdet' : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b') :
    HomologousRel {x}ᶜ
      (Finsupp.single (affineSimplexOn e'.continuousOn_symm a' ha') (1 : ℤ)) z := by
  obtain ⟨e, a, ha, t₀, b, hx, he, ht₀, h₀, hb, hdet, hh⟩ := hz
  refine HomologousRel.trans ?_ hh
  -- the points over `x` in the two targets
  have hpe : π x ∈ e.target := he hx ▸ e.map_source hx
  have hpe' : π x ∈ e'.target := he' hx' ▸ e'.map_source hx'
  have hgp : ∀ q ∈ e.target, e.symm q = x → q = π x := fun q hq hqx => by
    rw [← e.right_inv hq, hqx, he hx]
  have hgp' : ∀ q ∈ e'.target, e'.symm q = x → q = π x := fun q hq hqx => by
    rw [← e'.right_inv hq, hqx, he' hx']
  -- a neighbourhood of `π x` on which the two local inverses agree
  have hDo : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ e'.source)) :=
    e.isOpen_inter_preimage_symm (e.open_source.inter e'.open_source)
  have hpD : π x ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ e'.source) := by
    refine ⟨hpe, ?_⟩
    rw [Set.mem_preimage, ← he hx, e.left_inv hx]
    exact ⟨hx, hx'⟩
  obtain ⟨a'', b'', N, ha'', hb'', hdet'', -, hpN, hN, -⟩ :=
    exists_affine_simplex_mem_nhds (hDo.mem_nhds hpD)
  obtain ⟨t₀'', ht₀'', h₀''⟩ := hN _ hpN
  have ha₁ : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a'' t ∈ e.target :=
    fun t => (ha'' t).1
  have hagree : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine a'' t ∈ e'.target ∧
        e'.symm (SingularSimplex.affine a'' t) = e.symm (SingularSimplex.affine a'' t) :=
    fun t => symm_eq_symm_of_eqOn he he' (ha'' t).1 (ha'' t).2.2
  have ha₂ : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a'' t ∈ e'.target :=
    fun t => (hagree t).1
  have heq : affineSimplexOn e'.continuousOn_symm a'' ha₂ =
      affineSimplexOn e.continuousOn_symm a'' ha₁ :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => (hagree t).2)
  have s1 := (homologousRel_affineSimplexOn e'.continuousOn_symm (e'.open_target.mem_nhds hpe')
    hgp' a' a'' ha' ha₂ t₀' t₀'' ht₀' ht₀'' h₀' h₀'' b' b'' hb' hb'').1
    (orientation_eq_of_det_pos hdet' hdet'')
  have s2 := (homologousRel_affineSimplexOn e.continuousOn_symm (e.open_target.mem_nhds hpe)
    hgp a'' a ha₁ ha t₀'' t₀ ht₀'' ht₀ h₀'' h₀ b'' b hb'' hb).1
    (orientation_eq_of_det_pos hdet'' hdet)
  rw [heq] at s1
  exact s1.trans s2

end Charts

/-- **The local class is unique.**  Two chains which represent the orientation at `x` are
homologous relative to the complement of `x`. -/
theorem IsOrientationCycleAt.homologousRel {z z' : singularChain M n} {x : M}
    (hz : IsOrientationCycleAt π z x) (hz' : IsOrientationCycleAt π z' x) :
    HomologousRel {x}ᶜ z z' := by
  obtain ⟨e, a, ha, t₀, b, hx, he, ht₀, h₀, hb, hdet, hh⟩ := hz'
  exact (hz.homologousRel_single hx he a ha t₀ ht₀ h₀ b hb hdet).symm.trans hh

/-! ### The orientation of a chart -/

section Chart

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {x : M}

/-- **Local existence and constancy in a chart.**  Let the chart `e` agree with `π` on its
source.  Every point of the source has a neighbourhood `N` in the source and a chain whose
boundary misses `N` and which represents at every point of `N` both the orientation pulled back
along `π` and the orientation pulled back along the chart: an affine simplex around the image of
the point, read through the inverse of the chart. -/
theorem exists_nhds_isOrientationCycleAt_of_eqOn (hx : x ∈ e.source)
    (he : Set.EqOn e π e.source) :
    ∃ N ∈ 𝓝 x, N ⊆ e.source ∧ ∃ z₀ : singularChain M n,
      singularChainBoundary M n z₀ ∈ singularChainsIn M Nᶜ (n - 1) ∧
        ∀ y ∈ N, IsOrientationCycleAt π z₀ y ∧ IsOrientationCycleAt (⇑e) z₀ y := by
  obtain ⟨a, b, N, ha, hb, hdet, hNo, hpN, hN, hN'⟩ :=
    exists_affine_simplex_mem_nhds (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨e.source ∩ e ⁻¹' N, ?_, Set.inter_subset_left,
    Finsupp.single (affineSimplexOn e.continuousOn_symm a ha) 1, ?_, fun y hy => ?_⟩
  · exact (e.continuousOn.isOpen_inter_preimage e.open_source hNo).mem_nhds ⟨hx, hpN⟩
  · refine singularChainBoundary_single_affineSimplexOn_mem e.continuousOn_symm a ha 1
      fun t ht hmem => ?_
    obtain ⟨k, hk⟩ := ht
    have h1 : e (e.symm (SingularSimplex.affine a t)) ∈ N := hmem.2
    rw [e.right_inv (ha t)] at h1
    exact (hN' _ h1 t rfl k).ne' hk
  · obtain ⟨t₀, ht₀, h₀⟩ := hN _ hy.2
    exact ⟨⟨e, a, ha, t₀, b, hy.1, he, ht₀, h₀.trans (he hy.1), hb, hdet,
        HomologousRel.refl _ _⟩,
      ⟨e, a, ha, t₀, b, hy.1, fun _ _ => rfl, ht₀, h₀, hb, hdet, HomologousRel.refl _ _⟩⟩

/-- A chain represents at a point of the source of a chart `e` which agrees with `π` on its
source the orientation pulled back along `π` exactly when it represents the orientation pulled
back along the chart. -/
theorem isOrientationCycleAt_iff_of_eqOn (hx : x ∈ e.source) (he : Set.EqOn e π e.source)
    (z : singularChain M n) : IsOrientationCycleAt π z x ↔ IsOrientationCycleAt (⇑e) z x := by
  obtain ⟨N, hN, -, z₀, -, h⟩ := exists_nhds_isOrientationCycleAt_of_eqOn hx he
  obtain ⟨h1, h2⟩ := h x (mem_of_mem_nhds hN)
  exact ⟨fun hz => h2.of_homologousRel (h1.homologousRel hz),
    fun hz => h1.of_homologousRel (h2.homologousRel hz)⟩

/-- Every point of the source of a chart with values in `ℝⁿ` has an open neighbourhood
homeomorphic to `ℝⁿ`. -/
theorem exists_homeomorph_euclideanSpace_of_mem_source (hx : x ∈ e.source) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hx))
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (e x) r with hB
  refine ⟨e.source ∩ e ⁻¹' B, e.continuousOn.isOpen_inter_preimage e.open_source
    Metric.isOpen_ball, ⟨hx, Metric.mem_ball_self hr⟩, ⟨?_⟩⟩
  -- the chart restricts to a homeomorphism of the neighbourhood onto the ball
  have e₁ : (e.source ∩ e ⁻¹' B : Set M) ≃ₜ B :=
    { toFun := fun u => ⟨e u, u.2.2⟩
      invFun := fun b => ⟨e.symm b, e.map_target (hball b.2), by
        rw [Set.mem_preimage, e.right_inv (hball b.2)]
        exact b.2⟩
      left_inv := fun u => Subtype.ext (e.left_inv u.2.1)
      right_inv := fun b => Subtype.ext (e.right_inv (hball b.2))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (e.continuousOn.mono Set.inter_subset_left).domRestrict
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (e.continuousOn_symm.mono hball).domRestrict }
  -- the ball is homeomorphic to the whole space
  have e₂ : EuclideanSpace ℝ (Fin n) ≃ₜ B :=
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))).symm.trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (e x) r).symm).trans
        ((OpenPartialHomeomorph.univBall (e x) r).toHomeomorphSourceTarget.trans
          (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (e x) hr))))
  exact e₁.trans e₂.symm

end Chart

end AlgebraicTopology
