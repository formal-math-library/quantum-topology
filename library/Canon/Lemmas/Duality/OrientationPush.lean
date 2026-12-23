/-
Maps of oriented manifolds: maps which carry one orientation to another, charts composed with a
reflection, and the images of fundamental chains.
-/
import Canon.Lemmas.Duality.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Maps of oriented manifolds

Let `M` and `M'` be manifolds of dimension `n` with orientations `O` and `O'` on chains
(`AlgebraicTopology.IsOrientation`).

* In charts: an injective continuous map which near `x` is an affine map of negative determinant,
  read in charts at `x` and at `f x`, sends the chains which represent the orientation of the
  first chart at `x` to the opposites of chains which represent the orientation of the second
  chart at `f x`.  In particular a chart composed with a reflection of `ℝⁿ` has the opposite
  local orientation classes.
* A continuous map `f` *carries `O` to `O'`* when the image of every chain which represents `O`
  at a point `x` represents `O'` at `f x`.  An injective map of this kind sends the fundamental
  chains of `K` to fundamental chains of `f '' K`.

## Main definitions

* `AlgebraicTopology.MapsOrientation f O O'`: the map `f` carries `O` to `O'`.

## Main results

* `AlgebraicTopology.IsOrientationCycleAt.neg_singularChainPush_of_eventually_of_det_neg`: the
  statement in charts.
* `AlgebraicTopology.isOrientationCycleAt_transHomeomorph_iff_neg`: a chart composed with a
  reflection has the opposite local orientation classes.
* `AlgebraicTopology.IsOrientedFundamentalChain.singularChainPush`: the images of fundamental
  chains.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

/-- An affine map sends the point of an affine simplex with given barycentric coordinates to the
point with the same coordinates in the simplex of the images of the vertices. -/
theorem affineMap_affine {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (A : E →ᵃ[ℝ] E) {n : ℕ} (a : Fin (n + 1) → E)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    A (SingularSimplex.affine a t) = SingularSimplex.affine (fun k => A (a k)) t := by
  have h := stdSimplex.sum_eq_one t
  rw [SingularSimplex.affine_apply, SingularSimplex.affine_apply,
    ← Finset.affineCombination_eq_linear_combination _ _ _ h,
    ← Finset.affineCombination_eq_linear_combination _ _ _ h, Finset.map_affineCombination _ _ _ h]
  rfl

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n : ℕ}

/-! ### Maps which are affine in charts -/

section Charts

variable {π : M → EuclideanSpace ℝ (Fin n)} {π' : M' → EuclideanSpace ℝ (Fin n)}
  {e' : OpenPartialHomeomorph M' (EuclideanSpace ℝ (Fin n))} {f : C(M, M')}
  {A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)} {z : singularChain M n} {x : M}

/-- **The image of a local orientation class, in charts.**  Let `f` be an injective continuous
map which near `x` covers an invertible affine map `A`, and let `e'` be a local inverse of `π'`
near `f x`.  The image under `f` of a chain which represents the orientation at `x` is
homologous, relative to the complement of `f x`, to an affine simplex around `π' (f x)`, read
through `e'`, whose frame is the image under the linear part of `A` of a frame of positive
determinant. -/
theorem IsOrientationCycleAt.exists_homologousRel_singularChainPush_of_eventually
    (hf : Function.Injective f) (hx' : f x ∈ e'.source) (he' : Set.EqOn e' π' e'.source)
    (hA : ∀ᶠ y in 𝓝 x, π' (f y) = A (π y)) (hdet : LinearMap.det A.linear ≠ 0)
    (hz : IsOrientationCycleAt π z x) :
    ∃ (a' : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
      (ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a' t ∈ e'.target)
      (t₀ : stdSimplex ℝ (Fin (n + 1))) (b b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
      (∀ k, 0 < t₀ k) ∧ SingularSimplex.affine a' t₀ = π' (f x) ∧
        (∀ i, b' i = a' i.succ - a' 0) ∧
        0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b ∧ (∀ i, b' i = A.linear (b i)) ∧
        HomologousRel {f x}ᶜ
          (Finsupp.single (affineSimplexOn e'.continuousOn_symm a' ha') (1 : ℤ))
          (singularChainPush n f z) := by
  have hz' := hz
  obtain ⟨e, -, -, -, -, hx, he, -⟩ := hz'
  obtain ⟨W, hWA, hWo, hxW⟩ := mem_nhds_iff.1 hA
  have hpe : π x ∈ e.target := he hx ▸ e.map_source hx
  -- a neighbourhood of `π x` whose points are sent into the source of `e'`, and over which `f`
  -- covers `A`
  have hDo : IsOpen (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source ∩ W)) :=
    e.isOpen_inter_preimage_symm ((e'.open_source.preimage f.continuous).inter hWo)
  have hpD : π x ∈ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source ∩ W) := by
    refine ⟨hpe, ?_⟩
    rw [Set.mem_preimage, ← he hx, e.left_inv hx]
    exact ⟨hx', hxW⟩
  obtain ⟨a₁, b₁, N, ha₁, hb₁, hdet₁, -, hpN, hN, -⟩ :=
    exists_affine_simplex_mem_nhds (hDo.mem_nhds hpD)
  obtain ⟨t₁, ht₁, h₁⟩ := hN _ hpN
  have ha₁e : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a₁ t ∈ e.target :=
    fun t => (ha₁ t).1
  have s1 := hz.homologousRel_single hx he a₁ ha₁e t₁ ht₁ h₁ b₁ hb₁ hdet₁
  have s2 := s1.singularChainPush_compl hf
  rw [Set.image_singleton] at s2
  -- on this neighbourhood `f` is `A`, read through the local inverses
  have key : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      A (SingularSimplex.affine a₁ t) ∈ e'.target ∧
        e'.symm (A (SingularSimplex.affine a₁ t)) = f (e.symm (SingularSimplex.affine a₁ t)) := by
    intro t
    have hs : f (e.symm (SingularSimplex.affine a₁ t)) ∈ e'.source := (ha₁ t).2.1
    have hW : π' (f (e.symm (SingularSimplex.affine a₁ t))) =
        A (π (e.symm (SingularSimplex.affine a₁ t))) := hWA (ha₁ t).2.2
    have h1 : e' (f (e.symm (SingularSimplex.affine a₁ t))) = A (SingularSimplex.affine a₁ t) := by
      rw [he' hs, hW, ← he (e.map_target (ha₁e t)), e.right_inv (ha₁e t)]
    exact ⟨h1 ▸ e'.map_source hs, by rw [← h1, e'.left_inv hs]⟩
  have ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine (fun k => A (a₁ k)) t ∈ e'.target := fun t => by
    rw [← affineMap_affine]
    exact (key t).1
  have heq : singularChainPush n f
      (Finsupp.single (affineSimplexOn e.continuousOn_symm a₁ ha₁e) (1 : ℤ)) =
      Finsupp.single (affineSimplexOn e'.continuousOn_symm (fun k => A (a₁ k)) ha') 1 := by
    rw [singularChainPush_single]
    refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) ?_
    refine Eq.trans (b := SingularSimplex.ofMap
      (f.comp ⟨fun t => e.symm (SingularSimplex.affine a₁ t),
        e.continuousOn_symm.comp_continuous (SingularSimplex.affine a₁).continuous ha₁e⟩)) rfl ?_
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    change f (e.symm (SingularSimplex.affine a₁ t)) =
      e'.symm (SingularSimplex.affine (fun k => A (a₁ k)) t)
    rw [← affineMap_affine]
    exact (key t).2.symm
  rw [heq] at s2
  refine ⟨fun k => A (a₁ k), ha', t₁, b₁, b₁.map (LinearMap.equivOfDetNeZero A.linear hdet),
    ht₁, ?_, fun i => ?_, hdet₁, fun i => ?_, s2⟩
  · rw [← affineMap_affine, h₁]
    exact (hWA hxW).symm
  · rw [Basis.map_apply, hb₁]
    exact A.linearMap_vsub _ _
  · rw [Basis.map_apply]
    rfl

/-- **Maps which are orientation reversing affine maps in charts reverse the local orientation
classes.**  Let `f` be an injective continuous map which near `x` covers an affine map whose
linear part has negative determinant, and let `e'` be a local inverse of `π'` near `f x`.  The
opposite of the image under `f` of a chain which represents the orientation at `x` represents
the orientation at `f x`. -/
theorem IsOrientationCycleAt.neg_singularChainPush_of_eventually_of_det_neg
    (hf : Function.Injective f) (hx' : f x ∈ e'.source) (he' : Set.EqOn e' π' e'.source)
    (hA : ∀ᶠ y in 𝓝 x, π' (f y) = A (π y)) (hdet : LinearMap.det A.linear < 0)
    (hz : IsOrientationCycleAt π z x) :
    IsOrientationCycleAt π' (-singularChainPush n f z) (f x) := by
  obtain ⟨a', ha', t₀, b, b', ht₀, h₀, hb', hdetb, hbb', hh⟩ :=
    hz.exists_homologousRel_singularChainPush_of_eventually hf hx' he' hA hdet.ne
  have hdet' : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b' < 0 := by
    have h1 : (b' : Fin n → EuclideanSpace ℝ (Fin n)) = A.linear ∘ b := funext hbb'
    rw [h1, Basis.det_comp]
    exact mul_neg_of_neg_of_pos hdet hdetb
  -- a simplex with a positive frame around the same point
  have hpe' : π' (f x) ∈ e'.target := he' hx' ▸ e'.map_source hx'
  have hgp' : ∀ q ∈ e'.target, e'.symm q = f x → q = π' (f x) := fun q hq hqx => by
    rw [← e'.right_inv hq, hqx, he' hx']
  obtain ⟨a₂, b₂, N, ha₂, hb₂, hdet₂, -, hpN, hN, -⟩ :=
    exists_affine_simplex_mem_nhds (e'.open_target.mem_nhds hpe')
  obtain ⟨t₂, ht₂, h₂⟩ := hN _ hpN
  have hne : b'.orientation ≠ b₂.orientation := fun h => by
    have h3 : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation = b'.orientation :=
      ((Basis.orientation_eq_iff_det_pos _ b₂).2 hdet₂).trans h.symm
    exact (lt_asymm hdet') ((Basis.orientation_eq_iff_det_pos _ b').1 h3)
  have s := ((homologousRel_affineSimplexOn e'.continuousOn_symm (e'.open_target.mem_nhds hpe')
    hgp' a' a₂ ha' ha₂ t₀ t₂ ht₀ ht₂ h₀ h₂ b' b₂ hb' hb₂).2 hne).neg_of_add
  exact ⟨e', a₂, ha₂, t₂, b₂, hx', he', ht₂, h₂, hb₂, hdet₂, s.trans hh.neg⟩

end Charts

/-! ### Charts composed with a reflection -/

/-- A linear isometry of `ℝⁿ`, `n ≠ 0`, which is an involution of negative determinant: the
reflection in a hyperplane. -/
theorem exists_linearIsometryEquiv_det_neg (hn : n ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ q, R (R q) = q) ∧ LinearMap.det R.toLinearEquiv.toLinearMap < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  set v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 with hv
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w 0) h
    simp [hv] at h1
  refine ⟨(ℝ ∙ v)ᗮ.reflection, fun q => Submodule.reflection_reflection _ q, ?_⟩
  have h1 : LinearMap.det ((ℝ ∙ v)ᗮ.reflection).toLinearEquiv.toLinearMap =
      (-1) ^ finrank ℝ ↥(ℝ ∙ v)ᗮᗮ := Submodule.det_reflection _
  rw [h1, Submodule.orthogonal_orthogonal, finrank_span_singleton hv0, pow_one]
  exact neg_one_lt_zero

/-- **Composing a chart with a reflection reverses the local orientation classes.**  Let `R` be
a linear isometry of `ℝⁿ` which is an involution of negative determinant.  At a point of the
source of a chart `e`, a chain represents the orientation pulled back along `R ∘ e` exactly when
its opposite represents the orientation pulled back along `e`. -/
theorem isOrientationCycleAt_transHomeomorph_iff_neg
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} (hRR : ∀ q, R (R q) = q)
    (hdet : LinearMap.det R.toLinearEquiv.toLinearMap < 0) {x : M} (hx : x ∈ e.source)
    (z : singularChain M n) :
    IsOrientationCycleAt (⇑(e.transHomeomorph R.toHomeomorph)) z x ↔
      IsOrientationCycleAt (⇑e) (-z) x := by
  have hid : ∀ c : singularChain M n, singularChainPush n (ContinuousMap.id M) c = c := fun c => by
    have h : singularSimplexMap n (ContinuousMap.id M) = id :=
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  have hRd : LinearMap.det (R.toLinearEquiv.toLinearMap.toAffineMap).linear < 0 := hdet
  have hx' : x ∈ (e.transHomeomorph R.toHomeomorph).source := hx
  constructor
  · intro hz
    have h := hz.neg_singularChainPush_of_eventually_of_det_neg (π' := ⇑e) (e' := e)
      (f := ContinuousMap.id M) (A := R.toLinearEquiv.toLinearMap.toAffineMap)
      Function.injective_id hx (fun _ _ => rfl)
      (Filter.Eventually.of_forall fun y' => (hRR (e y')).symm) hRd
    rwa [hid] at h
  · intro hz
    have h := hz.neg_singularChainPush_of_eventually_of_det_neg
      (π' := ⇑(e.transHomeomorph R.toHomeomorph)) (e' := e.transHomeomorph R.toHomeomorph)
      (f := ContinuousMap.id M) (A := R.toLinearEquiv.toLinearMap.toAffineMap)
      Function.injective_id hx' (fun _ _ => rfl) (Filter.Eventually.of_forall fun _ => rfl) hRd
    rwa [hid, neg_neg] at h

/-! ### Maps which carry an orientation to another -/

/-- The continuous map `f` **carries the orientation `O` to the orientation `O'`**: the image
under `f` of every chain which represents `O` at a point `x` represents `O'` at `f x`. -/
def MapsOrientation (f : C(M, M')) (O : singularChain M n → M → Prop)
    (O' : singularChain M' n → M' → Prop) : Prop :=
  ∀ z x, O z x → O' (singularChainPush n f z) (f x)

/-! ### Images of fundamental chains -/

namespace IsOrientedFundamentalChain

variable {O : singularChain M n → M → Prop} {O' : singularChain M' n → M' → Prop} {K : Set M}
  {z : singularChain M n} {f : C(M, M')}

/-- The boundary of the image of a fundamental chain of `K` under an injective map misses the
image of `K`. -/
theorem singularChainBoundary_singularChainPush_mem (hf : Function.Injective f)
    (hz : IsOrientedFundamentalChain O K z) :
    singularChainBoundary M' n (singularChainPush n f z) ∈
      singularChainsIn M' (f '' K)ᶜ (n - 1) := by
  rw [singularChainBoundary_singularChainPush]
  refine singularChainPush_mem_singularChainsIn (n - 1) f ?_ hz.1
  rintro y hy ⟨y', hy', h⟩
  exact hy (hf h ▸ hy')

/-- **Orientation preserving maps keep the fundamental chains.**  The image of a fundamental
chain of `K` under an injective continuous map which carries `O` to `O'` is a fundamental chain
of `f '' K` for `O'`. -/
theorem singularChainPush (hf : Function.Injective f) (hfO : MapsOrientation f O O')
    (hz : IsOrientedFundamentalChain O K z) :
    IsOrientedFundamentalChain O' (f '' K) (singularChainPush n f z) := by
  refine ⟨hz.singularChainBoundary_singularChainPush_mem hf, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hfO z x (hz.2 x hx)

end IsOrientedFundamentalChain

end AlgebraicTopology
