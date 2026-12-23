/-
Two diagrams placed at one side of a node have diffeomorphic surfaces.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ComplexModel

/-!
# The surfaces of two diagrams placed at one node

The identifications of two surfaces with the frontier of the low side of a node differ by a
diffeomorphism.  It preserves orientation, since both surfaces are oriented by the normal out of
the side, and it carries the crossings of the knot to the crossings in the same sense.

## Main results

* `FloerAnalysis.MOV.exists_diffeomorph_of_isPlaced`.
* `FloerAnalysis.MOV.IsKnotPlaced.image_eq`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {D D' : PointedDiagram}

/-- Near each point of the frontier of the low side of a node the side is the negative set of a
function that increases along some vector. -/
theorem exists_defining (N : SplittingNode M) {p : M.carrier}
    (hp : p ∈ frontier N.middle.lowSide) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∃ h : M.carrier → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h p ∧
      (∀ᶠ y in 𝓝 p, y ∈ N.middle.lowSide ↔ h y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h p v := by
  obtain ⟨c, hc, hpc, -, hside⟩ := (Bridge.Stable.isFlatSide_lowSide N).2 p hp
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hpc).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hL : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) L (c p) := L.differentiableAt.mdifferentiableAt
  have hi : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c p :=
    ⟨{ toPartialEquiv := c.toPartialEquiv
       open_source := c.open_source
       open_target := c.open_target
       contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
       contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc },
      hpc, fun _ _ => rfl⟩
  obtain ⟨v, hv⟩ := (bijective_differential hi (by simp)).2 (EuclideanSpace.single (0 : Fin 3) 1)
  refine ⟨v, L ∘ c, hL.comp p hd,
    eventually_of_mem (c.open_source.mem_nhds hpc) fun y hy => hside y hy, ?_⟩
  rw [differential_comp hL hd, ContinuousLinearMap.comp_apply, hv]
  have : differential (𝓡 3) 𝓘(ℝ, ℝ) L (c p) = L := by
    simp [differential]
  rw [this]
  simp [L]

/-- A placed surface is smoothly embedded. -/
theorem IsPlaced.isSmoothEmbedding {K U : Set M.carrier} {e : D.Surface → M.carrier}
    (h : IsPlaced D K U e) : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e :=
  Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h.contMDiff h.isEmbedding.injective
    h.injective_mfderiv

/-- The value of an alternating form on two combinations of two vectors and a third vector. -/
theorem alternating_pair_eq
    (f : EuclideanSpace ℝ (Fin 3) [⋀^Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))]→ₗ[ℝ] ℝ)
    (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ) :
    f (fun i => ![a • u₁ + b • u₂, c • u₁ + d • u₂, v] (Fin.cast finrank_euclideanSpace_fin i)) =
      (a * d - b * c) *
        f (fun i => ![u₁, u₂, v] (Fin.cast finrank_euclideanSpace_fin i)) := by
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 :=
    finCongr finrank_euclideanSpace_fin
  have h : ∀ w : Fin 3 → EuclideanSpace ℝ (Fin 3),
      f (fun i => w (Fin.cast finrank_euclideanSpace_fin i)) = f.domDomCongr e w := fun w => rfl
  rw [h, h]
  set g := f.domDomCongr e
  have hb := g.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [hb]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_apply, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  simp
  ring

/-- The identifications of two surfaces placed at the low side of a node differ by an orientation
preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isPlaced (N : SplittingNode M) {K K' : Set M.carrier}
    {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier}
    (h : IsPlaced D K N.middle.lowSide e) (h' : IsPlaced D' K' N.middle.lowSide e') :
    ∃ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      IsOrientationPreservingOn φ univ ∧ ∀ x, e' (φ x) = e x := by
  have h1 : ∀ x, ∃ y, e' y = e x := fun x =>
    (h'.range_eq.trans h.range_eq.symm).ge (mem_range_self x)
  have h2 : ∀ y, ∃ x, e x = e' y := fun y =>
    (h'.range_eq.trans h.range_eq.symm).le (mem_range_self y)
  choose p hp using h1
  choose q hq using h2
  have hps : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p := contMDiff_of_smoothEmbedding_comp
    h'.isSmoothEmbedding ((funext hp : e' ∘ p = e).symm ▸ h.contMDiff)
  have hqs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q := contMDiff_of_smoothEmbedding_comp
    h.isSmoothEmbedding ((funext hq : e ∘ q = e').symm ▸ h'.contMDiff)
  refine ⟨{
    toFun := p
    invFun := q
    left_inv := fun x => h.isEmbedding.injective (by rw [hq, hp])
    right_inv := fun y => h'.isEmbedding.injective (by rw [hp, hq])
    contMDiff_toFun := hps
    contMDiff_invFun := hqs }, ?_, hp⟩
  intro x _
  change 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p x : ℂ →L[ℝ] ℂ).det
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p x
  have hmem : e x ∈ frontier N.middle.lowSide := h.range_eq.le (mem_range_self x)
  obtain ⟨v, g, hg, hside, hpos⟩ := exists_defining N hmem
  have f1 := h.oriented x v ⟨g, hg, hside, hpos⟩
  have f2 := h'.oriented (p x) v (by rw [hp]; exact ⟨g, hg, hside, hpos⟩)
  rw [hp] at f2
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := differential 𝓘(ℝ, ℂ) (𝓡 3) e' (p x)
  have hde : differential 𝓘(ℝ, ℂ) (𝓡 3) e x = A.comp L := by
    rw [← (funext hp : e' ∘ p = e)]
    exact differential_comp (h'.contMDiff.mdifferentiable (by simp) _)
      (hps.mdifferentiable (by simp) _)
  have hsplit : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hde] at f1
  simp only [ContinuousLinearMap.comp_apply] at f1
  rw [hsplit (L 1), hsplit (L Complex.I)] at f1
  obtain ⟨f, hf, ho, hf1⟩ := f1
  have hf2 : 0 < f fun i => ![A 1, A Complex.I, v] (Fin.cast finrank_euclideanSpace_fin i) :=
    (isPositiveFrame_rayOfNeZero hf).1 (ho.symm ▸ f2)
  rw [alternating_pair_eq] at hf1
  refine lt_of_lt_of_eq ?_ (det_eq_im_conj_mul L).symm
  have : ((starRingEnd ℂ) (L 1) * L Complex.I).im =
      (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
    simp [Complex.mul_im]; ring
  rw [this]
  exact pos_of_mul_pos_left hf1 hf2.le

/-- A point at which the knot leaves a side is no point at which it comes back. -/
theorem CrossesOut.not_crossesIn {K : Circle → M.carrier} (hK : Injective K) {U : Set M.carrier}
    {p : M.carrier} (h : CrossesOut K U p) : ¬CrossesIn K U p := by
  rintro ⟨θ', hθ', h'⟩
  obtain ⟨θ, hθ, h⟩ := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hK (hθ'.trans hθ.symm))
  obtain ⟨u, hu, hu'⟩ := (h.and h').exists
  refine hu.1 (subset_closure ?_)
  have he : Circle.exp (θ' + u) = Circle.exp (θ + u) :=
    Circle.exp_eq_exp.2 ⟨m, by rw [hm]; ring⟩
  rw [← he]
  exact hu'.1

/-- A diffeomorphism of two diagrams placed at one side for one knot, compatible with the
placements, carries the basepoints to the basepoints and the further points to the further
points. -/
theorem IsKnotPlaced.image_eq {K : Circle → M.carrier} (hK : Injective K) {U : Set M.carrier}
    {z : Set D.Surface} {z' : Set D'.Surface} {e : D.Surface → M.carrier}
    {e' : D'.Surface → M.carrier} (h : IsKnotPlaced D z K U e) (h' : IsKnotPlaced D' z' K U e')
    {φ : D.Surface → D'.Surface} (hφ : ∀ x, e' (φ x) = e x) (hsurj : Surjective φ) :
    φ '' range D.w = range D'.w ∧ φ '' z = z' := by
  have hinj : Injective e' := h'.isEmbedding.injective
  have hall : φ '' (range D.w ∪ z) = range D'.w ∪ z' := by
    refine hinj.image_injective ?_
    rw [← h'.inter_eq, image_image, h.inter_eq]
    exact image_congr fun x _ => hφ x
  have hw : ∀ y ∈ range D'.w, ∀ x, φ x = y → x ∈ range D.w := by
    rintro - ⟨m, rfl⟩ x hx
    have hmem : φ x ∈ φ '' (range D.w ∪ z) := by rw [hall, hx]; exact Or.inl ⟨m, rfl⟩
    obtain ⟨x', hx', hxx⟩ := hmem
    have : x' = x := h.isEmbedding.injective (by rw [← hφ x', ← hφ x, hxx])
    subst this
    rcases hx' with h1 | h1
    · exact h1
    · refine absurd (h.crossesIn x' h1) ?_
      rw [← hφ x', hx]
      exact (h'.crossesOut m).not_crossesIn hK
  have hz : ∀ y ∈ z', ∀ x, φ x = y → x ∈ z := by
    intro y hy x hx
    have hmem : φ x ∈ φ '' (range D.w ∪ z) := by rw [hall, hx]; exact Or.inr hy
    obtain ⟨x', hx', hxx⟩ := hmem
    have : x' = x := h.isEmbedding.injective (by rw [← hφ x', ← hφ x, hxx])
    subst this
    rcases hx' with ⟨m, rfl⟩ | h1
    · refine absurd (h'.crossesIn y hy) ?_
      rw [← hx, hφ]
      exact (h.crossesOut m).not_crossesIn hK
    · exact h1
  constructor <;> ext y <;> constructor
  · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
    rcases hall.le (mem_image_of_mem φ (Or.inl ⟨m, rfl⟩)) with h1 | h1
    · exact h1
    · exact absurd ((hφ _).symm ▸ h'.crossesIn _ h1) ((h.crossesOut m).not_crossesIn hK)
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact mem_image_of_mem φ (hw _ hy x rfl)
  · rintro ⟨x, hx, rfl⟩
    rcases hall.le (mem_image_of_mem φ (Or.inr hx)) with ⟨m, hm⟩ | h1
    · refine absurd (h.crossesIn x hx) ?_
      rw [← hφ x, ← hm]
      exact (h'.crossesOut m).not_crossesIn hK
    · exact h1
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact mem_image_of_mem φ (hz _ hy x rfl)

end FloerAnalysis.MOV

end
