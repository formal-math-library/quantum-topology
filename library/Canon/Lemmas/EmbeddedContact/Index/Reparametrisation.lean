/-
The relative invariants of a surface do not depend on its parametrisation.
-/
import Canon.Lemmas.EmbeddedContact.Index.ReparametrisedEnds
import Canon.Lemmas.EmbeddedContact.Index.Volume

/-!
# Invariants of reparametrised surfaces

A biholomorphic map multiplies tangent vectors of a surface by a complex number `c`.  So it
multiplies the area of the images of `1` and `i`, and the volume of two such pairs, by `|c|²`, and
the local signs of zeros of sections and of intersections do not change.

## Main results

* `EmbeddedContact.map_update_mul`: an alternating form on the images of `c` and `c i`.
* `EmbeddedContact.IsReparametrisation.hasRelativeChernNumber`: both surfaces have the same relative
  Chern numbers.
* `EmbeddedContact.IsReparametrisation.hasRelativeIntersection`: they have the same relative
  intersection numbers.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Surfaces

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- Holomorphic maps of surfaces are smooth. -/
theorem contMDiff_of_holomorphic {f : D → D'} (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := fun x =>
  contMDiffAt_iff.2 ⟨(contMDiffAt_iff.1 (h x)).1,
    ((contMDiffAt_iff.1 (h x)).2.restrict_scalars ℝ).of_le le_top⟩

/-- Maps whose derivative is the product with a complex number have this derivative over the
reals. -/
theorem hasMFDerivAt_real {f : D → D'} {z : D} {c : ℂ}
    (h : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f z (c • ContinuousLinearMap.id ℂ ℂ)) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (c • ContinuousLinearMap.id ℝ ℂ) :=
  ⟨h.1, HasFDerivWithinAt.restrictScalars ℝ (f' := c • ContinuousLinearMap.id ℂ ℂ) h.2⟩

/-- Derivatives of maps in another parametrisation. -/
theorem mfderiv_comp_symm {φ : D ≃ₜ D'} {w : D'} {c : ℂ}
    (hc : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ.symm w (c • ContinuousLinearMap.id ℂ ℂ))
    (hc' : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm w) (c⁻¹ • ContinuousLinearMap.id ℂ ℂ)) (f : D → N)
    (v : ℂ) : (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) I (fun w' => f (φ.symm w')) w) v =
      (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) I f (φ.symm w)) (c * v) := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℂ) I f (φ.symm w)
  · exact DFunLike.congr_fun (h.hasMFDerivAt.comp w (hasMFDerivAt_real hc)).mfderiv v
  · have h1 : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (f ∘ φ.symm) w := fun h1 => h (by
      rw [← φ.apply_symm_apply w] at h1
      have h2 := h1.comp _ (hasMFDerivAt_real hc').mdifferentiableAt
      rwa [comp_assoc, show φ.symm ∘ φ = id from funext φ.symm_apply_apply] at h2)
    rw [mfderiv_zero_of_not_mdifferentiableAt h]
    exact DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt h1) v

end Surfaces

/-- The product with a complex number `c` multiplies the value of an alternating form on the
images of `1` and `i` by `|c|²`. -/
theorem map_update_mul {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (f : E [⋀^ι]→ₗ[ℝ] ℝ) (m : ι → E) {i j : ι} (hij : i ≠ j) (A : ℂ →ₗ[ℝ] E) (c : ℂ) :
    f (update (update m i (A c)) j (A (c * Complex.I))) =
      Complex.normSq c * f (update (update m i (A 1)) j (A Complex.I)) := by
  have h1 : A c = c.re • A 1 + c.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg A (Complex.ext (by simp) (by simp))
  have h2 : A (c * Complex.I) = -c.im • A 1 + c.re • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg A (Complex.ext (by simp) (by simp))
  have h3 (a b : E) : f (update (update m i a) j b) = f (update (update m j b) i a) :=
    congrArg f (update_comm hij a b m)
  have h4 (a b : E) : f (update (update m i b) j a) = -f (update (update m i a) j b) := by
    have h5 := f.map_update_update m hij (a + b)
    rw [f.map_update_add, h3, h3, f.map_update_add, f.map_update_add, ← h3, ← h3, ← h3, ← h3,
      f.map_update_update m hij, f.map_update_update m hij] at h5
    linarith
  rw [h1, h2, f.map_update_add, f.map_update_smul, f.map_update_smul, h3, h3, f.map_update_add,
    f.map_update_add, f.map_update_smul, f.map_update_smul, f.map_update_smul, f.map_update_smul,
    ← h3, ← h3, ← h3, ← h3, f.map_update_update m hij, f.map_update_update m hij, h4,
    Complex.normSq_apply]
  simp only [smul_eq_mul]
  ring

/-- The sign of the area of a complex line does not depend on its complex coordinate. -/
theorem sign_area_mul (η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)
    (A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) {c : ℂ} (hc : c ≠ 0) :
    SignType.sign (η ![A c, A (c * Complex.I)]) = SignType.sign (η ![A 1, A Complex.I]) := by
  have h1 (p q : EuclideanSpace ℝ (Fin 3)) : ![p, q] = update (update ![0, 0] 0 p) 1 q :=
    funext fun i => by fin_cases i <;> rfl
  have h2 := map_update_mul η.toAlternatingMap ![0, 0] (zero_ne_one (α := Fin 2)) A c
  rw [← h1, ← h1] at h2
  rw [show η ![A c, A (c * Complex.I)] = _ from h2, sign_mul, sign_pos (Complex.normSq_pos.2 hc),
    one_mul]
  rfl

section Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']

/-- The differential of a map to `ℝ × M` is linear. -/
theorem exists_pairDeriv_eq (g : D → ℝ × M) (z : D) :
    ∃ A : ℂ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3), ∀ v, pairDeriv g z v = A v :=
  ⟨(show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (g z').1) z).toLinearMap.prod
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (g z').2) z).toLinearMap, fun _ => rfl⟩

variable {φ : D ≃ₜ D'}

/-- The differential in another parametrisation. -/
theorem pairDeriv_comp_symm {w : D'} {c : ℂ}
    (hc : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ.symm w (c • ContinuousLinearMap.id ℂ ℂ))
    (hc' : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm w) (c⁻¹ • ContinuousLinearMap.id ℂ ℂ))
    {g : D → ℝ × M} {g' : D' → ℝ × M} (hg : g' =ᶠ[𝓝 w] g ∘ φ.symm) (v : ℂ) :
    pairDeriv g' w v = pairDeriv g (φ.symm w) (c * v) := by
  have h1 := (hg.fun_comp Prod.fst).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))
  have h2 := (hg.fun_comp Prod.snd).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3)
  exact Prod.ext
    ((DFunLike.congr_fun h1 v).trans (mfderiv_comp_symm (I := 𝓘(ℝ, ℝ)) hc hc' (fun z => (g z).1) v))
    ((DFunLike.congr_fun h2 v).trans (mfderiv_comp_symm (I := 𝓡 3) hc hc' (fun z => (g z).2) v))

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The sign of the volume of two complex lines does not depend on their complex coordinates. -/
theorem sign_volume_mul (x : M) (A B : ℂ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) {c d : ℂ}
    (hc : c ≠ 0) (hd : d ≠ 0) :
    SignType.sign (volume α x ![A c, A (c * Complex.I), B d, B (d * Complex.I)]) =
      SignType.sign (volume α x ![A 1, A Complex.I, B 1, B Complex.I]) := by
  have h1 (p q r s p' q' : ℝ × EuclideanSpace ℝ (Fin 3)) :
      ![p, q, r, s] = update (update ![p', q', r, s] 0 p) 1 q :=
    funext fun i => by fin_cases i <;> rfl
  have h2 (p q r s r' s' : ℝ × EuclideanSpace ℝ (Fin 3)) :
      ![p, q, r, s] = update (update ![p, q, r', s'] 2 r) 3 s :=
    funext fun i => by fin_cases i <;> rfl
  have h3 (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
      volume α x w = (volumeForm α x).toAlternatingMap w := (volumeForm_apply x w).symm
  rw [h3, h3, h1 _ _ _ _ 0 0, map_update_mul _ _ (by decide), ← h1, h2 _ _ _ _ 0 0,
    map_update_mul _ _ (by decide), ← h2, ← mul_assoc, sign_mul,
    sign_pos (mul_pos (Complex.normSq_pos.2 hc) (Complex.normSq_pos.2 hd)), one_mul]

variable (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ) (h' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.symm)
include h h'

/-- The sign of a zero does not depend on the parametrisation. -/
theorem zeroSign_comp_symm {f : D → M} {f' : D' → M} (s : D → EuclideanSpace ℝ (Fin 3)) {w : D'}
    (hf : f' =ᶠ[𝓝 w] f ∘ φ.symm) :
    zeroSign α f' (s ∘ φ.symm) w = zeroSign α f s (φ.symm w) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_hasMFDerivAt_symm h h' w
  let F (z : D) : EuclideanSpace ℝ (Fin 3) :=
    tangentCoordChange (𝓡 3) (f z) (f (φ.symm w)) (f z) (s z)
  have h3 : (fun w' => tangentCoordChange (𝓡 3) (f' w') (f' w) (f' w') (s (φ.symm w'))) =ᶠ[𝓝 w]
      fun w' => F (φ.symm w') := by
    filter_upwards [hf] with w' hw'
    rw [hw', hf.self_of_nhds]
    rfl
  have h4 := h3.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
  have h5 (v : ℂ) : sectionDeriv f' (s ∘ φ.symm) w v = sectionDeriv f s (φ.symm w) (c * v) :=
    (DFunLike.congr_fun h4 v).trans
      (mfderiv_comp_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) h1 h2 F v)
  rw [zeroSign, zeroSign, hf.self_of_nhds, h5, h5, mul_one]
  exact congrArg _ (sign_area_mul _ (sectionDeriv f s (φ.symm w)).toLinearMap hc)

/-- The sign of an intersection does not depend on the parametrisations. -/
theorem intersectionSign_comp_symm {C C' : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace C'] [ChartedSpace ℂ C'] {χ : C ≃ₜ C'} (k : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω χ)
    (k' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω χ.symm) {g : D → ℝ × M} {g' : D' → ℝ × M} {f : C → ℝ × M}
    {f' : C' → ℝ × M} {w : D'} {y : C'} (hg : g' =ᶠ[𝓝 w] g ∘ φ.symm)
    (hf : f' =ᶠ[𝓝 y] f ∘ χ.symm) :
    intersectionSign α g' f' w y = intersectionSign α g f (φ.symm w) (χ.symm y) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_hasMFDerivAt_symm h h' w
  obtain ⟨d, hd, h3, h4⟩ := exists_hasMFDerivAt_symm k k' y
  obtain ⟨A, hA⟩ := exists_pairDeriv_eq g (φ.symm w)
  obtain ⟨B, hB⟩ := exists_pairDeriv_eq f (χ.symm y)
  simp only [intersectionSign, hg.self_of_nhds, comp_apply, pairDeriv_comp_symm h1 h2 hg,
    pairDeriv_comp_symm h3 h4 hf, mul_one, hA, hB, sign_volume_mul _ A B hc hd]

end Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v u' v' : Parametrisation M}
  {φ : u.Domain ≃ₜ u'.Domain} {χ : v.Domain ≃ₜ v'.Domain}

namespace IsReparametrisation

variable (h : IsReparametrisation u u' φ)
include h

/-- A reparametrised framed surface is framed. -/
theorem isFramedSurface [T2Space M] [IsManifold 𝓘(ℂ) ω u'.Domain] (hu : IsFramedSurface α ψ u) :
    IsFramedSurface α ψ u' := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hu
  refine ⟨inferInstance, φ.compactSpace, φ.t2Space, ?_, fun w hw => ?_⟩
  · exact (h3.comp (contMDiff_of_holomorphic h.contMDiff_symm).contMDiffOn
      fun w hw => (h.mem_interior_iff w).2 hw).congr fun w hw => h.map_eq_symm hw
  · obtain ⟨σ, C, m, h5, h6⟩ := h4 (φ.symm w) (by rwa [← h.mem_punctures_iff, φ.apply_symm_apply])
    exact ⟨σ, C, m, h.isEnd h5, h6⟩

/-- **The relative Chern number of a surface does not depend on its parametrisation.** -/
theorem hasRelativeChernNumber [T2Space M] [IsManifold 𝓘(ℂ) ω u'.Domain] {c : ℤ}
    (hu : HasRelativeChernNumber α ψ u c) : HasRelativeChernNumber α ψ u' c := by
  obtain ⟨h1, s, K, hK, hKu, hs, hα, hψ, Z, hZ, hZ', rfl⟩ := hu
  have hi (w : u'.Domain) : φ.symm w ∈ u.interior ↔ w ∈ u'.interior := h.mem_interior_iff w
  have hz (z : u.Domain) (hz : z ∈ Z) : zeroSign α (fun z' => (u'.map z').2) (s ∘ φ.symm) (φ z) =
      zeroSign α (fun z' => (u.map z').2) s z := by
    have h2 := zeroSign_comp_symm (α := α) (f := fun z' => (u.map z').2) h.contMDiff
      h.contMDiff_symm s ((h.map_eventuallyEq ((h.apply_mem_interior_iff z).2
        (hZ.subset hz).1)).fun_comp Prod.snd)
    rwa [φ.symm_apply_apply] at h2
  refine ⟨h.isFramedSurface h1, s ∘ φ.symm, φ '' K, hK.image φ.continuous,
    image_subset_iff.2 fun z hz => (h.apply_mem_interior_iff z).2 (hKu hz), ?_, fun w hw => ?_,
    fun w hw => ?_, Z.map φ.toEquiv.toEmbedding, ?_, ?_, ?_⟩
  · refine (hs.comp (contMDiff_of_holomorphic h.contMDiff_symm).contMDiffOn
      fun w hw => (hi w).2 hw).congr fun w hw => ?_
    rw [h.map_eq_symm hw]
    rfl
  · rw [h.map_eq_symm hw]
    exact hα _ ((hi w).2 hw)
  · rw [h.map_eq_symm hw.1]
    exact hψ _ ⟨(hi w).2 hw.1, fun h2 => hw.2 ⟨_, h2, φ.apply_symm_apply w⟩⟩
  · ext w
    refine Iff.trans ?_ ((Set.ext_iff.1 hZ (φ.symm w)).trans (and_congr_left' (hi w)))
    rw [Finset.coe_map]
    exact ⟨fun ⟨z, hz, h3⟩ => h3 ▸ by simpa using hz, fun h3 => ⟨_, h3, φ.apply_symm_apply w⟩⟩
  · simp only [Finset.mem_map]
    rintro _ ⟨z, h2, rfl⟩
    exact (hz z h2).trans_ne (hZ' z h2)
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl hz

omit [IsManifold (𝓡 3) ∞ M] in
/-- A pushed copy of a surface, in another parametrisation. -/
theorem isPushed {P : M → M} {g : u.Domain → ℝ × M} (hg : IsPushed u P g) :
    IsPushed u' P (g ∘ φ.symm) := by
  obtain ⟨h1, K, H, hK, hKu, hH, hH', hP⟩ := hg
  have hi (w : u'.Domain) : φ.symm w ∈ u.interior ↔ w ∈ u'.interior := h.mem_interior_iff w
  refine ⟨h1.comp (contMDiff_of_holomorphic h.contMDiff_symm).contMDiffOn fun w hw => (hi w).2 hw,
    φ '' K, fun t => H t ∘ φ.symm, hK.image φ.continuous,
    image_subset_iff.2 fun z hz => (h.apply_mem_interior_iff z).2 (hKu hz), ?_, fun w hw => ?_,
    fun t ht w hw => ?_⟩
  · exact hH.comp (f := fun q : ℝ × u'.Domain => (q.1, φ.symm q.2)) (by fun_prop)
      fun q hq => ⟨hq.1, (hi _).2 hq.2⟩
  · rw [h.map_eq_symm hw]
    exact hH' _ ((hi w).2 hw)
  · rw [h.map_eq_symm hw.1]
    exact hP t ht _ ⟨(hi w).2 hw.1, fun h2 => hw.2 ⟨_, h2, φ.apply_symm_apply w⟩⟩

/-- **The relative intersection number of two surfaces does not depend on their
parametrisations.** -/
theorem hasRelativeIntersection [T2Space M] [IsManifold 𝓘(ℂ) ω u'.Domain]
    [IsManifold 𝓘(ℂ) ω v'.Domain] (h' : IsReparametrisation v v' χ) {q : ℤ}
    (hu : HasRelativeIntersection α ψ u v q) : HasRelativeIntersection α ψ u' v' q := by
  obtain ⟨h1, h2, P, hP, hP₀, hP', h3⟩ := hu
  refine ⟨h.isFramedSurface h1, h'.isFramedSurface h2, P, hP, hP₀, hP', h3.mono ?_⟩
  rintro ε ⟨g, S, hg, hS, hS', rfl⟩
  have hz (r : u.Domain × v.Domain) (hr : r ∈ S) :
      intersectionSign α u'.map (g ∘ χ.symm) (φ r.1) (χ r.2) =
        intersectionSign α u.map g r.1 r.2 := by
    have h4 := intersectionSign_comp_symm (α := α) h.contMDiff h.contMDiff_symm h'.contMDiff
      h'.contMDiff_symm (h.map_eventuallyEq ((h.apply_mem_interior_iff r.1).2
        (hS.subset hr).1.1)) (EventuallyEq.refl (𝓝 (χ r.2)) (g ∘ χ.symm))
    rwa [φ.symm_apply_apply, χ.symm_apply_apply] at h4
  refine ⟨g ∘ χ.symm, S.map (φ.toEquiv.prodCongr χ.toEquiv).toEmbedding, h'.isPushed hg, ?_, ?_, ?_⟩
  · ext r
    refine Iff.trans ?_ ((Set.ext_iff.1 hS (φ.symm r.1, χ.symm r.2)).trans ?_)
    · rw [Finset.coe_map]
      exact ⟨fun ⟨z, hz, h3⟩ => h3 ▸ by simpa using hz, fun h3 => ⟨_, h3, by simp⟩⟩
    · exact ((and_congr (h.mem_interior_iff r.1) (h'.mem_interior_iff r.2)).and Iff.rfl).trans
        (and_congr_right fun h4 => by rw [h.map_eq_symm h4.1]; rfl)
  · simp only [Finset.mem_map]
    rintro _ ⟨r, h4, rfl⟩
    exact (hz r h4).trans_ne (hS' r h4)
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl hz

end IsReparametrisation

end EmbeddedContact

end
