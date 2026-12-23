/-
Operations on signed atlases.
-/
import Canon.Geometry.Manifold.SignedAtlas
import Canon.Lemmas.Topology.OrientationPreservingProd
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Operations on signed atlases

* `MaximalAtlas.push`: the atlas obtained by following every chart by one map of the models.
* `SignedModel.mulSign`: multiplication of the signs, which reverses orientations for `-1`.
* `SignedModel.lastIn K`, `halfSpace`: the sets of vectors whose last coordinate lies in `K`, and
  the half spaces; `SignedModel.interiorChange` identifies `ℝ^j` with the interior of its half
  space by an orientation-preserving diffeomorphism.
* `SignedModel.prodModel`: `(x, t)` read in the model of one dimension more, so that the frame of
  a product is a frame of the first factor followed by the direction of the second.
-/

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace MaximalAtlas

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {G : StructureGroupoid H}
  {G' : StructureGroupoid H'} [ClosedUnderRestriction G']
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The atlas whose charts are those of `a` followed by the map `l` of the models. -/
def push (a : MaximalAtlas G X) (l : OpenPartialHomeomorph H H') (hl : l.source = univ)
    (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G') : MaximalAtlas G' X :=
  generate ((fun e => e ≫ₕ l) '' a.charts)
    (fun x => by
      obtain ⟨e, he, hx⟩ := a.exists_mem_source x
      exact ⟨e ≫ₕ l, mem_image_of_mem _ he, hx, by simp [hl]⟩)
    (by
      rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc e.symm e' l]
      exact hG _ (a.compatible e he e' he'))

theorem trans_mem_push (a : MaximalAtlas G X) (l : OpenPartialHomeomorph H H')
    (hl : l.source = univ) (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G') {e : OpenPartialHomeomorph X H}
    (he : e ∈ a.charts) : e ≫ₕ l ∈ (a.push l hl hG).charts :=
  subset_generate _ _ (mem_image_of_mem _ he)

theorem IsIsoAt.push {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}
    (h : IsIsoAt a b f x) (l : OpenPartialHomeomorph H H') (hl : l.source = univ)
    (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G') :
    IsIsoAt (a.push l hl hG) (b.push l hl hG) f x := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  refine ⟨e ≫ₕ l, subset_generate _ _ (mem_image_of_mem _ he), e' ≫ₕ l,
    subset_generate _ _ (mem_image_of_mem _ he'), ⟨hx, by simp [hl]⟩,
    fun y hy => ⟨hm hy.1, by simp [hl]⟩, fun y hy => ?_⟩
  simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans]
  rw [show e' (f y) = e y from heq hy.1]

end MaximalAtlas

namespace SignedModel

variable {j : ℕ} {C C' : Set (Fin j → ℝ)}

/-- Multiplication of the sign by `σ`: for `σ = -1`, the reversal of orientation. -/
def mulSign (σ : ℤˣ) : SignedModel C ≃ₜ SignedModel C where
  toFun p := (σ * p.1, p.2)
  invFun p := (σ * p.1, p.2)
  left_inv p := by simp [← mul_assoc, Int.units_mul_self]
  right_inv p := by simp [← mul_assoc, Int.units_mul_self]
  continuous_toFun := (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd

theorem isSmoothChangeAt_mulSign (σ : ℤˣ) (p : SignedModel C) :
    IsSmoothChangeAt σ (fun q : SignedModel C => (σ * q.1, q.2)) p := by
  refine ⟨Iff.rfl, id, ?_, contDiffAt_id, ?_⟩
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
    exact ⟨by simp [show q.1 = p.1 from hq], rfl⟩
  · have h : σ * (p.1 * (σ * p.1)) = 1 := by
      calc σ * (p.1 * (σ * p.1)) = σ * σ * (p.1 * p.1) := by ac_rfl
        _ = 1 := by simp [Int.units_mul_self]
    simp [h, sign_one, ContinuousLinearMap.det]

/-- Changes of coordinates conjugated by a smooth change between the models are changes of
coordinates. -/
theorem conj_mem_smoothGroupoid {σ : ℤˣ} {l : OpenPartialHomeomorph (SignedModel C) (SignedModel C')}
    (hl : ∀ p ∈ l.source, IsSmoothChangeAt σ l p)
    (hl' : ∀ q ∈ l.target, IsSmoothChangeAt σ l.symm q)
    {τ : OpenPartialHomeomorph (SignedModel C) (SignedModel C)} (hτ : τ ∈ smoothGroupoid C) :
    l.symm ≫ₕ (τ ≫ₕ l) ∈ smoothGroupoid C' := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · simpa [Int.units_mul_self, Function.comp_assoc] using ((hl' q hq.1).comp (hτ.1 _ hq.2.1)).comp (hl _ hq.2.2)
  · rcases hq with ⟨⟨hq1, hq2⟩, hq3⟩
    simpa [Int.units_mul_self, Function.comp_assoc] using ((hl' q hq1).comp (hτ.2 _ hq2)).comp (hl _ hq3)

theorem conj_mem_degreeGroupoid {σ : ℤˣ} {l : OpenPartialHomeomorph (SignedModel C) (SignedModel C')}
    (hl : ∀ p ∈ l.source, IsSmoothChangeAt σ l p)
    (hl' : ∀ q ∈ l.target, IsSmoothChangeAt σ l.symm q)
    {τ : OpenPartialHomeomorph (SignedModel C) (SignedModel C)} (hτ : τ ∈ degreeGroupoid C) :
    l.symm ≫ₕ (τ ≫ₕ l) ∈ degreeGroupoid C' := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · simpa [Int.units_mul_self, Function.comp_assoc] using
      ((hl' q hq.1).isDegreeChangeAt.comp (hτ.1 _ hq.2.1)).comp (hl _ hq.2.2).isDegreeChangeAt
  · rcases hq with ⟨⟨hq1, hq2⟩, hq3⟩
    simpa [Int.units_mul_self, Function.comp_assoc] using
      ((hl' q hq1).isDegreeChangeAt.comp (hτ.2 _ hq2)).comp (hl _ hq3).isDegreeChangeAt

theorem smoothGroupoid_le_degreeGroupoid : smoothGroupoid C ≤ degreeGroupoid C :=
  fun _ h => ⟨fun p hp => (h.1 p hp).isDegreeChangeAt, fun p hp => (h.2 p hp).isDegreeChangeAt⟩

/-- The vectors of `ℝ^(j+1)` whose last coordinate lies in `K`. -/
def lastIn (j : ℕ) (K : Set ℝ) : Set (Fin (j + 1) → ℝ) := {z | z (Fin.last j) ∈ K}

/-- The model set of a manifold with boundary of dimension `j`: the vectors with non-negative last
coordinate, and the point for `j = 0`. -/
def halfSpace : (j : ℕ) → Set (Fin j → ℝ)
  | 0 => univ
  | j + 1 => lastIn j (Ici 0)

theorem interior_lastIn (j : ℕ) (K : Set ℝ) : interior (lastIn j K) = lastIn j (interior K) :=
  ((isOpenMap_eval (X := fun _ : Fin (j + 1) => ℝ) (Fin.last j)).preimage_interior_eq_interior_preimage
    (continuous_apply (A := fun _ : Fin (j + 1) => ℝ) _) K).symm

/-- The identification `(x, t) ↦ (x₀, …, t)` of `ℝ^j × ℝ` with `ℝ^(j+1)`. -/
def snocEquiv (j : ℕ) : ((Fin j → ℝ) × ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun z => (Fin.init z, z (Fin.last j))
      left_inv := fun p => by simp
      right_inv := fun z => Fin.snoc_init_self z
      map_add' := fun p q => by
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i <;> simp }

theorem snocEquiv_apply (j : ℕ) (p : (Fin j → ℝ) × ℝ) : snocEquiv j p = Fin.snoc p.1 p.2 := rfl

theorem snocEquiv_symm_apply (j : ℕ) (z : Fin (j + 1) → ℝ) :
    (snocEquiv j).symm z = (Fin.init z, z (Fin.last j)) := rfl

/-- The product of the model of a `j`-manifold with `K`, read in the model of dimension `j + 1`. -/
def prodModel (j : ℕ) (K : Set ℝ) :
    SignedModel (univ : Set (Fin j → ℝ)) × K ≃ₜ SignedModel (lastIn j K) where
  toFun q := (q.1.1, ⟨snocEquiv j (q.1.2, q.2), by simp [lastIn, snocEquiv_apply, q.2.2]⟩)
  invFun p := ((p.1, ⟨((snocEquiv j).symm p.2).1, trivial⟩), ⟨((snocEquiv j).symm p.2).2, p.2.2⟩)
  left_inv q := by simp [snocEquiv_apply, snocEquiv_symm_apply]
  right_inv p := by simp [snocEquiv_apply, snocEquiv_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem det_prodMap_id (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) :
    ((snocEquiv j : ((Fin j → ℝ) × ℝ) →L[ℝ] Fin (j + 1) → ℝ) ∘L
      (A.prodMap (ContinuousLinearMap.id ℝ ℝ)) ∘L
      ((snocEquiv j).symm : (Fin (j + 1) → ℝ) →L[ℝ] (Fin j → ℝ) × ℝ)).det = A.det := by
  have h := LinearMap.det_conj ((A : (Fin j → ℝ) →ₗ[ℝ] Fin j → ℝ).prodMap
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (snocEquiv j).toLinearEquiv
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h
  exact h

theorem HasLocalDegree.prod {σ : ℤˣ} {g : (Fin j → ℝ) → Fin j → ℝ} {x : Fin j → ℝ}
    (h : HasLocalDegree σ g x) (t : ℝ) :
    HasLocalDegree σ (snocEquiv j ∘ Prod.map g id ∘ (snocEquiv j).symm) (snocEquiv j (x, t)) := by
  obtain ⟨A, hA, hop⟩ := h
  refine ⟨((snocEquiv j).symm.trans (A.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans
    (snocEquiv j), ?_, ((hop.prodMap_id t).conj (snocEquiv j)).congr
      (Eventually.of_forall fun z => ?_)⟩
  · convert hA using 3
    exact det_prodMap_id (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ)
  · simp [Prod.map]

/-- The change of coordinates `(x, t) ↦ (f x, t)`. -/
def liftChange (K : Set ℝ)
    (f : SignedModel (univ : Set (Fin j → ℝ)) → SignedModel (univ : Set (Fin j → ℝ)))
    (p : SignedModel (lastIn j K)) : SignedModel (lastIn j K) :=
  prodModel j K (f ((prodModel j K).symm p).1, ((prodModel j K).symm p).2)

theorem IsExtendedBy.liftChange {K : Set ℝ}
    {f : SignedModel (univ : Set (Fin j → ℝ)) → SignedModel (univ : Set (Fin j → ℝ))}
    {p : SignedModel (lastIn j K)} {g : (Fin j → ℝ) → Fin j → ℝ}
    (h : IsExtendedBy f ((prodModel j K).symm p).1 g) :
    IsExtendedBy (SignedModel.liftChange K f) p
      (snocEquiv j ∘ Prod.map g id ∘ (snocEquiv j).symm) := by
  filter_upwards [((continuous_fst.comp (prodModel j K).symm.continuous).continuousAt).eventually h]
    with q hq
  exact ⟨hq.1, congrArg (fun v => snocEquiv j (v, ((snocEquiv j).symm q.2).2)) hq.2⟩

theorem keepsInterior_liftChange {K : Set ℝ}
    (f : SignedModel (univ : Set (Fin j → ℝ)) → SignedModel (univ : Set (Fin j → ℝ)))
    (p : SignedModel (lastIn j K)) : KeepsInterior (SignedModel.liftChange K f) p := by
  unfold KeepsInterior
  rw [interior_lastIn]
  show _ ↔ snocEquiv j _ (Fin.last j) ∈ interior K
  simp [lastIn, prodModel, snocEquiv_apply, snocEquiv_symm_apply]
  rfl

theorem IsSmoothChangeAt.liftChange {σ : ℤˣ} {K : Set ℝ}
    {f : SignedModel (univ : Set (Fin j → ℝ)) → SignedModel (univ : Set (Fin j → ℝ))}
    {p : SignedModel (lastIn j K)} (h : IsSmoothChangeAt σ f ((prodModel j K).symm p).1) :
    IsSmoothChangeAt σ (SignedModel.liftChange K f) p := by
  obtain ⟨-, g, hg, hgs, hgd⟩ := h
  refine ⟨keepsInterior_liftChange f p, _, hg.liftChange, ?_, ?_⟩
  · exact (snocEquiv j).contDiff.contDiffAt.comp _
      ((hgs.prodMap' (contDiffAt_id (n := ∞))).comp (p.2 : Fin (j + 1) → ℝ)
        (snocEquiv j).symm.contDiff.contDiffAt)
  · have hd := ((hgs.differentiableAt (by simp)).hasFDerivAt.prodMap
      (((snocEquiv j).symm p.2).1, ((snocEquiv j).symm p.2).2) (hasFDerivAt_id (𝕜 := ℝ) _))
    have hd' := (snocEquiv j).hasFDerivAt.comp (p.2 : Fin (j + 1) → ℝ)
      (hd.comp (p.2 : Fin (j + 1) → ℝ) (snocEquiv j).symm.hasFDerivAt)
    rw [hd'.fderiv, det_prodMap_id]
    exact hgd

theorem IsDegreeChangeAt.liftChange {σ : ℤˣ} {K : Set ℝ}
    {f : SignedModel (univ : Set (Fin j → ℝ)) → SignedModel (univ : Set (Fin j → ℝ))}
    {p : SignedModel (lastIn j K)} (h : IsDegreeChangeAt σ f ((prodModel j K).symm p).1) :
    IsDegreeChangeAt σ (SignedModel.liftChange K f) p := by
  refine ⟨keepsInterior_liftChange f p, fun _ => ?_⟩
  obtain ⟨g, hg, hgd⟩ := h.2 (by simp)
  refine ⟨_, hg.liftChange, ?_⟩
  have := hgd.prod ((snocEquiv j).symm p.2).2
  rwa [show snocEquiv j (((prodModel j K).symm p).1.2.1, ((snocEquiv j).symm p.2).2) = p.2 from
    (snocEquiv j).apply_symm_apply p.2] at this

/-- A change of coordinates extended by the identity in the last coordinate. -/
def liftPartial (K : Set ℝ)
    (τ : OpenPartialHomeomorph (SignedModel (univ : Set (Fin j → ℝ)))
      (SignedModel (univ : Set (Fin j → ℝ)))) :
    OpenPartialHomeomorph (SignedModel (lastIn j K)) (SignedModel (lastIn j K)) :=
  (prodModel j K).symm.toOpenPartialHomeomorph ≫ₕ
    (τ.prod (OpenPartialHomeomorph.refl K) ≫ₕ (prodModel j K).toOpenPartialHomeomorph)

theorem liftPartial_mem_smoothGroupoid (K : Set ℝ)
    {τ : OpenPartialHomeomorph (SignedModel (univ : Set (Fin j → ℝ)))
      (SignedModel (univ : Set (Fin j → ℝ)))} (h : τ ∈ smoothGroupoid univ) :
    liftPartial K τ ∈ smoothGroupoid (lastIn j K) :=
  ⟨fun _ hp => (h.1 _ hp.2.1.1).liftChange, fun _ hp => (h.2 _ hp.1.2.1).liftChange⟩

theorem liftPartial_mem_degreeGroupoid (K : Set ℝ)
    {τ : OpenPartialHomeomorph (SignedModel (univ : Set (Fin j → ℝ)))
      (SignedModel (univ : Set (Fin j → ℝ)))} (h : τ ∈ degreeGroupoid univ) :
    liftPartial K τ ∈ degreeGroupoid (lastIn j K) :=
  ⟨fun _ hp => (h.1 _ hp.2.1.1).liftChange, fun _ hp => (h.2 _ hp.1.2.1).liftChange⟩

/-- The map of `ℝ^(j+1)` applying `φ` to the last coordinate. -/
def mapLast (j : ℕ) (φ : ℝ → ℝ) : (Fin (j + 1) → ℝ) → Fin (j + 1) → ℝ :=
  snocEquiv j ∘ Prod.map id φ ∘ (snocEquiv j).symm

theorem mapLast_last (j : ℕ) (φ : ℝ → ℝ) (z : Fin (j + 1) → ℝ) :
    mapLast j φ z (Fin.last j) = φ (z (Fin.last j)) := by
  simp [mapLast, snocEquiv_apply, snocEquiv_symm_apply]

theorem mapLast_mapLast (j : ℕ) (φ ψ : ℝ → ℝ) (z : Fin (j + 1) → ℝ) :
    mapLast j φ (mapLast j ψ z) = mapLast j (φ ∘ ψ) z := by
  simp [mapLast, Prod.map]

theorem mapLast_eq_self (j : ℕ) {φ : ℝ → ℝ} {z : Fin (j + 1) → ℝ}
    (h : φ (z (Fin.last j)) = z (Fin.last j)) : mapLast j φ z = z := by
  simp [mapLast, snocEquiv_apply, snocEquiv_symm_apply, h, Fin.snoc_init_self]

theorem det_prodMap (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ) (B : ℝ →L[ℝ] ℝ) :
    ((snocEquiv j : ((Fin j → ℝ) × ℝ) →L[ℝ] Fin (j + 1) → ℝ) ∘L (A.prodMap B) ∘L
      ((snocEquiv j).symm : (Fin (j + 1) → ℝ) →L[ℝ] (Fin j → ℝ) × ℝ)).det = A.det * B 1 := by
  have h := LinearMap.det_conj ((A : (Fin j → ℝ) →ₗ[ℝ] Fin j → ℝ).prodMap
    (B : ℝ →ₗ[ℝ] ℝ)) (snocEquiv j).toLinearEquiv
  rw [LinearMap.det_prodMap, LinearMap.det_ring] at h
  exact h

theorem hasFDerivAt_mapLast {φ : ℝ → ℝ} {z : Fin (j + 1) → ℝ}
    (h : DifferentiableAt ℝ φ (z (Fin.last j))) :
    HasFDerivAt (mapLast j φ)
      ((snocEquiv j : ((Fin j → ℝ) × ℝ) →L[ℝ] Fin (j + 1) → ℝ) ∘L
        ((ContinuousLinearMap.id ℝ _).prodMap (fderiv ℝ φ (z (Fin.last j)))) ∘L
        ((snocEquiv j).symm : (Fin (j + 1) → ℝ) →L[ℝ] (Fin j → ℝ) × ℝ)) z :=
  (snocEquiv j).hasFDerivAt.comp z (((hasFDerivAt_id (𝕜 := ℝ) _).prodMap
    ((snocEquiv j).symm z) h.hasFDerivAt).comp z (snocEquiv j).symm.hasFDerivAt)

/-- A change of the last coordinate by a smooth map `φ` is a smooth change of signed coordinates
when the signs account for the sign of the derivative. -/
theorem isSmoothChangeAt_of_mapLast {K K' : Set ℝ} {σ : ℤˣ} {φ : ℝ → ℝ}
    {f : SignedModel (lastIn j K) → SignedModel (lastIn j K')} {p : SignedModel (lastIn j K)}
    (hf : ∀ᶠ q in 𝓝 p, (f q).1 = q.1 ∧ ((f q).2 : Fin (j + 1) → ℝ) = mapLast j φ q.2)
    (hφ : ContDiffAt ℝ ∞ φ (p.2.1 (Fin.last j)))
    (hd : 0 < sign σ * deriv φ (p.2.1 (Fin.last j)))
    (hK : p.2.1 (Fin.last j) ∈ interior K ↔ φ (p.2.1 (Fin.last j)) ∈ interior K') :
    IsSmoothChangeAt σ f p := by
  refine ⟨?_, mapLast j φ, ?_, ?_, ?_⟩
  · unfold KeepsInterior
    rw [interior_lastIn, interior_lastIn]
    simpa [lastIn, hf.self_of_nhds.2, mapLast_last] using hK
  · filter_upwards [hf, continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq hq'
    exact ⟨by rw [hq.1, hf.self_of_nhds.1]; exact hq', hq.2⟩
  · exact (snocEquiv j).contDiff.contDiffAt.comp _
      (((contDiffAt_id (n := ∞)).prodMap' hφ).comp (p.2 : Fin (j + 1) → ℝ)
        (snocEquiv j).symm.contDiff.contDiffAt)
  · rw [(hasFDerivAt_mapLast (hφ.differentiableAt (by simp))).fderiv, det_prodMap]
    have h1 : p.1 * (f p).1 = 1 := by rw [hf.self_of_nhds.1, Int.units_mul_self]
    simpa [h1, sign_one, ContinuousLinearMap.det, fderiv_apply_one_eq_deriv] using hd

/-- The map of the models identifying `ℝ^j` with the interior of its half space: the exponential
in the last coordinate. -/
def interiorChange : (j : ℕ) → OpenPartialHomeomorph (SignedModel (univ : Set (Fin j → ℝ)))
    (SignedModel (halfSpace j))
  | 0 => OpenPartialHomeomorph.refl _
  | j + 1 =>
    { toFun := fun p => (p.1, ⟨mapLast j Real.exp p.2, by
        show mapLast j Real.exp p.2 (Fin.last j) ∈ Ici (0 : ℝ)
        rw [mapLast_last]
        exact (Real.exp_pos _).le⟩)
      invFun := fun p => (p.1, ⟨mapLast j Real.log p.2, trivial⟩)
      source := univ
      target := {q | 0 < (q.2 : Fin (j + 1) → ℝ) (Fin.last j)}
      map_source' := fun p _ => by
        show 0 < mapLast j Real.exp p.2 (Fin.last j)
        rw [mapLast_last]
        exact Real.exp_pos _
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => Prod.ext rfl (Subtype.ext (by
        change mapLast j Real.log (mapLast j Real.exp p.2) = p.2
        rw [mapLast_mapLast, mapLast_eq_self]
        simp))
      right_inv' := fun q hq => Prod.ext rfl (Subtype.ext (by
        change mapLast j Real.exp (mapLast j Real.log q.2) = q.2
        rw [mapLast_mapLast, mapLast_eq_self]
        exact Real.exp_log hq))
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const
        ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))
      continuousOn_toFun := by
        unfold mapLast
        fun_prop
      continuousOn_invFun := by
        refine continuousOn_fst.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
        have hc : Continuous fun q : SignedModel (halfSpace (j + 1)) => (snocEquiv j).symm q.2 :=
          (snocEquiv j).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
        exact (snocEquiv j).continuous.comp_continuousOn ((continuous_fst.comp hc).continuousOn.prodMk
          (Real.continuousOn_log.comp (continuous_snd.comp hc).continuousOn fun q hq => ne_of_gt hq)) }

theorem interiorChange_source (j : ℕ) : (interiorChange j).source = univ := by
  cases j <;> rfl

theorem isSmoothChangeAt_interiorChange : ∀ (j : ℕ) (p : SignedModel (univ : Set (Fin j → ℝ))),
    IsSmoothChangeAt 1 (interiorChange j) p
  | 0, p => IsSmoothChangeAt.id p
  | j + 1, p => by
    refine isSmoothChangeAt_of_mapLast (K := univ) (K' := Ici 0) (φ := Real.exp)
      (f := interiorChange (j + 1))
      (Eventually.of_forall fun q => ⟨rfl, rfl⟩) Real.contDiff_exp.contDiffAt
      (by simp [sign_one, Real.exp_pos]) ?_
    simp [Real.exp_pos]

theorem isSmoothChangeAt_interiorChange_symm : ∀ (j : ℕ) (q : SignedModel (halfSpace j)),
    q ∈ (interiorChange j).target → IsSmoothChangeAt 1 (interiorChange j).symm q
  | 0, q, _ => IsSmoothChangeAt.id q
  | j + 1, q, hq => by
    have hq' : 0 < (q.2 : Fin (j + 1) → ℝ) (Fin.last j) := hq
    refine isSmoothChangeAt_of_mapLast (K := Ici 0) (K' := univ) (φ := Real.log)
      (f := (interiorChange (j + 1)).symm)
      (Eventually.of_forall fun q => ⟨rfl, rfl⟩) (Real.contDiffAt_log.2 hq'.ne')
      (by simp [sign_one, Real.deriv_log, hq']) ?_
    simp [hq']

end SignedModel

namespace MaximalAtlas

open SignedModel

variable {j : ℕ} {G : StructureGroupoid (SignedModel (univ : Set (Fin j → ℝ)))}
  {K : Set ℝ} {G' : StructureGroupoid (SignedModel (lastIn j K))} [ClosedUnderRestriction G']
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A chart of `X` times `K`, read in the model of one dimension more. -/
def prodChart (K : Set ℝ) (e : OpenPartialHomeomorph X (SignedModel (univ : Set (Fin j → ℝ)))) :
    OpenPartialHomeomorph (X × K) (SignedModel (lastIn j K)) :=
  e.prod (OpenPartialHomeomorph.refl K) ≫ₕ (prodModel j K).toOpenPartialHomeomorph

/-- The atlas of the product with `K`. -/
def prod (a : MaximalAtlas G X) (K : Set ℝ) {G' : StructureGroupoid (SignedModel (lastIn j K))}
    [ClosedUnderRestriction G'] (hG : ∀ τ ∈ G, liftPartial K τ ∈ G') :
    MaximalAtlas G' (X × K) :=
  generate (prodChart K '' a.charts)
    (fun x => by
      obtain ⟨e, he, hx⟩ := a.exists_mem_source x.1
      exact ⟨_, mem_image_of_mem _ he, ⟨hx, trivial⟩, trivial⟩)
    (by
      rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
      refine G'.mem_of_eventuallyEq fun p hp => ⟨_, hG _ (a.compatible e he e' he'), ?_, ?_⟩
      · exact ⟨trivial, ⟨⟨hp.1.2.1, hp.2.1.1⟩, trivial⟩, trivial⟩
      · exact Eventually.of_forall fun q => rfl)

theorem prodChart_mem_prod (a : MaximalAtlas G X) (hG : ∀ τ ∈ G, liftPartial K τ ∈ G')
    {e : OpenPartialHomeomorph X (SignedModel (univ : Set (Fin j → ℝ)))} (he : e ∈ a.charts) :
    prodChart K e ∈ (a.prod K hG).charts :=
  subset_generate _ _ (mem_image_of_mem _ he)

theorem IsIsoAt.prod {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}
    (h : IsIsoAt a b f x) (t : K) (hG : ∀ τ ∈ G, liftPartial K τ ∈ G') :
    IsIsoAt (a.prod K hG) (b.prod K hG) (Prod.map f id) (x, t) := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  refine ⟨_, subset_generate _ _ (mem_image_of_mem _ he), _,
    subset_generate _ _ (mem_image_of_mem _ he'), ⟨⟨hx, trivial⟩, trivial⟩,
    fun y hy => ⟨⟨hm hy.1.1, trivial⟩, trivial⟩, fun y hy => ?_⟩
  show (prodModel j K) (e' (f y.1), y.2) = (prodModel j K) (e y.1, y.2)
  rw [show e' (f y.1) = e y.1 from heq hy.1.1]

end MaximalAtlas
