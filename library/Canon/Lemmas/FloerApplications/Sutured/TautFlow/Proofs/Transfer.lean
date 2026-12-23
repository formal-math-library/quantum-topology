/-
Isolated flows pulled back along embeddings of neighbourhoods of the side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Transport
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Isolated flows pulled back along embeddings

An isolated flow sees only a neighbourhood of its side.  So an orientation preserving embedding
of a neighbourhood of the side of one manifold in another, carrying the side and the two
functions to those of the other, pulls an isolated flow back: the field and the height are the
pulled back ones, cut off outside the neighbourhood.

## Main definitions

* `FarFloer.Sutured.TautFlow.IsFieldPullback`
* `FarFloer.Sutured.TautFlow.pullbackFlow`

## Main results

* `FarFloer.Sutured.TautFlow.exists_sideFlow_of_embedding`
* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_embedding`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff
open Canon Canon.Sutured

namespace FarFloer.Sutured.TautFlow

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N M ∞}
  {h s : N → ℝ} {h' s' : M → ℝ}
  {X : N → EuclideanSpace ℝ (Fin 3)} {X' : M → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- If a partial diffeomorphism carries one field to a second, its inverse carries the second to
the first. -/
theorem mfderiv_symm_field (hf : ∀ x ∈ Φ.source, mfderiv (𝓡 3) (𝓡 3) Φ x (X x) = X' (Φ x))
    {y : M} (hy : y ∈ Φ.target) : mfderiv (𝓡 3) (𝓡 3) Φ.symm y (X' y) = X (Φ.symm y) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Φ.source, Φ x = y :=
    ⟨Φ.symm y, Φ.map_target hy, Φ.right_inv hy⟩
  rw [show Φ.symm (Φ x) = x from Φ.left_inv hx, ← hf x hx]
  have hd := mfderiv_comp x (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hx))
    (Φ.mdifferentiableAt (by simp) hx)
  have he : (Φ.symm : M → N) ∘ Φ =ᶠ[𝓝 x] id :=
    eventually_of_mem (Φ.open_source.mem_nhds hx) fun z hz => Φ.left_inv hz
  rw [he.mfderiv_eq, mfderiv_id] at hd
  exact (DFunLike.congr_fun hd (X x)).symm

/-- The inverse of a partial diffeomorphism that preserves orientation at a point preserves it at
the image. -/
theorem preservesAt_symm {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) M}
    {x : N} (hx : x ∈ Φ.source) (ho : o.PreservesAt o' Φ x) : o'.PreservesAt o Φ.symm (Φ x) :=
  ho.of_comp_right ((o.preservesAt_id x).congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_source.mem_nhds hx) fun _ hz => (Φ.left_inv hz).symm))
    (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hx)) (Φ.mdifferentiableAt (by simp) hx)

/-- A chart pulled back by a partial diffeomorphism that carries one field to another. -/
theorem exists_pullback_chart {o : Manifold.Orientation (𝓡 3) N}
    {o' : Manifold.Orientation (𝓡 3) M}
    (hf : ∀ x ∈ Φ.source, mfderiv (𝓡 3) (𝓡 3) Φ x (X x) = X' (Φ x)) {p : N} (hp : p ∈ Φ.source)
    (ho : o.PreservesAt o' Φ p) {e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hpe : Φ p ∈ e'.source) (h0 : e' (Φ p) = 0)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (Φ p))}
    (hb : ∀ k, mfderiv (𝓡 3) (𝓡 3) e' (Φ p) (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))
    (hbo : b.orientation = o'.toFun (Φ p)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
      (∃ b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b₀ k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b₀.orientation = o.toFun p) ∧
      (∀ x ∈ e.source, x ∈ Φ.source ∧ Φ x ∈ e'.source) ∧ (∀ x, e x = e' (Φ x)) ∧
      ∀ x ∈ e.source,
        mfderiv (𝓡 3) (𝓡 3) e x (X x) = mfderiv (𝓡 3) (𝓡 3) e' (Φ x) (X' (Φ x)) := by
  set e := Φ.toOpenPartialHomeomorph.trans e'
  have hmem : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas he).comp (Φ.contMDiffOn.mono fun x hx => hx.1)
        fun x hx => hx.2
    · exact Φ.symm.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun x hx => hx.1) fun x hx => hx.2
  have hd : ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e x =
      (mfderiv (𝓡 3) (𝓡 3) e' (Φ x)).comp (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x hx =>
    mfderiv_comp x (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e'.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      (Φ.mdifferentiableAt (by simp) hx.1)
  obtain ⟨A, hA, hAo⟩ := ho
  refine ⟨e, hmem, ⟨hp, hpe⟩, h0, ⟨b.map A.symm, fun k => ?_, ?_⟩, fun x hx => hx,
    fun x => rfl, fun x hx => ?_⟩
  · rw [Basis.map_apply, hd p ⟨hp, hpe⟩]
    refine Eq.trans ?_ (hb k)
    change mfderiv (𝓡 3) (𝓡 3) e' (Φ p) (mfderiv (𝓡 3) (𝓡 3) Φ p (A.symm (b k))) = _
    rw [← hA, LinearEquiv.apply_symm_apply]
  · have h1 : _root_.Orientation.map _ A (o.toFun p) = b.orientation := by
      rw [hbo, ← hAo]
      exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
    rw [Basis.orientation_map, ← h1, ← _root_.Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  · exact (DFunLike.congr_fun (hd x hx) (X x)).trans
      (congrArg (mfderiv (𝓡 3) (𝓡 3) e' (Φ x)) (hf x hx.1))

/-- A partial diffeomorphism whose source holds the side carries it, its function and a field to
those of a second side. -/
structure IsFieldPullback (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N M ∞) (h : N → ℝ) (h' : M → ℝ)
    (X : N → EuclideanSpace ℝ (Fin 3)) (X' : M → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The source holds the side. -/
  subset : {x | 0 ≤ h x} ⊆ Φ.source
  /-- The side goes onto the second side. -/
  image : {y | 0 ≤ h' y} = Φ '' {x | 0 ≤ h x}
  /-- The second function pulls back to the first. -/
  comp_eq : ∀ x ∈ Φ.source, h' (Φ x) = h x
  /-- The field goes to the second field. -/
  field : ∀ x ∈ Φ.source, mfderiv (𝓡 3) (𝓡 3) Φ x (X x) = X' (Φ x)

namespace IsFieldPullback

variable (hP : IsFieldPullback Φ h h' X X')
include hP

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- A point of the second side comes from one of the first with the same value. -/
theorem exists_of_nonneg {y : M} (hy : 0 ≤ h' y) :
    ∃ x ∈ Φ.source, h x = h' y ∧ Φ x = y := by
  obtain ⟨x, hx, rfl⟩ := hP.image.subset hy
  exact ⟨x, hP.subset hx, (hP.comp_eq x (hP.subset hx)).symm, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The second side lies in the target. -/
theorem mem_target {y : M} (hy : 0 ≤ h' y) : y ∈ Φ.target := by
  obtain ⟨x, hx, -, rfl⟩ := hP.exists_of_nonneg hy
  exact Φ.map_source hx

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The inverse brings the second function back. -/
theorem apply_symm {y : M} (hy : 0 ≤ h' y) : h (Φ.symm y) = h' y := by
  obtain ⟨x, hx, hxy, rfl⟩ := hP.exists_of_nonneg hy
  rwa [show Φ.symm (Φ x) = x from Φ.left_inv hx]

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The points on half orbits that tend to a point inside the open side go onto those of the
image of the point. -/
theorem image_orbits (J : Set ℝ) (l : Filter ℝ) (h0 : (0 : ℝ) ∈ J) {p : N} (hp : p ∈ Φ.source) :
    Φ '' {x | ∃ c : ℝ → N, IsMIntegralCurveOn (I := 𝓡 3) c (fun z => X z) J ∧
        (∀ t ∈ J, 0 < h (c t)) ∧ c 0 = x ∧ Tendsto c l (𝓝 p)} =
      {y | ∃ c : ℝ → M, IsMIntegralCurveOn (I := 𝓡 3) c (fun z => X' z) J ∧
        (∀ t ∈ J, 0 < h' (c t)) ∧ c 0 = y ∧ Tendsto c l (𝓝 (Φ p))} := by
  ext y
  constructor
  · rintro ⟨x, ⟨c, hc, hpos, rfl, hlim⟩, rfl⟩
    have hmem : ∀ t ∈ J, c t ∈ Φ.source := fun t ht => hP.subset (hpos t ht).le
    refine ⟨Φ ∘ c, fun t ht => ?_, fun t ht => (hP.comp_eq _ (hmem t ht)).symm ▸ hpos t ht, rfl,
      ((Φ.mdifferentiableAt (by simp) hp).continuousAt.tendsto).comp hlim⟩
    refine ((Φ.mdifferentiableAt (by simp) (hmem t ht)).hasMFDerivAt.comp_hasMFDerivWithinAt t
      (hc t ht)).congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
    refine ((mfderiv (𝓡 3) (𝓡 3) Φ (c t)).map_smul r (X (c t))).trans ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v) (hP.field _ (hmem t ht))
  · rintro ⟨c, hc, hpos, rfl, hlim⟩
    have hmem : ∀ t ∈ J, c t ∈ Φ.target := fun t ht => hP.mem_target (hpos t ht).le
    refine ⟨Φ.symm (c 0), ⟨Φ.symm ∘ c, fun t ht => ?_,
      fun t ht => (hP.apply_symm (hpos t ht).le).symm ▸ hpos t ht, rfl, ?_⟩, ?_⟩
    · refine ((Φ.symm.mdifferentiableAt (by simp)
        (hmem t ht)).hasMFDerivAt.comp_hasMFDerivWithinAt t (hc t ht)).congr_mfderiv
        (ContinuousLinearMap.ext fun (r : ℝ) => ?_)
      refine ((mfderiv (𝓡 3) (𝓡 3) Φ.symm (c t)).map_smul r (X' (c t))).trans ?_
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v)
        (mfderiv_symm_field hP.field (hmem t ht))
    · have h1 := (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hp)).continuousAt.tendsto
      rw [show Φ.symm (Φ p) = p from Φ.left_inv hp] at h1
      exact h1.comp hlim
    · exact Φ.right_inv (hmem 0 h0)

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The disc out of a point goes onto that out of its image. -/
theorem unstableIn_eq {p : N} (hp : p ∈ Φ.source) :
    unstableIn h' X' (Φ p) = Φ '' unstableIn h X p :=
  (hP.image_orbits (Iic 0) atBot self_mem_Iic hp).symm

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The disc into a point goes onto that into its image. -/
theorem stableIn_eq {p : N} (hp : p ∈ Φ.source) :
    stableIn h' X' (Φ p) = Φ '' stableIn h X p :=
  (hP.image_orbits (Ici 0) atTop self_mem_Ici hp).symm

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The disc out of a point lies in the source. -/
theorem unstableIn_subset (p : N) : unstableIn h X p ⊆ Φ.source := by
  rintro x ⟨c, -, hpos, rfl, -⟩
  exact hP.subset (hpos 0 self_mem_Iic).le

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The disc into a point lies in the source. -/
theorem stableIn_subset (p : N) : stableIn h X p ⊆ Φ.source := by
  rintro x ⟨c, -, hpos, rfl, -⟩
  exact hP.subset (hpos 0 self_mem_Ici).le

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The disc out of the preimage of a point of the second side consists of the points that go
into the disc out of the point. -/
theorem mem_unstableIn_iff {x : N} {q : M} (hx : x ∈ Φ.source) (hq : 0 ≤ h' q) :
    x ∈ unstableIn h X (Φ.symm q) ↔ Φ x ∈ unstableIn h' X' q := by
  have hq' := hP.mem_target hq
  have h1 : unstableIn h' X' q = Φ '' unstableIn h X (Φ.symm q) :=
    (congrArg (unstableIn h' X') (Φ.right_inv hq')).symm.trans (hP.unstableIn_eq (Φ.map_target hq'))
  rw [h1]
  exact (Φ.toPartialEquiv.injOn.mem_image_iff (hP.unstableIn_subset _) hx).symm

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The disc into the preimage of a point of the second side consists of the points that go
into the disc into the point. -/
theorem mem_stableIn_iff {x : N} {q : M} (hx : x ∈ Φ.source) (hq : 0 ≤ h' q) :
    x ∈ stableIn h X (Φ.symm q) ↔ Φ x ∈ stableIn h' X' q := by
  have hq' := hP.mem_target hq
  have h1 : stableIn h' X' q = Φ '' stableIn h X (Φ.symm q) :=
    (congrArg (stableIn h' X') (Φ.right_inv hq')).symm.trans (hP.stableIn_eq (Φ.map_target hq'))
  rw [h1]
  exact (Φ.toPartialEquiv.injOn.mem_image_iff (hP.stableIn_subset _) hx).symm

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- The rate of a pulled back function is that of the function. -/
theorem rateAlong_eq {u : N → ℝ} {u' : M → ℝ} (hu : ∀ z ∈ Φ.source, u' (Φ z) = u z) {x : N}
    (hx : x ∈ Φ.source) : rateAlong X u x = rateAlong X' u' (Φ x) := by
  have he : u =ᶠ[𝓝 x] u' ∘ Φ :=
    eventually_of_mem (Φ.open_source.mem_nhds hx) fun z hz => (hu z hz).symm
  have hxf := hP.field x hx
  unfold rateAlong
  rw [he.mfderiv_eq, ← hxf]
  by_cases hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u' (Φ x)
  · exact DFunLike.congr_fun (mfderiv_comp x hd (Φ.mdifferentiableAt (by simp) hx)) (X x)
  · have hd' : ¬ MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (u' ∘ Φ) x := fun hc => hd <| by
      have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ((u' ∘ Φ) ∘ Φ.symm) (Φ x) :=
        (show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (u' ∘ Φ) (Φ.symm (Φ x)) by
          rwa [show Φ.symm (Φ x) = x from Φ.left_inv hx]).comp (Φ x)
          (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hx))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx)] with z hz
      exact congrArg u' (Φ.right_inv hz).symm
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
    rfl

end IsFieldPullback

variable {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) M}
  (F : SideFlow o' h' s') (hP : IsFieldPullback Φ h h' X F.field)
  (ho : ∀ x ∈ Φ.source, o.PreservesAt o' Φ x) (hs : ∀ x ∈ Φ.source, s' (Φ x) = s x)
  (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
  {H : N → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
  (hHeq : ∀ x ∈ Φ.source, F.height (Φ x) = H x)
  (hcut : ∀ c' : M → ℝ, Continuous c' →
    ∃ c : N → ℝ, Continuous c ∧ ∀ x ∈ Φ.source, c x = c' (Φ x))

/-- The flow across the first side whose zeros are the preimages of those of a flow across the
second. -/
def pullbackFlow : SideFlow o h s where
  field := X
  height := H
  size := F.size
  low := Φ.symm ∘ F.low
  high := Φ.symm ∘ F.high
  contMDiff_field := hX
  contMDiff_height := hH
  injective := by
    have htg : ∀ a, Sum.elim F.low F.high a ∈ Φ.target := by
      rintro (i | i)
      exacts [hP.mem_target (F.low_zero i).1.le, hP.mem_target (F.high_zero i).1.le]
    rw [← Sum.comp_elim]
    exact fun a b hab => F.injective (Φ.toPartialEquiv.symm.injOn (htg a) (htg b) hab)
  low_zero i := by
    obtain ⟨h1, h2, h3⟩ := F.low_zero i
    have ht := hP.mem_target h1.le
    refine ⟨(hP.apply_symm h1.le).symm ▸ h1, h2.map (e := Φ.symm) Φ.open_target ht
      (Φ.symm.isLocalDiffeomorphAt _ _ _ ht) fun y hy => (mfderiv_symm_field hP.field hy).symm, ?_⟩
    exact (hHeq _ (Φ.map_target ht)).symm.trans_lt
      ((congrArg F.height (Φ.right_inv ht)).trans_lt h3)
  high_zero j := by
    obtain ⟨h1, h2, h3⟩ := F.high_zero j
    have ht := hP.mem_target h1.le
    refine ⟨(hP.apply_symm h1.le).symm ▸ h1, h2.map (e := Φ.symm) Φ.open_target ht
      (Φ.symm.isLocalDiffeomorphAt _ _ _ ht) fun y hy => (mfderiv_symm_field hP.field hy).symm, ?_⟩
    exact (h3.trans_eq (congrArg F.height (Φ.right_inv ht)).symm).trans_eq
      (hHeq _ (Φ.map_target ht))
  zeros x hx h0 := by
    have hs := hP.subset hx
    have h1 : F.field (Φ x) = 0 := by
      rw [← hP.field x hs, show X x = 0 from h0]
      exact map_zero _
    rcases F.zeros (Φ x) (by rwa [hP.comp_eq x hs]) h1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact .inl ⟨i, (congrArg Φ.symm hi).trans (Φ.left_inv hs)⟩
    · exact .inr ⟨j, (congrArg Φ.symm hj).trans (Φ.left_inv hs)⟩
  increases x hx h0 := by
    have hs := hP.subset hx
    rw [hP.rateAlong_eq hHeq hs]
    refine F.increases (Φ x) (by rwa [hP.comp_eq x hs]) fun h1 => h0 ?_
    refine (bijective_differential (Φ.isLocalDiffeomorphAt _ _ _ hs) (by simp)).1 ?_
    exact ((hP.field x hs).trans h1).trans (map_zero _).symm
  rate_edge := by
    obtain ⟨c', hc', hedge⟩ := F.rate_edge
    obtain ⟨c, hc, hceq⟩ := hcut c' hc'
    refine ⟨c, hc, fun x hx => ?_⟩
    have hx' := hP.subset hx.ge
    rw [hceq x hx', hP.rateAlong_eq hP.comp_eq hx', ← hs x hx']
    exact hedge _ (by rwa [hP.comp_eq x hx'])
  rate_sign x hx hsx := by
    have hx' := hP.subset hx.ge
    rw [hP.rateAlong_eq hs hx']
    exact F.rate_sign _ (by rwa [hP.comp_eq x hx']) (by rwa [hs x hx'])
  height_edge x hx := by
    have hx' := hP.subset hx.ge
    rw [← hHeq x hx', ← hs x hx']
    exact F.height_edge _ (by rwa [hP.comp_eq x hx'])
  no_low_low i k hik := disjoint_left.2 fun x hxu hxs => by
    have hx := hP.unstableIn_subset _ hxu
    exact disjoint_left.1 (F.no_low_low i k hik)
      ((hP.mem_unstableIn_iff hx (F.low_zero i).1.le).1 hxu)
      ((hP.mem_stableIn_iff hx (F.low_zero k).1.le).1 hxs)
  no_high_high j k hjk := disjoint_left.2 fun x hxu hxs => by
    have hx := hP.unstableIn_subset _ hxu
    exact disjoint_left.1 (F.no_high_high j k hjk)
      ((hP.mem_unstableIn_iff hx (F.high_zero j).1.le).1 hxu)
      ((hP.mem_stableIn_iff hx (F.high_zero k).1.le).1 hxs)
  transverse i j p hp := by
    have hpS := hP.unstableIn_subset _ hp.1
    obtain ⟨e', he, hpe, h0, ⟨b, hb, hbo⟩, hfl, hdisc⟩ := F.transverse i j (Φ p)
      ⟨(hP.mem_unstableIn_iff hpS (F.low_zero i).1.le).1 hp.1,
        (hP.mem_stableIn_iff hpS (F.high_zero j).1.le).1 hp.2⟩
    obtain ⟨e, he₀, hpe₀, h0₀, hb₀, hsrc, hval, hdf⟩ :=
      exists_pullback_chart hP.field hpS (ho p hpS) he hpe h0 hb hbo
    refine ⟨e, he₀, hpe₀, h0₀, hb₀, fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨hqS, hqe⟩ := hsrc q hq
      exact ⟨hP.comp_eq q hqS ▸ (hfl _ hqe).1, (hdf q hq).trans (hfl _ hqe).2⟩
    · obtain ⟨hqS, hqe⟩ := hsrc q hq
      simp only [Function.comp_apply, hval, hP.mem_unstableIn_iff hqS (F.low_zero _).1.le,
        hP.mem_stableIn_iff hqS (F.high_zero _).1.le]
      exact hdisc _ hqe

namespace pullbackFlow

/-- The connections go onto those of the second flow. -/
theorem image_connection (i j : Fin F.size) :
    Φ '' (pullbackFlow F hP ho hs hX hH hHeq hcut).connection i j = F.connection i j := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxS := hP.unstableIn_subset _ hx.1
    exact ⟨(hP.mem_unstableIn_iff hxS (F.low_zero i).1.le).1 hx.1,
      (hP.mem_stableIn_iff hxS (F.high_zero j).1.le).1 hx.2⟩
  · rintro ⟨hu, hv⟩
    obtain ⟨c, -, hpos, hc0, -⟩ := id hu
    obtain ⟨x, hxS, -, hxy⟩ := hP.exists_of_nonneg (hpos 0 self_mem_Iic).le
    rw [hc0] at hxy
    subst hxy
    exact ⟨x, ⟨(hP.mem_unstableIn_iff hxS (F.low_zero i).1.le).2 hu,
      (hP.mem_stableIn_iff hxS (F.high_zero j).1.le).2 hv⟩, rfl⟩

/-- The regular points go onto those of the second flow. -/
theorem image_regular : Φ '' (pullbackFlow F hP ho hs hX hH hHeq hcut).regular = F.regular := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxS := hP.subset (show 0 ≤ h x from le_of_lt hx.1)
    refine ⟨hx.1.trans_eq (hP.comp_eq x hxS).symm, fun hm => hx.2 ?_⟩
    simpa only [pullbackFlow, Function.comp_apply, mem_union, mem_iUnion,
      hP.mem_unstableIn_iff hxS (F.low_zero _).1.le, hP.mem_stableIn_iff hxS (F.low_zero _).1.le,
      hP.mem_unstableIn_iff hxS (F.high_zero _).1.le,
      hP.mem_stableIn_iff hxS (F.high_zero _).1.le] using hm
  · rintro ⟨hy, hm⟩
    obtain ⟨x, hxS, hxy, rfl⟩ := hP.exists_of_nonneg (le_of_lt hy)
    refine ⟨x, ⟨lt_of_lt_of_eq hy hxy.symm, fun hm' => hm ?_⟩, rfl⟩
    simpa only [pullbackFlow, Function.comp_apply, mem_union, mem_iUnion,
      hP.mem_unstableIn_iff hxS (F.low_zero _).1.le, hP.mem_stableIn_iff hxS (F.low_zero _).1.le,
      hP.mem_unstableIn_iff hxS (F.high_zero _).1.le,
      hP.mem_stableIn_iff hxS (F.high_zero _).1.le] using hm'

/-- The connections lie in the source. -/
theorem connection_subset (i j : Fin F.size) :
    (pullbackFlow F hP ho hs hX hH hHeq hcut).connection i j ⊆ Φ.source :=
  inter_subset_left.trans (hP.unstableIn_subset _)

/-- The regular points lie in the source. -/
theorem regular_subset : (pullbackFlow F hP ho hs hX hH hHeq hcut).regular ⊆ Φ.source := fun x hx =>
  hP.subset (show 0 ≤ h x from le_of_lt hx.1)

/-- A component of a connection goes onto one of the second flow. -/
theorem image_component {i j : Fin F.size} {p : N}
    (hp : p ∈ (pullbackFlow F hP ho hs hX hH hHeq hcut).connection i j) :
    Φ '' connectedComponentIn ((pullbackFlow F hP ho hs hX hH hHeq hcut).connection i j) p =
      connectedComponentIn (F.connection i j) (Φ p) := by
  have himg := image_connection F hP ho hs hX hH hHeq hcut i j
  have hsub := connection_subset F hP ho hs hX hH hHeq hcut i j
  refine Subset.antisymm ?_ fun y hy => ?_
  · rw [← himg]
    exact (Φ.contMDiffOn.continuousOn.mono hsub).image_connectedComponentIn_subset hp
  · have hb : Φ.symm '' F.connection i j =
        (pullbackFlow F hP ho hs hX hH hHeq hcut).connection i j := by
      rw [← himg]
      exact Φ.toPartialEquiv.symm_image_image_of_subset_source hsub
    have htg : F.connection i j ⊆ Φ.target := by
      rw [← himg]
      rintro _ ⟨x, hx, rfl⟩
      exact Φ.map_source (hsub hx)
    have hpF : Φ p ∈ F.connection i j := himg ▸ mem_image_of_mem Φ hp
    have hy' := ((Φ.symm.contMDiffOn.continuousOn.mono htg).image_connectedComponentIn_subset hpF)
      (mem_image_of_mem _ hy)
    rw [hb, show Φ.symm (Φ p) = p from Φ.left_inv (hsub hp)] at hy'
    exact ⟨_, hy', Φ.right_inv (htg (connectedComponentIn_subset _ _ hy))⟩

/-- States go to states. -/
theorem isState_image {x : Set N} (hx : (pullbackFlow F hP ho hs hX hH hHeq hcut).IsState x) :
    F.IsState (Φ '' x) := by
  obtain ⟨σ, p, hp, rfl⟩ := hx
  refine ⟨σ, Φ ∘ p, fun i => image_connection F hP ho hs hX hH hHeq hcut i (σ i) ▸
    mem_image_of_mem Φ (hp i), ?_⟩
  rw [image_iUnion]
  exact iUnion_congr fun i => image_component F hP ho hs hX hH hHeq hcut (hp i)

/-- States lie in the source. -/
theorem subset_source_of_isState {x : Set N}
    (hx : (pullbackFlow F hP ho hs hX hH hHeq hcut).IsState x) : x ⊆ Φ.source := by
  obtain ⟨σ, p, -, rfl⟩ := hx
  exact iUnion_subset fun i => (connectedComponentIn_subset _ _).trans
    (connection_subset F hP ho hs hX hH hHeq hcut i (σ i))

/-- Every state of the second flow is the image of a state. -/
theorem exists_isState {y : Set M} (hy : F.IsState y) :
    ∃ x : Set N, (pullbackFlow F hP ho hs hX hH hHeq hcut).IsState x ∧ Φ '' x = y := by
  obtain ⟨σ, q, hq, rfl⟩ := hy
  have hmem : ∀ i, ∃ p ∈ (pullbackFlow F hP ho hs hX hH hHeq hcut).connection i (σ i),
      Φ p = q i := fun i => by
    exact (image_connection F hP ho hs hX hH hHeq hcut i (σ i)).symm.subset (hq i)
  choose p hp hpq using hmem
  refine ⟨_, ⟨σ, p, hp, rfl⟩, ?_⟩
  rw [image_iUnion]
  exact iUnion_congr fun i =>
    (image_component F hP ho hs hX hH hHeq hcut (hp i)).trans (by rw [hpq])

/-- A domain goes to one of the second flow. -/
theorem isDomain_image {x y : Set N} (hx : x ⊆ Φ.source) (hy : y ⊆ Φ.source) {D : N → ℤ}
    (hD : (pullbackFlow F hP ho hs hX hH hHeq hcut).IsDomain x y D) :
    F.IsDomain (Φ '' x) (Φ '' y) (D ∘ Φ.symm) := by
  obtain ⟨hloc, hsut, hcor⟩ := hD
  have hR := image_regular F hP ho hs hX hH hHeq hcut
  have hRS := regular_subset F hP ho hs hX hH hHeq hcut
  have htend : ∀ z ∈ Φ.source, Tendsto Φ.symm (𝓝[F.regular] Φ z)
      (𝓝[(pullbackFlow F hP ho hs hX hH hHeq hcut).regular] z) :=
    fun z hz => by
      have h1 := (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hz)).continuousAt
      have h2 : MapsTo Φ.symm F.regular (pullbackFlow F hP ho hs hX hH hHeq hcut).regular := by
        rw [← hR]
        rintro _ ⟨w, hw, rfl⟩
        exact (show Φ.symm (Φ w) = w from Φ.left_inv (hRS hw)).symm ▸ hw
      have h3 := h1.continuousWithinAt.tendsto_nhdsWithin h2
      rwa [show Φ.symm (Φ z) = z from Φ.left_inv hz] at h3
  refine ⟨?_, fun q hq hq' => ?_, fun i j q hq => ?_⟩
  · rw [← hR]
    rintro _ ⟨z, hz, rfl⟩
    rw [hR]
    have h4 := (htend z (hRS hz)).eventually (hloc z hz)
    simpa only [Function.comp_apply, show Φ.symm (Φ z) = z from Φ.left_inv (hRS hz)] using h4
  · obtain ⟨z, hzS, hzh, rfl⟩ := hP.exists_of_nonneg hq.ge
    exact (htend z hzS).eventually (hsut z (hzh.trans hq) ((hs z hzS).symm.trans hq'))
  · have hq0 : 0 ≤ h' q := by
      obtain ⟨c, -, hpos, rfl, -⟩ := hq.1
      exact (hpos 0 self_mem_Iic).le
    have hqt := hP.mem_target hq0
    have hzS : Φ.symm q ∈ Φ.source := Φ.map_target hqt
    have hqz : Φ (Φ.symm q) = q := Φ.right_inv hqt
    have hz : Φ.symm q ∈ (pullbackFlow F hP ho hs hX hH hHeq hcut).connection i j :=
      ⟨(hP.mem_unstableIn_iff hzS (F.low_zero i).1.le).2 (hqz.symm ▸ hq.1),
        (hP.mem_stableIn_iff hzS (F.high_zero j).1.le).2 (hqz.symm ▸ hq.2)⟩
    obtain ⟨e, he, hze, h0, ⟨b, hb, hbo⟩, hfl, v, hv, hsum⟩ := hcor i j _ hz
    have hoq : o'.PreservesAt o Φ.symm q := by
      have hoz := preservesAt_symm hzS (ho _ hzS)
      rwa [hqz] at hoz
    obtain ⟨e', he', hqe', h0', hb', hsrc, hval, hdf⟩ := exists_pullback_chart (Φ := Φ.symm)
      (X := F.field) (X' := X) (fun w hw => mfderiv_symm_field hP.field hw) hqt hoq he hze h0 hb hbo
    have hback : ∀ w ∈ Φ.target, Φ (Φ.symm w) = w := fun w hw => Φ.right_inv hw
    refine ⟨e', he', hqe', h0', hb', fun w hw => ?_, v, fun w hw h0w h1w => ?_, ?_⟩
    · obtain ⟨hwt, hwe⟩ := hsrc w hw
      obtain ⟨h1, h2, h3⟩ := hfl _ hwe
      have h2' := (hP.mem_unstableIn_iff (x := Φ.symm w) (Φ.map_target hwt)
        (F.low_zero i).1.le).symm.trans h2
      have h3' := (hP.mem_stableIn_iff (x := Φ.symm w) (Φ.map_target hwt)
        (F.high_zero j).1.le).symm.trans h3
      rw [hback w hwt] at h2' h3'
      exact ⟨(hdf w hw).trans h1, by rw [hval]; exact h2', by rw [hval]; exact h3'⟩
    · obtain ⟨hwt, hwe⟩ := hsrc w hw.1
      obtain ⟨z, hzR, rfl⟩ := hR.symm.subset hw.2
      rw [hval] at h0w h1w ⊢
      exact hv _ ⟨hwe, (show Φ.symm (Φ z) = z from Φ.left_inv (hRS hzR)).symm ▸ hzR⟩ h0w h1w
    · have hmem : ∀ S : Set N, S ⊆ Φ.source → (q ∈ Φ '' S ↔ Φ.symm q ∈ S) := fun S hS => by
        conv_lhs => rw [← hqz]
        exact Φ.toPartialEquiv.injOn.mem_image_iff hS hzS
      rw [hsum]
      classical
      exact congrArg₂ (· - ·) (if_congr (hmem x hx).symm rfl rfl)
        (if_congr (hmem y hy).symm rfl rfl)

end pullbackFlow

/-- **Flows pulled back along an embedding.** Along an orientation preserving embedding of a
neighbourhood of the side a flow pulls back to one whose states go onto its states and whose
non-negative domains that are not zero go to such domains. -/
theorem exists_sideFlow_of_embedding [T2Space N] [SigmaCompactSpace N] [Nonempty N]
    (hh : Continuous h) {U : Set N} (hU : IsOpen U) {f : N → M} (hi : InjOn f U)
    (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : ∀ x ∈ U, o.PreservesAt o' f x) (hsub : {x | 0 ≤ h x} ⊆ U)
    (himage : {y | 0 ≤ h' y} = f '' {x | 0 ≤ h x})
    (heq : ∀ᶠ x in 𝓝ˢ {x | 0 ≤ h x}, h' (f x) = h x ∧ s' (f x) = s x)
    (F : SideFlow o' h' s') :
    ∃ F₀ : SideFlow o h s, (∀ x, F₀.IsState x → x ⊆ U ∧ F.IsState (f '' x)) ∧
      (∀ y, F.IsState y → ∃ x, F₀.IsState x ∧ f '' x = y) ∧
      ∀ x y D, F₀.IsState x → F₀.IsState y → F₀.IsDomain x y D →
        (∀ q ∈ F₀.regular, 0 ≤ D q) → (∃ q ∈ F₀.regular, D q ≠ 0) →
          ∃ D' : M → ℤ, F.IsDomain (f '' x) (f '' y) D' ∧ (∀ q ∈ F.regular, 0 ≤ D' q) ∧
            ∃ q ∈ F.regular, D' q ≠ 0 := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨V, hVo, hsV, hV⟩ := eventually_nhdsSet_iff_exists.1 heq
  set S := {x | 0 ≤ h x}
  have hS : IsClosed S := isClosed_le continuous_const hh
  obtain ⟨T, hTo, hST, hT⟩ := normal_exists_closure_subset hS (hVo.inter hU)
    (subset_inter hsV hsub)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 3) hS (t := closure T) (hST.trans (interior_maximal subset_closure hTo))
  have hsupp : tsupport χ ⊆ V ∩ U :=
    (closure_minimal (fun x (hx : χ x ≠ 0) => by_contra fun hn => hx (hχ0 x hn))
      isClosed_closure).trans hT
  obtain ⟨W, hWo, hSW, hW⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  obtain ⟨Φ, hΦs, -, hΦf⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (U := W ∩ (V ∩ U)) (fun x hx => hd x hx.2.2) (hi.mono fun x hx => hx.2.2)
    (hWo.inter (hVo.inter hU))
  have hinv : ∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible := fun x hx =>
    ⟨(hd x hx).mfderivToContinuousLinearEquiv (by simp),
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hd x hx) (by simp)⟩
  let P : ∀ x : N, TangentSpace (𝓡 3) x :=
    VectorField.mpullback (𝓡 3) (𝓡 3) f (fun y => F.field y)
  let X : N → EuclideanSpace ℝ (Fin 3) := fun x => χ x • P x
  have hXs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N) := by
    refine ContMDiffOn.smul_section_of_tsupport (ψ := χ) (s := P) χ.contMDiff.contMDiffOn
      (hVo.inter hU) hsupp fun x hx => ?_
    exact (ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (F.contMDiff_field (f x))
      (hd x hx.2).contMDiffAt (hinv x hx.2) (by simp)).contMDiffWithinAt
  have hP : IsFieldPullback Φ h h' X F.field := by
    refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hΦs]; exact fun x hx => ⟨hSW hx, hsV hx, hsub hx⟩
    · rw [hΦf]; exact himage
    · rw [hΦs] at hx; rw [hΦf]; exact (hV x hx.2.1).1
    · rw [hΦs] at hx; rw [hΦf]
      change mfderiv (𝓡 3) (𝓡 3) f x (χ x • P x) = _
      rw [hW x hx.1, one_smul]
      exact (hinv x hx.2.2).self_apply_inverse (F.field (f x))
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => χ x * F.height (f x) :=
    contMDiff_of_tsupport fun x hx => χ.contMDiff.contMDiffAt.mul
      (F.contMDiff_height.contMDiffAt.comp x
        (hd x (hsupp (tsupport_mul_subset_left hx)).2).contMDiffAt)
  have ho' : ∀ x ∈ Φ.source, o.PreservesAt o' Φ x := fun x hx => by
    rw [hΦs] at hx; rw [hΦf]; exact ho x hx.2.2
  have hs' : ∀ x ∈ Φ.source, s' (Φ x) = s x := fun x hx => by
    rw [hΦs] at hx; rw [hΦf]; exact (hV x hx.2.1).2
  have hHeq : ∀ x ∈ Φ.source, F.height (Φ x) = χ x * F.height (f x) := fun x hx => by
    rw [hΦs] at hx; rw [hΦf, hW x hx.1, one_mul]
  have hcut : ∀ c' : M → ℝ, Continuous c' →
      ∃ c : N → ℝ, Continuous c ∧ ∀ x ∈ Φ.source, c x = c' (Φ x) := fun c' hc' => by
    refine ⟨fun x => χ x * c' (f x), continuous_of_tsupport fun x hx => ?_, fun x hx => ?_⟩
    · exact χ.contMDiff.continuous.continuousAt.mul (hc'.continuousAt.comp
        (hd x (hsupp (tsupport_mul_subset_left hx)).2).contMDiffAt.continuousAt)
    · rw [hΦs] at hx; rw [hΦf]
      change χ x * c' (f x) = _
      rw [hW x hx.1, one_mul]
  have hUS : Φ.source ⊆ U := by
    rw [hΦs]
    exact fun x hx => hx.2.2
  have himg : ∀ x : Set N, f '' x = Φ '' x := fun x => by rw [hΦf]
  refine ⟨pullbackFlow F hP ho' hs' hXs hH hHeq hcut, fun x hx => ?_, fun y hy => ?_,
    fun x y D hx hy hD hnn hne => ⟨D ∘ Φ.symm, ?_, ?_, ?_⟩⟩
  · exact ⟨(pullbackFlow.subset_source_of_isState F hP ho' hs' hXs hH hHeq hcut hx).trans hUS,
      himg x ▸ pullbackFlow.isState_image F hP ho' hs' hXs hH hHeq hcut hx⟩
  · simp only [himg]
    exact pullbackFlow.exists_isState F hP ho' hs' hXs hH hHeq hcut hy
  · rw [himg, himg]
    exact pullbackFlow.isDomain_image F hP ho' hs' hXs hH hHeq hcut
      (pullbackFlow.subset_source_of_isState F hP ho' hs' hXs hH hHeq hcut hx)
      (pullbackFlow.subset_source_of_isState F hP ho' hs' hXs hH hHeq hcut hy) hD
  all_goals
    have hR := pullbackFlow.image_regular F hP ho' hs' hXs hH hHeq hcut
    have hback : ∀ z ∈ (pullbackFlow F hP ho' hs' hXs hH hHeq hcut).regular,
        (D ∘ Φ.symm) (Φ z) = D z := fun z hz =>
      congrArg D (Φ.left_inv (pullbackFlow.regular_subset F hP ho' hs' hXs hH hHeq hcut hz))
    rw [← hR]
  · rintro _ ⟨z, hz, rfl⟩
    rw [hback z hz]
    exact hnn z hz
  · obtain ⟨z, hz, hz0⟩ := hne
    exact ⟨_, mem_image_of_mem Φ hz, hback z hz ▸ hz0⟩

/-- An isolated flow pulls back along an orientation preserving embedding of a neighbourhood of
the side. -/
theorem hasIsolatedFlow_of_embedding [T2Space N] [SigmaCompactSpace N] [Nonempty N]
    (hh : Continuous h) {U : Set N} (hU : IsOpen U) {f : N → M} (hi : InjOn f U)
    (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : ∀ x ∈ U, o.PreservesAt o' f x) (hsub : {x | 0 ≤ h x} ⊆ U)
    (himage : {y | 0 ≤ h' y} = f '' {x | 0 ≤ h x})
    (heq : ∀ᶠ x in 𝓝ˢ {x | 0 ≤ h x}, h' (f x) = h x ∧ s' (f x) = s x)
    (hflow : HasIsolatedFlow o' h' s') : HasIsolatedFlow o h s := by
  obtain ⟨F, x', hx'⟩ := hflow
  obtain ⟨F₀, hst, hsurj, hdom⟩ := exists_sideFlow_of_embedding hh hU hi hd ho hsub himage heq F
  obtain ⟨x, hx, rfl⟩ := hsurj x' hx'.1
  refine ⟨F₀, x, hx, fun y D hy hD hnn q hq => by_contra fun hne => ?_⟩
  rcases hD with hD | hD
  · obtain ⟨D', hD', hnn', r, hr, hr0⟩ := hdom x y D hx hy hD hnn ⟨q, hq, hne⟩
    exact hr0 (hx'.2 _ D' (hst y hy).2 (.inl hD') hnn' r hr)
  · obtain ⟨D', hD', hnn', r, hr, hr0⟩ := hdom y x D hy hx hD hnn ⟨q, hq, hne⟩
    exact hr0 (hx'.2 _ D' (hst y hy).2 (.inr hD') hnn' r hr)

end FarFloer.Sutured.TautFlow
