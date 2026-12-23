/-
The orientation of a manifold glued from two oriented manifolds along collars of a common end.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Orientation of a manifold glued along collars

Let `A` and `B` be oriented manifolds with boundary, each with a collar `[0, ∞) × N` of a copy of
the closed oriented manifold `N` in its boundary: the collar `c₁` of `A` reverses the product
orientation and the collar `c₂` of `B` preserves it.  Let `X` be a manifold covered by the
images of two injective maps `j₁ : A → X` and `j₂ : B → X` which meet exactly along `N`, which
are local diffeomorphisms away from `N`, and for which the two collars fit together to a
bicollar `ℝ × N → X` that is a local diffeomorphism along `{0} × N`.  Then `X` has exactly one
orientation for which `j₁` and `j₂` preserve orientation away from `N`:
`Manifold.Orientation.existsUnique_of_collarGluing`.

The orientation is first defined on each tangent space: by `j₁` and `j₂` away from `N`, and along
`N` by the bicollar, from an orientation of the tube `ℝ × N`
(`BordismB.exists_orientation_tube`) which the two half collars carry to the orientations of `A`
and `B`.  It is locally constant in charts because each of the three maps is a local
diffeomorphism carrying an orientation to it.  Uniqueness holds because two orientations which
agree off `N` agree on `N`, the complement of `N` being dense near `N`.

## Main results

* `Manifold.hasMFDerivAt_halfLineMk`, `Manifold.hasMFDerivAt_halfLineMk_neg`: the differentials
  of the parametrisations `t ↦ t` and `t ↦ -t` of the half line by the line.
* `BordismB.exists_orientation_real`, `BordismB.exists_orientation_tube`: an orientation of the
  line, and of a tube `ℝ × N`, adapted to the standard orientation of the half line.
* `Manifold.Orientation.existsUnique_of_collarGluing`: the orientation of a glued manifold.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- A bijective continuous linear map carries a given orientation of its source to some
orientation of its target. -/
theorem exists_carriesOrientation (w : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    {L : E →L[ℝ] E'} (hL : Function.Bijective L) :
    ∃ w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E')), CarriesOrientation w w' L :=
  ⟨_, LinearEquiv.ofBijective (L : E →ₗ[ℝ] E') hL, fun _ => rfl, rfl⟩

/-- The orientation to which a linear map carries a given orientation is unique. -/
theorem CarriesOrientation.right_unique {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w₁ w₂ : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (h₁ : CarriesOrientation w w₁ L) (h₂ : CarriesOrientation w w₂ L) : w₁ = w₂ := by
  obtain ⟨A, hA, h1⟩ := h₁
  obtain ⟨A', hA', h2⟩ := h₂
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  exact h1.symm.trans h2

/-- If `L` carries `w` to `w'` and `L'` carries `w'` to `w''`, then `L' ∘ L` carries `w` to
`w''`. -/
theorem CarriesOrientation.comp {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    {w'' : _root_.Orientation ℝ E'' (Fin (finrank ℝ E''))} {L : E →L[ℝ] E'} {L' : E' →L[ℝ] E''}
    (h' : CarriesOrientation w' w'' L') (h : CarriesOrientation w w' L) :
    CarriesOrientation w w'' (L'.comp L) := by
  obtain ⟨A, hA, hAo⟩ := h
  obtain ⟨B, hB, hBo⟩ := h'
  refine ⟨A.trans B, fun v => ?_, ?_⟩
  · change B (A v) = L' (L v)
    rw [hA, hB]
  · refine (Orientation.PreservesAt.reindex_map_trans A B A.finrank_eq B.finrank_eq
      (A.trans B).finrank_eq w).trans ?_
    rw [hAo]
    exact hBo

end Linear

section LocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A local diffeomorphism at `x` maps neighbourhoods of `x` to neighbourhoods of its image. -/
theorem image_mem_nhds_of_isLocalDiffeomorphAt {n : WithTop ℕ∞} {f : M → M'} {x : M}
    (hf : IsLocalDiffeomorphAt I I' n f x) {U : Set M} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  have h1 : Φ.toOpenPartialHomeomorph '' (U ∩ Φ.source) ∈ 𝓝 (Φ.toOpenPartialHomeomorph x) :=
    Φ.toOpenPartialHomeomorph.image_mem_nhds hx (inter_mem hU (Φ.open_source.mem_nhds hx))
  rw [hΦ hx]
  refine mem_of_superset h1 ?_
  rintro _ ⟨z, ⟨hzU, hzs⟩, rfl⟩
  exact ⟨z, hzU, hΦ hzs⟩

end LocalDiffeomorph

section HalfLine

/-- A point lies in the image of the end `{0} × N` of a collar exactly when it is the image of a
point `(0, y)`. -/
theorem mem_image_halfLine_zero_iff {N Y : Type*} (c : EuclideanHalfSpace 1 × N → Y) (w : Y) :
    w ∈ c '' {p | p.1.1 0 = 0} ↔ ∃ y, w = c (halfLineMk 0, y) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.2, ?_⟩
    have : p.1 = halfLineMk 0 := by
      apply halfLine_ext
      rw [halfLineCoord_mk]
      simpa [halfLineCoord] using hp
    rw [← this]
  · rintro ⟨y, rfl⟩
    refine ⟨(halfLineMk 0, y), ?_, rfl⟩
    have := halfLineCoord_mk 0
    simpa [halfLineCoord] using this

/-- The value of the linear identification of the line with `EuclideanSpace ℝ (Fin 1)`. -/
theorem equivOfUnique_symm_eq_single (t : ℝ) :
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm t = EuclideanSpace.single (0 : Fin 1) t := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- At a point `s > 0` of the line, the differential of the map `t ↦ t` into the half line is
the linear identification of the line with `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasMFDerivAt_halfLineMk {s : ℝ} (hs : 0 < s) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk s
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  refine ⟨continuous_halfLineMk.continuousAt, ?_⟩
  have h1 : HasFDerivAt
      (fun t : ℝ => ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm t : EuclideanSpace ℝ (Fin 1)))
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) s :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt
  have h2 : (fun t : ℝ =>
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm t : EuclideanSpace ℝ (Fin 1))) =ᶠ[𝓝 s]
      writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 1) s halfLineMk := by
    filter_upwards [lt_mem_nhds hs] with t ht
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rw [equivOfUnique_symm_eq_single]
    simp [halfLineMk, max_eq_left (le_of_lt ht)]
  exact (h1.congr_of_eventuallyEq h2.symm).hasFDerivWithinAt

/-- At a point `s < 0` of the line, the differential of the map `t ↦ -t` into the half line is
the opposite of the linear identification of the line with `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasMFDerivAt_halfLineMk_neg {s : ℝ} (hs : s < 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => halfLineMk (-t)) s
      (-((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨(continuous_halfLineMk.comp continuous_neg).continuousAt, ?_⟩
  have h1 : HasFDerivAt
      (fun t : ℝ => (-((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm t) :
        EuclideanSpace ℝ (Fin 1)))
      (-((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) s :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.neg
  have h2 : (fun t : ℝ => (-((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm t) :
      EuclideanSpace ℝ (Fin 1))) =ᶠ[𝓝 s]
      writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 1) s (fun t : ℝ => halfLineMk (-t)) := by
    filter_upwards [gt_mem_nhds hs] with t ht
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rw [equivOfUnique_symm_eq_single]
    ext i
    rw [Subsingleton.elim i 0]
    simp [halfLineMk, max_eq_left (le_of_lt (neg_pos.2 ht))]
  exact (h1.congr_of_eventuallyEq h2.symm).hasFDerivWithinAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The map `(s, y) ↦ (s, y)` from the tube `ℝ × N` to the half collar `[0, ∞) × N` is
differentiable at the points with `s > 0`. -/
theorem mdifferentiableAt_halfLineMk_prod {p : ℝ × N} (hp : 0 < p.1) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod J)
      (fun q : ℝ × N => (halfLineMk q.1, q.2)) p :=
  MDifferentiableAt.prodMap' (g := id) (hasMFDerivAt_halfLineMk hp).mdifferentiableAt
    mdifferentiableAt_id

/-- The map `(s, y) ↦ (-s, y)` from the tube `ℝ × N` to the half collar `[0, ∞) × N` is
differentiable at the points with `s < 0`. -/
theorem mdifferentiableAt_halfLineMk_neg_prod {p : ℝ × N} (hp : p.1 < 0) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod J)
      (fun q : ℝ × N => (halfLineMk (-q.1), q.2)) p :=
  MDifferentiableAt.prodMap' (f := fun t : ℝ => halfLineMk (-t)) (g := id)
    (hasMFDerivAt_halfLineMk_neg hp).mdifferentiableAt mdifferentiableAt_id

end HalfLine

end Manifold

namespace BordismB

open Manifold

/-- There is an orientation of the real line for which the parametrisation `t ↦ t` of the open
half line by `t > 0` preserves the standard orientation of the half line, and the
parametrisation `t ↦ -t` by `t < 0` reverses it. -/
theorem exists_orientation_real :
    ∃ oR : Orientation 𝓘(ℝ, ℝ) ℝ,
      (∀ s : ℝ, 0 < s → oR.PreservesAt halfLine halfLineMk s) ∧
        ∀ s : ℝ, s < 0 → oR.PreservesAt (-halfLine) (fun t : ℝ => halfLineMk (-t)) s := by
  let w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    halfLine.toFun (halfLineMk 0)
  let A : ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm.toLinearEquiv
  refine ⟨Orientation.ofModel 𝓘(ℝ, ℝ) (_root_.Orientation.congr A.symm w), fun s hs => ?_,
    fun s hs => ?_⟩
  · refine ⟨A, fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_halfLineMk hs).mfderiv]
      rfl
    · exact _root_.Orientation.congr_apply_symm_apply A w
  · refine ⟨(LinearEquiv.neg ℝ).trans A, fun v => ?_, ?_⟩
    · rw [(hasMFDerivAt_halfLineMk_neg hs).mfderiv]
      exact ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
        ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)).map_neg v
    · have h1 : _root_.Orientation.congr (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ)
          (_root_.Orientation.congr A.symm w) = -_root_.Orientation.congr A.symm w := by
        rw [_root_.Orientation.congr_self,
          _root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
        have : ((LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id := by
          ext
          simp
        rw [this, LinearMap.det_smul]
        simp
      have h2 := _root_.Orientation.congr_trans_apply (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ) A
        (_root_.Orientation.congr A.symm w)
      rw [h1, _root_.Orientation.congr_neg, _root_.Orientation.congr_apply_symm_apply] at h2
      exact h2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- For an oriented manifold `N`, the tube `ℝ × N` has an orientation for which the
parametrisation `(s, y) ↦ (s, y)` of the open half collar `(0, ∞) × N` by `s > 0` preserves the
product orientation of `[0, ∞) × N`, and the parametrisation `(s, y) ↦ (-s, y)` by `s < 0`
reverses it. -/
theorem exists_orientation_tube (oN : Orientation J N) :
    ∃ oT : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N),
      (∀ p : ℝ × N, 0 < p.1 → oT.PreservesAt (halfLine.prod oN)
        (fun q : ℝ × N => (halfLineMk q.1, q.2)) p) ∧
      ∀ p : ℝ × N, p.1 < 0 → oT.PreservesAt (-(halfLine.prod oN))
        (fun q : ℝ × N => (halfLineMk (-q.1), q.2)) p := by
  obtain ⟨oR, hpos, hneg⟩ := exists_orientation_real
  refine ⟨oR.prod oN, fun p hp => ?_, fun p hp => ?_⟩
  · exact Orientation.PreservesAt.prodMap (g := id) (hpos p.1 hp)
      (Orientation.preservesAt_id oN p.2) (hasMFDerivAt_halfLineMk hp).mdifferentiableAt
      mdifferentiableAt_id
  · rw [← Orientation.neg_prod]
    exact Orientation.PreservesAt.prodMap (g := id) (hneg p.1 hp)
      (Orientation.preservesAt_id oN p.2) (hasMFDerivAt_halfLineMk_neg hp).mdifferentiableAt
      mdifferentiableAt_id

end BordismB

namespace Manifold

section Carried

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type u} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type u} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type u} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- The differential of `f` at `x` is an isomorphism that carries the orientation `o` at `x` to the
orientation `w` of the model space. -/
private def IsCarried (o : Orientation I M) (I' : ModelWithCorners ℝ E' H') (f : M → M') (x : M)
    (w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) : Prop :=
  CarriesOrientation (E := E) (E' := E') (o.toFun x) w (mfderiv I I' f x)

private theorem exists_isCarried (o : Orientation I M) {f : M → M'} {x : M}
    (h : Function.Bijective (mfderiv I I' f x)) : ∃ w, IsCarried o I' f x w :=
  exists_carriesOrientation (E := E) (E' := E') (o.toFun x) (L := mfderiv I I' f x) h

private theorem IsCarried.comp [IsManifold I' 1 M'] {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    {g : M' → M''} {x : M} {w : _root_.Orientation ℝ E'' (Fin (finrank ℝ E''))}
    (hg : IsCarried o' I'' g (f x) w) (hf : o.PreservesAt o' f x)
    (hgd : MDifferentiableAt I' I'' g (f x)) (hfd : MDifferentiableAt I I' f x) :
    IsCarried o I'' (g ∘ f) x w := by
  rw [IsCarried, mfderiv_comp x hgd hfd]
  exact CarriesOrientation.comp (E := E) (E' := E') (E'' := E'') hg hf

private theorem IsCarried.congr {o : Orientation I M} {f g : M → M'} {x : M}
    {w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} (h : IsCarried o I' g x w)
    (hfg : f =ᶠ[𝓝 x] g) : IsCarried o I' f x w := by
  rw [IsCarried, hfg.mfderiv_eq]
  exact h

private theorem eventually_map_tangentCoordChange_of_isCarried [FiniteDimensional ℝ E]
    [IsManifold I' 1 M'] (o : Orientation I M) {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' 1 f x₀)
    (hopen : ∀ U ∈ 𝓝 x₀, f '' U ∈ 𝓝 (f x₀))
    (τ : M' → _root_.Orientation ℝ E' (Fin (finrank ℝ E')))
    (hτ : ∀ᶠ x in 𝓝 x₀, IsCarried o I' f x (τ (f x))) :
    ∀ᶠ y in 𝓝 (f x₀), ∃ B : TangentSpace I' y ≃ₗ[ℝ] TangentSpace I' (f x₀),
      (∀ v, B v = tangentCoordChange I' y (f x₀) y v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E')) B (τ y) = τ (f x₀) := by
  refine Orientation.eventually_map_tangentCoordChange_of_congr o hf hopen τ ?_
  filter_upwards [hτ] with x h
  exact h

end Carried

section Gluing

variable {m : ℕ}
  {A : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
  [IsManifold (𝓡∂ (m + 1)) ∞ A]
  {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace (EuclideanHalfSpace (m + 1)) B]
  [IsManifold (𝓡∂ (m + 1)) ∞ B]
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- **Orientation of a manifold glued along collars.**  Let `A`, `B` be oriented manifolds with
collars `c₁ : [0, ∞) × N → A`, which reverses the product orientation, and
`c₂ : [0, ∞) × N → B`, which preserves it, of a compact oriented manifold `N`.  Let
`j₁ : A → X` and `j₂ : B → X` be injective maps whose images cover the manifold `X` and meet
exactly in the points `j₁ (c₁ (0, y)) = j₂ (c₂ (0, y))`, which are local diffeomorphisms off
these points, and such that the bicollar `ℝ × N → X`, equal to `j₁ (c₁ (-s, y))` for `s ≤ 0` and
to `j₂ (c₂ (s, y))` for `s > 0`, is a local diffeomorphism at the points `(0, y)`.  Then `X` has
exactly one orientation for which `j₁` and `j₂` preserve orientation off the seam. -/
theorem Orientation.existsUnique_of_collarGluing
    (oA : Orientation (𝓡∂ (m + 1)) A) (oB : Orientation (𝓡∂ (m + 1)) B)
    (oN : Orientation (𝓡 m) N)
    {c₁ : EuclideanHalfSpace 1 × N → A} {c₂ : EuclideanHalfSpace 1 × N → B}
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₁) (hc₁i : Injective c₁)
    (hc₁o : (BordismB.halfLine.prod oN).Reverses oA c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₂) (hc₂i : Injective c₂)
    (hc₂o : (BordismB.halfLine.prod oN).Preserves oB c₂)
    {j₁ : A → X} {j₂ : B → X} (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ a b, j₁ a = j₂ b ↔ ∃ y : N, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    (h₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ a)
    (h₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ b)
    (hb : ∀ y : N, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun p : ℝ × N => if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2))
        else j₂ (c₂ (halfLineMk p.1, p.2))) (0, y)) :
    ∃! o : Orientation (𝓡∂ (m + 1)) X,
      (∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt o j₁ a) ∧
        ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt o j₂ b := by
  have hmem₁ := mem_image_halfLine_zero_iff c₁
  have hmem₂ := mem_image_halfLine_zero_iff c₂
  have hc₁c : Continuous c₁ := hc₁.contMDiff.continuous
  have hc₂c : Continuous c₂ := hc₂.contMDiff.continuous
  have hS₁ : IsClosed (c₁ '' {p | p.1.1 0 = 0}) := by
    have : c₁ '' {p | p.1.1 0 = 0} = range fun y : N => c₁ (halfLineMk 0, y) := by
      ext a
      rw [hmem₁ a]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    rw [this]
    exact (isCompact_range (hc₁c.comp (by fun_prop))).isClosed
  have hS₂ : IsClosed (c₂ '' {p | p.1.1 0 = 0}) := by
    have : c₂ '' {p | p.1.1 0 = 0} = range fun y : N => c₂ (halfLineMk 0, y) := by
      ext a
      rw [hmem₂ a]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    rw [this]
    exact (isCompact_range (hc₂c.comp (by fun_prop))).isClosed
  -- points of the open collars are off the seams
  have hoff₁ : ∀ p : ℝ × N, p.1 < 0 → c₁ (halfLineMk (-p.1), p.2) ∉ c₁ '' {p | p.1.1 0 = 0} := by
    intro p hp hmem
    obtain ⟨y, hy⟩ := (hmem₁ _).1 hmem
    have h0 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hc₁i hy)
    simp only [halfLineCoord_mk] at h0
    rw [max_eq_left (neg_pos.2 hp).le, max_self] at h0
    linarith
  have hoff₂ : ∀ p : ℝ × N, 0 < p.1 → c₂ (halfLineMk p.1, p.2) ∉ c₂ '' {p | p.1.1 0 = 0} := by
    intro p hp hmem
    obtain ⟨y, hy⟩ := (hmem₂ _).1 hmem
    have h0 := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hc₂i hy)
    simp only [halfLineCoord_mk] at h0
    rw [max_eq_left hp.le, max_self] at h0
    linarith
  -- the tube and its two half collars
  obtain ⟨oT, hTpos, hTneg⟩ := BordismB.exists_orientation_tube oN
  have hg₁d : ∀ p : ℝ × N, p.1 < 0 → MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1))
      (fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2)) p := fun p hp =>
    (hc₁.mdifferentiable (by simp) _).comp p (mdifferentiableAt_halfLineMk_neg_prod hp)
  have hg₂d : ∀ p : ℝ × N, 0 < p.1 → MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1))
      (fun q : ℝ × N => c₂ (halfLineMk q.1, q.2)) p := fun p hp =>
    (hc₂.mdifferentiable (by simp) _).comp p (mdifferentiableAt_halfLineMk_prod hp)
  have hg₁ : ∀ p : ℝ × N, p.1 < 0 →
      oT.PreservesAt oA (fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2)) p := by
    intro p hp
    have h : (-(BordismB.halfLine.prod oN)).PreservesAt oA c₁ (halfLineMk (-p.1), p.2) := by
      obtain ⟨D, hD, hDo⟩ := hc₁o (halfLineMk (-p.1), p.2)
      exact ⟨D, hD, (_root_.Orientation.congr_neg D _).trans
        ((congrArg Neg.neg hDo).trans (neg_neg (oA.toFun (c₁ (halfLineMk (-p.1), p.2)))))⟩
    exact Orientation.PreservesAt.comp (f := fun q : ℝ × N => (halfLineMk (-q.1), q.2)) h
      (hTneg p hp) (hc₁.mdifferentiable (by simp) _) (mdifferentiableAt_halfLineMk_neg_prod hp)
  have hg₂ : ∀ p : ℝ × N, 0 < p.1 →
      oT.PreservesAt oB (fun q : ℝ × N => c₂ (halfLineMk q.1, q.2)) p := by
    intro p hp
    exact Orientation.PreservesAt.comp (f := fun q : ℝ × N => (halfLineMk q.1, q.2))
      (hc₂o (halfLineMk p.1, p.2)) (hTpos p hp) (hc₂.mdifferentiable (by simp) _)
      (mdifferentiableAt_halfLineMk_prod hp)
  -- the bicollar
  set β : ℝ × N → X := fun p => if p.1 ≤ 0 then j₁ (c₁ (halfLineMk (-p.1), p.2))
    else j₂ (c₂ (halfLineMk p.1, p.2)) with hβ
  have hβ0 : ∀ y : N, β (0, y) = j₁ (c₁ (halfLineMk 0, y)) := fun y => by simp [hβ]
  have hβ0' : ∀ y : N, β (0, y) = j₂ (c₂ (halfLineMk 0, y)) := fun y =>
    (hβ0 y).trans ((heq _ _).2 ⟨y, rfl, rfl⟩)
  have hβneg : ∀ p : ℝ × N, p.1 < 0 →
      β =ᶠ[𝓝 p] j₁ ∘ fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2) := by
    intro p hp
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    have hq' : q.1 < 0 := hq
    simp [hβ, hq'.le]
  have hβpos : ∀ p : ℝ × N, 0 < p.1 →
      β =ᶠ[𝓝 p] j₂ ∘ fun q : ℝ × N => c₂ (halfLineMk q.1, q.2) := by
    intro p hp
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    have hq' : 0 < q.1 := hq
    simp [hβ, not_le.2 hq']
  -- the orientation of each tangent space of `X`
  have hex : ∀ x : X, ∃ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))),
      (∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → j₁ a = x → IsCarried oA (𝓡∂ (m + 1)) j₁ a w) ∧
      (∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → j₂ b = x → IsCarried oB (𝓡∂ (m + 1)) j₂ b w) ∧
      ∀ y : N, β (0, y) = x → IsCarried oT (𝓡∂ (m + 1)) β (0, y) w := by
    intro x
    by_cases hx : ∃ y : N, β (0, y) = x
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨w, hw⟩ := exists_isCarried oT ((hb y).bijective_mfderiv (by simp))
      refine ⟨w, fun a ha hax => ?_, fun b hb' hbx => ?_, fun y' hy' => ?_⟩
      · exact absurd ((hmem₁ a).2 ⟨y, hj₁ (hax.trans (hβ0 y))⟩) ha
      · obtain ⟨y', -, hy'⟩ := (heq _ _).1 ((hβ0 y).symm.trans hbx.symm)
        exact absurd ((hmem₂ b).2 ⟨y', hy'⟩) hb'
      · have hyy : y' = y :=
          (Prod.mk.inj (hc₁i (hj₁ ((hβ0 y').symm.trans (hy'.trans (hβ0 y)))))).2
        subst hyy
        exact hw
    · have hx' : ∀ y : N, β (0, y) ≠ x := fun y hy => hx ⟨y, hy⟩
      have hxr : x ∈ range j₁ ∪ range j₂ := by rw [hcov]; trivial
      rcases hxr with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a ∉ c₁ '' {p | p.1.1 0 = 0} := by
          intro ha
          obtain ⟨y, rfl⟩ := (hmem₁ a).1 ha
          exact hx' y (hβ0 y)
        obtain ⟨w, hw⟩ := exists_isCarried oA ((h₁ a ha).bijective_mfderiv (by simp))
        refine ⟨w, fun a' _ hax => ?_, fun b hb' hbx => ?_, fun y hy => absurd hy (hx' y)⟩
        · obtain rfl := hj₁ hax
          exact hw
        · obtain ⟨y', hy', -⟩ := (heq _ _).1 hbx.symm
          exact absurd ((hmem₁ a).2 ⟨y', hy'⟩) ha
      · have hb' : b ∉ c₂ '' {p | p.1.1 0 = 0} := by
          intro hb'
          obtain ⟨y, rfl⟩ := (hmem₂ b).1 hb'
          exact hx' y (hβ0' y)
        obtain ⟨w, hw⟩ := exists_isCarried oB ((h₂ b hb').bijective_mfderiv (by simp))
        refine ⟨w, fun a ha hax => ?_, fun b' _ hbx => ?_, fun y hy => absurd hy (hx' y)⟩
        · obtain ⟨y', -, hy'⟩ := (heq _ _).1 hax
          exact absurd ((hmem₂ b).2 ⟨y', hy'⟩) hb'
        · obtain rfl := hj₂ hbx
          exact hw
  choose τ hτ₁ hτ₂ hτ₃ using hex
  -- the bicollar carries the orientation of the tube to `τ`
  have hτβ : ∀ p : ℝ × N, IsCarried oT (𝓡∂ (m + 1)) β p (τ (β p)) := by
    intro p
    rcases lt_trichotomy p.1 0 with hp | hp | hp
    · have hv : β p = j₁ (c₁ (halfLineMk (-p.1), p.2)) := (hβneg p hp).self_of_nhds
      rw [hv]
      exact (IsCarried.comp (f := fun q : ℝ × N => c₁ (halfLineMk (-q.1), q.2))
        (hτ₁ _ _ (hoff₁ p hp) rfl) (hg₁ p hp) ((h₁ _ (hoff₁ p hp)).mdifferentiableAt (by simp))
        (hg₁d p hp)).congr (hβneg p hp)
    · obtain ⟨s, y⟩ := p
      obtain rfl : s = 0 := hp
      exact hτ₃ _ y rfl
    · have hv : β p = j₂ (c₂ (halfLineMk p.1, p.2)) := (hβpos p hp).self_of_nhds
      rw [hv]
      exact (IsCarried.comp (f := fun q : ℝ × N => c₂ (halfLineMk q.1, q.2))
        (hτ₂ _ _ (hoff₂ p hp) rfl) (hg₂ p hp) ((h₂ _ (hoff₂ p hp)).mdifferentiableAt (by simp))
        (hg₂d p hp)).congr (hβpos p hp)
  -- local constancy of `τ` in charts
  have hlcβ : ∀ y : N, ∀ᶠ x in 𝓝 (β (0, y)),
      ∃ D : TangentSpace (𝓡∂ (m + 1)) x ≃ₗ[ℝ] TangentSpace (𝓡∂ (m + 1)) (β (0, y)),
        (∀ v, D v = tangentCoordChange (𝓡∂ (m + 1)) x (β (0, y)) x v) ∧
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) D (τ x) =
            τ (β (0, y)) := fun y =>
    eventually_map_tangentCoordChange_of_isCarried oT ((hb y).contMDiffAt.of_le (by simp))
      (fun U hU => image_mem_nhds_of_isLocalDiffeomorphAt (hb y) hU) τ
      (Filter.Eventually.of_forall hτβ)
  have hlc : ∀ x₀ : X, ∀ᶠ x in 𝓝 x₀,
      ∃ D : TangentSpace (𝓡∂ (m + 1)) x ≃ₗ[ℝ] TangentSpace (𝓡∂ (m + 1)) x₀,
        (∀ v, D v = tangentCoordChange (𝓡∂ (m + 1)) x x₀ x v) ∧
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) D (τ x) =
            τ x₀ := by
    intro x₀
    have hx : x₀ ∈ range j₁ ∪ range j₂ := by rw [hcov]; trivial
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₁ a).1 ha
        rw [← hβ0 y]
        exact hlcβ y
      · refine eventually_map_tangentCoordChange_of_isCarried oA
          ((h₁ a ha).contMDiffAt.of_le (by simp))
          (fun U hU => image_mem_nhds_of_isLocalDiffeomorphAt (h₁ a ha) hU) τ ?_
        filter_upwards [hS₁.isOpen_compl.mem_nhds ha] with a' ha'
        exact hτ₁ _ a' ha' rfl
    · by_cases hb' : b ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₂ b).1 hb'
        rw [← hβ0' y]
        exact hlcβ y
      · refine eventually_map_tangentCoordChange_of_isCarried oB
          ((h₂ b hb').contMDiffAt.of_le (by simp))
          (fun U hU => image_mem_nhds_of_isLocalDiffeomorphAt (h₂ b hb') hU) τ ?_
        filter_upwards [hS₂.isOpen_compl.mem_nhds hb'] with b' hb''
        exact hτ₂ _ b' hb'' rfl
  -- uniqueness
  have huniq : ∀ o o' : Orientation (𝓡∂ (m + 1)) X,
      ((∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt o j₁ a) ∧
        ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt o j₂ b) →
      ((∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → oA.PreservesAt o' j₁ a) ∧
        ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → oB.PreservesAt o' j₂ b) → o = o' := by
    rintro o o' ⟨ho₁, ho₂⟩ ⟨ho'₁, ho'₂⟩
    have hagree₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → o.toFun (j₁ a) = o'.toFun (j₁ a) :=
      fun a ha => CarriesOrientation.right_unique (E := EuclideanSpace ℝ (Fin (m + 1)))
        (E' := EuclideanSpace ℝ (Fin (m + 1))) (ho₁ a ha) (ho'₁ a ha)
    have hagree₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → o.toFun (j₂ b) = o'.toFun (j₂ b) :=
      fun b hb' => CarriesOrientation.right_unique (E := EuclideanSpace ℝ (Fin (m + 1)))
        (E' := EuclideanSpace ℝ (Fin (m + 1))) (ho₂ b hb') (ho'₂ b hb')
    have hseam : ∀ y : N, o.toFun (β (0, y)) = o'.toFun (β (0, y)) := by
      intro y
      rcases Orientation.toFun_eq_or_eq_neg o o' (β (0, y)) with h | h
      · exact h
      · exfalso
        have hc : ContinuousAt β (0, y) := (hb y).contMDiffAt.continuousAt
        have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y), o.toFun (β p) = -o'.toFun (β p) :=
          hc.eventually (Orientation.eventually_eq_neg_of_eq_neg h)
        have h2 : ∃ᶠ p in 𝓝 ((0 : ℝ), y), p.1 < 0 := by
          have hι : Tendsto (fun s : ℝ => (s, y)) (𝓝 0) (𝓝 ((0 : ℝ), y)) :=
            (by fun_prop : Continuous fun s : ℝ => (s, y)).tendsto 0
          exact hι.frequently (frequently_lt_nhds 0)
        obtain ⟨p, hp, hp'⟩ := (h2.and_eventually h1).exists
        have hv : β p = j₁ (c₁ (halfLineMk (-p.1), p.2)) := (hβneg p hp).self_of_nhds
        rw [hv, hagree₁ _ (hoff₁ p hp)] at hp'
        exact Module.Ray.ne_neg_self _ hp'
    refine Orientation.ext fun x => ?_
    have hx : x ∈ range j₁ ∪ range j₂ := by rw [hcov]; trivial
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₁ a).1 ha
        rw [← hβ0 y]
        exact hseam y
      · exact hagree₁ a ha
    · by_cases hb' : b ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (hmem₂ b).1 hb'
        rw [← hβ0' y]
        exact hseam y
      · exact hagree₂ b hb'
  exact ⟨⟨τ, hlc⟩, ⟨fun a ha => hτ₁ _ a ha rfl, fun b hb' => hτ₂ _ b hb' rfl⟩,
    fun o' ho' => huniq o' ⟨τ, hlc⟩ ho' ⟨fun a ha => hτ₁ _ a ha rfl, fun b hb' => hτ₂ _ b hb' rfl⟩⟩

end Gluing

end Manifold
