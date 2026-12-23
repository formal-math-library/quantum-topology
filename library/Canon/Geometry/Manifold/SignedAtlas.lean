/-
Oriented atlases whose charts carry a sign.
-/
import Canon.Topology.OrientationPreserving
import Canon.Geometry.Manifold.MaximalAtlas
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Signed atlases

An oriented manifold of dimension `j` is described here by charts into `ℤˣ × C`, for a subset `C`
of `ℝ^j`: a chart gives coordinates in `C` and, at each point, the sign of its frame relative to
the orientation. A change of coordinates is allowed when the sign of the Jacobian is the product
of the two signs. This makes sense uniformly in `j`: for `j = 0` a chart is a sign at a point.
The set `C` is all of `ℝ^j` for manifolds without boundary and a half space for manifolds with
boundary.

## Main definitions

* `SignedModel C`: the model space `ℤˣ × C`.
* `SignedModel.smoothGroupoid C`: the smooth changes of coordinates compatible with the signs.
* `SignedModel.degreeGroupoid C`: the continuous ones, the sign of the Jacobian being replaced by
  the local degree at interior points.
* `MaximalAtlas.IsIsoAt a b f x`: near `x`, the map `f` is the identity in suitable charts of the
  two atlases.
-/

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

/-- The model space `ℤˣ × C` of an oriented manifold with charts in `C ⊆ ℝ^j`: a sign and a point
of `C`. -/
abbrev SignedModel {j : ℕ} (C : Set (Fin j → ℝ)) : Type := ℤˣ × C

namespace SignedModel

variable {j : ℕ} {C : Set (Fin j → ℝ)}

/-- A sign as a real number. -/
def sign (σ : ℤˣ) : ℝ := ((σ : ℤ) : ℝ)

theorem sign_one : sign 1 = 1 := by simp [sign]

theorem sign_mul (σ τ : ℤˣ) : sign (σ * τ) = sign σ * sign τ := by simp [sign]

theorem sign_mul_self (σ : ℤˣ) : sign σ * sign σ = 1 := by
  rw [← sign_mul, Int.units_mul_self, sign_one]

variable {C' C'' : Set (Fin j → ℝ)}

/-- `f` is given near `p` by the map `g` of `ℝ^j` and keeps the sign of its value constant. -/
def IsExtendedBy (f : SignedModel C → SignedModel C') (p : SignedModel C)
    (g : (Fin j → ℝ) → Fin j → ℝ) : Prop :=
  ∀ᶠ q in 𝓝 p, (f q).1 = (f p).1 ∧ ((f q).2 : Fin j → ℝ) = g q.2

/-- `f` sends `p` to an interior point exactly when `p` is one. -/
def KeepsInterior (f : SignedModel C → SignedModel C') (p : SignedModel C) : Prop :=
  (p.2 : Fin j → ℝ) ∈ interior C ↔ ((f p).2 : Fin j → ℝ) ∈ interior C'

/-- The map `g` has at `x` the local degree `σ`: up to a linear isomorphism whose determinant
has the sign `σ`, it preserves orientation at `x`. -/
def HasLocalDegree (σ : ℤˣ) (g : (Fin j → ℝ) → Fin j → ℝ) (x : Fin j → ℝ) : Prop :=
  ∃ A : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ),
    0 < sign σ * (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det ∧
      IsOrientationPreservingAt (A.symm ∘ g) x

/-- The condition on a smooth change of signed coordinates at `p` that multiplies the orientation
by `σ`: it is the restriction of a map that is smooth at `p`, and the product of `σ`, the two
signs and the Jacobian is positive. -/
def IsSmoothChangeAt (σ : ℤˣ) (f : SignedModel C → SignedModel C') (p : SignedModel C) : Prop :=
  KeepsInterior f p ∧ ∃ g, IsExtendedBy f p g ∧ ContDiffAt ℝ ∞ g p.2 ∧
    0 < sign (σ * (p.1 * (f p).1)) * (fderiv ℝ g p.2).det

/-- The condition on a continuous change of signed coordinates at `p` that multiplies the
orientation by `σ`: interior points correspond and at them the local degree is the product of
`σ` and the two signs. -/
def IsDegreeChangeAt (σ : ℤˣ) (f : SignedModel C → SignedModel C') (p : SignedModel C) : Prop :=
  KeepsInterior f p ∧ ((p.2 : Fin j → ℝ) ∈ interior C →
    ∃ g, IsExtendedBy f p g ∧ HasLocalDegree (σ * (p.1 * (f p).1)) g p.2)

theorem IsExtendedBy.apply_eq {f : SignedModel C → SignedModel C'} {p : SignedModel C}
    {g : (Fin j → ℝ) → Fin j → ℝ} (h : IsExtendedBy f p g) :
    ((f p).2 : Fin j → ℝ) = g p.2 :=
  h.self_of_nhds.2

theorem IsExtendedBy.continuousAt {f : SignedModel C → SignedModel C'} {p : SignedModel C}
    {g : (Fin j → ℝ) → Fin j → ℝ} (h : IsExtendedBy f p g) (hg : ContinuousAt g p.2) :
    ContinuousAt f p := by
  refine ContinuousAt.prodMk ?_ ?_
  · exact (continuousAt_const (y := (f p).1)).congr (h.mono fun q hq => hq.1.symm)
  · refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact (ContinuousAt.comp (x := p) (f := fun q : SignedModel C => (q.2 : Fin j → ℝ)) hg
      (continuous_subtype_val.comp continuous_snd).continuousAt).congr
      (h.mono fun q hq => hq.2.symm)

theorem IsExtendedBy.comp {f : SignedModel C → SignedModel C'}
    {f' : SignedModel C' → SignedModel C''} {p : SignedModel C}
    {g g' : (Fin j → ℝ) → Fin j → ℝ} (h : IsExtendedBy f p g) (h' : IsExtendedBy f' (f p) g')
    (hg : ContinuousAt g p.2) : IsExtendedBy (f' ∘ f) p (g' ∘ g) := by
  filter_upwards [h, (h.continuousAt hg).eventually h'] with q hq hq'
  exact ⟨hq'.1, by rw [Function.comp_apply, hq'.2, hq.2, Function.comp_apply]⟩

theorem IsExtendedBy.congr {f f' : SignedModel C → SignedModel C'} {p : SignedModel C}
    {g : (Fin j → ℝ) → Fin j → ℝ} (h : IsExtendedBy f p g) (hf : f' =ᶠ[𝓝 p] f) :
    IsExtendedBy f' p g := by
  filter_upwards [h, hf] with q hq hq'
  rw [hq', hf.self_of_nhds]
  exact hq

theorem isExtendedBy_id (p : SignedModel C) : IsExtendedBy id p id := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
  exact ⟨hq, rfl⟩

theorem HasLocalDegree.eventually_continuousAt {σ : ℤˣ} {g : (Fin j → ℝ) → Fin j → ℝ}
    {x : Fin j → ℝ} (h : HasLocalDegree σ g x) : ∀ᶠ y in 𝓝 x, ContinuousAt g y := by
  obtain ⟨A, -, hA⟩ := h
  filter_upwards [hA.eventually_continuousAt] with y hy
  exact (A.continuous.continuousAt.comp hy).congr
    (Eventually.of_forall fun z => A.apply_symm_apply (g z))

theorem hasLocalDegree_id (x : Fin j → ℝ) : HasLocalDegree 1 id x :=
  ⟨ContinuousLinearEquiv.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det],
    isOrientationPreservingAt_id x⟩

theorem HasLocalDegree.comp {σ τ : ℤˣ} {g g' : (Fin j → ℝ) → Fin j → ℝ} {x : Fin j → ℝ}
    (h : HasLocalDegree σ g x) (h' : HasLocalDegree τ g' (g x)) :
    HasLocalDegree (σ * τ) (g' ∘ g) x := by
  obtain ⟨A, hAs, hA⟩ := h
  obtain ⟨B, hBs, hB⟩ := h'
  refine ⟨A.trans B, ?_, ?_⟩
  · have : ((A.trans B : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ)) :
        (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det =
        (B : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det * (A : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).det :=
      LinearMap.det_comp _ _
    rw [this, sign_mul]
    nlinarith [mul_pos hAs hBs]
  · have hc := hB.conj A.symm
    have hAx : (A.symm : (Fin j → ℝ) → Fin j → ℝ) (g x) = (A.symm ∘ g) x := rfl
    rw [hAx] at hc
    refine (hc.comp hA).congr (Eventually.of_forall fun y => ?_)
    simp

theorem mul_sign_change (σ τ s t u : ℤˣ) :
    σ * (s * t) * (τ * (t * u)) = σ * τ * (s * u) := by
  calc σ * (s * t) * (τ * (t * u)) = σ * τ * (s * u) * (t * t) := by ac_rfl
    _ = σ * τ * (s * u) := by rw [Int.units_mul_self, mul_one]

theorem IsSmoothChangeAt.id (p : SignedModel C) : IsSmoothChangeAt 1 id p :=
  ⟨Iff.rfl, _root_.id, isExtendedBy_id p, contDiffAt_id, by
    simp [sign_one, Int.units_mul_self, ContinuousLinearMap.det]⟩

theorem IsSmoothChangeAt.comp {σ τ : ℤˣ} {f : SignedModel C → SignedModel C'}
    {f' : SignedModel C' → SignedModel C''} {p : SignedModel C}
    (h : IsSmoothChangeAt σ f p) (h' : IsSmoothChangeAt τ f' (f p)) :
    IsSmoothChangeAt (σ * τ) (f' ∘ f) p := by
  obtain ⟨hi, g, hg, hgs, hgd⟩ := h
  obtain ⟨hi', g', hg', hgs', hgd'⟩ := h'
  rw [hg.apply_eq] at hgs' hgd'
  refine ⟨hi.trans hi', g' ∘ g, hg.comp hg' hgs.continuousAt, hgs'.comp _ hgs, ?_⟩
  rw [fderiv_comp _ (hgs'.differentiableAt (by simp)) (hgs.differentiableAt (by simp))]
  have : ((fderiv ℝ g' (g p.2)).comp (fderiv ℝ g p.2)).det =
      (fderiv ℝ g' (g p.2)).det * (fderiv ℝ g p.2).det := LinearMap.det_comp _ _
  rw [this, Function.comp_apply, ← mul_sign_change σ τ p.1 (f p).1, sign_mul]
  nlinarith [mul_pos hgd hgd']

theorem IsSmoothChangeAt.congr {σ : ℤˣ} {f f' : SignedModel C → SignedModel C'}
    {p : SignedModel C} (h : IsSmoothChangeAt σ f p) (hf : f' =ᶠ[𝓝 p] f) :
    IsSmoothChangeAt σ f' p := by
  obtain ⟨hi, g, hg, hgs, hgd⟩ := h
  refine ⟨?_, g, hg.congr hf, hgs, by rwa [hf.self_of_nhds]⟩
  rw [KeepsInterior, hf.self_of_nhds]
  exact hi

theorem IsDegreeChangeAt.id (p : SignedModel C) : IsDegreeChangeAt 1 id p :=
  ⟨Iff.rfl, fun _ => ⟨_root_.id, isExtendedBy_id p, by
    simpa [Int.units_mul_self] using hasLocalDegree_id (p.2 : Fin j → ℝ)⟩⟩

theorem IsDegreeChangeAt.comp {σ τ : ℤˣ} {f : SignedModel C → SignedModel C'}
    {f' : SignedModel C' → SignedModel C''} {p : SignedModel C}
    (h : IsDegreeChangeAt σ f p) (h' : IsDegreeChangeAt τ f' (f p)) :
    IsDegreeChangeAt (σ * τ) (f' ∘ f) p := by
  refine ⟨h.1.trans h'.1, fun hp => ?_⟩
  obtain ⟨g, hg, hgd⟩ := h.2 hp
  obtain ⟨g', hg', hgd'⟩ := h'.2 (h.1.1 hp)
  rw [hg.apply_eq] at hgd'
  refine ⟨g' ∘ g, hg.comp hg' hgd.eventually_continuousAt.self_of_nhds, ?_⟩
  rw [Function.comp_apply, ← mul_sign_change σ τ p.1 (f p).1]
  exact hgd.comp hgd'

theorem IsDegreeChangeAt.congr {σ : ℤˣ} {f f' : SignedModel C → SignedModel C'}
    {p : SignedModel C} (h : IsDegreeChangeAt σ f p) (hf : f' =ᶠ[𝓝 p] f) :
    IsDegreeChangeAt σ f' p := by
  refine ⟨?_, fun hp => ?_⟩
  · rw [KeepsInterior, hf.self_of_nhds]
    exact h.1
  · obtain ⟨g, hg, hgd⟩ := h.2 hp
    exact ⟨g, hg.congr hf, by rwa [hf.self_of_nhds]⟩

/-- A smooth change of coordinates with positive product of signs and Jacobian has that local
degree. -/
theorem IsSmoothChangeAt.isDegreeChangeAt {σ : ℤˣ} {f : SignedModel C → SignedModel C'}
    {p : SignedModel C} (h : IsSmoothChangeAt σ f p) : IsDegreeChangeAt σ f p := by
  obtain ⟨hi, g, hg, hgs, hgd⟩ := h
  refine ⟨hi, fun _ => ⟨g, hg, ?_⟩⟩
  have hdet : (fderiv ℝ g p.2).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hgd
    exact lt_irrefl _ hgd
  let A := (fderiv ℝ g p.2).toContinuousLinearEquivOfDetNeZero hdet
  refine ⟨A, hgd, isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_⟩
  · have h1 := (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).hasFDerivAt.comp (p.2 : Fin j → ℝ)
      ((hgs.differentiableAt (by simp)).hasFDerivAt)
    have e : (A.symm : (Fin j → ℝ) →L[ℝ] Fin j → ℝ).comp (fderiv ℝ g p.2) =
        ContinuousLinearMap.id ℝ _ := by
      ext1 v
      exact A.symm_apply_apply v
    rw [e] at h1
    exact h1
  · filter_upwards [(hgs.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact A.symm.continuous.continuousAt.comp hy.continuousAt

/-- The pregroupoid of the maps satisfying a pointwise condition. -/
def pointwisePregroupoid (P : (SignedModel C → SignedModel C) → SignedModel C → Prop)
    (id : ∀ p, P id p) (comp : ∀ {f f' p}, P f p → P f' (f p) → P (f' ∘ f) p)
    (congr : ∀ {f f' p}, P f p → f' =ᶠ[𝓝 p] f → P f' p) : Pregroupoid (SignedModel C) where
  property f s := ∀ p ∈ s, P f p
  comp hf hg _ _ _ p hp := comp (hf p hp.1) (hg _ hp.2)
  id_mem p _ := id p
  locality _ h p hp := by
    obtain ⟨v, -, hpv, hv⟩ := h p hp
    exact hv p ⟨hp, hpv⟩
  congr hu h hf p hp :=
    congr (hf p hp) (eventuallyEq_of_mem (hu.mem_nhds hp) fun q hq => h q hq)

variable (C) in
/-- The changes of coordinates of oriented smooth manifolds modelled on `C`: at every point the
map and its inverse are smooth, and the product of the signs with the Jacobian is positive. -/
def smoothGroupoid : StructureGroupoid (SignedModel C) :=
  (pointwisePregroupoid (IsSmoothChangeAt 1) IsSmoothChangeAt.id
    (fun h h' => by simpa using h.comp h') IsSmoothChangeAt.congr).groupoid

variable (C) in
/-- The changes of coordinates of oriented topological manifolds modelled on `C`: interior points
correspond and at them the local degree is the product of the signs. -/
def degreeGroupoid : StructureGroupoid (SignedModel C) :=
  (pointwisePregroupoid (IsDegreeChangeAt 1) IsDegreeChangeAt.id
    (fun h h' => by simpa using h.comp h') IsDegreeChangeAt.congr).groupoid

theorem closedUnderRestriction_groupoid
    (P : (SignedModel C → SignedModel C) → SignedModel C → Prop)
    (id : ∀ p, P id p) (comp : ∀ {f f' p}, P f p → P f' (f p) → P (f' ∘ f) p)
    (congr : ∀ {f f' p}, P f p → f' =ᶠ[𝓝 p] f → P f' p) :
    ClosedUnderRestriction (pointwisePregroupoid P id comp congr).groupoid :=
  ⟨fun {e} he s hs => ⟨fun p hp => he.1 p (by rw [e.restr_source] at hp; exact hp.1),
    fun p hp => he.2 p hp.1⟩⟩

instance : ClosedUnderRestriction (smoothGroupoid C) :=
  closedUnderRestriction_groupoid (IsSmoothChangeAt 1) IsSmoothChangeAt.id
    (fun h h' => by simpa using h.comp h') IsSmoothChangeAt.congr

instance : ClosedUnderRestriction (degreeGroupoid C) :=
  closedUnderRestriction_groupoid (IsDegreeChangeAt 1) IsDegreeChangeAt.id
    (fun h h' => by simpa using h.comp h') IsDegreeChangeAt.congr

end SignedModel

namespace MaximalAtlas

variable {H : Type*} [TopologicalSpace H] {G : StructureGroupoid H} [ClosedUnderRestriction G]
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem mem_of_cover (a : MaximalAtlas G X) {A : Set (OpenPartialHomeomorph X H)}
    (hsub : A ⊆ a.charts) (hA : ∀ x, ∃ e ∈ A, x ∈ e.source) {e : OpenPartialHomeomorph X H}
    (he : ∀ f ∈ A, e.symm ≫ₕ f ∈ G) : e ∈ a.charts :=
  a.mem_of_compatible e fun e' he' =>
    compatible_of_cover hA he fun f hf => a.compatible e' he' f (hsub hf)

omit [ClosedUnderRestriction G] in
theorem trans_mem (a : MaximalAtlas G X) {e : OpenPartialHomeomorph X H} (he : e ∈ a.charts)
    {τ : OpenPartialHomeomorph H H} (hτ : τ ∈ G) : e ≫ₕ τ ∈ a.charts := by
  refine a.mem_of_compatible _ fun e' he' => ?_
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
  exact G.trans (G.symm hτ) (a.compatible e he e' he')

theorem restr_mem (a : MaximalAtlas G X) {e : OpenPartialHomeomorph X H} (he : e ∈ a.charts)
    {s : Set X} (_hs : IsOpen s) : e.restr s ∈ a.charts := by
  refine a.mem_of_compatible _ fun e' he' => G.mem_of_eventuallyEq fun p hp => ?_
  refine ⟨e.symm ≫ₕ e', a.compatible e he e' he', ⟨hp.1.1, hp.2⟩, ?_⟩
  exact Eventually.of_forall fun q => rfl

/-- Near `x` the map `f` is the identity in suitable charts of the two atlases. -/
def IsIsoAt (a : MaximalAtlas G X) (b : MaximalAtlas G Y) (f : X → Y) (x : X) : Prop :=
  ∃ e ∈ a.charts, ∃ e' ∈ b.charts, x ∈ e.source ∧ MapsTo f e.source e'.source ∧
    EqOn (e' ∘ f) e e.source

variable {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {c : MaximalAtlas G Z} {f g : X → Y}
  {x : X}

omit [ClosedUnderRestriction G] in
theorem isIsoAt_id (a : MaximalAtlas G X) (x : X) : IsIsoAt a a id x :=
  let ⟨e, he, hx⟩ := a.exists_mem_source x
  ⟨e, he, e, he, hx, fun _ h => h, fun _ _ => rfl⟩

theorem IsIsoAt.congr (h : IsIsoAt a b f x) (hg : g =ᶠ[𝓝 x] f) : IsIsoAt a b g x := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  obtain ⟨u, hu, huo, hxu⟩ := eventually_nhds_iff.1 hg
  refine ⟨e.restr u, a.restr_mem he huo, e', he', ?_⟩
  rw [e.restr_source' u huo]
  exact ⟨⟨hx, hxu⟩, fun y hy => hu y hy.2 ▸ hm hy.1,
    fun y hy => by rw [Function.comp_apply, hu y hy.2]; exact heq hy.1⟩

omit [ClosedUnderRestriction G] in
theorem IsIsoAt.eventually (h : IsIsoAt a b f x) : ∀ᶠ y in 𝓝 x, IsIsoAt a b f y := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact ⟨e, he, e', he', hy, hm, heq⟩

omit [ClosedUnderRestriction G] in
theorem IsIsoAt.continuousAt (h : IsIsoAt a b f x) : ContinuousAt f x := by
  obtain ⟨e, -, e', -, hx, hm, heq⟩ := h
  refine ((e'.symm.continuousAt ?_).comp (e.continuousAt hx)).congr ?_
  · rw [← heq hx]
    exact e'.map_source (hm hx)
  · filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, ← heq hy]
    exact e'.left_inv (hm hy)

omit [ClosedUnderRestriction G] in
theorem IsIsoAt.comp {f' : Y → Z} (h : IsIsoAt a b f x) (h' : IsIsoAt b c f' (f x)) :
    IsIsoAt a c (f' ∘ f) x := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  obtain ⟨d, hd, d', hd', hfx, hm', heq'⟩ := h'
  have hτ : ∀ y ∈ e.source, e'.symm (e y) = f y := fun y hy => by
    rw [← heq hy]
    exact e'.left_inv (hm hy)
  refine ⟨e ≫ₕ (e'.symm ≫ₕ d), a.trans_mem he (b.compatible e' he' d hd), d', hd', ?_, ?_, ?_⟩
  · refine ⟨hx, ?_, ?_⟩
    · change e x ∈ e'.target
      rw [← heq hx]
      exact e'.map_source (hm hx)
    · change e'.symm (e x) ∈ d.source
      rwa [hτ x hx]
  · rintro y ⟨hy, -, hy'⟩
    change e'.symm (e y) ∈ d.source at hy'
    rw [hτ y hy] at hy'
    exact hm' hy'
  · rintro y ⟨hy, -, hy'⟩
    change e'.symm (e y) ∈ d.source at hy'
    change d' (f' (f y)) = d (e'.symm (e y))
    rw [hτ y hy] at hy' ⊢
    exact heq' hy'

theorem IsIsoAt.exists_inverse (h : IsIsoAt a b f x) :
    ∃ φ : Y → X, IsIsoAt b a φ (f x) ∧ φ (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (φ y) = y) ∧ ∀ᶠ y in 𝓝 x, φ (f y) = y := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  have hx' : e' (f x) = e x := heq hx
  have hu : IsOpen (e'.source ∩ e' ⁻¹' e.target) := e'.isOpen_inter_preimage e.open_target
  have hxu : f x ∈ e'.source ∩ e' ⁻¹' e.target :=
    ⟨hm hx, by rw [mem_preimage, hx']; exact e.map_source hx⟩
  refine ⟨fun y => e.symm (e' y), ⟨e'.restr _, b.restr_mem he' hu, e, he, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e'.restr_source' _ hu]
    exact ⟨hxu.1, hxu⟩
  · rw [e'.restr_source' _ hu]
    exact fun y hy => e.map_target hy.2.2
  · rw [e'.restr_source' _ hu]
    exact fun y hy => e.right_inv hy.2.2
  · change e.symm (e' (f x)) = x
    rw [hx']
    exact e.left_inv hx
  · filter_upwards [hu.mem_nhds hxu] with y hy
    refine e'.injOn (hm (e.map_target hy.2)) hy.1 ?_
    exact (heq (e.map_target hy.2)).trans (e.right_inv hy.2)
  · filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [show e' (f y) = e y from heq hy]
    exact e.left_inv hy

theorem IsIsoAt.of_comp_right {f' : Y → Z} (h : IsIsoAt a b f x)
    (h' : IsIsoAt a c (f' ∘ f) x) : IsIsoAt b c f' (f x) := by
  obtain ⟨φ, hφ, hφx, hright, -⟩ := h.exists_inverse
  rw [← hφx] at h'
  exact (hφ.comp h').congr (hright.mono fun y hy => by simp [hy])

theorem IsIsoAt.of_comp_left {f' : Y → Z} (h : IsIsoAt b c f' (f x))
    (h' : IsIsoAt a c (f' ∘ f) x) (hf : ContinuousAt f x) : IsIsoAt a b f x := by
  obtain ⟨φ, hφ, -, -, hleft⟩ := h.exists_inverse
  exact (h'.comp hφ).congr ((hf.eventually hleft).mono fun y hy => hy.symm)

/-- Two atlases for which the identity is an isomorphism near every point are equal. -/
theorem ext_of_isIsoAt {a b : MaximalAtlas G X} (h : ∀ x, IsIsoAt a b id x) : a = b := by
  have hcover : ∀ x, ∃ e ∈ a.charts ∩ b.charts, x ∈ e.source := fun x => by
    obtain ⟨e, he, e', he', hx, hm, heq⟩ := h x
    refine ⟨e, ⟨he, b.mem_of_compatible e fun d hd => G.mem_of_eventuallyEq fun p hp => ?_⟩, hx⟩
    obtain ⟨hp1, hp2⟩ := hp
    have hpe : e' (e.symm p) = p := (heq (e.map_target hp1)).trans (e.right_inv hp1)
    have hpe' : e'.symm p = e.symm p := by
      rw [← hpe, e'.left_inv (show e.symm p ∈ e'.source from hm (e.map_target hp1)), hpe]
    refine ⟨e'.symm ≫ₕ d, b.compatible e' he' d hd, ⟨?_, ?_⟩, ?_⟩
    · change p ∈ e'.target
      rw [← hpe]
      exact e'.map_source (hm (e.map_target hp1))
    · change e'.symm p ∈ d.source
      rw [hpe']
      exact hp2
    · filter_upwards [e.open_target.mem_nhds hp1] with q hq
      change d (e.symm q) = d (e'.symm q)
      have hqe : e' (e.symm q) = q := (heq (e.map_target hq)).trans (e.right_inv hq)
      conv_rhs => rw [← hqe, e'.left_inv (show e.symm q ∈ e'.source from hm (e.map_target hq))]
  ext e
  exact ⟨fun he => b.mem_of_cover inter_subset_right hcover fun f hf => a.compatible e he f hf.1,
    fun he => a.mem_of_cover inter_subset_left hcover fun f hf => b.compatible e he f hf.2⟩

omit [ClosedUnderRestriction G] in
theorem exists_comap_chart (b : MaximalAtlas G Y) {f : X → Y} (hf : IsLocalHomeomorph f) (x : X) :
    ∃ e : OpenPartialHomeomorph X H, x ∈ e.source ∧
      ∃ e' ∈ b.charts, MapsTo f e.source e'.source ∧ EqOn (e' ∘ f) e e.source := by
  obtain ⟨ψ, hx, rfl⟩ := hf x
  obtain ⟨e', he', hx'⟩ := b.exists_mem_source (ψ x)
  exact ⟨ψ ≫ₕ e', ⟨hx, hx'⟩, e', he', fun y hy => hy.2, fun y _ => rfl⟩

/-- The atlas induced on `X` by a local homeomorphism into a space with an atlas. -/
def comap (b : MaximalAtlas G Y) (f : X → Y) (hf : IsLocalHomeomorph f) : MaximalAtlas G X :=
  generate
    {e | ∃ e' ∈ b.charts, MapsTo f e.source e'.source ∧ EqOn (e' ∘ f) e e.source}
    (fun x => let ⟨e, hx, he⟩ := exists_comap_chart b hf x; ⟨e, he, hx⟩)
    fun e ⟨e₁, he₁, hm, heq⟩ d ⟨d₁, hd₁, hm', heq'⟩ => G.mem_of_eventuallyEq fun p ⟨hp1, hp2⟩ => by
      have key : ∀ q ∈ e.target, e₁.symm q = f (e.symm q) := fun q hq => by
        have h1 : e₁ (f (e.symm q)) = q := (heq (e.map_target hq)).trans (e.right_inv hq)
        conv_lhs => rw [← h1]
        exact e₁.left_inv (hm (e.map_target hq))
      refine ⟨e₁.symm ≫ₕ d₁, b.compatible e₁ he₁ d₁ hd₁, ⟨?_, ?_⟩, ?_⟩
      · change p ∈ e₁.target
        rw [← e.right_inv hp1, ← heq (e.map_target hp1)]
        exact e₁.map_source (hm (e.map_target hp1))
      · change e₁.symm p ∈ d₁.source
        rw [key p hp1]
        exact hm' hp2
      · filter_upwards [e.open_target.mem_nhds hp1,
          (e.symm.continuousAt hp1).preimage_mem_nhds (d.open_source.mem_nhds hp2)] with q hq hq'
        change d (e.symm q) = d₁ (e₁.symm q)
        rw [key q hq]
        exact (heq' hq').symm

theorem isIsoAt_comap (b : MaximalAtlas G Y) (f : X → Y) (hf : IsLocalHomeomorph f) (x : X) :
    IsIsoAt (b.comap f hf) b f x := by
  obtain ⟨e, hx, e', he', hm, heq⟩ := exists_comap_chart b hf x
  exact ⟨e, subset_generate _ _ ⟨e', he', hm, heq⟩, e', he', hx, hm, heq⟩

section Glue

variable {ι : Type*} {W : ι → Type*} [∀ i, TopologicalSpace (W i)]
  (a : ∀ i, MaximalAtlas G (W i)) (f : ∀ i, W i → Y) (hf : ∀ i, IsOpenEmbedding (f i))
  (hcover : ∀ y, ∃ i, y ∈ range (f i))
  (hcompat : ∀ i k x, f i x ∈ range (f k) →
    ∃ φ, IsIsoAt (a i) (a k) φ x ∧ f k ∘ φ =ᶠ[𝓝 x] f i)

/-- The charts of a union of open pieces: the charts of the pieces, transported. -/
def glueCharts : Set (OpenPartialHomeomorph Y H) :=
  {e' | ∃ i, ∃ e ∈ (a i).charts, e'.source = f i '' e.source ∧ EqOn (e' ∘ f i) e e.source}

include hf in
omit [ClosedUnderRestriction G] in
theorem exists_glueChart (i : ι) (x : W i) :
    ∃ e ∈ (a i).charts, x ∈ e.source ∧ ∃ e' : OpenPartialHomeomorph Y H,
      e'.source = f i '' e.source ∧ EqOn (e' ∘ f i) e e.source := by
  obtain ⟨e, he, hx⟩ := (a i).exists_mem_source x
  have : Nonempty (W i) := ⟨x⟩
  let ψ := (hf i).toOpenPartialHomeomorph (f i)
  have hψ : ∀ z, ψ.symm (f i z) = z := fun z => ψ.left_inv (show z ∈ ψ.source from trivial)
  refine ⟨e, he, hx, ψ.symm ≫ₕ e, Set.ext fun y => ?_, fun z _ => ?_⟩
  · constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨_, hy', ψ.right_inv hy⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨ψ.map_source (show z ∈ ψ.source from trivial), by
        change ψ.symm (f i z) ∈ e.source
        rwa [hψ]⟩
  · change e (ψ.symm (f i z)) = e z
    rw [hψ]

/-- The atlas on a union of compatible open pieces that restricts to the given atlas on each. -/
def glue : MaximalAtlas G Y :=
  generate (glueCharts a f)
    (fun y => by
      obtain ⟨i, x, rfl⟩ := hcover y
      obtain ⟨e, he, hx, e', hs, heq⟩ := exists_glueChart a f hf i x
      exact ⟨e', ⟨i, e, he, hs, heq⟩, hs ▸ mem_image_of_mem _ hx⟩)
    fun e' ⟨i, e, he, hes, heq⟩ d' ⟨k, d, hd, hds, heq'⟩ => G.mem_of_eventuallyEq fun p hp => by
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨x, hx, hxp⟩ : e'.symm p ∈ f i '' e.source := hes ▸ e'.map_target hp1
      obtain ⟨z, hz, hzp⟩ : e'.symm p ∈ f k '' d.source := hds ▸ hp2
      obtain ⟨φ, ⟨e₁, he₁, e₂, he₂, hx₁, hm, heq₁⟩, hφ⟩ :=
        hcompat i k x ⟨z, hzp.trans hxp.symm⟩
      have hφx : φ x = z := (hf k).injective (hφ.self_of_nhds.trans (hxp.trans hzp.symm))
      have hep : e x = p := by rw [← heq hx, Function.comp_apply, hxp, e'.right_inv hp1]
      have hp_t : p ∈ e.target := hep ▸ e.map_source hx
      have hsymm : e.symm p = x := hep ▸ e.left_inv hx
      have hτ₂ : e₂.symm (e₁ x) = φ x := by
        rw [← heq₁ hx₁]
        exact e₂.left_inv (hm hx₁)
      refine ⟨(e.symm ≫ₕ e₁) ≫ₕ (e₂.symm ≫ₕ d),
        G.trans ((a i).compatible e he e₁ he₁) ((a k).compatible e₂ he₂ d hd), ?_, ?_⟩
      · refine ⟨⟨hp_t, ?_⟩, ?_, ?_⟩
        · change e.symm p ∈ e₁.source
          rwa [hsymm]
        · change e₁ (e.symm p) ∈ e₂.target
          rw [hsymm, ← heq₁ hx₁]
          exact e₂.map_source (hm hx₁)
        · change e₂.symm (e₁ (e.symm p)) ∈ d.source
          rwa [hsymm, hτ₂, hφx]
      · have hc : Tendsto e.symm (𝓝 p) (𝓝 x) := hsymm ▸ e.symm.continuousAt hp_t
        have hcφ : ContinuousAt φ x := IsIsoAt.continuousAt
          (a := a i) (b := a k) ⟨e₁, he₁, e₂, he₂, hx₁, hm, heq₁⟩
        filter_upwards [e.open_target.mem_nhds hp_t,
          hc.eventually (hφ.and ((e₁.open_source.eventually_mem hx₁).and
            (hcφ.eventually (d.open_source.eventually_mem (hφx.symm ▸ hz)))))] with q hq hq'
        obtain ⟨hq1, hq2, hq3⟩ := hq'
        set w := e.symm q
        have hw : w ∈ e.source := e.map_target hq
        have h1 : e'.symm q = f i w := by
          rw [← e.right_inv hq, ← heq hw]
          exact e'.left_inv (hes.symm ▸ mem_image_of_mem _ hw)
        change d' (e'.symm q) = d (e₂.symm (e₁ w))
        rw [h1, ← heq₁ hq2, Function.comp_apply, e₂.left_inv (hm hq2), ← heq' hq3,
          Function.comp_apply, ← hq1, Function.comp_apply]

theorem isIsoAt_glue (i : ι) (x : W i) :
    IsIsoAt (a i) (glue a f hf hcover hcompat) (f i) x := by
  obtain ⟨e, he, hx, e', hs, heq⟩ := exists_glueChart a f hf i x
  exact ⟨e, he, e', subset_generate _ _ ⟨i, e, he, hs, heq⟩, hx,
    fun z hz => hs.symm ▸ mem_image_of_mem _ hz, heq⟩

end Glue

end MaximalAtlas
