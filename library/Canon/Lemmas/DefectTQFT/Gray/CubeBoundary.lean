/-
Maps of the boundary of a cube, glued facet by facet and coned.
-/
import Canon.Lemmas.DefectTQFT.Gray.CubeExtension
import Canon.Lemmas.DefectTQFT.Gray.PLCone

/-!
# Extending maps of the boundary of a cube

A map that is piecewise affine on each facet of the unit cube is piecewise affine on the whole
boundary. A pair of inverse such maps of the boundary keeping every face extends, by coning from
the centre, to a pair of inverse piecewise affine maps of space keeping the cube and its faces.

## Main definitions and results

* `DefectTQFT.IsPiecewiseAffineOn s f`, with `union` and `iUnion` over closed sets.
* `DefectTQFT.cubeFrontier`.
* `DefectTQFT.exists_cubeMap_extension`.
-/

open Set

namespace DefectTQFT

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map that is continuous on a set and takes at each of its points the value of one of finitely
many affine maps. -/
structure IsPiecewiseAffineOn (s : Set E) (f : E → F) : Prop where
  continuousOn : ContinuousOn f s
  exists_finset : ∃ A : Finset (E →ᵃ[ℝ] F), ∀ x ∈ s, ∃ a ∈ A, f x = a x

/-- A piecewise affine map is so on every set. -/
theorem IsPiecewiseAffine.piecewiseAffineOn {f : E → F} (hf : IsPiecewiseAffine f) (s : Set E) :
    IsPiecewiseAffineOn s f :=
  let ⟨A, hA⟩ := hf.exists_finset
  ⟨hf.continuous.continuousOn, A, fun x _ => hA x⟩

namespace IsPiecewiseAffineOn

variable {s t : Set E} {f g : E → F}

/-- Equality on the set suffices. -/
theorem congr (hf : IsPiecewiseAffineOn s f) (h : EqOn g f s) : IsPiecewiseAffineOn s g :=
  let ⟨A, hA⟩ := hf.exists_finset
  ⟨hf.continuousOn.congr h, A, fun x hx => h hx ▸ hA x hx⟩

/-- A smaller set. -/
theorem mono (hf : IsPiecewiseAffineOn s f) (h : t ⊆ s) : IsPiecewiseAffineOn t f :=
  let ⟨A, hA⟩ := hf.exists_finset
  ⟨hf.continuousOn.mono h, A, fun x hx => hA x (h hx)⟩

/-- Composition. -/
theorem comp {u : Set F} {h : F → G} (hh : IsPiecewiseAffineOn u h)
    (hf : IsPiecewiseAffineOn s f) (hm : MapsTo f s u) : IsPiecewiseAffineOn s
      fun x => h (f x) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  obtain ⟨B, hB⟩ := hh.exists_finset
  refine ⟨hh.continuousOn.comp hf.continuousOn hm, (B ×ˢ A).image fun p => p.1.comp p.2,
    fun x hx => ?_⟩
  obtain ⟨a, ha, ea⟩ := hA x hx
  obtain ⟨b, hb, eb⟩ := hB _ (hm hx)
  exact ⟨b.comp a, Finset.mem_image.2 ⟨(b, a), Finset.mem_product.2 ⟨hb, ha⟩, rfl⟩,
    by rw [eb, ea]; rfl⟩

/-- Finitely many closed sets. -/
theorem iUnion {κ : Type*} [Finite κ] {S : κ → Set E} (hS : ∀ k, IsClosed (S k))
    (hf : ∀ k, IsPiecewiseAffineOn (S k) f) : IsPiecewiseAffineOn (⋃ k, S k) f := by
  classical
  cases nonempty_fintype κ
  choose A hA using fun k => (hf k).exists_finset
  refine ⟨(locallyFinite_of_finite S).continuousOn_iUnion hS fun k => (hf k).continuousOn,
    Finset.univ.biUnion A, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain ⟨a, ha, e⟩ := hA k x hk
  exact ⟨a, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, ha⟩, e⟩

end IsPiecewiseAffineOn

/-- A piecewise affine map of a polyhedral sphere around `c`, coned from `c`, is piecewise
affine. -/
theorem isPiecewiseAffine_coneExtend_translate [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ]
    [Nonempty κ] {ℓ : κ → E →L[ℝ] ℝ} (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) {c : E} {h : E → E}
    {s : Set E} (hh : IsPiecewiseAffineOn s h)
    (φ : {x // polyGauge ℓ x = 1} → {x // polyGauge ℓ x = 1}) (hφ : ∀ x, (φ x).1 = h (x.1 + c) - c)
    (hs : ∀ x : {x // polyGauge ℓ x = 1}, x.1 + c ∈ s) :
    IsPiecewiseAffine fun q => coneExtend ℓ φ (q - c) + c := by
  classical
  obtain ⟨A, hA⟩ := hh.exists_finset
  set A' := A.image fun a => (AffineEquiv.constVAdd ℝ E (-c)).toAffineMap.comp
    (a.comp (AffineEquiv.constVAdd ℝ E c).toAffineMap)
  have hsel : ∀ x, ∃ a ∈ A', (φ x).1 = a x.1 := fun x => by
    obtain ⟨a, ha, e⟩ := hA _ (hs x)
    exact ⟨_, Finset.mem_image_of_mem _ ha, by simp [hφ, e, add_comm c, sub_eq_neg_add]⟩
  have hc : Continuous φ := Topology.IsInducing.subtypeVal.continuous_iff.2
    (((hh.continuousOn.comp_continuous (continuous_subtype_val.add continuous_const) hs).sub
      continuous_const).congr fun x => (hφ x).symm)
  obtain ⟨B, hB⟩ := exists_finset_coneExtend hℓ A' hsel
  have hce : IsPiecewiseAffine (coneExtend ℓ φ) :=
    ⟨continuous_coneExtend hℓ A' hsel hc, B.image LinearMap.toAffineMap, fun x =>
      let ⟨b, hb, e⟩ := hB x
      ⟨b.toAffineMap, Finset.mem_image_of_mem _ hb, e⟩⟩
  exact (hce.comp (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const c))).add
    (IsPiecewiseAffine.const c)

/-- Inverse piecewise affine maps of a polyhedral sphere around `c` extend to inverse piecewise
affine maps of space keeping the ball. -/
theorem exists_ball_extension [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ] [Nonempty κ]
    {ℓ : κ → E →L[ℝ] ℝ} (hℓ : ∀ x ≠ 0, 0 < polyGauge ℓ x) {c : E} {s B : Set E} {f g : E → E}
    (hs : ∀ q, polyGauge ℓ (q - c) = 1 ↔ q ∈ s) (hB : ∀ q, polyGauge ℓ (q - c) ≤ 1 ↔ q ∈ B)
    (hf : IsPiecewiseAffineOn s f) (hg : IsPiecewiseAffineOn s g) (hfm : MapsTo f s s)
    (hgm : MapsTo g s s) (hgf : ∀ q ∈ s, g (f q) = q) (hfg : ∀ q ∈ s, f (g q) = q) :
    ∃ T T' : E → E, IsPiecewiseAffine T ∧ IsPiecewiseAffine T' ∧ MapsTo T B B ∧ MapsTo T' B B ∧
      (∀ q, T' (T q) = q) ∧ (∀ q, T (T' q) = q) ∧ EqOn T f s ∧ EqOn T' g s := by
  have mem : ∀ x : {x // polyGauge ℓ x = 1}, x.1 + c ∈ s := fun x =>
    (hs _).1 (by rw [add_sub_cancel_right]; exact x.2)
  let lift : ∀ h : E → E, MapsTo h s s → {x // polyGauge ℓ x = 1} → {x // polyGauge ℓ x = 1} :=
    fun h hm x => ⟨h (x.1 + c) - c, (hs _).2 (hm (mem x))⟩
  have eq : ∀ (h : E → E) (hm : MapsTo h s s),
      EqOn (fun q => coneExtend ℓ (lift h hm) (q - c) + c) h s := by
    intro h hm q hq
    have := coneExtend_coe (f := lift h hm) ⟨q - c, (hs _).2 hq⟩
    simp only at this
    simp only [this, lift, sub_add_cancel]
  have into : ∀ φ : {x // polyGauge ℓ x = 1} → {x // polyGauge ℓ x = 1},
      MapsTo (fun q => coneExtend ℓ φ (q - c) + c) B B := fun φ q hq => by
    refine (hB _).1 ?_
    simp only [add_sub_cancel_right, polyGauge_coneExtend hℓ]
    exact (hB _).2 hq
  have hgf₀ : ∀ x, lift g hgm (lift f hfm x) = x := fun x => Subtype.ext (by
    simp only [lift, sub_add_cancel, hgf _ (mem x), add_sub_cancel_right])
  have hfg₀ : ∀ x, lift f hfm (lift g hgm x) = x := fun x => Subtype.ext (by
    simp only [lift, sub_add_cancel, hfg _ (mem x), add_sub_cancel_right])
  refine ⟨_, _, isPiecewiseAffine_coneExtend_translate hℓ hf (lift f hfm) (fun _ => rfl) mem,
    isPiecewiseAffine_coneExtend_translate hℓ hg (lift g hgm) (fun _ => rfl) mem,
    into _, into _, fun q => ?_, fun q => ?_, eq f hfm, eq g hgm⟩
  · simp only [add_sub_cancel_right, coneExtend_coneExtend hℓ hgf₀, sub_add_cancel]
  · simp only [add_sub_cancel_right, coneExtend_coneExtend hℓ hfg₀, sub_add_cancel]

variable {ι : Type*}

/-- The facet of the unit cube where the coordinate `i` is `1` for `true` and `0` for `false`. -/
def cubeFacet (p : ι × Bool) : Set (ι → ℝ) :=
  Icc 0 1 ∩ {q | q p.1 = if p.2 then 1 else 0}

/-- The boundary of the unit cube. -/
def cubeFrontier (ι : Type*) : Set (ι → ℝ) := ⋃ p : ι × Bool, cubeFacet p

/-- Facets are closed. -/
theorem isClosed_cubeFacet (p : ι × Bool) : IsClosed (cubeFacet p) :=
  isClosed_Icc.inter (isClosed_eq (continuous_apply p.1) continuous_const)

/-- The boundary consists of the points of the cube with an extreme coordinate. -/
theorem mem_cubeFrontier {q : ι → ℝ} :
    q ∈ cubeFrontier ι ↔ q ∈ Icc (0 : ι → ℝ) 1 ∧ ∃ i, q i = 0 ∨ q i = 1 := by
  simp only [cubeFrontier, cubeFacet, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Prod.exists,
    Bool.exists_bool, if_true, if_neg (Bool.false_ne_true)]
  constructor
  · rintro ⟨i, h | h⟩
    exacts [⟨h.1, i, .inl h.2⟩, ⟨h.1, i, .inr h.2⟩]
  · rintro ⟨h, i, h' | h'⟩
    exacts [⟨i, .inl ⟨h, h'⟩⟩, ⟨i, .inr ⟨h, h'⟩⟩]

/-- A map piecewise affine on each facet is so on the boundary. -/
theorem IsPiecewiseAffineOn.cubeFrontier [Fintype ι] {f : (ι → ℝ) → F}
    (hf : ∀ p, IsPiecewiseAffineOn (cubeFacet p) f) :
    IsPiecewiseAffineOn (cubeFrontier ι) f :=
  IsPiecewiseAffineOn.iUnion isClosed_cubeFacet hf

/-- A map of the boundary that keeps every face. -/
def KeepsFaces (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ p : ι × Bool, MapsTo f (cubeFacet p) (cubeFacet p)

section Cone

/-- The functionals whose maximum is the gauge of the cube around its centre. -/
noncomputable def cubeFunctional (p : ι × Bool) : (ι → ℝ) →L[ℝ] ℝ :=
  (if p.2 then (2 : ℝ) else -2) • ContinuousLinearMap.proj p.1

variable [Fintype ι] [Nonempty ι]

/-- The gauge is at most `r` when every coordinate is within `r / 2` of zero. -/
theorem polyGauge_cube_le {q : ι → ℝ} {r : ℝ} :
    polyGauge cubeFunctional q ≤ r ↔ ∀ i, 2 * q i ≤ r ∧ -(2 * q i) ≤ r := by
  simp only [polyGauge, Finset.sup'_le_iff, Finset.mem_univ, true_implies, Prod.forall,
    Bool.forall_bool]
  simp [cubeFunctional, and_comm]

/-- The gauge is positive away from zero. -/
theorem polyGauge_cube_pos : ∀ q : ι → ℝ, q ≠ 0 →
    0 < polyGauge cubeFunctional q := fun q hq => by
  by_contra h
  refine hq (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := polyGauge_cube_le.1 (not_lt.1 h) i
  simp only [Pi.zero_apply]
  linarith

/-- Coordinates seen from the centre of the cube. -/
theorem polyGauge_sub_half_le {q : ι → ℝ} :
    polyGauge cubeFunctional (q - fun _ => (1 / 2 : ℝ)) ≤ 1 ↔ q ∈ Icc (0 : ι → ℝ) 1 := by
  simp only [polyGauge_cube_le, mem_Icc, Pi.le_def, Pi.sub_apply, Pi.zero_apply, Pi.one_apply,
    ← forall_and]
  refine forall_congr' fun i => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The boundary seen from the centre is the unit sphere of the gauge. -/
theorem polyGauge_sub_half_eq {q : ι → ℝ} :
    polyGauge cubeFunctional (q - fun _ => (1 / 2 : ℝ)) = 1 ↔ q ∈ cubeFrontier ι := by
  rw [mem_cubeFrontier]
  constructor
  · intro h
    refine ⟨polyGauge_sub_half_le.1 h.le, ?_⟩
    obtain ⟨⟨i, b⟩, hi⟩ := exists_polyGauge_eq cubeFunctional (q - fun _ => (1 / 2 : ℝ))
    rw [h] at hi
    refine ⟨i, ?_⟩
    cases b <;> simp [cubeFunctional] at hi
    · left; linarith
    · right; linarith
  · rintro ⟨h, i, hi⟩
    refine le_antisymm (polyGauge_sub_half_le.2 h) ?_
    obtain ⟨b, hb⟩ : ∃ b, cubeFunctional (i, b) (q - fun _ => (1 / 2 : ℝ)) = 1 := by
      rcases hi with hi | hi
      · exact ⟨false, by simp [cubeFunctional, hi]⟩
      · exact ⟨true, by simp [cubeFunctional, hi]; norm_num⟩
    exact hb.symm.le.trans
      (Finset.le_sup' (fun p => cubeFunctional p (q - fun _ => (1 / 2 : ℝ)))
        (Finset.mem_univ (i, b)))

omit [Fintype ι] [Nonempty ι] in
/-- A map of the boundary keeping the faces keeps the boundary. -/
theorem KeepsFaces.mapsTo {f : (ι → ℝ) → ι → ℝ} (hf : KeepsFaces f) :
    MapsTo f (cubeFrontier ι) (cubeFrontier ι) := fun q hq => by
  obtain ⟨p, hp⟩ := mem_iUnion.1 hq
  exact mem_iUnion.2 ⟨p, hf p hp⟩

omit [Fintype ι] [Nonempty ι] in
/-- A map agreeing on the boundary with one keeping the faces keeps the faces of the cube. -/
theorem KeepsFaces.isCubeMap {f T : (ι → ℝ) → ι → ℝ} (hf : KeepsFaces f)
    (hT : MapsTo T (Icc 0 1) (Icc 0 1)) (h : EqOn T f (cubeFrontier ι)) : IsCubeMap T where
  mapsTo := hT
  face_zero q hq i hi := by
    have hm : q ∈ cubeFacet (i, false) := ⟨hq, by simp [hi]⟩
    simpa [h (mem_iUnion.2 ⟨_, hm⟩)] using (hf _ hm).2
  face_one q hq i hi := by
    have hm : q ∈ cubeFacet (i, true) := ⟨hq, by simp [hi]⟩
    simpa [h (mem_iUnion.2 ⟨_, hm⟩)] using (hf _ hm).2

/-- Inverse maps of the boundary keeping the faces extend to inverse piecewise affine maps of
space keeping the cube and its faces. -/
theorem exists_cubeMap_extension {f g : (ι → ℝ) → ι → ℝ}
    (hf : IsPiecewiseAffineOn (cubeFrontier ι) f) (hg : IsPiecewiseAffineOn (cubeFrontier ι) g)
    (hfm : KeepsFaces f) (hgm : KeepsFaces g) (hgf : ∀ q ∈ cubeFrontier ι, g (f q) = q)
    (hfg : ∀ q ∈ cubeFrontier ι, f (g q) = q) :
    ∃ T T' : (ι → ℝ) → ι → ℝ, IsPiecewiseAffine T ∧ IsPiecewiseAffine T' ∧ IsCubeMap T ∧
      IsCubeMap T' ∧ (∀ q, T' (T q) = q) ∧ (∀ q, T (T' q) = q) ∧
      EqOn T f (cubeFrontier ι) ∧ EqOn T' g (cubeFrontier ι) := by
  obtain ⟨T, T', hT, hT', hm, hm', h1, h2, e, e'⟩ := exists_ball_extension
    (E := ι → ℝ) (c := fun _ => 1 / 2) polyGauge_cube_pos
    (fun _ => polyGauge_sub_half_eq) (fun _ => polyGauge_sub_half_le) hf hg hfm.mapsTo
    hgm.mapsTo hgf hfg
  exact ⟨T, T', hT, hT', hfm.isCubeMap hm e, hgm.isCubeMap hm' e', h1, h2, e, e'⟩

end Cone

end DefectTQFT
