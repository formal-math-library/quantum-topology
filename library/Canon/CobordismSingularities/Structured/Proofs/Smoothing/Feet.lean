import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The feet of a family near another one

Let a family have a defect, so that near it every point has a foot in it, and let a family over
the parameters times the interval start as this one, stay near it, and have its tangent spaces
mapped injectively by the derivatives of the foot.  The points over one foot form a compact set,
so on each member the foot is a bijection onto the member of the first family: it is a
local homeomorphism, and the existence and the uniqueness of a point over a given foot are
open and closed conditions along the interval.  The inverse is smooth along fibres, and for
banded families it has their supports and symmetries and commutes with their projections.

## Main definitions

* `CobordismSingularities.StrataSmoothing.foot g q`: the foot of a point over the interval.
* `IsFootFamily d S g W Z`: the hypotheses.
* `IsFootInverse g W Z G`: `G` takes a point to the point of `Z` with the same foot.

## Main results

* `IsFootFamily.exists_footInverse`
* `isCompact_over_foot`: compactness over a foot inside a compact part.
* `exists_isOpen_compact_over`: nearness of times gives it for a family compact over the compact
  sets of times and parameters.
* `exists_isOpen_injOn_tangent`: nearness of tangent projections gives the injectivity.
* `StrataCoords.IsBandedDefect.footInverse_flip`, `footInverse_radial`, `footInverse_slide`,
  `footInverse_proj`: the compatibilities.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace CobordismSingularities.StrataSmoothing

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [FiniteDimensional ℝ E] {d : ℕ} {S W : Set (E × V)} {g : E × V → E}
  {Z : Set (E × (V × I))} {G : E × (V × I) → E}

/-- The points over the interval above a set. -/
def overBase (W : Set (E × V)) : Set (E × (V × I)) :=
  (fun q : E × (V × I) ↦ (q.1, q.2.1)) ⁻¹' W

/-- The foot of a point over the interval. -/
def foot (g : E × V → E) (q : E × (V × I)) : E :=
  q.1 - g (q.1, q.2.1)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- The points over an open set form an open set. -/
theorem isOpen_overBase (hW : IsOpen W) : IsOpen (overBase W) :=
  hW.preimage (continuous_fst.prodMk continuous_snd.fst)

/-- A family `Z` over the interval, starting as the family `S`, in the domain of a defect of
`S`, with the points over each foot compact and the tangent spaces mapped injectively by the
foot. -/
structure IsFootFamily (d : ℕ) (S : Set (E × V)) (g : E × V → E)
    (W : Set (E × V)) (Z : Set (E × (V × I))) : Prop where
  submanifold_base : IsFibrewiseSubmanifold d S
  isOpen : IsOpen W
  subset : S ⊆ W
  smooth : IsSmoothAlongFibres g W
  eq_zero : ∀ q ∈ S, g q = 0
  foot_mem : ∀ q ∈ W, (q.1 - g q, q.2) ∈ S
  submanifold : IsFibrewiseSubmanifold d Z
  compact_over : ∀ x v, (x, v) ∈ S → IsCompact {z | z ∈ Z ∧ z.2.1 = v ∧ foot g z = x}
  mem : ∀ z ∈ Z, (z.1, z.2.1) ∈ W
  mem_zero_iff : ∀ e v, (e, (v, (0 : I))) ∈ Z ↔ (e, v) ∈ S
  injOn : ∀ z ∈ Z, InjOn (1 - fibreDeriv g (z.1, z.2.1) : E →L[ℝ] E)
    (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ Z} z.1))

/-- `G` takes each point in the domain of the defect to the point of `Z` with the same foot,
which is unique, and is smooth along fibres. -/
structure IsFootInverse (g : E × V → E) (W : Set (E × V)) (Z : Set (E × (V × I)))
    (G : E × (V × I) → E) : Prop where
  smooth : IsSmoothAlongFibres G (overBase W)
  mem : ∀ q ∈ overBase W, (G q, q.2) ∈ Z
  foot_eq : ∀ q ∈ overBase W, foot g (G q, q.2) = foot g q
  unique : ∀ z ∈ Z, ∀ z' ∈ Z, z.2 = z'.2 → foot g z = foot g z' → z = z'

omit [FiniteDimensional ℝ E] in
/-- A derivative with a left inverse up to an injective map is injective. -/
theorem injective_of_comp_eq {T F : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : T → E} {f' : E → F} {D : T →L[ℝ] E}
    {D' : E →L[ℝ] F} {ι : T →L[ℝ] F} {x : T} (hι : Function.Injective ι)
    (hd : HasFDerivAt f D x) (hd' : HasFDerivAt f' D' (f x))
    (he : (fun y ↦ f' (f y)) =ᶠ[𝓝 x] ι) : Function.Injective D := fun v w hvw ↦ hι <| by
  have h := (he.hasFDerivAt_iff.1 (hd'.comp x hd)).unique ι.hasFDerivAt
  rw [← h]
  simp [hvw]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a map into a set is tangent to it. -/
theorem mem_span_tangentConeAt_of_map {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : T → E} {D : T →L[ℝ] E} {M : Set E} {x : T} (hd : HasFDerivAt f D x)
    (hM : ∀ᶠ y in 𝓝 x, f y ∈ M) (v : T) : D v ∈ Submodule.span ℝ (tangentConeAt ℝ M (f x)) := by
  have h := (hd.hasFDerivWithinAt (s := {y | f y ∈ M})).mapsTo_tangent_cone
    (show v ∈ tangentConeAt ℝ {y | f y ∈ M} x by rw [tangentConeAt_of_mem_nhds hM]; trivial)
  exact Submodule.subset_span (tangentConeAt_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy) h)

namespace IsFootFamily

variable (h : IsFootFamily d S g W Z)
include h

/-- The foot is smooth along fibres. -/
theorem isSmoothAlongFibres_foot : IsSmoothAlongFibres (foot g) (overBase W) :=
  ((IsSmoothAlongFibres.of_contDiff (P := V × I) (U := overBase W) contDiff_id).add
    ((h.smooth.pullback continuous_fst).comp_left (-ContinuousLinearMap.id ℝ E))).congr
      (isOpen_overBase h.isOpen) fun _ _ ↦ sub_eq_add_neg _ _

/-- The derivative of the foot. -/
theorem hasFDerivAt_foot {q : E × (V × I)} (hq : q ∈ overBase W) :
    HasFDerivAt (fun e ↦ foot g (e, q.2)) (1 - fibreDeriv g (q.1, q.2.1)) q.1 :=
  (hasFDerivAt_id q.1).sub (h.smooth.hasFDerivAt (q := (q.1, q.2.1)) hq)

/-- The foot of a point over the base family is the point. -/
theorem foot_eq_self {q : E × (V × I)} (hq : (q.1, q.2.1) ∈ S) : foot g q = q.1 := by
  simp [foot, h.eq_zero _ hq]

/-- Near each of its points the family is the graph of a map of the feet. -/
theorem exists_local {z₀ : E × (V × I)} (hz₀ : z₀ ∈ Z) :
    ∃ (O O' : Set (E × (V × I))) (sec : E × (V × I) → E), IsOpen O ∧ IsOpen O' ∧ z₀ ∈ O' ∧
      IsSmoothAlongFibres sec O ∧ (∀ y ∈ O, (sec y, y.2) ∈ Z) ∧
      (∀ y ∈ O, (y.1, y.2.1) ∈ S → foot g (sec y, y.2) = y.1) ∧
      ∀ z ∈ Z, z ∈ O' → (foot g z, z.2) ∈ O ∧ sec (foot g z, z.2) = z.1 := by
  have hS' : IsFibrewiseSubmanifold d (overBase S) := h.submanifold_base.preimage continuous_fst
  have hz₀W : z₀ ∈ overBase W := h.mem z₀ hz₀
  set y₀ : E × (V × I) := (foot g z₀, z₀.2)
  have hy₀ : y₀ ∈ overBase S := h.foot_mem _ hz₀W
  obtain ⟨Φ, L, hzΦ, hL, hΦ2, hΦs, hΦi, hΦm⟩ := h.submanifold z₀ hz₀
  obtain ⟨Ψ, L', hyΨ, hL', hΨ2, hΨs, hΨi, hΨm⟩ := hS' y₀ hy₀
  have : CompleteSpace L' := FiniteDimensional.complete ℝ L'
  have hΦi2 : ∀ y ∈ Φ.target, (Φ.symm y).2 = y.2 := fun y hy ↦ by
    rw [← hΦ2 _ (Φ.map_target hy), Φ.right_inv hy]
  have hleft : ∀ M : Submodule ℝ E, ∃ π : E →L[ℝ] M, ∀ v : M, π v = v := fun M ↦ by
    obtain ⟨π, hπ⟩ := M.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype M)
    exact ⟨LinearMap.toContinuousLinearMap π, LinearMap.congr_fun hπ⟩
  obtain ⟨π, hπ⟩ := hleft L
  obtain ⟨π', hπ'⟩ := hleft L'
  -- the parametrisation of the family
  let c : L × (V × I) → E × (V × I) := fun x ↦ ((x.1 : E), x.2)
  have hc : Continuous c := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let p : L × (V × I) → E := fun x ↦ (Φ.symm (c x)).1
  have hp : IsSmoothAlongFibres p (c ⁻¹' Φ.target) := hΦi.comp_right Φ.open_target L.subtypeL
  have hpsymm : ∀ x ∈ c ⁻¹' Φ.target, Φ.symm (c x) = (p x, x.2) :=
    fun x hx ↦ Prod.ext rfl (hΦi2 _ hx)
  have hpZ : ∀ x ∈ c ⁻¹' Φ.target, (p x, x.2) ∈ Z := fun x hx ↦ by
    rw [← hpsymm x hx, hΦm _ (Φ.map_target hx), Φ.right_inv hx]
    exact x.1.2
  let O₁ := c ⁻¹' Φ.target
  have hO₁ : IsOpen O₁ := Φ.open_target.preimage hc
  have hfp : IsSmoothAlongFibres (fun x ↦ foot g (p x, x.2)) O₁ :=
    h.isSmoothAlongFibres_foot.comp hp hO₁ (isOpen_overBase h.isOpen)
      fun x hx ↦ h.mem _ (hpZ x hx)
  let O₂ := O₁ ∩ (fun x ↦ (foot g (p x, x.2), x.2)) ⁻¹' Ψ.source
  have hO₂ : IsOpen O₂ := (hfp.continuousOn.prodMk
    continuous_snd.continuousOn).isOpen_inter_preimage hO₁ Ψ.open_source
  let f : L × (V × I) → L' := fun x ↦ π' (Ψ (foot g (p x, x.2), x.2)).1
  have hf : IsSmoothAlongFibres f O₂ :=
    (hΨs.comp (hfp.mono inter_subset_left) hO₂ Ψ.open_source fun x hx ↦ hx.2).comp_left π'
  have hfcoe : ∀ x ∈ O₂, (f x : E) = (Ψ (foot g (p x, x.2), x.2)).1 := fun x hx ↦
    congrArg Subtype.val
      (hπ' ⟨_, (hΨm _ hx.2).1 (h.foot_mem _ (h.mem _ (hpZ x hx.1)))⟩)
  -- its base point
  set l₀ : L := ⟨(Φ z₀).1, (hΦm z₀ hzΦ).1 hz₀⟩
  set x₀ : L × (V × I) := (l₀, z₀.2)
  have hcx₀ : c x₀ = Φ z₀ := Prod.ext rfl (hΦ2 z₀ hzΦ).symm
  have hx₀ : x₀ ∈ O₁ := by
    show c x₀ ∈ Φ.target
    rw [hcx₀]
    exact Φ.map_source hzΦ
  have hpx₀ : p x₀ = z₀.1 := by
    show (Φ.symm (c x₀)).1 = z₀.1
    rw [hcx₀, Φ.left_inv hzΦ]
  have hx₀₂ : x₀ ∈ O₂ := ⟨hx₀, by
    show (foot g (p x₀, z₀.2), z₀.2) ∈ Ψ.source
    rw [hpx₀]
    exact hyΨ⟩
  -- the derivative is an isomorphism
  have hinj : Function.Injective (fibreDeriv f x₀) := by
    have hdp : HasFDerivAt (fun l ↦ p (l, x₀.2)) (fibreDeriv p x₀) l₀ := hp.hasFDerivAt hx₀
    have hmemO₁ : ∀ᶠ l in 𝓝 l₀, (l, x₀.2) ∈ O₁ :=
      (hO₁.preimage (Continuous.prodMk_left x₀.2)).mem_nhds hx₀
    have hpinj : Function.Injective (fibreDeriv p x₀) := by
      refine injective_of_comp_eq (f' := fun e ↦ (Φ (e, x₀.2)).1) (ι := L.subtypeL)
        Subtype.val_injective hdp (hΦs.hasFDerivAt (q := (p (l₀, x₀.2), x₀.2)) ?_)
        (hmemO₁.mono fun l hl ↦ ?_)
      · rw [← hpsymm x₀ hx₀]
        exact Φ.map_target hx₀
      · show (Φ (p (l, x₀.2), x₀.2)).1 = l
        rw [← hpsymm (l, x₀.2) hl, Φ.right_inv hl]
    have hdfoot : HasFDerivAt (fun e ↦ foot g (e, x₀.2)) (1 - fibreDeriv g (z₀.1, z₀.2.1))
        (p (l₀, x₀.2)) := by
      show HasFDerivAt _ _ (p x₀)
      rw [hpx₀]
      exact h.hasFDerivAt_foot hz₀W
    have hdΨ : HasFDerivAt (fun e ↦ (Ψ (e, x₀.2)).1) (fibreDeriv (fun q ↦ (Ψ q).1) y₀)
        (foot g (p (l₀, x₀.2), x₀.2)) := by
      show HasFDerivAt _ _ (foot g (p x₀, z₀.2))
      rw [hpx₀]
      exact hΨs.hasFDerivAt hyΨ
    have hΨinj : Function.Injective (fibreDeriv (fun q ↦ (Ψ q).1) y₀) := by
      refine injective_of_comp_eq (f' := fun e ↦ (Ψ.symm (e, x₀.2)).1)
        (ι := ContinuousLinearMap.id ℝ E) Function.injective_id
        (f := fun e ↦ (Ψ (e, x₀.2)).1) (x := y₀.1) (hΨs.hasFDerivAt hyΨ)
        (hΨi.hasFDerivAt (q := ((Ψ y₀).1, x₀.2)) ?_) ?_
      · rw [show (((Ψ y₀).1, x₀.2) : E × (V × I)) = Ψ y₀ from Prod.ext rfl (hΨ2 _ hyΨ).symm]
        exact Ψ.map_source hyΨ
      · filter_upwards [(Ψ.open_source.preimage (Continuous.prodMk_left x₀.2)).mem_nhds
          (x := y₀.1) hyΨ] with e he
        show (Ψ.symm ((Ψ (e, x₀.2)).1, x₀.2)).1 = e
        rw [show (((Ψ (e, x₀.2)).1, x₀.2) : E × (V × I)) = Ψ (e, x₀.2) from
          Prod.ext rfl (hΨ2 _ he).symm, Ψ.left_inv he]
    have hdf : HasFDerivAt (fun l ↦ (f (l, x₀.2) : E))
        (((fibreDeriv (fun q ↦ (Ψ q).1) y₀).comp (1 - fibreDeriv g (z₀.1, z₀.2.1))).comp
          (fibreDeriv p x₀)) l₀ := by
      have hd : HasFDerivAt (fun l ↦ foot g (p (l, x₀.2), x₀.2)) _ l₀ :=
        HasFDerivAt.comp (g := fun e ↦ foot g (e, x₀.2)) l₀ hdfoot hdp
      refine (HasFDerivAt.comp (g := fun e ↦ (Ψ (e, x₀.2)).1) l₀ hdΨ hd).congr_of_eventuallyEq ?_
      filter_upwards [(hO₂.preimage (Continuous.prodMk_left x₀.2)).mem_nhds (x := l₀) hx₀₂]
        with l hl
      exact hfcoe _ hl
    have he := hdf.unique (L'.subtypeL.hasFDerivAt.comp l₀ (hf.hasFDerivAt (q := x₀) hx₀₂))
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hpinj ?_
    rw [map_zero]
    have hv' : fibreDeriv (fun q ↦ (Ψ q).1) y₀
        ((1 - fibreDeriv g (z₀.1, z₀.2.1) : E →L[ℝ] E) (fibreDeriv p x₀ v)) = 0 :=
      (DFunLike.congr_fun he v).trans (congrArg Subtype.val hv)
    refine h.injOn z₀ hz₀ ?_ (Submodule.zero_mem _)
      ((hΨinj (hv'.trans (map_zero _).symm)).trans (map_zero _).symm)
    have := mem_span_tangentConeAt_of_map (M := {e | (e, z₀.2) ∈ Z}) hdp
      (hmemO₁.mono fun l hl ↦ hpZ _ hl) v
    rwa [show p (l₀, x₀.2) = z₀.1 from hpx₀] at this
  obtain ⟨G₀, hx₀G, hG₀O, hG₀, hG₀i⟩ := hf.exists_openPartialHomeomorph hO₂ hx₀₂
    (LinearMap.linearEquivOfInjective (fibreDeriv f x₀).toLinearMap hinj
      (hL.trans hL'.symm)).toContinuousLinearEquiv (ContinuousLinearMap.ext fun v ↦ rfl)
  -- the map of the feet
  let q' : E × (V × I) → L' × (V × I) := fun y ↦ (π' (Ψ y).1, y.2)
  have hq' : ContinuousOn q' Ψ.source :=
    (π'.continuous.comp_continuousOn (continuous_fst.comp_continuousOn Ψ.continuousOn)).prodMk
      continuous_snd.continuousOn
  let O := Ψ.source ∩ q' ⁻¹' G₀.target
  have hO : IsOpen O := hq'.isOpen_inter_preimage Ψ.open_source G₀.open_target
  let q : E × (V × I) → L × (V × I) := fun z ↦ (π (Φ z).1, z.2)
  have hq : ContinuousOn q Φ.source :=
    (π.continuous.comp_continuousOn (continuous_fst.comp_continuousOn Φ.continuousOn)).prodMk
      continuous_snd.continuousOn
  have hG₀2 : ∀ u ∈ G₀.target, (G₀.symm u).2 = u.2 ∧ f (G₀.symm u) = u.1 := fun u hu ↦ by
    have e := (hG₀ _ (G₀.map_target hu)).symm.trans (G₀.right_inv hu)
    exact ⟨congrArg (fun x : L' × (V × I) ↦ x.2) e, congrArg Prod.fst e⟩
  let sec : E × (V × I) → E := fun y ↦ p ((G₀.symm (q' y)).1, y.2)
  have hsymm : ∀ y ∈ O, ((G₀.symm (q' y)).1, y.2) = G₀.symm (q' y) :=
    fun y hy ↦ Prod.ext rfl (hG₀2 _ hy.2).1.symm
  have hsecO : ∀ y ∈ O, ((G₀.symm (q' y)).1, y.2) ∈ O₂ := fun y hy ↦ by
    rw [hsymm y hy]
    exact hG₀O (G₀.map_target hy.2)
  refine ⟨O, Φ.source ∩ q ⁻¹' G₀.source, sec, hO,
    hq.isOpen_inter_preimage Φ.open_source G₀.open_source, ⟨hzΦ, ?_⟩, ?_,
    fun y hy ↦ hpZ _ (hsecO y hy).1, fun y hy hyS ↦ ?_, fun z hz hzO ↦ ?_⟩
  · show q z₀ ∈ G₀.source
    rwa [show q z₀ = x₀ from Prod.ext (hπ l₀) rfl]
  · exact hp.comp (hG₀i.comp ((hΨs.mono inter_subset_left).comp_left π') hO G₀.open_target
      fun y hy ↦ hy.2) hO hO₁ fun y hy ↦ (hsecO y hy).1
  · have h1 : f ((G₀.symm (q' y)).1, y.2) = π' (Ψ y).1 := by
      rw [hsymm y hy]
      exact (hG₀2 _ hy.2).2
    have hs := (hsecO y hy).2
    have h2 : (Ψ (foot g (sec y, y.2), y.2)).1 = (Ψ y).1 :=
      (hfcoe _ (hsecO y hy)).symm.trans ((congrArg Subtype.val h1).trans
        (congrArg Subtype.val (hπ' ⟨_, (hΨm y hy.1).1 hyS⟩)))
    exact congrArg Prod.fst (Ψ.injOn hs hy.1
      (Prod.ext h2 ((hΨ2 _ hs).trans (hΨ2 _ hy.1).symm)))
  · have hcq : c (q z) = Φ z := Prod.ext
      (congrArg Subtype.val (hπ ⟨_, (hΦm z hzO.1).1 hz⟩)) (hΦ2 z hzO.1).symm
    have hpz : p (q z) = z.1 := by
      show (Φ.symm (c (q z))).1 = z.1
      rw [hcq, Φ.left_inv hzO.1]
    have hsrc : (foot g z, z.2) ∈ Ψ.source := by
      have h' := (hG₀O hzO.2).2
      rw [show (z : E × (V × I)) = (z.1, z.2) from rfl, ← hpz]
      exact h'
    have hG : G₀ (q z) = q' (foot g z, z.2) := by
      rw [hG₀ _ hzO.2]
      show (π' (Ψ (foot g (p (q z), z.2), z.2)).1, z.2) = _
      rw [hpz]
    have hO' : (foot g z, z.2) ∈ O := ⟨hsrc, by
      show q' (foot g z, z.2) ∈ G₀.target
      rw [← hG]
      exact G₀.map_source hzO.2⟩
    refine ⟨hO', ?_⟩
    show p ((G₀.symm (q' (foot g z, z.2))).1, z.2) = z.1
    rw [← hG, G₀.left_inv hzO.2]
    exact hpz

/-- Over each point of the base family, at every time there is one point of the family with
that foot. -/
theorem existsUnique_over_foot {x : E} {v : V} (hx : (x, v) ∈ S) (t : I) :
    ∃! e, (e, (v, t)) ∈ Z ∧ foot g (e, (v, t)) = x := by
  choose! O O' sec hO hO' hzO' hsec hsecZ hsecfoot hsecinv using fun z (hz : z ∈ Z) ↦
    h.exists_local hz
  set A : Set (E × (V × I)) := {z | z ∈ Z ∧ z.2.1 = v ∧ foot g z = x}
  have hA : IsCompact A := h.compact_over x v hx
  have htime : Continuous fun z : E × (V × I) ↦ z.2.2 := continuous_snd.snd
  have hline : Continuous fun t : I ↦ ((x, (v, t)) : E × (V × I)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  -- a point over the foot stays
  have hnear : ∀ z ∈ A, ∀ᶠ t in 𝓝 z.2.2, (x, (v, t)) ∈ O z ∧
      ((sec z (x, (v, t)), (v, t)) : E × (V × I)) ∈ A := by
    rintro z ⟨hz, hzv, hzx⟩
    have hz2 : z.2 = (v, z.2.2) := Prod.ext hzv rfl
    have hmem : (x, (v, z.2.2)) ∈ O z := by
      rw [← hz2, ← hzx]
      exact (hsecinv z hz z hz (hzO' z hz)).1
    filter_upwards [((hO z hz).preimage hline).mem_nhds (x := z.2.2) hmem] with t ht
    exact ⟨ht, hsecZ z hz _ ht, rfl, hsecfoot z hz _ ht hx⟩
  have hval : ∀ z (hz : z ∈ A), sec z (x, (v, z.2.2)) = z.1 := by
    rintro z ⟨hz, hzv, hzx⟩
    rw [show ((x, (v, z.2.2)) : E × (V × I)) = (foot g z, z.2) from
      Prod.ext hzx.symm (Prod.ext hzv.symm rfl)]
    exact (hsecinv z hz z hz (hzO' z hz)).2
  -- existence
  have hex : (fun z : E × (V × I) ↦ z.2.2) '' A = univ := by
    refine IsClopen.eq_univ ⟨(hA.image htime).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
      ⟨0, (x, (v, 0)), ⟨(h.mem_zero_iff x v).2 hx, rfl, h.foot_eq_self hx⟩, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hnear z hz).mono fun t ht ↦ ⟨_, ht.2, rfl⟩
  obtain ⟨⟨e, v', t'⟩, ⟨hz, hv', hfz⟩, ht'⟩ : t ∈ (fun z : E × (V × I) ↦ z.2.2) '' A :=
    hex ▸ mem_univ t
  obtain rfl : v = v' := hv'.symm
  obtain rfl : t = t' := ht'.symm
  -- uniqueness
  set P : Set ((E × (V × I)) × (E × (V × I))) := {w | w ∈ A ×ˢ A ∧ w.1.2 = w.2.2 ∧ w.1 ≠ w.2}
  have hP : IsCompact P := by
    have hsub : P = (A ×ˢ A) ∩ ({w | w.1.2 = w.2.2} ∩ ⋂ z ∈ A, (O' z ×ˢ O' z)ᶜ) := by
      ext ⟨z, z'⟩
      simp only [P, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_prod]
      refine and_congr_right fun hzz ↦ and_congr_right fun he ↦ ⟨fun hne u hu hu' ↦ hne ?_,
        fun hall heq ↦ hall z hzz.1 ⟨hzO' z hzz.1.1, heq ▸ hzO' z hzz.1.1⟩⟩
      have h1 := (hsecinv u hu.1 z hzz.1.1 hu'.1).2
      have h2 := (hsecinv u hu.1 z' hzz.2.1 hu'.2).2
      rw [hzz.1.2.2] at h1
      rw [hzz.2.2.2, ← he] at h2
      exact Prod.ext (h1.symm.trans h2) he
    rw [hsub]
    refine (hA.prod hA).inter_right ((isClosed_eq continuous_fst.snd continuous_snd.snd).inter
      (isClosed_biInter fun z hz ↦ ?_))
    exact ((hO' z hz.1).prod (hO' z hz.1)).isClosed_compl
  have htime' : Continuous fun w : (E × (V × I)) × (E × (V × I)) ↦ w.1.2.2 :=
    continuous_fst.snd.snd
  have htwo : (fun w : (E × (V × I)) × (E × (V × I)) ↦ w.1.2.2) '' P = ∅ := by
    by_contra hne
    have huniv := IsClopen.eq_univ (s := _) ⟨(hP.image htime').isClosed,
      isOpen_iff_mem_nhds.2 ?_⟩ (nonempty_iff_ne_empty.2 hne)
    · obtain ⟨⟨z, z'⟩, ⟨⟨hz, hz'⟩, he, hne'⟩, h0⟩ := huniv ▸ mem_univ (0 : I)
      have hS : ∀ u ∈ A, u.2.2 = 0 → u.1 = x := fun u hu hu0 ↦ by
        have huS : (u.1, u.2.1) ∈ S := (h.mem_zero_iff u.1 u.2.1).1 (by
          rw [show (u.1, (u.2.1, (0 : I))) = u from Prod.ext rfl (Prod.ext rfl hu0.symm)]
          exact hu.1)
        exact (h.foot_eq_self huS).symm.trans hu.2.2
      exact hne' (Prod.ext ((hS z hz h0).trans (hS z' hz' (he ▸ h0)).symm) he)
    · rintro _ ⟨⟨z, z'⟩, ⟨⟨hz, hz'⟩, he, hne'⟩, rfl⟩
      have ht : z.2.2 = z'.2.2 := congrArg Prod.snd he
      have hc : ∀ u ∈ A, ContinuousAt (fun t ↦ sec u (x, (v, t))) u.2.2 := fun u hu ↦
        ((hsec u hu.1).continuousOn.continuousAt ((hO u hu.1).mem_nhds
          (hnear u hu).self_of_nhds.1)).comp_of_eq hline.continuousAt rfl
      have hd : sec z (x, (v, z.2.2)) ≠ sec z' (x, (v, z.2.2)) := by
        rw [hval z hz, ht, hval z' hz']
        exact fun e ↦ hne' (Prod.ext e he)
      filter_upwards [hnear z hz, ht ▸ hnear z' hz',
        ((hc z hz).ne_iff_eventually_ne (ht ▸ hc z' hz')).1 hd] with t h1 h2 h3
      exact ⟨(_, _), ⟨⟨h1.2, h2.2⟩, rfl, fun e ↦ h3 (congrArg Prod.fst e)⟩, rfl⟩
  refine ⟨e, ⟨hz, hfz⟩, fun e' he' ↦ by_contra fun hne ↦ ?_⟩
  exact (htwo ▸ mem_image_of_mem _ (show ((e', (v, t)), (e, (v, t))) ∈ P from
    ⟨⟨⟨he'.1, rfl, he'.2⟩, hz, rfl, hfz⟩, rfl, fun he ↦ hne (congrArg Prod.fst he)⟩) :
    t ∈ (∅ : Set I))

/-- **The inverse of the foot.** -/
theorem exists_footInverse : ∃ G, IsFootInverse g W Z G := by
  classical
  have huniq : ∀ z ∈ Z, ∀ z' ∈ Z, z.2 = z'.2 → foot g z = foot g z' → z = z' := by
    rintro ⟨e, v, t⟩ hz ⟨e', v', t'⟩ hz' he hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨u, -, hu⟩ := h.existsUnique_over_foot (h.foot_mem _ (h.mem _ hz)) t
    exact Prod.ext ((hu e ⟨hz, rfl⟩).trans (hu e' ⟨hz', hf.symm⟩).symm) rfl
  have hex : ∀ q, ∃ e, q ∈ overBase W → (e, q.2) ∈ Z ∧ foot g (e, q.2) = foot g q := fun q ↦ by
    by_cases hq : q ∈ overBase W
    · obtain ⟨e, he, -⟩ := h.existsUnique_over_foot (h.foot_mem _ hq) q.2.2
      exact ⟨e, fun _ ↦ he⟩
    · exact ⟨0, fun h' ↦ absurd h' hq⟩
  choose G hG using hex
  refine ⟨G, ⟨⟨fun q hq ↦ ?_, fun k q hq ↦ ?_⟩, fun q hq ↦ (hG q hq).1,
    fun q hq ↦ (hG q hq).2, huniq⟩⟩
  all_goals
    obtain ⟨O, O', sec, hO, -, hzO', hsec, hsecZ, hsecf, hsecinv⟩ := h.exists_local (hG q hq).1
    have hqO : (foot g q, q.2) ∈ O := by
      have hm := (hsecinv _ (hG q hq).1 hzO').1
      rwa [(hG q hq).2] at hm
    have hU := (h.isSmoothAlongFibres_foot.continuousOn.prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage (isOpen_overBase h.isOpen) hO
    have hs : IsSmoothAlongFibres G (overBase W ∩ (fun q ↦ (foot g q, q.2)) ⁻¹' O) := by
      refine (hsec.comp (h.isSmoothAlongFibres_foot.mono inter_subset_left) hU hO
        fun x hx ↦ hx.2).congr hU fun x hx ↦ ?_
      refine congrArg Prod.fst (huniq (G x, x.2) (hG x hx.1).1 (sec (foot g x, x.2), x.2)
        (hsecZ _ hx.2) rfl ?_)
      rw [(hG x hx.1).2]
      exact (hsecf _ hx.2 (h.foot_mem _ hx.1)).symm
  · exact hs.1 q ⟨hq, hqO⟩
  · exact (continuousWithinAt_inter ((((isOpen_overBase h.isOpen).inter
      (hU)).mem_nhds ⟨hq, hq, hqO⟩))).1
        ((hs.2 k q ⟨hq, hqO⟩).mono fun x hx ↦ hx.2.2)

end IsFootFamily

omit [FiniteDimensional ℝ E] in
/-- Where the points over a foot lie in a compact part of the family they form a compact set. -/
theorem isCompact_over_foot (hg : IsSmoothAlongFibres g W) (hZW : ∀ z ∈ Z, (z.1, z.2.1) ∈ W)
    {C : Set (E × (V × I))} (hC : IsCompact C) (hCZ : C ⊆ Z) {x : E} {v : V}
    (hsub : ∀ z ∈ Z, z.2.1 = v → foot g z = x → z ∈ C) :
    IsCompact {z | z ∈ Z ∧ z.2.1 = v ∧ foot g z = x} := by
  have hc : ContinuousOn (fun z ↦ (z.2.1, foot g z)) C :=
    continuous_snd.fst.continuousOn.prodMk (continuous_fst.continuousOn.sub
      (hg.continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        fun z hz ↦ hZW z (hCZ hz)))
  refine hC.of_isClosed_subset ?_ fun z hz ↦ hsub z hz.1 hz.2.1 hz.2.2
  convert hc.preimage_isClosed_of_isClosed hC.isClosed (isClosed_singleton (x := (v, x))) using 1
  refine Set.ext fun z ↦
    ⟨fun hz ↦ ⟨hsub z hz.1 hz.2.1 hz.2.2, Prod.ext hz.2.1 hz.2.2⟩, fun hz ↦ ?_⟩
  exact ⟨hCZ hz.1, congrArg Prod.fst hz.2, congrArg Prod.snd hz.2⟩

omit [FiniteDimensional ℝ E] in
/-- **Nearness of times.** There is an open condition on a foot and a point, met at the points
over an open set of times and parameters, under which a family compact over the compact sets of
these has compact sets of points over its feet. -/
theorem exists_isOpen_compact_over {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {τ : E →L[ℝ] T} {Bx : Set (T × V)} (hBx : IsOpen Bx) :
    ∃ N : Set ((E × V) × E), IsOpen N ∧ (∀ q : E × V, (τ q.1, q.2) ∈ Bx → (q, q.1) ∈ N) ∧
      ∀ {g : E × V → E} {W : Set (E × V)} {Z : Set (E × (V × I))}, IsSmoothAlongFibres g W →
        (∀ z ∈ Z, (z.1, z.2.1) ∈ W) →
        (∀ K : Set (T × (V × I)), (∀ x ∈ K, (x.1, x.2.1) ∈ Bx) → IsCompact K →
          IsCompact (Z ∩ (fun z ↦ (τ z.1, z.2)) ⁻¹' K)) →
        (∀ z ∈ Z, ((foot g z, z.2.1), z.1) ∈ N) → ∀ x v, (τ x, v) ∈ Bx →
          IsCompact {z | z ∈ Z ∧ z.2.1 = v ∧ foot g z = x} := by
  classical
  have := FiniteDimensional.proper ℝ T
  let r : T × V → ℝ := fun y ↦ if (Bxᶜ).Nonempty then min 1 (Metric.infDist y Bxᶜ / 2) else 1
  have hr : Continuous r := by
    by_cases hne : (Bxᶜ).Nonempty
    · simp only [r, if_pos hne]
      exact continuous_const.min ((Metric.continuous_infDist_pt _).div_const 2)
    · simp only [r, if_neg hne]
      exact continuous_const
  have hr0 : ∀ y ∈ Bx, 0 < r y := fun y hy ↦ by
    by_cases hne : (Bxᶜ).Nonempty
    · simp only [r, if_pos hne]
      exact lt_min one_pos
        (half_pos ((hBx.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h ↦ h hy))
    · simp only [r, if_neg hne]
      exact one_pos
  have hball : ∀ y ∈ Bx, ∀ y' : T, dist y' y.1 ≤ r y → (y', y.2) ∈ Bx := fun y hy y' hd ↦ by
    by_contra hn
    have hne : (Bxᶜ).Nonempty := ⟨_, hn⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := y) (show (y', y.2) ∈ Bxᶜ from hn)
    have h2 : r y ≤ Metric.infDist y Bxᶜ / 2 := by simp [r, if_pos hne]
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] at h1
    linarith [hr0 y hy, (dist_nonneg : 0 ≤ dist y' y.1)]
  let π : (E × V) × E → T × V := fun x ↦ (τ x.1.1, x.1.2)
  have hπ : Continuous π :=
    (τ.continuous.comp continuous_fst.fst).prodMk continuous_fst.snd
  refine ⟨{x | π x ∈ Bx ∧ dist (τ x.2) (π x).1 < r (π x)},
    (hBx.preimage hπ).inter (isOpen_lt
      ((τ.continuous.comp continuous_snd).dist (continuous_fst.comp hπ)) (hr.comp hπ)),
    fun q hq ↦ ⟨hq, by simpa [π] using hr0 _ hq⟩, fun {g W Z} hg hZW hcpt hnear x v hx ↦ ?_⟩
  refine isCompact_over_foot hg hZW (hcpt
    (Metric.closedBall (τ x) (r (τ x, v)) ×ˢ ({v} ×ˢ univ)) (fun y hy ↦ ?_)
    ((isCompact_closedBall _ _).prod (isCompact_singleton.prod isCompact_univ)))
    inter_subset_left fun z hz hzv hzx ↦ ⟨hz, ?_, hzv, mem_univ _⟩
  · obtain ⟨hy1, hy2, -⟩ := hy
    rw [mem_singleton_iff.1 hy2]
    exact hball (τ x, v) hx y.1 hy1
  · have h := (hnear z hz).2
    simp only [π, hzx, hzv] at h
    exact h.le

/-- The open condition on a point and a map which gives the injectivity of the foot. -/
theorem exists_isOpen_injOn_tangent (hW : IsOpen W) (hg : IsSmoothAlongFibres g W) (hSW : S ⊆ W)
    (hker : ∀ q ∈ S, LinearMap.ker (fibreDeriv g q).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) :
    ∃ R : Set ((E × V) × (E →L[ℝ] E)), IsOpen R ∧
      (∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ R) ∧
      ∀ q P, (q, P) ∈ R → IsIdempotentElem P → q ∈ W ∧
        InjOn (1 - fibreDeriv g q : E →L[ℝ] E) (LinearMap.range P.toLinearMap) := by
  let test : (E × V) × (E →L[ℝ] E) → E →L[ℝ] E × E := fun z ↦
    ((1 - fibreDeriv g z.1).comp z.2).prod (1 - z.2)
  refine ⟨{z | z.1 ∈ W ∧ Function.Injective (test z)}, ?_, fun q hq P hP hrange ↦ ?_,
    fun q P hz hP ↦ ⟨hz.1, ?_⟩⟩
  · refine ContinuousOn.isOpen_inter_preimage ?_ (hW.preimage continuous_fst)
      ContinuousLinearMap.isOpen_injective
    have h' := (continuousOn_const (c := (1 : E →L[ℝ] E))).sub
      ((hg.fibreDeriv hW).continuousOn.comp continuous_fst.continuousOn (fun z hz ↦ hz :
        MapsTo (Prod.fst : (E × V) × (E →L[ℝ] E) → _) (Prod.fst ⁻¹' W) W))
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      ((h'.clm_comp continuous_snd.continuousOn).prodMk
        (continuousOn_const.sub continuous_snd.continuousOn))
  · refine ⟨hSW hq, (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_⟩
    have h1 : P v - fibreDeriv g q (P v) = 0 := congrArg Prod.fst hv
    have h2 : v - P v = 0 := congrArg Prod.snd hv
    have h3 : fibreDeriv g q (P v) = 0 := by
      have : P v ∈ LinearMap.ker (fibreDeriv g q).toLinearMap := by
        rw [hker q hq, ← hrange]
        exact ⟨v, rfl⟩
      exact this
    rw [h3, sub_zero] at h1
    rwa [h1, sub_zero] at h2
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    refine hz.2 (Prod.ext ?_ ?_)
    · show (1 - fibreDeriv g q : E →L[ℝ] E) (P (P a)) = (1 - fibreDeriv g q : E →L[ℝ] E) (P (P b))
      rwa [show P (P a) = P a from DFunLike.congr_fun hP.eq a,
        show P (P b) = P b from DFunLike.congr_fun hP.eq b]
    · show P a - P (P a) = P b - P (P b)
      rw [show P (P a) = P a from DFunLike.congr_fun hP.eq a,
        show P (P b) = P b from DFunLike.congr_fun hP.eq b, sub_self, sub_self]

namespace IsFootInverse

variable (hG : IsFootInverse g W Z G)
include hG

omit [FiniteDimensional ℝ E] in
/-- The inverse is given by its foot. -/
theorem eq_of_foot {z q : E × (V × I)} (hq : q ∈ overBase W) (hz : z ∈ Z) (he : z.2 = q.2)
    (hf : foot g z = foot g q) : G q = z.1 :=
  congrArg Prod.fst (hG.unique (G q, q.2) (hG.mem q hq) z hz he.symm
    ((hG.foot_eq q hq).trans hf.symm))

omit [FiniteDimensional ℝ E] in
/-- The points of the family are fixed. -/
theorem eq_self {z : E × (V × I)} (hz : z ∈ Z) (hzW : (z.1, z.2.1) ∈ W) : G z = z.1 :=
  hG.eq_of_foot hzW hz rfl rfl

omit [FiniteDimensional ℝ E] in
/-- The derivatives of the inverse are tangent and lie over those of the foot. -/
theorem fibreDeriv_spec (hW : IsOpen W) (hg : IsSmoothAlongFibres g W)
    (hZW : ∀ z ∈ Z, (z.1, z.2.1) ∈ W) {q : E × (V × I)} (hq : q ∈ overBase W) (v : E) :
    fibreDeriv G q v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ Z} (G q)) ∧
      (1 - fibreDeriv g (G q, q.2.1) : E →L[ℝ] E) (fibreDeriv G q v) =
        (1 - fibreDeriv g (q.1, q.2.1) : E →L[ℝ] E) v := by
  have hd : HasFDerivAt (fun e ↦ G (e, q.2)) (fibreDeriv G q) q.1 := hG.smooth.hasFDerivAt hq
  have hev : ∀ᶠ e in 𝓝 q.1, (e, q.2) ∈ overBase W :=
    ((isOpen_overBase hW).preimage (Continuous.prodMk_left q.2)).mem_nhds hq
  have hf : ∀ p : E × (V × I), p ∈ overBase W → HasFDerivAt (fun e ↦ foot g (e, p.2))
      (1 - fibreDeriv g (p.1, p.2.1)) p.1 := fun p hp ↦
    (hasFDerivAt_id p.1).sub (hg.hasFDerivAt (q := (p.1, p.2.1)) hp)
  refine ⟨mem_span_tangentConeAt_of_map hd (hev.mono fun e he ↦ hG.mem _ he) v, ?_⟩
  have h1 : HasFDerivAt (fun e ↦ foot g (G (e, q.2), q.2))
      ((1 - fibreDeriv g (G q, q.2.1)).comp (fibreDeriv G q)) q.1 :=
    HasFDerivAt.comp (g := fun e ↦ foot g (e, q.2)) q.1
      (hf (G q, q.2) (hZW _ (hG.mem q hq))) hd
  have h2 : (fun e ↦ foot g (G (e, q.2), q.2)) =ᶠ[𝓝 q.1] fun e ↦ foot g (e, q.2) :=
    hev.mono fun e he ↦ hG.foot_eq _ he
  exact DFunLike.congr_fun ((h2.hasFDerivAt_iff.1 h1).unique (hf q hq)) v

end IsFootInverse

namespace StrataCoords.IsBandedDefect

variable [NormedSpace ℝ V] {k : ℕ} {B : StrataCoords E k} {Γ : Set (V → V)}
  {S : Fin (k + 1) → Set (E × V)} {w : E × V → ℝ} {g : Fin (k + 1) → E × V → E}
  {W : Fin (k + 1) → Set (E × V)}
  {Z : Fin (k + 1) → Set (E × (V × I))} {G : Fin (k + 1) → E × (V × I) → E}
  {dim : Fin (k + 1) → ℕ} {D' : Set (E × (V × I))}
  {w' : E × (V × I) → ℝ}
  (h : B.IsBandedDefect Γ S w g W) (hG : ∀ j, IsFootInverse (g j) (W j) (Z j) (G j))
  (hZ : B.IsBandedStrata dim Z D' w') (hmem : ∀ j, ∀ z ∈ Z j, (z.1, z.2.1) ∈ W j)
  {j : Fin (k + 1)} {q : E × (V × I)}

include h hG hZ hmem in
/-- The inverse commutes with the reflections. -/
theorem footInverse_flip {i : Fin k} (hij : j ≤ i.castSucc) (hq : q ∈ overBase (W j))
    (hq' : (B.flip i q.1, q.2) ∈ overBase (W j)) :
    G j (B.flip i q.1, q.2) = B.flip i (G j q) := by
  have hz := hZ.flip_mem i j hij _ ((hG j).mem q hq)
  refine (hG j).eq_of_foot (z := (B.flip i (G j q), q.2)) hq' hz rfl ?_
  show B.flip i (G j q) - g j (B.flip i (G j q), q.2.1) =
    B.flip i q.1 - g j (B.flip i q.1, q.2.1)
  rw [h.flip i j hij (G j q, q.2.1) (hmem j _ ((hG j).mem q hq)) (hmem j _ hz),
    h.flip i j hij (q.1, q.2.1) hq hq', ← map_sub, ← map_sub]
  exact congrArg _ ((hG j).foot_eq q hq)

omit [FiniteDimensional ℝ E] in
include h hG hmem in
/-- Within a band of width `c` at the point and at the points over the same foot the inverse
keeps the radial coordinate. -/
theorem footInverse_radial (hS₀ : ∀ e v, (e, (v, (0 : I))) ∈ Z j ↔ (e, v) ∈ S j) {i : Fin k}
    (hij : j ≤ i.castSucc) (hq : q ∈ overBase (W j)) {c : ℝ} (hb : |B.radial i q.1| < c)
    (hcq : c ≤ w (q.1, q.2.1))
    (hcw : ∀ z ∈ Z j, z.2.1 = q.2.1 → foot (g j) z = foot (g j) q → c ≤ w (z.1, z.2.1)) :
    B.radial i (G j q) = B.radial i q.1 := by
  have hfoot : ∀ p ∈ overBase (W j), |B.radial i p.1| < w (p.1, p.2.1) →
      B.radial i (foot (g j) p) = B.radial i p.1 := fun p hp hpb ↦ by
    show B.radial i (p.1 - g j (p.1, p.2.1)) = _
    rw [map_sub, h.radial_eq_zero i j hij (p.1, p.2.1) hp hpb, sub_zero]
  -- along the interval being in the band is open and closed
  set x := foot (g j) q
  have hxS : (x, q.2.1) ∈ S j := h.foot_mem j _ hq
  have hxW : ∀ t : I, (x, (q.2.1, t)) ∈ overBase (W j) := fun t ↦ h.subset j hxS
  have hfx : ∀ t : I, foot (g j) (x, (q.2.1, t)) = x := fun t ↦ by
    simp [foot, h.eq_zero j _ hxS]
  have hc : Continuous fun t : I ↦ B.radial i (G j (x, (q.2.1, t))) :=
    (B.radial i).continuous.comp ((hG j).smooth.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) hxW)
  have hxr : B.radial i x = B.radial i q.1 := hfoot q hq (hb.trans_le hcq)
  have hxb : |B.radial i x| < c := hxr ▸ hb
  have hiff : ∀ t : I, |B.radial i (G j (x, (q.2.1, t)))| < c ↔
      B.radial i (G j (x, (q.2.1, t))) = B.radial i x := fun t ↦ by
    refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ hxb⟩
    rw [← hfoot (G j (x, (q.2.1, t)), (q.2.1, t)) (hmem j _ ((hG j).mem _ (hxW t)))
      (ht.trans_le (hcw (G j (x, (q.2.1, t)), (q.2.1, t)) ((hG j).mem _ (hxW t)) rfl
        (((hG j).foot_eq _ (hxW t)).trans (hfx t)))), (hG j).foot_eq _ (hxW t), hfx]
  have huniv : {t : I | B.radial i (G j (x, (q.2.1, t))) = B.radial i x} = univ := by
    refine IsClopen.eq_univ ⟨isClosed_eq hc continuous_const, ?_⟩ ⟨0, ?_⟩
    · simp only [← hiff]
      exact isOpen_lt (continuous_abs.comp hc) continuous_const
    · show B.radial i (G j (x, (q.2.1, 0))) = _
      rw [(hG j).eq_of_foot (z := (x, (q.2.1, 0))) (hxW 0) ((hS₀ x q.2.1).2 hxS) rfl rfl]
  have hrad : B.radial i (G j (x, q.2)) = B.radial i x := by
    exact (Set.eq_univ_iff_forall.1 huniv q.2.2 :)
  rw [(hG j).eq_of_foot (q := q) (z := (G j (x, q.2), q.2)) hq ((hG j).mem _ (hxW q.2.2)) rfl
    (((hG j).foot_eq _ (hxW q.2.2)).trans (hfx q.2.2)), hrad, hxr]

include h hG hZ hmem in
/-- Within a band the inverse commutes with the moves of the radial coordinate. -/
theorem footInverse_slide (hS₀ : ∀ e v, (e, (v, (0 : I))) ∈ Z j ↔ (e, v) ∈ S j) {i : Fin k}
    (hij : j ≤ i.castSucc) (hq : q ∈ overBase (W j)) {c : ℝ} (hb : |B.radial i q.1| < c)
    (hcq : c ≤ w (q.1, q.2.1))
    (hcw : ∀ z ∈ Z j, z.2.1 = q.2.1 → foot (g j) z = foot (g j) q → c ≤ w (z.1, z.2.1))
    (hb' : |B.radial i q.1| < w' (G j q, q.2)) {a : ℝ} (ha : |a| < c)
    (ha' : |a| < w' (G j q, q.2)) (hq' : (B.slide i a q.1, q.2) ∈ overBase (W j)) :
    G j (B.slide i a q.1, q.2) = B.slide i a (G j q) := by
  have hr := h.footInverse_radial hG hmem hS₀ hij hq hb hcq hcw
  have hz := hZ.slide_mem i j hij _ ((hG j).mem q hq) (by rw [hr]; exact hb') a ha'
  have hcG : c ≤ w (G j q, q.2.1) :=
    hcw (G j q, q.2) ((hG j).mem q hq) rfl ((hG j).foot_eq q hq)
  refine (hG j).eq_of_foot (z := (B.slide i a (G j q), q.2)) hq' hz rfl ?_
  show B.slide i a (G j q) - g j (B.slide i a (G j q), q.2.1) =
    B.slide i a q.1 - g j (B.slide i a q.1, q.2.1)
  rw [h.slide i j hij (G j q, q.2.1) (hmem j _ ((hG j).mem q hq))
      (by rw [hr]; exact hb.trans_le hcG) a (ha.trans_le hcG) (hmem j _ hz),
    h.slide i j hij (q.1, q.2.1) hq (hb.trans_le hcq) a (ha.trans_le hcq) hq']
  have he : G j q - g j (G j q, q.2.1) = q.1 - g j (q.1, q.2.1) := (hG j).foot_eq q hq
  show G j q + (a - B.radial i (G j q)) • B.dir i - _ = q.1 + (a - B.radial i q.1) • B.dir i - _
  rw [hr, add_sub_right_comm, he, sub_add_eq_add_sub]

include h hG hZ hmem in
/-- Within a band the inverse lies over the inverse of the deeper stratum. -/
theorem footInverse_proj (hS₀ : ∀ e v, (e, (v, (0 : I))) ∈ Z j ↔ (e, v) ∈ S j) {i : Fin k}
    (hij : j ≤ i.castSucc) (hq : q ∈ overBase (W j)) {c : ℝ} (hb : |B.radial i q.1| < c)
    (hcq : c ≤ w (q.1, q.2.1))
    (hcw : ∀ z ∈ Z j, z.2.1 = q.2.1 → foot (g j) z = foot (g j) q → c ≤ w (z.1, z.2.1))
    (hb' : |B.radial i q.1| < w' (G j q, q.2))
    (hq' : (B.proj i.succ q.1, q.2) ∈ overBase (W i.succ)) :
    G i.succ (B.proj i.succ q.1, q.2) = B.proj i.succ (G j q) := by
  have hr := h.footInverse_radial hG hmem hS₀ hij hq hb hcq hcw
  have hz := hZ.proj_mem i j hij _ ((hG j).mem q hq) (by rw [hr]; exact hb')
  have hcG : c ≤ w (G j q, q.2.1) :=
    hcw (G j q, q.2) ((hG j).mem q hq) rfl ((hG j).foot_eq q hq)
  refine (hG i.succ).eq_of_foot (z := (B.proj i.succ (G j q), q.2)) hq' hz rfl ?_
  show B.proj i.succ (G j q) - g i.succ (B.proj i.succ (G j q), q.2.1) =
    B.proj i.succ q.1 - g i.succ (B.proj i.succ q.1, q.2.1)
  rw [← h.proj i j hij (G j q, q.2.1) (hmem j _ ((hG j).mem q hq))
      (by rw [hr]; exact hb.trans_le hcG) (hmem i.succ _ hz),
    ← h.proj i j hij (q.1, q.2.1) hq (hb.trans_le hcq) hq', ← map_sub, ← map_sub]
  exact congrArg _ ((hG j).foot_eq q hq)

end StrataCoords.IsBandedDefect

end CobordismSingularities.StrataSmoothing
