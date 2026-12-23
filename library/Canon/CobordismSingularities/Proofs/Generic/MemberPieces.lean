import Canon.CobordismSingularities.Proofs.Generic.Fibres
import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moving submanifolds to general position by features of the positions

Let every point of a set of positions and times share its time and feature, and its tangent
pairs, with a point of one of countably many submanifolds of dimension at most `n` on which the
pair of feature and time is immersive.  Then for generic functions of this pair added to the
times, at all points of cones over
few parameters, each fibre of the moved times has countably many features, and the critical values
on lines have empty interior.

## Main definitions

* `CobordismSingularities.Generic.IsFeatureThin Φ X f`: the general position.
* `CobordismSingularities.Generic.HasImmersedModels Φ X`: the hypothesis on the set.

## Main results

* `CobordismSingularities.Generic.exists_dense_isFeatureThin`: generic perturbations give it.
-/

open Set Module Canon
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N n m : ℕ}

/-- The span of the tangent cone of a set of positions and times. -/
def tangentSpan (X : Set ((Fin N → ℝ) × (Fin n → ℝ))) (x : (Fin N → ℝ) × (Fin n → ℝ)) :
    Submodule ℝ ((Fin N → ℝ) × (Fin n → ℝ)) :=
  Submodule.span ℝ (tangentConeAt ℝ X x)

/-- With the times moved by a perturbation of the feature, fibres have countably many features
and the critical values on lines have empty interior. -/
structure IsFeatureThin (Φ : (Fin N → ℝ) → E) (X : Set ((Fin N → ℝ) × (Fin n → ℝ)))
    (f : E × (Fin n → ℝ) → Fin n → ℝ) : Prop where
  countable_feature : ∀ y : Fin n → ℝ,
    ((fun x ↦ Φ x.1) '' {x | x ∈ X ∧ x.2 + f (Φ x.1, x.2) = y}).Countable
  interior_critical : ∀ (i : Fin n) (y : Fin n → ℝ),
    interior ((fun x ↦ (x.2 + f (Φ x.1, x.2)) i) ''
      {x | x ∈ X ∧ (∀ j, i < j → (x.2 + f (Φ x.1, x.2)) j = y j) ∧
        ∃ w' : Fin n → ℝ, ¬ ∃ w ∈ tangentSpan X x, ∀ j, i ≤ j →
          (w.2 + fderiv ℝ f (Φ x.1, x.2) (fderiv ℝ Φ x.1 w.1, w.2)) j = w' j}) = ∅

/-- Every point of a set of positions and times shares its time and feature, and has the tangent
pairs, of a point of one of countably many submanifolds of dimension at most `n` where the pair of
feature and time is immersive. -/
def HasImmersedModels (Φ : (Fin N → ℝ) → E) (X : Set ((Fin N → ℝ) × (Fin n → ℝ))) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (dim : ι → ℕ) (Y : ι → Set ((Fin N → ℝ) × (Fin n → ℝ))),
    (∀ a, dim a ≤ n) ∧ (∀ a, IsSubmanifold (dim a) (Y a)) ∧
      ∀ x ∈ X, ∃ a, ∃ y ∈ Y a,
        (∀ u ∈ tangentSpan (Y a) y, u.2 = 0 → fderiv ℝ Φ y.1 u.1 = 0 → u = 0) ∧
          y.2 = x.2 ∧ Φ y.1 = Φ x.1 ∧
          ∀ u ∈ tangentSpan (Y a) y, ∃ w ∈ tangentSpan X x,
            w.2 = u.2 ∧ fderiv ℝ Φ x.1 w.1 = fderiv ℝ Φ y.1 u.1

variable {Y : Set ((Fin N → ℝ) × (Fin n → ℝ))} (C : SubmanifoldChart m Y) (Φ : (Fin N → ℝ) → E)

/-- The feature and time along a chart. -/
def chartFeature : (Fin m → ℝ) → E × (Fin n → ℝ) := fun v ↦ (Φ (C.param v).1, (C.param v).2)

/-- The parameters of a chart where feature and time are immersive. -/
def immersiveDomain : Set (Fin m → ℝ) :=
  {v | v ∈ C.domain ∧ Function.Injective (fderiv ℝ (chartFeature C Φ) v)}

variable {C Φ}

/-- Feature and time along a chart are smooth. -/
theorem contDiffOn_chartFeature (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiffOn ℝ ∞ (chartFeature C Φ) C.domain :=
  ((hΦ.comp contDiff_fst).prodMk contDiff_snd).comp_contDiffOn C.contDiffOn_param

/-- The derivative of feature and time along a chart. -/
theorem fderiv_chartFeature (hΦ : ContDiff ℝ ∞ Φ) {v : Fin m → ℝ} (hv : v ∈ C.domain)
    (u : Fin m → ℝ) : fderiv ℝ (chartFeature C Φ) v u =
      (fderiv ℝ Φ (C.param v).1 (fderiv ℝ C.param v u).1, (fderiv ℝ C.param v u).2) := by
  have hp : DifferentiableAt ℝ C.param v :=
    (C.contDiffOn_param.contDiffAt (C.isOpen_domain.mem_nhds hv)).differentiableAt (by simp)
  have h : HasFDerivAt (chartFeature C Φ) (((fderiv ℝ Φ (C.param v).1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ C.param v))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ C.param v))) v :=
    ((((hΦ.differentiable (by simp)) _).hasFDerivAt).comp v (hp.hasFDerivAt.fst)).prodMk
      hp.hasFDerivAt.snd
  rw [h.fderiv]
  rfl

/-- The derivative of a chart lands in the tangent span. -/
theorem fderiv_param_mem {v : Fin m → ℝ} (hv : v ∈ C.domain) (u : Fin m → ℝ) :
    fderiv ℝ C.param v u ∈ tangentSpan Y (C.param v) := by
  have hp : DifferentiableAt ℝ C.param v :=
    (C.contDiffOn_param.contDiffAt (C.isOpen_domain.mem_nhds hv)).differentiableAt (by simp)
  have h : HasFDerivWithinAt C.param (fderiv ℝ C.param v) C.domain v :=
    hp.hasFDerivAt.hasFDerivWithinAt
  refine Submodule.subset_span (tangentConeAt_mono ?_ (h.mapsTo_tangent_cone ?_))
  · rintro _ ⟨w, hw, rfl⟩
    exact (C.param_mem w hw).1
  · rw [tangentConeAt_of_mem_nhds (C.isOpen_domain.mem_nhds hv)]
    exact mem_univ u

/-- The derivative of a chart is injective. -/
theorem injective_fderiv_param {v : Fin m → ℝ} (hv : v ∈ C.domain) :
    Function.Injective (fderiv ℝ C.param v) := by
  have hp : DifferentiableAt ℝ C.param v :=
    (C.contDiffOn_param.contDiffAt (C.isOpen_domain.mem_nhds hv)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ C.coord (C.param v) :=
    (C.contDiffOn_coord.contDiffAt (C.isOpen_source.mem_nhds (C.param_mem v hv).2)).differentiableAt
      (by simp)
  have h : HasFDerivAt (fun w ↦ w) ((fderiv ℝ C.coord (C.param v)).comp (fderiv ℝ C.param v)) v :=
    (hc.hasFDerivAt.comp v hp.hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (C.isOpen_domain.mem_nhds hv) fun w hw ↦ (C.coord_param w hw).symm)
  intro u u' huu
  have hu := congrArg (fun T ↦ T u) (h.unique (hasFDerivAt_id v))
  have hu' := congrArg (fun T ↦ T u') (h.unique (hasFDerivAt_id v))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hu'
  rw [← hu, ← hu', huu]

/-- The immersive parameters form an open set. -/
theorem isOpen_immersiveDomain (hΦ : ContDiff ℝ ∞ Φ) : IsOpen (immersiveDomain C Φ) := by
  have hc : ContinuousOn (fderiv ℝ (chartFeature C Φ)) C.domain :=
    (contDiffOn_chartFeature hΦ).continuousOn_fderiv_of_isOpen C.isOpen_domain (by simp)
  exact hc.isOpen_inter_preimage C.isOpen_domain ContinuousLinearMap.isOpen_injective

/-- A chart where feature and time are immersive, as a piece. -/
def chartPiece (hΦ : ContDiff ℝ ∞ Φ) (hm : m ≤ n) (C : SubmanifoldChart m Y) :
    Piece (E × (Fin n → ℝ)) n where
  dim := m
  dim_le := hm
  domain := immersiveDomain C Φ
  isOpen_domain := isOpen_immersiveDomain hΦ
  times v := (C.param v).2
  feature := chartFeature C Φ
  contDiffOn_times := (contDiff_snd.comp_contDiffOn C.contDiffOn_param).mono fun _ hv ↦ hv.1
  contDiffOn_feature := (contDiffOn_chartFeature hΦ).mono fun _ hv ↦ hv.1
  injective_fderiv_feature _ hv := hv.2

variable (E N n)

/-- **Generic features.** A finite-dimensional space of functions of feature and time is such
that, for sets modelled on countably many immersed pieces, the apices of the cones over at most
`l` parameters all whose points are in general position are dense. -/
theorem exists_dense_isFeatureThin [FiniteDimensional ℝ E] (l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] E × (Fin n → ℝ) → Fin n → ℝ),
      ContDiff ℝ ∞ (fun z : (Fin K → ℝ) × (E × (Fin n → ℝ)) ↦ ev z.1 z.2) ∧
      ∀ (Φ : (Fin N → ℝ) → E), ContDiff ℝ ∞ Φ →
      ∀ (X : Set ((Fin N → ℝ) × (Fin n → ℝ))), HasImmersedModels Φ X →
        ∀ (J : Type) [Fintype J], Fintype.card J ≤ l →
        ∀ g : (J → ℝ) → Fin K → ℝ, ContDiff ℝ 1 g →
          Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
            IsFeatureThin Φ X (ev (θ • p + (1 - θ) • g w))} := by
  obtain ⟨K, ev, hev, hgen⟩ := exists_dense_isGenericMove (E × (Fin n → ℝ)) n l
  refine ⟨K, ev, hev, fun Φ hΦ X hX J _ hJ g hg ↦ ?_⟩
  obtain ⟨ι, _, dim, Y, hdim, hY, hlift⟩ := hX
  choose C hC using hY
  have hcount : ∀ a, ∃ u : Set (Y a), u.Countable ∧
      (⋃ i ∈ u, (C a i.1 i.2).source) = ⋃ i : Y a, (C a i.1 i.2).source := fun a ↦
    TopologicalSpace.isOpen_iUnion_countable (fun x : Y a ↦ (C a x.1 x.2).source) fun x ↦
      (C a x.1 x.2).isOpen_source
  choose u hu hucover using hcount
  have : ∀ a, Countable (u a) := fun a ↦ (hu a).to_subtype
  let P : (a : ι) × u a → Piece (E × (Fin n → ℝ)) n := fun q ↦
    chartPiece hΦ (hdim q.1) (C q.1 q.2.1.1 q.2.1.2)
  have hlift' : ∀ x ∈ X, ∃ q, ∃ v ∈ (P q).domain, (P q).times v = x.2 ∧
      (P q).feature v = (Φ x.1, x.2) ∧ ∀ z, ∃ w ∈ tangentSpan X x,
        w.2 = fderiv ℝ (P q).times v z ∧
          (fderiv ℝ Φ x.1 w.1, w.2) = fderiv ℝ (P q).feature v z := by
    intro x hx
    obtain ⟨a, y, hy, himm, hyt, hyf, htan⟩ := hlift x hx
    have hmem : y ∈ ⋃ i ∈ u a, (C a i.1 i.2).source :=
      (hucover a).symm ▸ mem_iUnion.2 ⟨⟨y, hy⟩, hC a y hy⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hmem
    set Ci := C a i.1 i.2
    have hv := Ci.coord_mem y hyi
    have hpv : Ci.param (Ci.coord y) = y := Ci.param_coord y ⟨hy, hyi⟩
    have hpd : DifferentiableAt ℝ Ci.param (Ci.coord y) :=
      (Ci.contDiffOn_param.contDiffAt (Ci.isOpen_domain.mem_nhds hv)).differentiableAt (by simp)
    refine ⟨⟨a, ⟨i, hi⟩⟩, Ci.coord y, ⟨hv, ?_⟩, ?_, ?_, fun z ↦ ?_⟩
    · intro z z' hzz
      have h' : (fderiv ℝ Φ (Ci.param (Ci.coord y)).1 (fderiv ℝ Ci.param (Ci.coord y) z).1,
          (fderiv ℝ Ci.param (Ci.coord y) z).2) =
          (fderiv ℝ Φ (Ci.param (Ci.coord y)).1 (fderiv ℝ Ci.param (Ci.coord y) z').1,
            (fderiv ℝ Ci.param (Ci.coord y) z').2) :=
        (fderiv_chartFeature hΦ hv z).symm.trans (hzz.trans (fderiv_chartFeature hΦ hv z'))
      rw [hpv, Prod.mk.injEq] at h'
      refine injective_fderiv_param hv (sub_eq_zero.1 (himm _ ?_ ?_ ?_))
      · have hmem' := Submodule.sub_mem _ (fderiv_param_mem hv z) (fderiv_param_mem hv z')
        rwa [hpv] at hmem'
      · rw [Prod.snd_sub, h'.2, sub_self]
      · rw [Prod.fst_sub, map_sub, h'.1, sub_self]
    · show (Ci.param (Ci.coord y)).2 = x.2
      rw [hpv, hyt]
    · show (Φ (Ci.param (Ci.coord y)).1, (Ci.param (Ci.coord y)).2) = (Φ x.1, x.2)
      rw [hpv, hyf, hyt]
    · obtain ⟨w, hw, hw₂, hwf⟩ := htan _ (hpv ▸ fderiv_param_mem hv z)
      refine ⟨w, hw, ?_, ?_⟩
      · show w.2 = fderiv ℝ (fun v ↦ (Ci.param v).2) (Ci.coord y) z
        rw [hpd.hasFDerivAt.snd.fderiv, hw₂]
        rfl
      · refine Eq.trans ?_ (fderiv_chartFeature hΦ hv z).symm
        rw [hpv]
        exact Prod.ext hwf hw₂
  refine (hgen P (fun q q' v _ v' _ h ↦ (congrArg Prod.snd h :))
    J hJ g hg).mono fun p hp w θ hθ ↦ ?_
  have hp' := hp w θ hθ
  set f := ev (θ • p + (1 - θ) • g w)
  have hfd : ∀ e, DifferentiableAt ℝ f e := fun e ↦
    ((hev.differentiable (by simp)) ((θ • p + (1 - θ) • g w), e)).comp e
      ((differentiableAt_const _).prodMk differentiableAt_id)
  refine ⟨fun y ↦ ((hp'.countable_fibre y).image Prod.fst).mono ?_, fun i y ↦ ?_⟩
  · rintro _ ⟨x, ⟨hx, hxy⟩, rfl⟩
    obtain ⟨q, v, hv, ht, hf', -⟩ := hlift' x hx
    exact ⟨(Φ x.1, x.2), ⟨q, v, hv, hf', by simp only [Piece.moved, ht, hf']; exact hxy⟩, rfl⟩
  · have hset := hp'.interior_critical_image (time := fun x : (Fin N → ℝ) × (Fin n → ℝ) ↦
      x.2 + f (Φ x.1, x.2))
      (surj := fun i x ↦ ∀ w' : Fin n → ℝ, ∃ w ∈ tangentSpan X x, ∀ j, i ≤ j →
        (w.2 + fderiv ℝ f (Φ x.1, x.2) (fderiv ℝ Φ x.1 w.1, w.2)) j = w' j) (S := X) i y
      fun x hx ↦ ?_
    · simpa only [not_forall] using hset
    obtain ⟨q, v, hv, ht, hf', htan⟩ := hlift' x hx
    refine ⟨q, v, hv, by simp only [Piece.moved, ht, hf'], fun hsurj w' ↦ ?_⟩
    obtain ⟨z, hz⟩ := hsurj w'
    obtain ⟨w₀, hw₀, hw₂, hwf⟩ := htan z
    refine ⟨w₀, hw₀, fun j hj ↦ ?_⟩
    rw [← hz j hj, (P q).fderiv_moved (hfd _) hv, hwf, hf', hw₂]

end CobordismSingularities.Generic
