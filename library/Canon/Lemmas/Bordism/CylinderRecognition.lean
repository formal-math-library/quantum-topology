/-
Recognition of the bordism attached to a diffeomorphism from its collars near the boundary.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Recognition of mapping cylinders from germs of collars

A bordism `C` from `M` to `N` whose manifold is diffeomorphic to the product `[0, 1] × M` is the
bordism attached to a diffeomorphism `ψ : M ≃ N` as soon as the diffeomorphism carries the
in-collar of `C` to the standard collar of `{0} × M` and the out-collar of `C` to the standard
collar of `{1} × M` read through `ψ`, for small values of the half-line coordinate only.  This is
the form in which the product structure given by a flow is recognised: the flow is controlled
near the two ends only.

## Main results

* `Manifold.Orientation.PreservesAt.snd_of_prodMap`: if a product of two maps and its first
  factor preserve orientation at a point, so does the second factor.
* `BordismB.preserves_of_eventually_cylinderInCollar`: a diffeomorphism from a bordism onto
  `[0, 1] × M` which carries the in-collar to the standard collar near the boundary preserves
  orientation.
* `BordismB.exists_equiv_ofDiffeo_of_diffeomorph`: the recognition theorem; that `ψ` preserves
  orientation is part of the conclusion.
* `BordismB.hasDerivAt_collarProfile`: the derivative of the profile `t ↦ t / (1 + 2 t)`.
* `BordismB.exists_levelReparam`: for `a < b` a diffeomorphism of the line which is
  `c ↦ collarProfile (c - a)` near `a` and `c ↦ 1 - collarProfile (b - c)` near `b`; it turns a
  function with values `a + s` and `b - s` along two collars into the height function of the
  standard collars of a cylinder.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']

/-- If a product of two maps preserves the product orientations at a point, the first factor
preserves orientation there, and the differential of the second factor is bijective, then the
second factor preserves orientation at the point. -/
theorem PreservesAt.snd_of_prodMap {o₁ : Orientation I M} {o₁' : Orientation I' M'}
    {o₂ : Orientation J N} {o₂' : Orientation J' N'} {f : M → M'} {g : N → N'} {p : M × N}
    (h : (o₁.prod o₂).PreservesAt (o₁'.prod o₂') (Prod.map f g) p)
    (hf : o₁.PreservesAt o₁' f p.1) (hbij : Function.Bijective (mfderiv J J' g p.2))
    (hfd : MDifferentiableAt I I' f p.1) (hgd : MDifferentiableAt J J' g p.2) :
    o₂.PreservesAt o₂' g p.2 := by
  rcases Orientation.preservesAt_or_neg o₂ o₂' hbij with hg | hg
  · exact hg
  · have h' : (o₁.prod o₂).PreservesAt (o₁'.prod (-o₂')) (Prod.map f g) p :=
      PreservesAt.prodMap hf hg hfd hgd
    rw [prod_neg] at h'
    exact absurd h' h.not_neg

end Manifold.Orientation

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The points of `[0, ∞) × X` whose half-line coordinate is below `ε` form a neighbourhood of
each point `(0, x)`. -/
theorem setOf_coord_lt_mem_nhds {X : Type*} [TopologicalSpace X] {ε : ℝ} (hε : 0 < ε) (x : X) :
    {p : EuclideanHalfSpace 1 × X | p.1.1 0 < ε} ∈
      𝓝 ((halfLineMk 0, x) : EuclideanHalfSpace 1 × X) := by
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × X | p.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  refine hopen.mem_nhds ?_
  show halfLineCoord (halfLineMk 0) < ε
  rw [halfLineCoord_mk_of_nonneg le_rfl]
  exact hε

/-- The orientation of a bordism on `[0, 1] × M` whose in-collar is the standard collar of the
end `{0} × M` near the boundary is the product orientation: a diffeomorphism from a bordism `C`
from `M` to `N` onto the product `[0, 1] × M` which carries the in-collar of `C` to the standard
collar near the boundary preserves orientation. -/
theorem preserves_of_eventually_cylinderInCollar (C : BordismB M N)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      e (C.inCollar p) = cylinderInCollar M.carrier p) :
    C.orientation.Preserves ((Manifold.Orientation.icc 0 1).prod M.orientation) e := by
  obtain ⟨ε, hε, hin⟩ := hin
  intro w
  set x : M.carrier := (e w).2 with hx
  have hnhds := setOf_coord_lt_mem_nhds hε x
  have h0ε : ((halfLineMk 0, x) : EuclideanHalfSpace 1 × M.carrier) ∈
      {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} := mem_of_mem_nhds hnhds
  -- the incoming end of the curve through `w`
  have he₀ : e (C.inCollar (halfLineMk 0, x)) = (⟨0, by simp⟩, x) := by
    rw [hin _ h0ε]
    refine Prod.ext (Subtype.ext ?_) rfl
    refine (cylinderInCollar_fst_eq_zero_iff _).2 ?_
    show halfLineCoord (halfLineMk 0) = 0
    simp
  have h₀ : C.orientation.PreservesAt ((Manifold.Orientation.icc 0 1).prod M.orientation) e
      (C.inCollar (halfLineMk 0, x)) := by
    have hj : (halfLine.prod M.orientation).PreservesAt C.orientation C.inCollar
        (halfLineMk 0, x) := C.preserves_inCollar _
    have hψj : (halfLine.prod M.orientation).PreservesAt
        ((Manifold.Orientation.icc 0 1).prod M.orientation) (e ∘ C.inCollar)
        (halfLineMk 0, x) := by
      refine (preserves_cylinderInCollar M.orientation (halfLineMk 0, x)).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with p hp
      exact (hin p hp).symm
    exact Orientation.PreservesAt.of_comp_right hj hψj (e.mdifferentiable (by simp) _)
      ((C.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
  -- propagation along the curve `u ↦ (u, x)`, `0 ≤ u ≤ 1`
  have hg : Continuous fun t : ℝ => e.symm (projIcc (0 : ℝ) 1 zero_le_one t, x) :=
    e.symm.continuous.comp (Continuous.prodMk continuous_projIcc continuous_const)
  have hU : IsPreconnected ((fun t : ℝ => e.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ''
      Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ hg.continuousOn
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => e.isLocalDiffeomorph y) ?_ ?_
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    refine e.injective ?_
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one 0, x)) = e (C.inCollar (halfLineMk 0, x))
    rw [e.apply_symm_apply, he₀]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp
  · refine ⟨((e w).1 : ℝ), (e w).1.2, ?_⟩
    refine e.injective ?_
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one ((e w).1 : ℝ), x)) = e w
    rw [e.apply_symm_apply, projIcc_val]

/-- Recognition of the bordism attached to a diffeomorphism, germ version: a bordism `C` from `M`
to `N` whose manifold is diffeomorphic to `[0, 1] × M`, its in-collar becoming the standard collar
of `{0} × M` near the boundary and its out-collar becoming the standard collar of `{1} × M` read
through a diffeomorphism `ψ : M ≃ N` near the boundary, is equivalent to the bordism attached to
`ψ`; in particular `ψ` preserves orientation. -/
theorem exists_equiv_ofDiffeo_of_diffeomorph (C : BordismB M N)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      e (C.outCollar p) = cylinderOutCollar M.carrier (p.1, ψ.symm p.2)) :
    ∃ hψ : M.orientation.Preserves N.orientation ψ, C.Equiv (ofDiffeo ψ hψ) := by
  have he := preserves_of_eventually_cylinderInCollar C e hin
  obtain ⟨ε₁, hε₁, hin⟩ := hin
  obtain ⟨ε₂, hε₂, hout⟩ := hout
  -- the inverse of `ψ` preserves orientation
  have hψs : N.orientation.Preserves M.orientation ψ.symm := by
    intro y
    have hbij : Function.Bijective (mfderiv (𝓡 m) (𝓡 m) ψ.symm y) :=
      (ψ.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
    rcases Orientation.preservesAt_or_neg N.orientation M.orientation hbij with h | h
    · exact h
    · exfalso
      set q : EuclideanHalfSpace 1 × N.carrier := (halfLineMk 0, y) with hq
      -- the out-collar of `C`, read in the product, reverses orientation at `q`
      have h1 : (halfLine.prod N.orientation).PreservesAt
          (-((Manifold.Orientation.icc 0 1).prod M.orientation)) (e ∘ C.outCollar) q :=
        Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2 (he _))
          (C.reverses_outCollar q) (e.mdifferentiable (by simp) _)
          ((C.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      -- if `ψ⁻¹` reversed orientation at `y`, the standard out-collar after `id × ψ⁻¹` would
      -- preserve orientation at `q`
      have hψd : MDifferentiableAt (𝓡 m) (𝓡 m) ψ.symm q.2 := ψ.symm.mdifferentiable (by simp) _
      have h2 : (halfLine.prod N.orientation).PreservesAt (-(halfLine.prod M.orientation))
          (Prod.map id ψ.symm) q := by
        have h2' := Orientation.PreservesAt.prodMap (p := q) (halfLine.preservesAt_id q.1) h
          mdifferentiableAt_id hψd
        rwa [Orientation.prod_neg] at h2'
      have h3 : (-(halfLine.prod M.orientation)).PreservesAt
          ((Manifold.Orientation.icc 0 1).prod M.orientation) (cylinderOutCollar M.carrier)
          (Prod.map id ψ.symm q) := by
        have h3' := Orientation.preservesAt_neg_neg_iff.2
          (reverses_cylinderOutCollar M.orientation (Prod.map id ψ.symm q))
        rwa [Orientation.neg_neg] at h3'
      have h4 : (halfLine.prod N.orientation).PreservesAt
          ((Manifold.Orientation.icc 0 1).prod M.orientation)
          (cylinderOutCollar M.carrier ∘ Prod.map id ψ.symm) q :=
        Orientation.PreservesAt.comp h3 h2
          ((isLocalDiffeomorph_cylinderOutCollar _).mdifferentiableAt (by simp))
          (mdifferentiableAt_id.prodMap' hψd)
      have h5 : (halfLine.prod N.orientation).PreservesAt
          ((Manifold.Orientation.icc 0 1).prod M.orientation) (e ∘ C.outCollar) q := by
        refine h4.congr_of_eventuallyEq ?_
        filter_upwards [setOf_coord_lt_mem_nhds hε₂ y] with p hp
        exact (hout p hp).symm
      exact h5.not_neg h1
  have hψ : M.orientation.Preserves N.orientation ψ := hψs.diffeomorph_symm
  refine ⟨hψ, e.trans (cylinderDiffeomorph M).symm, ?_, ⟨ε₁, hε₁, fun p hp => ?_⟩,
    ⟨ε₂, hε₂, fun p hp => ?_⟩⟩
  · exact he.diffeomorph_trans (preserves_cylinderDiffeomorph_symm M)
  · show (cylinderDiffeomorph M).symm (e (C.inCollar p)) = (ofDiffeo ψ hψ).inCollar p
    rw [hin p hp]
    rfl
  · show (cylinderDiffeomorph M).symm (e (C.outCollar p)) = (ofDiffeo ψ hψ).outCollar p
    rw [hout p hp]
    rfl

/-- The collar profile `t ↦ t / (1 + 2 t)` has derivative `1 / (1 + 2 t) ^ 2` at every point
`t > -1/2`. -/
theorem hasDerivAt_collarProfile {t : ℝ} (ht : -(1 / 2) < t) :
    HasDerivAt collarProfile (1 / (1 + 2 * t) ^ 2) t := by
  have hne : (1 : ℝ) + 2 * t ≠ 0 := by linarith
  have h0 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) (2 * 1) t :=
    HasDerivAt.const_add 1 (HasDerivAt.const_mul 2 h0)
  have h2 : HasDerivAt collarProfile ((1 * (1 + 2 * t) - t * (2 * 1)) / (1 + 2 * t) ^ 2) t :=
    HasDerivAt.div h0 h1 hne
  have hnum : (1 : ℝ) * (1 + 2 * t) - t * (2 * 1) = 1 := by ring
  rwa [hnum] at h2

/-- A reparametrisation of the levels: for `a < b` there is a diffeomorphism of the line which
near `a` is `c ↦ collarProfile (c - a)` and near `b` is `c ↦ 1 - collarProfile (b - c)`, the
profiles of the two collars of the cylinder. -/
theorem exists_levelReparam {a b : ℝ} (hab : a < b) :
    ∃ Λ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Λ ∧
      (∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 ≤ s → s < η → Λ (a + s) = collarProfile s) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 ≤ s → s < η → Λ (b - s) = 1 - collarProfile s := by
  -- the two germs and their derivatives
  have hd₁ : ∀ c : ℝ, a - 1 / 2 < c →
      HasDerivAt (fun c : ℝ => collarProfile (c - a)) (1 / (1 + 2 * (c - a)) ^ 2) c := by
    intro c hc
    have h1 : HasDerivAt (fun c : ℝ => c - a) 1 c := (hasDerivAt_id c).sub_const a
    have h0 : HasDerivAt collarProfile (1 / (1 + 2 * (c - a)) ^ 2) (c - a) :=
      hasDerivAt_collarProfile (by linarith)
    have h2 := HasDerivAt.comp c h0 h1
    rw [mul_one] at h2
    exact h2
  have hd₂ : ∀ c : ℝ, c < b + 1 / 2 →
      HasDerivAt (fun c : ℝ => 1 - collarProfile (b - c)) (1 / (1 + 2 * (b - c)) ^ 2) c := by
    intro c hc
    have h1 : HasDerivAt (fun c : ℝ => b - c) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub b
    have h0 : HasDerivAt collarProfile (1 / (1 + 2 * (b - c)) ^ 2) (b - c) :=
      hasDerivAt_collarProfile (by linarith)
    have h2 := (HasDerivAt.comp c h0 h1).const_sub 1
    have e : -(1 / (1 + 2 * (b - c)) ^ 2 * -1) = 1 / (1 + 2 * (b - c)) ^ 2 := by ring
    rw [e] at h2
    exact h2
  have hc₁ : ContDiffOn ℝ ∞ (fun c : ℝ => collarProfile (c - a)) (Ioi (a - 1 / 2)) := by
    have h : ContDiffOn ℝ ∞ (fun c : ℝ => c - a) (Ioi (a - 1 / 2)) := by fun_prop
    exact contDiffOn_collarProfile.comp h (fun c hc => by
      have : a - 1 / 2 < c := hc
      show -(1 / 2) < c - a
      linarith)
  have hc₂ : ContDiffOn ℝ ∞ (fun c : ℝ => 1 - collarProfile (b - c)) (Iio (b + 1 / 2)) := by
    have h : ContDiffOn ℝ ∞ (fun c : ℝ => b - c) (Iio (b + 1 / 2)) := by fun_prop
    exact contDiffOn_const.sub (contDiffOn_collarProfile.comp h (fun c hc => by
      have : c < b + 1 / 2 := hc
      show -(1 / 2) < b - c
      linarith))
  -- the left piece: an affine function, then the first germ
  have haff₁ : ∀ t : ℝ, HasDerivAt (fun c : ℝ => c - a - 1) 1 t := fun t =>
    ((hasDerivAt_id t).sub_const a).sub_const 1
  obtain ⟨φ₁, hφ₁, hdφ₁, hl₁, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := a - 1 / 4) (b := a - 1 / 8) (by linarith) (f₀ := fun c => c - a - 1)
    (f₁ := fun c => collarProfile (c - a)) (U₀ := univ) (U₁ := Ioi (a - 1 / 2)) isOpen_univ
    isOpen_Ioi (fun _ _ => mem_univ _)
    (fun t ht => lt_of_lt_of_le (by linarith) (show a - 1 / 4 ≤ t from ht))
    (by fun_prop) hc₁
    (fun t _ => by rw [(haff₁ t).deriv]; exact one_pos)
    (fun t ht => by
      have ht' : a - 1 / 2 < t := ht
      rw [(hd₁ t ht').deriv]
      have h1 : (1 + 2 * (t - a)) ≠ 0 := by linarith
      positivity)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      show t - a - 1 ≤ collarProfile (t - a)
      unfold collarProfile
      rw [le_div_iff₀ (by linarith)]
      nlinarith)
  -- the right piece: the second germ, then an affine function
  have haff₂ : ∀ t : ℝ, HasDerivAt (fun c : ℝ => c - b + 2) 1 t := fun t =>
    ((hasDerivAt_id t).sub_const b).add_const 2
  obtain ⟨φ₂, hφ₂, hdφ₂, hl₂, hr₂⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := b + 1 / 8) (b := b + 1 / 4) (by linarith) (f₀ := fun c => 1 - collarProfile (b - c))
    (f₁ := fun c => c - b + 2) (U₀ := Iio (b + 1 / 2)) (U₁ := univ) isOpen_Iio
    isOpen_univ (fun t ht => lt_of_le_of_lt (show t ≤ b + 1 / 4 from ht) (by linarith))
    (fun _ _ => mem_univ _) hc₂ (by fun_prop)
    (fun t ht => by
      have ht' : t < b + 1 / 2 := ht
      rw [(hd₂ t ht').deriv]
      have h1 : (1 + 2 * (b - t)) ≠ 0 := by linarith
      positivity)
    (fun t _ => by rw [(haff₂ t).deriv]; exact one_pos)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      show 1 - collarProfile (b - t) ≤ t - b + 2
      unfold collarProfile
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
      nlinarith)
  -- the middle: from the left piece to the right piece
  obtain ⟨Λ, hΛ, hdΛ, hlΛ, hrΛ⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := a + (b - a) / 3) (b := b - (b - a) / 3) (by linarith) (f₀ := φ₁) (f₁ := φ₂)
    (U₀ := univ) (U₁ := univ) isOpen_univ isOpen_univ (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) hφ₁.contDiffOn hφ₂.contDiffOn (fun t _ => hdφ₁ t) (fun t _ => hdφ₂ t)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      rw [hr₁ t (by linarith), hl₂ t (by linarith)]
      have e1 := collarProfile_lt_half (t := t - a) (by linarith)
      have e2 := collarProfile_lt_half (t := b - t) (by linarith)
      show collarProfile (t - a) ≤ 1 - collarProfile (b - t)
      linarith)
  have htop : Filter.Tendsto Λ Filter.atTop Filter.atTop :=
    SmoothReparam.tendsto_atTop_of_eq_affine (b := b + 1 / 4) (α := 1) (β := 2 - b) one_pos
      (fun t ht => by rw [hrΛ t (by linarith), hr₂ t ht]; ring)
  have hbot : Filter.Tendsto Λ Filter.atBot Filter.atBot :=
    SmoothReparam.tendsto_atBot_of_eq_affine (a := a - 1 / 4) (α := 1) (β := -a - 1) one_pos
      (fun t ht => by rw [hlΛ t (by linarith), hl₁ t ht]; ring)
  refine ⟨SmoothReparam.diffeomorph Λ hΛ hdΛ htop hbot, strictMono_of_deriv_pos hdΛ,
    ⟨(b - a) / 3, by linarith, fun s hs hs' => ?_⟩, ⟨(b - a) / 3, by linarith, fun s hs hs' => ?_⟩⟩
  · rw [SmoothReparam.diffeomorph_apply, hlΛ _ (by linarith), hr₁ _ (by linarith)]
    show collarProfile (a + s - a) = collarProfile s
    rw [add_sub_cancel_left]
  · rw [SmoothReparam.diffeomorph_apply, hrΛ _ (by linarith), hl₂ _ (by linarith)]
    show 1 - collarProfile (b - (b - s)) = 1 - collarProfile s
    rw [sub_sub_cancel]

end BordismB
