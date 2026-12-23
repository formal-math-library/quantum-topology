import Canon.CobordismLow.DimensionOne.Proofs.Open.Flow
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The unit tangent vectors of a family of curves

Over a family of curves the pairs of a point and a tangent vector of Euclidean length one form
again a family of curves, which lies twice over the first: near each of its points it is the
graph of a smooth choice of unit tangent vector.  Its tangent line projects isomorphically, so it
has a tautological field, the lift of the unit vector.

## Main definitions

* `CobordismLow.DimensionOne.unitTangents S`: the family of unit tangent vectors.
* `CobordismLow.DimensionOne.tangentLift S`: the tautological field on it.

## Main results

* `CobordismLow.DimensionOne.exists_unitTangents_chart`: the local graphs.
* `CobordismLow.DimensionOne.isFibrewiseSubmanifold_unitTangents`: it is a family of curves.
* `CobordismLow.DimensionOne.existsUnique_tangent_lift`: the lift of the unit vector.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow.DimensionOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)}

/-- The tangent line of a member. -/
abbrev tangentLine (S : Set (E × P)) (q : E × P) : Submodule ℝ E :=
  Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)

/-- The unit tangent vectors of a family of curves, with their points and parameters. -/
def unitTangents (S : Set (E × P)) : Set ((E × E) × P) :=
  {r | (r.1.1, r.2) ∈ S ∧ r.1.2 ∈ tangentLine S (r.1.1, r.2) ∧ ‖toEuclidean r.1.2‖ = 1}

/-- The derivative of a section of a set of curves is tangent to it. -/
theorem fibreDeriv_mem_tangentLine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (F × P)} {O : Set (ℝ × P)} {f : ℝ × P → F} (hO : IsOpen O)
    (hf : IsSmoothAlongFibres f O) (hval : ∀ x ∈ O, (f x, x.2) ∈ U) {x : ℝ × P} (hx : x ∈ O) :
    fibreDeriv f x 1 ∈ tangentLine U (f x, x.2) := by
  have hO' : IsOpen {t : ℝ | (t, x.2) ∈ O} := hO.preimage (Continuous.prodMk_left x.2)
  have h₁ : (1 : ℝ) ∈ tangentConeAt ℝ {t : ℝ | (t, x.2) ∈ O} x.1 := by
    rw [← univ_inter {t : ℝ | (t, x.2) ∈ O}, tangentConeAt_inter_nhds (hO'.mem_nhds hx)]
    simp
  refine Submodule.subset_span (tangentConeAt_mono ?_
    ((hf.hasFDerivAt hx).hasFDerivWithinAt.mapsTo_tangent_cone h₁))
  rintro _ ⟨t, ht, rfl⟩
  exact hval _ ht

/-- Near a point the members are graphs in a coordinate which is one on a given tangent vector,
and the derivative of the graph spans the tangent lines. -/
theorem exists_tangentGraph (hS : IsFibrewiseSubmanifold 1 S) {p : E × P} (hp : p ∈ S) {w : E}
    (hw : w ∈ tangentLine S p) (hw₀ : w ≠ 0) :
    ∃ (ℓ : E →L[ℝ] ℝ) (O : Set (ℝ × P)) (σ : ℝ × P → E) (W : Set (E × P)),
      ℓ w = 1 ∧ IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres σ O ∧
      (∀ x ∈ O, (σ x, x.2) ∈ S ∧ ℓ (σ x) = x.1 ∧ ℓ (fibreDeriv σ x 1) = 1 ∧
        fibreDeriv σ x 1 ∈ tangentLine S (σ x, x.2)) ∧
      ∀ q ∈ W, q ∈ S → (ℓ q.1, q.2) ∈ O ∧ σ (ℓ q.1, q.2) = q.1 ∧
        ∀ v ∈ tangentLine S q, v = ℓ v • fibreDeriv σ (ℓ q.1, q.2) 1 := by
  obtain ⟨ℓ, O, σ, W, hℓw, hO, hW, hpW, hσ, hval, huniq⟩ := exists_directedGraph hS hp hw hw₀
  have hD : ∀ x ∈ O, ℓ (fibreDeriv σ x 1) = 1 := fun x hx ↦
    hσ.fibreDeriv_section hO ℓ (ι := ContinuousLinearMap.id ℝ ℝ) (fun y hy ↦ (hval y hy).2) hx 1
  have hmem : ∀ x ∈ O, fibreDeriv σ x 1 ∈ tangentLine S (σ x, x.2) := fun x hx ↦
    fibreDeriv_mem_tangentLine hO hσ (fun y hy ↦ (hval y hy).1) hx
  refine ⟨ℓ, O, σ, W, hℓw, hO, hW, hpW, hσ,
    fun x hx ↦ ⟨(hval x hx).1, (hval x hx).2, hD x hx, hmem x hx⟩, fun q hq hqS ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := huniq q hq hqS
  refine ⟨h₁, h₂, fun v hv ↦ ?_⟩
  have hm := hmem _ h₁
  rw [h₂] at hm
  set D := fibreDeriv σ (ℓ q.1, q.2) 1
  have hD₀ : (⟨D, hm⟩ : tangentLine S q) ≠ 0 := fun h ↦ by
    exact one_ne_zero ((hD _ h₁).symm.trans ((congrArg ℓ
        (show D = 0 from congrArg Subtype.val h)).trans (map_zero ℓ)))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hD₀).1
    (hS.finrank_span_tangentConeAt hqS) ⟨v, hv⟩
  have hc' : c • D = v := congrArg Subtype.val hc
  rw [← hc', map_smul, hD _ h₁, smul_eq_mul, mul_one]

/-- Two unit tangent vectors at one point are equal or opposite. -/
theorem eq_or_eq_neg_of_mem_unitTangents (hS : IsFibrewiseSubmanifold 1 S) {e w w' : E} {s : P}
    (h : ((e, w), s) ∈ unitTangents S) (h' : ((e, w'), s) ∈ unitTangents S) :
    w' = w ∨ w' = -w := by
  obtain ⟨he, hw, hn⟩ := h
  obtain ⟨-, hw', hn'⟩ := h'
  have hw₀ : (⟨w, hw⟩ : tangentLine S (e, s)) ≠ 0 := fun hz ↦ by
    simp [show w = 0 from congrArg Subtype.val hz] at hn
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hw₀).1
    (hS.finrank_span_tangentConeAt he) ⟨w', hw'⟩
  have hc' : c • w = w' := congrArg Subtype.val hc
  have habs : |c| = 1 := by
    have : ‖toEuclidean w'‖ = |c| * ‖toEuclidean w‖ := by
      rw [← hc', map_smul, norm_smul, Real.norm_eq_abs]
    rw [hn, hn', mul_one] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
  · exact Or.inl (by rw [← hc', one_smul])
  · exact Or.inr (by rw [← hc', neg_smul, one_smul])

omit [MetricSpace P] in
/-- The opposite of a unit tangent vector is one. -/
theorem neg_mem_unitTangents {e w : E} {s : P} (h : ((e, w), s) ∈ unitTangents S) :
    ((e, -w), s) ∈ unitTangents S :=
  ⟨h.1, neg_mem h.2.1, by simpa using h.2.2⟩

/-- At each point of a family of curves there is a unit tangent vector. -/
theorem exists_mem_unitTangents (hS : IsFibrewiseSubmanifold 1 S) {q : E × P} (hq : q ∈ S) :
    ∃ w, ((q.1, w), q.2) ∈ unitTangents S := by
  have : Nontrivial (tangentLine S q) :=
    Module.nontrivial_of_finrank_eq_succ (hS.finrank_span_tangentConeAt hq)
  obtain ⟨v, hv⟩ := exists_ne (0 : tangentLine S q)
  have hv' : (v : E) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  refine ⟨‖toEuclidean (v : E)‖⁻¹ • (v : E), hq, Submodule.smul_mem _ _ v.2, ?_⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa using hv')]

/-- A limit of unit tangent vectors over a point of the family is a unit tangent vector. -/
theorem mem_unitTangents_of_mem_closure (hS : IsFibrewiseSubmanifold 1 S) {r : (E × E) × P}
    (hr : r ∈ closure (unitTangents S)) (hq : (r.1.1, r.2) ∈ S) : r ∈ unitTangents S := by
  obtain ⟨w₁, hw₁⟩ := exists_mem_unitTangents hS hq
  obtain ⟨ℓ, O, σ, W, -, hO, hW, hqW, hσ, -, huniq⟩ :=
    exists_tangentGraph hS hq hw₁.2.1 fun h ↦ by
      have := hw₁.2.2; dsimp only at h this; simp [h] at this
  let pr : (E × E) × P → E × P := fun r ↦ (r.1.1, r.2)
  have hpr : Continuous pr := by fun_prop
  obtain ⟨hrO, hrσ, -⟩ := huniq (pr r) hqW hq
  let F : (E × E) × P → E := fun r ↦ ℓ r.1.2 • fibreDeriv σ (ℓ r.1.1, r.2) 1
  have hF : ContinuousAt F r := by
    refine (by fun_prop : ContinuousAt (fun r : (E × E) × P ↦ ℓ r.1.2) r).smul ?_
    exact ContinuousAt.comp (g := fun x ↦ fibreDeriv σ x 1)
      ((((hσ.fibreDeriv hO).continuousOn.clm_apply continuousOn_const).continuousAt
        (hO.mem_nhds hrO))) (by fun_prop)
  have := mem_closure_iff_nhdsWithin_neBot.1 hr
  have hWev : ∀ᶠ r' in 𝓝[unitTangents S] r, pr r' ∈ W :=
    nhdsWithin_le_nhds ((hW.preimage hpr).mem_nhds hqW)
  have heq : r.1.2 = F r := by
    refine tendsto_nhds_unique ((by fun_prop : Continuous fun r : (E × E) × P ↦
        r.1.2).continuousWithinAt
      (s := unitTangents S) (x := r)) (hF.continuousWithinAt.congr' ?_)
    filter_upwards [hWev, self_mem_nhdsWithin] with r' hW' h'
    exact ((huniq _ hW' h'.1).2.2 _ h'.2.1).symm
  refine ⟨hq, ?_, ?_⟩
  · rw [heq]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨-, -, hspan⟩ := huniq (pr r) hqW hq
    have hm := hw₁.2.1
    rw [hspan _ hm] at hm
    exact (Submodule.smul_mem_iff _ fun h ↦ by
      have h₁ := hspan _ hw₁.2.1
      have h₂ := hw₁.2.2
      rw [show ℓ w₁ = 0 from h, zero_smul] at h₁
      dsimp only at h₁ h₂
      simp [h₁] at h₂).1 hm
  · have hn : Continuous fun r : (E × E) × P ↦ ‖toEuclidean r.1.2‖ :=
      (toEuclidean.continuous.comp (continuous_snd.comp continuous_fst)).norm
    exact tendsto_nhds_unique (hn.continuousWithinAt (s := unitTangents S) (x := r))
      (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun r' h' ↦ h'.2.2.symm))

/-- Near each point the unit tangent vectors are the graph of a smooth choice of one. -/
theorem exists_unitTangents_chart (hS : IsFibrewiseSubmanifold 1 S) {r : (E × E) × P}
    (hr : r ∈ unitTangents S) :
    ∃ (ℓ : E →L[ℝ] ℝ) (O : Set (ℝ × P)) (τ : ℝ × P → E × E) (W : Set (E × P))
      (W' : Set ((E × E) × P)),
      IsOpen O ∧ IsOpen W ∧ (r.1.1, r.2) ∈ W ∧ IsOpen W' ∧ r ∈ W' ∧
      IsSmoothAlongFibres τ O ∧
      (∀ x ∈ O, (τ x, x.2) ∈ unitTangents S ∧ ℓ (τ x).1 = x.1) ∧
      (∀ q ∈ W, q ∈ S → (ℓ q.1, q.2) ∈ O ∧ (τ (ℓ q.1, q.2)).1 = q.1) ∧
      τ (ℓ r.1.1, r.2) = r.1 ∧
      ∀ r' ∈ W', r' ∈ unitTangents S → (ℓ r'.1.1, r'.2) ∈ O ∧ τ (ℓ r'.1.1, r'.2) = r'.1 := by
  obtain ⟨hq, hw, hn⟩ := hr
  have hw₀ : r.1.2 ≠ 0 := fun h ↦ by simp [h] at hn
  obtain ⟨ℓ, O, σ, W, hℓw, hO, hW, hqW, hσ, hval, huniq⟩ := exists_tangentGraph hS hq hw hw₀
  let D : ℝ × P → E := fun x ↦ fibreDeriv σ x 1
  let nv : E → E := fun v ↦ ‖toEuclidean v‖⁻¹ • v
  let τ : ℝ × P → E × E := fun x ↦ (σ x, nv (D x))
  have hD₀ : ∀ x ∈ O, D x ≠ 0 := fun x hx h ↦ by
    simpa [D, show fibreDeriv σ x 1 = 0 from h] using (hval x hx).2.2.1
  have hnv : ContDiffOn ℝ ∞ nv {v | v ≠ 0} :=
    ((toEuclidean.contDiff.contDiffOn.norm ℝ fun v hv ↦ by simpa using hv).inv
      fun v hv ↦ by simpa using hv).smul contDiffOn_id
  have hτ : IsSmoothAlongFibres τ O := by
    refine hσ.prodMk ?_
    refine IsSmoothAlongFibres.comp (W := {v : E | v ≠ 0} ×ˢ (univ : Set P))
      (h := fun z : E × P ↦ nv z.1) ?_
      ((hσ.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ E (1 : ℝ))) hO
      (isOpen_ne.prod isOpen_univ) fun x hx ↦ ⟨hD₀ x hx, trivial⟩
    exact isSmoothAlongFibres_iff_forall.2 fun k ↦ IsContDiffAlongFibres.of_contDiffOn isOpen_ne
      (hnv.of_le (mod_cast le_top))
  have key : ∀ q ∈ W, q ∈ S → ∀ v ∈ tangentLine S q, ‖toEuclidean v‖ = 1 → 0 < ℓ v →
      nv (D (ℓ q.1, q.2)) = v := fun q hq hqS v hv hv1 hpos ↦ by
    obtain ⟨h₁, -, hspan⟩ := huniq q hq hqS
    have hv' : v = ℓ v • D (ℓ q.1, q.2) := hspan v hv
    have hnorm : 1 = ℓ v * ‖toEuclidean (D (ℓ q.1, q.2))‖ := by
      rw [← hv1]
      conv_lhs => rw [hv']
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    rw [show nv (D (ℓ q.1, q.2)) = ‖toEuclidean (D (ℓ q.1, q.2))‖⁻¹ • D (ℓ q.1, q.2) from rfl,
      ← (eq_inv_of_mul_eq_one_left hnorm.symm)]
    exact hv'.symm
  refine ⟨ℓ, O, τ, W, (fun r ↦ (r.1.1, r.2)) ⁻¹' W ∩ (fun r ↦ ℓ r.1.2) ⁻¹' Ioi 0, hO, hW, hqW,
    (hW.preimage (by fun_prop)).inter (isOpen_Ioi.preimage (by fun_prop)),
    ⟨hqW, by simp [hℓw]⟩, hτ, fun x hx ↦ ⟨⟨(hval x hx).1, ?_, ?_⟩, (hval x hx).2.1⟩,
    fun q hqW' hqS ↦ ⟨(huniq q hqW' hqS).1, (huniq q hqW' hqS).2.1⟩,
    Prod.ext (huniq _ hqW hq).2.1 (key _ hqW hq _ hw hn (by simp [hℓw])), fun r' hr' hr'U ↦ ?_⟩
  · exact Submodule.smul_mem _ _ (hval x hx).2.2.2
  · rw [show (τ x).2 = ‖toEuclidean (D x)‖⁻¹ • D x from rfl, map_smul, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (by simpa using hD₀ x hx)]
  · obtain ⟨h₁, h₂, -⟩ := huniq _ hr'.1 hr'U.1
    exact ⟨h₁, Prod.ext h₂ (key _ hr'.1 hr'U.1 _ hr'U.2.1 hr'U.2.2 hr'.2)⟩

/-- The unit tangent vectors form a family of curves. -/
theorem isFibrewiseSubmanifold_unitTangents (hS : IsFibrewiseSubmanifold 1 S) :
    IsFibrewiseSubmanifold 1 (unitTangents S) := by
  intro r hr
  obtain ⟨ℓ, O, τ, W, W', hO, -, -, hW', hrW, hτ, hval, -, -, huniq⟩ :=
    exists_unitTangents_chart hS hr
  have hw₀ : r.1.2 ≠ 0 := fun h ↦ by simpa [h] using hr.2.2
  obtain ⟨hrO, hrτ⟩ := huniq r hrW hr
  set z : E × E := fibreDeriv τ (ℓ r.1.1, r.2) 1
  let ℓ' : E × E →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.fst ℝ E E)
  have hz : ℓ' z = 1 := hτ.fibreDeriv_section hO ℓ' (ι := ContinuousLinearMap.id ℝ ℝ)
    (fun y hy ↦ (hval y hy).2) hrO 1
  let T : Submodule ℝ (E × E) := ℝ ∙ z
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  let π : E × E →L[ℝ] T := (LinearMap.toSpanSingleton ℝ T
    ⟨z, Submodule.mem_span_singleton_self z⟩).toContinuousLinearMap.comp ℓ'
  have hπ : ∀ x : T, π x = x := fun x ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.2
    refine Subtype.ext ?_
    change ℓ' (x : E × E) • z = x
    rw [← hc, map_smul, hz, smul_eq_mul, mul_one]
  let coord : T →L[ℝ] ℝ := ℓ'.comp T.subtypeL
  have hcoord : ∀ y : E × E, coord (π y) = ℓ' y := fun y ↦ by
    change ℓ' (ℓ' y • z) = ℓ' y
    rw [map_smul, hz, smul_eq_mul, mul_one]
  let O' : Set (T × P) := {x | (coord x.1, x.2) ∈ O}
  have hsec : ∀ x ∈ O', π (τ (coord x.1, x.2)) = x.1 := fun x hx ↦ by
    refine Subtype.ext ?_
    change ℓ (τ (coord x.1, x.2)).1 • z = x.1
    rw [(hval _ hx).2]
    exact congrArg Subtype.val (hπ x.1)
  have hτ' : IsSmoothAlongFibres (fun x : T × P ↦ τ (coord x.1, x.2)) O' := hτ.comp_right hO coord
  let Φ := (graphChart T π hπ O' (hO.preimage (by fun_prop)) _ hτ' hsec).restrOpen W' hW'
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ)
    (hO := hO.preimage (by fun_prop)) (hσ := hτ') (hsec := hsec)
  refine ⟨Φ, T, ⟨?_, hrW⟩, finrank_span_singleton hz₀, fun q _ ↦ rfl, hs.mono inter_subset_left,
    hs'.mono inter_subset_left, fun q hq ↦ Iff.trans ?_
      (graphChart_mem_iff (hπ := hπ) (hO := hO.preimage (by fun_prop)) (hσ := hτ') (hsec := hsec)
        hq.1).symm⟩
  · change (coord (π r.1), r.2) ∈ O
    rwa [hcoord]
  · change q ∈ unitTangents S ↔ τ (coord (π q.1), q.2) = q.1
    have hq1 : (coord (π q.1), q.2) ∈ O := hq.1
    rw [hcoord] at hq1 ⊢
    refine ⟨fun h ↦ (huniq q hq.2 h).2, fun h ↦ ?_⟩
    rw [show q = (τ (ℓ' q.1, q.2), q.2) from Prod.ext h.symm rfl]
    exact (hval _ hq1).1

/-- The tangent line of the unit tangent vectors contains a unique vector over the unit vector. -/
theorem existsUnique_tangent_lift (hS : IsFibrewiseSubmanifold 1 S) {r : (E × E) × P}
    (hr : r ∈ unitTangents S) : ∃! z ∈ tangentLine (unitTangents S) r, z.1 = r.1.2 := by
  obtain ⟨ℓ, O, τ, W, W', hO, hW, hqW, -, hrW, hτ, hval, hW₂, -, huniq⟩ :=
    exists_unitTangents_chart hS hr
  obtain ⟨hrO, hrτ⟩ := huniq r hrW hr
  set D := fibreDeriv τ (ℓ r.1.1, r.2) 1
  have hmem : D ∈ tangentLine (unitTangents S) r := by
    have h := fibreDeriv_mem_tangentLine hO hτ (fun x hx ↦ (hval x hx).1) hrO
    rwa [show τ (ℓ r.1.1, r.2) = r.1 from hrτ] at h
  have hfst : ∀ z ∈ tangentLine (unitTangents S) r, z.1 ∈ tangentLine S (r.1.1, r.2) := by
    intro z hz
    have hle : tangentLine (unitTangents S) r ≤
        (tangentLine S (r.1.1, r.2)).comap (LinearMap.fst ℝ E E) := Submodule.span_le.2
      fun v hv ↦ Submodule.subset_span (mapsTo_tangentConeAt (ContinuousLinearMap.fst ℝ E E)
        (fun y hy ↦ hy.1) r.1 hv)
    exact hle hz
  have hD1 : ℓ D.1 = 1 := hτ.fibreDeriv_section hO (ℓ.comp (ContinuousLinearMap.fst ℝ E E))
    (ι := ContinuousLinearMap.id ℝ ℝ) (fun y hy ↦ (hval y hy).2) hrO 1
  have hD0 : D ≠ 0 := fun h ↦ by simp [h] at hD1
  have hd := (isFibrewiseSubmanifold_unitTangents hS).finrank_span_tangentConeAt hr
  have hone : ∀ z ∈ tangentLine (unitTangents S) r, ∃ c : ℝ, z = c • D := fun z hz ↦ by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨D, hmem⟩ : tangentLine (unitTangents S) r)
      fun h ↦ hD0 (congrArg Subtype.val h)).1 hd ⟨z, hz⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, r.1.2 = c • D.1 := by
    have hD₁ : (⟨D.1, hfst _ hmem⟩ : tangentLine S (r.1.1, r.2)) ≠ 0 := fun h ↦ by
      simp [show D.1 = 0 from congrArg Subtype.val h] at hD1
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hD₁).1
      (hS.finrank_span_tangentConeAt hr.1) ⟨r.1.2, hr.2.1⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  refine ⟨c • D, ⟨Submodule.smul_mem _ _ hmem, by rw [Prod.smul_fst, hc]⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  obtain ⟨c', rfl⟩ := hone z hz
  have h : ℓ (c' • D.1) = ℓ (c • D.1) := congrArg ℓ (hz1.trans hc)
  rw [map_smul, map_smul, hD1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  rw [h]

open scoped Classical in
/-- The vector of the tangent line of the unit tangent vectors over the unit vector. -/
noncomputable def tangentLift (S : Set (E × P)) (r : (E × E) × P) : E × E :=
  if h : ∃ z ∈ tangentLine (unitTangents S) r, z.1 = r.1.2 then h.choose else 0

/-- The lift is tangent and lies over the unit vector. -/
theorem tangentLift_spec (hS : IsFibrewiseSubmanifold 1 S) {r : (E × E) × P}
    (hr : r ∈ unitTangents S) :
    tangentLift S r ∈ tangentLine (unitTangents S) r ∧ (tangentLift S r).1 = r.1.2 := by
  rw [tangentLift, dif_pos (existsUnique_tangent_lift hS hr).exists]
  exact (existsUnique_tangent_lift hS hr).exists.choose_spec

/-- The lift of the opposite vector is the mirror image of the opposite lift. -/
theorem tangentLift_neg (hS : IsFibrewiseSubmanifold 1 S) {e w : E} {s : P}
    (h : ((e, w), s) ∈ unitTangents S) :
    tangentLift S ((e, -w), s) =
      (-(tangentLift S ((e, w), s)).1, (tangentLift S ((e, w), s)).2) := by
  let A : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (-ContinuousLinearMap.snd ℝ E E)
  obtain ⟨hz, hz1⟩ := tangentLift_spec hS h
  have hle : tangentLine (unitTangents S) ((e, w), s) ≤
      (tangentLine (unitTangents S) ((e, -w), s)).comap A.toLinearMap :=
    Submodule.span_le.2 fun v hv ↦ Submodule.subset_span
      (mapsTo_tangentConeAt A (fun y hy ↦ neg_mem_unitTangents (e := y.1) (w := y.2) hy) (e, w) hv)
  refine (existsUnique_tangent_lift hS (neg_mem_unitTangents h)).unique
    (tangentLift_spec hS (neg_mem_unitTangents h)) ⟨?_, ?_⟩
  · have := hle (neg_mem hz)
    change A (-tangentLift S ((e, w), s)) ∈ tangentLine (unitTangents S) ((e, -w), s) at this
    rwa [show A (-tangentLift S ((e, w), s)) =
      (-(tangentLift S ((e, w), s)).1, (tangentLift S ((e, w), s)).2) from
        Prod.ext (by simp [A]) (by simp [A])] at this
  · exact congrArg Neg.neg hz1

/-- The lift varies continuously. -/
theorem continuousOn_tangentLift (hS : IsFibrewiseSubmanifold 1 S) :
    ContinuousOn (tangentLift S) (unitTangents S) := by
  intro r hr
  obtain ⟨ℓ, O, τ, W, W', hO, -, -, hW', hrW, hτ, hval, -, -, huniq⟩ :=
    exists_unitTangents_chart hS hr
  let F : (E × E) × P → E × E := fun r ↦ ℓ r.1.2 • fibreDeriv τ (ℓ r.1.1, r.2) 1
  have hF : ContinuousAt F r :=
    (by fun_prop : ContinuousAt (fun r : (E × E) × P ↦ ℓ r.1.2) r).smul
      (ContinuousAt.comp (g := fun x ↦ fibreDeriv τ x 1)
        (((hτ.fibreDeriv hO).continuousOn.clm_apply continuousOn_const).continuousAt
          (hO.mem_nhds (huniq r hrW hr).1)) (by fun_prop))
  have heq : ∀ r' ∈ W' ∩ unitTangents S, tangentLift S r' = F r' := by
    rintro r' ⟨hr'W, hr'⟩
    obtain ⟨hrO, hrτ⟩ := huniq r' hr'W hr'
    obtain ⟨hz, hz1⟩ := tangentLift_spec hS hr'
    have hd := (isFibrewiseSubmanifold_unitTangents hS).finrank_span_tangentConeAt hr'
    have hD := fibreDeriv_mem_tangentLine hO hτ (fun x hx ↦ (hval x hx).1) hrO
    rw [show τ (ℓ r'.1.1, r'.2) = r'.1 from hrτ] at hD
    have hD1 : ℓ (fibreDeriv τ (ℓ r'.1.1, r'.2) 1).1 = 1 :=
      hτ.fibreDeriv_section hO (ℓ.comp (ContinuousLinearMap.fst ℝ E E))
        (ι := ContinuousLinearMap.id ℝ ℝ) (fun y hy ↦ (hval y hy).2) hrO 1
    have hD0 : (⟨_, hD⟩ : tangentLine (unitTangents S) r') ≠ 0 := fun h ↦ by
      simp [show fibreDeriv τ (ℓ r'.1.1, r'.2) 1 = 0 from congrArg Subtype.val h] at hD1
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hD0).1 hd ⟨_, hz⟩
    have hc' : c • fibreDeriv τ (ℓ r'.1.1, r'.2) 1 = tangentLift S r' := congrArg Subtype.val hc
    rw [← hc']
    refine congrArg (fun t : ℝ ↦ t • fibreDeriv τ (ℓ r'.1.1, r'.2) 1) ?_
    rw [← hz1, ← hc', Prod.smul_fst, map_smul, hD1, smul_eq_mul, mul_one]
  exact hF.continuousWithinAt.congr_of_eventuallyEq
    (eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hW'.mem_nhds hrW))
      self_mem_nhdsWithin) heq) (heq r ⟨hrW, hr⟩)

end CobordismLow.DimensionOne
