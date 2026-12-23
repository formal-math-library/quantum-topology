import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreBands
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.FamilyImage
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Charts of the doubles of the fibres in the orthant

Over a trivialising open set of labels a point of a fibre with positive radial coordinates comes
from such a point of the fibre over the centre: else the inverse of the trivialisation would have a
least radial coordinate there, against the tangent vector along the radial line.  So the doubles
pulled back along a continuous map to the labels have charts at these points.

## Main results

* `CobordismSingularities.StrataSmoothing.exists_chart_fibreDouble`
-/

open Set Filter Bundle Module HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k : ℕ} {X : StructuredShape n k} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
  {x : (X.bundle i.succ).Base}

/-- The points of the strata of the fibres lie in the orthant. -/
theorem radial_nonneg_of_mem_linkVectors (hX : ∀ α, X.IsLinkFibre i α) {q : PointVector}
    (hq : (x, q) ∈ X.linkVectors i j) {p : ℕ} (hp : p < (i : ℕ) - (j : ℕ)) : 0 ≤ q.1 p := by
  obtain ⟨r, σ, -, -, hfwd, -⟩ := exists_fibreCylinder X i j hX (x := x)
  have ht : IsSlabTime (n := n) i (slabTime i) := by
    simpa using isSlabTime_slabTime_add (n := n) i (δ := 0) (by norm_num) fun _ _ ↦ rfl
  obtain ⟨e, u, v, rfl, -, hpos, -⟩ := hfwd q hq _ ht (ExtSimplex.vertex 0)
  by_cases h : p < r
  · simpa [extendZero, h] using hpos ⟨p, h⟩ hp
  · simp [extendZero, h]

/-- A point with its vanishing vector lies in a stratum of a fibre exactly when it is in the double
and in the orthant. -/
theorem mem_linkVectors_zero_iff (hX : ∀ α, X.IsLinkFibre i α) {M : ℕ} {e : Fin M → ℝ} :
    (x, (extendZero M e, (0 : ℕ → ℝ))) ∈ X.linkVectors i j ↔
      e ∈ fibreDouble X i j M x ∧ ∀ p < (i : ℕ) - (j : ℕ), 0 ≤ extendZero M e p := by
  constructor
  · intro h
    have hpos : ∀ p < (i : ℕ) - (j : ℕ), 0 ≤ extendZero M e p := fun p hp ↦
      radial_nonneg_of_mem_linkVectors hX h hp
    refine ⟨?_, hpos⟩
    show (x, (foldSeq ((i : ℕ) - (j : ℕ)) (extendZero M e), (0 : ℕ → ℝ))) ∈ X.linkVectors i j
    rwa [foldSeq_of_nonneg hpos]
  · rintro ⟨h, hpos⟩
    have h' : (x, (foldSeq ((i : ℕ) - (j : ℕ)) (extendZero M e), (0 : ℕ → ℝ))) ∈
      X.linkVectors i j := h
    rwa [foldSeq_of_nonneg hpos] at h'

/-- A submanifold of `ℝ^M` is near each point the graph of a section of a projection onto its
tangent space there, with derivative the inclusion. -/
theorem exists_section {M d : ℕ} {A : Set (Fin M → ℝ)}
    (hA : IsFibrewiseSubmanifold d {q : (Fin M → ℝ) × ExtSimplex 0 | q.1 ∈ A}) {e : Fin M → ℝ}
    (he : e ∈ A) :
    finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ A e)) = d ∧
      ∃ (pr : (Fin M → ℝ) →L[ℝ] Submodule.span ℝ (tangentConeAt ℝ A e))
        (O : Set (Submodule.span ℝ (tangentConeAt ℝ A e))) (W : Set (Fin M → ℝ))
        (γ : Submodule.span ℝ (tangentConeAt ℝ A e) → (Fin M → ℝ)),
      (∀ v : Submodule.span ℝ (tangentConeAt ℝ A e), pr v = v) ∧ IsOpen O ∧ IsOpen W ∧ e ∈ W ∧
      ContDiffOn ℝ ∞ γ O ∧ pr e ∈ O ∧ γ (pr e) = e ∧
      HasFDerivAt γ (Submodule.span ℝ (tangentConeAt ℝ A e)).subtypeL (pr e) ∧
      (∀ v ∈ O, γ v ∈ A ∧ pr (γ v) = v) ∧ ∀ y ∈ W, y ∈ A → pr y ∈ O ∧ γ (pr y) = y := by
  set T := Submodule.span ℝ (tangentConeAt ℝ A e)
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  have hp : ((e, s) : (Fin M → ℝ) × ExtSimplex 0) ∈ {q | q.1 ∈ A} := he
  refine ⟨?_, ?_⟩
  · have h := hA.finrank_span_tangentConeAt hp
    exact h
  obtain ⟨pr₀, hpr₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let pr : (Fin M → ℝ) →L[ℝ] T := pr₀.toContinuousLinearMap
  have hpr : ∀ v : T, pr v = v := fun v ↦ DFunLike.congr_fun hpr₀ v
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hA.exists_graph hp (T := T) rfl pr hpr
  obtain ⟨hpO, hpσ⟩ := huniq _ hpW hp
  let O' : Set T := {v | (v, s) ∈ O}
  have hO' : IsOpen O' := hO.preimage (by fun_prop)
  have hd : HasFDerivAt (fun v ↦ σ (v, s)) T.subtypeL (pr e) := by
    refine (hσ.hasFDerivAt hpO).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have h₁ : pr (fibreDeriv σ (pr e, s) v) = v :=
      IsSmoothAlongFibres.fibreDeriv_section hO hσ pr (ι := ContinuousLinearMap.id ℝ T)
        (fun x hx ↦ (hval x hx).2) hpO v
    have h₂ : fibreDeriv σ (pr e, s) v ∈ T :=
      (span_tangentConeAt_of_graph pr hpr hO hW hσ hval huniq hpW hp).ge ⟨v, rfl⟩
    exact (congrArg Subtype.val (hpr ⟨_, h₂⟩)).symm.trans (congrArg Subtype.val h₁)
  exact ⟨pr, O', {y | (y, s) ∈ W}, fun v ↦ σ (v, s), hpr, hO', hW.preimage (by fun_prop), hpW,
    fun v hv ↦ (hσ.1 (v, s) hv).contDiffWithinAt, hpO, hpσ, hd,
    fun v hv ↦ ⟨(hval (v, s) hv).1, (hval (v, s) hv).2⟩, fun y hy hyA ↦ huniq (y, s) hy hyA⟩

/-- The restriction of sequences to their first coordinates. -/
def firstCoords (M : ℕ) : (ℕ → ℝ) →L[ℝ] (Fin M → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (p : ℕ)

/-- The first coordinates of a sequence extended by zero. -/
theorem firstCoords_extendZero {M : ℕ} (v : Fin M → ℝ) : firstCoords M (extendZero M v) = v := by
  funext p
  simp [firstCoords, extendZero]

/-- Extending by zero is continuous. -/
theorem continuous_extendZero (M : ℕ) : Continuous (extendZero M) :=
  continuous_pi fun p ↦ by
    by_cases h : p < M
    · simpa [extendZero, h] using continuous_apply (⟨p, h⟩ : Fin M)
    · simpa [extendZero, h] using (continuous_const : Continuous fun _ : Fin M → ℝ ↦ (0 : ℝ))

section Trivial

variable (hX : ∀ i α, X.IsLinkFibre i α) (hkn : k ≤ n) {x₀ : (X.bundle i.succ).Base}
  {U : Set (X.bundle i.succ).Base} {r : ℕ} {ε : ℝ}

include hX hkn in
/-- Over a trivialising set with collars of width `ε` the orthant part of a fibre lies in `ℝ^r`,
and a point with positive radial coordinates comes from one over the centre. -/
theorem pos_of_trivial (hx₀ : x₀ ∈ U) (hε : 0 < ε)
    (hcol : ∀ (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber), α.proj = x₀ →
      ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
        (X.truncate i i.isLt.le).IsCollared i' j (fun _ ↦ ε) (X.frameCylinder i α i'.succ)
          (X.frameCylinder i α (j.castLE (Nat.succ_le_succ i'.isLt.le))) (X.frameWalls i α i' j))
    {h g : (X.bundle i.succ).Base × PointVector → PointVector}
    (hg : ContinuousOn g (X.linkVectors i j ∩ Prod.fst ⁻¹' U))
    (hgh : ∀ y ∈ U, (∀ q, (x₀, q) ∈ X.linkVectors i j →
        (y, h (y, q)) ∈ X.linkVectors i j ∧ g (y, h (y, q)) = q) ∧
      ∀ q, (y, q) ∈ X.linkVectors i j →
        (x₀, g (y, q)) ∈ X.linkVectors i j ∧ h (y, g (y, q)) = q)
    {ψ : (X.bundle i.succ).Base → (Fin r → ℝ) → (Fin r → ℝ)}
    (hψc : ∀ y ∈ U, ContDiff ℝ ∞ (ψ y))
    (hψ : ∀ y ∈ U, ∀ q, (x₀, q) ∈ X.linkVectors i j → ∃ e u : Fin r → ℝ,
      q = (extendZero r e, extendZero r u) ∧
        h (y, q) = (extendZero r (ψ y e), extendZero r (fderiv ℝ (ψ y) e u)))
    {y : (X.bundle i.succ).Base} (hy : y ∈ U) {e₁ e₀ : Fin r → ℝ}
    (hmem₀ : (x₀, (extendZero r e₀, (0 : ℕ → ℝ))) ∈ X.linkVectors i j) (he : ψ y e₀ = e₁)
    (hpos : ∀ p < (i : ℕ) - (j : ℕ), 0 < extendZero r e₁ p) :
    ∀ p < (i : ℕ) - (j : ℕ), 0 < extendZero r e₀ p := by
  have hn : (i : ℕ) < n := i.isLt.trans_le hkn
  have hrR : ∀ z ∈ U, ∀ q, (z, q) ∈ X.linkVectors i j → ∀ p, r ≤ p → q.1 p = 0 ∧ q.2 p = 0 := by
    intro z hz q hq p hp
    obtain ⟨h0, hh⟩ := (hgh z hz).2 q hq
    obtain ⟨e, u, -, hq'⟩ := hψ z hz _ h0
    rw [hh] at hq'
    subst hq'
    exact ⟨dif_neg hp.not_gt, dif_neg hp.not_gt⟩
  intro p hpc
  refine (radial_nonneg_of_mem_linkVectors (hX i) hmem₀ hpc).lt_of_ne fun hp0 ↦ ?_
  have hpr : p < r := by
    by_contra hpr
    exact (hpos p hpc).ne' (dif_neg hpr)
  -- the two fibres near the points
  obtain ⟨-, hA₀, hT₀⟩ := isFibrewiseSubmanifold_fibreDouble X i j (hX i) hn (hrR x₀ hx₀)
  obtain ⟨-, hA₁, hT₁⟩ := isFibrewiseSubmanifold_fibreDouble X i j (hX i) hn (hrR y hy)
  obtain ⟨he₀, he₀pos⟩ := (mem_linkVectors_zero_iff (hX i)).1 hmem₀
  have he₀pos' : ∀ q : Fin r, (q : ℕ) < (i : ℕ) - (j : ℕ) → 0 ≤ e₀ q := fun q hq ↦ by
    simpa [extendZero] using he₀pos q hq
  obtain ⟨hh₀, hgh₀⟩ := (hgh y hy).1 _ hmem₀
  obtain ⟨e', u', hq', hhq⟩ := hψ y hy _ hmem₀
  obtain ⟨h1, h2⟩ := Prod.mk.inj hq'
  obtain rfl : e₀ = e' := extendZero_injective r h1
  obtain rfl : u' = 0 := extendZero_injective r (h2.symm.trans (extendZero_zero_vector r).symm)
  rw [map_zero, extendZero_zero_vector, he] at hhq
  rw [hhq] at hh₀ hgh₀
  obtain ⟨he₁, -⟩ := (mem_linkVectors_zero_iff (hX i)).1 hh₀
  have he₁pos : ∀ q : Fin r, (q : ℕ) < (i : ℕ) - (j : ℕ) → 0 ≤ e₁ q := fun q hq ↦ by
    simpa [extendZero] using (hpos q hq).le
  let T₀ := Submodule.span ℝ (tangentConeAt ℝ (fibreDouble X i j r x₀) e₀)
  let T₁ := Submodule.span ℝ (tangentConeAt ℝ (fibreDouble X i j r y) e₁)
  obtain ⟨-, pr₀, O₀, W₀, γ₀, hpr₀, hO₀, hW₀, heW₀, hγ₀, he₀O, hγe₀, hdγ₀, hval₀, huniq₀⟩ :=
    exists_section hA₀ he₀
  obtain ⟨-, pr₁, O₁, W₁, γ₁, hpr₁, hO₁, hW₁, heW₁, hγ₁, he₁O, hγe₁, hdγ₁, hval₁, huniq₁⟩ :=
    exists_section hA₁ he₁
  let dψ : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fderiv ℝ (ψ y) e₀
  have hdψ : HasFDerivAt (ψ y) dψ e₀ :=
    ((hψc y hy).differentiable (by simp) e₀).hasFDerivAt
  -- the derivative is a bijection of the tangent spaces
  have hmap : ∀ v : T₀, dψ v ∈ T₁ ∧ g (y, (extendZero r e₁, extendZero r (dψ v))) =
      (extendZero r e₀, extendZero r (v : Fin r → ℝ)) := fun v ↦ by
    have hv := (hT₀ e₀ he₀ he₀pos' v).1 v.2
    obtain ⟨hv1, hv2⟩ := (hgh y hy).1 _ hv
    obtain ⟨e', u', hq', hhq'⟩ := hψ y hy _ hv
    obtain ⟨h1, h2⟩ := Prod.mk.inj hq'
    obtain rfl := extendZero_injective r h1
    obtain rfl := extendZero_injective r h2
    rw [he] at hhq'
    rw [hhq'] at hv1 hv2
    exact ⟨(hT₁ e₁ he₁ he₁pos _).2 hv1, hv2⟩
  have honto : ∀ w : T₁, ∃ v : T₀, dψ v = w := fun w ↦ by
    have hw := (hT₁ e₁ he₁ he₁pos w).1 w.2
    obtain ⟨hw0, hhw⟩ := (hgh y hy).2 _ hw
    obtain ⟨e', u', hq', hhq'⟩ := hψ y hy _ hw0
    rw [hhw] at hhq'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hhq'
    -- the point is the given one
    have hw0' : (x₀, (extendZero r e', (0 : ℕ → ℝ))) ∈ X.linkVectors i j := by
      have := (Extend.isRegularLink_of_isLinkFibre hn (hX i) j).zero_mem
        (show (x₀, ((g (y, (extendZero r e₁, extendZero r (w : Fin r → ℝ)))).1,
          (g (y, (extendZero r e₁, extendZero r (w : Fin r → ℝ)))).2)) ∈ X.linkVectors i j from hw0)
      rwa [show (g (y, (extendZero r e₁, extendZero r (w : Fin r → ℝ)))).1 = extendZero r e' from
        congrArg Prod.fst hq'] at this
    obtain ⟨-, hz2⟩ := (hgh y hy).1 _ hw0'
    obtain ⟨e'', u'', hq'', hhq''⟩ := hψ y hy _ hw0'
    obtain ⟨h3, h4⟩ := Prod.mk.inj hq''
    obtain rfl := extendZero_injective r h3
    obtain rfl : u'' = 0 := extendZero_injective r (h4.symm.trans (extendZero_zero_vector r).symm)
    rw [map_zero, extendZero_zero_vector, ← h1] at hhq''
    rw [hhq''] at hz2
    obtain rfl : e₀ = e' := extendZero_injective r (congrArg Prod.fst (hgh₀.symm.trans hz2))
    rw [hq'] at hw0
    exact ⟨⟨u', (hT₀ e₀ he₀ he₀pos' u').2 hw0⟩, (extendZero_injective r h2).symm⟩
  let A : T₀ →L[ℝ] T₁ := pr₁.comp (dψ.comp T₀.subtypeL)
  have hAv : ∀ v : T₀, A v = ⟨dψ v, (hmap v).1⟩ := fun v ↦ hpr₁ ⟨dψ v, (hmap v).1⟩
  have hAbij : Function.Bijective A := by
    refine ⟨(injective_iff_map_eq_zero A).2 fun v hv ↦ ?_, fun w ↦ ?_⟩
    · have h0 : dψ v = 0 := congrArg Subtype.val ((hAv v).symm.trans hv)
      have h1 := (hmap v).2
      rw [h0, extendZero_zero_vector, hgh₀] at h1
      exact Subtype.ext (extendZero_injective r
        ((congrArg Prod.snd h1).symm.trans (extendZero_zero_vector r).symm))
    · obtain ⟨v, hv⟩ := honto w
      exact ⟨v, (hAv v).trans (Subtype.ext hv)⟩
  let Ae : T₀ ≃L[ℝ] T₁ := (LinearEquiv.ofBijective A.toLinearMap hAbij).toContinuousLinearEquiv
  -- the inverse of the trivialisation
  let G : T₁ → T₀ := fun w ↦
    pr₀ (firstCoords r (g (y, (extendZero r (γ₁ w), (0 : ℕ → ℝ)))).1)
  have hev : ∀ᶠ w in 𝓝 (pr₁ e₁), w ∈ O₁ ∧
      (y, (extendZero r (γ₁ w), (0 : ℕ → ℝ))) ∈ X.linkVectors i j ∩ Prod.fst ⁻¹' U := by
    have hc : ∀ q : Fin r, (q : ℕ) < (i : ℕ) - (j : ℕ) → ∀ᶠ w in 𝓝 (pr₁ e₁), 0 < γ₁ w q :=
      fun q hq ↦ by
        refine continuousAt_const.eventually_lt
          ((continuous_apply q).continuousAt.comp hdγ₁.continuousAt) ?_
        show 0 < γ₁ (pr₁ e₁) q
        simpa [hγe₁, extendZero] using hpos q hq
    filter_upwards [hO₁.mem_nhds he₁O,
      (eventually_all.2 fun q : Fin r ↦ (eventually_imp_distrib_left.2 (hc q)))] with w hw hwpos
    refine ⟨hw, (mem_linkVectors_zero_iff (hX i)).2 ⟨(hval₁ w hw).1, fun q hq ↦ ?_⟩, hy⟩
    by_cases hqr : q < r
    · simpa [extendZero, hqr] using (hwpos ⟨q, hqr⟩ hq).le
    · simp [extendZero, hqr]
  have hcg : ContinuousAt
      (fun w ↦ firstCoords r (g (y, (extendZero r (γ₁ w), (0 : ℕ → ℝ)))).1) (pr₁ e₁) := by
    refine (firstCoords r).continuous.continuousAt.comp (continuous_fst.continuousAt.comp ?_)
    refine (hg _ hev.self_of_nhds.2).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun w hw ↦ hw.2⟩)
    exact continuousAt_const.prodMk
      (((continuous_extendZero r).continuousAt.comp hdγ₁.continuousAt).prodMk continuousAt_const)
  have hG₀ : firstCoords r (g (y, (extendZero r (γ₁ (pr₁ e₁)), (0 : ℕ → ℝ)))).1 = e₀ := by
    rw [hγe₁, hgh₀, firstCoords_extendZero]
  have hnear : ∀ᶠ w in 𝓝 (pr₁ e₁), γ₀ (G w) =
        firstCoords r (g (y, (extendZero r (γ₁ w), (0 : ℕ → ℝ)))).1 ∧
      pr₁ (ψ y (γ₀ (G w))) = w ∧ 0 ≤ γ₀ (G w) ⟨p, hpr⟩ := by
    filter_upwards [hev, hcg.preimage_mem_nhds (hW₀.mem_nhds (hG₀.symm ▸ heW₀))]
      with w ⟨hwO, hwL, _⟩ hwW
    obtain ⟨hw0, hhw⟩ := (hgh y hy).2 _ hwL
    obtain ⟨e', u', hq', hhq'⟩ := hψ y hy _ hw0
    rw [hhw] at hhq'
    have hfst : firstCoords r (g (y, (extendZero r (γ₁ w), (0 : ℕ → ℝ)))).1 = e' := by
      rw [congrArg Prod.fst hq', firstCoords_extendZero]
    have he'A := (mem_linkVectors_zero_iff (hX i)).1
      ((Extend.isRegularLink_of_isLinkFibre hn (hX i) j).zero_mem
        (show (x₀, (extendZero r e', extendZero r u')) ∈ X.linkVectors i j by
          rw [← hq']; exact hw0))
    have hγG : γ₀ (G w) = e' := by
      show γ₀ (pr₀ (firstCoords r (g (y, (extendZero r (γ₁ w), (0 : ℕ → ℝ)))).1)) = e'
      rw [hfst]
      exact (huniq₀ _ (hfst ▸ hwW) he'A.1).2
    refine ⟨hγG.trans hfst.symm, ?_, ?_⟩
    · rw [hγG, ← extendZero_injective r (congrArg Prod.fst hhq')]
      exact (hval₁ w hwO).2
    · rw [hγG]
      simpa [extendZero, hpr] using he'A.2 p hpc
  have hGe : G (pr₁ e₁) = pr₀ e₀ := congrArg pr₀ hG₀
  have hdG : HasFDerivAt G (Ae.symm : T₁ →L[ℝ] T₀) (pr₁ e₁) := by
    refine HasFDerivAt.of_local_left_inverse (f := fun v ↦ pr₁ (ψ y (γ₀ v)))
      (pr₀.continuous.continuousAt.comp hcg) ?_ (hnear.mono fun w hw ↦ hw.2.1)
    rw [hGe]
    have hd' : HasFDerivAt (ψ y) dψ (γ₀ (pr₀ e₀)) := by rw [hγe₀]; exact hdψ
    exact pr₁.hasFDerivAt.comp (pr₀ e₀) (hd'.comp (pr₀ e₀) hdγ₀)
  -- the radial coordinate is least there
  let P : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨p, hpr⟩
  have hdp : HasFDerivAt (fun w ↦ P (γ₀ (G w)))
      (P.comp (T₀.subtypeL.comp (Ae.symm : T₁ →L[ℝ] T₀))) (pr₁ e₁) := by
    have hd₀ : HasFDerivAt γ₀ T₀.subtypeL (G (pr₁ e₁)) := by rw [hGe]; exact hdγ₀
    exact P.hasFDerivAt.comp (pr₁ e₁) (hd₀.comp (pr₁ e₁) hdG)
  have hmin : IsLocalMin (fun w ↦ P (γ₀ (G w))) (pr₁ e₁) := by
    refine hnear.mono fun w hw ↦ ?_
    show γ₀ (G (pr₁ e₁)) ⟨p, hpr⟩ ≤ γ₀ (G w) ⟨p, hpr⟩
    rw [hGe, hγe₀, show e₀ ⟨p, hpr⟩ = 0 by simpa [extendZero, hpr] using hp0.symm]
    exact hw.2.2
  have hzero : ∀ v ∈ T₀, v ⟨p, hpr⟩ = 0 := fun v hv ↦ by
    have := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero hdp) (Ae ⟨v, hv⟩)
    simpa [P] using this
  -- but the radial direction is tangent
  obtain ⟨α, hα⟩ := Extend.exists_frame (X.bundle i.succ) x₀
  let i' : Fin (i : ℕ) := ⟨(i : ℕ) - 1 - p, by omega⟩
  have hi' : radialCoord (i : ℕ) (i' : ℕ) = p := by
    show (i : ℕ) - ((i : ℕ) - 1 - p + 1) = p
    omega
  let j' : Fin ((i' : ℕ) + 1) := ⟨(j : ℕ), by show (j : ℕ) < (i : ℕ) - 1 - p + 1; omega⟩
  obtain ⟨-, hslide, -⟩ := linkVectors_band X hX hkn (hcol α hα i' j')
    (e := extendZero r e₀) (by rw [hα]; exact hmem₀)
    (by rw [hi']; exact (hp0.symm.trans_lt hε :))
  rw [hi', hα] at hslide
  have hseg : segment ℝ e₀ (e₀ + (ε / 2) • Pi.single ⟨p, hpr⟩ 1) ⊆ fibreDouble X i j r x₀ := by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    have hs := hslide (θ * (ε / 2)) (mul_nonneg hθ.1 (by linarith))
      (by nlinarith [hθ.2])
    refine ((mem_linkVectors_zero_iff (hX i)).1 ?_).1
    rw [show j'.castLE (Nat.succ_le_succ i'.isLt.le) = j from Fin.ext rfl] at hs
    convert hs using 3
    funext q
    by_cases hq : q < r
    · rcases eq_or_ne q p with rfl | hqp
      · have h0 : e₀ ⟨q, hpr⟩ = 0 := by simpa [extendZero, hpr] using hp0.symm
        simp [extendZero, hpr, h0]
      · simp [extendZero, hq, hqp]
    · rw [Function.update_of_ne (by omega)]
      simp [extendZero, hq]
  have hv := mem_tangentConeAt_of_segment_subset hseg
  rw [add_sub_cancel_left] at hv
  have := hzero _ (Submodule.subset_span hv)
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
  linarith

include hX hkn in
/-- **Charts in the orthant.** Over a trivialising set with collars, the doubles pulled back along
a continuous map to the labels, inside `ℝ^N`, have a chart at every point with positive radial
coordinates. -/
theorem exists_chart_fibreDouble {P : Type} [TopologicalSpace P] (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hε : 0 < ε)
    (hcol : ∀ (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber), α.proj = x₀ →
      ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
        (X.truncate i i.isLt.le).IsCollared i' j (fun _ ↦ ε) (X.frameCylinder i α i'.succ)
          (X.frameCylinder i α (j.castLE (Nat.succ_le_succ i'.isLt.le))) (X.frameWalls i α i' j))
    (htriv : X.IsTrivialOver i j x₀ U r) {D : Set P} (hD : IsOpen D)
    {u : P → (X.bundle i.succ).Base} (hu : ContinuousOn u D) {N : ℕ}
    (hN : ∀ s ∈ D, ∀ q, (u s, q) ∈ X.linkVectors i j → ∀ p, N ≤ p → q.1 p = 0 ∧ q.2 p = 0)
    (hcN : (i : ℕ) - (j : ℕ) ≤ N) {e : Fin N → ℝ} {s : P} (hs : s ∈ D) (hsU : u s ∈ U)
    (he : e ∈ fibreDouble X i j N (u s))
    (hpos : ∀ p : Fin N, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 < e p) :
    ∃ (Φ : OpenPartialHomeomorph ((Fin N → ℝ) × P) ((Fin N → ℝ) × P))
      (L : Submodule ℝ (Fin N → ℝ)),
      (e, s) ∈ Φ.source ∧ finrank ℝ L = (i : ℕ) - (j : ℕ) ∧ (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
      IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
      IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
      ∀ q ∈ Φ.source,
        (q ∈ {q : (Fin N → ℝ) × P | q.2 ∈ D ∧ q.1 ∈ fibreDouble X i j N (u q.2)} ↔
          (Φ q).1 ∈ L) := by
  obtain ⟨h, g, -, hg, hgh, ψ, hψs, hψ⟩ := htriv
  have hn : (i : ℕ) < n := i.isLt.trans_le hkn
  have hrR : ∀ z ∈ U, ∀ q, (z, q) ∈ X.linkVectors i j → ∀ p, r ≤ p → q.1 p = 0 ∧ q.2 p = 0 := by
    intro z hz q hq p hp
    obtain ⟨h0, hh⟩ := (hgh z hz).2 q hq
    obtain ⟨e, u, -, hq'⟩ := hψ z hz _ h0
    rw [hh] at hq'
    subst hq'
    exact ⟨dif_neg hp.not_gt, dif_neg hp.not_gt⟩
  obtain ⟨-, hA₀, hT₀⟩ := isFibrewiseSubmanifold_fibreDouble X i j (hX i) hn (hrR x₀ hx₀)
  -- positive points of the pulled doubles are points of the strata
  have hLV : ∀ q : (Fin N → ℝ) × P, q.2 ∈ D → q.1 ∈ fibreDouble X i j N (u q.2) →
      (∀ p : Fin N, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 < q.1 p) →
      (u q.2, (extendZero N q.1, (0 : ℕ → ℝ))) ∈ X.linkVectors i j := fun q _ hq hqpos ↦
    (mem_linkVectors_zero_iff (hX i)).2 ⟨hq, fun p hp ↦ by
      by_cases hpN : p < N
      · simpa [extendZero, hpN] using (hqpos ⟨p, hpN⟩ hp).le
      · simp [extendZero, hpN]⟩
  have hval : ∀ z ∈ U, ∀ a : Fin r → ℝ, (x₀, (extendZero r a, (0 : ℕ → ℝ))) ∈ X.linkVectors i j →
      (z, (extendZero r (ψ z a), (0 : ℕ → ℝ))) ∈ X.linkVectors i j ∧
        g (z, (extendZero r (ψ z a), (0 : ℕ → ℝ))) = (extendZero r a, 0) := by
    intro z hz a ha
    obtain ⟨h1, h2⟩ := (hgh z hz).1 _ ha
    obtain ⟨a', u', hq', hhq⟩ := hψ z hz _ ha
    obtain ⟨k1, k2⟩ := Prod.mk.inj hq'
    obtain rfl := extendZero_injective r k1
    obtain rfl : u' = 0 := extendZero_injective r (k2.symm.trans (extendZero_zero_vector r).symm)
    rw [map_zero, extendZero_zero_vector] at hhq
    rw [hhq] at h1 h2
    exact ⟨h1, h2⟩
  have hback : ∀ z ∈ U, ∀ q : ℕ → ℝ, (z, (q, (0 : ℕ → ℝ))) ∈ X.linkVectors i j →
      (x₀, (extendZero r (firstCoords r (g (z, (q, 0))).1), (0 : ℕ → ℝ))) ∈ X.linkVectors i j ∧
        q = extendZero r (ψ z (firstCoords r (g (z, (q, 0))).1)) := by
    intro z hz q hq
    obtain ⟨h0, hh⟩ := (hgh z hz).2 _ hq
    obtain ⟨a, v, hqa, hha⟩ := hψ z hz _ h0
    rw [hh] at hha
    rw [congrArg Prod.fst hqa, firstCoords_extendZero]
    refine ⟨(Extend.isRegularLink_of_isLinkFibre hn (hX i) j).zero_mem
      (u := extendZero r v) ?_, congrArg Prod.fst hha⟩
    rw [← hqa]
    exact h0
  have hcq := hLV (e, s) hs he hpos
  obtain ⟨hmem₀, he₁⟩ := hback (u s) hsU _ hcq
  set e₀ := firstCoords r (g (u s, (extendZero N e, (0 : ℕ → ℝ)))).1
  have he₀pos : ∀ p < (i : ℕ) - (j : ℕ), 0 < extendZero r e₀ p := by
    refine pos_of_trivial hX hkn hx₀ hε hcol hg hgh hψs.1 hψ hsU hmem₀ rfl fun p hp ↦ ?_
    rw [← he₁]
    by_cases hpN : p < N
    · simpa [extendZero, hpN] using hpos ⟨p, hpN⟩ hp
    · omega
  obtain ⟨he₀, -⟩ := (mem_linkVectors_zero_iff (hX i)).1 hmem₀
  let T := Submodule.span ℝ (tangentConeAt ℝ (fibreDouble X i j r x₀) e₀)
  obtain ⟨hdim, pr, O₀, W₀, γ, hpr, hO₀, hW₀, heW₀, hγ, heO, hγe, hdγ, hvalγ, huniq⟩ :=
    exists_section hA₀ he₀
  let O₁ : Set T := O₀ ∩ ⋂ p : Fin r, {v | (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 < γ v p}
  have hO₁ : O₁ ⊆ O₀ := inter_subset_left
  have hO₁o : IsOpen O₁ := by
    refine isOpen_iff_mem_nhds.2 fun v hv ↦ inter_mem (hO₀.mem_nhds hv.1)
      (iInter_mem.2 fun p ↦ ?_)
    by_cases hp : (p : ℕ) < (i : ℕ) - (j : ℕ)
    · filter_upwards [continuousAt_const.eventually_lt ((continuous_apply p).continuousAt.comp
        ((hγ.continuousOn).continuousAt (hO₀.mem_nhds hv.1))) (mem_iInter.1 hv.2 p hp)] with w hw _
      exact hw
    · exact Eventually.of_forall fun w h ↦ absurd h hp
  have hγLV : ∀ v ∈ O₁, (x₀, (extendZero r (γ v), (0 : ℕ → ℝ))) ∈ X.linkVectors i j :=
    fun v hv ↦ (mem_linkVectors_zero_iff (hX i)).2 ⟨(hvalγ v hv.1).1, fun p hp ↦ by
      by_cases hpr : p < r
      · simpa [extendZero, hpr] using (mem_iInter.1 hv.2 ⟨p, hpr⟩ hp).le
      · simp [extendZero, hpr]⟩
  have heO₁ : pr e₀ ∈ O₁ := ⟨heO, mem_iInter.2 fun p hp ↦ by
    rw [hγe]
    simpa [extendZero] using he₀pos p hp⟩
  let D' : Set P := D ∩ u ⁻¹' U
  have hD' : IsOpen D' := hu.isOpen_inter_preimage hD hU
  let O : Set (T × P) := O₁ ×ˢ D'
  have hOo : IsOpen O := hO₁o.prod hD'
  let Ψ : (Fin r → ℝ) × P → (Fin r → ℝ) := fun q ↦ ψ (u q.2) q.1
  have hΨ : IsSmoothAlongFibres Ψ (univ ×ˢ D') := by
    refine ⟨fun q hq ↦ (hψs.1 _ hq.2.2).contDiffAt, fun m ↦ ?_⟩
    refine (hψs.2 m).comp (f := fun q : (Fin r → ℝ) × P ↦ (u q.2, q.1)) ?_ fun q hq ↦
      ⟨hq.2.2, mem_univ _⟩
    exact (hu.comp continuousOn_snd fun q hq ↦ hq.2.1).prodMk continuousOn_fst
  let G : T × P → (Fin N → ℝ) := fun q ↦ padTo r N (ψ (u q.2) (γ q.1))
  have hGs : IsSmoothAlongFibres G O := by
    refine (hΨ.comp (f := fun q : T × P ↦ γ q.1) ⟨fun q hq ↦ ?_, fun m ↦ ?_⟩ hOo
      (isOpen_univ.prod hD') fun q hq ↦ ⟨mem_univ _, hq.2⟩).comp_left (padTo r N)
    · exact (hγ.contDiffAt (hO₀.mem_nhds (hO₁ hq.1)))
    · refine ((hγ.continuousOn_iteratedFDerivWithin (m := m) (mod_cast le_top)
        hO₀.uniqueDiffOn).congr
        fun v hv ↦ (iteratedFDerivWithin_of_isOpen m hO₀ hv).symm).comp continuousOn_fst
        fun q hq ↦ hO₁ hq.1
  have hq₁ : G (pr e₀, s) = e := by
    show padTo r N (ψ (u s) (γ (pr e₀))) = e
    rw [hγe]
    refine extendZero_injective N ?_
    rw [extendZero_padTo fun p hp ↦ by rw [← he₁]; exact dif_neg hp.not_gt, ← he₁]
  have hext : ∀ v ∈ O₁, ∀ t ∈ D', (u t, (extendZero N (G (v, t)), (0 : ℕ → ℝ))) ∈
      X.linkVectors i j ∧ extendZero N (G (v, t)) = extendZero r (ψ (u t) (γ v)) := by
    intro v hv t ht
    obtain ⟨h1, -⟩ := hval (u t) ht.2 _ (hγLV v hv)
    have h2 : extendZero N (G (v, t)) = extendZero r (ψ (u t) (γ v)) :=
      extendZero_padTo fun p hp ↦ (hN t ht.1 _ h1 p hp).1
    exact ⟨h2 ▸ h1, h2⟩
  have hdim' : finrank ℝ T = (i : ℕ) - (j : ℕ) := hdim
  refine (exists_chart_of_parametrisation
    (S := {q : (Fin N → ℝ) × P | q.2 ∈ D ∧ q.1 ∈ fibreDouble X i j N (u q.2)}) hOo hGs
    (x₀ := (pr e₀, s)) ⟨heO₁, hs, hsU⟩ ?_ ?_ ?_).imp fun Φ ↦ Exists.imp fun L hΦ ↦
      ⟨hq₁ ▸ hΦ.1, hΦ.2.1.trans hdim', hΦ.2.2⟩
  · -- the derivative is injective on the tangent space
    have hd : HasFDerivAt (fun v ↦ G (v, s))
        ((padTo r N).comp ((fderiv ℝ (ψ (u s)) e₀).comp T.subtypeL)) (pr e₀) := by
      have h1 : HasFDerivAt (ψ (u s)) (fderiv ℝ (ψ (u s)) e₀) (γ (pr e₀)) := by
        rw [hγe]
        exact ((hψs.1 _ hsU).differentiable (by simp) e₀).hasFDerivAt
      exact (padTo r N).hasFDerivAt.comp (pr e₀) (h1.comp (pr e₀) hdγ)
    show Function.Injective (fderiv ℝ (fun v ↦ G (v, s)) (pr e₀))
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hv₀ := (hT₀ e₀ he₀ (fun p hp ↦ by simpa [extendZero] using (he₀pos p hp).le) v).1 v.2
    obtain ⟨hv1, hv2⟩ := (hgh (u s) hsU).1 _ hv₀
    obtain ⟨a', v', hq', hhq⟩ := hψ (u s) hsU _ hv₀
    obtain ⟨k1, k2⟩ := Prod.mk.inj hq'
    obtain rfl := extendZero_injective r k1
    obtain rfl := extendZero_injective r k2
    rw [hhq] at hv1 hv2
    have hz : fderiv ℝ (ψ (u s)) e₀ v = 0 := by
      refine extendZero_injective r ?_
      rw [← extendZero_padTo fun p hp ↦ (hN s hs _ hv1 p hp).2,
        show padTo r N (fderiv ℝ (ψ (u s)) e₀ v) = 0 from hv, extendZero_zero_vector,
        extendZero_zero_vector]
    rw [hz, extendZero_zero_vector] at hv2
    obtain ⟨-, hzero⟩ := hval (u s) hsU _ hmem₀
    exact Subtype.ext (extendZero_injective r ((congrArg Prod.snd (hv2.symm.trans hzero)).trans
      (extendZero_zero_vector r).symm))
  · rintro ⟨v, t⟩ ⟨hv, ht⟩
    exact ⟨ht.1, ((mem_linkVectors_zero_iff (hX i)).1 (hext v hv t ht).1).1⟩
  · intro O' hO'
    rw [hq₁]
    let Ev : (Fin N → ℝ) × P → (Fin r → ℝ) := fun q ↦
      firstCoords r (g (u q.2, (extendZero N q.1, (0 : ℕ → ℝ)))).1
    let Q : Set ((Fin N → ℝ) × P) :=
      {q | q.2 ∈ D' ∧ ∀ p : Fin N, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 < q.1 p}
    have hQ : Q ∈ 𝓝 (e, s) := by
      refine inter_mem (continuousAt_snd.preimage_mem_nhds (hD'.mem_nhds ⟨hs, hsU⟩))
        (eventually_all.2 fun p ↦ ?_ : ∀ᶠ q : (Fin N → ℝ) × P in 𝓝 (e, s), ∀ p : Fin N,
          (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 < q.1 p)
      by_cases hp : (p : ℕ) < (i : ℕ) - (j : ℕ)
      · filter_upwards [continuousAt_const.eventually_lt
          (((continuous_apply p).comp continuous_fst).continuousAt) (hpos p hp)] with q hq _
        exact hq
      · exact Eventually.of_forall fun q h ↦ absurd h hp
    let Sq : Set ((Fin N → ℝ) × P) := {q | q.1 ∈ fibreDouble X i j N (u q.2)}
    have hEv : Tendsto Ev (𝓝[Q ∩ Sq] (e, s)) (𝓝 e₀) := by
      refine ((firstCoords r).continuous.tendsto _).comp ((continuous_fst.tendsto _).comp ?_)
      refine (hg _ ⟨hcq, hsU⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · refine Tendsto.prodMk_nhds ?_ ?_
        · exact ((hu.continuousAt (hD.mem_nhds hs)).comp continuousAt_snd).tendsto.mono_left
            nhdsWithin_le_nhds
        · exact ((((continuous_extendZero N).comp continuous_fst).prodMk
            continuous_const).tendsto (e, s)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact ⟨hLV q hq.1.1.1 hq.2 hq.1.2, hq.1.1.2⟩
    have hkey : ∀ᶠ q in 𝓝[Q ∩ Sq] (e, s),
        Ev q ∈ W₀ ∧ (pr (Ev q), q.2) ∈ O' := by
      refine (hEv.eventually (hW₀.mem_nhds heW₀)).and ?_
      exact ((pr.continuous.tendsto _).comp hEv).prodMk_nhds
        (continuous_snd.continuousWithinAt.tendsto) hO'
    rw [nhdsWithin, eventually_inf_principal] at hkey
    filter_upwards [hkey, hQ] with q hq hqQ hqS
    obtain ⟨hqW, hqO⟩ := hq ⟨hqQ, hqS.2⟩
    obtain ⟨hb1, hb2⟩ := hback (u q.2) hqQ.1.2 _ (hLV q hqQ.1.1 hqS.2 hqQ.2)
    obtain ⟨-, hγq⟩ := huniq _ hqW ((mem_linkVectors_zero_iff (hX i)).1 hb1).1
    refine ⟨pr (Ev q), hqO, ?_⟩
    show padTo r N (ψ (u q.2) (γ (pr (Ev q)))) = q.1
    rw [hγq]
    refine extendZero_injective N ?_
    rw [extendZero_padTo fun p hp ↦ ?_]
    · exact hb2.symm
    · rw [← hb2]
      exact dif_neg hp.not_gt

end Trivial

end CobordismSingularities.StrataSmoothing
