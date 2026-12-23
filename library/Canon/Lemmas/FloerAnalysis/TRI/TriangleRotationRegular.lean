/-
Regularity of a triangle and of the triangle rotated.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationTransition

/-!
# Regularity under rotation

A chart family along a triangle, read in the turned coordinate and changed to a chart family along
the rotated triangle, gives a field of invertible maps that is bounded with its inverse along the
section.  So the turn of sections followed by this field conjugates the two linearisations: the
rotated triangle is regular when the triangle is, and the kernels are isomorphic.

## Main results

* `FloerAnalysis.GLUA.IsChartFamily.comp_base`: a chart family in another coordinate of the plane.
* `FloerAnalysis.Punctured.exists_graphEquiv`: multiplication by an invertible field.
* `FloerAnalysis.isRegularZero_rotateTriangle`: regularity and kernels under rotation.
* `FloerAnalysis.bijective_fderiv_rotateTriangle`, `FloerAnalysis.surjective_fderiv_rotateTriangle`:
  bijectivity, and surjectivity with the parameter.
* `FloerAnalysis.isRegularTriangle_rotateTriangle`: a rotated regular triangle is regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}

/-- A chart family read in another coordinate of the plane is a chart family. -/
theorem GLUA.IsChartFamily.comp_base (h : GLUA.IsChartFamily Φ Ψ V W) {O : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → ℝ × ℝ} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) :
    GLUA.IsChartFamily (fun q => Φ (g q.1, q.2)) (fun q => Ψ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V)
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × X => (g q.1, q.2)) ⁻¹' W) := by
  have hs : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2))
      (Prod.fst ⁻¹' O) := (hg.comp contDiff_fst.contDiffOn fun _ hq => hq).prodMk
    contDiff_snd.contDiffOn
  have hVo := hs.continuousOn.isOpen_inter_preimage (hO.preimage continuous_fst) h.isOpen_source
  refine ⟨hVo, ((hg.continuousOn.comp continuous_fst.continuousOn fun _ hq => hq).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage (hO.preimage continuous_fst)
      h.isOpen_target,
    h.contMDiffOn.comp (hs.mono inter_subset_left).contMDiffOn fun _ hq => hq.2,
    fun q hq => ?_, h.contMDiffOn_inverse.comp
      ((((contMDiffOn_iff_contDiffOn.2 hg).comp contMDiffOn_fst fun _ hq => hq).prodMk
        contMDiffOn_snd).mono inter_subset_left) fun _ hq => hq.2,
    fun q hq => ⟨⟨hq.1, (h.left_inv _ hq.2).1⟩, (h.left_inv _ hq.2).2⟩,
    fun q hq => ⟨⟨hq.1, (h.right_inv _ hq.2).1⟩, (h.right_inv _ hq.2).2⟩⟩
  set ι := fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)
  have hgd : HasFDerivAt g (fderiv ℝ g q.1) q.1 :=
    ((hg.contDiffAt (hO.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt ι (((fderiv ℝ g q.1).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod
      (snd ℝ (ℝ × ℝ) (Fin d → ℂ))) q := (hgd.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq.2)).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  have e : GLUB.fibreDeriv (fun q => Φ (g q.1, q.2)) q = GLUB.fibreDeriv Φ (ι q) :=
    ContinuousLinearMap.ext fun (w : Fin d → ℂ) => by
      refine (ContinuousLinearMap.ext_iff.1 hc ((0 : ℝ × ℝ), w)).trans ?_
      exact congrArg (GLUB.flatDeriv (E := Fin d → ℂ) Φ (ι q))
        (show ((fderiv ℝ g q.1).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod
          (snd ℝ (ℝ × ℝ) (Fin d → ℂ)) (0, w) = ((0 : ℝ × ℝ), w) by simp)
  rw [e]
  exact h.isInvertible _ hq.2

/-- An invertible map that sends real vectors to real vectors does so backwards. -/
theorem inverse_mem_realVectors {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : T.IsInvertible)
    (hr : ∀ w ∈ realVectors d, T w ∈ realVectors d) {w : Fin d → ℂ} (hw : w ∈ realVectors d) :
    T.inverse w ∈ realVectors d := by
  set f : CR.realSubspace d →ₗ[ℝ] CR.realSubspace d :=
    (T : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)).restrict fun v hv => hr v hv
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := f)
    (fun a b e => Subtype.ext (hT.bijective.1 (congrArg Subtype.val e))) ⟨w, hw⟩
  obtain rfl : T v = w := congrArg Subtype.val hv
  rw [hT.inverse_apply_self]
  exact v.2

namespace Punctured

variable {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : PuncturedSections d hC p}

/-- Multiplication by an invertible field that is bounded with its inverse, as in
`exists_graphMap`, is an equivalence of sections. -/
theorem exists_graphEquiv (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {F : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hinv : ∀ q ∈ O, (F q).IsInvertible)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hmem : ∀ x ∈ puncturedStrip C, (x, rep ξ x) ∈ O)
    (hb : ∃ B : ℝ, ∀ x ∈ interior strip, ‖F (x, rep ξ x)‖ ≤ B ∧
      ‖(fderiv ℝ F (x, rep ξ x)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
      scale C x * ‖(fderiv ℝ F (x, rep ξ x)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (hb' : ∃ B : ℝ, ∀ x ∈ interior strip, ‖(F (x, rep ξ x)).inverse‖ ≤ B ∧
      ‖(fderiv ℝ (fun q => (F q).inverse) (x, rep ξ x)).comp
        (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
      scale C x * ‖(fderiv ℝ (fun q => (F q).inverse) (x, rep ξ x)).comp
        (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (hreal : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ realVectors d,
      F (x, rep ξ x) w ∈ realVectors d) :
    ∃ G : PuncturedSections d hC p ≃ₗ[ℝ] PuncturedSections d hC p,
      ∀ δ, ∀ᵐ x ∂puncturedMeasure C,
        (G δ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
          fieldJet (F (x, rep ξ x)) (scale C x • fderiv ℝ (fun y => F (y, rep ξ y)) x)
            ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  set S := fun q => (F q).inverse
  have hS : ContDiffOn ℝ ∞ S O := fun q hq =>
    ((hinv q hq).contDiffAt_map_inverse.comp q
      (hF.contDiffAt (hO.mem_nhds hq))).contDiffWithinAt
  obtain ⟨G, hG, hGe⟩ := exists_graphMap hp hp' hO hF hsm hmem hb hreal
    fun x hx => (hinv _ (hmem x (interior_strip_subset hx))).bijective.1
  obtain ⟨G', -, hG'e⟩ := exists_graphMap hp hp' (F := S) hO hS hsm hmem hb'
    (fun x hx he w hw => inverse_mem_realVectors (hinv _ (hmem x hx)) (hreal x hx he) hw)
    fun x hx a b e => by
      have hi := hinv _ (hmem x (interior_strip_subset hx))
      simpa [S, hi.self_apply_inverse] using congrArg (F (x, rep ξ x)) e
  refine ⟨LinearEquiv.ofBijective G ⟨hG, fun δ => ⟨G' δ, Subtype.ext (Lp.ext ?_)⟩⟩,
    fun δ => hGe δ⟩
  filter_upwards [hGe (G' δ), hG'e δ, ae_mem_interior C] with x h₁ h₂ hx
  rw [h₁, h₂]
  have hd : ∀ {f : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ f O → HasFDerivAt (fun y => f (y, rep ξ y))
        (fderiv ℝ (fun y => f (y, rep ξ y)) x) x := fun hf =>
    (((hf.comp (contDiffOn_id.prodMk hsm) fun y hy => hmem y (interior_strip_subset hy)
      ).contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hone : (fun y => (F (y, rep ξ y)).comp (S (y, rep ξ y))) =ᶠ[𝓝 x]
      fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
    mem_of_superset (isOpen_interior.mem_nhds hx) fun y hy => ContinuousLinearMap.ext fun v =>
      (hinv _ (hmem y (interior_strip_subset hy))).self_apply_inverse v
  have hz := (((hd hF).clm_comp (hd hS)).congr_of_eventuallyEq hone.symm).unique
    (hasFDerivAt_const (ContinuousLinearMap.id ℝ (Fin d → ℂ)) x)
  have hinv' := (hinv _ (hmem x (interior_strip_subset hx))).self_apply_inverse
  set j := (δ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have key : ∀ e, F (x, rep ξ x) (fderiv ℝ (fun y => S (y, rep ξ y)) x e j.1) +
      fderiv ℝ (fun y => F (y, rep ξ y)) x e (S (x, rep ξ x) j.1) = 0 := fun e => by
    simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L e j.1) hz
  simp only [fieldJet, smul_apply, map_add, map_smul, add_assoc, ← smul_add, key, smul_zero,
    add_zero, S, hinv']

end Punctured

/-- At a zero the derivatives of two expressions are related as the expressions are. -/
theorem fderiv_apply_fderiv_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e e' : E → F} {A : E → E} {L : E → F →L[ℝ] F}
    {z : E} (hev : e' ∘ A =ᶠ[𝓝 z] fun z => L z (e z)) (he : DifferentiableAt ℝ e z)
    (he' : DifferentiableAt ℝ e' (A z)) (hA : DifferentiableAt ℝ A z)
    (hL : DifferentiableAt ℝ L z) (h0 : e z = 0) (δ : E) :
    fderiv ℝ e' (A z) (fderiv ℝ A z δ) = L z (fderiv ℝ e z δ) := by
  have h := (he'.hasFDerivAt.comp z hA.hasFDerivAt).unique
    ((hL.hasFDerivAt.clm_apply he.hasFDerivAt).congr_of_eventuallyEq hev)
  simpa [h0] using congrArg (fun T : E →L[ℝ] F => T δ) h

variable {Tα Tβ Tγ : Set X} {x y v : X} {ρ ρ' R R' : ℝ}

/-- Over the punctured strip a family along a triangle and one along the rotated triangle give a
bounded change, with bounded inverse, from the family read in an extension `g` of the turn. -/
theorem isBoundedChange_turn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} (hOo : IsOpen O) (hsub : triangleStrip ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) (hgc : EqOn g cornerCoord triangleStrip)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    {u : C(closedBall (0 : ℂ) 1, X)}
    {ξ ξ' : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u)) :
    Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
        (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
        (Punctured.turnSections ξ) ξ' ∧
      (∀ q ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
          (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W',
        (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).IsInvertible) ∧
      ∃ B : ℝ, ∀ x ∈ interior strip,
        let F := fun q =>
          (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).inverse
        let q := (x, Punctured.rep (Punctured.turnSections ξ) x)
        ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale {0} x * ‖(fderiv ℝ F q).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  set Φt := fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)
  set Vt := Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V
  set τ := GLUA.transition Φt Ψ'
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨r', hr', hle'⟩ := hξ'.1
  obtain ⟨hD, hTT, hTF⟩ := contDiffOn_turnField h h'
  have hdom : ∀ q ∈ GLUA.transitionDomain Φt Vt W',
      (((q.1, g q.1), q.2) ∈ turnDomain Φ V W' ∧
        Punctured.fibreField τ q = turnField Φ Ψ' ((q.1, g q.1), q.2)) := by
    intro q hq
    have hm : ((q.1, g q.1), q.2) ∈ turnDomain Φ V W' := ⟨hq.1.2, hq.2⟩
    have hgd : HasFDerivAt g (fderiv ℝ g q.1) q.1 :=
      ((hg.contDiffAt (hOo.mem_nhds hq.1.1)).differentiableAt (by simp)).hasFDerivAt
    have hι : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2))
        (((fst ℝ (ℝ × ℝ) (Fin d → ℂ)).prod
          ((fderiv ℝ g q.1).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ)))).prod
            (snd ℝ (ℝ × ℝ) (Fin d → ℂ))) q :=
      (hasFDerivAt_fst.prodMk (hgd.comp q hasFDerivAt_fst)).prodMk hasFDerivAt_snd
    have hd : HasFDerivAt τ _ q :=
      ((hTT.contDiffAt (hD.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2))
        (g := turnTransition Φ Ψ') q hι
    refine ⟨hm, ContinuousLinearMap.ext fun w => ?_⟩
    simp [Punctured.fibreField, turnField, hd.fderiv, Prod.mk_zero_zero]
  have hrep : ∀ p ∈ triangleStrip,
      Punctured.rep (Punctured.turnSections ξ) p = Punctured.rep ξ (cornerCoord p) :=
    fun p hp => Punctured.rep_turnSections ξ (puncturedStrip_zero.symm ▸ hp)
  have hturn : ∀ p ∈ triangleStrip,
      ((p, cornerCoord p), Punctured.rep ξ (cornerCoord p)) ∈ turnDomain Φ V W' ∧
        turnTransition Φ Ψ' ((p, cornerCoord p), Punctured.rep ξ (cornerCoord p)) =
          Punctured.rep ξ' p := fun p hp => by
    have hc := cornerCoord_mem_triangleStrip hp
    refine turnTransition_eq_of_eq h'
      (h.subset_source ⟨hc, mem_ball_zero_iff.2 ((hle _ hc).trans_lt hr)⟩)
      (h'.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle' _ hp).trans_lt hr')⟩) ?_
    rw [← hξ'.2 p hp, stripForm_rotateTriangle u hp, hξ.2 _ hc]
  have hmem : ∀ p ∈ triangleStrip,
      (p, Punctured.rep (Punctured.turnSections ξ) p) ∈ GLUA.transitionDomain Φt Vt W' :=
    fun p hp => by
      obtain ⟨⟨h₁, h₂⟩, -⟩ := hturn p hp
      rw [hrep p hp]
      exact ⟨⟨hsub hp, show (g p, _) ∈ V from (hgc hp).symm ▸ h₁⟩,
        show (p, Φ (g p, _)) ∈ W' from (hgc hp).symm ▸ h₂⟩
  have hend : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ triangleStrip,
      (T ≤ |q.2| ∨ (cornerCoord q).2 ≤ -T) → ‖Punctured.rep ξ q‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := Punctured.exists_norm_rep_le_of_end hp hp' ξ hε
    refine ⟨T, fun q hq hh => hT q (puncturedStrip_zero ▸ hq) (hh.imp id fun hd =>
      ⟨0, Finset.mem_singleton_self 0, ?_⟩)⟩
    rw [← Punctured.exp_height_cornerMap (c := 0) (equivRealProd_symm_mem hq).2,
      Real.exp_le_exp]
    show 2 * Real.pi * (cornerCoord q).2 ≤ _
    nlinarith [Real.pi_pos]
  have hint : interior strip ⊆ triangleStrip :=
    puncturedStrip_zero ▸ Punctured.interior_strip_subset
  -- the bounds along the section are those of the turned fields
  have hbound : ∀ φ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ (fun q => φ (turnField Φ Ψ' q)) (turnDomain Φ V W') →
      ∃ B : ℝ, ∀ x ∈ interior strip,
        let F := fun q => φ (Punctured.fibreField τ q)
        let q := (x, Punctured.rep (Punctured.turnSections ξ) x)
        ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale {0} x * ‖(fderiv ℝ F q).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
    intro φ hφ
    obtain ⟨B, hB⟩ := exists_bound_turnField h h' φ hφ (ξ := Punctured.rep ξ)
      (puncturedStrip_zero ▸ Punctured.continuousOn_rep ξ) (fun p hp => (hturn p hp).1) hend
    refine ⟨B, fun p hp => ?_⟩
    have hev : (fun q => φ (Punctured.fibreField τ q)) =ᶠ[𝓝 (p, Punctured.rep
        (Punctured.turnSections ξ) p)]
        fun q => φ (turnField Φ Ψ' ((q.1, cornerCoord q.1), q.2)) := by
      filter_upwards [(GLUA.isOpen_transitionDomain
        (GLUA.IsChartFamily.comp_base h.isChartFamily hOo hg) h'.isChartFamily).mem_nhds
          (hmem p (hint hp)),
        continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp)]
        with q hq hq'
      rw [(hdom q hq).2, hgc (hint hq')]
    obtain ⟨b₀, b₁, b₂⟩ := hB p hp
    rw [← hrep p (hint hp)] at b₀ b₁ b₂
    simp only
    rw [hev.fderiv_eq]
    exact ⟨(congrArg norm hev.eq_of_nhds).trans_le b₀, b₁, b₂⟩
  refine ⟨⟨fun p hp => hmem p (puncturedStrip_zero ▸ hp), fun p hp => ?_,
      hbound id hTF, ?_⟩,
    fun q hq => (hdom q hq).2 ▸ isInvertible_turnField h h' (hdom q hq).1,
    hbound ContinuousLinearMap.inverse fun q hq =>
      ((isInvertible_turnField h h' hq).contDiffAt_map_inverse.comp q
        (hTF.contDiffAt (hD.mem_nhds hq))).contDiffWithinAt⟩
  · have hp : p ∈ triangleStrip := puncturedStrip_zero ▸ hp
    rw [← (hturn p hp).2, hrep p hp]
    show Ψ' (p, Φ (g p, _)) = Ψ' (p, Φ (cornerCoord p, _))
    rw [hgc hp]
  intro p hp he w hw
  have hp' : p ∈ triangleStrip := puncturedStrip_zero ▸ hp
  show Punctured.fibreField τ (p, _) w ∈ _
  rw [(hdom _ (hmem p hp')).2, hrep p hp', hgc hp']
  exact turnField_real h h' hp' he
    (mem_ball_zero_iff.2 ((hle _ (cornerCoord_mem_triangleStrip hp')).trans_lt hr))
    (hrep p hp' ▸ Punctured.rep_mem_edge _ he) (hturn p hp').1
    (by rw [(hturn p hp').2]; exact mem_ball_zero_iff.2 ((hle' _ hp').trans_lt hr')) hw

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {R₁ R₁' : ℝ} {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The stored expression of the rotated family on a turned and changed jet is, through the
derivative of the change and the factor of the turn, that of the family at the turned point. -/
theorem jetExpr_turn_change {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} (hOo : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hgc : EqOn g cornerCoord triangleStrip)
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J c z q (J c z q w) = -w) {p : ℝ × ℝ}
    (hp : p ∈ interior strip) {z : TR.Jet d}
    (hV : (cornerCoord p, z.1) ∈ V)
    (hsq : ∀ w, triangleLead Φ J (cornerCoord p) (c, z.1)
      (triangleLead Φ J (cornerCoord p) (c, z.1) w) = -w)
    (hm : (p, z.1) ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W') :
    TR.jetExpr (triangleLead Φ' fun q => rotateFamily (J q))
        (Punctured.scaledZero {0} (triangleZero Φ' fun q => rotateFamily (J q))) p
        (c, Punctured.scaleJet (Punctured.scale {0} p)
          (GLUA.transitionJet (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') p
            (Punctured.scaleJet (Punctured.scale {0} p)⁻¹
              (jetPull 1 0 (Punctured.turnFactor p) z)))) =
      ((Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') (p, z.1)).comp
        (Punctured.cornerFactor (triangleLead Φ J (cornerCoord p) (c, z.1))
          (Punctured.turnFactor p)))
        (TR.jetExpr (triangleLead Φ J) (Punctured.scaledZero {0} (triangleZero Φ J))
          (cornerCoord p) (c, z)) := by
  set Φt := fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2) with hΦt
  set τ := GLUA.transition Φt Ψ'
  set σ := Punctured.scale {0} p
  set z' := Punctured.scaleJet σ⁻¹ (jetPull 1 0 (Punctured.turnFactor p) z) with hz'
  have hz1 : z'.1 = z.1 := by simp [hz', Punctured.scaleJet_apply]
  have hpp := Punctured.interior_strip_subset (C := {0}) hp
  have hpT : p ∈ triangleStrip := puncturedStrip_zero ▸ hpp
  rw [Punctured.jetExpr_scaleJet, Punctured.jetExpr_change
    (hf.comp_base hOo hg) hf' (C := {0})
    (a := triangleLead Φt fun q => rotateFamily (J q))
    (b := triangleZero Φt fun q => rotateFamily (J q))
    (K := fun q _ => rotateFamily (J c) (trianglePoint q)) (c := c)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) hpp (z := z') (hz1.symm ▸ hm),
    ← map_smul, hz1, Prod.smul_mk, smul_zero, ← Punctured.jetExpr_scaleJet,
    Punctured.scaleJet_inv (Punctured.scale_spec {0} p).1.ne']
  refine congrArg (fun w => fderiv ℝ τ (p, z.1) ((0 : ℝ × ℝ), w)) ?_
  have hev : Φt =ᶠ[𝓝 (p, z.1)] turnChart Φ := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp)]
      with q hq
    show Φ _ = Φ _
    rw [hgc (puncturedStrip_zero ▸ Punctured.interior_strip_subset (C := {0}) hq)]
  have hΦd := (hf.contMDiffOn.contMDiffAt (hf.isOpen_source.mem_nhds hV)).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hball : trianglePoint (cornerCoord p) ∈ ball (0 : ℂ) 1 :=
    have h := mem_interior_strip_iff.1 (Punctured.turn_mem_interior hp)
    mem_ball_zero_iff.2 (norm_stripMap_lt (by simpa [cornerCoord] using h.1)
      (by simpa [cornerCoord] using h.2))
  have ha : triangleLead Φt (fun q => rotateFamily (J q)) p (c, z.1) =
      triangleLead Φ J (cornerCoord p) (c, z.1) := by
    rw [← triangleLead_turnChart hp hpT hΦd]
    simp only [triangleLead, GLUB.chartA, GLUB.fibreDeriv, GLUB.flatDeriv, hev.mfderiv_eq,
      hev.eq_of_nhds]
  have hb : Punctured.scaledZero {0} (triangleZero Φt fun q => rotateFamily (J q)) p (c, z.1) =
      Punctured.cornerFactor (triangleLead Φ J (cornerCoord p) (c, z.1))
        (Punctured.turnFactor p)
        (Punctured.scaledZero {0} (triangleZero Φ J) (cornerCoord p) (c, z.1)) := by
    rw [← scaledZero_turnChart hp hpT hΦd (hf.isInvertible _ hV) (hJ _ hball)]
    simp only [Punctured.scaledZero, triangleZero, GLUB.chartB, GLUB.fibreDeriv, GLUB.baseDeriv,
      GLUB.flatDeriv, hev.mfderiv_eq, hev.eq_of_nhds]
  simp only [TR.jetExpr, jetPull_apply, one_mul, one_smul, zero_apply, zero_smul,
    add_zero, ha, hb]
  exact Punctured.quasilinear_turn hsq _ _ _ _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ ξ' : Punctured.PuncturedSections d isSpaced_zero p}

/-- Almost everywhere the stored jet of the section of the rotated triangle is the turned and
changed one of that of the triangle, and near this jet the stored expressions are related as the
turn and the change say. -/
theorem rotateTriangle_jet_ae (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ}
    (hOo : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (hgc : EqOn g cornerCoord triangleStrip)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ (triangleLead Φ J) (triangleZero Φ J))
    (hc : c ∈ U) (hJ : ∀ c ∈ U, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J c z q (J c z q w) = -w)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hT : Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
      (Punctured.turnSections ξ) ξ')
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep (Punctured.turnSections ξ)) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip))
    (hzero : Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (c, ξ) = 0) :
    ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
      let j := (ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) (cornerCoord q)
      let τ := GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ'
      let A := fun z => Punctured.scaleJet (Punctured.scale {0} q) (GLUA.transitionJet τ q
        (Punctured.scaleJet (Punctured.scale {0} q)⁻¹
          (jetPull 1 0 (Punctured.turnFactor q) z)))
      q ∈ interior strip ∧ j.1 = Punctured.rep ξ (cornerCoord q) ∧
        Punctured.rep (Punctured.turnSections ξ) q = j.1 ∧
        (ξ' : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q = A j ∧
        Punctured.scaleJet (Punctured.scale {0} q)⁻¹ (jetPull 1 0 (Punctured.turnFactor q) j) =
          (Punctured.rep (Punctured.turnSections ξ) q,
            fderiv ℝ (Punctured.rep (Punctured.turnSections ξ)) q (1, 0),
            fderiv ℝ (Punctured.rep (Punctured.turnSections ξ)) q (0, 1)) ∧
        TR.jetExpr (triangleLead Φ J) (Punctured.scaledZero {0} (triangleZero Φ J))
          (cornerCoord q) (c, j) = 0 ∧
        ∀ᶠ w in 𝓝 (c, j), TR.jetExpr (triangleLead Φ' fun q => rotateFamily (J q))
            (Punctured.scaledZero {0} (triangleZero Φ' fun q => rotateFamily (J q))) q
            (w.1, A w.2) =
          ((Punctured.fibreField τ (q, w.2.1)).comp
            (Punctured.cornerFactor (triangleLead Φ J (cornerCoord q) (w.1, w.2.1))
              (Punctured.turnFactor q)))
            (TR.jetExpr (triangleLead Φ J) (Punctured.scaledZero {0} (triangleZero Φ J))
              (cornerCoord q) w) := by
  set μ := puncturedMeasure ({0} : Finset ℝ)
  have hint : interior strip ⊆ Punctured.puncturedStrip ({0} : Finset ℝ) :=
    Punctured.interior_strip_subset
  have hball : ∀ q, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    let ⟨_, hr, hle⟩ := hξ
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hO' := GLUA.isOpen_transitionDomain (h.isChartFamily.comp_base hOo hg) hf'
  have h0 : ∀ᵐ q ∂μ, TR.jetExpr (triangleLead Φ J)
      (Punctured.scaledZero {0} (triangleZero Φ J)) q (c, (ξ : Lp (TR.Jet d) p μ) q) = 0 := by
    have hs := Punctured.puncturedMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, hξ⟩
    rw [hzero] at hs
    filter_upwards [hs, Lp.coeFn_zero (Fin d → ℂ) p μ] with q h₁ h₂ using h₁.symm.trans h₂
  filter_upwards [Punctured.ae_mem_interior {0},
    Punctured.ae_turn (Punctured.rep_ae_eq ξ),
    hT.jet_ae_eq (h.isChartFamily.comp_base hOo hg) hf' hsm hsm',
    Punctured.coeFn_turn (ξ : Lp (TR.Jet d) p μ), Punctured.ae_turn h0]
    with q hq hrep hjet hturn h0
  obtain ⟨-, e, e'⟩ := hjet
  set j := (ξ : Lp (TR.Jet d) p μ) (cornerCoord q)
  have hrt : Punctured.rep (Punctured.turnSections ξ) q = j.1 :=
    (Punctured.rep_turnSections ξ (hint hq)).trans hrep.symm
  have hj : Punctured.scaleJet (Punctured.scale {0} q)⁻¹
        (jetPull 1 0 (Punctured.turnFactor q) j) =
      (Punctured.rep (Punctured.turnSections ξ) q,
        fderiv ℝ (Punctured.rep (Punctured.turnSections ξ)) q (1, 0),
        fderiv ℝ (Punctured.rep (Punctured.turnSections ξ)) q (0, 1)) := by
    rw [show jetPull 1 0 (Punctured.turnFactor q) j = _ from hturn.symm.trans e]
    simp [Punctured.scaleJet_apply, smul_smul, (Punctured.scale_spec {0} q).1.ne']
  refine ⟨hq, hrep, hrt, ?_, hj, h0, ?_⟩
  · show _ = Punctured.scaleJet _ _
    rw [hj]
    exact e'
  have hcc := Punctured.turn_mem_interior hq
  have hjb : j.1 ∈ ball (0 : Fin d → ℂ) ρ := hrep ▸ hball _
  have hm := hrt ▸ hT.mem q (hint hq)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := (c, j))
      (hab.isOpen.mem_nhds hc),
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (x := (c, j))
      (isOpen_ball.mem_nhds hjb),
    (Continuous.prodMk continuous_const
      (continuous_fst.comp continuous_snd)).continuousAt.preimage_mem_nhds (x := (c, j))
      (hO'.mem_nhds hm)] with w hw hz hzm
  exact jetExpr_turn_change hOo hg hgc h.isChartFamily hf' (hJ w.1 hw) hq
    (h.subset_source ⟨puncturedStrip_zero ▸ hint hcc, hz⟩)
    (hab.sq_lead _ (hint hcc) _ ⟨hw, hz⟩) hzm

omit [FiniteDimensional ℝ P] in
/-- At a point, for a section `f` through the turned value of a jet `j` of a zero, the derivative of
the stored expression on a turned and changed jet is the change of the derivative at the turned
point. -/
theorem Punctured.fderiv_turnChange {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
    {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {O' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    (hO' : IsOpen O') (hτ : ContDiffOn ℝ ∞ τ O')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ a b)
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' a' b') (hc : c ∈ U) {q : ℝ × ℝ}
    (hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ))
    (hcc : cornerCoord q ∈ Punctured.puncturedStrip ({0} : Finset ℝ))
    {f : ℝ × ℝ → Fin d → ℂ} (hf : DifferentiableAt ℝ f q) (hm : (q, f q) ∈ O') {j : TR.Jet d}
    (hj₁ : j.1 = f q) (hjb : f q ∈ ball (0 : Fin d → ℂ) ρ)
    (hρ' : τ (q, f q) ∈ ball (0 : Fin d → ℂ) ρ')
    (hj : Punctured.scaleJet (Punctured.scale {0} q)⁻¹ (jetPull 1 0 (Punctured.turnFactor q) j) =
      (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)))
    (h0 : TR.jetExpr a (Punctured.scaledZero {0} b) (cornerCoord q) (c, j) = 0)
    (hev : ∀ᶠ w in 𝓝 (c, j), TR.jetExpr a' (Punctured.scaledZero {0} b') q
        (w.1, Punctured.scaleJet (Punctured.scale {0} q) (GLUA.transitionJet τ q
          (Punctured.scaleJet (Punctured.scale {0} q)⁻¹
            (jetPull 1 0 (Punctured.turnFactor q) w.2)))) =
      ((Punctured.fibreField τ (q, w.2.1)).comp
        (Punctured.cornerFactor (a (cornerCoord q) (w.1, w.2.1)) (Punctured.turnFactor q)))
        (TR.jetExpr a (Punctured.scaledZero {0} b) (cornerCoord q) w))
    (γ : P) (δ : TR.Jet d) :
    fderiv ℝ (TR.jetExpr a' (Punctured.scaledZero {0} b') q)
        (c, Punctured.scaleJet (Punctured.scale {0} q) (GLUA.transitionJet τ q
          (Punctured.scaleJet (Punctured.scale {0} q)⁻¹
            (jetPull 1 0 (Punctured.turnFactor q) j))))
        (γ, Punctured.fieldJet (Punctured.fibreField τ (q, f q))
          (Punctured.scale {0} q • fderiv ℝ (fun y => Punctured.fibreField τ (y, f y)) q)
          (jetPull 1 0 (Punctured.turnFactor q) δ)) =
      Punctured.fibreField τ (q, f q)
        (Punctured.cornerFactor (a (cornerCoord q) (c, j.1)) (Punctured.turnFactor q)
          (fderiv ℝ (TR.jetExpr a (Punctured.scaledZero {0} b) (cornerCoord q)) (c, j)
            (γ, δ))) := by
  set σ := Punctured.scale {0} q
  have hσ : σ ≠ 0 := (Punctured.scale_spec {0} q).1.ne'
  set S := (Punctured.scaleJet σ⁻¹).comp
    (jetPull (V := Fin d → ℂ) 1 0 (Punctured.turnFactor q))
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O' := hτ.fderiv_of_isOpen hO' le_rfl
  have hF : ContDiffOn ℝ ∞ (Punctured.fibreField τ) O' := hd.clm_comp contDiffOn_const
  have hSj : (S j).1 = f q := congrArg Prod.fst hj
  have htd : DifferentiableAt ℝ (GLUA.transitionJet τ q) (S j) :=
    (GLUA.fderiv_transitionJet hO' hτ (z := S j) (hSj.symm ▸ hm)).1
  set A := fun z => Punctured.scaleJet σ (GLUA.transitionJet τ q (S z))
  have hAd : HasFDerivAt A ((Punctured.scaleJet σ).comp
      ((fderiv ℝ (GLUA.transitionJet τ q) (S j)).comp S)) j :=
    (Punctured.scaleJet σ).hasFDerivAt.comp j (htd.hasFDerivAt.comp j S.hasFDerivAt)
  have hAj : (A j).1 ∈ ball (0 : Fin d → ℂ) ρ' := by
    show τ (q, (S j).1) ∈ _
    rwa [hSj]
  have hLd : DifferentiableAt ℝ (fun w : P × TR.Jet d => (Punctured.fibreField τ (q, w.2.1)).comp
      (Punctured.cornerFactor (a (cornerCoord q) (w.1, w.2.1)) (Punctured.turnFactor q)))
      (c, j) := by
    have h₁ : DifferentiableAt ℝ (fun w : P × TR.Jet d => Punctured.fibreField τ (q, w.2.1))
        (c, j) :=
      DifferentiableAt.comp (g := Punctured.fibreField τ) (c, j)
        ((hF.contDiffAt (hO'.mem_nhds (show (q, j.1) ∈ O' by rwa [hj₁]))).differentiableAt
          (by simp)) (by fun_prop)
    have hι : ContDiff ℝ ∞ fun w : P × (Fin d → ℂ) => (cornerCoord q, w) :=
      contDiff_const.prodMk contDiff_id
    have ha : DifferentiableAt ℝ (a (cornerCoord q)) (c, j.1) :=
      ((hab.contDiffOn_lead.comp hι.contDiffOn fun w hw => ⟨hcc, hw⟩).contDiffAt
        ((hab.isOpen.prod isOpen_ball).mem_nhds ⟨hc, hj₁ ▸ hjb⟩)).differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (fun w : P × TR.Jet d => a (cornerCoord q) (w.1, w.2.1)) (c, j) :=
      DifferentiableAt.comp (g := a (cornerCoord q)) (f := fun w : P × TR.Jet d => (w.1, w.2.1))
        (c, j) ha (differentiableAt_fst.prodMk differentiableAt_snd.fst)
    exact h₁.clm_comp ((differentiableAt_const _).sub (h₂.const_smul (Punctured.turnFactor q).im))
  have hA' : HasFDerivAt (fun w : P × TR.Jet d => (w.1, A w.2))
      ((fst ℝ P (TR.Jet d)).prod (((Punctured.scaleJet σ).comp
        ((fderiv ℝ (GLUA.transitionJet τ q) (S j)).comp S)).comp (snd ℝ P (TR.Jet d)))) (c, j) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := A) (f := Prod.snd) (c, j) hAd hasFDerivAt_snd)
  have key := fderiv_apply_fderiv_of_eventuallyEq
    (e := TR.jetExpr a (Punctured.scaledZero {0} b) (cornerCoord q))
    (e' := TR.jetExpr a' (Punctured.scaledZero {0} b') q) hev
    (Punctured.differentiableAt_jetExpr hab hc hcc (hj₁ ▸ hjb)).2
    (Punctured.differentiableAt_jetExpr hab' hc hq hAj).2
    hA'.differentiableAt hLd h0 (γ, δ)
  rw [hj₁] at key
  simp only [ContinuousLinearMap.comp_apply] at key
  rw [hj₁, ← key]
  refine congrArg _ ?_
  show _ = fderiv ℝ (fun w : P × TR.Jet d => (w.1, A w.2)) (c, j) (γ, δ)
  rw [hA'.fderiv]
  refine Prod.ext rfl ?_
  conv_lhs => rw [← Punctured.scaleJet_inv hσ (jetPull 1 0 _ δ)]
  refine (Punctured.fieldJet_scaleJet hO' hτ hf hm σ _).trans ?_
  rw [← hj]
  rfl

omit [FiniteDimensional ℝ P] in
/-- The turn of the targets followed by multiplication by the field is an equivalence. -/
theorem Punctured.exists_turnTargetEquiv {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
    {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {O' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ a b) (hc : c ∈ U)
    (hF : ContDiffOn ℝ ∞ (Punctured.fibreField τ) O')
    (hinv : ∀ q ∈ O', (Punctured.fibreField τ q).IsInvertible) {r : ℝ}
    (hle : ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (hr : r < ρ)
    (hrs : ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip))
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep (Punctured.turnSections ξ)) (interior strip))
    (hmem : ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      (q, Punctured.rep (Punctured.turnSections ξ) q) ∈ O')
    (hb : ∃ B : ℝ, ∀ q ∈ interior strip,
      let z := (q, Punctured.rep (Punctured.turnSections ξ) q)
      ‖Punctured.fibreField τ z‖ ≤ B ∧
        ‖(fderiv ℝ (Punctured.fibreField τ) z).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0} q *
          ‖(fderiv ℝ (Punctured.fibreField τ) z).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (hb' : ∃ B : ℝ, ∀ q ∈ interior strip,
      let F := fun w => (Punctured.fibreField τ w).inverse
      let z := (q, Punctured.rep (Punctured.turnSections ξ) q)
      ‖F z‖ ≤ B ∧ ‖(fderiv ℝ F z).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0} q * ‖(fderiv ℝ F z).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B) :
    ∃ N : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃ₗ[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
      ∀ f, ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
        (N f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) q =
          Punctured.fibreField τ (q, Punctured.rep (Punctured.turnSections ξ) q)
            (Punctured.cornerFactor (a (cornerCoord q) (c, Punctured.rep ξ (cornerCoord q)))
              (Punctured.turnFactor q) (f (cornerCoord q))) := by
  have hint : interior strip ⊆ Punctured.puncturedStrip ({0} : Finset ℝ) :=
    Punctured.interior_strip_subset
  have hball : ∀ q, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  obtain ⟨M, hM⟩ := Punctured.exists_mulMap (C := {0}) (p := p)
    (L := fun q => Punctured.fibreField τ (q, Punctured.rep (Punctured.turnSections ξ) q))
    (hF.continuousOn.comp (continuousOn_id.prodMk hsm.continuousOn) fun q hq => hmem q (hint hq))
    (hb.imp fun _ hB q hq => (hB q hq).1)
  obtain ⟨M', hM'⟩ := Punctured.exists_mulMap (C := {0}) (p := p)
    (L := fun q => (Punctured.fibreField τ (q, Punctured.rep (Punctured.turnSections ξ) q)).inverse)
    (fun q hq => (((hinv _ (hmem q (hint hq))).contDiffAt_map_inverse (n := ∞)).continuousAt
      ).comp_continuousWithinAt
        (f := fun q => Punctured.fibreField τ (q, Punctured.rep (Punctured.turnSections ξ) q))
        (((hF.continuousOn).comp (continuousOn_id.prodMk hsm.continuousOn)
          fun q hq => hmem q (hint hq)) q hq))
    (hb'.imp fun _ hB q hq => (hB q hq).1)
  have hMbij : Function.Bijective M := by
    refine ⟨Function.LeftInverse.injective (g := M') fun f => Lp.ext ?_,
      Function.RightInverse.surjective (g := M') fun f => Lp.ext ?_⟩
    · filter_upwards [hM' (M f), hM f, Punctured.ae_mem_interior {0}] with q h₁ h₂ hq
      rw [h₁, h₂]
      exact (hinv _ (hmem q (hint hq))).inverse_apply_self _
    · filter_upwards [hM (M' f), hM' f, Punctured.ae_mem_interior {0}] with q h₁ h₂ hq
      rw [h₁, h₂]
      exact (hinv _ (hmem q (hint hq))).self_apply_inverse _
  have hcont : ContinuousOn (fun q => a q (c, Punctured.rep ξ q)) (interior strip) :=
    hab.contDiffOn_lead.continuousOn.comp
      (continuousOn_id.prodMk (continuousOn_const.prodMk hrs.continuousOn))
      fun q hq => ⟨hint hq, hc, hball q⟩
  obtain ⟨B, hB⟩ := hab.bounded_lead {c} (singleton_subset_iff.2 hc) isCompact_singleton r hr 0
  obtain ⟨Q, hQ⟩ := Punctured.exists_turnTarget (p := p) (A := fun q => a q (c, Punctured.rep ξ q))
    (K := B) (AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) (by
      rw [← Measure.restrict_congr_set interior_strip_ae_eq]
      exact hcont.aestronglyMeasurable isOpen_interior.measurableSet))
    ((Punctured.ae_mem_puncturedStrip {0}).mono fun q hq => norm_iteratedFDeriv_zero.symm.trans_le
      (hB q hq (c, Punctured.rep ξ q) ⟨rfl, mem_closedBall_zero_iff.2 (hle q)⟩))
    ((Punctured.ae_mem_puncturedStrip {0}).mono fun q hq =>
      hab.sq_lead q hq (c, Punctured.rep ξ q) ⟨hc, hball q⟩)
  refine ⟨Q.toLinearEquiv.trans (LinearEquiv.ofBijective (M : _ →ₗ[ℝ] _) hMbij), fun f => ?_⟩
  filter_upwards [hM (Q f), hQ f] with q h₁ h₂
  exact h₁.trans (congrArg _ h₂)

/-- If the jet of `ξ'` is the turned and changed jet of `ξ` and the stored expressions are related
as the turn and the change say, the two linearisations are conjugate. -/
theorem Punctured.exists_turnConjugation_of_jets (hp : 2 < p) (hp' : p ≠ ⊤)
    {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
    {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {O' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ a b)
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' a' b') (hc : c ∈ U)
    (hO' : IsOpen O') (hτ : ContDiffOn ℝ ∞ τ O')
    (hinv : ∀ q ∈ O', (Punctured.fibreField τ q).IsInvertible)
    (hbd : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (hbd' : ∃ r < ρ', ∀ q, ‖Punctured.rep ξ' q‖ ≤ r)
    (hrs : ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip))
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep (Punctured.turnSections ξ)) (interior strip))
    (hmem : ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      (q, Punctured.rep (Punctured.turnSections ξ) q) ∈ O')
    (heq : ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      τ (q, Punctured.rep (Punctured.turnSections ξ) q) = Punctured.rep ξ' q)
    (hb : ∃ B : ℝ, ∀ q ∈ interior strip,
      let z := (q, Punctured.rep (Punctured.turnSections ξ) q)
      ‖Punctured.fibreField τ z‖ ≤ B ∧
        ‖(fderiv ℝ (Punctured.fibreField τ) z).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0} q *
          ‖(fderiv ℝ (Punctured.fibreField τ) z).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (hb' : ∃ B : ℝ, ∀ q ∈ interior strip,
      let F := fun w => (Punctured.fibreField τ w).inverse
      let z := (q, Punctured.rep (Punctured.turnSections ξ) q)
      ‖F z‖ ≤ B ∧ ‖(fderiv ℝ F z).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale {0} q * ‖(fderiv ℝ F z).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (hreal : ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ), q.1 = 0 ∨ q.1 = 1 →
      ∀ w ∈ realVectors d,
        Punctured.fibreField τ (q, Punctured.rep (Punctured.turnSections ξ) q) w ∈ realVectors d)
    (hfacts : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
      let j := (ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) (cornerCoord q)
      let A := fun z => Punctured.scaleJet (Punctured.scale {0} q) (GLUA.transitionJet τ q
        (Punctured.scaleJet (Punctured.scale {0} q)⁻¹
          (jetPull 1 0 (Punctured.turnFactor q) z)))
      q ∈ interior strip ∧ j.1 = Punctured.rep ξ (cornerCoord q) ∧
        Punctured.rep (Punctured.turnSections ξ) q = j.1 ∧
        (ξ' : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q = A j ∧
        Punctured.scaleJet (Punctured.scale {0} q)⁻¹ (jetPull 1 0 (Punctured.turnFactor q) j) =
          (Punctured.rep (Punctured.turnSections ξ) q,
            fderiv ℝ (Punctured.rep (Punctured.turnSections ξ)) q (1, 0),
            fderiv ℝ (Punctured.rep (Punctured.turnSections ξ)) q (0, 1)) ∧
        TR.jetExpr a (Punctured.scaledZero {0} b) (cornerCoord q) (c, j) = 0 ∧
        ∀ᶠ w in 𝓝 (c, j), TR.jetExpr a' (Punctured.scaledZero {0} b') q (w.1, A w.2) =
          ((Punctured.fibreField τ (q, w.2.1)).comp
            (Punctured.cornerFactor (a (cornerCoord q) (w.1, w.2.1)) (Punctured.turnFactor q)))
            (TR.jetExpr a (Punctured.scaledZero {0} b) (cornerCoord q) w)) :
    Punctured.puncturedMap a' b' (c, ξ') = 0 ∧
      ∃ (E : Punctured.PuncturedSections d isSpaced_zero p ≃ₗ[ℝ]
          Punctured.PuncturedSections d isSpaced_zero p)
        (N : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃ₗ[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))),
        ∀ (γ : P) δ, fderiv ℝ (Punctured.puncturedMap a' b') (c, ξ') (γ, E δ) =
          N (fderiv ℝ (Punctured.puncturedMap a b) (c, ξ) (γ, δ)) := by
  have hint : interior strip ⊆ Punctured.puncturedStrip ({0} : Finset ℝ) :=
    Punctured.interior_strip_subset
  have hball : ∀ q, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    let ⟨_, hr, hle⟩ := hbd
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O' := hτ.fderiv_of_isOpen hO' le_rfl
  have hF : ContDiffOn ℝ ∞ (Punctured.fibreField τ) O' := hd.clm_comp contDiffOn_const
  -- the equivalences of the sections and of the targets
  obtain ⟨G, hG⟩ := Punctured.exists_graphEquiv hp hp' hO' hF hinv hsm hmem hb hb'
    hreal
  obtain ⟨r, hr, hle⟩ := hbd
  obtain ⟨N, hN⟩ := Punctured.exists_turnTargetEquiv hab hc hF hinv hle hr hrs hsm hmem hb hb'
  -- the pointwise facts
  have hz' : Punctured.puncturedMap a' b' (c, ξ') = 0 := by
    refine Lp.ext ?_
    filter_upwards [Punctured.puncturedMap_ae hp hp' hab' (z := (c, ξ')) ⟨hc, hbd'⟩, hfacts,
      Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))] with q h₁ h₂ h₃
    obtain ⟨-, -, -, e, -, h0, hev⟩ := h₂
    rw [h₁, h₃, Pi.zero_apply]
    show TR.jetExpr a' _ q (c, _) = 0
    rw [e, hev.self_of_nhds, h0, map_zero]
  have hDD : ∀ (γ : P) δ, fderiv ℝ (Punctured.puncturedMap a' b') (c, ξ')
        (γ, G (Punctured.turnSections δ)) =
      N (fderiv ℝ (Punctured.puncturedMap a b) (c, ξ) (γ, δ)) := fun γ δ => by
    refine Lp.ext ?_
    filter_upwards [Punctured.fderiv_puncturedMap_ae hp hp' hab'
        (z := (c, ξ')) ⟨hc, hbd'⟩ (γ, G (Punctured.turnSections δ)),
      hN (fderiv ℝ (Punctured.puncturedMap a b) (c, ξ) (γ, δ)),
      Punctured.ae_turn (Punctured.fderiv_puncturedMap_ae hp hp' hab (z := (c, ξ))
        ⟨hc, r, hr, hle⟩ (γ, δ)),
      hG (Punctured.turnSections δ),
      Punctured.coeFn_turn (δ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))), hfacts]
      with q h₁ h₂ h₄ h₅ h₆ h₇
    obtain ⟨hq, hrep, hrt, e, hj, h0, hev⟩ := h₇
    have hcc := hint (Punctured.turn_mem_interior hq)
    have hm := hmem q (hint hq)
    have hρ' : τ (q, Punctured.rep (Punctured.turnSections ξ) q) ∈ ball (0 : Fin d → ℂ) ρ' := by
      rw [heq q (hint hq)]
      obtain ⟨r', hr', hle'⟩ := hbd'
      exact mem_ball_zero_iff.2 ((hle' q).trans_lt hr')
    have key := Punctured.fderiv_turnChange hO' hτ hab hab' hc (hint hq) hcc
      (hsm.contDiffAt (isOpen_interior.mem_nhds hq) |>.differentiableAt (by simp)) hm hrt.symm
      (hrt ▸ hrep ▸ hball _) hρ' hj h0 hev γ
      ((δ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) (cornerCoord q))
    have hδ : (Punctured.turnSections δ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q =
        jetPull 1 0 (Punctured.turnFactor q)
          ((δ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) (cornerCoord q)) := h₆
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [e, h₅, hδ]
    refine key.trans ?_
    rw [hrep]
    exact congrArg (fun w => Punctured.fibreField τ
        (q, Punctured.rep (Punctured.turnSections ξ) q)
      (Punctured.cornerFactor (a (cornerCoord q) (c, Punctured.rep ξ (cornerCoord q)))
        (Punctured.turnFactor q) w)) h₄.symm
  exact ⟨hz', Punctured.turnSections.toLinearEquiv.trans G, N, hDD⟩


/-- At a zero the turn followed by the change conjugates the two linearisations by equivalences
of the sections and of the targets. -/
theorem exists_turnConjugation (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ (triangleLead Φ J) (triangleZero Φ J))
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' (triangleLead Φ' fun q => rotateFamily (J q))
      (triangleZero Φ' fun q => rotateFamily (J q)))
    (hc : c ∈ U) (hJ : ∀ c ∈ U, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J c z q (J c z q w) = -w)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u))
    (hzero : Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (c, ξ) = 0) :
    Punctured.puncturedMap (triangleLead Φ' fun q => rotateFamily (J q))
        (triangleZero Φ' fun q => rotateFamily (J q)) (c, ξ') = 0 ∧
      ∃ (E : Punctured.PuncturedSections d isSpaced_zero p ≃ₗ[ℝ]
          Punctured.PuncturedSections d isSpaced_zero p)
        (N : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃ₗ[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))),
        ∀ (γ : P) δ, fderiv ℝ (Punctured.puncturedMap (triangleLead Φ' fun q => rotateFamily (J q))
            (triangleZero Φ' fun q => rotateFamily (J q))) (c, ξ') (γ, E δ) =
          N (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J))
            (c, ξ) (γ, δ)) := by
  obtain ⟨O, g, hOo, hsub, hg, hgc⟩ := exists_extension_cornerCoord
  obtain ⟨hT, hinv, hB'⟩ := isBoundedChange_turn hp hp' hOo hsub hg hgc h h' hξ hξ'
  have hf := h.isChartFamily.comp_base hOo hg
  have hτ := GLUA.contDiffOn_transition hf h'.isChartFamily
  have hint : interior strip ⊆ Punctured.puncturedStrip ({0} : Finset ℝ) :=
    Punctured.interior_strip_subset
  have hrs : ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip) :=
    contDiffOn_rep_of_isTriangleSection h hu hξ
  have hsm : ContDiffOn ℝ ∞ (Punctured.rep (Punctured.turnSections ξ)) (interior strip) :=
    (hrs.comp (contDiffOn_cornerCoord.mono (puncturedStrip_zero ▸ hint))
      fun q hq => Punctured.turn_mem_interior hq).congr fun q hq =>
        Punctured.rep_turnSections ξ (hint hq)
  have hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip) :=
    (hτ.comp (contDiffOn_id.prodMk hsm) fun q hq => hT.mem q (hint hq)).congr fun q hq =>
      (hT.eq_rep q (hint hq)).symm
  exact Punctured.exists_turnConjugation_of_jets hp hp' hab hab' hc
    (GLUA.isOpen_transitionDomain hf h'.isChartFamily) hτ hinv
    (exists_norm_rep_le_of_isTriangleSection h hξ) (exists_norm_rep_le_of_isTriangleSection h' hξ')
    hrs hsm hT.mem hT.eq_rep hT.bounded hB' hT.real
    (rotateTriangle_jet_ae hp hp' hOo hg hgc h h'.isChartFamily hab hc hJ
      (exists_norm_rep_le_of_isTriangleSection h hξ) hT hsm hsm' hzero)

/-- **Regularity is kept under rotation.**  For a triangle smooth inside that is a regular zero in
a chart family, the rotated triangle is a regular zero of the rotated family in every chart family
in which it is a section, and the kernels of the two linearisations are isomorphic. -/
theorem isRegularZero_rotateTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ (triangleLead Φ J) (triangleZero Φ J))
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' (triangleLead Φ' fun q => rotateFamily (J q))
      (triangleZero Φ' fun q => rotateFamily (J q)))
    (hc : c ∈ U) (hJ : ∀ c ∈ U, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J c z q (J c z q w) = -w)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u))
    (hreg : Punctured.IsRegularZero (triangleLead Φ J) (triangleZero Φ J) (c, ξ)) :
    Punctured.IsRegularZero (triangleLead Φ' fun q => rotateFamily (J q))
        (triangleZero Φ' fun q => rotateFamily (J q)) (c, ξ') ∧
      Nonempty (((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ' fun q => rotateFamily (J q))
            (triangleZero Φ' fun q => rotateFamily (J q))) (c, ξ')).comp (inr ℝ P _)).ker ≃ₗ[ℝ]
        ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J))
            (c, ξ)).comp (inr ℝ P _)).ker) := by
  obtain ⟨hz, E, N, hEN'⟩ := exists_turnConjugation hp hp' h h' hab hab' hc hJ hu hξ hξ' hreg.1
  have hEN := hEN' 0
  refine ⟨⟨hz, fun f => ?_⟩, ⟨(LinearEquiv.ofSubmodules E _ _ ?_).symm⟩⟩
  · obtain ⟨δ, hδ⟩ := hreg.2 (N.symm f)
    exact ⟨E δ, (hEN δ).trans ((congrArg N hδ).trans (N.apply_symm_apply f))⟩
  ext w
  obtain ⟨δ, rfl⟩ := E.surjective w
  rw [Submodule.mem_map_equiv, E.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker]
  exact (map_eq_zero_iff _ N.injective).symm.trans (iff_of_eq (congrArg (· = 0) (hEN δ).symm))

/-- **Bijectivity is kept under rotation.** -/
theorem bijective_fderiv_rotateTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ (triangleLead Φ J) (triangleZero Φ J))
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' (triangleLead Φ' fun q => rotateFamily (J q))
      (triangleZero Φ' fun q => rotateFamily (J q)))
    (hc : c ∈ U) (hJ : ∀ c ∈ U, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J c z q (J c z q w) = -w)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u))
    (hzero : Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (c, ξ) = 0)
    (hbij : Function.Bijective ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J)
      (triangleZero Φ J)) (c, ξ)).comp (inr ℝ P _))) :
    Punctured.puncturedMap (triangleLead Φ' fun q => rotateFamily (J q))
        (triangleZero Φ' fun q => rotateFamily (J q)) (c, ξ') = 0 ∧
      Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ' fun q => rotateFamily (J q))
        (triangleZero Φ' fun q => rotateFamily (J q))) (c, ξ')).comp (inr ℝ P _)) := by
  obtain ⟨hz, E, N, hEN⟩ := exists_turnConjugation hp hp' h h' hab hab' hc hJ hu hξ hξ' hzero
  refine ⟨hz, (Function.Bijective.of_comp_iff _ E.bijective).1 ?_⟩
  convert N.bijective.comp hbij using 1
  exact funext fun δ => hEN 0 δ

/-- **Surjectivity with the parameter is kept under rotation.** -/
theorem surjective_fderiv_rotateTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    (hab : Punctured.IsPuncturedCoeff {0} U ρ R₁ (triangleLead Φ J) (triangleZero Φ J))
    (hab' : Punctured.IsPuncturedCoeff {0} U ρ' R₁' (triangleLead Φ' fun q => rotateFamily (J q))
      (triangleZero Φ' fun q => rotateFamily (J q)))
    (hc : c ∈ U) (hJ : ∀ c ∈ U, ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J c z q (J c z q w) = -w)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u))
    (hzero : Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (c, ξ) = 0)
    (hsurj : Function.Surjective
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J)) (c, ξ))) :
    Punctured.puncturedMap (triangleLead Φ' fun q => rotateFamily (J q))
        (triangleZero Φ' fun q => rotateFamily (J q)) (c, ξ') = 0 ∧
      Function.Surjective (fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ' fun q => rotateFamily (J q))
        (triangleZero Φ' fun q => rotateFamily (J q))) (c, ξ')) := by
  obtain ⟨hz, E, N, hEN⟩ := exists_turnConjugation hp hp' h h' hab hab' hc hJ hu hξ hξ' hzero
  refine ⟨hz, fun f => ?_⟩
  obtain ⟨⟨γ, δ⟩, hδ⟩ := hsurj (N.symm f)
  exact ⟨(γ, E δ), (hEN γ δ).trans ((congrArg N hδ).trans (N.apply_symm_apply f))⟩

/-- A rotated regular triangle is regular, for families of structures that give coefficients in
every chart family: it suffices that it is a section of one chart family. -/
theorem isRegularTriangle_rotateTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J₀ z q (J₀ z q w) = -w)
    (hcoeff : ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀))
    (hcoeff' : ∀ Φ Ψ V W ρ R, IsTriangleChart Tγ Tα Tβ v x y Φ Ψ V W ρ R →
      ∃ R₁, Punctured.IsPuncturedCoeff {0} univ ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily J₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily J₀))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hreg : IsRegularTriangle p J₀ Tα Tβ Tγ x y v u)
    (h' : IsTriangleChart Tγ Tα Tβ v x y Φ' Ψ' V' W' ρ' R')
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (rotateTriangle u)) :
    IsRegularTriangle p (rotateFamily J₀) Tγ Tα Tβ v x y (rotateTriangle u) := by
  obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, S₁, h₁, ξ₁, hξ₁, hreg₁⟩ := hreg
  obtain ⟨_, hab⟩ := hcoeff _ _ _ _ _ _ h₁
  obtain ⟨_, hab'⟩ := hcoeff' _ _ _ _ _ _ h'
  exact ⟨Φ', Ψ', V', W', ρ', R', h', ξ', hξ',
    (isRegularZero_rotateTriangle (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀) hp hp' h₁ h'
      hab hab' (mem_univ _) (fun _ _ => hJ) hu hξ₁ hξ' hreg₁).1⟩

end FloerAnalysis

end
