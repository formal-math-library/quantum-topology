import Canon.Lemmas.DiscEmbedding.GeneralPositionCutoff
import Canon.Lemmas.DiscEmbedding.Generic.Features
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Perturbed surfaces followed by a submersion

Let `p A x = g x + ∑ⱼ k x j • A j` and let `ψ` be a submersion of an open set `S` of the space of
`p`.  At finitely many points with independent values of `k` the values of `ψ ∘ p` move
independently with the coefficients, those with `k = 0` standing still.  By parametric
transversality a system of at least as many equations as unknowns in them is regular for almost
every `A`.

## Main definitions and results

* `DiscEmbedding.coincidence`: the equations on the values at finitely many points.
* `DiscEmbedding.ae_coincidence_ne_zero`, `DiscEmbedding.ae_injective_fderiv_coincidence`: their
  solutions for almost every coefficient.
-/

open Set Filter MeasureTheory Function Module ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {J n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ψ : W → E} {S : Set W} {g : V → W} {k : V → Fin J → ℝ} {O : Set V}
  {a : Fin n → X → V} {Ω : Set X} {Λ : (Fin n → E) →L[ℝ] Y} {c : X → Y}

/-- An equation on the values of the perturbed surface at finitely many points. -/
def coincidence (ψ : W → E) (g : V → W) (k : V → Fin J → ℝ) (a : Fin n → X → V)
    (Λ : (Fin n → E) →L[ℝ] Y) (c : X → Y) (z : (Fin J → W) × X) : Y :=
  Λ (fun i => ψ (featurePerturb g k z.1 (a i z.2))) - c z.2

/-- The unknowns at which the equation makes sense. -/
def coincidenceDomain (S : Set W) (g : V → W) (k : V → Fin J → ℝ) (a : Fin n → X → V)
    (Ω : Set X) : Set ((Fin J → W) × X) :=
  {z | z.2 ∈ Ω ∧ ∀ i, featurePerturb g k z.1 (a i z.2) ∈ S}

omit [FiniteDimensional ℝ W] in
theorem contDiffOn_featurePerturb_point {N : WithTop ℕ∞} (hg : ContDiffOn ℝ N g O)
    (hk : ContDiffOn ℝ N k O) {b : X → V} (hb : ContDiffOn ℝ N b Ω) (hbO : MapsTo b Ω O) :
    ContDiffOn ℝ N (fun z : (Fin J → W) × X => featurePerturb g k z.1 (b z.2))
      (univ ×ˢ Ω) := by
  have hb' : ContDiffOn ℝ N (fun z : (Fin J → W) × X => b z.2) (univ ×ˢ Ω) :=
    hb.comp contDiff_snd.contDiffOn fun z hz => hz.2
  refine (hg.comp hb' fun z hz => hbO hz.2).add (ContDiffOn.sum fun j _ => ?_)
  exact ((contDiffOn_pi.1 hk j).comp hb' fun z hz => hbO hz.2).smul
    ((contDiff_apply ℝ W j).comp contDiff_fst).contDiffOn

omit [FiniteDimensional ℝ W] in
theorem isOpen_coincidenceDomain (hS : IsOpen S) (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g O)
    (hk : ContDiffOn ℝ 1 k O) (ha : ∀ i, ContDiffOn ℝ 1 (a i) Ω)
    (haO : ∀ i, MapsTo (a i) Ω O) : IsOpen (coincidenceDomain S g k a Ω) := by
  have h : coincidenceDomain S g k a Ω =
      univ ×ˢ Ω ∩ ⋂ i, (univ ×ˢ Ω) ∩
        (fun z : (Fin J → W) × X => featurePerturb g k z.1 (a i z.2)) ⁻¹' S := by
    ext z
    simp only [coincidenceDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and,
      mem_iInter, mem_preimage]
    exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
  rw [h]
  exact (isOpen_univ.prod hΩ).inter <| isOpen_iInter_of_finite fun i =>
    (contDiffOn_featurePerturb_point hg hk (ha i) (haO i)).continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod hΩ) hS

omit [FiniteDimensional ℝ W] in
theorem contDiffOn_coincidence (hψ : ContDiffOn ℝ 1 ψ S) (hg : ContDiffOn ℝ 1 g O)
    (hk : ContDiffOn ℝ 1 k O) (ha : ∀ i, ContDiffOn ℝ 1 (a i) Ω)
    (haO : ∀ i, MapsTo (a i) Ω O) (hc : ContDiffOn ℝ 1 c Ω) :
    ContDiffOn ℝ 1 (coincidence ψ g k a Λ c) (coincidenceDomain S g k a Ω) :=
  (Λ.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i => hψ.comp
    ((contDiffOn_featurePerturb_point hg hk (ha i) (haO i)).mono fun _ hz => ⟨trivial, hz.1⟩)
      fun _ hz => hz.2 i)).sub
    (hc.comp contDiff_snd.contDiffOn fun _ hz => hz.1)

/-- The hypotheses under which an equation is regular. -/
structure IsRegularSystem (ψ : W → E) (S : Set W) (g : V → W) (k : V → Fin J → ℝ) (O : Set V)
    (a : Fin n → X → V) (Ω : Set X) (Λ : (Fin n → E) →L[ℝ] Y) (c : X → Y) : Prop where
  /-- The domain of the submersion is open. -/
  isOpen_target : IsOpen S
  /-- The submersion is smooth. -/
  contDiffOn_target : ContDiffOn ℝ 1 ψ S
  /-- Its differential is onto. -/
  surjective_fderiv : ∀ w ∈ S, Surjective (fderiv ℝ ψ w)
  /-- The surface is smooth. -/
  contDiffOn_base : ContDiffOn ℝ 1 g O
  /-- The functions are smooth. -/
  contDiffOn_features : ContDiffOn ℝ 1 k O
  /-- The unknowns form an open set. -/
  isOpen_unknowns : IsOpen Ω
  /-- The points depend smoothly on the unknowns. -/
  contDiffOn_points : ∀ i, ContDiffOn ℝ 1 (a i) Ω
  /-- The points lie on the surface. -/
  mapsTo : ∀ i, MapsTo (a i) Ω O
  /-- The nonzero values of the functions at the points are independent. -/
  linearIndependent : ∀ x ∈ Ω, LinearIndependent ℝ fun i : {i // k (a i x) ≠ 0} => k (a i x)
  /-- The equations are independent in the values at the points with nonzero functions. -/
  surjective : ∀ x ∈ Ω, ∀ y, ∃ e, Λ e = y ∧ ∀ i, k (a i x) = 0 → e i = 0
  /-- The right hand side is smooth. -/
  contDiffOn_value : ContDiffOn ℝ 1 c Ω

omit [FiniteDimensional ℝ W] in
/-- The values at the points move independently with the coefficients. -/
theorem IsRegularSystem.surjective_fderiv_inl (h : IsRegularSystem ψ S g k O a Ω Λ c)
    {z : (Fin J → W) × X} (hz : z ∈ coincidenceDomain S g k a Ω) :
    Surjective (fderiv ℝ (coincidence ψ g k a Λ c) z ∘L inl ℝ (Fin J → W) X) := by
  intro y
  classical
  obtain ⟨e, he, he0⟩ := h.surjective z.2 hz.1 y
  choose w₀ hw₀ using fun i => h.surjective_fderiv _ (hz.2 i) (e i)
  let w : Fin n → W := fun i => if k (a i z.2) = 0 then 0 else w₀ i
  have hw : ∀ i, fderiv ℝ ψ (featurePerturb g k z.1 (a i z.2)) (w i) = e i := fun i => by
    by_cases hi : k (a i z.2) = 0
    · simp [w, hi, he0 i hi]
    · simp [w, hi, hw₀ i]
  obtain ⟨δ, hδ'⟩ := surjective_featureSums (h.linearIndependent z.2 hz.1) fun i => w i
  have hδ : (fun i => ∑ j, k (a i z.2) j • δ j) = w := funext fun i => by
    by_cases hi : k (a i z.2) = 0
    · simp [w, hi]
    · exact congrFun hδ' ⟨i, hi⟩
  refine ⟨δ, ?_⟩
  have hG := ((contDiffOn_coincidence h.contDiffOn_target h.contDiffOn_base h.contDiffOn_features
    h.contDiffOn_points h.mapsTo h.contDiffOn_value (Λ := Λ)).differentiableOn one_ne_zero
    |>.differentiableAt ((isOpen_coincidenceDomain h.isOpen_target h.isOpen_unknowns
      h.contDiffOn_base h.contDiffOn_features h.contDiffOn_points h.mapsTo).mem_nhds hz)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => ((z.1 + t • δ, z.2) : (Fin J → W) × X)) (δ, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add z.1).prodMk
      (hasDerivAt_const (0 : ℝ) z.2)
  have h1 := hG.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hp : ∀ i (t : ℝ), featurePerturb g k (z.1 + t • δ) (a i z.2) =
      featurePerturb g k z.1 (a i z.2) + t • w i := fun i t => by
    rw [← congrFun hδ i]
    simp [featurePerturb, Finset.sum_add_distrib, Finset.smul_sum, smul_comm t, add_assoc]
  have h2 : HasDerivAt (fun t : ℝ => coincidence ψ g k a Λ c (z.1 + t • δ, z.2)) (Λ e) 0 := by
    show HasDerivAt (fun t : ℝ => Λ (fun i => ψ (featurePerturb g k (z.1 + t • δ) (a i z.2))) -
      c z.2) _ _
    refine HasDerivAt.sub_const _ (Λ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun i => ?_))
    simp only [hp]
    rw [← hw i]
    have hl : HasDerivAt (fun t : ℝ => featurePerturb g k z.1 (a i z.2) + t • w i) (w i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (featurePerturb g k z.1 (a i z.2))
    exact (((h.contDiffOn_target.differentiableOn one_ne_zero).differentiableAt
      (h.isOpen_target.mem_nhds (hz.2 i))).hasFDerivAt).comp_hasDerivAt_of_eq 0
        hl (by simp)
  rw [ContinuousLinearMap.comp_apply, inl_apply, ← he]
  exact h1.unique h2

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [MeasurableSpace (Fin J → W)] [BorelSpace (Fin J → W)]
  (μ : Measure (Fin J → W)) [μ.IsAddHaarMeasure]

/-- With more equations than unknowns almost every coefficient leaves no solution. -/
theorem ae_coincidence_ne_zero (h : IsRegularSystem ψ S g k O a Ω Λ c)
    (hdim : finrank ℝ X < finrank ℝ Y) :
    ∀ᵐ A ∂μ, ∀ x ∈ Ω, (∀ i, featurePerturb g k A (a i x) ∈ S) →
      coincidence ψ g k a Λ c (A, x) ≠ 0 := by
  filter_upwards [ParamTransversality.ae_ne_zero μ
    (isOpen_coincidenceDomain h.isOpen_target h.isOpen_unknowns h.contDiffOn_base
      h.contDiffOn_features h.contDiffOn_points h.mapsTo)
    (contDiffOn_coincidence h.contDiffOn_target h.contDiffOn_base h.contDiffOn_features
      h.contDiffOn_points h.mapsTo h.contDiffOn_value) hdim
    fun z hz _ => h.surjective_fderiv_inl hz] with A hA x hx hS
  exact hA x ⟨hx, hS⟩

/-- With as many equations as unknowns almost every coefficient has regular solutions only. -/
theorem ae_injective_fderiv_coincidence (h : IsRegularSystem ψ S g k O a Ω Λ c)
    (hdim : finrank ℝ X = finrank ℝ Y) :
    ∀ᵐ A ∂μ, ∀ x ∈ Ω, (∀ i, featurePerturb g k A (a i x) ∈ S) →
      coincidence ψ g k a Λ c (A, x) = 0 →
      Injective (fderiv ℝ (fun x => coincidence ψ g k a Λ c (A, x)) x) := by
  filter_upwards [ParamTransversality.ae_injective_fderiv_inr μ
    (isOpen_coincidenceDomain h.isOpen_target h.isOpen_unknowns h.contDiffOn_base
      h.contDiffOn_features h.contDiffOn_points h.mapsTo)
    (contDiffOn_coincidence h.contDiffOn_target h.contDiffOn_base h.contDiffOn_features
      h.contDiffOn_points h.mapsTo h.contDiffOn_value) hdim
    fun z hz _ => h.surjective_fderiv_inl hz] with A hA x hx hS h0
  have hG := ((contDiffOn_coincidence h.contDiffOn_target h.contDiffOn_base h.contDiffOn_features
    h.contDiffOn_points h.mapsTo h.contDiffOn_value (Λ := Λ)).differentiableOn one_ne_zero
    |>.differentiableAt ((isOpen_coincidenceDomain h.isOpen_target h.isOpen_unknowns
      h.contDiffOn_base h.contDiffOn_features h.contDiffOn_points h.mapsTo).mem_nhds
        (show (A, x) ∈ _ from ⟨hx, hS⟩))).hasFDerivAt
  rw [show fderiv ℝ (fun x => coincidence ψ g k a Λ c (A, x)) x =
    fderiv ℝ (coincidence ψ g k a Λ c) (A, x) ∘L inr ℝ (Fin J → W) X from
      (hG.comp x (hasFDerivAt_prodMk_right A x)).fderiv]
  exact hA x ⟨hx, hS⟩ h0

end DiscEmbedding
