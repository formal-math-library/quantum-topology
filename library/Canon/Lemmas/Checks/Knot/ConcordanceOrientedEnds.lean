/-
Concordance of links by closed annuli whose ends are the links as oriented curves.
-/
import Canon.Lemmas.Checks.Knot.ConcordanceEnds
import Canon.Lemmas.Checks.Knot.LinkConcordanceRelation
import Canon.Lemmas.Knot.OrientedImage

/-!
# Concordance by annuli with oriented ends

Two links in a compact manifold `M`, such as the three-sphere, are concordant exactly when they are
joined by disjoint smoothly embedded annuli in `M × [0, 1]`, with their parametrizations
(`Checks.AnnulusEnds.concordant_iff_exists_annuli`).  Here the parametrizations are removed: the
annuli need only end in the components of the links as oriented curves.

## Main results

* `Checks.OrientedEnds.exists_reparam`: an end that runs through a component of a link in its
  direction is this component after a smooth change of parameter.
* `Checks.OrientedEnds.concordant_iff`: concordance of links.
* `Checks.OrientedEnds.knot_concordant_iff`: concordance of knots.
-/

open Knot Set
open scoped Manifold ContDiff

namespace Checks.OrientedEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {n : ℕ} {L L' : Link I M n}

/-- If an edge of a smoothly embedded closed annulus in `M × [0, 1]` runs through a component of a
link on its level, in the direction of the component, then it is the component after a smooth
change of parameter. -/
theorem exists_reparam [FiniteDimensional ℝ E] [CompactSpace M] (L : Link I M n) (i : Fin n)
    {f : Circle × unitInterval → M × unitInterval}
    (hf : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ f)
    (hd : ∀ p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) f p))
    (hinj : Function.Injective f) {x : unitInterval} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hmono : StrictMono θ) (h : ∀ t, f (Circle.exp t, x) = (L i (θ t), x)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ∀ t, f (Circle.exp t, x) = (L i (φ t), x) := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨N, e, he, hemb, hed⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  -- the edge, as a knot
  have hj : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ fun t : ℝ => (Circle.exp t, x) :=
    contMDiff_circleExp.prodMk contMDiff_const
  have hinj' (s t : ℝ) (hst : (f (Circle.exp s, x)).1 = (f (Circle.exp t, x)).1) :
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    have h2 : f (Circle.exp s, x) = f (Circle.exp t, x) := Prod.ext hst (by rw [h, h])
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj (hinj h2)).1
    exact ⟨k, by linarith⟩
  let K : Link I M 1 :=
    { toFun := fun _ t => (f (Circle.exp t, x)).1
      contMDiff' := fun _ => contMDiff_fst.comp (hf.comp hj)
      periodic' := fun _ t => by simp only [Circle.periodic_exp t]
      mfderiv_ne_zero' := fun _ t h0 => by
        have hg := (hf.comp hj).mdifferentiableAt (x := t) (by simp)
        have h1 := mfderiv_comp t (mdifferentiableAt_fst (I := I) (I' := 𝓡∂ 1)) hg
        have h2 := mfderiv_comp t (mdifferentiableAt_snd (I := I) (I' := 𝓡∂ 1)) hg
        have h3 := mfderiv_comp t (hf.mdifferentiableAt (by simp))
          (hj.mdifferentiableAt (x := t) (by simp))
        have h4 := mfderiv_comp t (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓡∂ 1))
          (hj.mdifferentiableAt (x := t) (by simp))
        rw [mfderiv_fst] at h1 h4
        rw [mfderiv_snd] at h2
        have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (Prod.snd ∘ f ∘ fun t => (Circle.exp t, x)) t = 0 := by
          have h6 : (Prod.snd ∘ f ∘ fun t => (Circle.exp t, x)) = fun _ => x :=
            funext fun s => (congrArg Prod.snd (h s) :)
          rw [h6, mfderiv_const]
        have h7 : mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡∂ 1)) (f ∘ fun t => (Circle.exp t, x)) t 1 = 0 :=
          Prod.ext ((DFunLike.congr_fun h1 1).symm.trans (DFunLike.congr_fun h0 1))
            ((DFunLike.congr_fun h2 1).symm.trans (DFunLike.congr_fun h5 1))
        have h8 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) (fun t => (Circle.exp t, x)) t 1 = 0 :=
          hd _ (((DFunLike.congr_fun h3 1).symm.trans h7).trans (map_zero _).symm)
        refine Manifold.mfderiv_circleExp_ne_zero t (ContinuousLinearMap.ext_ring ?_)
        exact (DFunLike.congr_fun h4 1).trans (congrArg Prod.fst h8)
      injective' := fun i j s t hst => ⟨Subsingleton.elim _ _, hinj' s t hst⟩ }
  set L₁ := L.map e he hemb.injective hed with hL₁
  set K₁ := K.map e he hemb.injective hed with hK₁
  have hKL (t : ℝ) : K₁ 0 t = L₁ i (θ t) := congrArg e (congrArg Prod.fst (h t))
  have hrange : range (K₁ 0) ⊆ range (L₁ i) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨θ t, (hKL t).symm⟩
  have horient : ∃ s t, K₁ 0 s = L₁ i t ∧ ∃ c : ℝ, 0 < c ∧ deriv (K₁ 0) s = c • deriv (L₁ i) t := by
    obtain ⟨φ, hφ, hφL⟩ := Link.exists_contDiff_lift_of_range_subset (L₁.contDiff i)
      (L₁.periodic i) (L₁.deriv_ne_zero i) (fun _ _ h => (L₁.injective h).2) (K₁.contDiff 0) hrange
    have hmem (t : ℝ) : φ t - θ t ∈ (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) := by
      obtain ⟨k, hk⟩ := (L₁.injective ((hφL t).symm.trans (hKL t))).2
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩
    have hdisc : IsDiscrete (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
      isDiscrete_iff_discreteTopology.2
        (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi))))
    have hconst (s t : ℝ) : φ s - θ s = φ t - θ t :=
      isPreconnected_univ.constant_of_mapsTo hdisc (hφ.continuous.sub hθ).continuousOn
        (fun t _ => hmem t) (mem_univ s) (mem_univ t)
    have hφm : Monotone φ := fun s t hst => by
      have h2 := hconst s t
      have h3 := hmono.monotone hst
      linarith
    have hchain : deriv (K₁ 0) 0 = deriv φ 0 • deriv (L₁ i) (φ 0) := by
      have h2 : K₁ 0 = L₁ i ∘ φ := funext hφL
      rw [h2]
      exact ((((L₁.contDiff i).differentiable (by simp)) (φ 0)).hasDerivAt.scomp 0
        ((hφ.differentiable (by simp)) 0).hasDerivAt).deriv
    refine ⟨0, φ 0, hφL 0, deriv φ 0, lt_of_le_of_ne hφm.deriv_nonneg fun h2 => ?_, hchain⟩
    rw [← h2, zero_smul] at hchain
    exact K₁.deriv_ne_zero 0 0 hchain
  obtain ⟨φ, hφ, hφpos, hφper, hφL⟩ := Link.exists_reparam_of_range_subset (L₁.contDiff i)
    (L₁.periodic i) (L₁.deriv_ne_zero i) (fun _ _ h => (L₁.injective h).2) (K₁.contDiff 0)
    (K₁.periodic 0) (K₁.deriv_ne_zero 0) (fun _ _ h => (K₁.injective h).2) hrange horient
  refine ⟨φ, hφ, hφpos, hφper, fun t => Prod.ext (hemb.injective (hφL t)) ?_⟩
  rw [h]

/-- **Concordance by closed annuli.** Two links with `n` components in a compact manifold `M` are
concordant exactly when `n` disjoint copies of `Circle × [0, 1]` have a smooth embedding into
`M × [0, 1]` whose `i`-th annulus has the `i`-th components of the two links, with their
directions, as its edges at the levels `0` and `1`.  Nothing is asked of the embedding near the
edges, and the parametrizations of the components do not matter. -/
theorem concordant_iff [FiniteDimensional ℝ E] [CompactSpace M] :
    L.Concordant L' ↔ ∃ f : Fin n → Circle × unitInterval → M × unitInterval,
      (∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i)) ∧
      (∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p)) ∧
      (Function.Injective fun p : Fin n × Circle × unitInterval => f p.1 p.2) ∧
      (∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
        ∀ t, f i (Circle.exp t, 0) = (L i (θ t), 0)) ∧
      ∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
        ∀ t, f i (Circle.exp t, 1) = (L' i (θ t), 1) := by
  constructor
  · intro h
    obtain ⟨f, hf, hd, hinj, h0, h1⟩ := AnnulusEnds.exists_annuli_of_concordant h
    refine ⟨f, hf, hd, ?_, fun i => ⟨id, continuous_id, strictMono_id, h0 i⟩,
      fun i => ⟨id, continuous_id, strictMono_id, h1 i⟩⟩
    rintro ⟨i, p⟩ ⟨j, q⟩ h2
    obtain ⟨rfl, rfl⟩ := hinj i j p q h2
    rfl
  · rintro ⟨f, hf, hd, hinj, h0, h1⟩
    have hinj' (i j : Fin n) (p q : Circle × unitInterval) (h : f i p = f j q) : i = j ∧ p = q :=
      Prod.mk.inj (@hinj (i, p) (j, q) h)
    choose θ hθ hθm h0 using h0
    choose η hη hηm h1 using h1
    choose φ hφ hφpos hφper hφL using fun i => exists_reparam L i (hf i) (hd i)
      (fun p q h => (hinj' i i p q h).2) (hθ i) (hθm i) (h0 i)
    choose ψ hψ hψpos hψper hψL using fun i => exists_reparam L' i (hf i) (hd i)
      (fun p q h => (hinj' i i p q h).2) (hη i) (hηm i) (h1 i)
    have h2 : (L.reparam φ hφ hφpos hφper).Concordant (L'.reparam ψ hψ hψpos hψper) :=
      (AnnulusEnds.concordant_iff_exists_annuli _ _).2 ⟨f, hf, hd, hinj', hφL, hψL⟩
    exact LinkConcordance.trans (LinkConcordance.of_isotopic (L.isotopic_reparam φ hφ hφpos hφper))
      (LinkConcordance.trans h2 (LinkConcordance.symm
        (LinkConcordance.of_isotopic (L'.isotopic_reparam ψ hψ hψpos hψper))))

/-- **Concordance of knots by a closed annulus.** Two knots in a compact manifold `M` are concordant
exactly when there is a smooth embedding of `Circle × [0, 1]` into `M × [0, 1]` with the two knots,
both in the direction of the circle, as its edges at the levels `0` and `1`. -/
theorem knot_concordant_iff [FiniteDimensional ℝ E] [CompactSpace M] {K K' : Link I M 1} :
    Concordant K K' ↔ ∃ f : Circle × unitInterval → M × unitInterval,
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ f ∧
      (∀ p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) f p)) ∧
      Function.Injective f ∧
      (∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
        ∀ t, f (Circle.exp t, 0) = (K 0 (θ t), 0)) ∧
      ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
        ∀ t, f (Circle.exp t, 1) = (K' 0 (θ t), 1) := by
  have h : Concordant K K' ↔ K.Concordant K' := by
    rw [LinkConcordance.concordant_iff]
    exact ⟨fun ⟨F, hF⟩ => ⟨fun _ => F, fun i => Subsingleton.elim 0 i ▸ hF,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩, fun ⟨F, hF, _⟩ => ⟨F 0, hF 0⟩⟩
  rw [h, concordant_iff]
  constructor
  · rintro ⟨f, hf, hd, hinj, h0, h1⟩
    exact ⟨f 0, hf 0, hd 0, fun p q hpq => (Prod.mk.inj (@hinj (0, p) (0, q) hpq)).2, h0 0, h1 0⟩
  · rintro ⟨f, hf, hd, hinj, h0, h1⟩
    refine ⟨fun _ => f, fun _ => hf, fun _ => hd, fun p q hpq => ?_,
      fun i => Subsingleton.elim 0 i ▸ h0, fun i => Subsingleton.elim 0 i ▸ h1⟩
    exact Prod.ext (Subsingleton.elim _ _) (hinj hpq)

end Checks.OrientedEnds
