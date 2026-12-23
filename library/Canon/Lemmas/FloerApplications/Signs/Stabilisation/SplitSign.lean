/-
The signs of the discs with a crossing of two circles glued in, for split paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossedDiskSign
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossingFields
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckScaling
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# The signs along a split path

Let two curve families and two smoothly embedded circles in disjoint pieces of a second surface
give the tori of a stabilisation.  Some systems of orientations give each regular disc and the
disc with the crossing glued in one sign, for every pair of tamed paths of which the second is
split and near the crossing is the product of the first with `i`.

## Main results

* `FarFloer.Signs.carriesCrossed_scaledPath`: scalings of a tamed split path are split.
* `FarFloer.Signs.exists_splitOrientations`: the systems.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer SymmetricProductSpace FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Continuation FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {e : OpenPartialHomeomorph S S'} {W : Set S'}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
  {K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))}

/-- The factor of a tamed split path is tamed at each point of the piece. -/
theorem exists_isTamedBy_factor (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) (hd : Disjoint e.target W)
    (hJ' : IsTamedPath Tα Tβ J') (hsplit : IsSplit e W K J') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    ∃ β, IsTamedBy β (K s q.2 q.1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  obtain ⟨β, hβ, -⟩ := hJ'.exists_form (gluePoint e q)
  set A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K s q.2 q.1
  set T : (Fin d → ℂ) × ℂ →L[ℝ] (Fin (d + 1) → ℂ) :=
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
  set B := GLUB.flatPath J' s (gluePoint e q)
  set ι := T.comp (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ)
  have hT : Function.Injective T := (bijective_mfderiv_gluePoint he hes hd hq).1
  have hι : Function.Injective ι := hT.comp (Prod.mk_left_injective 0)
  have hI : ∀ v, ι (Complex.I • v) = Complex.I • ι v := fun v => by
    have h : T (Complex.I • v, Complex.I * 0) = Complex.I • T (v, 0) :=
      mfderiv_gluePoint_smul_I he hes hq v 0
    rwa [mul_zero] at h
  have hB : ∀ v, B (ι v) = ι (A v) := fun v => by
    have h : B (T (v, 0)) = T (A v, Complex.I * 0) := hsplit s hs q hq v 0
    rwa [mul_zero] at h
  have hf := (hβ s hs).form
  refine ⟨β.bilinearComp ι ι,
    ⟨⟨fun v w => hf.skew _ _, fun v w => ?_, fun v hv => ?_⟩, ?_, fun v hv => ?_⟩⟩
  · show β (ι _) (ι _) = β (ι v) (ι w)
    rw [hI, hI, hf.map_smul_I]
  · show 0 < β (ι v) (ι _)
    rw [hI]
    exact hf.pos _ fun h => hv (hι (h.trans (map_zero ι).symm))
  · refine ContinuousLinearMap.ext fun v => hι ?_
    show ι (A (A v)) = ι (-v)
    rw [← hB, ← hB, map_neg]
    exact DFunLike.congr_fun (hβ s hs).sq (ι v)
  · show 0 < β (ι v) (ι (A v))
    rw [← hB]
    exact (hβ s hs).pos _ fun h => hv (hι (h.trans (map_zero ι).symm))

/-- The identity intertwines a path with itself. -/
theorem mfderiv_refl_apply {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (s : ℝ) (z : X) (w : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (OpenPartialHomeomorph.refl X) z (L s z w) =
      L s ((OpenPartialHomeomorph.refl X) z)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (OpenPartialHomeomorph.refl X) z w) := by
  show mfderiv _ _ id z (L s z w) = L s z (mfderiv _ _ id z w)
  rw [mfderiv_id]
  rfl

/-- **A tamed split path and its scalings carry** the path that is its factor near the crossing
and its scalings. -/
theorem carriesCrossed_scaledPath (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) (hd : Disjoint e.target W)
    {φ : OpenPartialHomeomorph S' ℂ} (hJ' : IsTamedPath Tα Tβ J') (hsplit : IsSplit e W K J')
    (hKJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.source, ∀ x, K s q x = J s x) :
    CarriesCrossed e W φ (OpenPartialHomeomorph.refl _) J J' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, CarriesCrossed e W φ (OpenPartialHomeomorph.refl _)
        (Scaling.scaledPath (fun _ _ => t) J) (Scaling.scaledPath (fun _ _ => t) J') := by
  refine ⟨⟨K, J', hsplit, hKJ, fun s _ z _ w => mfderiv_refl_apply J' s z w⟩, fun t ht =>
    ⟨fun s q x => Scaling.scaleToI t (Scaling.modelMap (K s q x)),
      Scaling.scaledPath (fun _ _ => t) J', fun s hs q hq v τ => ?_, fun s hs q hq x => ?_,
      fun s _ z _ w => mfderiv_refl_apply _ s z w⟩⟩
  · obtain ⟨β, hβ⟩ := exists_isTamedBy_factor he hes hd hJ' hsplit hs hq
    obtain ⟨hu, hu'⟩ := hβ.isUnit ht
    exact scaleToI_pair (E := Fin d → ℂ) (F := Fin (d + 1) → ℂ)
      (T := mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) e) q)
      (B := GLUB.flatPath J' s (gluePoint e q)) (K := K s q.2 q.1)
      (bijective_mfderiv_gluePoint he hes hd hq) (mfderiv_gluePoint_smul_I he hes hq)
      (hsplit s hs q hq) hu hu' v τ
  · exact congrArg (fun A => Scaling.scaleToI t (Scaling.modelMap A)) (hKJ s hs q hq x)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : Circle → S'} {c : S'}
  {φ : OpenPartialHomeomorph S' ℂ} {a b : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))}

/-- **Systems along split paths.**  There are systems of orientations that give each regular disc
in the domain and the disc with the crossing glued in one sign, whenever the second path is split
and near the crossing is the product of the first with `i`. -/
theorem exists_splitOrientations (hd : 0 < d) (hp : 2 < p) (hp' : p ≠ ⊤)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) (hW : IsOpen W)
    (hdW : Disjoint e.target W) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hae : ∀ k, range (a k) ⊆ e.source) (hbe : ∀ k, range (b k) ⊆ e.source)
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α (Circle.exp θ))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β (Circle.exp θ))
    (hαi : Function.Injective α) (hβi : Function.Injective β)
    (hαv : ∀ s, velocity α s ≠ 0) (hβv : ∀ s, velocity β s ≠ 0)
    (hαW : range α ⊆ W) (hβW : range β ⊆ W) (hinter : range α ∩ range β = {c})
    (hφ : IsCrossingCoord φ W (range α) (range β) c)
    (hTα : Tα = torus (Fin.cons (range α) fun k => e '' range (a k)))
    (hTβ : Tβ = torus (Fin.cons (range β) fun k => e '' range (b k)))
    (h𝒥 : ∀ L ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) L)
    (h𝒥' : ∀ L ∈ 𝒥', IsTamedPath Tα Tβ L) :
    ∃ (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)))
      (o' : CoherentOrientation 𝒥' Tα Tβ),
      ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))
        (K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (T T' : ℝ)
        (U : Set S'), J' ∈ 𝒥' →
        IsStraightJoining (torus (range ∘ a)) (torus (range ∘ b)) (fun _ => J) T →
        IsStraightJoining Tα Tβ (fun _ => J') T' → IsSplit e W K J' → U ∈ 𝓝 c →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, ∀ x, K s q x = J s x) →
        ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
          (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
            (x : SymmetricProductSpace S d) y)
          (x' y' : ↥(Tα ∩ Tβ))
          (ψ' : WhitneyClass Tα Tβ (x' : SymmetricProductSpace S' (d + 1)) y')
          (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
          (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
          (O' : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))) (ε : ℤ),
          u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b))
            (x : SymmetricProductSpace S d) y ψ →
          IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u →
          HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (x : SymmetricProductSpace S d) y →
          TR.IsRegularDisc p J (torus (range ∘ a)) (torus (range ∘ b))
            (x : SymmetricProductSpace S d) y u →
          (∀ z, ∀ r ∈ points (u z), r ∈ e.source) →
          (x' : SymmetricProductSpace S' (d + 1)) =
            gluePoint e ((x : SymmetricProductSpace S d), c) →
          (y' : SymmetricProductSpace S' (d + 1)) =
            gluePoint e ((y : SymmetricProductSpace S d), c) →
          glueDisk e c u ∈ moduliSpace 𝓘(ℝ, Fin (d + 1) → ℂ) J' Tα Tβ
            (x' : SymmetricProductSpace S' (d + 1)) y' ψ' →
          o.HasDiskSign J ψ O ε → u ∈ O →
          O' ∈ unparametrizedModuli 𝓘(ℝ, Fin (d + 1) → ℂ) J' Tα Tβ
            (x' : SymmetricProductSpace S' (d + 1)) y' ψ' →
          glueDisk e c u ∈ O' → o'.HasDiskSign J' ψ' O' ε := by
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion (d + 1)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori ha hb hab has hbs
  obtain ⟨ξ, η, hcross, hA, hB, hφd, -⟩ := exists_crossingFields hα hβ hαi hβi hαv hβv hφ
  have hflat : IsFlatCrossing e W (range α) (range β) c (range ∘ a) (range ∘ b) Tα Tβ ξ η :=
    { contMDiffOn := he, contMDiffOn_symm := hes, isOpen := hW, disjoint := hdW
      lower_new := hαW, upper_new := hβW, inter_eq := hinter
      lower_source := hae, upper_source := hbe, torus_lower := hTα, torus_upper := hTβ
      cross := hcross, flat_lower := hA, flat_upper := hB }
  obtain ⟨F', hF', hFα, hFβ, hangle⟩ := hflat.exists_framedTori hF
  refine ⟨orientationOfSigns (isSignSystem_restrictSigns hd hsys)
      (isNormalised_restrictSigns hd hins) hF h𝒥, orientationOfSigns hsys hins hF' h𝒥', ?_⟩
  intro J J' K T T' U hJ'm hL hL' hsplit hU hKJ x y ψ x' y' ψ' u O O' ε hu hsm hends hreg hs hx'
    hy' hw h huO hO' hwO'
  obtain ⟨V, hVU, hV, hcV⟩ := mem_nhds_iff.1 hU
  set φ' := φ.restrOpen V hV
  have hsub : φ'.source ⊆ φ.source := inter_subset_left
  have htsub : φ'.target ⊆ φ.target := inter_subset_left
  have hφ' : IsCrossingCoord φ' W (range α) (range β) c :=
    { mem_source := ⟨hφ.mem_source, hcV⟩
      apply_self := hφ.apply_self
      source_subset := hsub.trans hφ.source_subset
      contMDiffOn := hφ.contMDiffOn.mono hsub
      contMDiffOn_symm := hφ.contMDiffOn_symm.mono htsub
      mem_left_iff := fun q hq => hφ.mem_left_iff q (hsub hq)
      mem_right_iff := fun q hq => hφ.mem_right_iff q (hsub hq) }
  have hT' := h𝒥' J' hJ'm
  obtain ⟨hcar, hcarP⟩ := carriesCrossed_scaledPath (φ := φ') he hes hdW hT' hsplit
    (fun s hs q hq => hKJ s hs q (hVU hq.2))
  have hc : c ∈ range α ∧ c ∈ range β := (hinter ▸ mem_singleton c :)
  have hθ : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  refine hasDiskSign_crossed (Θ := OpenPartialHomeomorph.refl _) (θ := Real.smoothTransition)
    (P := fun τ => Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) J')
    hd hp hp' hsys hflat hφ' hφd contMDiffOn_id contMDiffOn_id (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) hF hF' (fun z hz _ v => ?_) (fun z hz _ v => ?_)
    (fun z hz _ => hangle z hz) hL hL' hJ'm (fun _ _ => rfl) (fun _ _ => rfl)
    (fun τ _ => hT'.scaled (hθ τ))
    (Orientation.continuous_scaledPath hT' Real.smoothTransition.contDiff hθ).continuousOn
    (by simp only [Real.smoothTransition.one]; rfl)
    (Eventually.of_forall fun z s v => ?_) Real.smoothTransition.contDiff hθ
    Real.smoothTransition.zero Real.smoothTransition.one hcar
    (fun τ _ => hcarP _ (hθ τ)) hu hsm hends hreg (fun z => ⟨hs z, mem_univ _⟩) (mem_univ _)
    (mem_univ _) hx' hy' hw (fun z => glueDisk_apply hs z) h huO hO' hwO'
  · rw [show pushDeriv (OpenPartialHomeomorph.refl _) _ = ContinuousLinearMap.id ℝ _ from
      mfderiv_id]
    exact hFα z hz _ hc.1 v
  · rw [show pushDeriv (OpenPartialHomeomorph.refl _) _ = ContinuousLinearMap.id ℝ _ from
      mfderiv_id]
    exact hFβ z hz _ hc.2 v
  · show Scaling.scaleToI (Real.smoothTransition 0) _ v = _
    rw [Real.smoothTransition.zero, Scaling.scaleToI_zero]
    rfl

end FarFloer.Signs

end
