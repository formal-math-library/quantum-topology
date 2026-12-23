/-
A class of vanishing square does not extend over the twisted two-tube model.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwoTubeCut
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyHyperbolic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SpherePair
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.Bordism.EulerCharGluing
import Canon.Lemmas.Bordism.GluckCriterion.Exterior
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut

/-!
# The parity obstruction to extending a map

A class modulo two whose square vanishes is, on a simply connected closed four-manifold, the
reduction of an integral class of even square.  So on a manifold glued from two tubes of odd form
it vanishes on their cores, and a map of a sphere which sees such a class does not extend from one
core over the manifold.

## Main results

* `BordismB.HandleCalculus.SquareFree.exists_even_class`: the integral class.
* `BordismB.HandleCalculus.SquareFree.not_exists_extension`: the map does not extend.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.HandleCalculus.SquareFree

open HandleCalculus.Wall Manifold.CircleSurgery

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Evaluation of a pulled-back cocycle modulo two is evaluation on the image of a class. -/
theorem cocycleEval_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (φ : singularCocyclesB ℤ Y (ZMod 2) 2)
    (hφ : singularCochainMap ℤ (ZMod 2) 2 f φ.1 ∈ singularCocyclesB ℤ X (ZMod 2) 2) (z : H₂ X) :
    singularCocycleEval ℤ 2 ⟨_, hφ⟩ z = singularCocycleEval ℤ 2 φ (push₂ f z) := by
  have h := singularCohomologyB.kronecker_map ℤ f (Submodule.Quotient.mk φ) z (n := 2)
  rw [singularCohomologyB.map_mk] at h
  exact h

/-- **A class of vanishing square is the reduction of a class of even square.** -/
theorem exists_even_class {M : ClosedFour} [SimplyConnectedSpace M.carrier]
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : Manifold.IsHomologyIntersectionForm M.orientation Q)
    (x : singularCocyclesB ℤ M.carrier (ZMod 2) 2) (u : singularCochain M.carrier (ZMod 2) 3)
    (hu : singularCoboundary ℤ M.carrier (ZMod 2) 3 u =
      cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 x.1 x.1) :
    ∃ w : H₂ M.carrier, Even (Q w w) ∧
      ∀ z, singularCocycleEval ℤ 2 x z = (Q w z : ZMod 2) := by
  obtain ⟨N, hN⟩ := M.exists_isHomologyFinite
  have : Module.Finite ℤ (H₂ M.carrier) := hN.1 2
  have hi := form_injective hQ
  have : Module.IsTorsionFree ℤ (H₂ M.carrier) := Function.Injective.moduleIsTorsionFree Q hi
    (fun n x => LinearMap.map_smul Q n x)
  let r : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  obtain ⟨L, hL⟩ := Module.projective_lifting_property r (singularCocycleEval ℤ 2 x)
    ZMod.intCast_surjective
  have hH : Subsingleton ((singularChainsOver ℤ M.carrier).homology 1) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  obtain ⟨w, hw⟩ := (form_bijective hH hQ).2 L
  obtain ⟨μ, hμ⟩ := exists_fundamentalCycle M.orientation
  obtain ⟨α, hα⟩ := exists_isCapClass hμ w
  let β : singularCochain M.carrier (ZMod 2) 2 := fun s => (α.1 s : ZMod 2)
  have hδ : ∀ {n} (φ : singularCochain M.carrier ℤ n),
      singularCoboundary ℤ M.carrier (ZMod 2) n (fun s => (φ s : ZMod 2)) =
        fun s => ((singularCoboundary ℤ M.carrier ℤ n φ s : ℤ) : ZMod 2) := fun φ => by
    funext s
    simp [singularCoboundary]
  have hβ : β ∈ singularCocyclesB ℤ M.carrier (ZMod 2) 2 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [hδ, mem_singularCocycles_iff.1 α.2.2]
    funext s
    simp
  have hLw : ∀ z, singularCocycleEval ℤ 2 x z = r (Q w z) := fun z =>
    (LinearMap.congr_fun hL z).symm.trans (congrArg r (LinearMap.congr_fun hw z).symm)
  have heval : singularCocycleEval ℤ 2 (⟨β, hβ⟩ : singularCocyclesB ℤ M.carrier (ZMod 2) 2) =
      singularCocycleEval ℤ 2 x := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (singularChainsOver ℤ M.carrier) 2 z
    refine Eq.trans ?_ (hLw _).symm
    refine (singularCocycleEval_homologyπ ℤ _ c).trans (Eq.trans ?_
      (congrArg r ((form_apply hQ hμ (α := ⟨α.1, α.2.2⟩) hα _).trans
        (singularCocycleEval_homologyπ ℤ ⟨α.1, α.2.2⟩ c))).symm)
    have h : singularChainEval ℤ 2 β = r.comp (singularChainEval ℤ 2 α.1) :=
      singularChain_linearMap_ext ℤ fun σ => by
        simp [r, β, singularChainEval_singularSimplexChain]
    exact LinearMap.congr_fun h _
  have hd : x.1 - β ∈ singularCoboundariesB ℤ M.carrier (ZMod 2) 2 := by
    have hq : x - ⟨β, hβ⟩ ∈ (singularCoboundariesB ℤ M.carrier (ZMod 2) 2).submoduleOf
        (singularCocyclesB ℤ M.carrier (ZMod 2) 2) :=
      (Submodule.Quotient.eq _).1
        ((singularCohomologyB.kronecker_two_bijective ℤ M.carrier (ZMod 2) hH).1 heval.symm)
    exact hq
  have hββ : cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 β β ∈
      singularCoboundariesB ℤ M.carrier (ZMod 2) 4 := by
    have h1 := cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℤ (ZMod 2)) hd x.2
    have h2 := cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℤ (ZMod 2)) hβ hd
    have h3 : cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 x.1 x.1 ∈
        singularCoboundariesB ℤ M.carrier (ZMod 2) 4 :=
      mem_singularCoboundaries_succ_iff.2 ⟨u, hu⟩
    convert Submodule.sub_mem _ h3 (Submodule.add_mem _ h1 h2) using 1
    simp only [map_sub, LinearMap.sub_apply]
    abel
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 hββ
  refine ⟨w, ?_, fun z => ?_⟩
  · rw [hQ.2 μ α α w w hμ hα hα, even_iff_two_dvd]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have h : ((Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α.1 α.1) μ : ℤ) : ZMod 2) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 β β) μ := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [β, cochainCup]
    rw [h, ← hη, linearCombination_singularCoboundary_eq, boundary_fundamentalCycle hμ, map_zero]
  · exact hLw z

/-- A map on the two closed solid tubes which agrees on their boundaries gives a map of the
model. -/
theorem exists_map_of_tubes {X : ClosedFour} {T : Type} [TopologicalSpace T]
    {G : S2 × Circle → S2} {F₁ F₂ : SphereModel → X.carrier}
    (hm : Manifold.IsTwoTubeModel G X.orientation F₁ F₂)
    (A B : C({q : SphereModel // ‖q.2‖ ≤ 1}, T))
    (hAB : ∀ (s : S2) (θ : Circle),
      B ⟨(G (s, θ), circleVector θ⁻¹), (norm_circleVector _).le⟩ =
        A ⟨(s, circleVector θ), (norm_circleVector _).le⟩) :
    ∃ F : C(X.carrier, T), ∀ q, F (F₁ q.1) = A q := by
  have hset : IsCompact {q : SphereModel | ‖q.2‖ ≤ 1} := by
    have h := (isCompact_univ (X := S2)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    convert h using 1
    ext q
    simp
  have : CompactSpace {q : SphereModel // ‖q.2‖ ≤ 1} := isCompact_iff_compactSpace.1 hset
  let j : C({q : SphereModel // ‖q.2‖ ≤ 1} ⊕ {q : SphereModel // ‖q.2‖ ≤ 1}, X.carrier) :=
    ⟨Sum.elim (fun q => F₁ q.1) fun q => F₂ q.1,
      ((IsLocalDiffeomorph.contMDiff hm.smooth₁).continuous.comp
        continuous_subtype_val).sumElim
      ((IsLocalDiffeomorph.contMDiff hm.smooth₂).continuous.comp continuous_subtype_val)⟩
  have hj : Surjective j := fun x => by
    by_cases h : x ∈ F₁ '' {a | ‖a.2‖ < 1}
    · obtain ⟨a, ha, rfl⟩ := h
      exact ⟨Sum.inl ⟨a, le_of_lt ha⟩, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := (compl_image_tube_of_isTwoTubeModel hm).subset h
      exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩
  have hq : IsQuotientMap j := IsQuotientMap.of_surjective_continuous hj j.continuous
  have cross : ∀ p q : {q : SphereModel // ‖q.2‖ ≤ 1}, F₁ p.1 = F₂ q.1 → A p = B q := by
    rintro ⟨⟨s, v⟩, hv⟩ ⟨⟨s', v'⟩, hv'⟩ e
    have he : F₁ (s, v) = F₂ (s', v') := e
    have h1 := mul_norm_eq_one_of_isTwoTubeModel hm (a := (s, v)) (b := (s', v')) he
    dsimp only at hv hv' h1
    have hn : ‖v‖ = 1 :=
      le_antisymm hv (h1.symm.le.trans (mul_le_of_le_one_right (norm_nonneg v) hv'))
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hn
    obtain ⟨θ, hθ⟩ := exists_smul_circleVector hv0
    rw [hn, one_smul] at hθ
    subst hθ
    have h2 := hm.glue s θ 1 one_pos
    rw [inv_one, one_smul, one_smul] at h2
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hm.injective₂ (he.symm.trans h2.symm))
    exact (hAB s θ).symm
  have hfac : FactorsThrough (Sum.elim A B) j := by
    rintro (p | p) (q | q) e
    · exact congrArg A (Subtype.ext (hm.injective₁ e))
    · exact cross p q e
    · exact (cross q p e.symm).symm
    · exact congrArg B (Subtype.ext (hm.injective₂ e))
  refine ⟨hq.lift ⟨Sum.elim A B, A.continuous.sumElim B.continuous⟩ hfac, fun q => ?_⟩
  exact DFunLike.congr_fun
    (hq.lift_comp ⟨Sum.elim A B, A.continuous.sumElim B.continuous⟩ hfac) (Sum.inl q)

/-- **A map which sees a class of vanishing square does not extend** from the core of a tube over
a manifold of odd form glued from two tubes. -/
theorem not_exists_extension {X : ClosedFour} [SimplyConnectedSpace X.carrier] {T : Type}
    [TopologicalSpace T] {G : S2 × Circle → S2} {F₁ F₂ : SphereModel → X.carrier}
    (hm : Manifold.IsTwoTubeModel G X.orientation F₁ F₂) (hodd : ¬ HasEvenForm X)
    (x : singularCocyclesB ℤ T (ZMod 2) 2) (u : singularCochain T (ZMod 2) 3)
    (hu : singularCoboundary ℤ T (ZMod 2) 3 u =
      cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 x.1 x.1)
    (a : C(S2, T))
    (ha : singularCochainMap ℤ (ZMod 2) 2 a x.1 ∉ singularCoboundariesB ℤ S2 (ZMod 2) 2) :
    ¬ ∃ B : C({q : SphereModel // ‖q.2‖ ≤ 1}, T), ∀ (s : S2) (θ : Circle),
      B ⟨(G (s, θ), circleVector θ⁻¹), (norm_circleVector _).le⟩ = a s := by
  rintro ⟨B, hB⟩
  obtain ⟨F, hF⟩ := exists_map_of_tubes hm
    (a.comp ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩) B fun s θ => hB s θ
  obtain ⟨Q, hQ, -⟩ := existsUnique_form X.orientation
  have hS : IsSphereTube X F₁ := ⟨hm.smooth₁, hm.injective₁, hm.preserves₁⟩
  have hS' : IsSphereTube X F₂ := ⟨hm.smooth₂, hm.injective₂, hm.preserves₂⟩
  obtain ⟨γ, haa, hker, ⟨b, hb⟩, hγ⟩ :=
    IsSphereTube.exists_coreClass hS' hS
      (hm.compl₁.trans (congrArg (F₂ '' ·) (by ext; simp))) hQ
  set e := push₂ hS.coreMap γ
  -- the classes are sums of multiples of the core and of a class meeting it once
  have hdec : ∀ v, ∃ m : ℤ, v = Q e v • b + m • e := fun v => by
    obtain ⟨m, hm⟩ := hker (v - Q e v • b) (by rw [map_sub, map_zsmul, hb, smul_eq_mul]; ring)
    exact ⟨m, by rw [← hm]; abel⟩
  have hsq : ∀ v, ∃ m : ℤ, Q v v = Q e v * Q e v * Q b b + 2 * (Q e v * m) := fun v => by
    obtain ⟨m, hm⟩ := hdec v
    refine ⟨m, ?_⟩
    conv_lhs => rw [hm]
    have hbe : Q b e = 1 := by rw [form_symm hQ, hb]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa,
      hb, hbe]
    ring
  have hbb : ¬ Even (Q b b) := fun h => hodd fun R hR v => by
    obtain rfl : R = Q := (existsUnique_form X.orientation).unique hR hQ
    obtain ⟨m, hm⟩ := hsq v
    rw [hm]
    exact (h.mul_left _).add (even_two_mul _)
  have hpull : singularCochainMap ℤ (ZMod 2) 2 F x.1 ∈
      singularCocyclesB ℤ X.carrier (ZMod 2) 2 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 x.2, map_zero]
  obtain ⟨w, hw, hwz⟩ := exists_even_class hQ ⟨_, hpull⟩ (singularCochainMap ℤ (ZMod 2) 3 F u)
    (by
      rw [← singularCochainMap_singularCoboundary, hu]
      exact singularCochainMap_cochainCup F _ 2 2 x.1 x.1)
  have hzero : singularCocycleEval ℤ 2 ⟨_, hpull⟩ e = 0 := by
    obtain ⟨m, hm⟩ := hsq w
    rw [hwz, form_symm hQ, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, ← even_iff_two_dvd]
    rw [hm, Int.even_add, Int.even_mul, Int.even_mul] at hw
    simpa [hbb] using hw
  refine ha ?_
  have hcomp : F.comp hS.coreMap = a := ContinuousMap.ext fun s =>
    hF ⟨(s, 0), by simp⟩
  have hmem : singularCochainMap ℤ (ZMod 2) 2 a x.1 ∈ singularCocyclesB ℤ S2 (ZMod 2) 2 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 x.2, map_zero]
  have hev : singularCocycleEval ℤ 2
      (⟨_, hmem⟩ : singularCocyclesB ℤ S2 (ZMod 2) 2) = 0 := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨n, rfl⟩ := hγ z
    rw [map_zsmul, cocycleEval_map a x hmem γ, ← hcomp, ← push₂_comp,
      ← cocycleEval_map F x hpull, hzero]
    simp
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hH : Subsingleton ((singularChainsOver ℤ S2).homology 1) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  have h0 : (Submodule.Quotient.mk ⟨_, hmem⟩ : singularCohomologyB ℤ S2 (ZMod 2) 2) = 0 :=
    (singularCohomologyB.kronecker_two_bijective ℤ S2 (ZMod 2) hH).1
      (hev.trans (map_zero _).symm)
  have hb0 : (⟨_, hmem⟩ : singularCocyclesB ℤ S2 (ZMod 2) 2) ∈
      (singularCoboundariesB ℤ S2 (ZMod 2) 2).submoduleOf (singularCocyclesB ℤ S2 (ZMod 2) 2) :=
    (Submodule.Quotient.mk_eq_zero _).1 h0
  exact hb0

end BordismB.HandleCalculus.SquareFree
