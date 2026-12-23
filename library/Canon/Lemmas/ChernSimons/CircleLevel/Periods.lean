/-
The periods of the Chern–Weil form of the level on smooth chains.
-/
import Canon.Lemmas.ChernSimons.CircleLevel.ConnectionPeriod
import Canon.Lemmas.ChernSimons.CircleLevel.Multiplicativity
import Canon.Lemmas.ChernSimons.CircleLevel.WindingCocycle
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Periods of the Chern–Weil form of the level

A bundle map into a principal circle bundle `q` carries smooth lifts of the smooth simplices of
the base of a smooth circle bundle to lifts of the image simplices.  With them the integral of the
Chern–Weil form of the level over a simplex of dimension four is the square of the winding number
of the image plus the coboundary of a real three-cochain, so the two agree on cycles.

## Main results

* `CircleLevel.exists_fluxPotential`: the flux through a triangle and the winding number.
* `CircleLevel.exists_chainIntegral_eq`: the formula on chains.
-/

open Set Filter Manifold MeasureTheory CategoryTheory Simplicial Opposite Bundle
  AlgebraicTopology
open scoped ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace CircleLevel

variable {X : Type} [TopologicalSpace X] {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX (𝓡 1) IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle}
  {B : Type} [TopologicalSpace B] {EG : Type} [TopologicalSpace EG] [MulAction Circle EG]
  [ContinuousSMul Circle EG] {q : EG → B}
  {γ : C(X, B)} {f : C(P.E, EG)} {k m : ℕ}

/-- A smooth map over a smooth simplex of the base. -/
def IsSmoothLift (σ : SmoothSimplex IX X k) (s : (Fin k → ℝ) → P.E) : Prop :=
  ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s ∧ ∀ x ∈ affineSimplex k, P.proj (s x) = σ.affine IX x

/-- A smooth simplex of the base, pushed into `B`. -/
abbrev mapSimplex (γ : C(X, B)) (σ : SmoothSimplex IX X k) :
    (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom γ)).app (op ⦋k⦌) σ.toSingular

omit [IsManifold IX ∞ X] in
/-- A composite simplex in affine coordinates. -/
theorem affine_comap (h : Fin (m + 1) → Fin (k + 1)) (σ : SmoothSimplex IX X k) {x : Fin m → ℝ}
    (hx : x ∈ affineSimplex m) : (σ.comap h).affine IX x = σ.affine IX (affMap h x) := by
  simp only [SmoothSimplex.affine, dif_pos hx, dif_pos (affMap_mem h hx)]
  rw [toStdSimplex_affMap h hx]
  rfl

omit [IsManifold IX ∞ X] in
/-- Composites commute with the push. -/
theorem restrictSimplex_mapSimplex (h : Fin (m + 1) → Fin (k + 1)) (σ : SmoothSimplex IX X k) :
    restrictSimplex h (mapSimplex γ σ) = mapSimplex γ (σ.comap h) := by
  apply ((TopCat.of B).toSSetObjEquiv (op ⦋m⦌)).injective
  rw [restrictSimplex, Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun x => rfl

omit [IsManifold IX ∞ X] in
/-- The pushed simplex in affine coordinates. -/
theorem coordMap_mapSimplex (σ : SmoothSimplex IX X k) {x : Fin k → ℝ}
    (hx : x ∈ affineSimplex k) : coordMap (mapSimplex γ σ) x = γ (σ.affine IX x) := by
  rw [coordMap_of_mem _ hx, SmoothSimplex.affine, dif_pos hx]
  rfl

omit [IsManifold IP ∞ P.E] [IsManifold IX ∞ X] in
/-- A smooth lift restricts to smooth lifts of the composites. -/
theorem IsSmoothLift.restrict {σ : SmoothSimplex IX X k} {s : (Fin k → ℝ) → P.E}
    (hs : IsSmoothLift (IP := IP) σ s) (h : Fin (m + 1) → Fin (k + 1)) :
    IsSmoothLift (IP := IP) (σ.comap h) (s ∘ affMap h) :=
  ⟨hs.1.comp (contDiff_affMap h).contMDiff, fun x hx => by
    rw [Function.comp_apply, hs.2 _ (affMap_mem h hx), affine_comap h σ hx]⟩

omit [IsManifold IP ∞ P.E] [IsManifold IX ∞ X] [MulAction Circle EG] [ContinuousSMul Circle EG] in
/-- A bundle map carries a smooth lift to a lift of the pushed simplex. -/
theorem IsSmoothLift.isLift (hf : ∀ p, q (f p) = γ (P.proj p)) {σ : SmoothSimplex IX X k}
    {s : (Fin k → ℝ) → P.E} (hs : IsSmoothLift (IP := IP) σ s) :
    IsLift (mapSimplex γ σ) q (f ∘ s) :=
  ⟨f.continuous.comp hs.1.continuous, fun x hx => by
    rw [Function.comp_apply, hf, hs.2 x hx, coordMap_mapSimplex σ hx]⟩

include hP in
/-- Every smooth simplex has a smooth lift. -/
theorem exists_isSmoothLift
    (hb : letI : MulAction Circle P.E :=
        MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle Circle P.proj) (σ : SmoothSimplex IX X k) :
    ∃ s : (Fin k → ℝ) → P.E, IsSmoothLift (IP := IP) σ s := by
  obtain ⟨g, hg, hσ⟩ := σ.exists_eq_map_inclusion
  have hbary : ContDiff ℝ ∞ (bary (m := k)) := AffineSimplex.contDiff_cons k
  obtain ⟨s, hs, hsp⟩ := exists_smooth_lift hP (g := g ∘ bary) (hg.comp hbary.contMDiff) hb
  refine ⟨s, hs, fun x hx => (hsp x hx).trans ?_⟩
  rw [SmoothSimplex.affine, dif_pos hx, hσ]
  rfl

/-- Two smooth lifts of a simplex differ by a phase whose differential is the difference of the
connection along them. -/
theorem exists_gauge (hΘ : P.IsConnection (𝓡 1) IP hP Θ) {σ : SmoothSimplex IX X k}
    {s s' : (Fin k → ℝ) → P.E} (hs : IsSmoothLift (IP := IP) σ s)
    (hs' : IsSmoothLift (IP := IP) σ s') :
    ∃ θ : (Fin k → ℝ) → ℝ, Continuous θ ∧
      (∀ x ∈ affineSimplex k, s' x = MulOpposite.op (Circle.exp (θ x)) • s x) ∧
      ∀ x ∈ interior (affineSimplex k),
        HasFDerivAt θ (connForm Θ s' x - connForm Θ s x) x := by
  obtain ⟨θ, hθ, hθs, hθd⟩ := exists_phase hP hs.1 hs'.1
    fun x hx => (hs'.2 x hx).trans (hs.2 x hx).symm
  refine ⟨θ, hθ, hθs, fun x hx => ?_⟩
  have hd : DifferentiableAt ℝ θ x := (hθd x hx).differentiableAt (by simp)
  rw [connForm_congr hΘ (hs.1.mdifferentiableAt (by simp)) hd
    (mem_of_superset (isOpen_interior.mem_nhds hx) fun y hy => hθs y (interior_subset hy)),
    add_sub_cancel_left]
  exact hd.hasFDerivAt

/-- **The flux through a triangle.** There is a one-cochain whose coboundary and `2π` times the
winding number of the image make the flux through every smooth triangle. -/
theorem exists_fluxPotential (hΘ : P.IsConnection (𝓡 1) IP hP Θ)
    (hb : letI : MulAction Circle P.E :=
        MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle Circle P.proj)
    (hq : IsPrincipalBundle Circle q) (hf : ∀ p, q (f p) = γ (P.proj p))
    (hfe : ∀ (c : Circle) (p : P.E), f (MulOpposite.op c • p) = c⁻¹ • f p) :
    ∃ t : SmoothSimplex IX X 1 → ℝ, ∀ (ρ : SmoothSimplex IX X 2) (s : (Fin 2 → ℝ) → P.E),
      IsSmoothLift (IP := IP) ρ s → triangleFlux (connForm Θ s) =
        2 * π * windingNumber hq (mapSimplex γ ρ) +
          ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * t (ρ.comap i.succAbove) := by
  choose l hl using exists_isSmoothLift (hP := hP) hb (k := 1)
  choose φ hφ using fun e : SmoothSimplex IX X 1 =>
    exists_isPhase hq ((hl e).isLift hf) (id : Fin 2 → Fin 2)
  refine ⟨fun e => segInt (connForm Θ (l e)) (vertexPoint 0) (vertexPoint 1) - increment (φ e),
    fun ρ s hs => ?_⟩
  choose θ hθc hθs hθd using fun i : Fin 3 =>
    exists_gauge hΘ (hl (ρ.comap i.succAbove)) (hs.restrict i.succAbove)
  have ha := contDiff_connForm hΘ hs.1
  have hedge : ∀ i : Fin 3,
      segInt (connForm Θ s) (vertexPoint (i.succAbove 0)) (vertexPoint (i.succAbove 1)) =
        (segInt (connForm Θ (l (ρ.comap i.succAbove))) (vertexPoint 0) (vertexPoint 1) -
            increment (φ (ρ.comap i.succAbove))) +
          increment (φ (ρ.comap i.succAbove) + θ i) := by
    intro i
    rw [← affMap_vertexPoint i.succAbove 0, ← affMap_vertexPoint i.succAbove 1, ← segInt_pullForm,
      ← connForm_comp_affMap hs.1]
    rw [segInt_congr (contDiff_connForm hΘ (hl _).1)
      (contDiff_connForm hΘ (hs.restrict i.succAbove).1) (hθc i).continuousOn (hθd i)
      (vertexPoint_mem 0) (vertexPoint_mem 1)]
    simp only [increment, Pi.add_apply]
    ring
  have hphase : ∀ i : Fin 3, IsPhase hq (mapSimplex γ ρ) (f ∘ s) i.succAbove
      (φ (ρ.comap i.succAbove) + θ i) := by
    intro i
    refine ⟨(hφ _).1.add (hθc i).continuousOn, fun x hx => ?_⟩
    have h1 := (hφ (ρ.comap i.succAbove)).2 x hx
    rw [restrictSimplex_mapSimplex, SmoothSimplex.comap_id] at h1
    rw [restrictSimplex_mapSimplex, ← h1, Pi.add_apply, Circle.exp_add, mul_smul]
    refine congrArg (Circle.exp (φ (ρ.comap i.succAbove) x) • ·) ?_
    have h2 := hθs i x hx
    rw [Function.comp_apply] at h2
    show Circle.exp (θ i x) • f (s (affMap i.succAbove x)) = f (l _ (affMap id x))
    rw [h2, hfe, smul_inv_smul, show affMap (id : Fin 2 → Fin 2) x = x from ?_]
    rw [affMap, bary_eq, FunOnFinite.linearMap_id]
    exact funext fun j => by simp [baryLin, bary, Fin.tail]
  have hflux : triangleFlux (connForm Θ s) =
      circ (connForm Θ s) (vertexPoint 0) (vertexPoint 1) (vertexPoint 2) := by
    have h := triangleFlux_pullForm ha (id : Fin 3 → Fin 3)
    rwa [show pullForm (id : Fin 3 → Fin 3) (connForm Θ s) = connForm Θ s from ?_] at h
    rw [← connForm_comp_affMap hs.1]
    congr 1
    funext x
    show s (affMap id x) = s x
    rw [affMap, FunOnFinite.linearMap_id]
    exact congrArg s (funext fun j => by simp [bary, Fin.tail])
  have hw := windingNumber_spec hq (hs.isLift hf) hphase
  have h0 := hedge 0
  have h1 := hedge 1
  have h2 := hedge 2
  rw [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl] at h0
  rw [show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl] at h1
  rw [show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl] at h2
  rw [hflux, circ]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at hw ⊢
  linarith

/-- The terms of a tetrahedron do not depend on the lift. -/
theorem exists_gaugeTerm (hΘ : P.IsConnection (𝓡 1) IP hP Θ)
    (hb : letI : MulAction Circle P.E :=
        MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle Circle P.proj) :
    ∃ C : SmoothSimplex IX X 3 → ℝ, ∀ (τ : SmoothSimplex IX X 3) (s : (Fin 3 → ℝ) → P.E),
      IsSmoothLift (IP := IP) τ s →
        coneTerm (connForm Θ s) - backTerm (connForm Θ s) = C τ := by
  choose l hl using exists_isSmoothLift (hP := hP) hb (k := 3)
  refine ⟨fun τ => coneTerm (connForm Θ (l τ)) - backTerm (connForm Θ (l τ)), fun τ s hs => ?_⟩
  obtain ⟨θ, hθc, -, hθd⟩ := exists_gauge hΘ (hl τ) hs
  have ha := contDiff_connForm hΘ (hl τ).1
  have ha' := contDiff_connForm hΘ hs.1
  have hm : MeasurableSet (affineSimplex 3) ∧ MeasurableSet (affineSimplex 2) :=
    ⟨(AffineSimplex.isClosed 3).measurableSet, (AffineSimplex.isClosed 2).measurableSet⟩
  have h0 : (0 : Fin 3 → ℝ) ∈ affineSimplex 3 := by
    rw [← vertexPoint_zero]; exact vertexPoint_mem 0
  refine congrArg₂ (· - ·) (setIntegral_congr_fun hm.1 fun x hx => ?_)
    (setIntegral_congr_fun hm.2 fun x hx => ?_)
  · have hr := radial_congr ha ha' hθc.continuousOn hθd h0 hx
    have hc : ∀ v w, curl (radial (connForm Θ s) 0) x v w =
        curl (radial (connForm Θ (l τ)) 0) x v w := fun v w => by
      rw [curl_radial ha' 0, curl_radial ha 0]
      exact curl_congr ha ha' hθc.continuousOn hθd hx v w
    simp only [selfWedge, hr, hc]
  · have hx3 := affMap_mem (0 : Fin 4).succAbove hx
    simp only [circ_congr ha ha' hθc.continuousOn hθd (vertexPoint_mem 0) (vertexPoint_mem 1) hx3,
      curl_pullForm ha', curl_pullForm ha, curl_congr ha ha' hθc.continuousOn hθd hx3]

/-- The integral over a simplex of dimension four of a form that pulls back to the Chern–Weil form
of the level, along a smooth lift. -/
theorem integral_eq_squareIntegral (hΘ : P.IsConnection (𝓡 1) IP hP Θ)
    {Ω : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IX P.proj Ω =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) IP levelForm Θ)
    {σ : SmoothSimplex IX X 4} {s : (Fin 4 → ℝ) → P.E} (hs : IsSmoothLift (IP := IP) σ s) :
    σ.integral IX Ω = 1 / (4 * π ^ 2) * squareIntegral (connForm Θ s) := by
  rw [squareIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun (AffineSimplex.isClosed 4).measurableSet fun x hx => ?_
  refine (σ.integrand_eq Ω isOpen_univ (subset_univ _)
    (hP.contMDiff_proj.comp hs.1).contMDiffOn (fun y hy => (hs.2 y hy).symm) hx).trans ?_
  refine Eq.trans ?_ (chernWeilForm_lift hΘ hs.1 x)
  refine Eq.trans ?_ (DFunLike.congr_fun (congrFun hΩ (s x)) _)
  refine (pullback_apply _ Ω x _).trans (congrArg (Ω (P.proj (s x))) (funext fun j => ?_))
  exact mfderiv_comp_apply x (hP.contMDiff_proj.mdifferentiableAt (by simp))
    (hs.1.mdifferentiableAt (by simp)) _

omit [IsManifold IX ∞ X] in
/-- The winding numbers on the faces of a smooth tetrahedron balance. -/
theorem sum_windingNumber_mapSimplex (hq : IsPrincipalBundle Circle q)
    (τ : SmoothSimplex IX X 3) :
    ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) *
      (windingNumber hq (mapSimplex γ (τ.comap j.succAbove)) : ℝ) = 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_windingNumber_eq_zero hq (mapSimplex γ τ))
  simpa [restrictSimplex_mapSimplex] using h

/-- **The formula on chains.** The integral of the Chern–Weil form of the level is the square of
the winding number of the image plus a coboundary. -/
theorem exists_chainIntegral_eq (hΘ : P.IsConnection (𝓡 1) IP hP Θ)
    (hb : letI : MulAction Circle P.E :=
        MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle Circle P.proj)
    (hq : IsPrincipalBundle Circle q) (hf : ∀ p, q (f p) = γ (P.proj p))
    (hfe : ∀ (c : Circle) (p : P.E), f (MulOpposite.op c • p) = c⁻¹ • f p)
    {Ω : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IX P.proj Ω =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) IP levelForm Θ) :
    ∃ K : SmoothSimplex IX X 3 → ℝ, ∀ z : SmoothSimplex IX X 4 →₀ ℤ,
      chainIntegral IX Ω z =
        ((z.sum fun σ m => m *
          singularCochainMap ℤ ℤ 4 γ (windingSquare hq).1 σ.toSingular : ℤ) : ℝ) +
        Finsupp.linearCombination ℤ K (chainBoundary 3 z) := by
  obtain ⟨t, ht⟩ := exists_fluxPotential (γ := γ) hΘ hb hq hf hfe
  obtain ⟨C, hC⟩ := exists_gaugeTerm (IX := IX) hΘ hb
  set c : SmoothSimplex IX X 2 → ℝ := fun ρ => windingNumber hq (mapSimplex γ ρ) with hcdef
  set F : SmoothSimplex IX X 2 → ℝ := fun ρ =>
    2 * π * c ρ + ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * t (ρ.comap i.succAbove) with hFdef
  set K : SmoothSimplex IX X 3 → ℝ := fun τ => 1 / (4 * π ^ 2) *
    (C τ + (t (τ.comap ![0, 1]) * F (τ.comap ![1, 2, 3]) +
      2 * π * c (τ.comap ![0, 1, 2]) * t (τ.comap ![2, 3]))) with hKdef
  have hσ : ∀ σ : SmoothSimplex IX X 4, σ.integral IX Ω =
      (singularCochainMap ℤ ℤ 4 γ (windingSquare hq).1 σ.toSingular : ℝ) +
        ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * K (σ.comap i.succAbove) := by
    intro σ
    obtain ⟨s, hs⟩ := exists_isSmoothLift (hP := hP) hb σ
    have hface : ∀ i : Fin 5, coneTerm (pullForm i.succAbove (connForm Θ s)) -
        backTerm (pullForm i.succAbove (connForm Θ s)) = C (σ.comap i.succAbove) := fun i => by
      rw [← connForm_comp_affMap hs.1]
      exact hC _ _ (hs.restrict i.succAbove)
    have htri : ∀ h : Fin 3 → Fin 5,
        triangleFlux (pullForm h (connForm Θ s)) = F (σ.comap h) := fun h => by
      rw [← connForm_comp_affMap hs.1]
      exact ht _ _ (hs.restrict h)
    have hcocycle : (singularCochainMap ℤ ℤ 4 γ (windingSquare hq).1 σ.toSingular : ℝ) =
        c (σ.comap ![0, 1, 2]) * c (σ.comap ![2, 3, 4]) := by
      show ((windingNumber hq (restrictSimplex ![0, 1, 2] (mapSimplex γ σ)) *
        windingNumber hq (restrictSimplex ![2, 3, 4] (mapSimplex γ σ)) : ℤ) : ℝ) = _
      rw [restrictSimplex_mapSimplex, restrictSimplex_mapSimplex, Int.cast_mul]
    have hA := sum_windingNumber_mapSimplex (γ := γ) hq (σ.comap ![0, 1, 2, 3])
    have hB := sum_windingNumber_mapSimplex (γ := γ) hq (σ.comap ![1, 2, 3, 4])
    rw [integral_eq_squareIntegral hΘ hΩ hs, squareIntegral_eq (contDiff_connForm hΘ hs.1),
      ← Finset.sum_sub_distrib, htri, htri, hcocycle]
    simp only [← mul_sub, hface]
    simp only [hKdef, hFdef, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five,
      SmoothSimplex.comap_comap] at hA hB ⊢
    obtain ⟨T, hT⟩ : ∃ T : Fin 5 → Fin 5 → ℝ, ∀ h : Fin 2 → Fin 5,
        t (σ.comap h) = T (h 0) (h 1) :=
      ⟨fun a b => t (σ.comap ![a, b]), fun h => congrArg (fun g => t (σ.comap g))
        (funext fun j => by fin_cases j <;> rfl)⟩
    obtain ⟨W, hW⟩ : ∃ W : Fin 5 → Fin 5 → Fin 5 → ℝ, ∀ h : Fin 3 → Fin 5,
        (windingNumber hq (mapSimplex γ (σ.comap h)) : ℝ) = W (h 0) (h 1) (h 2) :=
      ⟨fun a b d => windingNumber hq (mapSimplex γ (σ.comap ![a, b, d])),
        fun h => congrArg (fun g => (windingNumber hq (mapSimplex γ (σ.comap g)) : ℝ))
          (funext fun j => by fin_cases j <;> rfl)⟩
    simp only [hcdef, hT, hW, Function.comp_apply] at hA hB ⊢
    simp [Fin.succAbove] at hA hB ⊢
    have h4 : (π ^ 2)⁻¹ * 4⁻¹ * (4 * π ^ 2) = 1 := by field_simp
    linear_combination (-(2 * π * ((π ^ 2)⁻¹ * 4⁻¹) * T 3 4)) * hA +
      (2 * π * ((π ^ 2)⁻¹ * 4⁻¹) * T 0 1) * hB + W 0 1 2 * W 2 3 4 * h4
  refine ⟨K, fun z => ?_⟩
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, map_add, map_add, hu, hv, Finsupp.sum_add_index' (by simp) (by intros; ring)]
    push_cast
    ring
  | single σ n =>
    rw [chainIntegral, Finsupp.linearCombination_single, Finsupp.sum_single_index (by simp), hσ,
      ← Finsupp.smul_single_one σ n, map_smul, chainBoundary_single, map_smul, map_sum]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]

end CircleLevel
