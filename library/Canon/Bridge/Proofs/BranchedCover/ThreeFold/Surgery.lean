/-
Surgery on a link in symmetric position as a filling of the tubes with twists.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.BoxToSpace
import Canon.Lemmas.BranchedCover.ThreeFold.TubeSheets
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes

/-!
# Surgery on a link in symmetric position

A framed link isotopic to the image in space of a lifted link may be moved onto that image.  The
tubes of the lifted link, read in space, are tubes of the image, and turning their discs changes
their framings by every integer.  So with suitable turns the manifold presented by the framed link
is the filling of these tubes.

## Main definitions

* `BranchedCover.LiftedLink.Tubes.spaceTube`: the tubes in space.

## Main results

* `BranchedCover.LiftedLink.Tubes.isOpenTubeFamily_spaceTube`
* `BranchedCover.LiftedLink.Tubes.exists_hasTubeFramings`
* `BranchedCover.LiftedLink.Tubes.exists_isOpenFilling`
-/

open Set Function Topology Canon
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace Canon.Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Turning the discs of tubes any numbers of times gives tubes. -/
theorem turn (h : L.IsOpenTubeFamily τ) (k : Fin L.numComponents → ℤ) :
    L.IsOpenTubeFamily fun i p => τ i (p.1, p.2 * unitPoint (k i * p.1)) := by
  have hs : ∀ c : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, p.2 * unitPoint (c * p.1)) := fun c =>
    contDiff_fst.prodMk
      (contDiff_snd.mul (contDiff_unitPoint.comp (contDiff_const.mul contDiff_fst)))
  refine ⟨fun i => (h.smooth i).comp (hs _), fun i t z => ?_, fun i p => ?_,
    fun i j p q e => ?_, fun i t => by simp [h.core]⟩
  · show τ i (t + 1, _) = _
    rw [h.periodic, mul_add, mul_one, unitPoint_add,
      show unitPoint ((k i : ℤ) : ℝ) = 1 by
        rw [unitPoint, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow,
          Circle.coe_one], mul_one]
  · set A : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, p.2 * unitPoint ((k i : ℝ) * p.1))
    set B : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, p.2 * unitPoint (-(k i : ℝ) * p.1))
    have hBA : B ∘ A = id := funext fun p => by simp [A, B, mul_assoc, unitPoint]
    have hd := ((hs (-(k i : ℝ))).differentiable (by simp) (A p)).hasFDerivAt.comp p
      ((hs (k i)).differentiable (by simp) p).hasFDerivAt
    rw [show (fun p : ℝ × ℂ => (p.1, p.2 * unitPoint (-(k i : ℝ) * p.1))) ∘ A = id from hBA] at hd
    have hinj : Injective (fderiv ℝ A p) := fun a b hab => by
      simpa using (DFunLike.congr_fun ((hasFDerivAt_id p).unique hd) a).trans
        ((congrArg _ hab).trans (DFunLike.congr_fun ((hasFDerivAt_id p).unique hd) b).symm)
    show Bijective (fderiv ℝ (τ i ∘ A) p)
    rw [fderiv_comp p ((h.smooth i).differentiable (by simp) _)
      ((hs (k i)).differentiable (by simp) p)]
    exact (h.deriv_bijective i _).comp ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ A p).toLinearMap)).1 hinj⟩
  · obtain ⟨rfl, hz, m, hm⟩ := h.eq_imp i j _ _ e
    refine ⟨rfl, ?_, m, hm⟩
    simp only at hm hz
    rw [hm, mul_add, unitPoint_add, show unitPoint ((k i : ℝ) * m) = 1 by
      rw [unitPoint, ← Int.cast_mul, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul,
        Circle.exp_two_pi, one_zpow, Circle.coe_one], mul_one] at hz
    exact mul_right_cancel₀ (Circle.coe_ne_zero _) hz

end Canon.Link.IsOpenTubeFamily

namespace BranchedCover.LiftedLink.Tubes

variable {L : LiftedLink} (T : L.Tubes) {ρ : ℝ}

variable {T}

/-- A thin tube of a good radius lies in the box. -/
theorem IsGoodRadius.map_squeeze_mem (hρ : T.IsGoodRadius ρ) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : T.map i (p.1, squeeze ρ p.2) ∈ coordBox :=
  have h := hρ.mem_box i (p.1, squeeze ρ p.2) (norm_squeeze_lt hρ.pos _).le
  ⟨h.1, h.2⟩

variable (T) in
/-- The tube of radius `ρ` in space. -/
def spaceTube (ρ : ℝ) (i : Fin L.numComponents) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  boxToSpace (T.map i (p.1, squeeze ρ p.2))

/-- The turned tubes in space give those in the sphere. -/
theorem IsGoodRadius.toSphereThree_spaceTube (hρ : T.IsGoodRadius ρ)
    (n : Fin L.numComponents → ℤ) (i : Fin L.numComponents) (p : ℝ × ℂ) :
    toSphereThree (T.spaceTube ρ i (p.1, p.2 * Canon.unitPoint (n i * p.1))) =
      T.sphereTube ρ n i p := by
  rw [spaceTube, toSphereThree_boxToSpace (hρ.map_squeeze_mem i _), Tubes.sphereTube]
  congr 3
  rw [squeeze_eq hρ.pos, norm_mul, Canon.unitPoint, Circle.norm_coe, mul_one, Complex.real_smul,
    Circle.coe_exp, div_eq_mul_inv, ← mul_assoc]
  congr 2
  push_cast
  ring

variable {L₁ : Canon.Link} (e : Fin L.numComponents ≃ Fin L₁.numComponents)

/-- The tubes in space are tubes of the image of the lifted link. -/
theorem isOpenTubeFamily_spaceTube (hρ : T.IsGoodRadius ρ)
    (hcurve : ∀ i t, L₁.curve (e i) t = boxToSpace (L.curve i t)) :
    L₁.IsOpenTubeFamily fun j => T.spaceTube ρ (e.symm j) := by
  have hmap : ∀ i, ContDiff ℝ ∞ (T.map i) := T.contDiff_map
  have hsq : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, squeeze ρ p.2) :=
    contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  refine ⟨fun j => contDiffOn_boxToSpace.comp_contDiff ((hmap _).comp hsq)
      (hρ.map_squeeze_mem _), fun j t z => congrArg boxToSpace ?_, fun j p => ?_,
    fun i j p q h => ?_, fun j t => ?_⟩
  · simpa using T.map_add_intCast (e.symm j) t 1 (squeeze ρ z)
  · have hb := bijective_differential (isLocalDiffeomorphAt_squeeze hρ.pos p) (by simp)
    rw [differential, mfderiv_eq_fderiv] at hb
    show Bijective (fderiv ℝ (boxToSpace ∘ T.map (e.symm j) ∘
      fun q : ℝ × ℂ => (q.1, squeeze ρ q.2)) p)
    rw [fderiv_comp p (differentiableAt_boxToSpace (hρ.map_squeeze_mem _ p))
        (((hmap _).comp hsq).differentiable (by simp) p),
      fderiv_comp p ((hmap _).differentiable (by simp) _) (hsq.differentiable (by simp) p)]
    exact (bijective_fderiv_boxToSpace (hρ.map_squeeze_mem _ p)).comp
      ((hρ.deriv_bijective _ _ (norm_squeeze_lt hρ.pos _).le).comp hb)
  · obtain ⟨hij, hz, hk⟩ := hρ.map_eq_imp (norm_squeeze_lt hρ.pos _).le
      (norm_squeeze_lt hρ.pos _).le
      (injOn_boxToSpace (hρ.map_squeeze_mem _ p) (hρ.map_squeeze_mem _ q) h)
    exact ⟨e.symm.injective hij, squeeze_injective hz, hk⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    simp [spaceTube, hcurve, Canon.squeeze_zero]

/-- The turns of the tubes of a good radius realise all framings. -/
theorem exists_hasTubeFramings (hρ : T.IsGoodRadius ρ)
    (hcurve : ∀ i t, L₁.curve (e i) t = boxToSpace (L.curve i t))
    (f : Fin L₁.numComponents → ℤ) :
    ∃ n : Fin L.numComponents → ℤ, L₁.HasTubeFramings
      (fun j p => T.spaceTube ρ (e.symm j)
        (p.1, p.2 * Canon.unitPoint (n (e.symm j) * p.1))) f := by
  classical
  have hτ := isOpenTubeFamily_spaceTube e hρ hcurve
  set τ : Fin L₁.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun j =>
    T.spaceTube ρ (e.symm j)
  -- conjugated where negative
  let r : Fin L₁.numComponents → Bool := fun j => decide ¬IsOrientedTube
    (ManifoldOrientation.sphere 3) (coreCircle (Link.IsOpenTubeFamily.sphereTube τ j))
    (Link.IsOpenTubeFamily.sphereTube τ j)
  let τ' : Fin L₁.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun j p =>
    τ j (p.1, if r j then conj p.2 else p.2)
  have hτ' : L₁.IsOpenTubeFamily τ' := hτ.conjDiscs r
  have ho : ∀ j, IsOrientedTube (ManifoldOrientation.sphere 3)
      (coreCircle (Link.IsOpenTubeFamily.sphereTube τ' j))
      (Link.IsOpenTubeFamily.sphereTube τ' j) := by
    intro j
    by_cases hr : r j
    · have e₁ : Link.IsOpenTubeFamily.sphereTube τ' j =
          Link.IsOpenTubeFamily.sphereTube τ j ∘ discConj := funext fun q => by
        simp [Link.IsOpenTubeFamily.sphereTube, Link.onSolidTorus, τ', hr]; rfl
      have e₂ : coreCircle (Link.IsOpenTubeFamily.sphereTube τ j ∘ discConj) =
          coreCircle (Link.IsOpenTubeFamily.sphereTube τ j) :=
        congrArg Set.range (funext fun z => congrArg (Link.IsOpenTubeFamily.sphereTube τ j)
          (Prod.ext rfl (_root_.map_zero Complex.conjCLE)))
      rw [e₁, e₂]
      exact (isOrientedTube_or_discConj (hτ.isOpenEmbedding_sphereTube j)
        (hτ.isLocalDiffeomorph_sphereTube j) rfl).resolve_left (of_decide_eq_true hr)
    · have e₁ : Link.IsOpenTubeFamily.sphereTube τ' j = Link.IsOpenTubeFamily.sphereTube τ j :=
        funext fun q => by simp [Link.IsOpenTubeFamily.sphereTube, Link.onSolidTorus, τ', hr]
      rw [e₁]
      exact not_not.1 (of_decide_eq_false (Bool.eq_false_iff.2 hr))
  have hl : ∀ j, AreDisjointLoops (fun t => τ j (t, 1)) (L₁.curve j) := fun j => by
    simpa using (hτ.areDisjointLoops j (c := 1) one_ne_zero).symm
  let n : Fin L.numComponents → ℤ := fun i =>
    (if r (e i) then -1 else 1) * (f (e i) - Canon.linkingNumber (hl (e i)))
  refine ⟨n, hτ.turn fun j => n (e.symm j), fun j => ?_⟩
  have e₁ : (fun t => τ j (t, 1 * Canon.unitPoint (n (e.symm j) * t))) =
      fun t => τ' j (t, Canon.unitPoint (((if r j then -n (e.symm j) else n (e.symm j) : ℤ) : ℝ) *
        t)) := funext fun t => by
    show τ j _ = τ j _
    by_cases hr : r j <;>
      simp [hr, Canon.unitPoint, ← Complex.exp_conj, Complex.conj_ofNat, Complex.exp_neg]
  have e₂ : (fun t => τ' j (t, 1)) = fun t => τ j (t, 1) := funext fun t => by simp [τ']
  have hd := hτ'.areDisjointLoops_turned j j (if r j then -n (e.symm j) else n (e.symm j))
  have hl' : AreDisjointLoops (fun t => τ' j (t, 1)) (L₁.curve j) := e₂.symm ▸ hl j
  have key := hτ'.linkingNumber_turned j (ho j) _ j hd hl'
  have cast : ∀ {γ δ δ' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : AreDisjointLoops γ δ)
      (h' : AreDisjointLoops γ δ'), δ = δ' → Canon.linkingNumber h = Canon.linkingNumber h' :=
    fun h h' he => by subst he; rfl
  have hd' : AreDisjointLoops (L₁.curve j)
      (fun t => τ j (t, 1 * Canon.unitPoint (n (e.symm j) * t))) := e₁.symm ▸ hd.symm
  refine ⟨hd', ?_⟩
  rw [cast hd' hd.symm e₁, linkingNumber_comm hd, key, if_pos rfl]
  have : Canon.linkingNumber hl' = Canon.linkingNumber (hl j) := by congr 1
  rw [this]
  simp only [n, Equiv.apply_symm_apply]
  cases r j <;> simp

/-- **Surgery on a link in symmetric position.**  A manifold presented by a framed link isotopic
to the image in space of a lifted link is, for suitable turns, the filling of the tubes of the
lifted link of any good radius. -/
theorem exists_isOpenFilling (hρ : T.IsGoodRadius ρ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {G : SpatialFramedLink} (hG : G.IsSurgeryPresentation o)
    (hcurve : ∀ i t, L₁.curve (e i) t = boxToSpace (L.curve i t))
    (hiso : G.toLink.IsIsotopicUnoriented L₁) :
    ∃ (n : Fin L.numComponents → ℤ) (ψ : SphereThree → M)
      (σ : Fin L.numComponents → ℝ × ℂ → M), IsOpenFilling (T.sphereTube ρ n) ψ σ := by
  obtain ⟨r, hr⟩ := hiso
  obtain ⟨F, rfl, hF⟩ :=
    SpatialFramedLink.exists_isIsotopic_toLink_eq (G.reverseComponents r) hr
  have hFG : G.IsIsotopicUnoriented F := ⟨r, hF⟩
  obtain ⟨n, hn⟩ := exists_hasTubeFramings e hρ hcurve F.framingNumber
  obtain ⟨ψ, σ, g⟩ := (hG.of_isIsotopicUnoriented hFG.symm).exists_gluing_along hn
  refine ⟨n, ψ, fun i => σ (e i), ?_⟩
  have hcore : (⋃ i, range fun t => T.sphereTube ρ n i (t, 0)) = F.toLink.sphereImage := by
    rw [Link.sphereImage, Link.image, image_iUnion]
    refine (e.surjective.iUnion_comp _).symm.trans (iUnion_congr fun i => ?_) |>.symm
    rw [← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [← hρ.toSphereThree_spaceTube, comp_apply, ← g.tubes.core (e i) t]
    simp
  refine ⟨?_, fun i => ?_, fun i => g.solid_periodic _, fun i t u x hx => ?_,
    fun i j s t h => ?_, fun i t => ?_, fun x => ?_⟩
  · rw [hcore]
    have hloc : IsLocalHomeomorph (F.toLink.sphereImageᶜ.domRestrict ψ) := by
      have ho : IsOpen F.toLink.sphereImageᶜ := F.toLink.isClosed_sphereImage.isOpen_compl
      have hψ : IsLocalHomeomorphOn ψ F.toLink.sphereImageᶜ :=
        IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
          fun q => g.exterior_localDiffeomorph q.1 q.2
      exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
        (hψ.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
          fun x _ => x.2)
    exact hloc.isOpenEmbedding_of_injective (injOn_iff_injective.1 g.exterior_injective)
  · exact IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓘(ℝ, ℝ × ℂ)) (J := 𝓡 3) (n := ∞)
      (g.solid_localDiffeomorph (e i))
  · have hu : ∀ a : ℝ, Complex.exp ((2 * Real.pi * a : ℝ) * Complex.I) = Canon.unitPoint a :=
      fun a => (Circle.coe_exp _).symm
    rw [hu, hu, g.gluing _ _ _ _ hx]
    simp only [Equiv.symm_apply_apply]
    rw [← hρ.toSphereThree_spaceTube n i (u, (x : ℂ) * Canon.unitPoint t)]
  · obtain ⟨hij, hk⟩ := g.core_eq_imp _ _ s t h
    exact ⟨e.injective hij, hk⟩
  · rw [hcore]
    exact g.core_notMem _ t
  · rw [hcore]
    refine (g.cover x).imp id fun ⟨j, t, ht⟩ => ⟨e.symm j, t, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ht

end BranchedCover.LiftedLink.Tubes
