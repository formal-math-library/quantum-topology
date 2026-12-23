import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Link.SpaceComplementClasses
import Canon.Other.Proofs.Lemmas.Manifold.Link.SublinkCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldWinding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking

/-!
# Cycles in the complement of a link against the knots that link a component once

For a link of period `2π` in space and one of its components, the value of the linking cocycle on
a cycle of the complement is the only multiple of a knot linking that component once that is
homologous to the cycle off the component.

## Main results

* `Export.CycleLinking.exists_link_linkingNumber_eq_one`
* `Export.CycleLinking.exists_boundary_eq`
* `Export.CycleLinking.eq_evalChain`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Real

namespace Export.CycleLinking

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- Every component of a link is linked once by some knot. -/
theorem exists_link_linkingNumber_eq_one (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (j : Fin n) : ∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, P 0 t = L j t) ∧ P.linkingNumber 0 1 = 1 := by
  obtain ⟨τ, hτ⟩ := L.toPeriodOne.exists_isOpenTubeFamily
  obtain ⟨σ, hσ, hlk⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ h : Canon.AreDisjointLoops (fun t => τ j (0, Canon.unitPoint (σ * t)))
        (L.toPeriodOne.curve j), Canon.linkingNumber h = 1 := by
    have hd := hτ.areDisjointLoops_tubeMeridian j j
    have hb : Bijective (Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) 0) := by
      rw [Canon.differential, mfderiv_eq_fderiv]
      exact hτ.deriv_bijective j 0
    rcases Canon.preservesOrientationAt_or_neg (o := Canon.SolidTorus.coverManifoldOrientation)
      (o' := Canon.standardOrientation 3) hb with hp | hp
    · exact ⟨1, .inl rfl, by simpa using ⟨hd, (hτ.linkingNumber_tubeMeridian_of_positive hp
        hd).trans (if_pos rfl)⟩⟩
    · have hd' := hd.symm.comp_neg_right.symm
      have h1 : Canon.linkingNumber hd' = 1 := by
        rw [Canon.linkingNumber_comm hd.symm.comp_neg_right,
          Canon.linkingNumber_comp_neg_right hd.symm, Canon.linkingNumber_comm hd,
          hτ.linkingNumber_tubeMeridian_of_negative hp hd]
        simp
      exact ⟨-1, .inr rfl, by simpa using ⟨hd', h1⟩⟩
  obtain ⟨hd, hlk⟩ := hlk
  let μ : ℝ → E3 := fun t => τ j (0, Canon.unitPoint (σ * ((2 * π)⁻¹ * t)))
  have hpi : (2 * π) ≠ 0 := by positivity
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hμd : ContDiff ℝ ∞ μ := (hτ.smooth j).comp (contDiff_const.prodMk
    (Canon.contDiff_unitPoint.comp (contDiff_const.mul (contDiff_const.mul contDiff_id))))
  have hμp : Periodic μ (2 * π) := fun t => by
    simp only [μ, mul_add, inv_mul_cancel₀ hpi]
    rcases hσ with rfl | rfl
    · simp [Canon.unitPoint, mul_add, Circle.exp_add]
    · simp [Canon.unitPoint, mul_add, Circle.exp_add, Circle.exp_neg]
  have hμ0 : ∀ t, deriv μ t ≠ 0 := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => σ * ((2 * π)⁻¹ * t)) (σ * (2 * π)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * π)⁻¹).const_mul σ
    have h2 : HasDerivAt μ _ t :=
      ((hτ.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk ((Canon.hasDerivAt_unitPoint _).scomp t h1))
    rw [h2.deriv]
    intro h0
    have := congrArg Prod.snd ((hτ.deriv_bijective j _).1 (h0.trans (map_zero _).symm))
    simp [hσ0, Real.pi_ne_zero, Canon.unitPoint] at this
  have hne : ∀ s t, L j s ≠ μ t := fun s t e => by
    refine hd.apply_ne ((2 * π)⁻¹ * t) ((2 * π)⁻¹ * s) ?_
    simp only [Knot.Link.toPeriodOne_curve, mul_inv_cancel_left₀ hpi]
    exact e.symm
  have hinj : ∀ s t, μ s = μ t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t e => by
    obtain ⟨-, hz, -⟩ := hτ.eq_imp j j _ _ e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext hz)
    field_simp at hk
    rcases hσ with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  refine ⟨Knot.Link.ofContDiff ![L j, μ] (Fin.forall_fin_two.2 ⟨L.contDiff j, hμd⟩)
    (Fin.forall_fin_two.2 ⟨L.periodic j, hμp⟩) (Fin.forall_fin_two.2 ⟨L.deriv_ne_zero j, hμ0⟩)
    ?_, fun t => rfl, ?_⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s t e => ⟨rfl, ?_⟩,
      fun s t e => absurd e (hne s t)⟩,
      Fin.forall_fin_two.2 ⟨fun s t e => absurd e.symm (hne t s), fun s t e => ⟨rfl, hinj s t e⟩⟩⟩
    exact (L.injective e).2
  · rw [Knot.Link.linkingNumber, if_neg (by decide : (0 : Fin 2) ≠ 1), ← hlk,
      ← Canon.linkingNumber_comm hd, Knot.linkingNumber_eq_curveLinkingNumber]
    refine congrArg₂ Knot.curveLinkingNumber (funext fun t => ?_) (funext fun t => rfl)
    show L j t = L j (2 * π * ((2 * π)⁻¹ * t))
    rw [mul_inv_cancel_left₀ hpi]

/-- The second component of a two-component link, once round, as a singular simplex. -/
def secondLoop (P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    Canon.SingularSimplex E3 1 :=
  ⟨fun s => P 1 (2 * π * s.1 1), (P.contDiff 1).continuous.comp
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- A linking cocycle of a sublink agrees with that of the link on cycles. -/
theorem evalChain_sublink {L L' : Canon.Link} (ι : Fin L.numComponents → Fin L'.numComponents)
    (hι : ∀ i, L'.curve (ι i) = L.curve i) (i : Fin L.numComponents)
    {z : Canon.singularChains ↥(L'.sphereImage)ᶜ 1}
    (hz : Canon.singularBoundary _ 0 z = 0) :
    Canon.evalChain (L'.linkingCocycle (ι i)) z =
      Canon.evalChain (L.linkingCocycle i)
        (Canon.pushChain (Canon.Link.sublinkInclusion ι hι) 1 z) := by
  obtain ⟨φ, hφ⟩ := Canon.Link.exists_potential_linkingCocycle_sublink ι hι i
  have h : ∀ c : Canon.singularChains ↥(L'.sphereImage)ᶜ 1,
      Canon.evalChain (L'.linkingCocycle (ι i)) c =
        Canon.evalChain (L.linkingCocycle i)
          (Canon.pushChain (Canon.Link.sublinkInclusion ι hι) 1 c) +
          Canon.evalChain (fun s : Canon.SingularSimplex ↥(L'.sphereImage)ᶜ 0 =>
            φ (s (stdSimplex.vertex 0))) (Canon.singularBoundary _ 0 c) := by
    refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
      (f := Canon.evalChain (L'.linkingCocycle (ι i)))
      (g := (Canon.evalChain (L.linkingCocycle i)).comp (Canon.pushChain _ 1) +
        (Canon.evalChain _).comp (Canon.singularBoundary _ 0)) fun s => ?_)
    obtain ⟨γ, rfl⟩ : ∃ γ : C(unitInterval, ↥(L'.sphereImage)ᶜ), Canon.pathSimplex γ = s :=
      ⟨s.comp ⟨_, stdSimplexHomeomorphUnitInterval.symm.continuous⟩, ContinuousMap.ext fun t =>
        congrArg s (stdSimplexHomeomorphUnitInterval.symm_apply_apply t)⟩
    let p : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
    have e := hφ p
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      Canon.pushChain_toChain, Canon.evalChain_toChain, Canon.evalChain_toChain,
      Canon.singularBoundary_pathSimplex, map_sub, Canon.evalChain_toChain,
      Canon.evalChain_toChain]
    exact e
  rw [h z, hz, map_zero, add_zero]

variable (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j : Fin n)

/-- The image of a component read in period one is the range of the component. -/
theorem image_component : (L.component j).toPeriodOne.image = range (L j) :=
  (Knot.Link.image_toPeriodOne _).trans
    (show (⋃ _ : Fin 1, range (L j)) = range (L j) from iUnion_const _)

/-- The complement of a component read in period one is that of the range of the component. -/
theorem complement_component : (L.component j).toPeriodOne.complement = (range (L j))ᶜ :=
  congrArg compl (image_component L j)

/-- The complement of the link lies in that of a component. -/
def complementInclusion :
    C(↥L.toPeriodOne.complement, ↥(L.component j).toPeriodOne.complement) :=
  ⟨fun x => ⟨x.1, fun h => x.2 (by
    rw [image_component] at h
    obtain ⟨s, hs⟩ := h
    exact mem_iUnion.2 ⟨j, s / (2 * π), by
      simpa [mul_div_cancel₀ _ (show (2 * π) ≠ 0 by positivity)] using hs⟩)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The value of the cocycle of the component alone is that of the cocycle of the link. -/
theorem evalChain_component {y : Canon.singularChains ↥L.toPeriodOne.complement 1}
    (hy : Canon.singularBoundary _ 0 y = 0) :
    Canon.evalChain ((L.component j).toPeriodOne.linkingCocycle (0 : Fin 1))
        (Canon.pushChain (L.component j).toPeriodOne.complementMap 1
          (Canon.pushChain (complementInclusion L j) 1 y)) =
      Canon.evalChain (L.toPeriodOne.linkingCocycle j)
        (Canon.pushChain L.toPeriodOne.complementMap 1 y) := by
  let ι : Fin (L.component j).toPeriodOne.numComponents → Fin L.toPeriodOne.numComponents :=
    fun _ => j
  have hι : ∀ i, L.toPeriodOne.curve (ι i) = (L.component j).toPeriodOne.curve i := fun i => rfl
  refine Eq.trans ?_ (evalChain_sublink ι hι (0 : Fin 1) ?_).symm
  · rw [← Canon.pushChain_comp, ← Canon.pushChain_comp]
    rfl
  · rw [← Canon.pushChain_singularBoundary, hy, map_zero]

variable {P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}

/-- The second component of a link whose first is the component `j` misses that component. -/
theorem second_mem (hP : ∀ t, P 0 t = L j t) (t : ℝ) :
    P 1 t ∈ (L.component j).toPeriodOne.complement := by
  rw [complement_component]
  rintro ⟨u, hu⟩
  exact P.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) u _ ((hP u).trans hu)

/-- The second component as a loop of the complement of the first. -/
def componentLoop (hP : ∀ t, P 0 t = L j t) :
    C(unitInterval, ↥(L.component j).toPeriodOne.complement) :=
  ⟨fun t => ⟨P 1 (2 * π * t), second_mem L j hP _⟩, ((P.contDiff 1).continuous.comp
    (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩

/-- Pushed into space the loop is the simplex of the second component. -/
theorem pushChain_componentLoop (hP : ∀ t, P 0 t = L j t) :
    Canon.pushChain (Canon.subtypeInclusion (L.component j).toPeriodOne.complement) 1
        (Canon.pathSimplex (componentLoop L j hP)).toChain = (secondLoop P).toChain := by
  rw [Canon.pushChain_toChain]
  rfl

/-- The cocycle of the component takes the linking number on the loop. -/
theorem evalChain_componentLoop (hP : ∀ t, P 0 t = L j t) (h1 : P.linkingNumber 0 1 = 1) :
    Canon.evalChain ((L.component j).toPeriodOne.linkingCocycle (0 : Fin 1))
      (Canon.pushChain (L.component j).toPeriodOne.complementMap 1
        (Canon.pathSimplex (componentLoop L j hP)).toChain) = 1 := by
  have hne : ∀ s t, P 1 s ≠ L j t := fun s t e =>
    P.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) t s ((hP t).trans e.symm)
  have hd : Canon.AreDisjointLoops (fun t => P 1 (2 * π * t))
      ((L.component j).toPeriodOne.curve (0 : Fin 1)) :=
    Knot.areDisjointLoops_comp_two_pi ((P.contDiff 1).of_le (by simp))
      ((L.contDiff j).of_le (by simp)) (P.periodic 1) (L.periodic j) hne
  rw [Canon.pushChain_toChain, Canon.evalChain_toChain]
  refine ((L.component j).toPeriodOne.linkingCocycle_eq_linkingNumber (0 : Fin 1)
    ((L.component j).toPeriodOne.complementMap.comp (componentLoop L j hP)) hd fun t => rfl).trans
    ?_
  rw [← Canon.linkingNumber_comm hd, ← h1, Knot.Link.linkingNumber,
    if_neg (by decide : (0 : Fin 2) ≠ 1), funext hP]
  exact Knot.linkingNumber_comp_two_pi ((L.contDiff j).of_le (by simp))
    ((P.contDiff 1).of_le (by simp)) (L.periodic j) (P.periodic 1)
    (fun s t => (hne t s).symm) _

variable {y : Canon.singularChains ↥L.toPeriodOne.complement 1}

/-- A cycle of the complement is homologous off a component to its linking value times a knot
linking that component once. -/
theorem exists_boundary_eq (hP : ∀ t, P 0 t = L j t) (h1 : P.linkingNumber 0 1 = 1)
    (hy : Canon.singularBoundary _ 0 y = 0) :
    ∃ T ∈ Canon.chainsWithin (range (L j))ᶜ 2, Canon.singularBoundary E3 1 T =
      Canon.pushChain (Canon.subtypeInclusion L.toPeriodOne.complement) 1 y -
        Canon.evalChain (L.toPeriodOne.linkingCocycle j)
          (Canon.pushChain L.toPeriodOne.complementMap 1 y) • (secondLoop P).toChain := by
  set m := Canon.evalChain (L.toPeriodOne.linkingCocycle j)
    (Canon.pushChain L.toPeriodOne.complementMap 1 y)
  set O := (L.component j).toPeriodOne
  set l := Canon.pathSimplex (componentLoop L j hP)
  have hl : Canon.singularBoundary _ 0 l.toChain = 0 := by
    rw [Canon.singularBoundary_pathSimplex, sub_eq_zero]
    refine congrArg (fun x => Canon.SingularSimplex.toChain
      (ContinuousMap.const _ x : Canon.SingularSimplex _ 0)) (Subtype.ext ?_)
    simpa [componentLoop] using P.periodic 1 0
  obtain ⟨T, hT⟩ := O.exists_boundary_eq_of_linkingCocycle_complementMap_eq_zero
    (z := Canon.pushChain (complementInclusion L j) 1 y - m • l.toChain)
    (by rw [map_sub, map_zsmul, ← Canon.pushChain_singularBoundary, hy, hl, map_zero, sub_eq_zero]
        exact (zsmul_zero m).symm)
    (Fin.forall_fin_one.2 (by
      rw [map_sub, map_sub, map_zsmul, map_zsmul, evalChain_component L j hy,
        evalChain_componentLoop L j hP h1, smul_eq_mul, mul_one, sub_self]))
  refine ⟨Canon.pushChain (Canon.subtypeInclusion O.complement) 2 T, ?_, ?_⟩
  · exact complement_component L j ▸ Canon.pushChain_mem _ (fun x => x.2) T
  · rw [← Canon.pushChain_singularBoundary, hT, map_sub, map_zsmul, ← Canon.pushChain_comp,
      pushChain_componentLoop]
    rfl

/-- The multiple of a knot linking a component once that is homologous to a cycle off that
component is the linking value of the cycle. -/
theorem eq_evalChain (hP : ∀ t, P 0 t = L j t) (h1 : P.linkingNumber 0 1 = 1)
    (hy : Canon.singularBoundary _ 0 y = 0) {m : ℤ} {T : Canon.singularChains E3 2}
    (hT : T ∈ Canon.chainsWithin (range (L j))ᶜ 2)
    (hb : Canon.singularBoundary E3 1 T =
      Canon.pushChain (Canon.subtypeInclusion L.toPeriodOne.complement) 1 y -
        m • (secondLoop P).toChain) :
    m = Canon.evalChain (L.toPeriodOne.linkingCocycle j)
      (Canon.pushChain L.toPeriodOne.complementMap 1 y) := by
  set O := (L.component j).toPeriodOne
  rw [← complement_component L j] at hT
  obtain ⟨T', rfl⟩ := Canon.exists_pushChain_eq hT
  set l := Canon.pathSimplex (componentLoop L j hP)
  have hb' : Canon.singularBoundary _ 1 T' =
      Canon.pushChain (complementInclusion L j) 1 y - m • l.toChain := by
    refine (Canon.singularBoundary_pushChain_eq_iff _ _).1 (hb.trans ?_)
    rw [map_sub, map_zsmul, ← Canon.pushChain_comp, pushChain_componentLoop]
    rfl
  have h := O.evalChain_linkingCocycle_boundary (0 : Fin 1)
    (Canon.pushChain O.complementMap 2 T')
  rw [← Canon.pushChain_singularBoundary, hb', map_sub, map_sub, map_zsmul, map_zsmul,
    evalChain_component L j hy, evalChain_componentLoop L j hP h1, smul_eq_mul, mul_one,
    sub_eq_zero] at h
  exact h.symm

end Export.CycleLinking

end
