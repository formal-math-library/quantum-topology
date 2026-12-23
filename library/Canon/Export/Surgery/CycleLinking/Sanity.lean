/-
Tests of linking numbers of cycles with knots.
-/
import Canon.Export.Surgery.CycleLinking
import Canon.Knot.Standard
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CGP.Keychain.GluingClass
import Canon.Lemmas.FiniteGauge.ConstantSimplexPhase
import Canon.Lemmas.GroupHomology.SingularTwo
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests for `Export.IsCycleLinkingNumber`

* a knot linking `K` once, as a chain, has linking number `1` with `K`, and so has no other; its
  multiples have the multiples; the zero chain has `0`;
* the second circle of the Hopf link `t ↦ (1 + cos t, 0, sin t)` has linking number `-1` with the
  unit circle of the plane, and not `1`;
* the linking number is unique, a chain with a linking number is a cycle of the complement;
  a chain through the knot has none.
-/

namespace Export.CycleLinkingTests

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold unitInterval

noncomputable section

/-- The inclusion of the complement of a closed curve. -/
private def incl (K : ℝ → EuclideanSpace ℝ (Fin 3)) :
    C(↥(Set.range K)ᶜ, EuclideanSpace ℝ (Fin 3)) :=
  (ContinuousMap.id _).restrict (Set.range K)ᶜ

/-- The solid angle of a closed curve, as a map of its complement to the unit circle. -/
private def phase {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) : C(↥(Set.range K)ᶜ, Circle) :=
  ⟨fun x => AddCircle.toCircle (Knot.solidAngleMap hK hp x),
    AddCircle.continuous_toCircle.comp (Knot.solidAngleMap hK hp).continuous⟩

/-- A loop of the complement along a closed curve takes, on the circle cocycle pulled back by the
phase, the Gauss integral divided by `4π`. -/
private theorem circleCochain_loop {K γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, K u ≠ γ t)
    {b : ↥(Set.range K)ᶜ} (p : Path b b)
    (hpγ : ∀ s : I, (p s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) {m : ℤ}
    (hm : Knot.linkingIntegral K γ = 4 * Real.pi * m) :
    circleCochain ℤ (1 : ℤ) (singularSimplexMap 1 (phase hK hp) (SingularSimplex.ofPath p)) =
      m := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  set q := p.map (Knot.solidAngleMap hK hp).continuous with hq
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (q 0)
  let cov := (AddCircle.isAddQuotientCoveringMap_coe (4 * Real.pi)).isCoveringMap
  let Γ : C(I, ℝ) := cov.liftPath q.toContinuousMap e he.symm
  have hΓ : ∀ t, ((Γ t : ℝ) : AddCircle (4 * Real.pi)) = q t := fun t =>
    congrFun (cov.liftPath_lifts q.toContinuousMap e he.symm) t
  set k : ℤ := Multiplicative.toAdd (Knot.linkingHom hK hp b
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) with hk
  have hkm : k = m := by
    have h := Knot.toAdd_linkingHom_mul hK hp hγ hne p hpγ
    rw [hm] at h
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast mul_right_cancel₀ hpi (h.trans (mul_comm _ _))
  have hval : AddCircle.fundamentalGroupEquiv (4 * Real.pi) _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = Multiplicative.ofAdd k := rfl
  have h1 := (AddCircle.fundamentalGroupEquiv_apply_eq_iff (4 * Real.pi) q Γ hΓ k).1 hval
  unfold singularSimplexMap
  rw [SingularSimplex.toSSet_map_ofPath]
  rw [circleCochain_ofPath_eq_of_lift (1 : ℤ) _ rfl
    ⟨fun t => 2 * Real.pi / (4 * Real.pi) * Γ t, by fun_prop⟩ ?_ m ?_, smul_eq_mul, mul_one]
  · intro t
    show Circle.exp (2 * Real.pi / (4 * Real.pi) * Γ t) = AddCircle.toCircle (q t)
    rw [← hΓ t, AddCircle.toCircle_apply_mk]
  · show 2 * Real.pi / (4 * Real.pi) * Γ 1 =
      2 * Real.pi / (4 * Real.pi) * Γ 0 + m * (2 * Real.pi)
    rw [h1, hkm]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

/-- The data of a linking number, read in the complement of the knot: a loop on which the
pulled-back circle cocycle is one, and the cycle as its multiple plus a boundary. -/
private theorem exists_loop {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ContDiff ℝ 1 (K 0)) {y : singularChain (EuclideanSpace ℝ (Fin 3)) 1} {m : ℤ}
    (h : IsCycleLinkingNumber K y m) :
    ∃ (e : (TopCat.toSSet.obj (TopCat.of ↥(Set.range (K 0))ᶜ)) _⦋1⦌)
      (w : singularChain ↥(Set.range (K 0))ᶜ 2),
      circleCochain ℤ (1 : ℤ) (singularSimplexMap 1 (phase hK (K.periodic 0)) e) = 1 ∧
      singularChainBoundary _ 1 (Finsupp.single e m) = 0 ∧
      y = singularChainPush 1 (incl (K 0))
        (singularChainBoundary _ 2 w + Finsupp.single e m) := by
  obtain ⟨P, l, Z, hP, hlk, hl, ⟨w, hw⟩, hZ⟩ := h
  have hγ : ContDiff ℝ 1 (P 1) := (P.contDiff 1).of_le (by simp)
  have hne : ∀ u t, K 0 u ≠ P 1 t := fun u t e =>
    P.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) u t ((hP u).trans e)
  have hmem : ∀ t, P 1 t ∈ (Set.range (K 0))ᶜ := by
    rintro t ⟨u, hu⟩
    exact hne u t hu
  let f : C(I, ↥(Set.range (K 0))ᶜ) :=
    ⟨fun s => ⟨P 1 (2 * Real.pi * s), hmem _⟩, (hγ.continuous.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩
  have hend : f 1 = f 0 := by
    refine Subtype.ext ?_
    show P 1 (2 * Real.pi * ((1 : I) : ℝ)) = P 1 (2 * Real.pi * ((0 : I) : ℝ))
    simpa using P.periodic 1 0
  let p : Path (f 0) (f 0) := ⟨f, rfl, hend⟩
  refine ⟨SingularSimplex.ofPath p, w,
    circleCochain_loop hK (K.periodic 0) hγ hne p (fun s => rfl) ?_, ?_, ?_⟩
  · have hPK : P 0 = K 0 := funext hP
    rw [← hPK]
    obtain ⟨j, hj⟩ := P.exists_int_linkingIntegral (by decide : (0 : Fin 2) ≠ 1)
    have h' := P.linkingNumber_eq_of_linkingIntegral_eq (by decide : (0 : Fin 2) ≠ 1) hj
    rw [hlk] at h'
    rw [hj, ← h']
  · simp [singularChainBoundary, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath]
  · have hl' : singularSimplexMap 1 (incl (K 0)) (SingularSimplex.ofPath p) = l :=
      SingularSimplex.ext_toMap fun s => by
        rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, SingularSimplex.toMap_ofPath]
        exact (hl s).symm
    have hb : singularChainPush 1 (incl (K 0)) (singularChainBoundary _ 2 w) =
        singularChainBoundary _ 2 (singularChainPush 2 (incl (K 0)) w) :=
      (singularChainBoundary_singularChainPush 2 (incl (K 0)) w).symm
    have hZ' : singularChainPush 2 (incl (K 0)) w = Z := hw
    rw [map_add, singularChainPush_single, hl', hb, hZ', hZ, sub_add_cancel]

/-- A cycle has at most one linking number with a knot. -/
theorem eq_of_isCycleLinkingNumber {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {y : singularChain (EuclideanSpace ℝ (Fin 3)) 1} {m m' : ℤ}
    (h : IsCycleLinkingNumber K y m) (h' : IsCycleLinkingNumber K y m') : m = m' := by
  have hK : ContDiff ℝ 1 (K 0) := (K.contDiff 0).of_le (by simp)
  obtain ⟨a, w, ha, -, heq⟩ := exists_loop hK h
  obtain ⟨a', w', ha', -, heq'⟩ := exists_loop hK h'
  have key := Finsupp.mapDomain_injective
    (singularSimplexMap_injective 1 (f := incl (K 0)) Subtype.val_injective) (heq.symm.trans heq')
  have hc : circleCochain ℤ (1 : ℤ) ∈ singularCocyclesB ℤ Circle ℤ 1 := by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles ℤ 1
  let ψ := singularCocycleMap ℤ ℤ 1 (phase hK (K.periodic 0)) ⟨_, hc⟩
  have h0 : ∀ v, Finsupp.linearCombination ℤ (ψ : singularCochain _ ℤ 1)
      (singularChainBoundary ↥(Set.range (K 0))ᶜ 2 v) = 0 := fun v => by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles_iff.1 ψ.2]
    simp
  have he := congrArg (Finsupp.linearCombination ℤ (ψ : singularCochain _ ℤ 1)) key
  rw [map_add, map_add, h0, h0, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single] at he
  have e1 : (ψ : singularCochain _ ℤ 1) a = 1 := ha
  have e2 : (ψ : singularCochain _ ℤ 1) a' = 1 := ha'
  simpa [e1, e2] using he

/-- A chain with a linking number is a cycle. -/
theorem singularChainBoundary_eq_zero {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {y : singularChain (EuclideanSpace ℝ (Fin 3)) 1} {m : ℤ}
    (h : IsCycleLinkingNumber K y m) :
    singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 1 y = 0 := by
  obtain ⟨a, w, -, hz, heq⟩ := exists_loop ((K.contDiff 0).of_le (by simp)) h
  rw [heq, singularChainBoundary_singularChainPush, map_add, hz, add_zero,
    singularChainBoundary_singularChainBoundary 0 w, map_zero]

/-- A knot linking `K` once, as a chain, has linking number one with it; so its multiples have
the multiples. -/
theorem isCycleLinkingNumber_single (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (l : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌)
    (hP : ∀ t, P 0 t = K 0 t) (hlk : P.linkingNumber 0 1 = 1)
    (hl : ∀ s : stdSimplex ℝ (Fin 2), SingularSimplex.toMap l s = P 1 (2 * Real.pi * s.1 1))
    (m : ℤ) : IsCycleLinkingNumber K (Finsupp.single l m) m :=
  ⟨P, l, 0, hP, hlk, hl, zero_mem _, by rw [map_zero, sub_self]⟩

/-- Such a knot has no linking number other than one. -/
theorem not_isCycleLinkingNumber_single_neg_one
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (l : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌)
    (hP : ∀ t, P 0 t = K 0 t) (hlk : P.linkingNumber 0 1 = 1)
    (hl : ∀ s : stdSimplex ℝ (Fin 2), SingularSimplex.toMap l s = P 1 (2 * Real.pi * s.1 1)) :
    ¬ IsCycleLinkingNumber K (Finsupp.single l 1) (-1) := fun h =>
  absurd (eq_of_isCycleLinkingNumber (isCycleLinkingNumber_single K P l hP hlk hl 1) h)
    (by decide)

/-- The zero chain has linking number zero with the unit circle, and it alone. -/
theorem isCycleLinkingNumber_zero_iff (m : ℤ) :
    IsCycleLinkingNumber (Knot.hopfLink.component 0) 0 m ↔ m = 0 := by
  have hlk : (Knot.hopfLink.reorient ![false, true]).linkingNumber 0 1 = 1 := by
    rw [Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
      Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]
  have h0 : IsCycleLinkingNumber (Knot.hopfLink.component 0) 0 0 := by
    refine ⟨Knot.hopfLink.reorient ![false, true], SingularSimplex.ofMap
      ⟨fun s => Knot.hopfLink.reorient ![false, true] 1 (2 * Real.pi * s.1 1), ?_⟩, 0,
      fun t => rfl, hlk, fun s => rfl, zero_mem _, by simp⟩
    exact ((Knot.hopfLink.reorient ![false, true]).contDiff 1).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
  exact ⟨fun h => eq_of_isCycleLinkingNumber h h0, fun h => h ▸ h0⟩

/-- The second circle of the Hopf link has linking number `-1` with the first: it passes
downwards through the disc of the first. -/
theorem isCycleLinkingNumber_hopfLink
    (l : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌)
    (hl : ∀ s : stdSimplex ℝ (Fin 2),
      SingularSimplex.toMap l s = Knot.hopfLink 1 (2 * Real.pi * s.1 1)) :
    IsCycleLinkingNumber (Knot.hopfLink.component 0) (Finsupp.single l 1) (-1) := by
  set P := Knot.hopfLink.reorient ![false, true] with hPdef
  have hlk : P.linkingNumber 0 1 = 1 := by
    rw [hPdef, Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
      Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]
  have hcH : Continuous (Knot.hopfLink 1) := (Knot.hopfLink.contDiff 1).continuous
  let g : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun r => Knot.hopfLink 1 (2 * Real.pi * r), hcH.comp (by fun_prop)⟩
  let τ := SingularSimplex.tri g 0 1 0
  let r := SingularSimplex.seg g 1 0
  let x := Knot.hopfLink 1 0
  have h2 : SingularSimplex.seg g 0 1 = l := SingularSimplex.ext_toMap fun s => by
    rw [hl, SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    show Knot.hopfLink 1 (2 * Real.pi * SingularSimplex.affine ![(0 : ℝ), 1] s) = _
    rw [SingularSimplex.affine_zero_one]
    rfl
  have h1 : SingularSimplex.seg g 0 0 = FiniteGauge.constSimplex x 1 :=
    SingularSimplex.ext_toMap fun s => by
      rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
      show Knot.hopfLink 1 (2 * Real.pi * SingularSimplex.affine ![(0 : ℝ), 0] s) = x
      rw [SingularSimplex.affine_pair]
      simp [x]
  refine ⟨P, r, Finsupp.single τ 1 + Finsupp.single (FiniteGauge.constSimplex x 2) 1, fun t => rfl,
    hlk, fun s => ?_, ?_, ?_⟩
  · show SingularSimplex.toMap (SingularSimplex.seg g 1 0) s = _
    rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    show Knot.hopfLink 1 (2 * Real.pi * SingularSimplex.affine ![(1 : ℝ), 0] s) =
      Knot.hopfLink 1 (-(2 * Real.pi * s.1 1))
    rw [SingularSimplex.affine_pair, ← Knot.hopfLink.periodic 1 (-(2 * Real.pi * s.1 1))]
    congr 1
    simp
    ring_nf
    rfl
  · have hmem : ∀ t, Knot.hopfLink 1 t ∈ (Set.range ((Knot.hopfLink.component 0) 0))ᶜ := by
      rintro t ⟨u, hu⟩
      exact Knot.hopfLink.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) u t hu
    let g' : C(ℝ, ↥(Set.range ((Knot.hopfLink.component 0) 0))ᶜ) :=
      ⟨fun r => ⟨g r, hmem _⟩, g.continuous.subtype_mk _⟩
    refine ⟨Finsupp.single (SingularSimplex.tri g' 0 1 0) 1 +
      Finsupp.single (FiniteGauge.constSimplex ⟨x, hmem 0⟩ 2) 1, ?_⟩
    rw [map_add, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]
    rfl
  · rw [map_add, FiniteGauge.singularChainBoundary_single_constSimplex_two,
      groupHomology.singularChainBoundary_two_single, SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri,
      SingularSimplex.δ_two_tri, h1, h2, Finsupp.single_neg]
    abel

/-- So it does not have linking number `1`. -/
theorem not_isCycleLinkingNumber_hopfLink_one
    (l : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌)
    (hl : ∀ s : stdSimplex ℝ (Fin 2),
      SingularSimplex.toMap l s = Knot.hopfLink 1 (2 * Real.pi * s.1 1)) :
    ¬ IsCycleLinkingNumber (Knot.hopfLink.component 0) (Finsupp.single l 1) 1 := fun h =>
  absurd (eq_of_isCycleLinkingNumber h (isCycleLinkingNumber_hopfLink l hl)) (by decide)

/-- A chain one of whose simplices meets the knot has no linking number with it. -/
theorem not_isCycleLinkingNumber_of_mem {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {y : singularChain (EuclideanSpace ℝ (Fin 3)) 1} {m : ℤ}
    {e : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌} (he : e ∈ y.support)
    {s : stdSimplex ℝ (Fin 2)} (hs : SingularSimplex.toMap e s ∈ Set.range (K 0)) :
    ¬ IsCycleLinkingNumber K y m := fun h => by
  obtain ⟨a, w, -, -, heq⟩ := exists_loop ((K.contDiff 0).of_le (by simp)) h
  rw [heq] at he
  classical
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
  exact (SingularSimplex.toMap τ s).2 hs

end

end Export.CycleLinkingTests
