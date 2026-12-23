/-
The maximal abelian covering of the other part of the library carried to a copy.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.CGP.ClassCharacter
import Canon.FundamentalGroup.FreeLoop
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CarriedCores
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex

/-!
# The maximal abelian covering across a copy

For a homeomorphism `e : N ≃ₜ M` from a space of the lowest universe and a point `x` of `N`, the
first homology of `M` is the abelianised fundamental group of `N` at `x`. Along this isomorphism a
maximal abelian covering of the other part of the library over `N` is one of `M`, and the character of a class
on `M` is the phase character of the class pulled back to `N`.

## Main definitions

* `Canon.copyHomologyEquiv`: the isomorphism `H₁(M) ≃+ Additive (π₁(N, x)ᵃᵇ)`.

## Main results

* `Canon.classCharacter_eq_phaseCharacter`: the two characters agree.
* `Canon.MaximalAbelianCover.exists_copy`: the covering carried to the copy.
-/

open CategoryTheory AlgebraicTopology Topology

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] [PathConnectedSpace M] {N : Type} [TopologicalSpace N]

/-- The first homology of a space is the abelianised fundamental group of a copy. -/
def copyHomologyEquiv (e : N ≃ₜ M) (x : N) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) ≃+
      Additive (Abelianization (FundamentalGroup N x)) :=
  (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
    (e x)).symm.trans
    (MulEquiv.toAdditive (MulEquiv.ofBijective (FundamentalGroup.map (e : C(N, M)) x)
      (FundamentalGroup.map_homeomorph_bijective e x)).abelianizationCongr).symm

/-- The class of a loop of the copy is that of its image. -/
theorem copyHomologyEquiv_symm_of (e : N ≃ₜ M) (x : N) (p : FundamentalGroup N x) :
    (copyHomologyEquiv e x).symm (Additive.ofMul (Abelianization.of p)) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) (e x)
        (Additive.ofMul (FundamentalGroup.map (e : C(N, M)) x p)) :=
  Hurewicz.hurewiczAddEquiv_apply (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) _ _ _

omit [PathConnectedSpace M] in
/-- The value of a class on the class of a loop is its value on the loop. -/
theorem kronecker_loopClass {A : Type} [AddCommGroup A] (w : singularCohomologyB ℤ M A 1) {y : M}
    (γ : Path y y) :
    singularCohomologyB.kronecker ℤ M A 1 w
        (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) y
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      singularCohomologyB.evalLoop ℤ A γ w := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex
    (⟨fun s => γ (stdSimplexHomeomorphUnitInterval s), by fun_prop⟩ : C(stdSimplex ℝ (Fin 2), M))
    γ (fun t => by simp)
  rw [← hzc, singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_simplexChain,
    singularCohomologyB.evalLoop_mk]
  refine congrArg _ (SingularSimplex.ext_toMap (X := M) fun s => ?_)
  rw [SingularSimplex.toMap_ofPath]
  rfl

/-- The class of the closed curve of a loop is the class of the loop. -/
theorem loopHomologyClass_circleCurve {x : N} (γ : Path x x) :
    loopHomologyClass γ.circleCurve = hurewiczHom x
      (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have key : ∀ (y : N) (δ : Path y y), y = x → (∀ t, δ t = γ t) →
      hurewiczHom y (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) =
        hurewiczHom x
          (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
    intro y δ hy h
    subst hy
    rw [Path.ext (funext h)]
  exact key _ (circlePath.map γ.circleCurve.continuous) γ.circleCurve_one γ.circleCurve_exp

/-- **The character of a class is the phase character on the copy.** -/
theorem classCharacter_eq_phaseCharacter (e : N ≃ₜ M) (x : N)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (c : singularHomology 1 N →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hc : ∀ γ : C(Circle, N), c (loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    ((CGP.classCharacter w) (Multiplicative.ofAdd h) : ℂ) =
      phaseCharacter (c.comp (hurewiczHom x))
        (MonoidAlgebra.of ℤ _ (copyHomologyEquiv e x h).toMul) := by
  obtain ⟨g, rfl⟩ := (copyHomologyEquiv e x).symm.surjective h
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective g
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  have key : singularCohomologyB.kronecker ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 w
      ((copyHomologyEquiv e x).symm (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) =
      c (hurewiczHom x (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) := by
    refine Eq.trans ?_ ((hc γ.circleCurve).symm.trans
      (congrArg c (loopHomologyClass_circleCurve γ)))
    rw [copyHomologyEquiv_symm_of]
    refine (kronecker_loopClass w (γ.map e.continuous)).trans ?_
    have hl : ∀ (y : M) (δ : Path y y), y = e x → (∀ t, δ t = e (γ t)) →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) δ w =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (γ.map e.continuous) w := by
      intro y δ hy h
      subst hy
      rw [Path.ext (γ₁ := δ) (γ₂ := γ.map e.continuous) (funext h)]
    exact (hl _ _ (congrArg e γ.circleCurve_one) fun t => congrArg e (γ.circleCurve_exp t)).symm
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (c (hurewiczHom x (Additive.ofMul
    (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))))
  refine Eq.trans ?_ (phaseCharacter_of_eq_mk (χ := c.comp (hurewiczHom x)) ha.symm).symm
  refine (congrArg (fun v => ((CGP.classCharacter.expPi (Multiplicative.ofAdd v) : ℂˣ) : ℂ))
    (key.trans ha.symm)).trans rfl

namespace MaximalAbelianCover

variable {x : N} (P : MaximalAbelianCover N x)

/-- The action of `H₁(M)` on the covering of the copy. -/
@[implicit_reducible]
def copyAction (e : N ≃ₜ M) :
    AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (ULift.{u} P.Total) where
  vadd h a := ULift.up ((copyHomologyEquiv e x h).toMul • a.down)
  zero_vadd a := by
    show ULift.up ((copyHomologyEquiv e x 0).toMul • a.down) = a
    rw [map_zero, toMul_zero, one_smul]
  add_vadd h k a := by
    show ULift.up ((copyHomologyEquiv e x (h + k)).toMul • a.down) = _
    rw [map_add, toMul_add, mul_smul]
    rfl

/-- If the endpoints of a path differ by a deck transformation, the path projects to a loop
whose class at the base point, along the projection of a connecting path, is that
transformation. -/
theorem of_conj_eq {g : Abelianization (FundamentalGroup N x)} {e₀ a b : P.Total}
    (he₀ : P.proj e₀ = x) (Δ : Path e₀ a) (α : Path a b) (hb : b = g • a)
    {γ : Path (P.proj a) (P.proj a)} (hγ : ∀ t, γ t = P.proj (α t))
    {δ : Path x (P.proj a)} (hδ : ∀ t, δ t = P.proj (Δ t)) :
    Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (δ.trans (γ.trans δ.symm)))) = g := by
  subst hb
  have hp := P.isQuotientCoveringMap
  have := hp.isCancelSMul
  let Δ' : Path (g • e₀) (g • a) := Δ.map (hp.continuous_const_smul g)
  let Γ : Path e₀ (g • e₀) := Δ.trans (α.trans Δ'.symm)
  have hlift : ∀ t, P.proj (Γ t) = (δ.trans (γ.trans δ.symm)) t := by
    intro t
    simp only [Γ, Δ', Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;> simp [hγ, hδ, hp.map_smul]
  have h := (hp.isCoveringMap.monodromy_mk_eq_of_lift (δ.trans (γ.trans δ.symm)) ⟨e₀, he₀⟩
    Γ.continuous hlift Γ.source).trans Γ.target
  rw [P.monodromy_eq (FundamentalGroup.fromPath _)] at h
  exact IsCancelSMul.right_cancel _ _ e₀ h

/-- **The covering of the other part of the library is a maximal abelian covering of the copy.** -/
theorem exists_copy (e : N ≃ₜ M) :
    ∃ (E : Type u) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) E)
      (p : C(E, M)) (q : P.Total ≃ₜ E), IsMaximalAbelianCovering p ∧
      (∀ a, p (q a) = e (P.proj a)) ∧
      ∀ h a, h +ᵥ q a = q ((copyHomologyEquiv e x h).toMul • a) := by
  let := P.copyAction e
  have hp := P.isQuotientCoveringMap
  have := P.pathConnected
  have hq : Continuous P.proj := hp.continuous
  let p : C(ULift.{u} P.Total, M) := ⟨fun a => e (P.proj a.down),
    e.continuous.comp (hq.comp continuous_uliftDown)⟩
  refine ⟨ULift.{u} P.Total, inferInstance, P.copyAction e, p, Homeomorph.ulift.symm,
    ⟨?_, Homeomorph.ulift.symm.surjective.pathConnectedSpace Homeomorph.ulift.symm.continuous,
      ?_⟩, fun a => rfl, fun h a => rfl⟩
  · exact
      { toIsQuotientMap :=
          e.isQuotientMap.comp (hp.toIsQuotientMap.comp Homeomorph.ulift.isQuotientMap)
        continuous_const_vadd := fun h => continuous_uliftUp.comp
          ((hp.continuous_const_smul _).comp continuous_uliftDown)
        apply_eq_iff_mem_orbit := by
          intro a b
          refine e.injective.eq_iff.trans (hp.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩)
          · rintro ⟨g, hg⟩
            refine ⟨(copyHomologyEquiv e x).symm (Additive.ofMul g), congrArg ULift.up ?_⟩
            show (copyHomologyEquiv e x _).toMul • b.down = _
            rw [AddEquiv.apply_symm_apply]
            exact hg
          · rintro ⟨h, rfl⟩
            exact ⟨_, rfl⟩
        disjoint := fun a => by
          obtain ⟨U, hU, hU'⟩ := hp.disjoint a.down
          refine ⟨ULift.down ⁻¹' U, continuous_uliftDown.continuousAt.preimage_mem_nhds hU,
            fun h hh => ?_⟩
          obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := hh
          have hg := hU' (copyHomologyEquiv e x h).toMul ⟨_, ⟨b.down, hb, rfl⟩, hb'⟩
          exact (copyHomologyEquiv e x).injective
            (Additive.toMul.injective (hg.trans (by rw [map_zero, toMul_zero]))) }
  · intro σ h hσ
    obtain ⟨e₀, he₀⟩ := hp.surjective x
    let a := (σ (stdSimplex.vertex 0)).down
    let g := (copyHomologyEquiv e x h).toMul
    let α : Path a (g • a) :=
      { toFun := fun t => (σ (stdSimplexHomeomorphUnitInterval.symm t)).down
        continuous_toFun := continuous_uliftDown.comp
          (σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous)
        source' := by rw [Hurewicz.homeo_symm_zero]
        target' := by rw [Hurewicz.homeo_symm_one, hσ]; rfl }
    let γ : Path (P.proj a) (P.proj a) := (α.map hq).cast rfl (hp.map_smul g).symm
    let Δ : Path e₀ a := PathConnectedSpace.somePath _ _
    let δ : Path x (P.proj a) := (Δ.map hq).cast he₀.symm rfl
    have hg : Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (δ.trans (γ.trans δ.symm)))) = g :=
      P.of_conj_eq he₀ Δ α rfl (fun t => rfl) (fun t => rfl)
    obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex (p.comp σ)
      (γ.map e.continuous) (fun t => rfl)
    refine ⟨z, hz, hzc.trans ?_⟩
    rw [← (copyHomologyEquiv e x).symm_apply_apply h,
      ← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (R := ℤ)
        (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)
        (δ.symm.map e.continuous)]
    refine Eq.trans ?_ (copyHomologyEquiv_symm_of e x _).symm |>.trans
      (congrArg (fun k => (copyHomologyEquiv e x).symm (Additive.ofMul k)) hg)
    refine congrArg _ (congrArg Additive.ofMul ?_)
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((δ.symm.map e.continuous).symm.trans
        ((γ.map e.continuous).trans (δ.symm.map e.continuous)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((δ.trans (γ.trans δ.symm)).map e.continuous))
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.symm_symm]

end MaximalAbelianCover

end Canon
