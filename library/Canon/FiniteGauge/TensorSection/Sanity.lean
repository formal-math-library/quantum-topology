/-
Tests for the product of sections of the line bundles of a cocycle over a disjoint union.
-/
import Canon.FiniteGauge.TensorSection
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.FiniteGauge.CylinderSphere
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.LineBundleConstant
import Canon.Lemmas.FiniteGauge.StateSpaceLineTensor
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Tests for `FiniteGauge.IsTensorSection`

* The sum of the images of the fundamental cycles of the two surfaces is homologous to every
  fundamental cycle of the disjoint union, so the zero sections always have the zero product.
* Two sections have at most one product.  Over closed oriented surfaces, for base cycles that
  represent the fundamental classes, every two sections have exactly one product, and the
  section of the product of two states of the gauge theory is the product of their sections.
* The product is additive and homogeneous in each of the two sections, and the products with
  the zero section are zero.
* At every bundle the norm of the product is the product of the norms of the two sections at
  the restrictions, and the product vanishes there exactly when one of the two does.
* A multiple `c • v''` of a product `v''`, with `c ≠ 1` and `v'' ≠ 0`, is not a product of the
  same two sections.
* For the trivial cocycle the constant functions are sections, and the product of the sections
  with the values `c` and `c'` is the section with the value `c * c'`.  Over empty surfaces the
  section with the value `1` exists for every cocycle; it is the product of two such, and
  twice it is not.
* Over two spheres, with any fundamental cycles, and for the trivial cocycle, the section
  with the value `c * c'` over the two spheres together is the product of the sections with
  the values `c` and `c'`; twice the section with the value `1` is not the product of the
  sections with the value `1`, nor is the section with the value `-1`.
* The condition on the base cycles is an equation in Mathlib's singular homology: the images of
  the classes of the base cycles of the two surfaces add up to the class of the base cycle of
  the disjoint union.
* The product does not depend on the order of the two surfaces: the product of `v` and `v'`
  over `Y ⊔ Y'` and the product of `v'` and `v` over `Y' ⊔ Y` have the same values at a bundle
  and at its pull-back along the exchange of the two summands.  It is associative, and it
  commutes with pulling back along maps of the two surfaces.
-/

namespace FiniteGauge

universe v

open CategoryTheory PrincipalBundleB AlgebraicTopology BordismB

variable {Γ : Type v} [Group Γ] {Y Y' : ClosedOrientedManifold 2}
  {ω : Γ → Γ → Γ → Circle} {hω : groupCohomology.IsMulCocycle₃B ω}
  {y : FundamentalCycle Y} {y' : FundamentalCycle Y'} {y'' : FundamentalCycle (Y.sum Y')}
  {v v₁ v₂ : ModuleCat.sectionsSubmodule
    (lineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
  {v' v₁' v₂' : ModuleCat.sectionsSubmodule
    (lineBundle ω hω y' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
  {v'' v₁'' v₂'' w'' : ModuleCat.sectionsSubmodule
    (lineBundle ω hω y'' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}

section Cycles

variable (y y' y'') in
/-- **The cycles match.** The sum of the images of fundamental cycles of two closed oriented
surfaces is homologous to every fundamental cycle of their disjoint union. -/
theorem sum_push_mem_homologousChains :
    singularChainPush 2 (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)) y.chain +
        singularChainPush 2 (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)) y'.chain ∈
      homologousChains y''.chain :=
  StateSpace₃.sum_mem_homologousChains y.isFundamentalCycle y'.isFundamentalCycle
    y''.isFundamentalCycle

end Cycles

section Unique

/-- **Uniqueness.** Two sections have at most one product. -/
theorem IsTensorSection.unique (h : IsTensorSection ω hω v v' v'')
    (h' : IsTensorSection ω hω v v' w'') : v'' = w'' := by
  obtain ⟨hm, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  refine Subtype.ext (funext fun Q => ?_)
  obtain ⟨S⟩ := Q.nonempty_points
  obtain ⟨c, hc⟩ := Q.exists_line_apply_eq ω y''.chain S S ⟨_, hm⟩
  have e0 : ((v'' - w'').1 Q : Q.line ω y''.chain).1 S ⟨_, hm⟩ = 0 :=
    sub_eq_zero.2 ((e Q S).trans (e' Q S).symm)
  exact sub_eq_zero.1 (Q.line_eq_zero_of_apply_eq_zero y''.chain ω S _
    ((mul_eq_zero.1 ((hc ((v'' - w'').1 Q)).symm.trans e0)).resolve_left (Circle.coe_ne_zero c)))

end Unique

section Surfaces

open BordismB StateSpace₃
open scoped TensorProduct

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle}
  {hα : groupCohomology.IsMulCocycle₃B α} {M M' : ClosedOrientedManifold 2}
  (z : FundamentalCycle M) (z' : FundamentalCycle M') (z'' : FundamentalCycle (M.sum M'))

/-- **States.** Over closed oriented surfaces, for cycles that represent the fundamental
classes of the two surfaces and of their disjoint union, the section of the product `f ⊗ f'`
of two states of the gauge theory, a state of the disjoint union, is the product of the
sections of `f` and `f'`. -/
theorem isTensorSection_toLineSections (f : StateSpace₃ α hα M) (f' : StateSpace₃ α hα M') :
    IsTensorSection α hα (toLineSections z.isFundamentalCycle f)
      (toLineSections z'.isFundamentalCycle f')
      (toLineSections z''.isFundamentalCycle (tensorEquiv α hα M M' (f ⊗ₜ[ℂ] f'))) :=
  ⟨sum_mem_homologousChains z.isFundamentalCycle z'.isFundamentalCycle z''.isFundamentalCycle,
    fun Q S => toLineSections_tensorEquiv_apply z.isFundamentalCycle z'.isFundamentalCycle
      z''.isFundamentalCycle f f' Q S ⟨_, _⟩ rfl⟩

/-- **Existence over closed oriented surfaces.** Over two closed oriented surfaces, for cycles
that represent the fundamental classes of the two surfaces and of their disjoint union, every
two sections have exactly one product. -/
theorem existsUnique_isTensorSection_fundamentalCycle
    (v : ModuleCat.sectionsSubmodule
      (lineBundle α hα z ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (v' : ModuleCat.sectionsSubmodule
      (lineBundle α hα z' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) :
    ∃! v'' : ModuleCat.sectionsSubmodule
        (lineBundle α hα z'' ⋙ forget₂ HermitianSpace (ModuleCat ℂ)),
      IsTensorSection α hα v v' v'' := by
  obtain ⟨f, rfl⟩ := toLineSections_surjective z.isFundamentalCycle v
  obtain ⟨f', rfl⟩ := toLineSections_surjective z'.isFundamentalCycle v'
  exact ⟨_, isTensorSection_toLineSections z z' z'' f f', fun w'' hw'' =>
    hw''.unique (isTensorSection_toLineSections z z' z'' f f')⟩

end Surfaces

section Linear

/-- The product is additive in the first section. -/
theorem IsTensorSection.add_left (h₁ : IsTensorSection ω hω v₁ v' v₁'')
    (h₂ : IsTensorSection ω hω v₂ v' v₂'') :
    IsTensorSection ω hω (v₁ + v₂) v' (v₁'' + v₂'') := by
  obtain ⟨hm, e₁⟩ := h₁
  obtain ⟨_, e₂⟩ := h₂
  refine ⟨hm, fun Q S => ?_⟩
  have e := congrArg₂ (· + ·) (e₁ Q S) (e₂ Q S)
  rw [← add_mul] at e
  exact e

/-- The product is additive in the second section. -/
theorem IsTensorSection.add_right (h₁ : IsTensorSection ω hω v v₁' v₁'')
    (h₂ : IsTensorSection ω hω v v₂' v₂'') :
    IsTensorSection ω hω v (v₁' + v₂') (v₁'' + v₂'') := by
  obtain ⟨hm, e₁⟩ := h₁
  obtain ⟨_, e₂⟩ := h₂
  refine ⟨hm, fun Q S => ?_⟩
  have e := congrArg₂ (· + ·) (e₁ Q S) (e₂ Q S)
  rw [← mul_add] at e
  exact e

/-- The product is homogeneous in the first section. -/
theorem IsTensorSection.smul_left (c : ℂ) (h : IsTensorSection ω hω v v' v'') :
    IsTensorSection ω hω (c • v) v' (c • v'') := by
  obtain ⟨hm, e₁⟩ := h
  refine ⟨hm, fun Q S => ?_⟩
  have e := congrArg (c * ·) (e₁ Q S)
  rw [← mul_assoc] at e
  exact e

/-- The product is homogeneous in the second section. -/
theorem IsTensorSection.smul_right (c : ℂ) (h : IsTensorSection ω hω v v' v'') :
    IsTensorSection ω hω v (c • v') (c • v'') := by
  obtain ⟨hm, e₁⟩ := h
  refine ⟨hm, fun Q S => ?_⟩
  have e := congrArg (c * ·) (e₁ Q S)
  rw [mul_left_comm] at e
  exact e

/-- The product of the zero section and any section is the zero section. -/
theorem isTensorSection_zero_left
    (v' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) :
    IsTensorSection ω hω (y := y) (y'' := y'') 0 v' 0 :=
  ⟨sum_push_mem_homologousChains y y' y'', fun _ _ => (zero_mul _).symm⟩

/-- The product of any section and the zero section is the zero section. -/
theorem isTensorSection_zero_right
    (v : ModuleCat.sectionsSubmodule (lineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) :
    IsTensorSection ω hω (y' := y') (y'' := y'') v 0 0 :=
  ⟨sum_push_mem_homologousChains y y' y'', fun _ _ => (mul_zero _).symm⟩

end Linear

section Values

/-- **The norm.** At every bundle over the disjoint union the norm of the product is the
product of the norms of the two sections at the restrictions of the bundle. -/
theorem IsTensorSection.norm_apply (h : IsTensorSection ω hω v v' v'')
    (Q : PrincipalBundleB Γ (Y.sum Y').carrier) :
    ‖(show (lineBundle ω hω y'').obj Q from v''.1 Q)‖ =
      ‖(show (lineBundle ω hω y).obj (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))) from
          v.1 (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))))‖ *
        ‖(show (lineBundle ω hω y').obj (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))) from
          v'.1 (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))))‖ := by
  obtain ⟨hm, e⟩ := h
  obtain ⟨S⟩ := Q.nonempty_points
  have e0 := Q.norm_lineSpace ω y''.chain (v''.1 Q) S ⟨_, hm⟩
  have e1 := (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))).norm_lineSpace ω y.chain
    (v.1 (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)))) (Q.pullbackPoints (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)) S)
    (homologousChains.base y.chain)
  have e2 := (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))).norm_lineSpace ω y'.chain
    (v'.1 (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)))) (Q.pullbackPoints (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)) S)
    (homologousChains.base y'.chain)
  exact e0.trans ((congrArg norm (e Q S)).trans
    ((norm_mul _ _).trans (congrArg₂ (· * ·) e1.symm e2.symm)))

/-- **Zeros.** At a bundle over the disjoint union the product vanishes exactly when one of the
two sections vanishes at the restriction of the bundle. -/
theorem IsTensorSection.apply_eq_zero_iff (h : IsTensorSection ω hω v v' v'')
    (Q : PrincipalBundleB Γ (Y.sum Y').carrier) :
    v''.1 Q = 0 ↔ v.1 (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))) = 0 ∨
      v'.1 (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))) = 0 := by
  obtain ⟨hm, e⟩ := h
  obtain ⟨S⟩ := Q.nonempty_points
  have key : ∀ {X : Type} [TopologicalSpace X] (y₀ : singularChain X 2)
      (P : PrincipalBundleB Γ X) (S₀ : ∀ x, P.proj ⁻¹' {x}) (c : homologousChains y₀)
      (l : P.line ω y₀), l = 0 ↔ l.1 S₀ c = 0 := fun y₀ P S₀ c l =>
    ⟨fun h0 => by rw [h0]; rfl, fun h0 => by
      obtain ⟨t, ht⟩ := P.exists_line_apply_eq ω y₀ S₀ S₀ c
      rw [ht] at h0
      exact P.line_eq_zero_of_apply_eq_zero y₀ ω S₀ l
        ((mul_eq_zero.1 h0).resolve_left (Circle.coe_ne_zero t))⟩
  have k0 := key y''.chain Q S ⟨_, hm⟩ (v''.1 Q)
  have k1 := key y.chain _ (Q.pullbackPoints (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)) S) (homologousChains.base y.chain)
    (v.1 (Q.pullback (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))))
  have k2 := key y'.chain _ (Q.pullbackPoints (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)) S) (homologousChains.base y'.chain)
    (v'.1 (Q.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))))
  refine k0.trans (Iff.trans ?_ (or_congr k1 k2).symm)
  rw [e Q S, mul_eq_zero]

/-- Something that fails: a multiple `c • v''` of a product `v''`, with `c ≠ 1` and `v'' ≠ 0`,
is not a product of the same two sections. -/
theorem IsTensorSection.not_smul (h : IsTensorSection ω hω v v' v'') (hv'' : v'' ≠ 0) {c : ℂ}
    (hc : c ≠ 1) : ¬ IsTensorSection ω hω v v' (c • v'') := fun h' => by
  have e : c • v'' = v'' := h'.unique h
  have e' := sub_smul c 1 v''
  rw [one_smul, e, sub_self] at e'
  exact (smul_eq_zero.1 e').elim (fun h0 => hc (sub_eq_zero.1 h0)) hv''

/-- **Constant sections.** For the trivial cocycle the product of the section with the value
`c` at every bundle, every choice of points and every cycle and of the section with the value
`c'` is the section with the value `c * c'`. -/
theorem isTensorSection_constLineSection (Γ : Type v) [Group Γ] (c c' : ℂ) :
    IsTensorSection (y := y) (y' := y') (y'' := y'') 1 groupCohomology.isMulCocycle₃_one
      (constLineSection Γ y.chain c) (constLineSection Γ y'.chain c')
      (constLineSection Γ y''.chain (c * c')) :=
  ⟨sum_push_mem_homologousChains y y' y'', fun _ _ => rfl⟩

end Values

section Examples

/-- **Empty surfaces.** Over empty surfaces the sections with the value `1` exist, for every
cocycle, and the product of two of them is the section with the value `1` over the empty
disjoint union: twice it is not their product. -/
theorem exists_isTensorSection_of_isEmpty [IsEmpty Y.carrier] [IsEmpty Y'.carrier]
    (hω : groupCohomology.IsMulCocycle₃B ω) (y : FundamentalCycle Y) (y' : FundamentalCycle Y')
    (y'' : FundamentalCycle (Y.sum Y')) :
    ∃ (v : ModuleCat.sectionsSubmodule
        (lineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
      (v' : ModuleCat.sectionsSubmodule
        (lineBundle ω hω y' ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
      (v'' : ModuleCat.sectionsSubmodule
        (lineBundle ω hω y'' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))),
      (∀ (Q : PrincipalBundleB Γ (Y.sum Y').carrier) (S : ∀ x, Q.proj ⁻¹' {x})
          (c : homologousChains y''.chain),
          (v''.1 Q : Q.line ω y''.chain).1 S c = 1) ∧
        IsTensorSection ω hω v v' v'' ∧
          ¬ IsTensorSection ω hω v v' ((2 : ℂ) • v'') := by
  have : IsEmpty (Y.sum Y').carrier := inferInstanceAs (IsEmpty (Y.carrier ⊕ Y'.carrier))
  obtain ⟨v, hv⟩ := exists_section_apply_eq_of_isEmpty (X := Y.carrier) hω y.chain 1
  obtain ⟨v', hv'⟩ := exists_section_apply_eq_of_isEmpty (X := Y'.carrier) hω y'.chain 1
  obtain ⟨v'', hv''⟩ := exists_section_apply_eq_of_isEmpty (X := (Y.sum Y').carrier) hω y''.chain 1
  have hp : IsTensorSection ω hω v v' v'' :=
    ⟨sum_push_mem_homologousChains y y' y'', fun Q S => (hv'' Q S _).trans
      ((mul_one (1 : ℂ)).symm.trans (congrArg₂ (· * ·) (hv _ _ _).symm (hv' _ _ _).symm))⟩
  refine ⟨v, v', v'', hv'', hp, hp.not_smul (fun h0 => ?_) (by norm_num)⟩
  let _ : TopologicalSpace Γ := ⊥
  let Q : PrincipalBundleB Γ (Y.sum Y').carrier := @PrincipalBundleB.mk Γ _ (Y.sum Y').carrier _
    ((Y.sum Y').carrier × Γ) inferInstance
    (IsQuotientCoveringMap.prodRightMulAction (Y.sum Y').carrier Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction (Y.sum Y').carrier Γ)
  have h1 := hv'' Q (fun x => isEmptyElim x) (homologousChains.base y''.chain)
  rw [h0] at h1
  exact zero_ne_one h1

/-- **Two spheres.** Over two copies of the oriented sphere, a surface with points, and over
their disjoint union, for every fundamental cycle and for the trivial cocycle, the section with
the value `c * c'` is the product of the sections with the values `c` and `c'`. -/
theorem isTensorSection_constLineSection_sphere (Γ : Type v) [Group Γ] (c c' : ℂ)
    (z'' : FundamentalCycle
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))) :
    Nonempty (ClosedOrientedManifold.sphere 2).carrier ∧
      IsTensorSection (y := ClosedOrientedManifold.sphere.fundamentalCycle 2)
        (y' := ClosedOrientedManifold.sphere.fundamentalCycle 2) (y'' := z'')
        1 groupCohomology.isMulCocycle₃_one
        (constLineSection Γ (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain c)
        (constLineSection Γ (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain c')
        (constLineSection Γ z''.chain (c * c')) :=
  ⟨(NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype,
    isTensorSection_constLineSection Γ c c'⟩

/-- Something that fails, over the two spheres: for `a ≠ 1` the section with the value `a` is
not the product of the sections with the value `1`; so neither twice that section nor its
negative is, and a product is determined with its phase. -/
theorem not_isTensorSection_smul_constLineSection_sphere (Γ : Type v) [Group Γ] {a : ℂ}
    (ha : a ≠ 1) (z'' : FundamentalCycle
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))) :
    ¬ IsTensorSection (y := ClosedOrientedManifold.sphere.fundamentalCycle 2)
      (y' := ClosedOrientedManifold.sphere.fundamentalCycle 2) (y'' := z'')
      1 groupCohomology.isMulCocycle₃_one
      (constLineSection Γ (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain 1)
      (constLineSection Γ (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain 1)
      (constLineSection Γ z''.chain a) := by
  intro h
  let _ : TopologicalSpace Γ := ⊥
  let X := ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier
  let Q : PrincipalBundleB Γ X :=
    @PrincipalBundleB.mk Γ _ _ _ (X × Γ) inferInstance
      (IsQuotientCoveringMap.prodRightMulAction _ Γ) Prod.fst
      (IsQuotientCoveringMap.fst_prodRightMulAction _ Γ)
  obtain ⟨S⟩ := Q.nonempty_points
  obtain ⟨_, e⟩ := h
  exact ha ((e Q S).trans (one_mul _))

end Examples

section Homology

/-- **The base cycles, in singular homology.** The three base cycles are cycles of Mathlib's
complex of singular chains, and the condition on them is an equation between their homology
classes: the sum of the images of the base cycles of the two surfaces is homologous to the base
cycle of the disjoint union exactly when the maps on homology of the two inclusions send the
classes of the base cycles of the two surfaces to classes whose sum is the class of the base
cycle of the disjoint union. -/
theorem sum_mem_homologousChains_iff_cycleClass_eq :
    singularChainPush 2 (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)) y.chain +
        singularChainPush 2 (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)) y'.chain ∈ homologousChains y''.chain ↔
      (HomologicalComplex.homologyMap (singularChainMap ℤ (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))) 2).hom
          (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) 2
            ((singularChainLinearEquivFinsupp ℤ Y.carrier 2).symm y.chain)) +
        (HomologicalComplex.homologyMap (singularChainMap ℤ (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))) 2).hom
          (cycleClass ℤ (singularChainComplexB ℤ Y'.carrier) 2
            ((singularChainLinearEquivFinsupp ℤ Y'.carrier 2).symm y'.chain)) =
        cycleClass ℤ (singularChainComplexB ℤ (Y.sum Y').carrier) 2
          ((singularChainLinearEquivFinsupp ℤ (Y.sum Y').carrier 2).symm y''.chain) := by
  have hy : singularChainBoundary Y.carrier 2 y.chain = 0 := Fact.out
  have hy' : singularChainBoundary Y'.carrier 2 y'.chain = 0 := Fact.out
  have hy'' : singularChainBoundary (Y.sum Y').carrier 2 y''.chain = 0 := Fact.out
  have hl : singularChainBoundary (Y.sum Y').carrier 2
      (singularChainPush 2 (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)) y.chain) = 0 := by
    rw [singularChainBoundary_singularChainPush, hy, map_zero]
  have hr : singularChainBoundary (Y.sum Y').carrier 2
      (singularChainPush 2 (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier)) y'.chain) = 0 := by
    rw [singularChainBoundary_singularChainPush, hy', map_zero]
  rw [homologyMap_cycleClass_symm _ y.chain hy, homologyMap_cycleClass_symm _ y'.chain hy',
    ← cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ hl)
      (isCycle_singularChainLinearEquivFinsupp_symm _ hr), ← map_add,
    cycleClass_symm_eq_iff _ y''.chain (by rw [map_add, hl, hr, add_zero]) hy'']
  rfl

/-- **The classes of the base cycles.** If a section over the bundles on the disjoint union is
the product of two sections, the class of the base cycle of the disjoint union, in Mathlib's
singular homology, is the sum of the images of the classes of the base cycles of the two
surfaces. -/
theorem IsTensorSection.cycleClass_eq (h : IsTensorSection ω hω v v' v'') :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier))) 2).hom
          (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) 2
            ((singularChainLinearEquivFinsupp ℤ Y.carrier 2).symm y.chain)) +
        (HomologicalComplex.homologyMap (singularChainMap ℤ (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))) 2).hom
          (cycleClass ℤ (singularChainComplexB ℤ Y'.carrier) 2
            ((singularChainLinearEquivFinsupp ℤ Y'.carrier 2).symm y'.chain)) =
        cycleClass ℤ (singularChainComplexB ℤ (Y.sum Y').carrier) 2
          ((singularChainLinearEquivFinsupp ℤ (Y.sum Y').carrier 2).symm y''.chain) :=
  sum_mem_homologousChains_iff_cycleClass_eq.1 h.1

end Homology

section Symmetry

/-- **Restriction in two steps.** A section over the bundles on `Y` has the same value at the
pull-back of a bundle along a composition `g ∘ f` of maps and at the pull-back along `f` of its
pull-back along `g`, at the choices of points that one choice induces. -/
theorem apply_pullback_pullback {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (f : C(Y.carrier, Z)) (g : C(Z, W)) (Q : PrincipalBundleB Γ W) (S : ∀ x, Q.proj ⁻¹' {x})
    (c : homologousChains y.chain) :
    (v.1 ((Q.pullback g).pullback f) : ((Q.pullback g).pullback f).line ω y.chain).1
        ((Q.pullback g).pullbackPoints f (Q.pullbackPoints g S)) c =
      (v.1 (Q.pullback (g.comp f)) : (Q.pullback (g.comp f)).line ω y.chain).1
        (Q.pullbackPoints (g.comp f) S) c := by
  let φ : (Q.pullback g).pullback f ⟶ Q.pullback (g.comp f) :=
    { toFun := fun q : {q : Y.carrier × (Q.pullback g).TotalSpace // f q.1 = (Q.pullback g).proj q.2} =>
        (⟨(q.1.1, (q.1.2 : {r : Z × Q.TotalSpace // g r.1 = Q.proj r.2}).1.2),
          (congrArg g q.2).trans (q.1.2 : {r : Z × Q.TotalSpace // g r.1 = Q.proj r.2}).2⟩ :
            {q : Y.carrier × Q.TotalSpace // g.comp f q.1 = Q.proj q.2})
      continuous_toFun := by
        refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk ?_) _
        exact continuous_snd.comp ((continuous_subtype_val
          (p := fun r : Z × Q.TotalSpace => g r.1 = Q.proj r.2)).comp
          (continuous_snd.comp continuous_subtype_val))
      map_smul' := fun _ _ => rfl
      proj_toFun := fun _ => rfl }
  have h := (ModuleCat.mem_sectionsSubmodule_iff _ v.1).mp v.2 φ
  have h2 := congrArg (fun l : (Q.pullback (g.comp f)).line ω y.chain =>
    l.1 (Q.pullbackPoints (g.comp f) S) c) h
  refine Eq.trans ?_ h2
  change _ = (v.1 ((Q.pullback g).pullback f) : ((Q.pullback g).pullback f).line ω y.chain).1
    ((inv φ).mapPoints (φ.mapPoints ((Q.pullback g).pullbackPoints f (Q.pullbackPoints g S)))) c
  rw [mapPoints_inv_mapPoints]

variable {z'' : FundamentalCycle (Y'.sum Y)}
  {u'' : ModuleCat.sectionsSubmodule
    (lineBundle ω hω z'' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}

/-- **Exchange of the two surfaces.** The product does not depend on the order of the two
surfaces: if `v''` is the product of `v` and `v'` over `Y ⊔ Y'` and `u''` is the product of
`v'` and `v` over `Y' ⊔ Y`, the value of `u''` at the pull-back of a bundle `Q` over `Y ⊔ Y'`
along the exchange of the two summands, at the induced choice of points and at the sum of the
images of the two base cycles, is the value of `v''` at `Q`. -/
theorem IsTensorSection.apply_swap (h : IsTensorSection ω hω v v' v'')
    (h' : IsTensorSection ω hω v' v u'') (Q : PrincipalBundleB Γ (Y.sum Y').carrier)
    (S : ∀ x, Q.proj ⁻¹' {x}) :
    let σ : C((Y'.sum Y).carrier, (Y.sum Y').carrier) := ⟨Sum.swap, continuous_sum_swap⟩
    (u''.1 (Q.pullback σ) : (Q.pullback σ).line ω z''.chain).1
        (Q.pullbackPoints σ S) ⟨_, h'.1⟩ =
      (v''.1 Q : Q.line ω y''.chain).1 S ⟨_, h.1⟩ := by
  intro σ
  obtain ⟨hm, e⟩ := h
  obtain ⟨hm', e'⟩ := h'
  rw [e Q S, e' (Q.pullback σ) (Q.pullbackPoints σ S), mul_comm]
  exact congrArg₂ (· * ·)
    (apply_pullback_pullback (v := v) ⟨Sum.inr, continuous_inr⟩ σ Q S _)
    (apply_pullback_pullback (v := v') ⟨Sum.inl, continuous_inl⟩ σ Q S _)

/-- **Maps of the surfaces.** The product is compatible with maps: if `f` and `f'` pull the
sections `v` and `v'` back to `w` and `w'`, then `Sum.map f f'` pulls their product back to the
product of `w` and `w'`. -/
theorem IsTensorSection.apply_map {Y₁ Y₁' : ClosedOrientedManifold 2} {y₁ : FundamentalCycle Y₁}
    {y₁' : FundamentalCycle Y₁'} {y₁'' : FundamentalCycle (Y₁.sum Y₁')}
    {w : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₁ ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    {w' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₁' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    {x'' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₁'' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    (h : IsTensorSection ω hω v v' v'') (h' : IsTensorSection ω hω w w' x'')
    (f : C(Y₁.carrier, Y.carrier)) (f' : C(Y₁'.carrier, Y'.carrier))
    (hf : ∀ (R : PrincipalBundleB Γ Y.carrier) (S : ∀ x, R.proj ⁻¹' {x}),
      (w.1 (R.pullback f) : (R.pullback f).line ω y₁.chain).1 (R.pullbackPoints f S)
          (homologousChains.base y₁.chain) =
        (v.1 R : R.line ω y.chain).1 S (homologousChains.base y.chain))
    (hf' : ∀ (R : PrincipalBundleB Γ Y'.carrier) (S : ∀ x, R.proj ⁻¹' {x}),
      (w'.1 (R.pullback f') : (R.pullback f').line ω y₁'.chain).1 (R.pullbackPoints f' S)
          (homologousChains.base y₁'.chain) =
        (v'.1 R : R.line ω y'.chain).1 S (homologousChains.base y'.chain))
    (Q : PrincipalBundleB Γ (Y.sum Y').carrier) (S : ∀ x, Q.proj ⁻¹' {x}) :
    let g : C((Y₁.sum Y₁').carrier, (Y.sum Y').carrier) :=
      ⟨Sum.map f f', f.continuous.sumMap f'.continuous⟩
    (x''.1 (Q.pullback g) : (Q.pullback g).line ω y₁''.chain).1 (Q.pullbackPoints g S)
        ⟨_, h'.1⟩ =
      (v''.1 Q : Q.line ω y''.chain).1 S ⟨_, h.1⟩ := by
  intro g
  obtain ⟨hm, e⟩ := h
  obtain ⟨hm', e'⟩ := h'
  rw [e Q S, e' (Q.pullback g) (Q.pullbackPoints g S)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (apply_pullback_pullback (v := w) ⟨Sum.inl, continuous_inl⟩ g Q S _).trans ?_
    exact ((apply_pullback_pullback (v := w) f ⟨Sum.inl, continuous_inl⟩ Q S _).symm).trans
      (hf (Q.pullback ⟨Sum.inl, continuous_inl⟩) _)
  · refine (apply_pullback_pullback (v := w') ⟨Sum.inr, continuous_inr⟩ g Q S _).trans ?_
    exact ((apply_pullback_pullback (v := w') f' ⟨Sum.inr, continuous_inr⟩ Q S _).symm).trans
      (hf' (Q.pullback ⟨Sum.inr, continuous_inr⟩) _)

/-- **Associativity.** For a third surface `Z`, with the sums of fundamental cycles on the two
partial unions, `(v ⊗ v') ⊗ u` and `v ⊗ (v' ⊗ u)` have the same values at a bundle over
`(Y ⊔ Y') ⊔ Z` and its pull-back along the reassociation of the summands. -/
theorem IsTensorSection.apply_assoc {Z : ClosedOrientedManifold 2} {z : FundamentalCycle Z}
    {z' : FundamentalCycle (Y'.sum Z)} {t : FundamentalCycle ((Y.sum Y').sum Z)}
    {t' : FundamentalCycle (Y.sum (Y'.sum Z))}
    {u : ModuleCat.sectionsSubmodule
      (lineBundle ω hω z ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    {x : ModuleCat.sectionsSubmodule
      (lineBundle ω hω z' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    {p : ModuleCat.sectionsSubmodule
      (lineBundle ω hω t ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    {q : ModuleCat.sectionsSubmodule
      (lineBundle ω hω t' ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    (h : IsTensorSection ω hω v v' v'') (hp : IsTensorSection ω hω v'' u p)
    (hx : IsTensorSection ω hω v' u x) (hq : IsTensorSection ω hω v x q)
    (hy'' : y''.chain =
      singularChainPush 2 (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y.sum Y').carrier)) y.chain +
        singularChainPush 2 (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y.sum Y').carrier))
          y'.chain)
    (hz' : z'.chain =
      singularChainPush 2 (⟨Sum.inl, continuous_inl⟩ : C(Y'.carrier, (Y'.sum Z).carrier)) y'.chain +
        singularChainPush 2 (⟨Sum.inr, continuous_inr⟩ : C(Z.carrier, (Y'.sum Z).carrier)) z.chain)
    (Q : PrincipalBundleB Γ ((Y.sum Y').sum Z).carrier) (S : ∀ a, Q.proj ⁻¹' {a}) :
    let g : C((Y.sum (Y'.sum Z)).carrier, ((Y.sum Y').sum Z).carrier) :=
      ⟨Sum.elim (fun a => Sum.inl (Sum.inl a)) (Sum.map Sum.inr id),
        (continuous_inl.comp continuous_inl).sumElim (continuous_inr.sumMap continuous_id)⟩
    (q.1 (Q.pullback g) : (Q.pullback g).line ω t'.chain).1 (Q.pullbackPoints g S) ⟨_, hq.1⟩ =
      (p.1 Q : Q.line ω t.chain).1 S ⟨_, hp.1⟩ := by
  intro g
  obtain ⟨hm, e⟩ := h
  obtain ⟨hmp, ep⟩ := hp
  obtain ⟨hmx, ex⟩ := hx
  obtain ⟨hmq, eq'⟩ := hq
  let i : C((Y.sum Y').carrier, ((Y.sum Y').sum Z).carrier) := ⟨Sum.inl, continuous_inl⟩
  let k : C((Y'.sum Z).carrier, (Y.sum (Y'.sum Z)).carrier) := ⟨Sum.inr, continuous_inr⟩
  have b : homologousChains.base y''.chain = ⟨_, hm⟩ := Subtype.ext hy''
  have b' : homologousChains.base z'.chain = ⟨_, hmx⟩ := Subtype.ext hz'
  rw [ep Q S, eq' (Q.pullback g) (Q.pullbackPoints g S), b, b']
  rw [e (Q.pullback i) (Q.pullbackPoints i S),
    ex ((Q.pullback g).pullback k) ((Q.pullback g).pullbackPoints k (Q.pullbackPoints g S)),
    mul_assoc]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · refine (apply_pullback_pullback (v := v) ⟨Sum.inl, continuous_inl⟩ g Q S _).trans ?_
    exact (apply_pullback_pullback (v := v) ⟨Sum.inl, continuous_inl⟩ i Q S _).symm
  · refine (apply_pullback_pullback (v := v') ⟨Sum.inl, continuous_inl⟩ k (Q.pullback g)
      (Q.pullbackPoints g S) _).trans ?_
    refine (apply_pullback_pullback (v := v') (k.comp ⟨Sum.inl, continuous_inl⟩) g Q S _).trans ?_
    exact (apply_pullback_pullback (v := v') ⟨Sum.inr, continuous_inr⟩ i Q S _).symm
  · refine (apply_pullback_pullback (v := u) ⟨Sum.inr, continuous_inr⟩ k (Q.pullback g)
      (Q.pullbackPoints g S) _).trans ?_
    exact apply_pullback_pullback (v := u) (k.comp ⟨Sum.inr, continuous_inr⟩) g Q S _

end Symmetry

end FiniteGauge
