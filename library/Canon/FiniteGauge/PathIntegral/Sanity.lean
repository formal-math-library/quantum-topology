/-
Tests for the path integral of a bordism between the state spaces of finite gauge theory.
-/
import Canon.FiniteGauge.Action.Sanity
import Canon.FiniteGauge.PathIntegral
import Canon.FiniteGauge.RelativeBundle
import Canon.Lemmas.FiniteGauge.ClosedPartitionFunction
import Canon.Lemmas.FiniteGauge.CylinderSphere
import Canon.Lemmas.FiniteGauge.PathIntegralTheory
import Canon.Lemmas.FiniteGauge.SurfaceAmplitude

/-!
# Tests for the path integral of a bordism

The lines are those of `FiniteGauge.lineBundle` at a fundamental cycle of a surface: an element
is a function of a choice of a point in every fibre and of a cycle homologous to the base
cycle.  A state of the gauge theory, a function of a path transport and of a fundamental cycle,
is an invariant section of the line bundle (`FiniteGauge.StateSpace₃.toLineSections`), and every
invariant section is the section of one state.

* `FiniteGauge.pathIntegral`: it is the sum over the classes of `FiniteGauge.RelativeBundle`,
  the same for every choice of representatives, a finite sum in which every class has finitely
  many automorphisms;
  the path integral of the section of a state is the section of the amplitude of the state; it
  does not depend on the fundamental chain of the bordism, nor on the bordism up to equivalence;
  its values form an invariant section; it is linear; for the cylinder over a surface it is the
  identity; for a gluing of two bordisms it is the composite of the path integrals of the two;
  when the bundles with an identification over the outgoing end are uniquely isomorphic, as on
  the cylinder over the sphere `S²`, it is the summand of one of them, counted once; for a
  closed oriented `3`-manifold with an oriented triangulation it is the multiplication by the
  twisted partition function, for the trivial cocycle by the sum of `1 / #Aut P`; for the sphere
  `S³` it is the multiplication by `1 / #Γ`, not the identity when the group has more than one
  element; for the bordism without points it is the identity of `ℂ`; every closed oriented
  surface has a fundamental cycle and every bordism a fundamental chain between them, so that
  the path integral of every bordism exists, and that of the sphere `S³` is taken along one.
-/

namespace FiniteGauge

open CategoryTheory PrincipalBundleB Simplicial AlgebraicTopology BordismB

section PathIntegral

variable {Γ : Type} [Group Γ] [Finite Γ] {ω : Γ → Γ → Γ → Circle}
  {hω : groupCohomology.IsMulCocycle₃B ω} {Y₀ Y₁ : ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
  {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁}

/-- The path integral of a bordism is the sum over the classes of the bundles on the bordism
with the restriction to the outgoing end identified with `Q`: each class, through a
representative `(P, θ)`, contributes the inverse of the number of its automorphisms times the
image under `θ` of the action of `P` on the value of the section at the restriction of `P` to
the incoming end. -/
theorem pathIntegral_eq_finsum (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z v Q =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)),
        (Nat.card (Aut c.out) : ℂ)⁻¹ • (lineBundle ω hω y₁).map c.out.hom.iso.hom
          (c.out.left.of.chainAction ω hω z.toChainBetween
            (v.1 (c.out.left.of.pullback W.inEnd))) :=
  rfl

/-- **The representatives are harmless.**  For every choice `r` of a representative in each
class of bundles with an identification, the path integral is the sum of the summands of the
`r c`: isomorphic objects have as many automorphisms, and an isomorphism carries the summand of
the one to the summand of the other. -/
theorem pathIntegral_eq_finsum_of_mk_eq (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier)
    (r : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)) → RelativeBundle W.outEnd Q)
    (hr : ∀ c, Quotient.mk _ (r c) = c) :
    pathIntegral ω hω z v Q =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)),
        (Nat.card (Aut (r c)) : ℂ)⁻¹ • (lineBundle ω hω y₁).map (r c).hom.iso.hom
          ((r c).left.of.chainAction ω hω z.toChainBetween
            (v.1 ((r c).left.of.pullback W.inEnd))) := by
  refine (pathIntegral_eq_finsum z v Q).trans (finsum_congr fun c => ?_)
  obtain ⟨e⟩ : IsIsomorphic c.out (r c) :=
    Quotient.exact ((Quotient.out_eq c).trans (hr c).symm)
  rw [Nat.card_congr e.conjAut.toEquiv,
    map_iso_hom_chainAction_eq_of_hom hω z.toChainBetween v e.hom]

/-- **No default is reached.**  For the finite group `Γ` the path integral is a sum over a
finite set that contains every class of bundles on the bordism with an identification over the
outgoing end, and the representative of every class has finitely many automorphisms, at least
one: the sum is a finite sum, and no weight `1 / #Aut` is the default `0` of an infinite
group. -/
theorem exists_finset_pathIntegral_eq_sum (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    ∃ s : Finset (Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q))),
      (∀ c, c ∈ s) ∧
        (∀ c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)),
          0 < Nat.card (Aut c.out)) ∧
          pathIntegral ω hω z v Q =
            ∑ c ∈ s,
              (Nat.card (Aut c.out) : ℂ)⁻¹ • (lineBundle ω hω y₁).map c.out.hom.iso.hom
                (c.out.left.of.chainAction ω hω z.toChainBetween
                  (v.1 (c.out.left.of.pullback W.inEnd))) := by
  have : Finite (ConnectedComponents W.carrier) :=
    ChartedSpace.finite_connectedComponents (EuclideanHalfSpace (2 + 1)) W.carrier
  have : Finite (ConnectedComponents Y₁.carrier) :=
    ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin 2)) Y₁.carrier
  have : Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ W.carrier))) :=
    finite_isoClass_of_compactSpace_halfSpace Γ (2 + 1) W.carrier
  have := finite_isoClass_costructuredArrow W.outEnd Q
  have : Finite (Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q))) :=
    CostructuredArrow.finite_isoClass_core (pullbackFunctor Γ W.outEnd) Q
  have : Fintype (Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q))) := Fintype.ofFinite _
  refine ⟨Finset.univ, Finset.mem_univ, fun c => ?_,
    (pathIntegral_eq_finsum z v Q).trans (finsum_eq_sum_of_fintype _)⟩
  have := finite_aut_costructuredArrow W.outEnd
    ((CostructuredArrow.ofCore (pullbackFunctor Γ W.outEnd) Q).obj c.out)
  have : Finite (Aut c.out) :=
    CostructuredArrow.finite_aut_core (pullbackFunctor Γ W.outEnd) Q c.out
  exact Nat.card_pos

/-- **The link with the amplitude.**  A state of the gauge theory on a surface, a function of
a path transport and of a fundamental cycle, is an invariant section of the line bundle
(`FiniteGauge.StateSpace₃.toLineSections`).  The path integral of the section of a state `f` is
the section of the amplitude of `f`, the integral over the path transports on the bordism. -/
theorem pathIntegral_toLineSections_eq (z : W.FundamentalChain y₀ y₁) (f : StateSpace₃ ω hω Y₀)
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z (StateSpace₃.toLineSections y₀.isFundamentalCycle f) Q =
      (StateSpace₃.toLineSections y₁.isFundamentalCycle (amplitude ω hω W f)).1 Q :=
  pathIntegral_toLineSections ω hω W z f Q

/-- Every invariant section is the section of a state, so the path integral of a section is
the section of the amplitude of its state. -/
theorem pathIntegral_eq_toLineSections_amplitude (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z v Q =
      (StateSpace₃.toLineSections y₁.isFundamentalCycle (amplitude ω hω W
        ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v))).1 Q := by
  have h := pathIntegral_toLineSections ω hω W z
    ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v) Q
  have hv : StateSpace₃.toLineSections y₀.isFundamentalCycle
      ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v) = v :=
    (StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).apply_symm_apply v
  rwa [hv] at h

/-- **The choice of the fundamental chain is harmless.**  The path integral of a bordism does
not depend on the chain that represents its fundamental class with the given boundary. -/
theorem pathIntegral_eq_of_fundamentalChain (z z' : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) : pathIntegral ω hω z v Q = pathIntegral ω hω z' v Q :=
  (pathIntegral_eq_toLineSections_amplitude z v Q).trans
    (pathIntegral_eq_toLineSections_amplitude z' v Q).symm

/-- **Diffeomorphism invariance.**  Two bordisms between the same surfaces that are equivalent,
by an orientation preserving diffeomorphism that agrees with the collars near the boundary, have
the same path integral, for all fundamental chains of the two. -/
theorem pathIntegral_eq_of_equiv {W' : BordismB Y₀ Y₁} (h : W.Equiv W')
    (z : W.FundamentalChain y₀ y₁) (z' : W'.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) : pathIntegral ω hω z v Q = pathIntegral ω hω z' v Q := by
  rw [pathIntegral_eq_toLineSections_amplitude z v Q,
    pathIntegral_eq_toLineSections_amplitude z' v Q, amplitude_eq_of_equiv h]

/-- **Invariance.**  The image of a section under the path integral is an invariant section
of the line bundle of the outgoing end, an element of its state space: a morphism
`ψ : Q ⟶ Q'` carries the value at `Q` to the value at `Q'`. -/
theorem map_pathIntegral (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    {Q Q' : PrincipalBundleB Γ Y₁.carrier} (ψ : Q ⟶ Q') :
    (lineBundle ω hω y₁).map ψ (pathIntegral ω hω z v Q) = pathIntegral ω hω z v Q' := by
  rw [pathIntegral_eq_toLineSections_amplitude z v Q,
    pathIntegral_eq_toLineSections_amplitude z v Q']
  exact (ModuleCat.mem_sectionsSubmodule_iff
    (lineBundle ω hω y₁ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) _).mp
      (StateSpace₃.toLineSections y₁.isFundamentalCycle _).2 ψ

/-- **Linearity.**  The path integral commutes with multiplication by scalars. -/
theorem pathIntegral_smul (z : W.FundamentalChain y₀ y₁) (c : ℂ)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z (c • v) Q = c • pathIntegral ω hω z v Q := by
  rw [pathIntegral_eq_toLineSections_amplitude z (c • v) Q,
    pathIntegral_eq_toLineSections_amplitude z v Q, map_smul, map_smul, map_smul]
  rfl

/-- **Linearity.**  The path integral is additive. -/
theorem pathIntegral_add (z : W.FundamentalChain y₀ y₁)
    (v v' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z (v + v') Q = pathIntegral ω hω z v Q + pathIntegral ω hω z v' Q := by
  rw [pathIntegral_eq_toLineSections_amplitude z (v + v') Q,
    pathIntegral_eq_toLineSections_amplitude z v Q,
    pathIntegral_eq_toLineSections_amplitude z v' Q, map_add, map_add, map_add]
  rfl

/-- The value of the path integral at a choice of points and a cycle is the value of the
amplitude of the state of the section at the path transport of the bundle. -/
theorem pathIntegral_apply (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier) (S : ∀ y, Q.proj ⁻¹' {y})
    (c : homologousChains y₁.chain) :
    (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S c =
      amplitude ω hω W ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v)
        (Q.toPathTransport S) c := by
  rw [pathIntegral_eq_toLineSections_amplitude z v Q]
  rfl

/-- **The cylinder.**  The path integral of the cylinder over a surface, for the same
fundamental cycle at both ends, is the identity of the state space: the image of a section is
the section. -/
theorem pathIntegral_cylinder {Y : ClosedOrientedManifold 2} {y : FundamentalCycle Y}
    (z : (cylinder Y).FundamentalChain y y)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y.carrier) : pathIntegral ω hω z v Q = v.1 Q := by
  rw [pathIntegral_eq_toLineSections_amplitude z v Q, amplitude_cylinder]
  exact congrArg (fun s : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) => s.1 Q)
    ((StateSpace₃.lineSectionsEquiv y.isFundamentalCycle).apply_symm_apply v)

/-- **The gluing law.**  When the bordism `X` is the gluing of `W₁`, from `Y₀` to `Y₁`, and
`W₂`, from `Y₁` to `Y₂`, the path integral of `X` is the path integral of `W₂` applied to the
path integral of `W₁`, for all fundamental cycles of the three surfaces and all fundamental
chains: if the section `v'` has the values of the path integral of `v` over `W₁`, then the path
integral of `v'` over `W₂` is the path integral of `v` over `X`. -/
theorem pathIntegral_of_isGluing {Y₂ : ClosedOrientedManifold 2} {y₂ : FundamentalCycle Y₂}
    {W₁ : BordismB Y₀ Y₁} {W₂ : BordismB Y₁ Y₂} {X : BordismB Y₀ Y₂}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (z₁ : W₁.FundamentalChain y₀ y₁) (z₂ : W₂.FundamentalChain y₁ y₂)
    (z : X.FundamentalChain y₀ y₂)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (v' : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₁ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (hv' : ∀ Q' : PrincipalBundleB Γ Y₁.carrier, v'.1 Q' = pathIntegral ω hω z₁ v Q')
    (Q : PrincipalBundleB Γ Y₂.carrier) :
    pathIntegral ω hω z₂ v' Q = pathIntegral ω hω z v Q := by
  have h1 : v' = StateSpace₃.toLineSections y₁.isFundamentalCycle (amplitude ω hω W₁
      ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v)) :=
    Subtype.ext (funext fun Q' =>
      (hv' Q').trans (pathIntegral_eq_toLineSections_amplitude z₁ v Q'))
  have h2 : (StateSpace₃.lineSectionsEquiv y₁.isFundamentalCycle).symm v' =
      amplitude ω hω W₁ ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v) := by
    rw [h1]
    exact (StateSpace₃.lineSectionsEquiv y₁.isFundamentalCycle).symm_apply_apply _
  rw [pathIntegral_eq_toLineSections_amplitude z₂ v' Q,
    pathIntegral_eq_toLineSections_amplitude z v Q, h2, ← amplitude_comp h]
  rfl

/-- **One class without automorphisms.**  When any two bundles on the bordism with an
identification of the restriction to the outgoing end are isomorphic by exactly one morphism,
the path integral is the summand of one such bundle `(P, θ)`, counted once: the section is
evaluated at the restriction of `P` to the incoming end, carried by the action of `P` to the
line of its restriction to the outgoing end, and by `θ` to the line of `Q`.  The automorphisms
of `P` that move the identification do not divide the value. -/
theorem pathIntegral_eq_of_unique_hom (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ Y₁.carrier)
    (h : ∀ a b : RelativeBundle W.outEnd Q, Nonempty (Unique (a ⟶ b)))
    (a : RelativeBundle W.outEnd Q) :
    pathIntegral ω hω z v Q = (lineBundle ω hω y₁).map a.hom.iso.hom
      (a.left.of.chainAction ω hω z.toChainBetween (v.1 (a.left.of.pullback W.inEnd))) := by
  have : Nonempty (RelativeBundle W.outEnd Q) := ⟨a⟩
  have : IsGroupoid (RelativeBundle W.outEnd Q) :=
    CostructuredArrow.isGroupoid_core (pullbackFunctor Γ W.outEnd) Q
  obtain ⟨b, hb⟩ := exists_finsum_isoClass_out_eq
    (fun a b : RelativeBundle W.outEnd Q =>
      isIsomorphic_iff_nonempty_hom.2 ((h a b).map fun u => u.default))
    (fun c : RelativeBundle W.outEnd Q =>
      (Nat.card (Aut c) : ℂ)⁻¹ • (lineBundle ω hω y₁).map c.hom.iso.hom
        (c.left.of.chainAction ω hω z.toChainBetween (v.1 (c.left.of.pullback W.inEnd))))
  obtain ⟨u⟩ := h b b
  have : Subsingleton (Aut b) := ⟨fun f g => Iso.ext (u.instSubsingleton.elim _ _)⟩
  obtain ⟨u'⟩ := h b a
  refine hb.trans ?_
  rw [Nat.card_unique, Nat.cast_one, inv_one, one_smul]
  exact map_iso_hom_chainAction_eq_of_hom hω z.toChainBetween v u'.default

/-- **The cylinder over the sphere.**  The path integral of the cylinder over `S²`, a bordism
with a non-empty outgoing end, is the summand of any one bundle with an identification, counted
once, although the bundle alone has as many automorphisms as the group has elements: the
cylinder is simply connected, and an automorphism that is the identity over the outgoing end is
the identity. -/
theorem pathIntegral_cylinder_sphere
    {y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.sphere 2)}
    (z : (cylinder (ClosedOrientedManifold.sphere 2)).FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.sphere 2).carrier)
    (a : RelativeBundle (cylinder (ClosedOrientedManifold.sphere 2)).outEnd Q) :
    pathIntegral ω hω z v Q = (lineBundle ω hω y₁).map a.hom.iso.hom
      (a.left.of.chainAction ω hω z.toChainBetween
        (v.1 (a.left.of.pullback (cylinder (ClosedOrientedManifold.sphere 2)).inEnd))) :=
  pathIntegral_eq_of_unique_hom z v Q
    (fun a b => (CostructuredArrow.nonempty_unique_hom_ofCore_iff _ Q a b).2
      (nonempty_unique_hom_cylinder_sphere _ _)) a

end PathIntegral

section Closed

variable {Γ : Type} [Group Γ] [Finite Γ] {ω : Γ → Γ → Γ → Circle}
  {hω : groupCohomology.IsMulCocycle₃B ω}
  {W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.empty 2)}

/-- **Closed manifolds.**  For a closed oriented `3`-manifold `W`, a bordism between empty
surfaces, whose amplitude is the multiplication by a number `a`, the path integral multiplies
the values of a section by `a`: the lines of the empty surface are copies of `ℂ`. -/
theorem pathIntegral_apply_of_amplitude_eq_smul (z : W.FundamentalChain y₀ y₁) {a : ℂ}
    (ha : amplitude ω hω W = a • LinearMap.id)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier) (S₁ : ∀ y, Q.proj ⁻¹' {y})
    (c₁ : homologousChains y₁.chain)
    (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
    (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain) :
    (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S₁ c₁ =
      a * (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ := by
  have hv := (StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).apply_symm_apply v
  have h0 : (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ =
      ((StateSpace₃.lineSectionsEquiv y₀.isFundamentalCycle).symm v)
        (Q₀.toPathTransport S₀) c₀ :=
    congrArg (fun s : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) =>
        (s.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀) hv.symm
  have h1 : (c₁ : singularChain (ClosedOrientedManifold.empty 2).carrier 2) = c₀ :=
    (singularChain_eq_zero_of_isEmpty _).trans (singularChain_eq_zero_of_isEmpty _).symm
  rw [pathIntegral_apply z v Q S₁ c₁, ha, h0, h1,
    PathTransport.eq_of_isEmpty (Q.toPathTransport S₁) (Q₀.toPathTransport S₀)]
  rfl

/-- **Closed manifolds: the partition function.**  For a closed oriented `3`-manifold `W`, a
bordism between empty surfaces, with an oriented triangulation that induces its orientation,
the path integral is the multiplication by the twisted partition function of `W`, the sum of
`⟨P^*ω, [W]⟩ / #Aut P` over the classes of bundles on `W`. -/
theorem pathIntegral_apply_of_isFundamental {T : TriangulationB W.carrier} (o : T.Orientation 3)
    (ho : o.IsFundamental W.orientation) (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier) (S₁ : ∀ y, Q.proj ⁻¹' {y})
    (c₁ : homologousChains y₁.chain)
    (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
    (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain) :
    (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S₁ c₁ =
      twistedPartitionFunction (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o *
        (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ :=
  pathIntegral_apply_of_amplitude_eq_smul z (amplitude_eq_twistedPartitionFunction_smul W o ho)
    v Q S₁ c₁ Q₀ S₀ c₀

/-- **The untwisted theory.**  For the trivial cocycle the path integral of a closed
`3`-manifold is the multiplication by the sum of `1 / #Aut P` over the classes of bundles, the
volume of the space of fields. -/
theorem pathIntegral_one_apply_of_isFundamental {T : TriangulationB W.carrier}
    (o : T.Orientation 3) (ho : o.IsFundamental W.orientation) (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀ ⋙
        forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier) (S₁ : ∀ y, Q.proj ⁻¹' {y})
    (c₁ : homologousChains y₁.chain)
    (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
    (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain) :
    (pathIntegral 1 groupCohomology.isMulCocycle₃_one z v Q : Q.line 1 y₁.chain).1 S₁ c₁ =
      (partitionFunction Γ W.carrier : ℂ) * (v.1 Q₀ : Q₀.line 1 y₀.chain).1 S₀ c₀ := by
  rw [pathIntegral_apply_of_isFundamental o ho z v Q S₁ c₁ Q₀ S₀ c₀]
  exact congrArg (· * _) (twistedPartitionFunction_one o)

/-- **The sphere `S³`.**  The path integral of the `3`-sphere, a bordism from the empty
surface to itself, is the multiplication by `1 / #Γ`, for every cocycle and every fundamental
chain: the sphere is simply connected, so there is one bundle up to isomorphism, with action
`1` and as many automorphisms as the group has elements. -/
theorem pathIntegral_sphere_apply (z : (BordismB.sphere 2).FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier) (S₁ : ∀ y, Q.proj ⁻¹' {y})
    (c₁ : homologousChains y₁.chain)
    (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
    (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain) :
    (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S₁ c₁ =
      (Nat.card Γ : ℂ)⁻¹ * (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ :=
  pathIntegral_apply_of_amplitude_eq_smul z
    ((isAmplitude₃_sphere_iff hω _).1 (isAmplitude_amplitude _)) v Q S₁ c₁ Q₀ S₀ c₀

/-- The path integral of the sphere `S³` is not the identity when the group has more than one
element: the sphere is told apart from the empty bordism. -/
theorem pathIntegral_sphere_apply_ne [Nontrivial Γ]
    (z : (BordismB.sphere 2).FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier) (S₁ : ∀ y, Q.proj ⁻¹' {y})
    (c₁ : homologousChains y₁.chain)
    (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
    (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain)
    (hv : (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ ≠ 0) :
    (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S₁ c₁ ≠
      (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ := by
  rw [pathIntegral_sphere_apply z v Q S₁ c₁ Q₀ S₀ c₀]
  intro h
  have h1 : (Nat.card Γ : ℂ)⁻¹ = 1 := mul_right_cancel₀ hv (h.trans (one_mul _).symm)
  have h2 : Nat.card Γ = 1 := by exact_mod_cast inv_eq_one.1 h1
  exact (Finite.one_lt_card (α := Γ)).ne' h2

/-- **The empty bordism.**  The path integral of the bordism without points between two empty
surfaces is the identity of `ℂ`: the only bundle is the empty one, with action `1` and no
automorphism other than the identity. -/
theorem pathIntegral_emptyBordism_apply
    (z : (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier) (S₁ : ∀ y, Q.proj ⁻¹' {y})
    (c₁ : homologousChains y₁.chain)
    (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
    (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain) :
    (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S₁ c₁ =
      (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ :=
  (pathIntegral_apply_of_amplitude_eq_smul z
    (((isAmplitude₃_emptyBordism_iff _).1 (isAmplitude_amplitude _)).trans (one_smul ℂ _).symm)
    v Q S₁ c₁ Q₀ S₀ c₀).trans (one_mul _)

end Closed

section Existence

variable {Γ : Type} [Group Γ] [Finite Γ] (ω : Γ → Γ → Γ → Circle)
  (hω : groupCohomology.IsMulCocycle₃B ω)

/-- **The path integral of every bordism exists.**  Every closed oriented surface has a
fundamental cycle, and every bordism has a fundamental chain between any fundamental cycles of
its two ends: there are cycles `y₀` and `y₁` and a chain `z`, and the path integral of every
fundamental chain of the bordism with these ends is that of `z`. -/
theorem exists_fundamentalChain_pathIntegral_eq {Y₀ Y₁ : ClosedOrientedManifold 2}
    (W : BordismB Y₀ Y₁) :
    ∃ (y₀ : FundamentalCycle Y₀) (y₁ : FundamentalCycle Y₁) (z : W.FundamentalChain y₀ y₁),
      ∀ (z' : W.FundamentalChain y₀ y₁)
        (v : ModuleCat.sectionsSubmodule
          (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
        (Q : PrincipalBundleB Γ Y₁.carrier),
        pathIntegral ω hω z' v Q = pathIntegral ω hω z v Q := by
  obtain ⟨c₀, h₀⟩ := Y₀.exists_isFundamentalCycle
  obtain ⟨c₁, h₁⟩ := Y₁.exists_isFundamentalCycle
  obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq h₀ h₁
  exact ⟨⟨c₀, h₀⟩, ⟨c₁, h₁⟩, ⟨⟨w, hb⟩, hw⟩,
    fun z' v Q => pathIntegral_eq_of_fundamentalChain z' _ v Q⟩

/-- **The sphere `S³`, with a fundamental chain.**  The empty surface has a fundamental cycle
and the `3`-sphere a fundamental chain, and the path integral of the sphere along it is the
multiplication by `1 / #Γ`. -/
theorem exists_fundamentalChain_pathIntegral_sphere_apply :
    ∃ (y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.empty 2))
      (z : (BordismB.sphere 2).FundamentalChain y₀ y₁),
      ∀ (v : ModuleCat.sectionsSubmodule
          (lineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
        (Q : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
        (S₁ : ∀ y, Q.proj ⁻¹' {y}) (c₁ : homologousChains y₁.chain)
        (Q₀ : PrincipalBundleB Γ (ClosedOrientedManifold.empty 2).carrier)
        (S₀ : ∀ y, Q₀.proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain),
        (pathIntegral ω hω z v Q : Q.line ω y₁.chain).1 S₁ c₁ =
          (Nat.card Γ : ℂ)⁻¹ * (v.1 Q₀ : Q₀.line ω y₀.chain).1 S₀ c₀ := by
  obtain ⟨c, hc⟩ := (ClosedOrientedManifold.empty 2).exists_isFundamentalCycle
  obtain ⟨w, hw, hb⟩ := (BordismB.sphere 2).exists_isFundamentalCycle_boundary_eq hc hc
  exact ⟨⟨c, hc⟩, ⟨c, hc⟩, ⟨⟨w, hb⟩, hw⟩,
    fun v Q S₁ c₁ Q₀ S₀ c₀ => pathIntegral_sphere_apply _ v Q S₁ c₁ Q₀ S₀ c₀⟩

end Existence

end FiniteGauge
